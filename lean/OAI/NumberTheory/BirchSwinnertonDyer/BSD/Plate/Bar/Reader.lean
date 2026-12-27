module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ProdCat

/-!
# Reading bar slots by finite products
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar
open CategoryTheory

/-- Contexts of a given number of slots. -/
structure Ar where
  n : ℕ

namespace Ar

abbrev empty : Ar := ⟨0⟩
abbrev succ (n : Ar) : Ar := ⟨n.n + 1⟩

inductive Addr (n : Ar)
| old : Option (Fin n.n) → Addr n
| last

variable {n m l : Ar}

@[ext] structure Subst (n m : Ar) where
  at_ : Fin m.n → Addr n

def Subst.sub (f : Subst n m) : Addr m → Addr n
  | .old none => .old none
  | .old (some i) => f.at_ i
  | .last => .last

instance : SmallCategory Ar where
  Hom := Subst
  id _ := ⟨fun i => .old (some i)⟩
  comp f g := ⟨fun i => f.sub (g.at_ i)⟩
  id_comp f := Subst.ext (funext fun i => by
    change Subst.sub _ (f.at_ i) = _
    rcases f.at_ i with (_ | i) | _ <;> rfl)
  comp_id _ := rfl
  assoc f g h := Subst.ext (funext fun i => by
    change Subst.sub _ (h.at_ i) = f.sub (g.sub (h.at_ i))
    rcases h.at_ i with (_ | i) | _ <;> rfl)

/-- Projection dropping a first slot. -/
def drop (n : Ar) : n.succ ⟶ n := ⟨fun i => .old (some i.succ)⟩

instance : Unique (n ⟶ empty) where
  default := ⟨fun i => Fin.elim0 i⟩
  uniq _ := Subst.ext (funext fun i => Fin.elim0 i)

/-- Reinterpret end point as start point. -/
@[instance_reducible] def reset : Ar ⥤ Ar where
  obj n := n
  map f := ⟨fun i => .old (match f.at_ i with | .old a => a | .last => none)⟩
  map_id _ := rfl
  map_comp f g := Subst.ext (funext fun i => by
    change Addr.old (match f.sub (g.at_ i) with | .old a => a | .last => none) =
      Subst.sub _ (.old (match g.at_ i with | .old a => a | .last => none))
    rcases g.at_ i with (_ | i) | _ <;> rfl)

def Addr.fresh : Addr n → Option (Fin (n.n + 1))
  | .old a => a.map Fin.succ
  | .last => some 0

/-- Insert a fresh first slot; reinterpret end point as that slot. -/
@[instance_reducible] def fresh : Ar ⥤ Ar where
  obj := succ
  map f := ⟨fun i => .old (Fin.cases (some 0) (fun j => (f.at_ j).fresh) i)⟩
  map_id _ := Subst.ext (funext fun i => by
    cases i using Fin.cases <;> rfl)
  map_comp f g := Subst.ext (funext fun i => by
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change Addr.old (f.sub (g.at_ i)).fresh = Subst.sub _ (.old (g.at_ i).fresh)
      rcases g.at_ i with (_ | i) | _ <;> rfl)

/-- Specialize the fresh slot to the end point. -/
def η : 𝟭 Ar ⟶ fresh where
  app _ := ⟨Fin.cases .last (fun i => .old (some i))⟩
  naturality n m f := Subst.ext (funext fun i => by
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change f.at_ i = Subst.sub _ (.old (f.at_ i).fresh)
      rcases f.at_ i with (_ | i) | _ <;> rfl)

lemma reset_reset : reset ⋙ reset = reset := rfl
lemma fresh_reset : fresh ⋙ reset = fresh := rfl

end Ar

open ProdCat Ar

universe u v u' v'
variable {C : Type u} {C' : Type u'} [Category.{v} C] [Category.{v'} C']
variable [ProdCat C] [ProdCat C']
variable {B X B' X' B'' X'' J : C} {n m : Ar}

def val (a z : B ⟶ X) (p : J ⟶ B) (q : Fin n.n → (J ⟶ X)) : Addr n → (J ⟶ X)
  | .old none => p ≫ a
  | .old (some i) => q i
  | .last => p ≫ z

/-- An interpretation of contexts. `B` is the parameter object.
The main object `X` has two points `a z` depending on parameters. -/
structure Reader (B X : C) where
  a : B ⟶ X
  z : B ⟶ X
  read : Ar ⥤ C
  p (n : Ar) : read.obj n ⟶ B
  q (n : Ar) (i : Fin n.n) : read.obj n ⟶ X
  map_p {n m : Ar} (f : n ⟶ m) : read.map f ≫ p m = p n
  map_q {n m : Ar} (f : n ⟶ m) (i) : read.map f ≫ q m i = val a z (p n) (q n) (f.at_ i)
  zero : IsIso (p Ar.empty)
  step (n : Ar) : IsIso (fork (read.map (drop n)) (q n.succ 0))

namespace Reader

attribute [reassoc (attr := simp)] map_p
attribute [reassoc] map_q
attribute [instance] zero step

variable (S : Reader B X)

@[reassoc (attr := simp)]
lemma drop_q (n : Ar) (i) :
    S.read.map (drop n) ≫ S.q n i = S.q n.succ i.succ :=
  S.map_q ..

lemma step_induction {P : C → Prop} (iso : ∀ {U V}, (U ≅ V) → P U → P V)
    (b : P B) (h : ∀ U, P U → P (U ×ᶜ X)) (n) : P (S.read.obj n) := by
  obtain ⟨n⟩ := n
  induction n with
  | zero => exact iso (asIso (S.p Ar.empty)).symm b
  | succ n ih =>
    exact iso (asIso (fork (S.read.map (drop ⟨n⟩)) (S.q ⟨n+1⟩ 0))).symm (h _ ih)

lemma ext (n : Ar) {f g : J ⟶ S.read.obj n}
    (p : f ≫ S.p n = g ≫ S.p n)
    (q : ∀ i, f ≫ S.q n i = g ≫ S.q n i) : f = g := by
  obtain ⟨n⟩ := n
  induction n with
  | zero => exact (cancel_mono (S.p Ar.empty)).mp p
  | succ n ih =>
    apply (cancel_mono (fork (S.read.map (drop ⟨n⟩)) (S.q ⟨n+1⟩ 0))).mp
    apply ProdCat.ext
    · simp only [Category.assoc, fork_fst]
      exact ih (by simp [p]) (by simp [q])
    · simp [q]

lemma fill_exists (n : Ar) (b : J ⟶ B) (x : Fin n.n → (J ⟶ X)) :
    ∃ f, f ≫ S.p n = b ∧ ∀ i, f ≫ S.q n i = x i := by
  obtain ⟨n⟩ := n
  induction n with
  | zero => exact ⟨b ≫ inv (S.p Ar.empty), by simp, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨g, gp, gq⟩ := ih (fun i => x i.succ)
    let f := fork g (x 0) ≫ inv (fork (S.read.map (drop ⟨n⟩)) (S.q ⟨n+1⟩ 0))
    have h : f ≫ fork (S.read.map (drop ⟨n⟩)) (S.q ⟨n+1⟩ 0) = fork g (x 0) := by
      simp [f]
    have hd : f ≫ S.read.map (drop ⟨n⟩) = g := by
      simpa using h =≫ fst _ _
    refine ⟨f, ?_, ?_⟩
    · simpa using (hd =≫ S.p ⟨n⟩).trans gp
    · intro i
      cases i using Fin.cases with
      | zero => simpa using h =≫ snd _ _
      | succ i => simpa using (hd =≫ S.q ⟨n⟩ i).trans (gq i)

def fill (n : Ar) (b : J ⟶ B) (x : Fin n.n → (J ⟶ X)) : J ⟶ S.read.obj n :=
  (S.fill_exists n b x).choose

@[reassoc (attr := simp)]
lemma fill_p (n : Ar) (b : J ⟶ B) (x : Fin n.n → (J ⟶ X)) :
    S.fill n b x ≫ S.p n = b := (S.fill_exists n b x).choose_spec.1

@[reassoc (attr := simp)]
lemma fill_q (n : Ar) (b : J ⟶ B) (x : Fin n.n → (J ⟶ X)) (i) :
    S.fill n b x ≫ S.q n i = x i := (S.fill_exists n b x).choose_spec.2 i

abbrev seq {D : Type*} [Category D] (F : D ⥤ C) (G : C ⥤ C') : D ⥤ C' :=
  { (F ⋙ G) with obj := fun n => G.obj (F.obj n), map := fun f => G.map (F.map f) }

/-- Reset endpoint. -/
@[instance_reducible] def reset : Reader B X where
  a := S.a
  z := S.a
  read := seq Ar.reset S.read
  p := S.p
  q := S.q
  map_p _ := S.map_p ..
  map_q f i := by
    refine (S.map_q (Ar.reset.map f) i).trans ?_
    dsimp [Ar.reset]
    rcases f.at_ i with (_|j)|_ <;> rfl
  zero := S.zero
  step := S.step

/-- Postcompose. -/
@[instance_reducible] def map (F : C ⥤ C') (hF : Preserves F) : Reader (F.obj B) (F.obj X) where
  a := F.map S.a
  z := F.map S.z
  read := seq S.read F
  p n := F.map (S.p n)
  q n i := F.map (S.q n i)
  map_p f := by simp [seq, ← F.map_comp]
  map_q f i := by
    simp only [seq, ← F.map_comp, map_q]
    rcases f.at_ i with (_|j)|_ <;> simp [val]
  zero := (inferInstance : IsIso (F.map (S.p Ar.empty)))
  step n := by
    have := hF (S.read.obj n) X
    dsimp [seq]
    rw [← cmp_fork]
    infer_instance

variable (T : Reader B' X') (U : Reader B'' X'')

/-- Change of interpretation. -/
@[ext] structure Link where
  b : B ⟶ B'
  x : X ⟶ X'
  a : S.a ≫ x = b ≫ T.a
  z : S.z ≫ x = b ≫ T.z

def ident : S.Link S := ⟨𝟙 _, 𝟙 _, by simp, by simp⟩

namespace Link
attribute [reassoc] Link.a Link.z

variable {S T U} (L : S.Link T)

def nat : S.read ⟶ T.read where
  app n := T.fill n (S.p n ≫ L.b) (fun i => S.q n i ≫ L.x)
  naturality n m f := by
    apply T.ext
    · simp
    · intro i
      simp only [Category.assoc, fill_q, map_q, map_q_assoc]
      rcases f.at_ i with (_|j)|_ <;> simp [val, L.a, L.z]

@[reassoc (attr := simp)] lemma nat_p (n : Ar) :
    L.nat.app n ≫ T.p n = S.p n ≫ L.b := T.fill_p ..

@[reassoc (attr := simp)] lemma nat_q (n : Ar) (i) :
    L.nat.app n ≫ T.q n i = S.q n i ≫ L.x := T.fill_q ..

def comp (K : T.Link U) : S.Link U :=
  ⟨L.b ≫ K.b, L.x ≫ K.x, by rw [L.a_assoc, K.a, Category.assoc],
    by rw [L.z_assoc, K.z, Category.assoc]⟩

lemma nat_comp (K : T.Link U) : (L.comp K).nat = L.nat ≫ K.nat := by
  ext n
  apply U.ext <;> simp [comp]

@[simp] lemma nat_ident : S.ident.nat = 𝟙 _ := by
  ext n
  apply S.ext <;> simp [ident]

def inv (hb : IsIso L.b) (hx : IsIso L.x) : T.Link S :=
  ⟨CategoryTheory.inv L.b, CategoryTheory.inv L.x, by rw [IsIso.eq_inv_comp, ← L.a_assoc]; simp,
    by rw [IsIso.eq_inv_comp, ← L.z_assoc]; simp⟩

@[simp] lemma comp_inv (hb : IsIso L.b) (hx : IsIso L.x) :
    L.comp (L.inv hb hx) = S.ident := by ext <;> simp [comp, inv, ident]

@[simp] lemma inv_comp (hb : IsIso L.b) (hx : IsIso L.x) :
    (L.inv hb hx).comp L = T.ident := by ext <;> simp [comp, inv, ident]

lemma isIso_nat (hb : IsIso L.b) (hx : IsIso L.x) : IsIso L.nat :=
  ⟨(L.inv hb hx).nat, by rw [← nat_comp, comp_inv, nat_ident],
    by rw [← nat_comp, inv_comp, nat_ident]⟩

def reset : S.reset.Link T.reset := ⟨L.b, L.x, L.a, L.a⟩

lemma nat_reset_app (n : Ar) :
    L.reset.nat.app n = L.nat.app n := rfl

variable (F : C ⥤ C') (hF : Preserves F)

def map : (S.map F hF).Link (T.map F hF) :=
  ⟨F.map L.b, F.map L.x, by simp only [Reader.map, ← F.map_comp, L.a],
    by simp only [Reader.map, ← F.map_comp, L.z]⟩

lemma nat_map_app (n : Ar) :
    (L.map F hF).nat.app n = F.map (L.nat.app n) := by
  apply (T.map F hF).ext
  · rw [nat_p]
    exact ((F.map_comp _ _).symm.trans
      ((congrArg F.map (L.nat_p n).symm).trans (F.map_comp _ _)))
  · intro i
    rw [nat_q]
    exact ((F.map_comp _ _).symm.trans
      ((congrArg F.map (L.nat_q n i).symm).trans (F.map_comp _ _)))

end Link

def undo (h : S.a = S.z) : S.reset.Link S :=
  ⟨𝟙 _, 𝟙 _, by simp [reset], by simp [reset, h]⟩

lemma undo_id (h : S.a = S.z) (n : Ar) : (S.undo h).nat.app n = 𝟙 (S.read.obj n) := by
  apply S.ext
  · erw [Link.nat_p, Category.id_comp]; exact Category.comp_id _
  · intro i
    erw [Link.nat_q, Category.id_comp]; exact Category.comp_id _

variable {F G : C ⥤ C'} (hF : Preserves F) (hG : Preserves G) (τ : F ⟶ G)

def through : (S.map F hF).Link (S.map G hG) :=
  ⟨τ.app B, τ.app X, τ.naturality _, τ.naturality _⟩

lemma through_app (n : Ar) :
    (S.through hF hG τ).nat.app n = τ.app (S.read.obj n) := by
  apply (S.map G hG).ext
  · rw [Link.nat_p]
    exact τ.naturality (S.p n)
  · intro i
    rw [Link.nat_q]
    exact τ.naturality (S.q n i)

/-! ### Standard reader -/

structure Frame (B X : C) (n : Ar) where
  obj : C
  p : obj ⟶ B
  q (i : Fin n.n) : obj ⟶ X
  fill {J : C} (b : J ⟶ B) (x : Fin n.n → (J ⟶ X)) : J ⟶ obj
  fill_p {J : C} (b : J ⟶ B) (x) : fill b x ≫ p = b
  fill_q {J : C} (b : J ⟶ B) (x) (i) : fill b x ≫ q i = x i
  ext {J : C} {f g : J ⟶ obj} : f ≫ p = g ≫ p → (∀ i, f ≫ q i = g ≫ q i) → f = g

attribute [reassoc (attr := simp)] Frame.fill_p Frame.fill_q

@[instance_reducible] def Frame.succ (F : Frame B X n) : Frame B X n.succ where
  obj := F.obj ×ᶜ X
  p := fst _ _ ≫ F.p
  q := Fin.cases (motive := fun _ => F.obj ×ᶜ X ⟶ X) (snd _ _) (fun i => fst _ _ ≫ F.q i)
  fill b x := fork (F.fill b (fun i => x i.succ)) (x 0)
  fill_p b x := by simp
  fill_q b x i := by cases i using Fin.cases <;> simp
  ext hp hq := ProdCat.ext (F.ext (by simpa using hp) (fun i => by simpa using hq i.succ)) (hq 0)

@[instance_reducible] def frames (B X : C) (n : Ar) : Frame B X n :=
  Nat.rec (motive := fun m => Frame B X ⟨m⟩)
    ⟨B, 𝟙 _, fun i => Fin.elim0 i, fun b _ => b,
      fun b _ => Category.comp_id _, fun _ _ i => Fin.elim0 i, fun h _ => by simpa using h⟩
    (fun _ f => f.succ) n.n

namespace Frame

variable (a z : B ⟶ X)

/-- Substitute. -/
def sub (f : n ⟶ m) : (frames B X n).obj ⟶ (frames B X m).obj :=
  (frames B X m).fill (frames B X n).p
    (fun i => val a z (frames B X n).p (frames B X n).q (f.at_ i))

@[reassoc (attr := simp)]
lemma sub_p (f : n ⟶ m) : sub a z f ≫ (frames B X m).p = (frames B X n).p :=
  fill_p ..

lemma sub_q (f : n ⟶ m) (i) : sub a z f ≫ (frames B X m).q i =
    val a z (frames B X n).p (frames B X n).q (f.at_ i) := fill_q ..

lemma sub_drop (n : Ar) : sub a z (drop n) = fst _ X :=
  ext _ (sub_p ..) (fun _ => sub_q ..)

@[instance_reducible] def read : Ar ⥤ C where
  obj n := (frames B X n).obj
  map := sub a z
  map_id n := by
    apply ext
    · simp
    · intro i
      rw [sub_q, Category.id_comp]
      rfl
  map_comp f g := by
    apply ext
    · simp
    · intro i
      rw [Category.assoc, sub_q, sub_q]
      change val _ _ _ _ (f.sub (g.at_ i)) = _
      rcases g.at_ i with (_|j)|_ <;> simp [val, Ar.Subst.sub, sub_q]

end Frame

/-- Standard reader with specified endpoints. At the empty context, reads as B
with identity projection definitionally. -/
@[instance_reducible] def std (a z : B ⟶ X) : Reader B X where
  a := a
  z := z
  read := Frame.read a z
  p n := (frames B X n).p
  q n := (frames B X n).q
  map_p := Frame.sub_p a z
  map_q := Frame.sub_q a z
  zero := (inferInstance : IsIso (𝟙 B))
  step n := by
    change IsIso (fork (Frame.sub a z (drop n)) (snd _ X))
    erw [Frame.sub_drop, fork_id]
    infer_instance

end Reader

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar
