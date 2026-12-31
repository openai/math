module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Easel.EaselMethod
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Palm

/-!
# Simplicial module of sector slots

Lifted labels consist of a color C (here: an entire tile)
and an integer winding. Choose a probing system, directed
for each labeled face. At a larger face a probe lies below
some probe for the smaller labeled face.

All slots as actual subspaces of the full probe product.
Use family cochains with full-tape indices and a locality
condition. This gives evaluation and deck action without
transport of coefficients.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open Function Finset DC
open scoped Classical

/-- A tuple of lifted colors. -/
abbrev Tape (C : Type) := ℕ → C × ℤ

section
variable {C : Type}

def baseColor (u : Tape C) (i) := (u i).1

def wind (n : ℤ) (u : Tape C) : Tape C := fun i => ((u i).1, (u i).2 + n)

@[simp] theorem baseColor_wind (n : ℤ) (u : Tape C) :
    baseColor (wind n u) = baseColor u := rfl

@[simp] theorem wind_zero (u : Tape C) : wind 0 u = u :=
  funext fun _ => Prod.ext rfl (add_zero _)

theorem wind_twice (m n : ℤ) (u : Tape C) : wind n (wind m u) = wind (m+n) u :=
  funext fun _ => Prod.ext rfl (add_assoc ..)

end

/-- Componentwise agreement. -/
def Match {C : Type} (s : Finset ℕ) (u v : ℕ → C) : Prop := ∀ i ∈ s, u i = v i

namespace Match
variable {C : Type} {s t : Finset ℕ} {u v w : ℕ → C}

@[refl] theorem refl (u : ℕ → C) : Match s u u := fun _ _ => rfl

theorem symm (h : Match s u v) : Match s v u := fun _ hi => (h _ hi).symm

theorem trans (h : Match s u v) (g : Match s v w) : Match s u w :=
  fun _ hi => (h _ hi).trans (g _ hi)

theorem sub (h : Match s u v) (a : t ⊆ s) : Match t u v := fun _ hi => h _ (a hi)

theorem base {u v : Tape C} (h : Match s u v) : Match s (baseColor u) (baseColor v) :=
  fun _ hi => congrArg Prod.fst (h _ hi)

theorem wind {u v : Tape C} (h : Match s u v) (n : ℤ) : Match s (wind n u) (wind n v) := by
  intro i hi
  unfold Punct.wind; rw [h i hi]

end Match

/-- Within the chosen simplex. -/
def InPlay (J : Finset ℕ) {h} (D : ShortFan h) := D.val.face ⊆ J

theorem InPlay.up {J h} {D E : ShortFan h} (k : InPlay J D) (a : D ≤ E) : InPlay J E :=
  a.1.trans k

theorem InPlay.face {J h} {D : ShortFan h} (k : InPlay J D) : Face J D.val.face :=
  ⟨⟨_,D.val.rooted⟩,k⟩

/-- Raw lens data: sector projections and probes. -/
structure Lens {R : Type} [Ring R] (J : Finset ℕ) (C : Type) {h : ℝ}
    (G : Germ R h) where
  proj (u : ℕ → C) (D : ShortFan h) : G.val D →ₗ[R] G.val D
  proj_congr {D : ShortFan h} {u v} (k : InPlay J D) (m : Match D.val.face u v) :
    proj u D = proj v D
  factor {D E : ShortFan h} (u) (k : InPlay J D) (a : D ≤ E) (x) :
    proj u D (G.res a (proj u E x)) = proj u D (G.res a x)
  probe (s : Finset ℕ) (u : Tape C) (D : ShortFan h) : Prop
  face {s u D} : probe s u D → D.val.face = s
  localize {s} {u v : Tape C} (m : Match s u v) : probe s u = probe s v
  periodic (s n u) : probe s (wind n u) = probe s u
  join {s} (k : Face J s) {u D E} : probe s u D → probe s u E →
    ∃ F, probe s u F ∧ D ≤ F ∧ E ≤ F
  extend {s t} (k : Face J s) (l : Face J t) (a : s ⊆ t) {u D} : probe t u D →
    ∃ E, probe s u E ∧ D ≤ E

namespace Lens

variable {R : Type} [Ring R] {J : Finset ℕ} {C : Type} {h : ℝ}
  {G : Germ R h} (L : Lens J C G)
  {s t r : Finset ℕ} {u v : Tape C} {D E : ShortFan h}

theorem play (k : Face J s) (p : L.probe s u D) : InPlay J D :=
  (L.face p).le.trans k.sub

theorem idemp (k : InPlay J D) (u x) : L.proj u D (L.proj u D x) = L.proj u D x := by
  simpa using L.factor u k le_rfl x

abbrev e (u : Tape C) := L.proj (baseColor u)

theorem agree (k : Face J s) (p : L.probe s u D) (m : Match s u v) :
    L.e u D = L.e v D :=
  L.proj_congr (L.play k p) ((L.face p).symm ▸ m.base)

abbrev Table (G : Germ R h) := (D : ShortFan h) → G.val D

/-- Slot entries: supported on probes, compatible by
restriction followed by projection. -/
structure Entry (s : Finset ℕ) (u : Tape C) (x : Table G) : Prop where
  off {D : ShortFan h} : ¬L.probe s u D → x D = 0
  read {D E : ShortFan h} (p : L.probe s u D) (q : L.probe s u E) (a : D ≤ E) :
    L.e u D (G.res a (x E)) = x D

def slot (s : Finset ℕ) (u : Tape C) : Submodule R (Table G) where
  carrier := {x | L.Entry s u x}
  zero_mem' := ⟨fun _ => rfl, fun _ _ _ => by simp⟩
  add_mem' := by
    rintro x y (hx : L.Entry ..) (hy : L.Entry ..)
    exact ⟨fun n => by simp [hx.off n, hy.off n],
      fun p q a => by simp [hx.read p q a,hy.read p q a]⟩
  smul_mem' := by
    rintro c x (hx : L.Entry ..)
    exact ⟨fun n => by simp [hx.off n], fun p q a => by simp [hx.read p q a]⟩

theorem entry (x : L.slot s u) : L.Entry s u x := x.prop

theorem slot_ext {x y : L.slot s u}
    (g : ∀ D, L.probe s u D → x.val D = y.val D) : x = y := by
  ext D
  by_cases p : L.probe s u D
  · exact g D p
  rw [(L.entry x).off p,(L.entry y).off p]

theorem fixed (x : L.slot s u) (D) : L.e u D (x.val D) = x.val D := by
  by_cases p : L.probe s u D
  · simpa using (L.entry x).read p p le_rfl
  · rw [(L.entry x).off p,map_zero]

theorem transport (k : Face J s) (m : Match s u v) :
    L.slot s u ≤ L.slot s v := by
  rintro x (hx : L.Entry ..)
  have g := L.localize m
  exact ⟨fun n => hx.off (g.symm ▸ n),
    fun p q a => by rw [L.agree k p m.symm,hx.read (g.symm ▸ p) (g.symm ▸ q)]⟩

theorem rotate (s n u) : L.slot s (wind n u) ≤ L.slot s u := by
  rintro x (hx : L.Entry ..)
  exact ⟨fun n => hx.off ((L.periodic ..).symm ▸ n),
    fun p q a => hx.read ((L.periodic ..).symm ▸ p) ((L.periodic ..).symm ▸ q) a⟩

theorem arr_exists (a : s ⊆ t) (k : Face J s) (l : Face J t)
    (x : L.slot s u) :
    ∃ y : L.slot t u, ∀ D E, L.probe t u D → L.probe s u E → ∀ b : D ≤ E,
      y.val D = L.e u D (G.res b (x.val E)) := by
  have ex (D) : ∃ z : G.val D, (¬L.probe t u D → z = 0) ∧
      ∀ E, L.probe t u D → L.probe s u E → ∀ b : D ≤ E, z = L.e u D (G.res b (x.val E)) := by
    by_cases p : L.probe t u D
    · obtain ⟨E,q,b⟩ := L.extend k l a p
      refine ⟨L.e u D (G.res b (x.val E)), fun n => (n p).elim, fun F _ r c => ?_⟩
      obtain ⟨H,hH,e,f⟩ := L.join k q r
      rw [← (L.entry x).read q hH e, ← (L.entry x).read r hH f]
      unfold Lens.e
      rw [L.factor _ (L.play l p),L.factor _ (L.play l p),G.res_res,G.res_res]
    · exact ⟨0,fun _ => rfl, fun _ g => (p g).elim⟩
  choose y off read using ex
  refine ⟨⟨y,show L.Entry .. from ⟨fun n => off _ n,?_⟩⟩,read⟩
  intro D E p q b
  obtain ⟨F,r,c⟩ := L.extend k l a q
  rw [read D F p r (b.trans c),read E F q r c]
  unfold e
  rw [L.factor _ (L.play l p),G.res_res]

def arr (u : Tape C) (a : s ⊆ t) (k : Face J s) (l : Face J t) :
    L.slot s u →ₗ[R] L.slot t u where
  toFun x := (L.arr_exists a k l x).choose
  map_add' x y := by
    refine L.slot_ext (fun D p => ?_)
    obtain ⟨E,q,b⟩ := L.extend k l a p
    have e z := (L.arr_exists a k l z).choose_spec D E p q b
    simp only [Submodule.coe_add,Pi.add_apply]
    rw [e (x+y),e x,e y]; simp
  map_smul' c x := by
    refine L.slot_ext (fun D p => ?_)
    obtain ⟨E,q,b⟩ := L.extend k l a p
    have e z := (L.arr_exists a k l z).choose_spec D E p q b
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply]
    rw [e (c • x),e x]; simp

theorem arr_read (a : s ⊆ t) (k l x)
    (p : L.probe t u D) (q : L.probe s u E) (b : D ≤ E) :
    (L.arr u a k l x).val D = L.e u D (G.res b (x.val E)) :=
  (L.arr_exists a k l x).choose_spec D E p q b

/-- Restrict to a fixed tape. -/
@[instance_reducible]
def line (u : Tape C) : Easel R J where
  obj s _ := Ob.of R (L.slot s u)
  arr := L.arr u
  self k x := L.slot_ext (fun _ p => by
    rw [L.arr_read _ k k x p p le_rfl,G.res_self,L.fixed])
  paste a b k l m x := by
    refine L.slot_ext (fun D p => ?_)
    obtain ⟨E,q,d⟩ := L.extend l m b p
    obtain ⟨F,r,h⟩ := L.extend k l a q
    rw [L.arr_read b l m _ p q d,L.arr_read a k l x q r h,
      L.arr_read _ k m x p r (d.trans h)]
    unfold e
    rw [L.factor _ (L.play m p),G.res_res]

/-- Families, pointwise on lifted tapes. -/
def family (s : Finset ℕ) : Submodule R (∀ u, L.slot s u) where
  carrier := {x | ∀ u v, Match s u v → (x u).val = (x v).val}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun hx hy u v m => by simp [hx u v m,hy u v m]
  smul_mem' := fun c _ hx u v m => by simp [hx u v m]

def eval (s u) : L.family s →ₗ[R] L.slot s u where
  toFun x := x.val u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eval_match (m : Match s u v) (x) : (L.eval s u x).val = (L.eval s v x).val :=
  x.prop u v m

def familyMap (a : s ⊆ t) (k : Face J s) (l : Face J t) :
    L.family s →ₗ[R] L.family t :=
  (LinearMap.pi (fun u => (L.arr u a k l).comp (L.eval s u))).codRestrict _ (by
    intro x u v m
    let y (u) := L.arr u a k l (L.eval s u x)
    change (y u).val = (y v).val
    funext D
    by_cases p : L.probe t u D
    · obtain ⟨E,q,b⟩ := L.extend k l a p
      unfold y
      rw [L.arr_read a k l _ p q b,L.agree l p m,L.eval_match (m.sub a)]
      exact (L.arr_read a k l _ (L.localize m ▸ p) (L.localize (m.sub a) ▸ q) b).symm
    · rw [(L.entry (y u)).off p,(L.entry (y v)).off (L.localize m ▸ p)])

theorem family_ext {x y : L.family s} (q : ∀ u, L.eval s u x = L.eval s u y) : x = y :=
  Subtype.ext (funext q)

@[instance_reducible]
def stage : Easel R J where
  obj s _ := Ob.of R (L.family s)
  arr := L.familyMap
  self k x := L.family_ext (fun u => (L.line u).self k (L.eval _ u x))
  paste a b k l m x :=
    L.family_ext (fun u => (L.line u).paste a b k l m (L.eval _ u x))

def restrictLine (u) : L.stage.Pipe (L.line u) where
  app s _ := L.eval s u
  comm _ _ _ _ := rfl

/-- Evaluate family entries at a probe. -/
def read (s) (u : Tape C) (D) : L.family s →ₗ[R] G.val D where
  toFun x := (L.eval s u x).val D
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_ext {x y : L.family s}
    (g : ∀ u D, L.probe s u D → L.read s u D x = L.read s u D y) : x = y :=
  L.family_ext (fun u => L.slot_ext (g u))

theorem read_match (m : Match s u v) (D x) : L.read s u D x = L.read s v D x :=
  congrFun (L.eval_match m x) D

theorem read_arr (a : s ⊆ t) (k l x)
    (p : L.probe t u D) (q : L.probe s u E) (b : D ≤ E) :
    L.read t u D (L.stage.arr a k l x) = L.e u D (G.res b (L.read s u E x)) :=
  L.arr_read a k l _ p q b

theorem read_res (p : L.probe s u D) (q : L.probe s u E) (b : D ≤ E) (x) :
    L.e u D (G.res b (L.read s u E x)) = L.read s u D x :=
  (L.entry (L.eval s u x)).read p q b

theorem read_fixed (s u D x) : L.e u D (L.read s u D x) = L.read s u D x :=
  L.fixed (L.eval s u x) _

def panorama : Easel.Panorama L.stage L.line where
  eval := L.restrictLine
  sep _ hx := L.family_ext hx
  match_zero {s _ x _ _} m hx := Subtype.ext ((L.eval_match m x).trans (congrArg Subtype.val hx))
  cover {s k} b y := by
    let c (u : Tape C) : Tape C := fun i => if i ∈ s then u i else b i
    have m (u) : Match s (c u) u := fun _ hi => ite_eq_left hi
    let x (u) : L.slot s u := ⟨(y (c u)).val,L.transport k (m u) (y _).prop⟩
    have hx : x ∈ L.family s := by
      intro u v muv
      have e : c u = c v := by
        funext i; unfold c; split; exact muv i ‹_›; rfl
      exact congrArg (fun w => (y w).val) e
    refine ⟨⟨x,hx⟩, fun u hu => ?_⟩
    have e : c u = u := by funext i; unfold c; split; rfl; exact (hu i ‹_›).symm
    exact Subtype.ext (congrArg (fun w => (y w).val) e)

theorem profile [Nonempty C] {W : Ob R}
    (h : ∀ u, Easel.Calculation W (L.line u)) : Easel.Profile W L.stage.whole #J :=
  L.panorama.profile h

/-- Deck shifts reindex families. -/
def deck (n : ℤ) (s) : L.family s →ₗ[R] L.family s :=
  (LinearMap.pi (fun u => (Submodule.inclusion (L.rotate s n u)).comp
    (L.eval s (wind n u)))).codRestrict _ (fun x _ _ m => L.eval_match (m.wind _) x)

theorem read_deck (s u D n x) : L.read s u D (L.deck n s x) = L.read s (wind n u) D x :=
  rfl

theorem deck_zero (s x) : L.deck 0 s x = x :=
  L.read_ext (fun _ _ _ => by rw [L.read_deck,wind_zero])

theorem deck_twice (s x m n) : L.deck m s (L.deck n s x) = L.deck (m+n) s x :=
  L.read_ext (fun _ _ _ => by rw [L.read_deck,L.read_deck,L.read_deck,wind_twice])

theorem deck_arr (a : s ⊆ t) (k l x n) :
    L.stage.arr a k l (L.deck n s x) = L.deck n t (L.stage.arr a k l x) := by
  refine L.read_ext (fun u D p => ?_)
  obtain ⟨E,q,b⟩ := L.extend k l a p
  rw [L.read_arr a k l _ p q b,L.read_deck,L.read_deck]
  exact (L.read_arr a k l x ((L.periodic ..).symm ▸ p) ((L.periodic ..).symm ▸ q) b).symm

def difference (X : Ob R) (f : X →ₗ[R] X) := f - LinearMap.id

def diff : L.stage.Pipe L.stage where
  app s k := difference (L.stage.obj s k) (L.deck 1 s)
  comm a k l x := by
    change L.stage.arr a k l (L.deck 1 _ x - x) = L.deck 1 _ _ - L.stage.arr a k l x
    rw [map_sub,L.deck_arr]

theorem read_diff (s u D k x) :
    L.read s u D (L.diff.app s k x) = L.read s (wind 1 u) D x - L.read s u D x :=
  map_sub (L.read s u D) (L.deck 1 s x) x

private theorem translates (X : Ob R) (f : ℤ → (X →ₗ[R] X))
    (id : ∀ x, f 0 x = x) (twice : ∀ x m n, f m (f n x) = f (m+n) x) (x : X) :
    ∃ z : ℤ → X, ∀ j, f 1 (z (j+1)) - z j = x := by
  let g : Equiv.Perm (X) :=
    { toFun := fun y => f (-1) (x + y)
      invFun := fun y => f 1 y - x
      left_inv := fun y => by dsimp only; rw [twice]; simp [id]
      right_inv := fun y => by dsimp only; rw [add_sub_cancel,twice]; simp [id] }
  refine ⟨fun j => (g ^ j) 0, fun j => ?_⟩
  dsimp only
  rw [add_comm j, zpow_add, zpow_one, Equiv.Perm.mul_apply]
  change f 1 (f (-1) _) - _ = x
  rw [twice]; simp [id]

theorem diff_surj (s k) : Surjective (L.diff.app s k) := by
  intro x
  obtain ⟨z,hz⟩ := translates (L.stage.obj s k) (fun n => L.deck n s)
    (L.deck_zero s) (L.deck_twice s) x
  obtain ⟨i,hi⟩ := k.ne
  let y : L.family s := ⟨fun u => L.eval s u (z (u i).2),fun u v m =>
    (L.eval_match m _).trans (congrArg (fun q => (L.eval s v (z q)).val)
      (congrArg Prod.snd (m i hi)))⟩
  have hy (u D) : L.read s u D y = L.read s u D (z (u i).2) := rfl
  refine ⟨y,L.read_ext (fun u D _ => ?_)⟩
  rw [L.read_diff, hy, hy, ← L.read_deck, ← map_sub]
  exact congrArg (L.read s u D) (hz _)

theorem diff_zero (s k x) : L.diff.app s k x = 0 ↔ L.deck 1 s x = x :=
  sub_eq_zero (a := L.deck 1 s x) (b := x)

theorem invariant (s k x) (hx : L.diff.app s k x = 0) (n : ℤ) : L.deck n s x = x := by
  have h := (L.diff_zero _ _ _).mp hx
  induction n using Int.induction_on with
  | zero => exact L.deck_zero ..
  | succ n ih => rw [← L.deck_twice,h,ih]
  | pred n ih =>
    rw [← h, L.deck_twice, sub_add_cancel,ih,h]

end Lens

namespace Easel.Pipe

variable {R : Type} [Ring R] {J : Finset ℕ} {A B : Easel R J} (f : A.Pipe B)

@[instance_reducible]
def kernel : Easel R J where
  obj s k := Ob.of _ (f.app s k).ker
  arr a k l := (A.arr a k l).restrict (fun x h =>
    LinearMap.mem_ker.mpr (by rw [← f.comm,LinearMap.mem_ker.mp h,map_zero]))
  self k x := Subtype.ext (A.self k x.val)
  paste a b k l m x := Subtype.ext (A.paste a b k l m x.val)

def embed : f.kernel.Pipe A where
  app s k := (f.app s k).ker.subtype
  comm _ _ _ _ := rfl

theorem short_kernel (h : ∀ s k, Surjective (f.app s k)) :
    Short f.embed.whole f.whole :=
  Short.ofSES (f.embed.ses f (fun _ _ =>
    ⟨Subtype.val_injective, fun x => ⟨fun e => ⟨⟨x,e⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.prop⟩, h _ _⟩))

end Easel.Pipe

namespace Lens

variable {R : Type} [Ring R] {J : Finset ℕ} {C : Type} {h : ℝ}
  {G : Germ R h} (L : Lens J C G)
  {s t r : Finset ℕ} {u v : Tape C} {D E : ShortFan h}

/-- The deck-invariant families. -/
abbrev fixedStage := L.diff.kernel

theorem short : Short L.diff.embed.whole L.diff.whole :=
  L.diff.short_kernel L.diff_surj

end Lens
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
