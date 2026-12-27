module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bimod.Map
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Basic

/-!
# Edge action on a sheaf

We express the motion of **all** section spaces of a sheaf as one
endomorphism after extending to the square-zero extension Delta.
`θ.act r` is the edge action read at a representative section space.
`θ.Respects φ f` says the actions θ and φ commute with the Sat map f.
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open _root_.CategoryTheory CategoryTheory Limits SharedCat

universe h
variable {I : Type*} [Finite I] [LinearOrder I]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {P Q : Type*} [Category.{h} P] [Category.{h} Q]
  [Preadditive P] [Preadditive Q]
variable {X Y Z : Sh I T (Obj P)} {t t' d e : T} {x y : P}

section ViaPush

variable (F : P ⥤ Q) [F.Additive]

lemma RepBy.viaPush_nat (r : RepAt X t x) (s : RepAt Y t y) (f : X ⟶ Y) :
    (r.viaPush F).send (s.viaPush F) ((Γmap ((Sh.push (Obj.change F)).map f)).app t) =
      F.map (r.send s ((Γmap f).app t)) :=
  Txn.viaTxn_send _ _ _ _ ((Txn.natRel_push _ f) t)

lemma RepBy.viaPush_le (r : RepAt X t x) (s : RepAt X t' y) (h : t ≤ t') :
    (r.viaPush F).send (s.viaPush F) ((Γ _).map (homOfLE h)) =
      F.map (r.send s ((Γ _).map (homOfLE h))) :=
  Txn.viaTxn_send _ _ _ _ ((Txn.push _ _).naturality h)

end ViaPush

variable {B : Bimod.{h} P}

/-- Edge action on a sheaf in the observation category of P. -/
@[ext]
structure Theta (B : Bimod.{h} P) (X : Sh I T (Obj P)) where
  hom : (Sh.push (Obj.change B.inc)).obj X ⟶ (Sh.push (Obj.change B.inc)).obj X
  kernel : (Sh.push (Obj.change B.proj)).map hom = 0

namespace Theta

variable (θ : Theta B X) (φ : Theta B Y)

def act (r : RepAt X t x) : B.Hom x x :=
  ((r.viaPush B.inc).send (r.viaPush B.inc) ((Γmap θ.hom).app t)).2

lemma send (r : RepAt X t x) :
    (r.viaPush B.inc).send (r.viaPush B.inc) ((Γmap θ.hom).app t) =
      B.edge (θ.act r) := by
  refine Prod.ext ?_ rfl
  change B.proj.map _ = (0 : x ⟶ x)
  rw [← RepBy.viaPush_nat, θ.kernel]
  simp

lemma act_le (r : RepAt X t x) (s : RepAt X t' y) (h : t ≤ t') :
    B.Equivar (r.send s ((Γ _).map (homOfLE h))) (θ.act r) (θ.act s) := by
  rw [Bimod.Equivar,B.square_iff,← RepBy.viaPush_le, ← θ.send, ← θ.send,
      ← RepBy.send_comp, ← RepBy.send_comp, (Γmap _).naturality]

lemma act_cmp (r : RepAt X t x) (s : RepAt X t y) :
    B.Equivar (r.cmp s).hom (θ.act r) (θ.act s) := by
  simpa [RepBy.cmp] using θ.act_le r s le_rfl

/-- Naturality along a map. -/
def Natural (f : X ⟶ Y) : Prop :=
  θ.hom ≫ (Sh.push (Obj.change B.inc)).map f = (Sh.push (Obj.change B.inc)).map f ≫ φ.hom

/-- Commutation with a Sat map. -/
def Respects (f : Sat X Y d) : Prop :=
  (f.push (Obj.change B.inc)).prepend θ.hom = (f.push (Obj.change B.inc)).append φ.hom

section
omit [Finite I] [LinearOrder I]

lemma respects_app (f : Sat X Y d) :
    θ.Respects φ f ↔ ∀ t u (h : t + d ≤ u),
      θ.hom.app t ≫ (f.push (Obj.change B.inc)).app t u h =
        (f.push (Obj.change B.inc)).app t u h ≫ φ.hom.app u :=
  ⟨fun h t u ht => congrArg (fun x => x.app t u ht) h, fun h => by apply Sat.ext; exact h⟩

lemma respects_ofNat (f : X ⟶ Y) : θ.Respects φ (.ofNat f) ↔ θ.Natural φ f := by
  let g := (Sh.push (Obj.change B.inc)).map f
  have e : (Sat.ofNat f).push (Obj.change B.inc) = .ofNat g := by
    apply Sat.ext
    intro t u h
    apply NatTrans.ext; funext c
    rw [Sat.push_app, Sat.ofNat_app, Sat.ofNat_app, Functor.whiskerRight_app,
      NatTrans.comp_app, NatTrans.comp_app, Functor.map_comp]
    rfl
  rw [respects_app, e]
  simp only [Sat.ofNat_app]
  constructor
  · intro h
    unfold Natural
    apply NatTrans.ext; funext t
    simpa using h t t (add_zero t).le
  · intro h t u _
    rw [← Category.assoc, ← NatTrans.comp_app, h, NatTrans.comp_app,
      Category.assoc, ← φ.hom.naturality, Category.assoc]

def view (t : T) (c : Chart I) :
    (Obj.change B.inc).obj ((X.obj t).obj c) ⟶ (Obj.change B.inc).obj ((X.obj t).obj c) :=
  (θ.hom.app t).app c

lemma respects_chart (f : Sat X Y d) :
    θ.Respects φ f ↔ ∀ t u (h : t + d ≤ u) c,
      θ.view t c ≫ (Obj.change B.inc).map ((f.app t u h).app c) =
        (Obj.change B.inc).map ((f.app t u h).app c) ≫ φ.view u c := by
  rw [respects_app]
  exact ⟨fun h _ _ _ c => NatTrans.congr_app (h ..) c, fun h _ _ _ =>
    NatTrans.ext (funext (h _ _ _))⟩

omit [AddCommGroup T] [IsOrderedAddMonoid T] in
@[simp] lemma Natural.id : θ.Natural θ (𝟙 _) := by simp [Natural]

variable {θ φ} {ψ : Theta B Z}

omit [AddCommGroup T] [IsOrderedAddMonoid T] in
lemma Natural.comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : θ.Natural φ f) (hg : φ.Natural ψ g) : θ.Natural ψ (f ≫ g) := by
  rw [Natural, Functor.map_comp, ← Category.assoc, hf, Category.assoc, hg, Category.assoc]

omit [AddCommGroup T] [IsOrderedAddMonoid T] in
lemma Natural.symm {i : X ≅ Y} (hi : θ.Natural φ i.hom) : φ.Natural θ i.inv := by
  rw [Natural, ← cancel_epi ((Sh.push _).map i.hom), ← Category.assoc, ← hi, Category.assoc]
  simp

namespace Respects

variable {f f' : Sat X Y d}

@[reassoc]
lemma chart (hf : θ.Respects φ f) (t u) (h : t + d ≤ u) (c) :
    θ.view t c ≫ (Obj.change B.inc).map ((f.app t u h).app c) =
      (Obj.change B.inc).map ((f.app t u h).app c) ≫ φ.view u c :=
  (respects_chart ..).mp hf ..

@[simp] lemma id (θ : Theta B X) : θ.Respects θ (.id _) := by
  rw [← Sat.ofNat_id, respects_ofNat]
  simp

@[simp] lemma zero (θ : Theta B X) (φ : Theta B Y) : θ.Respects φ (0 : Sat X Y d) := by
  simp [respects_chart]

lemma add (hf : θ.Respects φ f) (hg : θ.Respects φ f') :
    θ.Respects φ (f + f') := by
  simp [respects_chart, Preadditive.comp_add, Preadditive.add_comp, hf.chart, hg.chart]

lemma neg (hf : θ.Respects φ f) : θ.Respects φ (-f) := by simp [respects_chart, hf.chart]

lemma sub (hf : θ.Respects φ f) (hg : θ.Respects φ f') : θ.Respects φ (f - f') :=
  sub_eq_add_neg f f' ▸ hf.add hg.neg

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Sat X Y d}
    (h : ∀ i ∈ s, θ.Respects φ (f i)) :
    θ.Respects φ (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) (zero ..) h

lemma relax (hf : θ.Respects φ f) (h : d ≤ e) : θ.Respects φ (f.relax h) := by
  simp [respects_chart, hf.chart]

lemma comp {g : Sat Y Z e} (hf : θ.Respects φ f) (hg : φ.Respects ψ g) :
    θ.Respects ψ (f.comp g) := by
  simp [respects_chart, Sat.comp_app', hf.chart_assoc, hg.chart]

end Respects
end

lemma equivar_sat_iff (r : RepAt X t x) (s : RepAt Y t' y)
    (f : Sat X Y d) (h : t + d ≤ t') :
    B.Equivar (r.send s (f.Γ.app t t' h)) (θ.act r) (φ.act s) ↔
      ((f.push (Obj.change B.inc)).prepend θ.hom).Γ.app t t' h =
        ((f.push (Obj.change B.inc)).append φ.hom).Γ.app t t' h := by
  rw [Bimod.Equivar,B.square_iff,← RepBy.viaPush_sat, ← θ.send, ← φ.send,
      ← RepBy.send_comp, ← RepBy.send_comp, RepBy.send_inj, Sat.Γ_append, Sat.Γ_prepend]
  rfl

lemma equivar_nat_iff (r : RepAt X t x) (s : RepAt Y t y) (f : X ⟶ Y) :
    B.Equivar (r.send s ((Γmap f).app t)) (θ.act r) (φ.act s) ↔
      (Γmap (θ.hom ≫ (Sh.push (Obj.change B.inc)).map f)).app t =
        (Γmap ((Sh.push (Obj.change B.inc)).map f ≫ φ.hom)).app t := by
  rw [Bimod.Equivar,B.square_iff,← RepBy.viaPush_nat, ← θ.send, ← φ.send,
      ← RepBy.send_comp, ← RepBy.send_comp, RepBy.send_inj]
  simp

variable {θ φ}

lemma Respects.act {f : Sat X Y d} (hf : θ.Respects φ f)
    (r : RepAt X t x) (s : RepAt Y t' y) (h : t + d ≤ t') :
    B.Equivar (r.send s (f.Γ.app t t' h)) (θ.act r) (φ.act s) := by
  rw [equivar_sat_iff, hf]

lemma Natural.act {f : X ⟶ Y} (hf : θ.Natural φ f)
    (r : RepAt X t x) (s : RepAt Y t y) :
    B.Equivar (r.send s ((Γmap f).app t)) (θ.act r) (φ.act s) := by
  rw [equivar_nat_iff, hf]

/-! ## Restriction in twists -/

section
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable (θ)

/-- Restriction in twists. -/
def pre (F : U ⥤ T) : Theta B (F ⋙ X) where
  hom := Functor.whiskerLeft F θ.hom
  kernel := by
    apply NatTrans.ext
    funext u
    exact NatTrans.congr_app θ.kernel (F.obj u)

lemma act_pre (F : U ⥤ T) {u : U} (r : RepAt (F ⋙ X) u x) :
    (θ.pre F).act r = θ.act (t := F.obj u) r := by rfl

end

end Theta
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
