module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Token
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Here
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Affine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Image

/-!
# The geometric input, symmetries and edge units
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge

open CategoryTheory AlgebraicGeometry BSD.Common BSD.Plate Polar
open scoped BSD.Common.Analytic

variable {D t : ℕ} [NeZero D]

/-- The scalar function of a unit. -/
def ufn {X : Sch ℚ} (u : X ⟶ (GS.Gm ℚ).space) (x : X.pt here) : ℂ :=
  (Additive.toMul (u.app here x)).val

lemma ufn_ne {X : Sch ℚ} (u : X ⟶ (GS.Gm ℚ).space) (x : X.pt here) :
    ufn u x ≠ 0 :=
  (Additive.toMul (u.app here x)).ne_zero

/-- The geometry input for constructing symbols. The chart target scene is
written abstractly here; the symbols theorem will specialize to analytification. -/
structure Family (X : QP ℚ) {B : Scene (X.pt here)} (b : Book D t B) where
  dim : X.Dim (t+1)
  transforms : ∀ (C : Fin t → Fin t → ℤ) (P : Fin t → Tile D), ∃ f : X ⟶ X,
    ∀ M (z : ℂ) x y, 0 < z.im →
      (∀ i, positions y i = tracePt (C i) (P i) M (z,x)) →
      f.pt here (b.ch M (z,x)) = b.ch M (z,y)
  W : Fin 2 → Label D → ℂ → Tor → ℂ
  frame : ∀ k M, Frame (spot M (axis D k)) (W k M)
  alg : ∀ (k : Fin 2) (v : Fin t → ℤ) (P : Tile D) {U : QP ℚ} (f : U ⟶ X),
    (∀ y M (x : Plane t), 0 < x.1.im → f.pt here y = b.ch M x →
      ord (spot M (axis D k)) (tracePt v P M x) = 0) →
    ∃ u : U.space ⟶ (GS.Gm ℚ).space, ∀ y M (x : Plane t), 0 < x.1.im →
      f.pt here y = b.ch M x → ufn u y = W k M x.1 (tracePt v P M x)

omit [NeZero D] in
theorem position_eq {Z : Type} [TopologicalSpace Z] {B : Scene Z} (b : Book D t B)
    (hD : 4 ≤ D) {M : Label D} {z : ℂ} (hz : 0 < z.im) {x y : Fiber t} :
    b.ch M (z,x) = b.ch M (z,y) ↔ positions x = positions y := by
  rw [b.fiber_eq hD hz, eq_comm (a := positions x), ←sub_eq_zero, ←map_sub, positions_eq_zero]
  simp only [sub_eq_iff_eq_add']

theorem qp_ext_here {X Y : QP ℚ} {u v : X ⟶ Y}
    (h : ∀ x, u.pt here x = v.pt here x) : u = v := by
  apply QP.hom_ext
  apply Sch.bc_injective_ff (ff_field here)
  change (u.bc here).hom = (v.bc here).hom
  have := SmoothIntegral.reduced (X.bc here).space.scheme.hom
  exact Sch.hom_ext_ac h

namespace Family

variable {X : QP ℚ} {B : Scene (X.pt here)} {b : Book D t B}
variable (fam : Family X b)

/-- Algebraic action of the signed permutation-translation group. -/
def spin (g : Swirl D t) : X ⟶ X :=
  (fam.transforms g.rot.mat g.shift).choose

theorem spin_ch (g : Swirl D t) (M : Label D) {z : ℂ} (hz : 0 < z.im) {x y : Fiber t}
    (e : positions y = g.apply M (positions x)) :
    (fam.spin g).pt here (b.ch M (z,x)) = b.ch M (z,y) := by
  apply (fam.transforms g.rot.mat g.shift).choose_spec M z x y hz
  intro i
  rw [e, Swirl.apply, Pi.add_apply, Signed.on_mat]
  rfl

@[simp] theorem spin_one : fam.spin 1 = 𝟙 X := by
  refine qp_ext_here fun q => ?_
  obtain ⟨M,⟨z,x⟩,hz,rfl⟩ := b.onto q
  exact fam.spin_ch 1 M hz (by simp)

theorem spin_mul (g h : Swirl D t) :
    fam.spin (g*h) = fam.spin h ≫ fam.spin g := by
  refine qp_ext_here fun q => ?_
  change _ = (fam.spin g).pt here ((fam.spin h).pt here q)
  obtain ⟨M,⟨z,x⟩,hz,rfl⟩ := b.onto q
  obtain ⟨y,hy⟩ := positions_surjective (h.apply M (positions x))
  obtain ⟨u,hu⟩ := positions_surjective (g.apply M (positions y))
  rw [fam.spin_ch h M hz hy, fam.spin_ch g M hz hu]
  exact fam.spin_ch _ M hz (by rw [Swirl.apply_mul, ←hy]; exact hu)

instance spin_iso (g : Swirl D t) : IsIso (fam.spin g) :=
  ⟨fam.spin g⁻¹, by rw [←spin_mul]; simp, by rw [←spin_mul]; simp⟩

/-- Signed permutation part. -/
def turn (s : Signed t) : X ⟶ X := fam.spin (Signed.embed D s)

theorem turn_ch (s : Signed t) (M : Label D) {x : Plane t} (hx : 0 < x.1.im) :
    (fam.turn s).pt here (b.ch M x) = b.ch M (s.page x) :=
  fam.spin_ch _ M hx (s.emb_apply M x.2).symm

/-! ### The mirror complement -/

theorem exists_open : ∃ V : X.space.OpenSub,
    ∀ {K : Type} [Field K] (r : ℚ →+* K) (x : X.space.pt r),
      V.contains x ↔ ∀ g, Swirl.sign g = -1 → (fam.spin g).hom.app r x ≠ x := by
  let I := {g : Swirl D t // Swirl.sign g = -1}
  let q := X.diagonal.hom
  let A (i : I) := (QP.prodLift (fam.spin i.val) (𝟙 X)).hom
  let Z (i : I) : Set X.space.scheme.left := (A i).scheme.left ⁻¹' Set.range q.scheme.left
  have h : IsClosed (⋃ i, Z i) :=
    isClosed_iUnion_of_finite fun i =>
      q.scheme.left.isClosedEmbedding.isClosed_range.preimage (A i).scheme.left.continuous
  refine ⟨.ofOpens ⟨_, h.isOpen_compl⟩, ?_⟩
  intro K _ r x
  rw [Sch.OpenSub.contains_local, Sch.OpenSub.opens_ofOpens]
  change (¬ X.space.support x ∈ ⋃ i, Z i) ↔ _
  have e (i : I) : X.space.support x ∈ Z i ↔ (fam.spin i.val).hom.app r x = x := by
    unfold Z
    rw [Set.mem_preimage, ← Sch.support_app, ← Sch.range_app_field]
    change (∃ y, (y,y) = ((fam.spin i.val).hom.app r x, x)) ↔ _
    exact ⟨fun ⟨_,hy⟩ => (Prod.mk.inj hy).1.symm.trans (Prod.mk.inj hy).2,
      fun he => ⟨x, Prod.ext he.symm rfl⟩⟩
  simp only [Set.mem_iUnion, e, not_exists]
  exact ⟨fun h g sg => h ⟨g,sg⟩, fun h i => h _ i.property⟩

def core : X.space.OpenSub := fam.exists_open.choose

lemma core_contains {K : Type} [Field K] (r : ℚ →+* K) (x : X.space.pt r) :
    fam.core.contains x ↔ ∀ g, Swirl.sign g = -1 → (fam.spin g).hom.app r x ≠ x :=
  fam.exists_open.choose_spec r x

lemma core_qc : QuasiCompact fam.core.ι.scheme.left := by
  rw [QP.open_qc_iff]
  exact TopologicalSpace.NoetherianSpace.isCompact _

/-- Open on which we mint symbols. -/
def mint : QP ℚ := X.onOpen fam.core fam.core_qc

/-- Insertion of the open. -/
def enter : fam.mint ⟶ X := X.incl fam.core fam.core_qc

instance : IsOpenImmersion fam.enter.hom.scheme.left :=
  inferInstanceAs (IsOpenImmersion (X.incl fam.core fam.core_qc).hom.scheme.left)

lemma mint_dim : fam.mint.Dim (t+1) := fam.dim.of_etale fam.enter

theorem enter_range (x : X.pt here) :
    x ∈ Set.range (fam.enter.pt here) ↔
      ∀ g, Swirl.sign g = -1 → (fam.spin g).pt here x ≠ x := by
  refine Iff.trans ?_ (fam.core_contains here x)
  exact ⟨fun ⟨y,hy⟩ => hy ▸ y.2, fun h => ⟨⟨x,h⟩, rfl⟩⟩

theorem enter_ch (hD : 4 ≤ D) (M : Label D) {x : Plane t} (hx : 0 < x.1.im) :
    b.ch M x ∈ Set.range (fam.enter.pt here) ↔ Bright M (positions x.2) := by
  rw [enter_range, Bright]
  refine forall_congr' fun g => forall_congr' fun _ => not_congr ?_
  obtain ⟨y,hy⟩ := positions_surjective (g.apply M (positions x.2))
  rcases x with ⟨z,x⟩
  rw [fam.spin_ch g M hx hy, position_eq b hD hx, hy]

lemma core_le_pull (h : Swirl D t) :
    fam.core ≤ fam.core.pull (fam.spin h).hom := by
  apply Sch.OpenSub.le_of_field
  intro K _ r x hx
  change fam.core.contains ((fam.spin h).hom.app r x)
  rw [core_contains] at hx ⊢
  intro g sg e
  let k := h⁻¹ * g * h
  apply hx k (by simp [k, sg])
  change (fam.spin (h⁻¹*g*h)).hom.app r x = x
  rw [spin_mul, spin_mul]
  change (fam.spin h⁻¹).hom.app r ((fam.spin g).hom.app r ((fam.spin h).hom.app r x)) = _
  rw [e]
  change ((fam.spin h ≫ fam.spin h⁻¹).hom.app r) x = _
  rw [←spin_mul, inv_mul_cancel, spin_one]
  rfl

/-- Symmetry restricted to the open. -/
def twirl (g : Swirl D t) : fam.mint ⟶ fam.mint :=
  QP.intoOpen X fam.core fam.core_qc (fam.enter ≫ fam.spin g)
    (fun y => Sch.OpenSub.contains_mono (fam.core_le_pull g) y.2)

theorem twirl_enter (g : Swirl D t) :
    fam.twirl g ≫ fam.enter = fam.enter ≫ fam.spin g := rfl

instance : Mono fam.enter := by
  constructor
  intro Z u v e
  refine qp_ext_here fun x => ?_
  have h : fam.enter.pt here (u.pt here x) = fam.enter.pt here (v.pt here x) :=
    congrArg (fun f => f.pt here x) e
  exact Subtype.ext h

@[simp] theorem twirl_one : fam.twirl 1 = 𝟙 _ := by
  rw [←cancel_mono fam.enter, twirl_enter, spin_one, Category.comp_id, Category.id_comp]

theorem twirl_mul (g h : Swirl D t) :
    fam.twirl (g*h) = fam.twirl h ≫ fam.twirl g := by
  rw [←cancel_mono fam.enter, twirl_enter, spin_mul, Category.assoc, twirl_enter,
    ←Category.assoc (fam.twirl h), twirl_enter, Category.assoc]

instance twirl_iso (g : Swirl D t) : IsIso (fam.twirl g) :=
  ⟨fam.twirl g⁻¹, by rw [←twirl_mul]; simp, by rw [←twirl_mul]; simp⟩

/-! ### Edge units -/

theorem enter_bright {y : fam.mint.pt here} (hD : 4 ≤ D)
    {M : Label D} {x : Plane t} (hx : 0 < x.1.im) (hy : fam.enter.pt here y = b.ch M x) :
    Bright M (positions x.2) :=
  (fam.enter_ch hD M hx).mp ⟨y,hy⟩

variable (a : Token D t) (j : Fin (t+1))

theorem exists_unit :
    ∃ u : fam.mint.space ⟶ (GS.Gm ℚ).space, ∀ y M (x : Plane t), 0 < x.1.im →
      fam.enter.pt here y = b.ch M x →
      ufn u y = fam.W a.k M x.1 (a.wire M (positions x.2) j - spot M a.h) /
        fam.W a.k M x.1 (a.wire M (positions x.2) j) := by
  obtain ⟨v,hv⟩ := fam.alg a.k (arc t j) (a.offset j) fam.enter
    (fun _ _ _ hx hy => a.wire_ord (fam.enter_bright a.big hx hy) j)
  have e (M) (x : Plane t) :
      tracePt (arc t j) (a.offset j - a.h) M x =
        a.wire M (positions x.2) j - spot M a.h := by
    simp [tracePt, Token.wire, add_sub_assoc]
  obtain ⟨u,hu⟩ := fam.alg a.k (arc t j) (a.offset j - a.h) fam.enter
    (fun _ M _ hx hy => by rw [e]; exact a.wire_ord' (fam.enter_bright a.big hx hy) j)
  let uv : fam.mint.space ⟶ (GS.Gm ℚ).space := {
    app := fun {S} _ r y => (show Sˣ from u.app r y) / (show Sˣ from v.app r y)
    naturality := by
      intro S T _ _ r s i k x
      rw [u.naturality i k, v.naturality i k]
      exact ((Units.map i.toMonoidHom).map_div _ _).symm
  }
  refine ⟨uv, fun y M x hx hy => ?_⟩
  have he : ufn uv y = ufn u y / ufn v y := Units.val_div_eq_div_val (α := ℂ) _ _
  rw [he, hu y M x hx hy, hv y M x hx hy, e]
  rfl

/-- The edge unit. -/
def unit : fam.mint.space ⟶ (GS.Gm ℚ).space := (fam.exists_unit a j).choose

theorem unit_ch {y M} {x : Plane t} (hx : 0 < x.1.im)
    (hy : fam.enter.pt here y = b.ch M x) :
    ufn (fam.unit a j) y =
      fam.W a.k M x.1 (a.wire M (positions x.2) j - spot M a.h) /
      fam.W a.k M x.1 (a.wire M (positions x.2) j) :=
  (fam.exists_unit a j).choose_spec y M x hx hy

end Family

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge
