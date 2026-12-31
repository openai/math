module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.FrameMove
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.Valid.MeasuredFrame
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Wire arrows

Comparing dimensions gives actual frame isomorphisms; matrix endomorphisms
generated additively by isomorphisms. We use the latter first to pass from
pointwise symmetries to all frame endomorphisms; then across wires.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame

open Filter
open scoped Ac

variable {I : Type} {c : Clock I} {K : Ac} [Tensor K] {F : Frame c K}
variable {X Y : PureWire c}

theorem Law.map_seq_of_leftInverse (h : F.Law) (he : X.Matches Y) {m : X.Mat Y} {b : Y.Mat X}
    (hm : ∀ᶠ i in c.U.f, (m.seq b) i = X.idMat i) :
    F.map X Y m ≫ₐ F.map Y X b = aid _ := by
  rw [← h.map_seq he he.symm]
  exact (h.map_congr hm).trans (h.map_id _)

/-- Frame iso from matrices invertible pointwise. -/
def Law.ofMatrices (h : F.Law) (he : X.Matches Y) (m : X.Mat Y) (b : Y.Mat X)
    (hm : ∀ᶠ i in c.U.f, (m.seq b) i = X.idMat i)
    (hb : ∀ᶠ i in c.U.f, (b.seq m) i = Y.idMat i) : F.Iso X Y where
  hom := F.map X Y m
  inv := F.map Y X b
  hom_inv := h.map_seq_of_leftInverse he hm
  inv_hom := h.map_seq_of_leftInverse he.symm hb
  has_hom := has_map he _
  has_inv := has_map he.symm _

/-- A wire retract. -/
def Retract (F : Frame c K) (X Y : PureWire c) : Prop :=
  ∃ f g, F.Has X Y f ∧ F.Has Y X g ∧ f ≫ₐ g = aid _

theorem Law.retract (h : F.Law) (he : X.Matches Y)
    (hk : ∀ᶠ i in c.U.f, Nonempty (X.idx i ↪ Y.idx i)) : F.Retract X Y := by
  classical
  let m : X.Mat Y := fun i =>
    if hi : Nonempty (X.idx i ↪ Y.idx i) then moveMatrix hi.some else 0
  let b : Y.Mat X := fun i => (m i).transpose
  refine ⟨_, _, has_map he m, has_map he.symm b, h.map_seq_of_leftInverse he ?_⟩
  filter_upwards [hk] with i hi
  have hi' : m i = moveMatrix hi.some := dite_eq_left hi
  let := Fintype.ofFinite (Y.idx i)
  change (m i).transpose * m i = moveMatrix id
  rw [hi']
  ext x y
  simp [mul_moveMatrix, moveMatrix_apply, @eq_comm _ y x]

/-- Any two wires of equal energy admit split injection in one direction. -/
theorem Law.retract_total (h : F.Law) (he : X.Matches Y) :
    F.Retract X Y ∨ F.Retract Y X :=
  Or.imp (h.retract he) (h.retract he.symm)
    ((Ultrafilter.eventually_or (f := c.U.ultra)).mp
      (.of_forall fun _ ↦ Function.Embedding.total _ _))

section

variable [Abel K] [Measured K]

theorem Retract.iso (hr : F.Retract X Y) (hl : len K (F X) = len K (F Y)) :
    Nonempty (F.Iso X Y) := by
  obtain ⟨f,g,hf,hg,hfg⟩ := hr
  refine ⟨⟨⟨f,g,hfg,?_⟩,hf,hg⟩⟩
  have li : Function.LeftInverse g f := fun x => by rw [← Mor.seq_apply, hfg, Mor.aid_apply]
  obtain ⟨Z,p,hp,hfp⟩ := f.exists_coker
  have hz : aid Z = 0 := len_faithful K Z (add_eq_left.mp
    (hl.trans ((len K).add ⟨li.injective, hfp, hp⟩)).symm)
  apply Mor.ext
  intro y
  have hpy : p y = 0 := by
    simpa using congrArg (fun h => Mor.act h (p y)) hz
  obtain ⟨x,rfl⟩ := (hfp y).mp hpy
  rw [Mor.seq_apply, li x, Mor.aid_apply]

theorem Law.exists_iso (h : F.Law) (he : X.Matches Y) (hl : len K (F X) = len K (F Y)) :
    Nonempty (F.Iso X Y) :=
  (h.retract_total he).elim (fun hr => hr.iso hl) (fun hr => (hr.iso hl.symm).map Iso.symm)

/-- Equal-energy equal-mass wires are isomorphic. -/
theorem Valid.exists_iso (h : F.Valid) (he : X.Same Y) : Nonempty (F.Iso X Y) :=
  h.toLaw.exists_iso he.matches' (by rw [h.len_obj, h.len_obj, he.mass])

end

/-- Any rational matrix endomorphism is sum of two units. -/
theorem add_units_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (a : Matrix ι ι ℚ) :
    ∃ u v : (Matrix ι ι ℚ)ˣ, a = u.val + v.val := by
  obtain ⟨x,hx⟩ := (a.finite_spectrum.insert 0).exists_notMem
  rw [Set.mem_insert_iff, not_or] at hx
  let r := algebraMap ℚ (Matrix ι ι ℚ)
  have hx₀ : IsUnit (r x) := (isUnit_iff_ne_zero.mpr hx.1).map _
  have hx₁ : IsUnit (r x - a) := spectrum.notMem_iff.mp hx.2
  refine ⟨hx₀.unit, -hx₁.unit, ?_⟩
  rw [Units.val_neg, IsUnit.unit_spec, IsUnit.unit_spec, ← sub_eq_add_neg, sub_sub_cancel]

section

variable [∀ i, Fintype (X.idx i)] [∀ i, DecidableEq (X.idx i)]

/-- Any frame endomorphism is sum of two maps of pointwise units. -/
theorem Law.add_units (h : F.Law) {f} (hf : F.Has X X f) :
    ∃ u v : (i : I) → (Matrix (X.idx i) (X.idx i) ℚ)ˣ,
      f = F.map X X (fun i => u i) + F.map X X (fun i => v i) := by
  obtain ⟨-,m,rfl⟩ := hf
  choose u v he using fun i => add_units_matrix (m i)
  refine ⟨u,v,?_⟩
  rw [← h.map_add]
  exact congrArg (F.map X X) (funext he)

end

theorem seq_apply {Z : PureWire c} (m : X.Mat Y) (b : Y.Mat Z) (i : I)
    [inst : Fintype (Y.idx i)] : (m.seq b) i = b i * m i := by
  have : inst = Fintype.ofFinite _ := Subsingleton.elim ..
  rw [this]
  rfl

noncomputable def Law.ofUnits [∀ i, Fintype (X.idx i)] [∀ i, DecidableEq (X.idx i)] (h : F.Law)
    (u : (i : I) → (Matrix (X.idx i) (X.idx i) ℚ)ˣ) : F.Iso X X :=
  h.ofMatrices (.refl _) (fun i => u i) (fun i => ↑(u i)⁻¹)
    (.of_forall fun i => by rw [seq_apply, Units.inv_mul, PureWire.idMat, moveMatrix_id])
    (.of_forall fun i => by rw [seq_apply, Units.mul_inv, PureWire.idMat, moveMatrix_id])

theorem Law.add_iso_self (h : F.Law) {f} (hf : F.Has X X f) :
    ∃ e e' : F.Iso X X, f = e.hom + e'.hom := by
  classical
  let (i : I) := Fintype.ofFinite (X.idx i)
  obtain ⟨u,v,hf⟩ := h.add_units hf
  exact ⟨h.ofUnits u, h.ofUnits v, hf⟩

/-- Between isomorphic wires any arrow is sum of two isomorphisms. -/
theorem Law.add_iso (h : F.Law) (e : F.Iso X Y) {f} (hf : F.Has X Y f) :
    ∃ a b : F.Iso X Y, f = a.hom + b.hom := by
  obtain ⟨a,b,he⟩ := h.add_iso_self (h.has_seq e.has_inv hf)
  refine ⟨h.trans e a, h.trans e b, ?_⟩
  change f = e.hom ≫ₐ a.hom + e.hom ≫ₐ b.hom
  rw [← Mor.seq_add, ← he, IsoA.hom_inv_seq]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame
