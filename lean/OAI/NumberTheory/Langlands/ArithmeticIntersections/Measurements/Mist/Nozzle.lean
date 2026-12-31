module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.FrameUnits
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Clock.Binary
public import OAI.NumberTheory.Langlands.MatIso

/-! Addition tests on rational binary wires, with rational matrix changes
of coordinates. These generate all frame arrows by addition. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist

open scoped Ac NNRat

variable {I : Type} {c : Clock I}

/-- A coordinate isomorphism between wires wherever energies match. -/
structure Valve (X Y : PureWire c) where
  gate (i) (h : X.energy i = Y.energy i) : MatIso (X.idx i) (Y.idx i)

namespace Valve

variable {X Y : PureWire c} (g : Valve X Y)

def symm : Valve Y X where
  gate i h := (g.gate i h.symm).symm

def mat : X.Mat Y :=
  fun i => if h : X.energy i = Y.energy i then (g.gate i h).mat else 0

variable {K : Ac} [Tensor K] {F : Frame c K}

theorem cancel (h : X.Matches Y) :
    ∀ᶠ i in c.U.f, g.mat.seq g.symm.mat i = X.idMat i := by
  classical
  refine h.mono fun i hi => ?_
  let := Fintype.ofFinite (Y.idx i)
  rw [Frame.seq_apply, PureWire.idMat, moveMatrix_id, mat, mat, dite_eq_left hi, dite_eq_left hi.symm]
  exact (g.gate i hi).inverse_mat

def iso (v : F.Law) (h : X.Matches Y) : F.Iso X Y :=
  v.ofMatrices h g.mat g.symm.mat (g.cancel h) (g.symm.cancel h.symm)

private theorem mask {A B : Type} [Finite A] [Finite B]
    (f : Matrix B A ℚ) (s : MatIso A B) :
    ∃ g g' : MatIso A B, f = g.mat + g'.mat := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  obtain ⟨u,v,h⟩ := Frame.add_units_matrix (s.invMat * f)
  refine ⟨(MatIso.ofInverse _ _ u.val_inv u.inv_val).trans s,
    (MatIso.ofInverse _ _ v.val_inv v.inv_val).trans s, ?_⟩
  rw [MatIso.mat_trans, MatIso.mat_trans, ← Matrix.mul_add]
  change f = s.mat * (u.val + v.val)
  rw [← h, ← Matrix.mul_assoc, s.mat_inverse, Matrix.one_mul]

include g in
theorem span (v : F.Law) (h : X.Matches Y) {f} (hf : F.Has X Y f) :
    ∃ a b : Valve X Y, f = (a.iso v h).hom + (b.iso v h).hom := by
  obtain ⟨_,m,rfl⟩ := hf
  choose a b e using fun i hi => mask (m i) (g.gate i hi)
  refine ⟨⟨a⟩,⟨b⟩,(v.map_congr (h.mono fun i hi => ?_)).trans
    (v.map_add (Valve.mk a).mat (Valve.mk b).mat)⟩
  rw [Pi.add_apply, mat, mat, dite_eq_left hi, dite_eq_left hi]
  exact e i hi

end Valve

abbrev source (c : Clock I) (a b : ℚ≥0) := (c.binary a).tensor (c.binary b)

abbrev Tip (c : Clock I) (a b : ℚ≥0) := Valve (source c a b) (c.binary (a+b))

variable (c)

theorem one (a : ℚ≥0) (i : I) : (c.binary a).massAt i = 1 := Clock.bitMass _

theorem tip_exists (a b : ℚ≥0) : Nonempty (Tip c a b) := by
  suffices h : ∀ i, (source c a b).energy i = (c.binary (a+b)).energy i →
      (source c a b).size i = (c.binary (a+b)).size i from
    ⟨⟨fun i eq => .ofEquiv (Finite.card_eq.mp (h i eq)).some⟩⟩
  intro i e
  have m : (source c a b).massAt i = (c.binary (a+b)).massAt i := by
    rw [source, PureWire.massAt_tensor, one, one, one, mul_one]
  rw [PureWire.massAt, PureWire.massAt, e] at m
  exact Nat.cast_injective (mul_right_cancel₀ (Real.exp_ne_zero _) m)

/-- One addition test. -/
structure Nozzle where
  a : ℚ≥0
  b : ℚ≥0
  tip : Tip c a b

variable {c}

abbrev Nozzle.iso (q : Nozzle c) {K : Ac} [Tensor K] {F : Frame c K} (v : F.Law) :=
  q.tip.iso v (c.same_binary_add q.a q.b).matches'

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist
