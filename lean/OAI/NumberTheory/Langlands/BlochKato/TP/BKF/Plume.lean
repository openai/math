module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Link

/-!
## Crystal columns on a bounded page

A plume carries the crystalline lift at a positive cutoff.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

universe u
variable {p : ℕ} [Fact p.Prime] {S : Surface p} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : Type u} [CommRing A]

open Matrix

omit [DecidableEq ι] in
lemma Fringe.bottom {κ τ : Type} [Fintype κ] [DecidableEq κ] {X : Sq (ι ⊕ κ) A} {Y : Sq ι A}
    (h : Fringe X Y 1) (N : Matrix (ι ⊕ κ) τ A) :
    (X * N).submatrix Sum.inr id = N.submatrix Sum.inr id := by
  obtain ⟨_, rfl⟩ := h
  ext
  simp [mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

namespace Packet
abbrev Finny (V : Packet S ι) (A : Type*) := Matrix V.Wide V.Pos A

namespace Column
variable {V : Packet S ι} (b : V.Column)

def tail : V.Finny A :=
  of <| Sum.elim (V.tag b.lev) (1 : Sq V.Pos A)

lemma tail_bottom : (b.tail (A := A)).submatrix Sum.inr id = 1 := rfl

lemma tail_map {B : Type*} [CommRing B] (l : A →+* B) : b.tail.map l = b.tail :=
  Matrix.ext fun i j => match i with
    | .inl i => Matrix.ext_iff.mpr (V.tag_map _ l) i j
    | .inr i => Matrix.ext_iff.mpr (mmap_one l) i j

lemma tail_L (f) : (b.over.L f).submatrix id Sum.inr = b.tail :=
  Matrix.ext fun i _ => by cases i <;> rfl

end Column

namespace Frame
variable {V : Packet S ι} {s : V.Size} {F : Frame s} {b : V.Column} (G : Frame (s.over b))
variable {m n : ℕ} {x y : AinfC p →+* A} {M N : V.Finny A}

/-- Rightmost columns of the drilled gauge, evaluated with extra variable
zero; characterized on probes by `read * M = tail`. This definition
using an actual drilled gauge makes change of rings automatic. -/
def Plume (m : ℕ) (x : AinfC p →+* A) (M : V.Finny A) : Prop :=
  ∃ a, S.Drilled m x a ∧ M = (G.tile a 0 1 false).submatrix id Sum.inr

namespace Plume
variable {G}

lemma adjust (h : G.Plume m x M) (e : ∀ r, x (phi p m r) = y (phi p n r)) :
    G.Plume n y M := by
  obtain ⟨a, g, rfl⟩ := h
  exact ⟨_, fun r => (g r).trans (e _), rfl⟩

lemma map {B : Type*} [CommRing B] (h : G.Plume m x M) (l : A →+* B) :
    G.Plume m (l.comp x) (M.map l) := by
  obtain ⟨a, g, rfl⟩ := h
  refine ⟨_, g.map l, ?_⟩
  change ((G.tile a 0 1 false).map l).submatrix id Sum.inr = _
  rw [tile_map, map_zero]

lemma read (h : G.Plume m x M) {f : ℤ} {P} (hf : ↑f < topCut m) (hx : S.Germ f x P) :
    (G.read f (topCut m)).map P * M = b.tail := by
  obtain ⟨a, g, rfl⟩ := h
  change ((G.read f (topCut m)).map P * (G.gauge 1).map (ev a 0)).submatrix id Sum.inr = _
  rw [G.expand (WithBot.coe_lt_coe.mp hf) hx g]
  rw [Matrix.submatrix_map]
  rw [b.tail_L, b.tail_map]

variable {f : ℤ} (pu : IsUnit (p : A)) (sep : Separated (x (ξ p f))) (lt : ↑f < topCut m)
include pu sep lt

lemma unique (h : G.Plume m x M) (g : G.Plume m x N) : M = N :=
  germ_test (S := S) pu (.refl _) sep fun l P _ hx _ =>
    unit_cancel (mmap_unit P (G.read_unit lt)) (((h.map l).read lt hx).trans ((g.map l).read lt hx).symm)

lemma bottom (h : G.Plume m x M) (big : F.Bigger G) : M.submatrix Sum.inr id = 1 := by
  refine germ_test (S := S) pu (.refl _) sep fun l P _ hx _ => ?_
  have e := (big.read lt).map P
  rw [mmap_one] at e
  change (M.map l).submatrix _ _ = _
  rw [← e.bottom, (h.map l).read lt hx, b.tail_bottom, mmap_one]

lemma edge (e : Associated (x (ξ p f)) (y (ξ p f))) (h : G.Plume m x M) (g : G.Plume m y N)
    {c Z} (seam : G.Seam (topCut m) x y c Z) :
    Z * N = c • M := by
  refine germ_test (S := S) pu e sep fun l P _ hx hy =>
    unit_cancel (mmap_unit P (G.read_unit lt)) ?_
  rw [Matrix.map_mul, mmap_smul, Matrix.mul_smul, (h.map l).read lt hx, ← Matrix.mul_assoc, seam l lt hx hy, Matrix.smul_mul, (g.map l).read lt hy]

end Plume

/-- Cutoff compatibility of two columns. -/
def Band (i j : Cut) (x : AinfC p →+* A) (M N : V.Finny A) :=
  (G.up i j).map x * M = x (jump p i j) ^ s.n • N

variable {G} {i j : Cut}

lemma Band.map {B : Type*} [CommRing B] (h : G.Band i j x M N) (l : A →+* B) :
    G.Band i j (l.comp x) (M.map l) (N.map l) := by
  rw [Band, ← mmap_comp, ← Matrix.map_mul, h, mmap_smul, map_pow]; rfl

lemma Pass.edge (D : S.Sees) (le : i ≤ j)
    (rx : IsRegular (x (jump p i j))) (ry : IsRegular (y (jump p i j)))
    {M' N' X Y} {c : A} (h : G.Pass i j x y X Y) (bx : G.Band i j x M M') (by' : G.Band i j y N N')
    (e : Y * N' = c • M') :
    X * N = c • M := by
  rw [Pass, show (s.over b).n = s.n from rfl] at h
  refine G.cancel_up D le rx (smul_cancel (ry.pow s.n) ?_)
  rw [← Matrix.mul_assoc, ← Matrix.smul_mul, h, Matrix.smul_mul, Matrix.mul_assoc, by', Matrix.mul_smul, e,
    Matrix.mul_smul, bx, smul_comm, smul_comm _ c]

lemma Plume.band {f : ℤ} (pu : IsUnit (p : A)) (sep : Separated (x (ξ p f))) (lt : ↑f < topCut m)
    (D : S.Sees) (le : topCut m ≤ topCut n) (h : G.Plume m x M) (g : G.Plume n x N) :
    G.Band (topCut m) (topCut n) x M N := by
  have lt' := lt.trans_le le
  refine germ_test (S := S) pu (.refl _) sep fun l P _ hx _ =>
    unit_cancel (mmap_unit P (G.read_unit lt')) ?_
  rw [Matrix.map_mul, mmap_smul, Matrix.mul_smul, (g.map l).read lt' hx, ← Matrix.mul_assoc,
    mmap_comp, G.read_at D le lt hx, Matrix.smul_mul, (h.map l).read lt hx, map_pow]; rfl

variable (G)

lemma hasPlume (D : S.Sees) (m) : ∃ M, G.Plume m ((board p).put m) M := by
  obtain ⟨_, h⟩ := G.meter D
  obtain ⟨_, da, _⟩ := h.drill (b := board p) (x := .id _) (Bench.near_axis rfl 0) m
  exact ⟨_, _, da, rfl⟩

def plume (D : S.Sees) (m) := (G.hasPlume D m).choose

lemma plume_spec (D : S.Sees) (m) : G.Plume m ((board p).put m) (G.plume D m) :=
  (G.hasPlume D m).choose_spec

end Frame
end Packet
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
