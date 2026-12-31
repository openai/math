module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Loose
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Money
public import OAI.NumberTheory.Langlands.BlochKato.TP.Geometry

/-!
Subdivide test kernels on approximate tilings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

section

namespace Rect
variable {P : Type*} [AddCommGroup P] [Fuel P] [Lattice P] [IsOrderedAddMonoid P] [Flowing P]
variable {L : Type*} [ConditionallyCompleteLattice L] [Ranked L] [OrderBot L] [Valley L]
variable {W : Box P → L} {t : Weight} {B : Box P} {i j : ℕ} {z : L}
variable {ι : Type*} [Fintype ι] {x : ι → P} {y : P}

theorem pane_many (h : Rect t W) (ne : i ≠ j) (le : z ≤ W B)
    (lx : Loose x) (hy : 0 ≤ y)
    (hit : ∀ k, z ≤ pane W B i j (x k) y) :
    z ≤ pane W B i j (∑ k, x k) y := by
  refine lx.ind (H := fun a => z ≤ pane W B i j a y) ?_ hit ?_
  · unfold pane; rw [cut_zero]; exact le.trans le_sup_left
  intro _ _ d ha hb
  rw [← h.pane_split ne d hy]
  exact le_inf ha hb

omit [OrderBot L] [Valley L] in
theorem fee_two (h : Rect t W) {a b : P} (le : a ≤ b) :
    gap (W (cut B i a)) (W (cut B i b)) ≤
      (mass b - mass a) * (t.atBox B).coeff {i} := by
  have q := h.fee_le (B := cut B i a) (i := i) (sub_nonneg.mpr le)
  rw [← cut_add, add_sub_cancel, map_sub, Weight.coeff_cut _ (by simp)] at q
  exact q

omit [OrderBot L] [Valley L] in
theorem pane_close (h : Rect t W) {x y : P}
    (near : ∀ ε > 0, ∃ a ≤ x, ∃ b ≤ y, mass x - mass a ≤ ε ∧ mass y - mass b ≤ ε ∧
      z ≤ pane W B i j a b) :
    z ≤ pane W B i j x y := by
  apply gap_nonpos.mp
  let c := (t.atBox B).coeff {i} + (t.atBox B).coeff {j}
  have ci := (t.atBox B).coeff_nn {i}
  have cj := (t.atBox B).coeff_nn {j}
  have pos : 0 < c+1 := by unfold c; linarith
  refine le_of_forall_pos_le_add (fun δ hd => ?_)
  obtain ⟨a,la,b,lb,ea,eb,l⟩ := near _ (div_pos hd pos)
  refine (gap_mono_left l _).trans ?_
  unfold pane
  refine (le_add_of_nonneg_right (gap_nonneg _ _)).trans ((gap_sup_add_gap_inf ..).trans ?_)
  refine (add_le_add ((h.fee_two la).trans (mul_le_mul_of_nonneg_right ea ci))
    ((h.fee_two lb).trans (mul_le_mul_of_nonneg_right eb cj))).trans ?_
  rw [← mul_add, zero_add]
  exact (mul_le_mul_of_nonneg_left (show c ≤ c+1 from (lt_add_one c).le)
    (div_pos hd pos).le).trans (div_mul_cancel₀ _ pos.ne').le

end Rect

end

open scoped NNReal
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {L : Type*} [ConditionallyCompleteLattice L] [Ranked L] [OrderBot L] [Valley L]
variable {t : Weight} {W : Box (Pole K) → L} {i j : ℕ} {B C : Box (Pole K)}

def rake (s : ℝ≥0) (X : Anchor K) : Pole K := Pole.anchor (s • X)

variable {X Y : Anchor K} {s t' : ℝ≥0}

theorem rake_one (X : Anchor K) : rake 1 X = Pole.anchor X := by rw [rake, one_smul]
theorem rake_zero (X : Anchor K) : rake 0 X = 0 := by rw [rake, zero_smul, map_zero]
theorem rake_plus (s t' : ℝ≥0) (X : Anchor K) :
    rake (s+t') X = rake s X + rake t' X := by unfold rake; rw [add_smul, map_add]

theorem rake_eq (s) (X : Anchor K) : rake s X = s • Pole.anchor X :=
  map_smul Pole.anchor (s:ℝ) X

theorem rake_nn (s) (hx : 0 ≤ X) : 0 ≤ rake s X :=
  anchor_nn (fun x => mul_nonneg s.coe_nonneg (hx x))

theorem rake_mono (hx : 0 ≤ X) (le : s ≤ t') : rake s X ≤ rake t' X :=
  ⟨le_rfl, fun x => mul_le_mul_of_nonneg_right le (hx x)⟩

theorem rake_mass (s) (X : Anchor K) : mass (rake s X) = (s:ℝ) * Anchor.width X :=
  (mass_anchor _).trans (Anchor.width.map_smul (s:ℝ) X)

private theorem seg {n : ℕ} {x : Fin n → Anchor K} {ε : ℝ}
    (h : X.Segments ε x) (he : 0 ≤ ε) (hs : s ≤ 1) :
    Loose (fun k => rake s (x k)) ∧ (∑ k, rake s (x k)) ≤ rake s X ∧
      mass (rake s X) - mass (∑ k, rake s (x k)) ≤ ε := by
  have nn (k) := rake_nn s (h.nonneg k)
  have le k := (rake_mono (h.nonneg k) hs).trans_eq (rake_one _)
  refine ⟨⟨nn, fun k l ne => ((Apart.anchor (h.apart ne)).of_left (nn k) (le k)).of_right
    (nn l) (le l)⟩, ?_⟩
  rw [show ∑ k, rake s (x k) = rake s (∑ k, x k) by unfold rake; rw [Finset.smul_sum, map_sum]]
  rw [rake_mass,rake_mass, ← mul_sub]
  exact ⟨⟨le_rfl, fun z => mul_le_mul_of_nonneg_left (h.le z) s.coe_nonneg⟩,
    (mul_le_mul_of_nonneg_left (sub_le_comm.mpr (by linarith [h.deficit]) :
      Anchor.width X - Anchor.width (∑ k, x k) ≤ ε) s.coe_nonneg).trans
      (mul_le_of_le_one_left he hs)⟩

variable {H : Anchor K → Anchor K → Prop} {z : L}

theorem Rect.tiles_scale (h : Rect t W) (ne : i ≠ j) (le : z ≤ W B)
    (sp : Splits X Y H) (hs : s ≤ 1) (ht : t' ≤ 1)
    (hit : ∀ x y, 0 ≤ x → 0 ≤ y → H x y → z ≤ pane W B i j (rake s x) (rake t' y)) :
    z ≤ pane W B i j (rake s X) (rake t' Y) := by
  refine h.pane_close (fun ε he => ?_)
  obtain ⟨_,_,x,y,hx,hy,both⟩ := sp ε he
  obtain ⟨lx,ax,ex⟩ := seg hx he.le hs
  obtain ⟨ly,ay,ey⟩ := seg hy he.le ht
  refine ⟨_,ax,_,ay,ex,ey,h.pane_many ne le lx (Finset.sum_nonneg (fun k _ => ly.nn k)) ?_⟩
  intro k
  rw [pane_swap]
  refine h.pane_many ne.symm le ly (lx.nn k) (fun l => ?_)
  rw [pane_swap]
  exact hit _ _ (hx.nonneg k) (hy.nonneg l) (both k l)

theorem Rect.tiles (h : Rect t W) (ne : i ≠ j) (le : z ≤ W B) (sp : Splits X Y H)
    (hit : ∀ x y, 0 ≤ x → 0 ≤ y → H x y → z ≤ pane W B i j (Pole.anchor x) (Pole.anchor y)) :
    z ≤ pane W B i j (Pole.anchor X) (Pole.anchor Y) := by
  rw [← rake_one, ← rake_one Y]
  refine h.tiles_scale ne le sp le_rfl le_rfl ?_
  simpa only [rake_one]

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
