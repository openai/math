module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Speed.Forecast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MorrowComb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Detector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PriceCtrl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Fiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.BufferCtrl

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log Atlantic Wide Rays Filter Topology

variable {C : Context}

/-- Test for support inside a slab. -/
def Valid.InSlab {x : Ribbon} (hx : x.Valid C) (i j c d : ℝ) {R}
    (y : hx.atl.G R) : Prop :=
  ∀ {Y} hy (g : x.Shrink Y), Y.times.Nonempty →
    (Y.times ⊆ tilt i j (Set.Iio (c - d)) ∨ Y.times ⊆ tilt i j (Set.Ioi (c + d))) →
    G.act (hx.trim hy g) y = 0

namespace Speed

variable {I J : Type} {u v m : I → ℝ} {N : I → ℕ}
  {X : I → Ribbon} (hx : Speed C u v X)
  {a b : I → Pole (Place ℚ)}
  {i j c L : I → ℝ}


include hx

private lemma product {s : I → Finset ℝ} {f : I → ℝ → ℝ}
    (sub : ∀ i, s i ⊆ (X i).support C.R.ref)
    (mf : Moderate (fun p : Σ i, ↥(s i) => u p.1) (fun p => f p.1 p.2)) :
    Moderate u (fun i => ∏ k ∈ s i, f i k) := by
  simpa only [Finset.univ_eq_attach, Finset.prod_attach] using
    (Moderate.fiberProd (f:=fun i (j : s i) => f i j) mf (hx.card.of_le' fun i => by
      rw [Fintype.card_coe,abs_of_nonneg (by positivity),Nat.cast_le]
      exact Finset.card_le_card (sub i)))

private lemma leaf {k : I} : (X k).leaves ⊆ (X k).support C.R.ref :=
  fun _ h => (hx.valid k).face_support ((X k).mem_leaves.mp h).1

variable {k l : I → ℝ}

lemma brightness_mod (mk : Moderate u k) (ml : Moderate u l) :
    Moderate u (fun i => (X i).brightness C (k i) (l i)) := by
  have n : Moderate u (fun i => Fintype.card (X i).coeff.ι) := by
    obtain ⟨b,h⟩ := (hx.coeff.shapes.image (fun s : Shape => (Fintype.card s : ℝ))).bddAbove
    exact (Moderate.const _ b).of_le' fun i => by
      rw [abs_of_nonneg (by positivity)]
      exact h ⟨_,⟨i,rfl⟩,rfl⟩
  simp only [(fun i => (X i).brightness_eq C (hx.valid i).coe_support.ge), div_eq_mul_inv, ← inv_pow]
  refine (((n.mul (.const ..)).mul ((ml.sub mk).max (.const ..))).mul ?_).mul ?_
  · simpa using hx.product (f:=fun _ _ => C.R.b⁻¹) (fun _ => hx.leaf) (.const ..)
  · apply hx.product (fun _ => Finset.sdiff_subset)
    exact (((hx.comp _).toGeo.width _).moderate.mono (hx.poly.comp _)).mul (.const ..)

lemma mass_mod {s : I → Finset ℝ} (sub : ∀ i, s i ⊆ (X i).leaves) :
    Moderate u (fun i => ∏ k ∈ s i, ((X i).star.spoke k).mass) := by
  refine hx.product (fun i => (sub i).trans hx.leaf) ?_
  exact ((hx.comp _).toGeo.spoke (fun p => sub _ p.2.2)).mass.moderate.mono (hx.poly.comp _)

lemma basic_floor : ExpLin v (fun i => ((X i).wide C).floor) :=
  hx.toGeo.floor hx.leaves_card_v C

open MeasureTheory

omit hx in
private lemma slab_cost {x : Ribbon} (vx : x.Valid C) {i j c d : ℝ} (hi : i ∈ x.leaves)
    (hj : j ∈ x.star.face) (ne : i ≠ j) (nn : 0 ≤ d) {m} (h : ∀ g t, x.star.spoke i g t ≤ m)
    {R} {y : vx.atl.G R} (p : vx.InSlab i j c d y) :
    x.beams.real (safe (vx.clearsGlobal y))ᶜ ≤
      (∏ j ∈ x.leaves.erase i, (x.star.spoke j).mass) * (m * (2 * d)) := by
  rw [show 2 * d = (c+d)-(c-d) by ring]
  refine le_trans ?_ (vx.beams_slab hi ne (by linarith) h)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have mi := (x.mem_leaves.mp hi).1
  filter_upwards [safe_here (vx.clearsGlobal y) (.lt mi hj (c-d)),
    safe_here (vx.clearsGlobal y) (.le mi hj (c+d))] with r lo hi
  intro bad
  constructor
  · exact le_of_not_gt fun w => bad (lo fun _ hy g ne e =>
      p hy g ne (.inl fun _ b => (e _ b).mpr w))
  · exact le_of_not_gt fun w => bad (hi fun _ hy g ne e =>
      p hy g ne (.inr fun _ b => lt_of_not_ge fun v => w.not_ge ((e _ b).mp v)))

omit hx in
private lemma choose_leaf {x : Ribbon} (vx : x.Valid C) {i j c d : ℝ}
    (hi : i ∈ x.star.face) (hj : j ∈ x.star.face) (ne : i ≠ j)
    {R} {y : vx.atl.G R} (p : vx.InSlab i j c d y) :
    ∃ i j c, i ∈ x.leaves ∧ j ∈ x.star.face ∧ i ≠ j ∧ vx.InSlab i j c d y := by
  by_cases e : i ≠ x.star.root
  · exact ⟨i,j,c,x.mem_leaves.mpr ⟨hi,e⟩,hj,ne,p⟩
  rw [not_ne_iff] at e
  refine ⟨j,i,-c,x.mem_leaves.mpr ⟨hj,e ▸ ne.symm⟩,hi,ne.symm,?_⟩
  rintro Y hy g h (s | s)
  · refine p hy g h (.inr fun r b => ?_)
    have k : r j - r i < -c-d := s b
    change c+d < _
    linarith
  · refine p hy g h (.inl fun r b => ?_)
    have k : -c+d < r j - r i := s b
    change r i - r j < _
    linarith

lemma relief_slab (hi : ∀ k, i k ∈ (X k).star.face) (hj : ∀ k, j k ∈ (X k).star.face)
    (ne : ∀ k, i k ≠ j k) {M d : I → ℝ} (rd : Relief u M d) (nn : ∀ k, 0 ≤ d k)
    (ma : SmallPole Place.sizeR u a) (ha : hx.High a)
    {R : I → Raw C.R.A} {y : ∀ k, (hx.valid k).atl.G (R k)}
    {H : ∀ k, R k ⟶ (hx.valid k).atl.wide.E (a k)}
    (err : Relief u M (fun k => dist (G.plant (hx.valid k).atl (ha k) (H k)) (y k)))
    (p : ∀ k, (hx.valid k).InSlab (i k) (j k) (c k) (d k) (y k)) :
    Relief u M (fun k => ‖y k‖) := by
  choose i j c hi hj ne p using fun k => choose_leaf (hx.valid k) (hi k) (hj k) (ne k) (p k)
  obtain ⟨m,mm,h⟩ := (hx.toGeo.spoke hi).deriv 0
  simp only [iteratedDeriv_zero] at h
  have bright := hx.brightness_mod (.const u 0) (ma.degree.sub
    (hx.basic_floor.moderate.mono hx.poly))
  have mass := hx.mass_mod (s:=fun k => (X k).leaves.erase (i k))
    (fun _ => Finset.erase_subset ..)
  refine ((err.add err).add ((((rd.add rd).mul (mm.moderate.mono hx.poly)
    (fun k => (abs_nonneg _).trans (h k 1 0))).mul mass
    (fun _ => Finset.prod_nonneg fun _ _ => Spoke.mass_nonneg _)).mul bright
      (fun k => (hx.valid k).brightness_nonneg ..))).of_le fun k => ?_
  refine ((hx.valid k).detect_global (ha k) (H k) (y k)).trans (add_le_add ?_ ?_)
  · rw [two_mul, dist_comm, dist_eq_norm]
  · have b := slab_cost (hx.valid k) (hi k) (hj k) (ne k) (nn k)
      (fun g t => (le_abs_self _).trans (h k g t)) (p k)
    exact (mul_le_mul_of_nonneg_left b ((hx.valid k).brightness_nonneg ..)).trans_eq (by ring)

end Speed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
