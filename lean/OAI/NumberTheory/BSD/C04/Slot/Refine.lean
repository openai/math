module

public import OAI.NumberTheory.BSD.C04.Slot.Lower
import OAI.NumberTheory.HeckeWeil.AR.GapSum

@[expose] public noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD
open AC

namespace SlotProof
open Filter Topology

variable {A : AC} {pr : Set Nat.Primes}

namespace Film

open scoped HeckeWeil.AR.DualLen
variable [A.Tensor] [A.TorsionComplete]
  {f : Film A pr} {I J : Band} {w u s t a b : ℝ}

private theorem sum_meet_le {ι L : Type*} [RankLat L] {s : Finset ι} {x : ι → L}
    (hx : len (s.sup x) = ∑ i ∈ s, len (x i)) (y : L) :
    (∑ i ∈ s, len (y ⊓ x i)) ≤ len y := by
  have hm : redundancy s (fun i => y ⊓ x i) ≤ redundancy s x :=
    redundancy_mono (fun _ _ => inf_le_right)
  have h := len_mono (show s.sup (fun i => y ⊓ x i) ≤ y from
    Finset.sup_le fun _ _ => inf_le_left)
  unfold redundancy at hm
  linarith

variable (f)

omit [A.TorsionComplete] in
private theorem sum_price {p : Finset Band} (hp : Band.Parts p I.lo I.hi)
    (c d : ℝ) :
    ∑ i : p, f.r i * (c + d * f.avg i) = f.r I * (c + d * f.avg I) := by
  rw [Finset.sum_coe_sort p (fun J => f.r J * (c + d * f.avg J))]
  let φ := fun x => f.X.rho * (c*x + d*f.P * Real.exp x)
  have eq (J : Band) : f.r J * (c + d * f.avg J) = φ J.hi - φ J.lo := by
    dsimp only [r, avg, φ]
    have he := J.avg_mul_ell
    unfold Band.ell Band.upper Band.lower at *
    linear_combination f.X.rho * d * f.P * he
  simp_rw [eq]
  exact hp.sum_sub φ

theorem localize (ha : 0 ≤ a) (hw : a ≤ w)
    (y : (f.L w).DCut) (c d k : ℝ) (hk : 0 ≤ k)
    (hy : ∀ J, J ≤ I →
      f.r J * (c + d * f.avg J - k * (f.avg J - f.F J)) ≤ len (y ⊓ f.E w J a)) :
    f.r I * (c + d * f.avg I) ≤ len y := by
  let g := fun ε => f.r I * ((c - k*(f.P*ε)) + d * f.avg I)
  have he : g 0 = f.r I * (c + d * f.avg I) := by simp [g]
  rw [← he]
  have hg : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
    (show Continuous g by unfold g; fun_prop).continuousAt.continuousWithinAt
  apply le_of_tendsto hg
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨p,hp,h⟩ := Band.exists_parts_freq I.lt.le (show 0 < ε from hε)
  have hind := f.E_indep (s := fun i : p => i.val)
    (fun i j hn => hp.apart i.property j.property (fun h' => hn (Subtype.ext h')))
    I.lo (fun i =>
      let hh := hp.sub i.property
      ⟨hh.1, hh.2.trans (band_period I f.p)⟩) ha hw
  unfold g
  rw [← f.sum_price hp]
  apply le_trans _ (sum_meet_le hind y)
  refine Finset.sum_le_sum fun i _ => le_trans ?_ (hy i (hp.sub i.property))
  apply mul_le_mul_of_nonneg_left _ (f.r_nn i)
  rw [sub_add_eq_add_sub]
  apply sub_le_sub le_rfl
  apply mul_le_mul_of_nonneg_left _ hk
  rw [avg, F, ← mul_sub]
  exact mul_le_mul_of_nonneg_left ((sub_le_sub i.val.avg_le_upper le_rfl).trans
    (h _ i.property)) f.P_pos.le

omit [A.TorsionComplete] in
private theorem shrink (ht : 0 ≤ t) (hD : f.U I * t ≤ f.D) (hj : J ≤ I) :
    f.F J * t ≤ f.D :=
  (mul_le_mul_of_nonneg_right ((f.F_le_U J).trans (f.U_mono hj)) ht).trans hD

theorem kernel_eq (h : u ≤ w) (hs : w-u = s)
    (ha : 0 < a) (hu : a+s ≤ u) (hD : f.U I * (a+s) ≤ f.D) :
    len (f.E w I a ⊓ (f.R h).dker) = f.r I * f.avg I * s * a := by
  have hs' := (sub_nonneg.mpr h).trans_eq hs
  have hua : a ≤ u := (le_add_of_nonneg_right hs').trans hu
  refine (f.upper h I ha hua hs).antisymm ?_
  rw [show f.r I * f.avg I * s * a = f.r I * (0 + (s*a) * f.avg I) by ring]
  apply f.localize ha.le (hua.trans h) _ _ _ (s*a) (mul_nonneg hs' ha.le)
  intro J hj
  rw [inf_comm (f.E w I a), inf_assoc,
    inf_eq_right.mpr (f.E_le hj le_rfl), inf_comm]
  exact le_trans (by apply le_of_eq; ring) (f.kernel_lower h hs ha.le hu
    (f.shrink (add_nonneg ha.le hs') hD hj))

theorem W_band (hj : J ≤ I) (K : Band) :
    f.W K w J t ≤ f.W K w I t := by
  apply le_tri.mpr
  intro i hi hit
  exact (le_tri.mp (le_refl (f.W K w J t)) i hi hit).trans
    (sup_le_sup (f.E_le hj le_rfl) le_rfl)

theorem W_freq (hj : J ≤ I) (K : Band) :
    f.W I w K t ≤ f.W J w K t := by
  apply le_tri.mpr
  intro i hi hit
  exact (le_tri.mp (le_refl (f.W I w K t)) i hi hit).trans
    (sup_le_sup le_rfl (f.Z_mono w (mul_le_mul_of_nonneg_right
      (f.F_mono hj.1) (sub_nonneg.mpr hit))))

variable (ha : 0 < a) (hb : 0 ≤ b) (hw : 2*(a+b) ≤ w)
  (hD : f.U I * (a+b) ≤ f.D)
include ha hb hw hD

private theorem overlap_step (n : ℕ) {η : ℝ}
    (he : 0 < η) (hn : (n+1 : ℝ)*η = a) :
    gap (f.W I w I (a+b)) (f.E w I a ⊔ f.E w (I.shift f.P) b) ≤
      f.r I * f.avg I * a * η := by
  have ht := add_nonneg ha.le hb
  have htw : a+b ≤ w := by linarith only [ht,hw]
  have g : f.Fit I w (a+b) := ⟨ht, htw, f.shrink ht hD le_rfl⟩
  let X := f.E w I a ⊔ f.E w (I.shift f.P) b
  let c := f.F I * (a+b)^2/2
  have area (J) : len (f.W I w J (a+b)) = f.r J * c := by
    rw [W, (g.e J).len_tri]; unfold c; ring
  suffices f.r I * (c + (-a * η) * f.avg I) ≤ len (f.W I w I (a+b) ⊓ X) by
    rw [gap_eq, area I]
    exact (sub_le_sub le_rfl this).trans (by apply le_of_eq; ring)
  apply f.localize ht htw _ _ _ (n * (b+η) * a) (by positivity)
  intro J hj
  have hs : f.W I w J (a+b) ≤ f.E w J (a+b) := (g.e J).tri_le
  refine le_trans ?_ (len_mono (le_inf (inf_le_inf (f.W_band hj I) (le_refl X))
    (inf_le_left.trans hs)))
  have hx : f.E w J a ⊔ f.E w (J.shift f.P) b ≤ X :=
    sup_le_sup (f.E_le hj le_rfl) (f.E_le ((Band.shift_le_shift _).mpr hj) le_rfl)
  have hg := (gap_mono_left (f.W_freq hj J) X).trans ((gap_anti_right _ hx).trans
    (f.overlap_estimate rfl ha.le hb hw (f.shrink ht hD hj) he n hn))
  rw [gap_eq, area J] at hg
  have hma := mul_nonneg
    (mul_nonneg (mul_nonneg (f.r_nn J) (sub_nonneg.mpr (f.F_le_avg J))) ha.le) he.le
  linarith only [hg, hma]

/-- Two eval packets cover their common constant-denominator triangle
at level the sum of the ages. -/
theorem overlap :
    f.W I w I (a+b) ≤ f.E w I a ⊔ f.E w (I.shift f.P) b := by
  apply gap_eq_zero.mp
  refine le_antisymm ?_ (gap_nonneg ..)
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul a).const_mul
    (f.r I * f.avg I * a)
  rw [mul_zero, mul_zero] at h
  exact ge_of_tendsto' h fun n => f.overlap_step ha hb hw hD n (by positivity) (by field_simp)

/-- Hence contain all indicated rectangles in either band. -/
theorem overlap_rect (hj : J = I ∨ J = I.shift f.P)
    {y z : ℝ} (hz : z ≤ f.F I * (a+b-y)) :
    f.E w J y ⊓ f.Z w z ≤ f.E w I a ⊔ f.E w (I.shift f.P) b := by
  have ht := add_nonneg ha.le hb
  have g : f.Fit I w (a+b) :=
    ⟨ht, by linarith only [ht,hw], f.shrink ht hD le_rfl⟩
  have he : f.W I w J (a+b) = f.W I w I (a+b) :=
    hj.elim (by rintro rfl; rfl) g.shift
  exact (inf_le_inf le_rfl (f.Z_mono w hz)).trans
    (((g.e J).rect y).trans (he.le.trans (f.overlap ha hb hw hD)))

end Film

end SlotProof
end OAI.NumberTheory.BSD
