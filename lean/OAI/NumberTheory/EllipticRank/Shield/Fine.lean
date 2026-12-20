module

public import OAI.NumberTheory.EllipticRank.Shield.Mesh
public import OAI.NumberTheory.EllipticRank.Shield.Lower

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 4096

namespace Deck
variable {plain : Bool} {z : Plates plain} [HIdx z.L] (t : Deck z)

abbrev span := t.s.m z.n

lemma weight_nonneg (a : Stencil) (i : a.I) : 0 ≤ t.weight a i := by
  unfold weight
  rtrop [t.density_bounds a i]

private lemma density_sum_std {L : Type} [Fintype L] [Nonempty L]
    (n : ℕ) [Fintype (Fin n)] (b : L → ℕ) (h : ∀ k, b k < n) :
    (∑ i : Fin n, (∑ k, if b k = i then (1:ℝ) else 0) / Fintype.card L) = 1 := by
  rw [← Finset.sum_div, div_eq_one_iff_eq (by positivity), Finset.sum_comm]
  suffices ∀ k, (∑ i : Fin n, if b k = i then (1:ℝ) else 0) = 1 by simp [this]
  intro k
  rw [Finset.sum_eq_single (⟨b k, h k⟩ : Fin n)]
  · simp
  · intros; split; exact False.elim (by simp_all)
    rfl
  · simp

lemma weight_sum (a : Stencil) [z.G.Small a.I] :
    Scale.sum (t.weight a) = 1 := by
  unfold weight
  rw [Scale.sum_res (by legal) (fun i => by trop [t.density_bounds a i]), ← z.G.res_one]
  apply congrArg
  have ne := z.nonempty
  have b := a.bound
  standardize with ne b
  rw [FMeasure.eval_count]
  simp only [Function.comp_apply, decide_eq_true_eq]
  exact @density_sum_std _ _ ne _ (Fintype.ofFinite _) _ (fun _ => b _)

abbrev spanNorm := ((t.span : ℝˢ)+1) / z.n

lemma norm_mod : z.G.Mod t.spanNorm := by
  unfold spanNorm span
  trop [t.live,t.s.m_bounds z.n]

variable (p : Profile t.span) {n : ℕˢ} (hn : 0 < n)

lemma mu_width (i : HFin n) :
    (t.out (p.high hn) i).mu - (t.out (p.low hn) i).mu ≤ t.spanNorm / n := by
  unfold out cut Slot.mu Slot.ell
  rw [z.notch_t, z.notch_t, z.notch_I, z.notch_I, ← sub_mul]
  have hw := p.width hn i
  have npos : 0 < (n : ℝˢ) := by standardize with hn; exact_mod_cast hn
  have pos : 0 ≤ t.spanNorm / n :=
    div_nonneg (div_nonneg (by standardize; positivity) (by trop)) npos.le
  apply le_trans _ (show t.spanNorm / n * t.s.I.ell ≤ t.spanNorm / n by
    exact mul_le_of_le_one_right pos t.s.ell_lt.le)
  apply mul_le_mul_of_nonneg_right _ t.s.ell_pos.le
  rw [sub_le_iff_le_add, ← min_add_add_left]
  apply min_le_min (by simpa using pos)
  rw [spanNorm, div_right_comm _ (z.n:ℝˢ), ← add_div, ← max_add_add_left]
  exact div_le_div_of_nonneg_right
    (max_le_max (hw.trans_eq (add_comm ..))
      (le_add_of_nonneg_left (div_nonneg (by standardize; positivity) npos.le)))
    (by trop)

variable [Pages z]

omit [Pages z] in
lemma legal_vol_row (a : Stencil) :
    Legal (fun i => (z.B * z.unit) * z.G.res (t.out a i).mu * t.weight a i) :=
  (show ∀ m : a.I → z.G.R, Legal m →
    Legal (fun i => (z.B * z.unit) * m i * t.weight a i) by intros; legal)
    _ (t.legal_out_mu a)

lemma width [z.G.Small (p.low hn).I] [z.G.Small (p.high hn).I] (mod : z.G.Mod n)
    (hz : Thin z) :
    t.vol (p.high hn) - t.vol (p.low hn) ≤
      (z.B * z.unit) * (z.G.res t.spanNorm / z.G.res n) := by
  rw [t.vol_formula _ hz,t.vol_formula _ hz]
  refine le_trans (Scale.sum_sub (t.legal_vol_row (p.high hn)) (t.legal_vol_row (p.low hn))).ge ?_
  let c := (z.B * z.unit) * (z.G.res t.spanNorm / z.G.res n)
  have e : Scale.sum (fun i => c * t.weight (p.high hn) i) = c := by
    rw [Scale.sum_mul c (t.legal_weight _), t.weight_sum, mul_one]
  refine le_trans (Scale.sum_mono ?_ (by legal) ?_) e.le
  · exact (show ∀ f g : (p.high hn).I → z.G.R, Legal f → Legal g →
        Legal (fun i => f i - g i) by intros; legal)
      _ _ (t.legal_vol_row _) (t.legal_vol_row (p.low hn))
  · intro i
    rw [show t.weight (p.low hn) i = t.weight (p.high hn) i from rfl,
      ← sub_mul, ← mul_sub]
    apply mul_le_mul_of_nonneg_right _ (t.weight_nonneg ..)
    apply mul_le_mul_of_nonneg_left _
      (mul_nonneg (by unfold Params.B; rtrop) z.unit_nonneg)
    have g : z.Live (t.out (p.high hn) i) := t.cut_live _
    have f : z.Live (t.out (p.low hn) i) := t.cut_live _
    have n1 : (1 : ℝˢ) ≤ n := by standardize with hn; exact_mod_cast hn
    have aux {x y c : ℝˢ} (hx : z.G.Mod x) (hy : z.G.Mod y) (hc : z.G.Mod c)
        (h : x-y ≤ c / n) : z.G.res x - z.G.res y ≤ z.G.res c / z.G.res n := by
      rw [← Scale.res_sub hx hy, ← Scale.res_div hc mod (by trop only [n1]),
        Scale.res_le_iff (by trop only [hx,hy]) (by trop only [hc,n1])]
      trop only [h]
    exact aux (by trop only [g]) (by trop only [f]) t.norm_mod (t.mu_width p hn i)

private lemma big {G : Scale} (x : G.R) :
    ∃ n : ℕˢ, 0 < n ∧ G.Mod n ∧ x ≤ G.res n := by
  obtain ⟨n,hn,l,u⟩ : ∃ n : ℕˢ, 0 < n ∧ x.val ≤ n ∧ (n:ℝˢ) ≤ max x.val 1 + 1 := by
    generalize x.val = y
    standardize
    exact ⟨_, Nat.ceil_pos.mpr (lt_max_of_lt_right zero_lt_one),
      le_trans (le_max_left ..) (Nat.le_ceil (max y 1)),
      (Nat.ceil_lt_add_one (le_max_of_le_right zero_le_one)).le⟩
  have mod : G.Mod n := by trop
  exact ⟨n,hn,mod,by rtrop⟩

lemma fine (hz : Thin z) {ε : z.G.R} (h : 0 < ε) :
    ∃ a b : Stencil, ∃ _ : z.G.Small a.I, ∃ _ : z.G.Small b.I,
      (∀ k, a.depth k ≤ p.target k) ∧ (∀ k, p.target k ≤ b.depth k) ∧
      t.vol b - t.vol a ≤ ε := by
  obtain ⟨k,g,l,v⟩ := big (z.B * z.unit * z.G.res t.spanNorm / ε)
  have n1 : (1 : ℝˢ) ≤ k := by standardize with g; exact_mod_cast g
  have pos : 0 < z.G.res k := by rtrop only [l,n1]
  have la : z.G.Small (p.low g).I := Scale.small_hFin l
  have lb : z.G.Small (p.high g).I := Scale.small_hFin l
  refine ⟨_,_,la,lb,p.below g,p.above g,(t.width p g l hz).trans ?_⟩
  rwa [← mul_div_assoc, div_le_iff₀ pos, mul_comm ε, ← div_le_iff₀ h]
