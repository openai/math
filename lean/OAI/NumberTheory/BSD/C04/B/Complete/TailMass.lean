module

public import OAI.NumberTheory.BSD.C04.B.Complete.TailParts
public import OAI.NumberTheory.BSD.C04.Slot.API

public section
noncomputable section

open Function hiding id_comp comp_id comp_assoc
open Filter Topology OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C04.TailData
open AC
open Bundle.Hom (comp_assoc id_comp comp_id red_sq red_comp)

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} (H : TailData A pr)
variable {B D : Box} {a b c w t : ℝ}

variable {p : pr}

/-- Independence of starting width. -/
private theorem drop_shift (ha : B.h * logp p ≤ a) (hab : a ≤ b)
    {d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (he : b-a = d-c) (t) :
    (H.rad B p hab).drop (H.v p) t = (H.rad B p hcd).drop (H.v p) t := by
  obtain ⟨q,hq⟩ := H.V.exists_ne p
  exact H.drop_sq p t (H.rad_comm B p q hab (by linarith) hac hcd he)
    (H.other hq ha hac t) (H.other hq (ha.trans hab) _ t)

private theorem iterate_drop (ha : B.h * logp p ≤ a) (hab : a ≤ b)
    (t) (n : ℕ) (hn : 0 < n) (hac : a ≤ c) (he : c-a = n * (b-a)) :
    (H.rad B p hac).drop (H.v p) t ≤ n * (H.rad B p hab).drop (H.v p) t := by
  induction n, hn using Nat.le_induction generalizing c with
  | base =>
    rw [Nat.cast_one, one_mul] at he ⊢
    have := sub_left_inj.mp he
    subst c
    exact le_rfl
  | succ n hn ih =>
    let d := a + n * (b-a)
    have had : a ≤ d := le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hab))
    rw [Nat.cast_succ, add_mul, one_mul] at he ⊢
    have he' : b-a = c-d := by dsimp [d]; linarith
    have hdc : d ≤ c := by linarith
    rw [← H.rad_comp B p had hdc]
    apply (H.drop_comp ..).trans
    exact add_le_add (ih had (add_sub_cancel_left ..))
      (H.drop_shift ha hab had hdc he' t).ge

def rate (B : Box) : ℝ := H.rho * B.M

def loss (B : Box) (p : pr) (hab : a ≤ b) : ℝ :=
  ⨆ t, (H.rad B p hab).drop (H.v p) t

private theorem le_of_mul {x y e : ℝ}
    (h : ∀ n : ℕ, 0 < n → n * x - e ≤ n * y) : x ≤ y := by
  by_contra! hlt
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (e / (x-y)))
  have hp : 0 < (n : ℝ) := (le_max_left ..).trans_lt hn
  have hb := (div_lt_iff₀ (sub_pos.mpr hlt)).mp ((le_max_right ..).trans_lt hn)
  linarith [h n (by exact_mod_cast hp)]

variable [SharpAPI]

private theorem drop_bdd (ha : H.high B ≤ a) (p) (hab : a ≤ b) :
    BddAbove (Set.range ((H.rad B p hab).drop (H.v p))) := by
  refine ⟨(H.U B b).mass - (H.U B a).mass, ?_⟩
  rintro _ ⟨t,rfl⟩
  exact (H.rad B p hab).drop_le _ (H.rad_bij ha p hab) t

theorem tendsto_loss (ha : H.high B ≤ a) (p) (hab : a ≤ b) :
    Tendsto ((H.rad B p hab).drop (H.v p)) atTop (𝓝 (H.loss B p hab)) :=
  tendsto_atTop_ciSup ((H.rad B p hab).drop_mono _ (H.rad_bij ha p hab)) (H.drop_bdd ha p hab)

private theorem raw_lower (ha : B.h * logp p ≤ a) (hi : H.high B ≤ a) (hab : a ≤ b) :
    (H.rho * B.h * (b - a)) * (B.band.lower * B.band.ell) ≤ H.loss B p hab := by
  apply le_of_mul (e := B.h * logp p * B.band.lower * (H.rho * B.m))
  intro n hn
  have ha' := (crit B p).trans ha
  let c := a + n * (b-a)
  have hac : a ≤ c := le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hab))
  have he : c-a = n * (b-a) := add_sub_cancel_left ..
  let t := B.depthLo p (c-a)
  calc
    _ = t * (H.U B a).rank := by
      rw [H.rank_U ha']
      dsimp only [t, Box.depthLo, Box.m]; rw [he]; ring
    _ ≤ (H.rad B p hac).drop (H.v p) t := by
      rw [H.drop_red_zero p t _ (H.lower B p (B.m_pos.trans_le ha') hac)]
      exact mul_le_mul_of_nonneg_right (le_max_left ..) (Bundle.rank_nonneg _)
    _ ≤ _ := (H.iterate_drop ha hab t n hn hac he).trans (mul_le_mul_of_nonneg_left
      (le_ciSup (H.drop_bdd hi p hab) t) (Nat.cast_nonneg _))

/-- The sharp lower bound from subdivision and iteration. -/
theorem lower_loss (ha : B.h * logp p ≤ a) (hi : H.high B ≤ a) (hab : a ≤ b) :
    H.rate B * (b - a) ≤ H.loss B p hab := by
  let L := H.rho * B.h * (b - a)
  let M := B.band.upper - B.band.lower
  rw [show H.rate B * (b-a) = L * M by dsimp [L,M,rate,Box.M]; ring]
  have lim : Tendsto (fun δ => L * (M - δ)) (𝓝[>] 0) (𝓝 (L * (M - 0))) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).const_sub M).const_mul L
  rw [sub_zero] at lim
  apply le_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  obtain ⟨s,hs,hδ⟩ := Band.exists_parts_lower B.band.lt.le (show 0 < δ from hδ)
  calc
    _ ≤ L * (∑ i ∈ s, i.lower * i.ell) := mul_le_mul_of_nonneg_left hδ.le
      (mul_nonneg (mul_nonneg H.rho_nonneg B.pos.le) (sub_nonneg.mpr hab))
    _ ≤ ∑ i ∈ s, H.loss (B.onBand i) p hab := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => H.raw_lower (B := B.onBand i) ha hi hab
    _ = _ := by
      refine tendsto_nhds_unique (tendsto_finsetSum s fun i _ =>
        H.tendsto_loss (B := B.onBand i) hi p hab) ?_
      exact (H.tendsto_loss hi p hab).congr (H.drop_sum p hs ha hab)

theorem rate_le (ha : B.h * logp p ≤ a) (hi : H.high B ≤ a) (hab : a ≤ b)
    {x : ℝ} (h : ∀ t, (H.rad B p hab).drop (H.v p) t ≤ x) :
    H.rate B * (b-a) ≤ x :=
  (H.lower_loss ha hi hab).trans (ciSup_le h)

def corrected (B : Box) (w : ℝ) := (H.U B w).mass - H.rate B * w

def intercept (B : Box) := ⨆ w, H.corrected B (max (H.high B) w)

/-- Target mass of the completed slot. -/
def target (B : Box) (w : ℝ) := H.rate B * w + H.intercept B

omit [SharpAPI] in
theorem target_sub (B : Box) (a b) :
    H.target B b - H.target B a = H.rate B * (b-a) := by
  rw [target,target,mul_sub,add_sub_add_right_eq_sub]

omit [SharpAPI] in
theorem mass_adjust (B : Box) (w) :
    (H.U B w).mass = H.target B w + (H.corrected B w - H.intercept B) := by
  rw [target,corrected]; abel

omit [SharpAPI] in
theorem high_m (B : Box) : B.m ≤ H.high B :=
  (crit B H.p).trans (H.high_p B)

private theorem corrected_mono (ha : H.high B ≤ a) (hab : a ≤ b) :
    H.corrected B a ≤ H.corrected B b := by
  have h := H.rate_le ((H.high_p B).trans ha) ha hab
    ((H.rad B H.p hab).drop_le _ (H.rad_bij ha H.p hab))
  rw [mul_sub] at h
  rw [corrected,corrected]; linarith only [h]

omit [SharpAPI] in
private theorem corrected_bound (hb : H.high B ≤ b) (w) :
    H.corrected B b ≤ H.rho * B.budget H.C w - H.rate B * w := by
  have hm := (H.high_m B).trans hb
  rw [corrected, H.mass_U hm]
  refine (sub_le_sub (H.tail.price B hm) le_rfl).trans_eq ?_
  unfold rho rate Box.budget
  ring

omit [SharpAPI] in
theorem target_bound (B : Box) (w) : H.target B w ≤ H.rho * B.budget H.C w := by
  rw [target, ← le_sub_iff_add_le']
  exact ciSup_le fun _ => H.corrected_bound (le_max_left ..) w

theorem tendsto_corrected (B : Box) :
    Tendsto (H.corrected B) atTop (𝓝 (H.intercept B)) := by
  have lim : Tendsto (fun w => H.corrected B (max (H.high B) w)) atTop (𝓝 (H.intercept B)) := by
    refine tendsto_atTop_ciSup (fun _ _ h =>
      H.corrected_mono (le_max_left ..) (max_le_max le_rfl h)) ?_
    refine ⟨H.rho * B.budget H.C 0 - H.rate B * 0, ?_⟩
    rintro _ ⟨w,rfl⟩
    exact H.corrected_bound (le_max_left ..) 0
  apply lim.congr'
  filter_upwards [eventually_ge_atTop (H.high B)] with w hw
  rw [max_eq_right hw]

end OAI.NumberTheory.BSD.C04.TailData
