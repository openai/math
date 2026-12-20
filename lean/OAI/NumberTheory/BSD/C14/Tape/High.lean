module

public import OAI.NumberTheory.BSD.C14.Tape.Test
import OAI.NumberTheory.BSD.C14.Dual.Rebate
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen Topology

namespace OAI.NumberTheory.BSD.C14.Loom

namespace High
open AC

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {p r : pr} {X : Loom V p r} {B C D : Box}
variable {N w : ℝ}

def surviving (f : X.Flags) (S : Finset (Test C N w)) (x : ℝ) : (X.tape w).DCut :=
  Wire.survivor (X.early f) (X.antenna C) S x

theorem anti (f : X.Flags) (S : Finset (Test C N w)) :
    Antitone (surviving f S) :=
  fun _ _ h => Finset.inf_mono (fun _ hi =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.trans h⟩)

def volume (f : X.Flags) (S : Finset (Test C N w)) :=
  ∫ x in (0:ℝ)..N, len (surviving f S x)

section
variable [SlotAPI] (ok : X.OK) {ι : Type} [Fintype ι] {P : ι → Box}
  (apart : Pairwise fun i j => (P i).Apart (P j)) (total : ∑ i, (P i).m = w)
include ok apart total

theorem pack (U : (X.tape w).DCut) :
    ∑ i, len ((X.eval (P i) w).fiber.dcomap U) ≤ len U := by
  simp_rw [DCut.len_def, Hom.ofDual_dcomap, Finset.sum_sub_distrib]
  apply sub_le_sub
  · change ∑ i, (X.slot (P i) w).rank ≤ (X.tape w).rank
    simp_rw [ok.slot_rank]
    rw [← Finset.mul_sum, total, ok.tape_rank]
    exact mul_le_mul_of_nonneg_left (le_max_left ..) ok.pos.le
  · rw [← Cut.len_pi, ← Hom.len_map_of_injective (ok.jointFiber_injective apart total.ge)]
    apply len_mono
    rw [Hom.map_le]
    intro x hx
    exact Cut.mem_pi.mpr fun _ => Hom.map_mem _ hx


theorem pack_area (hN : 0 ≤ N) (f : X.Flags) (S : Finset (Test C N w)) :
    ∑ i, pullArea f (P i) S ≤ volume f S := by
  have h i : IntervalIntegrable
      (fun x => len ((X.eval (P i) w).fiber.dcomap (surviving f S x))) MeasureTheory.volume 0 N :=
    Antitone.intervalIntegrable fun _ _ le =>
      len_mono (Hom.dcomap_mono _ (anti f S le))
  change ∑ i, ∫ x in (0:ℝ)..N, len ((X.eval (P i) w).fiber.dcomap (surviving f S x)) ≤ _
  rw [← intervalIntegral.integral_finsetSum (fun i _ => h i)]
  exact intervalIntegral.integral_mono hN
    (Antitone.intervalIntegrable fun _ _ le =>
      Finset.sum_le_sum fun i _ => len_mono (Hom.dcomap_mono _ (anti f S le)))
    (Antitone.intervalIntegrable fun _ _ le => len_mono (anti f S le))
    (fun _ => pack ok apart total _)

theorem scale (hN : 0 ≤ N) (f : X.Flags) (S : Finset (Test C N w)) (d : ℝ)
    (h : ∀ i, (P i).m * d ≤ pullArea f (P i) S) :
    w * d ≤ volume f S := by
  refine le_trans ?_ (pack_area ok apart total hN f S)
  exact le_trans (by rw [← Finset.sum_mul, total]) (Finset.sum_le_sum (fun i _ => h i))

end


/-! ## Shape estimates -/

def loss (C : Box) (l h : ℝ) :=
  l * C.h + C.band.ell * h

theorem loss_nonneg (B C : Box) : 0 ≤ loss C B.band.ell B.h :=
  add_nonneg (mul_pos B.band.ell_pos C.pos).le (mul_pos C.band.ell_pos B.pos).le

theorem coverage (B C : Box) :
    C.m - loss C B.band.ell B.h < (C.band.ell - B.band.ell) * (C.h - B.h) := by
  unfold loss Box.m
  cash only [mul_pos B.band.ell_pos B.pos]

def slackShape (p r : Nat.Primes) (C : Box) (l h : ℝ) :=
  h * logp p + h * logp r + loss C l h + h*l

def costShape (K w l h : ℝ) :=
  Real.exp l * (w + K*h*Real.log (2/l))

def duration (p : Nat.Primes) (a l h : ℝ) :=
  (a + h*logp p) * Real.exp l

def room (p r : Nat.Primes) (C : Box) (K w ρ m l h : ℝ) :=
  ρ * (m + (w - slackShape p r C l h) - costShape K w l h)

variable {K a d : ℝ}

theorem frequency (B : Box) :
    B.band.lower * Real.exp B.band.ell = B.band.upper := by
  rw [Band.exp_ell, mul_div_cancel₀ _ B.band.lower_pos.ne']


theorem budget (B : Box) (hK : 0 ≤ K) (hw : 0 ≤ w) :
    B.budget K w ≤ B.m * (B.band.lower * costShape K w B.band.ell B.h) := by
  rw [Box.budget, costShape, ← mul_assoc B.band.lower, frequency, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right B.m_mul_upper
    (add_nonneg hw (mul_nonneg (mul_nonneg hK B.pos.le) B.band.log_pos.le))

theorem dur (p : Nat.Primes) (B : Box) (a : ℝ) :
    B.depthHi p a = B.band.lower * duration p a B.band.ell B.h := by
  rw [Box.depthHi, duration, mul_left_comm B.band.lower, frequency]


/-- Small band length, then small height, with mass an exact submultiple. -/
private theorem thin (P : ℝ → ℝ → Prop)
    (hp : ∀ᶠ l in 𝓝[>] 0, ∀ᶠ h in 𝓝[>] 0, P l h) (hw : 0 < w) :
    ∃ B : Box, P B.band.ell B.h ∧ ∃ n : ℕ, 1 ≤ n ∧ n * B.m = w := by
  obtain ⟨l,hl,hl',hlp⟩ : ∃ l : ℝ, 0 < l ∧ l < 0.54 ∧ ∀ᶠ h in 𝓝[>] 0, P l h :=
    (eventually_mem_nhdsWithin.and
      ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num))).and hp)).exists
  let h (n : ℕ) := (w/l) / n
  have pos n (hn : 0 < n) : 0 < h n := div_pos (div_pos hw hl) (Nat.cast_pos.mpr hn)
  have ht : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
      (eventually_gt_atTop 0).mono pos⟩
  obtain ⟨n,hn,hp⟩ := ((eventually_gt_atTop 0).and (ht.eventually hlp)).exists
  let B : Box := ⟨⟨0,l,hl, (sub_zero l).le.trans hl'.le⟩, h n, pos n hn⟩
  have e : B.band.ell = l := sub_zero _
  refine ⟨B, e.symm ▸ hp, n, hn, ?_⟩
  rw [Box.m, e, ← mul_assoc]
  change _ * ((w/l) / n) * l = w

  rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne', div_mul_cancel₀ _ hl.ne']

theorem shape (p r : Nat.Primes) (C : Box) (K : ℝ) {ρ m : ℝ} (hd : d < ρ * m)
    (ha : a < N) (hw : 0 < w) :
    ∃ B : Box, (d < room p r C K w ρ m B.band.ell B.h ∧
      duration p a B.band.ell B.h < N ∧ B.h < C.h) ∧ ∃ n : ℕ, 1 ≤ n ∧ n * B.m = w := by
  refine thin (fun l h => d < room p r C K w ρ m l h ∧
    duration p a l h < N ∧ h < C.h) ?_ hw
  have h₁ : ContinuousAt (fun l => room p r C K w ρ m l 0) 0 := by
    simp only [room, slackShape, loss, costShape, zero_mul, mul_zero]
    fun_prop
  have h₂ : ContinuousAt (fun l => duration p a l 0) 0 := by unfold duration; fun_prop
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [h₁.eventually_const_lt
      (by simpa [room, costShape, slackShape, loss] using hd),
    h₂.eventually_lt_const (by simpa [duration] using ha)] with l hd' ha'
  have h₃ : ContinuousAt (room p r C K w ρ m l) 0 := by
    unfold room slackShape loss costShape
    fun_prop
  have h₄ : ContinuousAt (duration p a l) 0 := by unfold duration; fun_prop
  exact eventually_nhdsWithin_of_eventually_nhds
    ((h₃.eventually_const_lt hd').and ((h₄.eventually_lt_const ha').and (gt_mem_nhds C.pos)))


variable [A.TorsionComplete] [Rebate.Law V] [SlotAPI] [SharpAPI]
  (ok : X.OK) {f : X.Flags} (hf : X.GoodFlag f) (h0 : 0 ≤ f)
  (hb : X.Below f a) (hN : 0 ≤ N) (S : Finset (Test C N w))

include ok hf h0 hb hN

theorem room_bound
    (bound : X.DegreeBound K) (hK : 0 ≤ K) (hw : B.m ≤ w)
    (ht : duration p.val a B.band.ell B.h ≤ N)
    (offer : Offer p r B C (B.band.lower * (C.m - loss C B.band.ell B.h))) :
    B.band.lower * (B.m * room p.val r.val C K w X.rho (X.mean f) B.band.ell B.h) ≤
      B.band.lower * pullArea f B S + ∑ i ∈ S, bill f i := by
  have h := slot_paid ok hw (loss_nonneg B C) (mul_nonneg B.band.lower_pos.le hN)
    le_rfl offer hf h0 hb ((dur _ _ _).le.trans
      (mul_le_mul_of_nonneg_left ht B.band.lower_pos.le)) S
  have fee : (X.slot B w).fee ⊤ ≤
      X.rho * (B.m * (B.band.lower * costShape K w B.band.ell B.h)) := by
    rw [← ok.read_top B w, ← Loom.fee, ok.fee_top]
    exact (bound B w).trans (mul_le_mul_of_nonneg_left
      (budget B hK (B.m_pos.le.trans hw)) ok.pos.le)
  have earned := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left B.m_mul_lower ok.pos.le) (ok.mean_nonneg h0)
  rw [room, show slackShape _ _ _ _ _ = slack _ _ B _ from rfl]
  cash only [h, fee, earned]


variable [WindowPNT]

/-- Enough room, hence density d, on any sufficiently high shift of the slot. -/
theorem shift_bound
    (bound : X.DegreeBound K) (hK : 0 ≤ K) (hw : B.m ≤ w)
    (h : d < room p.val r.val C K w X.rho (X.mean f) B.band.ell B.h)
    (ht : duration p.val a B.band.ell B.h ≤ N) (lt : B.h < C.h) :
    ∀ᶠ x in atTop, (B.shift x).m * d ≤ pullArea f (B.shift x) S := by
  have freq : Tendsto (fun x => (B.shift x).band.lower) atTop atTop := by
    simp_rw [Box.shift_band, Band.shift_lower]
    exact Real.tendsto_exp_atTop.const_mul_atTop B.band.lower_pos
  filter_upwards [
    (freq.atTop_mul_const (mul_pos B.m_pos (sub_pos.mpr h))).eventually
      (eventually_ge_atTop (∑ i ∈ S, bill f i)),
    Offer.shifted V p r lt (coverage B C)] with x high offer
  specialize offer x 0 (sub_zero x)
  rw [Box.shift_zero] at offer
  have e := room_bound ok hf h0 hb hN S bound hK (B := B.shift x)
    (by simpa using hw) (by simpa using ht) (by simpa using offer)
  rw [B.shift_m]
  rw [B.shift_m, B.shift_h, show (B.shift x).band.ell = B.band.ell from Band.shift_ell ..] at e
  apply le_of_mul_le_mul_left _ (B.shift x).band.lower_pos
  cash only [e, high]


theorem pack_bound (ha : a < N) (hw : 0 < w) (hd : d < X.rho * X.mean f) :
    w * d ≤ volume f S := by
  obtain ⟨K,hK,bound⟩ : ∃ K ≥ 0, X.DegreeBound K := by
    obtain ⟨k,h⟩ := ok.degree_bound
    exact ⟨_, le_max_left 0 k, h.mono (le_max_right ..)⟩
  obtain ⟨B,⟨h,ht,lt⟩,n,hn,hm⟩ := shape p.val r.val C K hd ha hw
  have mw : B.m ≤ w :=
    le_trans (le_mul_of_one_le_left B.m_pos.le (by exact_mod_cast hn : (1:ℝ) ≤ n)) hm.le
  obtain ⟨x,hx⟩ := eventually_atTop.mp
    (shift_bound ok hf h0 hb hN S bound hK mw h ht.le lt)
  let P (i : Fin n) := B.shift (x + i.val)
  have ordered {i j : Fin n} (h : i < j) : (P i).Apart (P j) := by
    have jump : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    left
    change B.band.hi + (x + i.val) ≤ B.band.lo + (x + j.val)
    cash only [jump, B.band.short]
  have apart : Pairwise fun i j => (P i).Apart (P j) :=
    fun _ _ h => (lt_or_gt_of_ne h).elim ordered fun h => (ordered h).symm
  exact scale ok apart (by simpa [P] using hm) hN f S d
    (fun i => hx _ (le_add_of_nonneg_right (Nat.cast_nonneg i.val)))


theorem sched (C : Box) (ha : a < N) :
    Wire.Sched (X.early f) (X.antenna C) N (X.rho * X.mean f) := by
  intro w hw S
  have pos : 0 < w := (add_pos_of_nonneg_of_pos hN C.m_pos).trans hw
  apply (le_div_iff₀' pos).mp
  exact le_of_forall_lt_imp_le_of_dense fun _ hd =>
    (le_div_iff₀' pos).mpr (pack_bound ok hf h0 hb hN S ha pos hd)

omit hf h0 hb hN in
theorem high : X.HighBound := by
  intro f hf h0 C t
  obtain ⟨a, hb⟩ := hf.exists_below ok
  obtain ⟨N, h⟩ := exists_gt (max a (max 0 t))
  rw [max_lt_iff, max_lt_iff] at h
  exact ⟨N, h.2.2.le, sched ok hf h0 hb h.2.1.le C h.1⟩

end High

/-! ## Assembly -/

open AC

theorem Rebate.law {A : AC} [A.Tensor] {pr : Set Nat.Primes} (V : PlaceEnv A pr) :
    Rebate.Law V := by
  constructor
  intro M N f _ U H hu hh s t
  rw [sup_comm]
  have h := Place.sum_rebate V.place t f hu hh s (fun _ _ _ _ => V.coprime)
  simp only [V.wt_one, one_mul, Place.deficit, Place.len_dspec] at h
  exact h

theorem tapeResults [SlotAPI] [SharpAPI] [WindowPNT] : TapeResults := by
  constructor
  intro A _ _ pr V p r X ok
  let := Rebate.law V
  exact Assembly.theory ok ok.low (High.high ok)

end OAI.NumberTheory.BSD.C14.Loom
