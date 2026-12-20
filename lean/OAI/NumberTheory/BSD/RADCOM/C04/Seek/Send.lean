module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Road
public import OAI.NumberTheory.BSD.RADCOM.ST.SectorChebot
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Pay
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Grid
import OAI.NumberTheory.RankCircuits.Place.API

/-!
# Sending via log windows

At a fixed finite stage, a valid simplex can be translated into
the preferred color in any given finite union of log windows (set
of new starts, shifted by x). For fixed windows, as x grows this
provides lists up to a specified fee (`send_window`).

Application: sending small-simplex hits into the bins.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find

open Filter OAI.NumberTheory.RankCircuits Module Real MeasureTheory
open scoped Classical BigOperators

variable {E : Curve} {g : ℕ}

private lemma frob_place {F K : NF} [IsGalois ℚ F] {p} (v : FinEmb K p)
    (h : F ≤ K) (hu : Unram F p) :
    (placeAbs v).frob.restrictNormal F =
      frobeniusAt (v.comp (NF.incl h).toRingHom) := by
  have e : (placeAbs v).frob.restrictNormal F = ((placeAbs v).restr F).frob :=
    ((placeAbs v).isFrob_frob.restrict F).unique hu
  rw [e, placeAbs, ← AV.down_eq _ h, ← AV.frob_av (p := p)]
  rfl

private def preferred (K : NF) (c : Color E) (p : Nat.Primes) : Finset (FinEmb K p) :=
  Finset.univ.filter (fun v => (placeAbs v).frob ∈ c.colors)

private lemma color_density [LogChebot] {K : NF} (c : Color E)
    (h : E.packetField c.depth ≤ K) :
    LogDensity (fun p => ∑ v ∈ preferred K c p, placeWeight K ⟨p,v⟩ * pWeight p)
      (1 / c.degree) := by
  suffices d : LogDensity
      (fun p => 𝔼 v : FinEmb K p, if (placeAbs v).frob ∈ c.colors then pWeight p else 0)
      (1 / c.degree) by
    refine d.congr (.of_forall fun p => ?_)
    beta_reduce
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
      preferred, div_eq_inv_mul, ← Finset.sum_filter, Finset.mul_sum]
  cases c with
  | all =>
    have d := @LogChebot.expect_emb_comp _ ℚ K _ _ (IsGalois.self ℚ) _ _ (algebraMap ℚ K) 1
    simp only [finrank_self,Nat.cast_one] at d
    refine d.congr (.of_forall fun p => Finset.expect_congr rfl fun v _ => ?_)
    rw [ite_eq_left, ite_eq_left]
    · trivial
    · ext a
      simp
  | single k σ =>
    apply (LogChebot.expect_emb_comp (NF.incl h).toRingHom σ).congr
    filter_upwards [cofinite_unram (E.packetField k)] with p hu
    refine Finset.expect_congr rfl fun v _ => ?_
    rw [← frob_place v h hu]
    rfl

namespace Play.Ready
variable [LogChebot] {s : Play E g} (h : s.Ready)
include h

/-- Translate to a log window. The set `I` is relative to the new base x:
include translated simplices with new start in x + I. To give a lower
bound on the total prices we use `A` (the lower endpoint or even a
lower bound). Also require Frobenius to match color, so inverse
Frobenius puts the translated simplex on the preferred color. -/
public lemma send_window {f : Sim E g} (vf : f.Valid s.W s.k)
    {I : Set ℝ} (mI : MeasurableSet I) (bI : Bornology.IsBounded I)
    (zI : volume (frontier I) = 0) {A} (low : A ∈ lowerBounds I)
    {fee} (pay : fee < exp A * f.box.h * volume.real I / (s.W * f.color.degree)) :
    ∀ᶠ x in atTop, ∀ target,
      (∀ t, f.box.lo + t - x ∈ I → ∀ σ ∈ f.color.colors,
        s.S.sim (f.translate t σ⁻¹) ∈ target) →
      s.Sends (exp x * s.W) fee (s.S.sim f) target := by
  have lt : fee * s.W < exp A * f.box.h * (volume.real I * (1 / f.color.degree)) := by
    rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_right_comm _ s.W⁻¹, ← div_eq_mul_inv,
      lt_div_iff₀ h.Wp] at pay
    simpa only [one_div,mul_assoc] using pay
  have lim := (color_density f.color ((E.packetField_mono vf.depth).trans h.sub) mI bI zI).const_mul
    (exp A * f.box.h)
  have shift : Tendsto (fun x => x - f.box.lo) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have good := eventually_logWindow bI.bddBelow
    ((cofinite_unram (E.packetField s.k)).and (h.prices.translate f vf _ (pow_pos h.qp 3)))
  filter_upwards [shift.eventually good, shift.eventually (lim.eventually (le_mem_nhds lt))]
    with x ok total target use
  have mem p (hp : p ∈ logWindow (x - f.box.lo) I) : f.box.lo + logPrime p - x ∈ I := by
    rw [add_comm, ← sub_sub_eq_add_sub]
    exact (mem_logWindow bI.bddAbove).mp hp
  refine ⟨(logWindow (x - f.box.lo) I).sigma (preferred s.field f.color),
    fun v => f.box.h * f.box.nuLo * logPrime v.1, ?_, ?_⟩
  · rw [mul_left_comm]
    apply (mul_le_mul_of_nonneg_left total (exp_pos _).le).trans
    rw [← mul_assoc, Finset.mul_sum, Finset.sum_sigma]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by unfold placeWeight; positivity)
    rw [← mul_assoc, ← exp_add, pWeight, ← exp_logPrime, ← mul_div_assoc,
      div_le_iff₀ (exp_pos _), mul_right_comm _ (logPrime _),
      mul_assoc _ f.box.nuLo, Band.nuLo, ← exp_add, mul_comm (exp _)]
    have := logPrime_pos p
    gcongr _ * exp ?_ * _
    linarith only [low (mem p hp)]
  rintro ⟨p,v⟩ hv
  obtain ⟨hp,vpref⟩ := Finset.mem_sigma.mp hv
  obtain ⟨hu,close⟩ := ok p hp
  exact ⟨mul_pos (mul_pos vf.pos f.box.nuLo_pos) (logPrime_pos _),_,
    use _ (mem _ hp) _ (Finset.mem_filter.mp vpref).2,
    close v _ (frob_place v h.sub hu)⟩

end Play.Ready

public lemma Color.auth {k} {τ : Gal((E.packetField k)/ℚ)} {σ}
    (mem : σ ∈ (Color.single k τ).colors) :
    (Color.single k τ).act σ⁻¹ = .single k 1 := by
  change Color.single k (AlgEquiv.restrictNormalHom _ σ⁻¹ * τ) = _
  rw [map_inv, (show AlgEquiv.restrictNormalHom _ σ = τ from mem), inv_mul_cancel]

namespace Play.Ready
variable {s : Play E g}

private lemma null_rim {ι : Type} [Finite ι] (W : ι → Set ℝ)
    (h : ∀ i, volume (frontier (W i)) = 0) :
    volume (frontier (⋃ i, W i)) = 0 := by
  refine measure_mono_null ?_ (measure_iUnion_null h)
  rintro x ⟨hx, hx'⟩
  rw [closure_iUnion_of_finite] at hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨i,hi,fun a => hx' (interior_mono (Set.subset_iUnion W i) a)⟩

private def slit (s : Play E g) (b : Fin s.n) :=
  Set.Ioc (binL s.n b * s.radius) (binU s.n b * s.radius)

variable (h : s.Ready)
include h

private lemma volume_slit :
    volume.real (⋃ b, slit s b) = (1 - 2/s.n) * s.radius := by
  have dj {b b' : Fin s.n} (lt : b < b') : Disjoint (slit s b) (slit s b') :=
    Set.Ioc_disjoint_Ioc_of_le (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (by positivity)).trans (bin_gap h.three lt)) h.radp.le)
  unfold slit at dj ⊢
  rw [measureReal_iUnion_fintype
    (fun _ _ ne => (lt_or_gt_of_ne ne).elim dj (fun e => (dj e).symm))
    (fun _ => measurableSet_Ioc) (fun _ => by simp)]
  simp_rw [volume_real_Ioc, ← sub_mul, binU, add_sub_cancel_left,
    max_eq_left (mul_nonneg (binWidth_pos h.three).le h.radp.le)]
  rw [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_assoc,binWidth,mul_div_cancel₀ _ h.np.ne']

private lemma in_extra {d} (tor : s.Tor d) {r} {σ}
    (pref : σ ∈ s.color.colors) {c : Cluster E g} {t}
    (m : (s.shape d r).box.lo + t - c.x ∈ ⋃ b, slit s b) :
    s.S.sim ((s.shape d r).translate t σ⁻¹) ∈ s.extra (s.roadDeck c (rest g)) := by
  obtain ⟨b,lb,ub⟩ := Set.mem_iUnion.mp m
  let e : Cluster E g := ⟨c.x, fun i => E.gal σ⁻¹ (d.P i)⟩
  let u := ((s.shape d r).box.lo + t - c.x) / s.radius
  have mem : e ∈ s.roadDeck c (rest g) := road_member.mpr (member_rest.mpr
    ⟨rfl,fun i => (E.gal_grid ..).mpr (tor i)⟩)
  refine ⟨e,mem,b,u,⟨(lt_div_iff₀ h.radp).mpr lb,(div_le_iff₀ h.radp).mpr ub⟩,
    congrArg s.S.sim (Sim.ext ?_ (Color.auth pref).symm rfl rfl)⟩
  have eq : e.x + u * s.radius = (s.shape d r).box.lo + t := by
    rw [show e.x = c.x from rfl, div_mul_cancel₀ _ h.radp.ne']
    ring
  refine Box.ext (Band.ext ((h.shape ..).lo.trans eq) ?_)
    ((h.shape ..).height.trans (h.shape d r).height.symm)
  change _ = (s.shape d r).box.hi + t
  rw [(h.shape ..).hi,eq,(h.shape ..).lo,(h.shape ..).hi,add_right_comm]

variable [LogChebot]

/-- Coverage from the launch deck. -/
public lemma send_deck {deck : Finset (Cluster E g)} (tor : ∀ d ∈ deck, s.Tor d) :
    ∀ᶠ x in atTop, ∀ a ∈ s.pool deck, ∀ c : Cluster E g, c.x = x →
      s.Sends (exp x * s.W) ((1 - 4 / s.n) * v s.n s.j 0) a
        (s.extra (s.roadDeck c (rest g))) := by
  rw [eventually_all_finset]
  intro a ha
  obtain ⟨d,md,_,r,_,_,rfl⟩ := pool_mem_small h ha
  have valid := h.valid (fun i => s.tor_rational (tor d md i)) r
  have low : 0 ∈ lowerBounds (⋃ b, slit s b) := by
    intro x hx
    obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hx
    exact (mul_nonneg (binL_nonneg h.three _) h.radp.le).trans hb.1.le
  apply (h.send_window valid (I := ⋃ b, slit s b) (.iUnion (fun _ => measurableSet_Ioc))
    (Bornology.isBounded_iUnion.mpr fun _ => Metric.isBounded_Ioc ..)
    (null_rim _ (fun _ => LogDensity.null_frontier_interval Set.Ioo_subset_Ioc_self
      Set.Ioc_subset_Icc_self)) low _).mono
  · rintro _ sent c rfl
    exact sent _ (fun _ m _ pref => h.in_extra (tor d md) pref m)
  · rw [exp_zero,one_mul,(h.shape ..).height,h.volume_slit,mul_left_comm,← sq,
      ell_sq h.Wp.le h.dp.le, mul_comm (s.W * s.deg), ← mul_assoc]
    change _ < _ / (s.W * s.deg)
    rw [mul_div_cancel_right₀ _ (mul_pos h.Wp h.dp).ne']
    exact mul_lt_mul_of_pos_right (sub_lt_sub_left
      (div_lt_div_of_pos_right (by norm_num) h.np) 1) (h.vp _)

/-- Sending to translates covering the new road band. For bandwidth
at least `1 / N`, the shortened window (to account for the width
of the road) loses a negligible part of the price. -/
public lemma send_road {f : Sim E g} (vf : f.Valid s.W s.k)
    (wide : 1 / N s.n ≤ f.box.ell)
    {fee} (pay : fee ≤ exp (-f.box.ell) * f.prob s.W - slack s.n / 8) :
    ∀ᶠ x in atTop, ∀ target,
      (∀ t σ, σ ∈ f.color.colors →
        (s.span x).band ≤ (f.translate t σ⁻¹).box.band →
        s.S.sim (f.translate t σ⁻¹) ∈ target) →
      s.Sends (exp x * s.W) fee (s.S.sim f) target := by
  have low : -f.box.ell ∈ lowerBounds (Set.Ioc (2*s.radius - f.box.ell) 0) :=
    fun _ hm => (le_add_of_nonneg_left (by pmoney h only)).trans hm.1.le
  apply (h.send_window vf measurableSet_Ioc (Metric.isBounded_Ioc ..)
    (LogDensity.null_frontier_interval Set.Ioo_subset_Ioc_self Set.Ioc_subset_Icc_self)
    low _).mono
  · intro x sent target hit
    apply sent
    rintro t ⟨ht,ht'⟩ σ pref
    apply hit _ _ pref
    rw [Band.le_def,(h.span _).lo,(h.span _).hi]
    refine ⟨sub_nonpos.mp ht', ?_⟩
    change _ ≤ f.box.hi + t
    rw [Band.ell] at ht
    linarith only [ht]
  · rw [volume_real_Ioc, zero_sub, neg_sub, max_eq_left (by pmoney h only [wide]),
      mul_sub, sub_div, mul_assoc, mul_div_assoc]
    apply pay.trans_lt
    rw [Sim.prob, Box.mass, sub_lt_sub_iff_left]
    pmoney h only [wide, show f.box.h * f.box.ell ≤ s.W from vf.mass,
      vf.pos, f.color.one_le_degree]

end Play.Ready
end OAI.NumberTheory.BSD.RADCOM.Find
