module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Navigate
public import OAI.NumberTheory.BSD.RADCOM.ST.LogChebot
public import OAI.NumberTheory.HeckeWeil.AR.AngleAPI
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Send
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Drive
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Pay
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Galois
import OAI.NumberTheory.BSD.RADCOM.EC.Local.GalCongr

/-!
# Navigation: first step (axis zero) and conclusion

All-group panel, with the initial fixed simplex or digit test. Send
to a road panel, whose base (common start for its groups) is chosen
sufficiently large. All its deck points are torsion. Then drive.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find

open Filter Real OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits

variable {E : Curve} {g : ℕ}

private lemma mov_valid {f : Sim E g} {W k} (vf : f.Valid W k) (t σ) :
    (f.translate t σ).Valid W k :=
  ⟨vf.pos, (f.box.mass_translate t).le.trans vf.mass, by
    have p := vf.depth
    change (f.color.act σ).depth ≤ k
    generalize f.color = c at *
    cases c <;> exact p,
   fun i => E.rational_gal _ (vf.rational i) σ, vf.coeff⟩

namespace Play

variable {s : Play E g}

/-! ## Auxiliary simplex

Thin in bandwidth, but so thick its box just misses filling
the ambient by a slack. -/

private def aux (s : Play E g) : Sim E g :=
  ⟨region 0 (1/N s.n) (s.W * (1 - slack s.n / 2) * N s.n), .all, 0, 0⟩

namespace Ready
variable (h : s.Ready)
include h

private lemma aux_dims : Dimensions (aux s).box 0 (1/N s.n)
    (s.W * (1 - slack s.n / 2) * N s.n) :=
  dimensions_region _ (by pmoney h only) (by pmoney h only)

private lemma aux_mass : (aux s).box.mass = s.W * (1 - slack s.n / 2) := by
  rw [h.aux_dims.mass, mul_one_div, mul_div_cancel_right₀ _ h.Np.ne']

private lemma aux_valid : (aux s).Valid s.W s.k :=
  ⟨by rw [h.aux_dims.height]; pmoney h only,
   h.aux_mass.le.trans (mul_le_of_le_one_right h.Wp.le
     (sub_le_self _ (half_pos h.slack_pos).le)),
   Nat.zero_le _, fun _ => s.rational.zero_mem, fun _ => le_rfl⟩

private lemma aux_prob : (aux s).prob s.W = 1 - slack s.n / 2 := by
  rw [Sim.prob, h.aux_mass, show (aux s).color.degree = 1 from rfl, mul_one,
    mul_div_cancel_left₀ _ h.Wp.ne']

private lemma aux_zero {c} (hc : s.Legal c) (far : (aux s).box.hi ≤ c.x) :
    ∀ a ∈ s.pool (s.roadDeck c (rest g)), s.pred (s.S.sim (aux s)) a = 0 := by
  intro a ha
  obtain ⟨d,md,_,r,hr,_,rfl⟩ := pool_mem_small h ha
  have mem := road_member.mp md
  refine h.zero_bands h.aux_valid (h.valid (mem.legal hc) r) (.inl ?_) ?_
  · rw [(h.shape ..).lo,mem.1]
    exact far.trans (le_add_of_nonneg_right (mul_nonneg hr.1 h.radp.le))
  · rw [h.aux_prob, h.shape_prob, sub_add, sub_le_self_iff]
    pmoney h only

variable [LogChebot]

private lemma aux_send :
    ∀ᶠ x in atTop, ∀ c : Cluster E g, c.x = x → s.Legal c →
      s.Sends (exp x * s.W) (1 - slack s.n) (s.S.sim (aux s))
        {f | InCap 0 1 f ∧ ∀ a ∈ s.pool (s.roadDeck c (rest g)), 1 - slack s.n ≤ s.pred f a} := by
  apply (h.send_road h.aux_valid h.aux_dims.ell.ge _).mono
  · rintro _ sent c rfl hc
    apply sent
    intro t σ _ band
    have v := mov_valid h.aux_valid t σ⁻¹
    have thick : 1 / N s.n ≤ ((aux s).translate t σ⁻¹).box.h := by
      change _ ≤ (aux s).box.h
      rw [h.aux_dims.height]; pmoney h only
    exact ⟨h.prices.sim_cap _ v,
      h.road_high hc _ v ⟨band,le_trans (by rw [(h.span _).height]; pmoney h only) thick⟩
        thick (Set.subset_univ _) (fun _ hp => (hp.false).elim)
        (fun _ => show 0 ≤ _ from by positivity)⟩
  · rw [h.aux_dims.ell,h.aux_prob]
    apply le_trans _ (sub_le_sub (mul_le_mul_of_nonneg_right
      (add_one_le_exp _) (by pmoney h only)) le_rfl)
    have : 0 ≤ (1 / N s.n) * slack s.n := by pmoney h only
    have : 1 / N s.n ≤ slack s.n / 8 := by pmoney h only
    linarith [h.slack_pos]

/-! ## Entering the road -/

variable [AngleAPI.{1,0}] {deck : Finset (Cluster E g)}
    (ok : s.Usable Finset.univ deck)
    (tor : ∀ d ∈ deck, s.Tor d)
include ok tor

private lemma enter {β} (hb : s.Fares β) (f : s.A.X)
    (cap : InCap 0 1 f) (split : Split f) (cheap : ∀ᶠ M in atTop, s.Cheap M f)
    (send : ∀ᶠ x in atTop, ∃ c : Cluster E g, c.x = x ∧ s.Legal c ∧
      s.Sends (exp x * s.W) (β 0)⁻¹ f
        {z | InCap 0 1 z ∧ s.S.sim (s.roadTest c (s.via β)) ≤ z}) :
    s.Route β ⟨Finset.univ,deck,f⟩ := by
  apply (eventually_const (f := (atTop : Filter ℝ))).mp
  have lim := tendsto_exp_atTop.atTop_mul_const h.Wp
  filter_upwards [send, h.send_deck tor, h.aux_send,
    eventually_ge_atTop (aux s).box.hi, lim.eventually cheap,
    lim.eventually (h.pool_cheap ok), lim.eventually (h.sim_cheap h.aux_valid)]
    with x sent cover lift far test old free
  obtain ⟨c,rfl,legal,carry⟩ := sent
  refine .step (i := 0) (M := exp c.x * s.W) (y := s.S.sim (aux s))
    (r := s.road β c (rest g)) ⟨ok,cap,split⟩ ⟨Finset.mem_univ 0, rfl, mul_pos (exp_pos _) h.Wp, ?_,
      old, fun a ha => cover a ha c rfl, test, carry, free, h.prices.sim_cap _ h.aux_valid,
      h.aux_zero legal far, lift c rfl legal⟩
    (h.drive legal hb (todo := rest g) (Finset.notMem_erase _ _))
  exact h.pool_tor (deck := s.roadDeck c (rest g))
    (fun d md => (member_rest.mp (road_member.mp md)).2)
    (fun d md => (road_member.mp md).1.le)

end Ready

/-! ## Simplex test -/

private lemma color_pinning {c : Color E} (single : c ≠ .all) :
    Set.Nonempty c.colors ∧ ∀ σ ∈ c.colors, ∀ τ ∈ c.colors,
      (σ⁻¹).restrictNormal (E.packetField c.depth) =
      (τ⁻¹).restrictNormal (E.packetField c.depth) := by
  cases c with
  | all => contradiction
  | single k g =>
    let f := AlgEquiv.restrictNormalHom (E.packetField k) (F := ℚ) (K₁ := KB)
    refine ⟨AlgEquiv.restrictNormalHom_surjective KB g, ?_⟩
    intro σ hσ τ hτ
    change f σ⁻¹ = f τ⁻¹
    rw [map_inv, map_inv, show f σ = g from hσ, show f τ = g from hτ]

private lemma color_match {c : Color E} (le : c.depth ≤ s.depth) {σ} (mem : σ ∈ c.colors) :
    s.color.colors ⊆ (c.act σ⁻¹).colors := by
  cases c with
  | all => exact Set.subset_univ _
  | single k g =>
    rw [Color.auth mem]
    intro τ hτ
    exact (NF.restrict_eq_one _ _).mpr
      (NF.fix_antitone (E.packetField_mono le) ((NF.restrict_eq_one _ _).mp hτ))

namespace Ready
variable (h : s.Ready)
include h

private lemma fare_discount {a : ℝ} (ha : 1 ≤ a) (low : a ≤ s.n) :
    (a + 1/s.n)⁻¹ ≤ a⁻¹ - slack s.n / 8 := by
  rw [le_sub_comm, inv_sub_inv (by pmoney h only [ha]) (by pmoney h only [ha]),
    add_sub_cancel_left]
  pmoney h only [ha,low]

private lemma road_box (c : Cluster E g) (a) {b : Box}
    (band : (s.span c.x).band ≤ b.band)
    (thick : 1 / (s.n:ℝ) ≤ b.h) :
    (s.roadTest c a).box ≤ b := by
  refine ⟨le_trans ?_ band,?_⟩
  · rw [Band.le_def,(h.road_dims ..).lo,(h.road_dims ..).hi,(h.span _).lo,(h.span _).hi]
    exact ⟨le_rfl,le_rfl⟩
  · rw [(h.road_dims ..).height]; pmoney h only [thick]

variable [LogChebot] [AngleAPI.{1,0}] {deck : Finset (Cluster E g)}
    (ok : s.Usable Finset.univ deck)
    (tor : ∀ d ∈ deck, s.Tor d)
include ok tor

private lemma sim_route (f : Sim E g) (good : f.Fixed s.W)
    (fits : (Target.sim f).Fits s.depth s.n)
    (bound : ∀ i, (Target.sim f).γ s.W i ≤ s.n) :
    s.Route ((Target.sim f).β s.W s.n) ⟨Finset.univ, deck, s.S.sim f⟩ := by
  let β := (Target.sim f).β s.W s.n
  have allowed : (Target.sim f).Allowed s.W := good
  have hb : s.Fares β := allowed.beta_bounds h.Wp h.pos bound
  obtain ⟨le,thick,wide⟩ := fits
  have vf := good.valid.mono (le.trans h.depth_le)
  apply h.enter ok tor hb _ (h.prices.sim_cap _ vf) (h.prices.sim_split _ vf) (h.sim_cheap vf)
  have discount := h.fare_discount (allowed.one_le_gamma h.Wp) (bound 0)
  have eq : ((Target.sim f).γ s.W 0)⁻¹ = exp (-f.box.ell) * f.prob s.W := by
    rw [Target.γ, Fin.cons_zero, inv_div, exp_neg, div_eq_inv_mul]
    rfl
  rw [eq] at discount
  obtain ⟨⟨τ,hτ⟩, pin⟩ := color_pinning good.single
  apply (h.send_road vf (by pmoney h only [wide]) discount).mono
  intro x sent
  let c : Cluster E g := ⟨x, fun i => E.gal τ⁻¹ (f.P i)⟩
  have legal : s.Legal c := fun i => E.rational_gal _ (vf.rational i) _
  refine ⟨c,rfl,legal,sent _ ?_⟩
  intro t σ hσ band
  have v := mov_valid vf t σ⁻¹
  exact ⟨h.prices.sim_cap _ v,
    h.sim_le (h.via_valid legal hb) v (h.road_box c _ band thick)
      (color_match le hσ)
      (fun i _ => E.gal_congr (good.valid.rational i) (pin σ hσ τ hτ))
      (fun i => le_sub_iff_add_le.mpr (add_le_add (le_refl (f.c i)) (by pmoney h only)))⟩

end Ready

/-! ## Digit test -/

namespace Ready

private lemma digit_send (h : s.Ready) (p : Nat.Primes)
    (good : E.PGood p) (fits : logPrime p ≤ s.n)
    {β} (hb : s.Fares β) (one : 1 ≤ β 0)
    {c} (hc : s.Legal c) :
    s.Sends (exp c.x * s.W) (β 0)⁻¹ (s.S.digit p)
      {z | InCap 0 1 z ∧ s.S.sim (s.roadTest c (s.via β)) ≤ z} := by
  have price_pos := mul_pos h.Wp (exp_pos c.x)
  have fr := Module.finrank_pos (R := ℚ) (M := s.field)
  refine ⟨({p} : Finset Nat.Primes).sigma (fun _ => Finset.univ),
    fun _ => s.W * exp c.x, ?_, ?_⟩
  · rw [Finset.sum_sigma, Finset.sum_singleton]
    dsimp only [placeWeight]
    rw [Finset.sum_const, Finset.card_univ,
      NumberField.Embeddings.card, nsmul_eq_mul, ← mul_assoc (Module.finrank _ _ : ℝ),
      mul_inv_cancel₀ (by positivity), mul_comm (exp _)]
    exact mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ one) price_pos.le
  rintro ⟨r,v⟩ mem
  obtain rfl : r = p := Finset.mem_singleton.mp (Finset.mem_sigma.mp mem).1
  have lo : log 2 ≤ logPrime r :=
    log_le_log (by norm_num) (by exact_mod_cast r.property.two_le)
  let f : Sim E g :=
    ⟨{ s.span c.x with h := s.W / logPrime r, h_nonneg := by pmoney h only [lo]},
      .all,0,0⟩
  have d : Dimensions f.box c.x (2*s.radius) (s.W / logPrime r) :=
    ⟨(h.span _).lo, (h.span _).hi, (h.span _).ell, rfl⟩
  have valid : f.Valid s.W s.k :=
    ⟨div_pos h.Wp (logPrime_pos r), by rw [d.mass]; pmoney h only [lo],
     Nat.zero_le _, fun _ => s.rational.zero_mem, fun _ => le_rfl⟩
  have le := h.sim_le (h.via_valid hc hb) valid
    (h.road_box c _ le_rfl (by rw [d.height]; pmoney h only [lo,fits]))
    (Set.subset_univ _) (fun _ hp => hp.false.elim)
    (fun i => (h.via_ok hb i).1.le)
  obtain ⟨z,cap,ge,close⟩ := h.prices.digit_close r good f.box rfl v
  rw [Band.nuLo,d.lo] at close
  exact ⟨price_pos, z, ⟨cap,le.trans ge⟩,
    le_trans close (mul_le_mul_of_nonneg_right (pow_nonneg h.qp.le _) price_pos.le)⟩

end Ready
end Play

public theorem navigate [AngleAPI.{1,0}] [LogChebot] : Navigate where
  route s h deck ok tor f good fits bound := by
    cases f with
    | sim f => exact h.sim_route ok tor f good fits bound
    | digit p =>
      rename_i E g
      let β := (Target.digit (g := g) (E := E) p).β s.W s.n
      have hb : s.Fares β := good.beta_bounds h.Wp h.pos bound
      have one : 1 ≤ β 0 := (good.one_le_gamma h.Wp).trans
        (le_add_of_nonneg_right (one_div_pos.mpr h.np).le)
      refine h.enter ok tor hb _ (h.prices.digit_cap p good)
        (h.prices.digit_split p good) (h.eventually_cheap (h.prices.digit_height p good))
        (.of_forall fun x => ?_)
      have legal : s.Legal ⟨x,0⟩ := fun _ => s.rational.zero_mem
      exact ⟨_,rfl,legal,h.digit_send p good fits hb one legal⟩

end OAI.NumberTheory.BSD.RADCOM.Find
