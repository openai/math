module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondConicTry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Probe.SecondConicProbe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue.SecondConicVoice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Formal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Bake.FinishOven -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.ScrollEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.BookAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Rows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Harmonic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.WideAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailFinish

-- internal

/-!
# Single-wave probes through a focus ([V] J2.2)

This is an independent specialization of the focused construction:
a pure variation around a primal without waves. Hence no controller,
no macrofeedback dependency, no slow controls (or any unstated
assumption on the spectral type of the station).

Given a pair of worlds whose amplitude tones differ by a quarter-turn,
we prove demodulation estimates on the wide-scroll evaluations. First
the cancellations at the level of exact functions (or jet identities),
then symbolic asymptotics. In particular we can take any fixed number
of derivatives on the demodulated answer before reading the leading term.

Then we check that an individual probe passes through H6 and that the
pair of resulting probes has just this precise behavior. `probing`
packages the result using the world construction from `Formal`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

-- begin internal

noncomputable section

open Filter Set Topology

namespace Bake
open scoped Dominance
open ER Gauge
open scoped Accelerate

variable {c : Source.Config} {K : Scale}
local notation "ω" => (K.val)

section Pairing
open Rows

variable {s : Scroll c} {x : Sp}

/-! ## Pairing a probe with its quarter-turn

Cancellations are exact before making Taylor estimates.
-/

/-- Evaluated readback of a solo scroll. -/
def hear (s : Scroll c) (k : ℝ) (x : Sp) :=
  (k/(2*a k)) • deriv (fun y => s.evaluated k y x) 0

abbrev oneTick : Tick := ⟨1, true⟩

structure Solo (s : Scroll c) : Prop where
  ok : s.OK
  met (z : Tick) : z ≠ 0 → s.metric z = 0
  phi (z : Tick) : z ≠ 0 → s.phase z = 0
  amp (t : Tone) : ¬ World.Allowed t → s.A t = 0

namespace Solo

variable (h : Solo s)
include h

lemma lin (A y : ℝ) (z : Cyl) :
    aria s (A, y) z = y • aria s (A, 1) z := by
  funext l
  exact lin_sheet (h.ok.finite l)
    (fun t ht => congrFun (congrFun (h.amp t (fun ha => ht ha.1)) _) _) _ _ _

lemma extract_eq (A : ℝ) : extract s true A = aria s (A, 1) := by
  funext z
  change deriv (fun y => aria s (A, y) z) 0 = _
  rw [funext (fun y => h.lin A y z)]
  simpa using (hasDerivAt_affine 0 (aria s (A, 1) z) 0).deriv

lemma eval (k y : ℝ) (x : Sp) :
    s.evaluated k y x = s.metric 0 x +
      y • k⁻¹ • extract s true (a k) (x, k*s.phase 0 x) := by
  change s.metric.eval _ x + k⁻¹ • aria s (a k, y) (x, k*s.phase.eval _ x) = _
  rw [eval_constant h.met, eval_constant h.phi, h.extract_eq, h.lin, smul_comm k⁻¹ y]

lemma hear_eq {k : ℝ} (hk : k ≠ 0) :
    hear s k = (fun x => (2*a k)⁻¹ • extract s true (a k) (x, k*s.phase 0 x)) := by
  funext x
  simp only [hear, h.eval]
  rw [(hasDerivAt_affine ..).deriv, smul_smul, div_eq_mul_inv, mul_right_comm,
    mul_inv_cancel₀ hk, one_mul]

end Solo

/-- Combining two real tensors into a complex one. -/
def duet : (Ten ℝ × Ten ℝ) →L[ℝ] Ten ℂ :=
  .pi fun l => Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj l).prodMap (.proj l))

lemma duet_val (u v : Ten ℝ) (l) :
    duet (u, v) l = u l + Complex.I * v l := by
  rw [mul_comm]
  exact Complex.mk_eq_add_mul_I _ _

structure Pair (s p : Scroll c) : Prop where
  first : Solo s
  second : Solo p
  rotate (t : Tone) : p.A t = t.cis (-Real.pi / 2) • s.A t

abbrev note : Tone := ⟨1, 0, true⟩

namespace Pair

open Complex (I)

variable {p : Scroll c} (h : Pair s p)
include h

-- In the combination of two signals one frequency survives, exactly.

lemma elim (t : Tone) (x : Sp) (l) :
    s.A t x l + I * p.A t x l =
      if t.k = 1 then 2 * s.A t x l else 0 := by
  rw [h.rotate, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  rcases em (World.Allowed t) with ht | ht
  · have cis : t.cis (-Real.pi / 2) = Complex.exp (-Real.pi / 2 * I * t.k) := by
      unfold Tone.cis
      congr 1
      push_cast
      ring
    rw [← mul_assoc, cis]
    rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp ht.2 with e | e
    · rw [ite_eq_left e, e, Int.cast_one, mul_one, Complex.exp_neg_pi_div_two_mul_I,
        mul_neg, Complex.I_mul_I]
      ring
    · rw [ite_eq_right (by omega), e, Int.cast_neg, Int.cast_one, mul_neg_one, neg_div, neg_mul,
        neg_neg, Complex.exp_pi_div_two_mul_I, Complex.I_mul_I]
      ring
  · simp [h.first.amp _ ht]

lemma head (x : Sp) :
    duet (riff s oneTick (x, 0), riff p oneTick (x, 0)) = (2 : ℝ) • s.A note x := by
  funext l
  have e (q : Scroll c) (hq : q.OK) :
      (riff q oneTick (x, 0) l : ℂ) = ∑ t ∈ oneTick.tones, q.A t x l := by
    calc
      _ = harmonic oneTick 0 (atPt x (q.amp l)) :=
          Complex.conj_eq_iff_re.mp (((hq.reality l).atPt x).star_harmonic _ _)
      _ = _ := by simp [harmonic, Scroll.A, coef_atPt]
  rw [duet_val, e s h.first.ok, e p h.second.ok, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [h.elim]
  rw [Finset.sum_eq_single_of_mem note (show note ∈ oneTick.tones from Tick.mem_tones.mpr rfl)]
  · rw [ite_eq_left (by rfl), Pi.smul_apply, Complex.real_smul]
    norm_num
  intro t ht ne
  exact ite_eq_right fun hk => ne (Tone.ext_tick (Tick.mem_tones.mp ht) hk)

/-- At arbitrary angle. -/
lemma signal (e : Two) (x : Sp) (θ : ℝ) :
    duet (aria s e (x, θ), aria p e (x, θ)) =
      Complex.exp (I*θ) • duet (aria s e (x, 0), aria p e (x, 0)) := by
  funext l
  obtain ⟨S, hS⟩ := row_support (h.first.ok.finite l)
  have hs : ∀ t ∉ S, s.A t x l = 0 := fun t ht => congrFun (hS t ht) x
  have hp : ∀ t ∉ S, p.A t x l = 0 := by
    intro t ht
    rw [h.rotate, Pi.smul_apply, Pi.smul_apply, hs t ht, smul_zero]

  have val (q : Scroll c) (hq : q.OK) (hn : ∀ t ∉ S, q.A t x l = 0) (z : ℝ) :
      (aria q e (x, z) l : ℂ) = ∑ t ∈ S, t.tick.mono e * t.cis z * q.A t x l :=
    (Sheet.ofReal_eval (hq.finite l) x ((hq.reality l).atPt x) e z).trans
      (evalC_sum _ _ S (f := atPt x (q.amp l)) hn)
  have d (z : ℝ) : duet (aria s e (x, z), aria p e (x, z)) l =
      ∑ t ∈ S, t.tick.mono e * t.cis z * (s.A t x l + I * p.A t x l) := by
    rw [duet_val, val _ h.first.ok hs, val _ h.second.ok hp, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [d, Pi.smul_apply, d, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [h.elim, Tone.cis_zero]
  split
  · next hk => rw [Tone.cis, hk, Int.cast_one, mul_one]; ring
  simp

end Pair

open Complex (I)

def osc (k : ℝ) (φ : ScalF) (x : Sp) : ℂ := Complex.exp (-I*k*φ x)

def detect (k : ℝ) (φ : ScalF) (f g : TenF) (x : Sp) :=
  osc k φ x • duet (f x, g x)

/-- Cancellation after demodulation. -/
lemma Pair.demod {p : Scroll c} (h : Pair s p)
    (hs : ∀ t, CAt ⊤ (s.A t) x) (hp : ∀ t, CAt ⊤ (p.A t) x)
    {φ : ScalF} (es : JEq x ⊤ (s.phase 0) φ) (ep : JEq x ⊤ (p.phase 0) φ)
    {k : ℝ} (hk : k ≠ 0) :
    JEq x ⊤ (detect k φ (hear s k) (hear p k))
      (fun y => (2*a k)⁻¹ • duet (extract s true (a k) (y, 0), extract p true (a k) (y, 0))) := by
  -- Replace both phases by the common reference in jets; then cancel exactly.
  let ref (q : Scroll c) (y : Sp) := (2*a k)⁻¹ • aria q (a k, 1) (y, k*φ y)
  have lift (q : Scroll c) (hq : Solo q) (hc : ∀ t, CAt ⊤ (q.A t) x)
      (eq : JEq x ⊤ (q.phase 0) φ) : JEq x ⊤ (hear q k) (ref q) := by
    rw [hq.hear_eq hk, hq.extract_eq]
    refine jet_smul ?_ _
    exact ((JEq.refl contDiffAt_const).prodMk
      ((JEq.refl contDiffAt_id).prodMk (jet_smul eq k))).post (hq.ok.V_joint hc (a k, 1) _)
  have eq : (fun y => (2*a k)⁻¹ • duet (extract s true (a k) (y, 0), extract p true (a k) (y, 0))) =
      detect k φ (ref s) (ref p) := by
    funext y
    rw [h.first.extract_eq, h.second.extract_eq]
    unfold detect ref
    rw [← Prod.smul_mk, map_smul, h.signal _ _ (k*φ y), smul_comm (osc k φ y), smul_smul]
    unfold osc
    rw [← Complex.exp_add, show -I*k*φ y + I*↑(k*φ y) = 0 by push_cast; ring,
      Complex.exp_zero, one_smul]
  rw [eq]
  have c : CAt ⊤ (osc k φ) x :=
    (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _ es.right)).cexp
  exact ((JEq.refl c).prodMk ((lift s h.first hs es).prodMk
    (lift p h.second hp ep))).post (p := fun r => r.1 • duet r.2)
      (contDiffAt_fst.smul (duet.contDiff.contDiffAt.comp _ contDiffAt_snd))

/-! ## Cost of hearing and accuracy after demodulation -/

variable {s p : ℋ (Scroll c)} {x : ℋ Sp}
  {d : ℋ (Ax → ℝ)} {b : ℋ ℝ}

/-- Ingredients for pointwise readback on one probe. -/
structure Mic (K : Scale) (s : ℋ (Scroll c)) (x : ℋ Sp)
    (d : ℋ (Ax → ℝ)) (b : ℋ ℝ) : Prop where
  solo : Ev (Solo s)
  smooth : Ev (∀ t, CAt ⊤ (s.A t) x)
  mute : Ev (Muted s oneTick)
  phi : K.g.Sym ⊤ (s.phase 0) x d 1
  amp (θ t : ℋ ℝ) (_ : line (a K.val) t) :
    K.g.Sym ⊤ (Function.uncurry (aria s)) ((t, 0), x, θ) (Sum.elim 1 (fee d)) b

lemma Mic.cost (h : Mic K s x d b) :
    K.g.Sym ⊤ (hear s ω) x (fast K d) b := by
  have r := recital oneTick (h.solo.mono fun h => h.ok) h.mute
    (h.amp (ω * s.phase 0 x))
  have w := r.1.comp (f := fun y => (y, ω*s.phase 0 y)) (x := x)
    ((fits_fast Fits.id).prodMk (fits_phase h.phi))
  have z := (Sym.const (Dom.refl (a := (2*a ω)⁻¹))).smul w
  apply sym_equal (z.mono _)
  · evt [h.solo] with s0
    exact (s0.hear_eq K.pos.ne').symm
  simp only [pow_one, a]
  dominance only

lemma Mic.tail (h : Mic K s x d b) :
    K.g.Sym ⊤ (fun y => extract s true (a ω) (y, 0) -
      a ω • riff s oneTick (y, 0)) x d (a ω^2*b) := by
  have r := recital oneTick (h.solo.mono fun h => h.ok) h.mute (h.amp 0)
  have r' := r.2
  rw [show oneTick.n = 1 from rfl] at r'
  simp only [pow_one] at r'
  exact r'.comp (f := fun y => (y, 0)) (x := x) (Fits.id.prodMk (.const _))

lemma osc_est {φ : ℋ ScalF} (h : K.g.Sym ⊤ φ x d 1) :
    K.g.Sym ⊤ (osc ω φ) x (fast K d) 1 := by
  apply sym_equal (((fits_phase h).scaled ()).neg.phase)
  apply Ev.all
  intro
  funext y
  change Complex.exp ((↑(-(1*(ω*φ y))) : ℂ)*I) = Complex.exp (-I*ω*φ y)
  push_cast
  congr 1; ring

/-- Precision after demodulation: in particular the derivatives here are slow. -/
lemma listen_exact {φ : ℋ ScalF}
    (hs : Mic K s x d b) (hp : Mic K p x d b) (h : Ev (Pair s p))
    (es : Ev (JEq x ⊤ (s.phase 0) φ)) (ep : Ev (JEq x ⊤ (p.phase 0) φ)) :
    K.g.Sym ⊤ (detect ω φ (hear s ω) (hear p ω) - s.A note) x d (a ω*b) := by
  have m := (hs.tail.prodMk hp.tail).clm duet
  have m' := (Sym.const (Dom.refl (a := (2*a ω)⁻¹))).smul m
  apply sym_j (m'.mono (by unfold a; dominance only))
  evt [hs.smooth, hp.smooth, h, es, ep] with sa pa h es ep
  have j := (h.demod sa pa es ep K.pos.ne').symm.sub (JEq.refl (sa note))
  convert j using 1
  funext y
  have ha : 2 * a ω ≠ 0 := mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos K.pos _).ne'
  rw [← Prod.mk_sub_mk, ← Prod.smul_mk, map_sub, map_smul, h.head, smul_sub,
    smul_smul (a ω), mul_comm (a ω), inv_smul_smul₀ ha]
  rfl

/-- Including negligible corrections; leading tone only needs to match in jets. -/
lemma listen {φ : ℋ ScalF} {u v : ℋ TenF} {f : ℋ (Sp → Ten ℂ)}
    (hs : Mic K s x d b) (hp : Mic K p x d b) (h : Ev (Pair s p))
    (es : Ev (JEq x ⊤ (s.phase 0) φ)) (ep : Ev (JEq x ⊤ (p.phase 0) φ))
    (lead : Ev (JEq x ⊤ (s.A note) f))
    (hu : ∀ q : ℝ, K.g.Sym ⊤ (u - hear s ω) x d (ω^q*b))
    (hv : ∀ q : ℝ, K.g.Sym ⊤ (v - hear p ω) x d (ω^q*b)) :
    K.g.Sym ⊤ (detect ω φ u v - f) x d (a ω*b) := by
  have osc := osc_est (sym_j hs.phi es)
  have err : K.g.Sym ⊤ (detect ω φ u v - detect ω φ (hear s ω) (hear p ω)) x d (a ω*b) := by
    apply deflate
    intro q
    have m := osc.smul (inflate (((hu q).prodMk (hv q)).clm duet))
    simp only [one_mul] at m
    apply sym_equal m
    apply Ev.all
    intro
    funext y
    exact (congrArg (_ • ·) (map_sub duet (u y, v y) (_, _))).trans (smul_sub _ _ _)
  exact sym_trans err (sym_step (listen_exact hs hp h es ep) lead)

end Pairing

/-! ## From an atlas to probe output -/

open Wedge
variable {j : Job c} {v : j.Venue}
  {b : ℝ} {u : ℋ (Harp j)} {w : ℋ (World j)}
  {x : ℋ Sp}

local notation "M" => (World.mock v K.val w)
local notation "S" => (World.wide v w)

variable [c.Ready]

namespace Batch
variable (h : Batch v K false b u Target.zero w)
include h

lemma solo_wide : Ev (Solo S) := by
  evt [h.display.ok, h.solo rfl, h.display.solo (h.solo rfl)] with ok single fixed
  exact ⟨ok, fun t ht => congrArg Prod.fst (single.quiet t ht).1, fixed.1, fixed.2⟩

lemma mic (ho : j.order = 1) (hx : v.Lit x) :
    Mic K S x (j.cost x) (j.ρ x ^ j.m) where
  solo := h.solo_wide
  smooth := h.display.amp_smooth x (h.house hx)
  mute := by
    have hm := h.display.mute
    have he : beginning j false = oneTick := Tick.ext ho rfl
    rw [he] at hm
    exact hm
  phi := h.display.phase x hx 0
  amp := h.amp_est (h.house hx)

lemma primal (hx : j.House b x) :
    Ev ((M).metric 0 x = j.base.pull x) := by
  evt [h.display.house _ hx, h.solo_wide, h.metric_zero] with e solo m
  rw [e.self_of_nhds 0, solo.eval, zero_smul, add_zero]
  exact congrFun m x

lemma hear_dark (hx : j.House b x) {e : ℝ} (he : b < e) (hd : Ev (x ∉ j.tubes e)) :
    Ev (hear S ω =ᶠ[𝓝 x] 0) := by
  evt [h.dark hx he hd, h.solo_wide] with q solo
  rw [solo.hear_eq K.pos.ne', solo.extract_eq]
  filter_upwards [q] with y hy
  rw [hy, smul_zero]; rfl

lemma readback (hx : j.House b x) :
    Ev ((M).readback ω =ᶠ[𝓝 x] hear S ω) := by
  evt [h.display.house _ hx] with g
  filter_upwards [g] with p hp
  simp [Mock.readback, hear, hp]

-- In a room we may afford the crude readback estimate (ρ = 1).

lemma raw (hx : Ev (x ∈ j.arena)) (hr : Ev (j.ρ x = 1)) :
    K.g.Sym ⊤ ((M).readback ω) x (fast K (j.cost x)) (ω^5 * j.ρ x ^ j.m) := by
  have hb : K.g.Sym ⊤ (Function.uncurry (M).metric) (0, x)
      (Sum.elim (fun _ => ω) (fast K (j.cost x))) 1 := by
    apply (h.basic.bound x hx).cost
    rintro (_ | _)
    · simp only [fast, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Pi.one_apply, mul_one]
      exact .refl
    · exact .refl
  exact ((Sym.const (Dom.refl (a := ω/(2*a ω)))).smul (get_var (hb.mask le_top))).mono (by
    unfold a; dominance only [hr])

/-- All hypotheses for H6 on the probe. -/
lemma quietPrepared (ho : j.order = 1) :
    Mock.Quiet v K b u M where
  toPrepared := h.prepared
  primal_metric := by
    apply Ev.forall_iff.mpr
    intro x
    apply Ev.imp_iff.mpr
    intro hx
    by_cases hl : v.Lit x
    · exact h.primal (h.house hl)
    obtain ⟨_, _, hr⟩ := h.s.room_of_not_lit h.g hx hl
    exact h.room_quiet hr rfl
  only z hz := ((h.solo rfl).and hz).mono fun p => (p.1.quiet z p.2).1
  cost x hx := by
    by_cases hl : v.Lit x
    · exact (((h.mic ho hl).cost.congr (h.readback (h.house hl))).mono (by dominance only))
    obtain ⟨_, _, hr⟩ := h.s.room_of_not_lit h.g hx hl
    exact h.raw hx ((h.easy hr).mono fun p => p.2)
  dark e he x hx ha _ := by
    have hh : j.House b x := ⟨hx.mono fun p => p.1, ha⟩
    exact Sym.zero.congr
      (((h.readback hh).and (h.hear_dark hh he (hx.mono fun p => p.2))).mono
        fun e => e.1.trans e.2)

end Batch

/-! ## Probe output -/

omit [c.Ready] in
lemma batchProbe (order : j.order = 1) (hg : Ground j) (hv : v.Sound)
    (hb : b ∈ Ico 0 (j.w/8)) (hu : Harp.OK j K b u) (hs : World.Single v K b u w) :
    Batch v K false b u Target.zero w :=
  ⟨hg, hv, by simp, by omega, hb, hu, admiss,
    by rw [beginning, order]; exact hs.toAtlas, fun _ => hs.solo⟩

lemma Batch.probe (ho : j.order = 1) (h : Batch v K false b u Target.zero w) (n : ℕ) :
    ∃ p : ℋ Probe, Probe.Good j K b p ∧ Probe.Plus j K n p ∧
      ∀ x : ℋ Sp, j.Optic x → ∀ q : ℝ,
        K.g.Sym ⊤ (p.h j - hear S ω) x (j.cost x) (ω^q * j.ρ x ^ j.m) := by
  obtain ⟨p, g, s, e⟩ := Mock.probe h.g h.s ho h.width.1 h.width.2 h.harp (h.quietPrepared ho) n
  exact ⟨p, g, s, fun x hx q => (e x hx.1.1 q).congr
    ((h.readback (h.house (.inl hx))).mono fun e => (EventuallyEq.refl _ _).sub e.symm)⟩

end Bake
end

-- end internal

variable {c : Source.Config} {j : Job c} {v : j.Venue}

/-- Focused probes in quadrature, with demodulated leading term the given strum. -/
public theorem probing [c.Ready] (hj : j.Testable) (hv : v.Sound)
    {K : Scale} {b : ℝ} {u : ℋ (Harp j)}
    (hb : 0 ≤ b) (hw : b < j.w / 8) (hu : Harp.OK j K b u)
    (n : ℕ) (i : j.Id) :
    ∃ p r : ℋ Probe, Probe.Good j K b p ∧ Probe.Good j K b r ∧
      Probe.Plus j K n p ∧ Probe.Plus j K n r ∧
      Probe.Leading j K 1 i p r (v.strum u i 1) := /-impl-/ by
  have ho := hj.order
  have hg : Ground j := ⟨hj.deck, hj.scene, hj.cover⟩
  obtain ⟨_, w, w', hu', l, r, e⟩ := probe_formal ho hg hv hb hw hu
  have h := Bake.batchProbe ho hg hv ⟨hb, hw⟩ hu l
  have h' := Bake.batchProbe ho hg hv ⟨hb, hw⟩ hu' r
  obtain ⟨p, g, s, d⟩ := h.probe ho n
  obtain ⟨p', g', s', d'⟩ := h'.probe ho n
  refine ⟨p, p', g, g', s, s', fun x hx hi => ?_⟩
  have pair : Ev (Bake.Pair (World.wide v w) (World.wide v w')) := by
    evt [h.solo_wide, h'.solo_wide, e] with h h' e
    exact ⟨h, h', e.wide v⟩
  simp only [mul_one]
  exact Bake.listen (h.mic ho (.inl hx)) (h'.mic ho (.inl hx)) pair
    ((h.lead hx i hi).mono fun e => e.1) ((h'.lead hx i hi).mono fun e => e.1)
    ((h.lead hx i hi).mono fun e => e.2 Bake.note (by rw [Bake.beginning, ho]; rfl))
    (d x hx) (d' x hx)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
