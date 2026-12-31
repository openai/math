module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Lift
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.AddressResponseByCauchyFormula
import OAI.Analysis.AsymptoticField.MovingDomain.ChebyshevExchange
import OAI.Analysis.AsymptoticField.BoundsOnDiscs
import OAI.Analysis.AsymptoticField.KSet
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.NI


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Orr

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol
variable [Scale]

/-! ## Quadrature -/

section

def crown (r : ℝ) : Set 𝓒 := {z | ‖z‖ < r}

variable {r : ℝ}
lemma open_crown : IsOpen (crown r) := isOpen_lt continuous_norm continuous_const

lemma ofReal_crown (hr : 1 < r) {x : 𝓡} (hx : ‖x‖ ≤ 1) : (x : 𝓒) ∈ crown r :=
  show ‖(x : 𝓒)‖ < r by simpa using hx.trans_lt hr

lemma zero_crown (hr : 1 < r) : (0 : 𝓒) ∈ crown r := by
  simpa using ofReal_crown hr (x := 0) (by simp)

variable {F : 𝓒 → 𝓒}

/-- Dilate a little, obtain a BDisc from holomorphy, come
back to the unit disc to get the Tate property. -/
lemma tate_real (hr : 1 < r) (hf : Hol F (crown r)) :
    IsTate (fun x : 𝓡 => cre (F x)) := by
  obtain ⟨s, h1, h2⟩ := exists_between hr
  obtain ⟨c, hc, e⟩ := exists_billet (zero_lt_one.trans h1)
  let G := fun z => F (c * z)
  -- Find a bound on an intermediate KSet.
  obtain ⟨K, hk, hin, hout⟩ := exists_kSet_between_balls (0 : 𝓒) h2
  have map : MapsTo (fun z : 𝓒 => c * z) disk K := by
    intro z hz
    apply hin
    rw [mem_closedBall_zero_iff, norm_mul, norm_algebraMap', e]
    exact mul_le_of_le_one_right (zero_le_one.trans h1.le) (norm_le_of_disk hz)
  have sub : K ⊆ crown r := fun _ hz => mem_ball_zero_iff.mp (hout hz)
  obtain ⟨p, _, hp⟩ := hk.exists_max_norm
    ⟨0, hin (mem_closedBall_zero_iff.mpr (by simpa using zero_le_one.trans h1.le))⟩
    (hf.reg.ni.mono sub)
  have g : Hol G disk :=
    hf.comp ((Hol.const ..).mul (.id _) isOpen_disk)
      open_crown isOpen_disk (fun _ hz => sub (map hz))
  have h := fareRe g (fun _ hz => hp _ (map hz))
  have hd : BDisc (fun x : 𝓡 => cre (F (c * x))) ‖F p‖ := by
    simpa [G] using h.bdisc
  simpa [hc] using hd.tate (show ‖c⁻¹‖ < 1 by rw [norm_inv, e]; exact inv_lt_one_of_one_lt₀ h1)

lemma twig_real (hr : 1 < r) (hf : Hol F (crown r)) {v} (hd : HasRegularDerivAlongAt 0 1 F v)
    {f : 𝓡 → 𝓡} (he : ∀ x ∈ Quad.sample, f x = cre (F x)) :
    twig.apply f = cre v := by
  have hd' : HasRegularDerivAlongAt (↑(0 : 𝓡) : 𝓒) (↑(1 : 𝓡) : 𝓒) F v := by simpa
  rw [twig.congr he, Quad.apply_slope (tate_real hr hf)]
  exact ((hd'.comp (f := fun x : 𝓡 => (x : 𝓒)) HasRegularDerivAlongAt.id.ofReal).clm
    cre).hasDerivAt.deriv

end

/-! ## Near: analytic extrapolation by upper residue -/

namespace Pool

variable (p : Pool)

/-- Displacements to pole, extrapolated through an enlarged disc
of q, will stay strictly smaller than our continuation height. -/
structure Rise (l H : 𝓡) (r : ℝ) : Prop where
  rate : 0 < l
  pos : 0 < p.r
  up : 0 < H
  above : 1 < r
  tall : max ‖p.d / l‖ ‖p.r / l‖ * r < ‖H‖

/-- Density extended in a sufficiently tall strip. -/
structure Cover (D : Set 𝓒) (R H : 𝓡) (f : 𝓡 → 𝓡) (F : 𝓒 → 𝓒)
    : Prop extends Roof D R H F where
  ext : ∀ x : 𝓡, F x = f x
  margin : ∀ z, ‖cim z‖ < ‖H‖ → z ∈ D

def step (σ l : 𝓡) : 𝓒 := zz (σ * (p.d / l)) (p.r / l)
/-- Pole continued in q. The center varies too. -/
def mark (σ l : 𝓡) (q : 𝓒) := p.s + q * p.step σ l
def rel (σ l H : 𝓡) (x : 𝓡) (q : 𝓒) := zz x H - p.s - q * (↑(σ * (p.d / l)) : 𝓒)
def hop (l : 𝓡) (q : 𝓒) := q * (↑(p.r / l) : 𝓒)

/-- Integral along top but with the factor D × pole height removed. -/
def ceiling (T : Tap) (σ l R H : 𝓡) (F : 𝓒 → 𝓒) (q : 𝓒) :=
  intervalIntegral 0 R fun x => F (zz x H) * glare T σ (p.rel σ l H x q) (p.hop l q)

def remainder (T : Tap) (σ l R H : 𝓡) (F : 𝓒 → 𝓒) (q : 𝓒) :=
  p.D * p.ceiling T σ l R H F q -
    p.gain * (cI * T.α + (T.β : 𝓒) * σ) * cz F (p.mark σ l q)

def amp (T : Tap) := p.gain * (2 * T.γ + T.α)

/-- Analytic continuation of the complex response, organized to
make differentiation at q=0 easy. -/
def echo (T : Tap) (σ l R H : 𝓡) (F : 𝓒 → 𝓒) (q : 𝓒) :=
  p.amp T * F (p.mark σ l q) + p.hop l q * p.remainder T σ l R H F q

lemma step_norm (σ l) : ‖p.step σ l‖ = max (‖σ‖ * ‖p.d / l‖) ‖p.r / l‖ := by
  rw [norm_eq_max, step, cre_zz, cim_zz, norm_mul]

/-- At zero the roof kernel (after removing height) loses
its sigma dependence. Thus even the top contribution cancels
out of the derivative difference in `slope_diff`. -/
lemma ceiling_zero (T σ l R H F) :
    p.ceiling T σ l R H F 0 = p.ceiling T 1 l R H F 0 := by
  simp only [ceiling, rel, hop, glare, glareNum, zero_mul]

variable {p} {D : Set 𝓒} {σ l R H : 𝓡} {r : ℝ} {F : 𝓒 → 𝓒} {f : 𝓡 → 𝓡}
  (h : p.Rise l H r) (hf : Cover D R H f F)
  (hs : ‖σ‖ = 1) (T : Tap)
include h hs

lemma gap (x) {q} (hq : q ∈ crown r) : p.rel σ l H x q ^ 2 + p.hop l q ^ 2 ≠ 0 := by
  change ‖q‖ < r at hq
  have h1 : ‖H‖ ≤ ‖zz x H - p.s‖ := by simpa using norm_cim_le (zz x H - p.s)
  have h2 : ‖H‖ ≤ ‖p.rel σ l H x q‖ := by
    unfold rel
    trop [hq, h.tall, hs, h1]
  have h3 : ‖p.hop l q‖ < ‖H‖ := by unfold hop; trop [hq, h.tall]
  exact norm_pos_iff.mp (by trop [h2, h3])

include hf

lemma mark_map : MapsTo (p.mark σ l) (crown r) D := by
  intro q hq
  change ‖q‖ < r at hq
  apply hf.margin
  simp only [mark, map_add, cim_ofReal, zero_add]
  refine (norm_cim_le _).trans_lt ?_
  trop [hq, h.tall, hs, p.step_norm σ l]

lemma ceiling_reg :
    RegularOn (fun y : 𝓒 × 𝓡 =>
      F (zz y.2 H) * glare T σ (p.rel σ l H y.2 y.1) (p.hop l y.1))
      (crown r ×ˢ uIcc 0 R) := by
  apply RegularOn.mul
  · exact hf.hol.reg.comp (by unfold zz; fun_prop)
      (fun _ _ => hf.on_strip _ _ (right_mem_Icc.mpr h.up.le))
  · exact reg_glare (by unfold rel zz; fun_prop) (by unfold hop; fun_prop)
      (fun _ hy => gap h hs _ hy.1) _ _

omit h hs hf in
lemma hol_hop : Hol (p.hop l) (crown r) :=
  (Hol.id _).mul (.const ..) open_crown

omit h hs hf in
lemma hol_mark : Hol (p.mark σ l) (crown r) :=
  (Hol.const ..).add ((Hol.id _).mul (.const ..) open_crown) open_crown

lemma hol_ceiling : Hol (p.ceiling T σ l R H F) (crown r) := by
  refine Hol.integrate (ceiling_reg h hf hs T) (fun x _ => (Hol.const ..).mul ?_ open_crown)
    open_crown
  exact hol_glare open_crown
    ((Hol.const ..).sub ((Hol.id _).mul (.const ..) open_crown) open_crown)
    hol_hop (fun _ => gap h hs x) T σ

lemma hol_remainder : Hol (p.remainder T σ l R H F) (crown r) :=
  ((Hol.const ..).mul (hol_ceiling h hf hs T) open_crown).sub
    ((Hol.const ..).mul
      ((hf.hol.differentiate hf.opens).comp hol_mark hf.opens open_crown (mark_map h hf hs))
      open_crown) open_crown

lemma hol_echo : Hol (p.echo T σ l R H F) (crown r) :=
  ((Hol.const ..).mul (hf.hol.comp hol_mark hf.opens open_crown (mark_map h hf hs)) open_crown).add
    (hol_hop.mul (hol_remainder h hf hs T) open_crown) open_crown

lemma echo_ping {q} (hq : q ∈ Quad.sample) :
    p.ping T σ (q / l) R f = cre (p.echo T σ l R H F q) := by
  have n := Quad.norm_sample hq
  have m := ofReal_crown h.above n
  have hh : p.ht (q / l) = q * (p.r / l) := by unfold ht; ring
  have co : p.center σ (q / l) = p.s + q * (σ * (p.d / l)) := by unfold center; ring
  have hop' : (p.ht (q / l) : 𝓒) = p.hop l q := by rw [hh, map_mul]; rfl
  have mark' : p.pole σ (q / l) = p.mark σ l q := by
    simp only [pole, zz, hh, co, map_add, map_mul, mark, step]; ring
  have low : 0 < p.ht (q / l) := by
    rw [hh]; exact mul_pos (lt_of_lt_of_le (by norm_num) hq.1) (div_pos h.pos h.rate)
  have high : p.ht (q / l) < H := col_lt h.up.le (by rw [hh]; trop [n, h.tall, h.above])
  rw [residue hf.toRoof low high σ T (fun _ => by rw [hf.ext, cre_ofReal])]
  have ceiling' : p.roof T σ (q / l) R H F = (p.D : 𝓒) * p.hop l q * p.ceiling T σ l R H F q := by
    have ni := (ceiling_reg h hf hs T).ni.comp
      ((NearlyInternalOn.const (q : 𝓒)).prod .id) (fun _ hx => ⟨m, hx⟩)
    rw [ceiling, ← intervalIntegral_const_mul ni]
    refine intervalIntegral_congr fun x _ => ?_
    have rel' : zz x H - p.center σ (q / l) = p.rel σ l H x q := by
      rw [co, map_add, map_mul, rel]; ring
    dsimp only [shine]
    rw [rel', hop', mul_left_comm]
  congr 1
  rw [ceiling', res, mark', hop', echo, remainder, amp, map_mul, map_add, map_mul, map_ofNat]
  ring

def slope (p : Pool) (T : Tap) (σ l R H : 𝓡) (F : 𝓒 → 𝓒) :=
  p.amp T * (cz F p.s * p.step σ l) + (↑(p.r / l) : 𝓒) * p.remainder T σ l R H F 0

lemma echo_deriv : HasRegularDerivAlongAt 0 1 (p.echo T σ l R H F) (p.slope T σ l R H F) := by
  have z := zero_crown h.above
  have m : HasRegularDerivAlongAt 0 1 (p.mark σ l) (p.step σ l) :=
    ((HasRegularDerivAlongAt.const _).add (HasRegularDerivAlongAt.id.mul (.const _))).of_eq (by simp)
  have c := (hf.hol.cdat hf.opens (mark_map h hf hs z) _).comp m
  have d := (hol_remainder h hf hs T).cdat open_crown z 1
  have dh : HasRegularDerivAlongAt 0 1 (p.hop l) (↑(p.r / l) : 𝓒) :=
    (HasRegularDerivAlongAt.id.mul (.const _)).of_eq (by simp)
  refine (((HasRegularDerivAlongAt.const _).mul c).add (dh.mul d)).of_eq ?_
  simp only [mark, hop, slope, zero_mul, zero_add, add_zero]

variable {G : 𝓒 → 𝓒} {g : 𝓡 → 𝓡}

/-- Derivative extrapolation. -/
lemma extrap (hg : Cover D R H g G) :
    twig.apply (p.code T σ l R f g) = p.amp T * f p.s + σ * l * cre (p.slope T σ l R H G) := by
  have hol := ((Hol.id _).mul (hol_echo h hf hs T) open_crown).add
    ((Hol.const (↑(σ * l) : 𝓒) _).mul (hol_echo h hg hs T) open_crown) open_crown
  have d := (HasRegularDerivAlongAt.id.mul (echo_deriv h hf hs T)).add
    ((HasRegularDerivAlongAt.const (↑(σ * l) : 𝓒)).mul (echo_deriv h hg hs T))
  have zero : p.echo T σ l R H F 0 = ↑(p.amp T * f p.s) := by
    simp only [echo, mark, hop, hf.ext, zero_mul, add_zero, map_mul]
  rw [twig_real h.above hol d]
  · rw [zero]
    simp only [one_mul, zero_mul, add_zero, zero_add, map_add, cre_ofReal]
    rw [cre_mul, cre_ofReal, cim_ofReal, zero_mul, sub_zero]
  intro x hx
  rw [code, echo_ping h hf hs T hx, echo_ping h hg hs T hx, map_add]
  congr 1 <;> rw [cre_mul, cre_ofReal, cim_ofReal, zero_mul, sub_zero]

omit hs in
lemma cz_cre : cre (cz F p.s) = dirDerivWithin univ 1 f p.s := by
  have m := hf.on_strip p.s _ (left_mem_Icc.mpr h.up.le)
  rw [zz_zero] at m
  have d := (cdat_real hf.hol hf.opens m).clm cre
  simpa only [hf.ext, cre_ofReal] using d.eqn.symm

omit hs

lemma slope_diff :
    (cre (p.slope T 1 l R H F) - cre (p.slope T (-1) l R H F)) =
      2 * (p.amp T * (p.d / l) - p.gain * T.β * (p.r / l)) * dirDerivWithin univ 1 f p.s := by
  have e : p.slope T 1 l R H F - p.slope T (-1) l R H F =
      ↑(2 * (p.amp T * (p.d / l) - p.gain * T.β * (p.r / l))) * cz F p.s := by
    unfold slope remainder step
    rw [ceiling_zero p T (-1)]
    simp only [mark, zero_mul, add_zero, zz, map_mul, map_ofNat, map_sub, map_neg, map_one]
    ring
  rw [← map_sub, e, cre_mul, cre_ofReal, cim_ofReal, zero_mul, sub_zero, cz_cre h hf]

/-- Readout of the two slow profile values. -/
def price (p : Pool) := cpi * p.D

def channels (p : Pool) (a b : 𝓡) : 𝓡 × 𝓡 :=
  (p.price * (a + p.d * b), -p.price * p.r * b)

def bulletin (p : Pool) (a b : 𝓡) : Triad :=
  (p.channels a b, 2 * (p.channels a b).1)

/-- The complete slow extrapolation formula. -/
lemma exchange (hg : Cover D R H g G) :
    twig.apply (p.code T 1 l R f g) + twig.apply (p.code T (-1) l R f g) =
      T.act (p.bulletin (f p.s) (dirDerivWithin univ 1 g p.s)) := by
  rw [extrap h hf norm_one T hg, extrap h hf (by simp) T hg]
  have key := slope_diff h hg T
  rw [sub_eq_iff_eq_add] at key
  rw [key]
  rw [Tap.act_apply]
  dsimp [amp, gain, bulletin, channels, price]
  have hl := h.rate.ne'
  field_simp
  ring

end Pool

/-! ### Pay for the continuation; final theorem `Packet.near` -/

lemma convex_strip {D} (h : Convex 𝓡 D) (w) : Convex 𝓡 (strip w D) := by
  let L : 𝓒 →ₗ[𝓡] 𝓡 :=
    { toFun := fun z => cim z / w
      map_add' := by intros; simp [add_div]
      map_smul' := by intros; simp [mul_div_assoc] }
  exact (h.linear_preimage cre.toLinearMap).inter (ordConnected_slit.convex.linear_preimage L)

lemma height_between {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    ∃ x : 𝓡, 0 < x ∧ a < ‖x‖ ∧ ‖x‖ < b := by
  obtain ⟨r, h₁, h₂⟩ := exists_between h
  obtain ⟨x, hx, rfl⟩ := exists_col_pos (ha.trans_lt h₁)
  exact ⟨x, hx, h₁, h₂⟩

/-- Density resolved at width δ, supported with a margin. -/
structure Packet (δ R : 𝓡) (f : 𝓡 → 𝓡) : Prop where
  glide : ∃ A, Glide ‖δ‖ f A
  compact : ∀ x ∉ Icc δ (R - δ), f x = 0

namespace Packet

variable {δ R : 𝓡} {f g : 𝓡 → 𝓡} (hf : Packet δ R f)
include hf

lemma ni : NearlyInternal f := hf.glide.choose_spec.ni

lemma limits (hd : 0 < δ) (x) (hx : x ∉ Icc 0 R) : f x = 0 :=
  hf.compact x (fun h => hx ⟨hd.le.trans h.1, h.2.trans (sub_le_self _ hd.le)⟩)

lemma add (hg : Packet δ R g) : Packet δ R (fun x => f x + g x) :=
  ⟨⟨_, hf.glide.choose_spec.loan.add hg.glide.choose_spec.loan⟩,
    fun x hx => by rw [hf.compact x hx, hg.compact x hx, add_zero]⟩

lemma mul (a) : Packet δ R (fun x => a * f x) :=
  ⟨⟨_, (LineExtensionBound.const _ _).mul hf.glide.choose_spec.loan⟩,
    fun x hx => by rw [hf.compact x hx, mul_zero]⟩

lemma cover {w H : 𝓡} (hd : 0 < δ) (hw : ‖w‖ < ‖δ‖) (hh : ‖H‖ < ‖w‖) :
    Pool.Cover (strip w univ) R H f (reach w f) := by
  have nw := (norm_nonneg _).trans_lt hh
  obtain ⟨A, hfA⟩ := hf.glide
  have tall : Tall (widthPlate ‖δ‖) w f A :=
    ⟨Glide.ok (nw.trans hw), fun _ _ => hw, hfA⟩
  have margin z (hz : ‖cim z‖ ≤ ‖H‖) : z ∈ strip w univ :=
    ⟨trivial, slit_of_norm_lt (by trop [hz, hh])⟩
  have on x y (hy : y ∈ Icc 0 H) : zz x y ∈ strip w univ :=
    margin _ (by simpa using norm_mono hy.1 hy.2)
  refine ⟨⟨open_strip w isOpen_univ, convex_strip (convex_univ) w, on,
    tall.reach_hol (norm_pos_iff.mp nw), ?_⟩, fun x => tall.ground trivial,
    fun z hz => margin z hz.le⟩
  intro x hx y hy
  refine tall.reach_zero (on x y hy) fun t ht => hf.compact _ ?_
  rw [cre_zz]
  rintro ⟨lo, hi⟩
  have hs : -δ < t * w ∧ t * w < δ :=
    abs_lt.mp (col_abs_lt hd.le (by trop [hw, norm_le_of_slit ht]))
  exact hx ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- Apply exchange: between lag perturbations and the packet
width, choose suitable continuation heights. -/
lemma near (hg : Packet δ R g) {p : Pool} {l}
    (hl : 0 < l) (hd : 0 < δ) (hp : 0 < p.r)
    (hs : max ‖p.d‖ ‖p.r‖ < ‖l‖ * ‖δ‖) (T : Tap) :
    twig.apply (p.code T 1 l R f g) + twig.apply (p.code T (-1) l R f g) =
      T.act (p.bulletin (f p.s) (dirDerivWithin univ 1 g p.s)) := by
  have sh : max ‖p.d / l‖ ‖p.r / l‖ < ‖δ‖ := by trop [hs]
  obtain ⟨H, pos, hp', hh⟩ := height_between (by positivity) sh
  obtain ⟨w, _, hw, hwd⟩ := height_between (norm_nonneg _) hh
  obtain ⟨c, hc, hc'⟩ := exists_dilator hp'
  have rise : p.Rise l H ‖c‖ := ⟨hl, hp, pos, hc, by rwa [mul_comm]⟩
  exact Pool.exchange rise (hf.cover hd hwd hw) T (hg.cover hd hwd hw)

end Packet

/-! ## Far: moment removal and testing the rational kernel -/

/-- Moment removal: subtract shifted copies with shifts in [8R,16R], with
weights extrapolating shift zero. -/
def erase (R : 𝓡) := Quad.echo (16 * R)

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {f : X → 𝓡 → 𝓡}

lemma erase_ni {S : Set X} (hf : NearlyInternalOn (fun p => f p.1 p.2) (S ×ˢ univ)) (R) :
    NearlyInternalOn (fun p => erase R (f p.1) p.2) (S ×ˢ univ) :=
  hf.sub (Quad.origin.ni_apply
    (F := fun (p : X × 𝓡) q => f p.1 (p.2 - 16 * R * q))
    (hf.comp (S := (S ×ˢ (univ : Set 𝓡)) ×ˢ Quad.sample)
      (NearlyInternalOn.id.fst.fst.prod (NearlyInternalOn.id.fst.snd.sub
        ((NearlyInternalOn.const _).mul NearlyInternalOn.id.snd)))
      (fun _ hp => ⟨hp.1.1, trivial⟩)))

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
  {S : Sheet X} {A : ℝ}

lemma lineExtensionBound_quad (q : Quad)
    (hn : NearlyInternalOn (fun p => f p.1 p.2) (S.dom ×ˢ Quad.sample))
    (hf : ∀ y ∈ Quad.sample, LineExtensionBound S (fun x => f x y) A) :
    LineExtensionBound S (fun x => q.apply (f x)) A := by
  have ha := (hf 1 (right_mem_Icc.mpr (by norm_num))).nonneg
  refine (LineExtensionBound.isum (q.ni_uncurry_term hn) ha (fun i hi => ?_)).mono
    (mul_le_of_le_one_left ha q.size)
  exact ((LineExtensionBound.const _ _).mul (hf _ (q.node_mem i hi))).mono
    (mul_le_of_le_one_left ha (q.norm_weight i hi))

lemma erase_fee (hn : NearlyInternalOn (fun p => f p.1 p.2) (S.dom ×ˢ univ))
    {g : X → 𝓡} (hg : NearlyInternalOn g S.dom)
    (hf : ∀ y, LineExtensionBound S (fun x => f x (g x - y)) A) (R) :
    LineExtensionBound S (fun x => erase R (f x) (g x)) A :=
  ((hf 0).congr (g := fun x => f x (g x)) (fun _ _ => by rw [sub_zero])).sub_same
    (lineExtensionBound_quad Quad.origin
      (hn.comp (NearlyInternalOn.id.fst.prod (hg.liftLeft.sub
        ((NearlyInternalOn.const _).mul NearlyInternalOn.id.snd))) (fun _ hp => ⟨hp.1, trivial⟩))
      (fun _ _ => hf _))
end

lemma erase_zero (R) : erase R (fun _ => 0) = fun _ => 0 :=
  funext fun _ => Quad.echo_eq (fun _ _ => rfl)

namespace Packet
variable {δ R : 𝓡} {f : 𝓡 → 𝓡}
  (hf : Packet δ (8 * R) f) (hd : 0 < δ) (hr : 0 < R)
include hf hd hr

omit hf hd in
private lemma shifts {q} (hq : q ∈ Quad.sample) :
    2 * R ≤ 16 * R * q ∧ 0 ≤ 16 * R * q ∧ 16 * R * q ≤ 16 * R := by
  have h := mul_le_mul_of_nonneg_left hq.1 hr.le
  have low : 2 * R ≤ 16 * R * q := by linarith
  exact ⟨low, (by positivity : 0 ≤ 2 * R).trans low,
    mul_le_of_le_one_right (by positivity) hq.2⟩

/-- The side copies are late enough. -/
lemma erased_same {x} (hx : x ≤ R) :
    erase R f x = f x ∧ dirDerivWithin univ 1 (erase R f) x = dirDerivWithin univ 1 f x := by
  have e : EqOn (erase R f) f (Iio (2 * R)) := by
    intro y hy
    exact Quad.echo_eq fun q hq => hf.compact _ fun h =>
      (sub_neg.mpr (lt_of_lt_of_le hy (shifts hr hq).1)).not_ge (hd.le.trans h.1)
  have h : x < 2 * R := by linarith
  exact ⟨e h, dirDerivWithin_congr_open isOpen_Iio h e 1⟩

omit hd in
lemma erased : Packet δ (100 * R) (erase R f) := by
  constructor
  · obtain ⟨A, hA⟩ := hf.glide
    refine ⟨A, erase_fee (f := fun _ => f) (hf.ni.after NearlyInternalOn.id.snd) .id (fun y =>
      hA.loan.comp ?_) R⟩
    exact ⟨NearlyInternalOn.id.sub (.const _), fun _ _ => trivial,
      fun _ v h => ⟨v, h.dir, fun _ _ => add_sub_right_comm ..⟩⟩
  intro x hx
  have z w (hw : 0 ≤ w) (hw' : w ≤ 16 * R) : f (x - w) = 0 :=
    hf.compact _ fun ha => hx ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have e := z 0 le_rfl (by positivity)
  rw [sub_zero] at e
  exact (Quad.echo_eq fun _ hq => z _ (shifts hr hq).2.1 (shifts hr hq).2.2).trans e

/-- Test the modified packet against g; in the subtrahend shift the
integration variable to restore the original support. Thus the
quadrature can act on g rather than on the packet. It gives
exactly g back, thus erasing the would-be output. -/
lemma cancel {g : 𝓡 → 𝓡} (hg : NearlyInternal g)
    (ext : ∀ x ∈ Icc 0 (8 * R), IsTate (fun q => g (16 * R * q + x))) :
    intervalIntegral 0 (100 * R) (fun x => erase R f x * g x) = 0 := by
  have bound x (hx : f x ≠ 0) : x ∈ Icc 0 (8 * R) :=
    by_contra fun h => hx (hf.limits hd _ h)
  simp_rw [mul_comm _ (g _)]
  apply Quad.cancel hf.ni hg
  · intro x hx
    obtain ⟨l, u⟩ := bound x hx
    refine ⟨⟨l, by linarith⟩, fun q hq => ?_⟩
    obtain ⟨a, b⟩ := (shifts hr hq).2
    exact ⟨add_nonneg l a, by linarith⟩
  · intro x hx
    simpa only [add_comm x] using ext x (bound x hx)

end Packet

namespace Pool
variable {R σ k : 𝓡} {p : Pool}

private lemma no_pole {c h : 𝓡} {z : 𝓒} (hz : ‖z‖ < max ‖c‖ ‖h‖) :
    (z - c) ^ 2 + (h : 𝓒) ^ 2 ≠ 0 := by
  have e : (z - c) ^ 2 + (h : 𝓒) ^ 2 = (z - zz c h) * (z - zz c (-h)) := by
    simp only [zz, map_neg]
    rw [factor, mul_neg, sub_add_eq_sub_sub, sub_add_eq_sub_sub, sub_neg_eq_add]
  rw [e]
  refine mul_ne_zero (sub_ne_zero.mpr (ne_of_apply_ne norm ?_))
    (sub_ne_zero.mpr (ne_of_apply_ne norm ?_))
  · exact (show ‖z‖ < ‖zz c h‖ by rwa [norm_eq_max (zz ..), cre_zz, cim_zz]).ne
  · exact (show ‖z‖ < ‖zz c (-h)‖ by rwa [norm_eq_max (zz ..), cre_zz, cim_zz, norm_neg]).ne

/-- Kernel outside all packet moments: address range much
smaller than distance to either pole, so we really do have a
Tate test. -/
lemma far {δ f} (hf : Packet δ (8 * R) f) (hd : 0 < δ) (hr : 0 < R)
    (hh : p.ht k ≠ 0)
    (hs : ‖R‖ < max ‖p.center σ k‖ ‖p.ht k‖) (T : Tap) :
    p.ping T σ k (100 * R) (erase R f) = 0 := by
  refine hf.cancel hd hr (sound_ni hh T σ) (fun x hx => ?_)
  obtain ⟨c, hc, hc'⟩ := exists_dilator hs
  let z := fun q : 𝓒 => (16 : 𝓒) * R * q + x
  have den q (hq : q ∈ crown ‖c‖) :
      (z q - p.center σ k) ^ 2 + (p.ht k : 𝓒) ^ 2 ≠ 0 := by
    change ‖q‖ < ‖c‖ at hq
    apply no_pole
    have xn := norm_mono hx.1 hx.2
    unfold z
    trop [xn, hq, hc, hc']
  have hz : Hol z (crown ‖c‖) :=
    ((Hol.const ..).mul (.id _) open_crown).add (.const ..) open_crown
  have h : Hol (fun q => p.shine T σ k (z q)) (crown ‖c‖) :=
    (Hol.const ..).mul (hol_glare open_crown
      (hz.sub (.const ..) open_crown) (.const ..) den T σ) open_crown
  refine (tate_real hc h).congr (fun q _ => ?_)
  have e : z (q : 𝓒) = ↑(16 * R * q + x) := by simp only [z, map_mul, map_add, map_ofNat]
  rw [e, shine_real, cre_ofReal]

end Pool
end PressureFeedback.Orr

end

end OAI.MathematicalPhysics.NavierStokes
