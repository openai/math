module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Pitch
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.Integer


open OAI.Analysis.AsymptoticField
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Orr

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol
variable [Scale]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {x : X} {t : 𝓡}

variable {X₀ : ℕ → Type} [Model X X₀]
variable (c : Concert X)

namespace Concert

open Pane

/-! ## Three fast clocks -/

def triple : Finset 𝓡 := {0, 1, 2}

lemma keys {i} : i ∈ triple ↔ i ∈ irange 0 2 := by
  simp only [triple, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨cInt.zero_mem, le_rfl, by norm_num⟩
    · exact ⟨cInt.one_mem, by norm_num, by norm_num⟩
    · exact ⟨ofNat_mem _ _, by norm_num, le_rfl⟩
  · intro hi
    rcases hi.2.1.eq_or_lt with e | e
    · exact .inl e.symm
    have h : 1 ≤ i := by simpa using (cInt_succ_le_iff cInt.zero_mem hi.1).mpr e
    rcases h.eq_or_lt with e | e
    · exact .inr (.inl e.symm)
    · exact .inr (.inr (le_antisymm hi.2.2 (by
        simpa [one_add_one_eq_two] using (cInt_succ_le_iff cInt.one_mem hi.1).mpr e)))

lemma expand (f : 𝓡 → 𝓒) : ∑ i ∈ triple, f i = f 0 + f 1 + f 2 := by
  norm_num [triple, add_assoc]

/-! ## Target inversion -/

section

def mute (x) := ∀ t ∈ c.k.time.dom, c.amp (t, x) = 0

/-- Multiply the wave by an older tall signal. -/
def sound (f : 𝓡 × X → 𝓡) (x : X) (z : 𝓒) :=
  c.voice z * soar c.v f x z

def cash (n : ℕ) := c.A * c.B / ‖c.w‖ ^ n

/-- Normalized first channel; response gain times real part will be
the prescribed first column component. -/
def u (p) := (c.amp p).1 * (c.det p)⁻¹ * (2 / cpi)

/-- Normalized second channel, including also the height factor r:
gain*r = πQ/2. -/
def j (p) := (c.amp p).2 * (c.Q p)⁻¹ * (2 / cpi)

lemma cheapA : 0 ≤ c.A := c.crest.fee.nonneg
lemma cheapB : 0 ≤ c.B := c.bill.nonneg

/-- A muted amplitude. -/
structure Base (f : 𝓡 × X → 𝓡) : Prop where
  fee : MovingDomain.LineExtensionBound c.k.sheet f (c.B * c.H)
  mute : ∀ x, c.mute x → ∀ t ∈ c.k.time.dom, f (t, x) = 0

lemma u_base : c.Base c.u where
  fee := ((c.bill.fst.mul c.green.old.iD).mul (.const _ _)).mono
    (by trop [c.one, c.cheapB, norm_cpi])
  mute x h t ht := by simp [u, h t ht]

lemma j_base : c.Base c.j where
  fee := ((c.bill.snd.mul c.green.old.iQ).mul (.const _ _)).mono
    (by trop [c.one, c.cheapB, norm_cpi])
  mute x h t ht := by simp [j, h t ht]

lemma sound_real {f} (hf : c.Base f) (hx : x ∈ c.k.land.dom) (ht : t ∈ c.k.time.dom) :
    cre (c.sound f x t) = c.wave t * f (t, x) := by
  rw [sound, c.mast.real hf.fee hx ht, cre_mul, cre_ofReal, cim_ofReal, c.voice_spec.2.1,
    mul_zero, sub_zero]

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

lemma sound_tone {f} (hf : c.Base f) :
    c.p.Tone c.k.land c.mute (c.sound f) (c.cash 4) where
  toNote := (c.voiced.mul (c.mast.note hf.fee)).mono
    (by unfold cash; trop [c.wp, c.tiny, c.one, c.cheapA, c.cheapB])
  off x hx z hz e := by
    rcases e with e | e
    · rw [sound, c.mast.zero hf.fee hx (hf.mute x e) hz, mul_zero]
    · rw [sound, c.flash.off z hz e, zero_mul]

lemma sound_rate {f} (hf : c.Base f) :
    c.p.Tone c.k.land c.mute (fun x => MovingDomain.cz (c.sound f x)) (c.cash 6) := by
  have b := (c.rate.mul (c.mast.note hf.fee)).add (c.voiced.mul (c.mast.slope hf.fee))
  refine (c.sound_tone hf).derive ((b.mono ?_).congr (fun x hx z hz => ?_))
  · unfold cash
    trop [c.nv, c.wp, c.tiny, c.one, c.cheapA, c.cheapB]
  · exact (((c.flash.hol.regAt c.pane.opens hz).cdat 1).mul
      (((c.mast.hol hf.fee hx).regAt c.pane.opens hz).cdat 1)).eqn

/-! We will realize the following holomorphic chart data:

* Its *derivative*, sampled at pole coordinates, must meet three
  sum conditions: `cancel`, `signed`, `rock`. This system corresponds
  to three channels of the residue: we cancel the derivative term
  in the first column component, prescribe the derivative term in
  the second, and control the value term (common to first component
  and trace). In `rock` the Jacobian has been simplified using both
  other conditions.
* `target` explicitly solves these conditions (the small gap κ
  has valuation one). We can write this solution holomorphically,
  in particular we lift the inverse of Q.
* `strike` gives time derivative via chain rule; for the *value*
  itself take primitive. Prescribing this constant of integration
  respects the activity window.
-/

def last (x) (z : 𝓒) := c.sound c.j x z * c.l x * (2 : 𝓒)⁻¹

def second (x) (z : 𝓒) :=
  (MovingDomain.cz (c.sound c.u x) z + c.sound c.j x z * MovingDomain.cz (soar c.v c.d x) z) *
  soar c.v (fun p => (c.Q p)⁻¹) x z * (-(c.κ : 𝓒)⁻¹)

/-- On 0,1,2. The sum of these targets, and their two clock-weighted sums,
are chosen for three channels (one cancellation). -/
def target (i : 𝓡) :=
  if i = 0 then (fun x z => (c.last x z + c.second x z * (1 + c.κ)) * (-1))
  else if i = 1 then c.second else c.last

lemma target_tone (i) : c.p.Tone c.k.land c.mute (c.target i) (c.cash 10) := by
  have h := c.sound_tone c.j_base
  have h₂ : c.p.Tone c.k.land c.mute c.last (c.cash 10) :=
    ((h.mul (.land c.pane (loanReal c.green.speed))).mul (c.fixed _)).mono
      (by unfold cash; trop [c.wp, c.tiny, c.one, c.cheapA, c.cheapB])
  have h₁ : c.p.Tone c.k.land c.mute c.second (c.cash 10) :=
    ((((c.sound_rate c.u_base).add (h.mul (c.mast.slope c.d_fee))).mul
      (c.mast.note c.green.old.iQ)).mul (c.fixed _)).mono
      (by unfold cash; trop [c.nv, c.wp, c.tiny, c.one, c.nk, c.cheapA, c.cheapB])
  unfold target
  split
  · exact ((h₂.add (h₁.mul (c.fixed _))).mul (c.fixed _)).mono
      (by trop [h₁.nonneg, c.nk])
  split
  · exact h₁
  · exact h₂

/-- Applied target. -/
def strike (i) (x) (z : 𝓒) := c.target i x z * MovingDomain.cz (c.Z i x) z

/-- Chart *value* along route. -/
def note (i) (x) := c.p.sum (c.strike i x)

lemma strike_tone (i) : c.p.Tone c.k.land c.mute (c.strike i) (c.cash 12) :=
  ((c.target_tone i).mul (c.direction i)).mono
    (by unfold cash; trop [c.wp, c.tiny, c.one, c.cheapA, c.cheapB])

lemma note_tone (i) : c.p.Tone c.k.land c.mute (c.note i) (c.cash 12) :=
  (c.strike_tone i).primitive c.diam

/-! Algebra of the inversion. -/

section
omit [FiniteDimensional 𝓡 X] [ModelVectorSpace X X₀]

lemma target_sum (x z) :
    ∑ i ∈ triple, c.target i x z =
      -(c.κ : 𝓒) * c.second x z := by
  rw [expand]
  simp [target]; ring

lemma cancel (x z) :
    ∑ i ∈ triple, c.K i x * c.target i x z = 0 := by
  rw [expand]
  simp [K, step, target]; ring

variable (hx : x ∈ c.k.land.dom)
include hx

lemma signed (z) :
    ∑ i ∈ triple, (sign i : 𝓒) * c.K i x * c.target i x z = -c.sound c.j x z := by
  have e : 2 * (c.K 2 x * c.target 2 x z) = c.sound c.j x z := by
    have : (c.l x : 𝓒) ≠ 0 := by simpa using (c.lpos hx).ne'
    simp [K, step, target, last]
    field_simp
  have h := c.cancel x z
  rw [expand] at h ⊢
  simp [sign]
  linear_combination h - e

lemma rock (ht : t ∈ c.k.time.dom) :
    c.Q (t, x) * (∑ i ∈ triple, c.target i x t) =
      MovingDomain.cz (c.sound c.u x) t + c.sound c.j x t * MovingDomain.cz (soar c.v c.d x) t := by
  have hq : MovingDomain.LineExtensionBound c.k.sheet (fun p => (c.Q p)⁻¹) c.H := c.green.old.iQ
  have nq : (c.Q (t, x) : 𝓒) ≠ 0 := (map_ne_zero _).mpr (c.Q_pos ⟨ht, hx⟩).ne'
  have nk : (c.κ : 𝓒) ≠ 0 := (map_ne_zero _).mpr c.kpos.ne'
  rw [c.target_sum, second, c.mast.real hq hx ht, map_inv₀]
  field_simp

end

variable (hx : x ∈ c.k.land.dom)
include hx

omit [FiniteDimensional 𝓡 X] in
/-- The strike sum is a derivative along real time. Only need this
relation on real points, not on the contour. -/
lemma strike_sum (ht : t ∈ c.k.time.dom) :
    ∑ i ∈ triple, c.strike i x t = MovingDomain.cz (c.sound c.u x) t := by
  have e i : c.strike i x t = c.Q (t, x) * c.target i x t +
      MovingDomain.cz (soar c.v c.d x) t * ((sign i : 𝓒) * c.K i x * c.target i x t) +
      (cI * MovingDomain.cz (soar c.v c.r x) t) * (c.K i x * c.target i x t) := by
    rw [strike, c.wind i hx (c.pane.real ht), c.wind_real hx ht]
    ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [c.cancel, c.signed hx, c.rock hx ht]
  ring

lemma note_sum (ht : t ∈ c.p.time) :
    ∑ i ∈ triple, c.note i x t = c.sound c.u x t := by
  have sub := c.pane.horizontal.uIcc_subset c.pane.start ht
  have sound := (c.sound_tone c.u_base).flash x hx
  have run := sound.hol.run c.pane.opens (fun _ hy => mem_dom (sub hy) c.pane.zero)
  have off := sound.dark c.pane.start (fun h => c.pane.left.not_ge h.1)
  simp only [MovingDomain.zz_zero, off, sub_zero] at run
  have beat i := (c.strike_tone i).flash x hx
  have n i := (beat i).hol.reg.ni.comp NearlyInternalOn.id.ofReal (S := uIcc c.p.a t)
    (fun _ hy => c.pane.real (sub hy))
  simp only [note, (beat _).real ht]
  rw [← run, ← intervalIntegral_sum (fun i _ => n i)]
  exact intervalIntegral_congr fun _ hy => c.strike_sum hx (sub hy)

end

/-! ## Density -/

section

/-- Cauchy realization (`Pane.chart`). -/
def chart (i) (x) := c.p.chart (c.Z i x) (c.note i x)
def profile (i) := c.p.coast (c.Z i) (c.note i)

/-- Probe density to realize the wave. -/
def density (x) (i p) := c.profile i x (c.address i x p)

lemma sky_zero {w} (hw : 0 ≤ cim w) : w ∈ sky c.margin :=
  (neg_neg_of_pos c.margin_pos).trans_le hw

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

lemma receipt (i) :
    c.p.Receipt c.k.land c.mute c.margin (c.Z i) (c.note i) (c.H ^ 4) (c.cash 12) :=
  ⟨c.diam, c.margin_pos, fun _ => c.route i, c.path i, c.direction i, c.note_tone i⟩

lemma paid {i} (hi : i ∈ irange 0 2) (p) :
    MovingDomain.LineExtensionBound c.k.land (fun x => c.density x i p) (c.price (c.A * c.B)) := by
  refine ((c.receipt i).address
    ((c.address_ni hi).comp (NearlyInternalOn.id.prod (.const p)) (fun _ hx => ⟨hx, trivial⟩))
    (c.L i) (fun _ _ => c.L_fare i) ?_ ?_ (W := c.H⁻¹ ^ 80)).mono ?_
  · intro x hx
    trop [c.L_norm i x, c.l_bounds hx, c.nm, c.one]
  · exact fun _ ht _ _ hr => c.motion hr (c.pane.times ht) hi p
  · unfold Song.price cash
    trop [c.wp, c.nm, c.one, c.tiny, c.cheapA, c.cheapB]

omit [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] in
lemma across_keys {f : X → 𝓡 → 𝓡 → 𝓡}
    (slice : ∀ i ∈ triple, NearlyInternalOn (fun q => f q.1 i q.2) (c.k.land.dom ×ˢ univ)) :
    NearlyInternalOn (fun q => f q.1 q.2.1 q.2.2) (c.k.land.dom ×ˢ (irange 0 2 ×ˢ univ)) := by
  have all : NearlyInternalOn (fun q => ∑ i ∈ triple, if q.2.1 = i then f q.1 i q.2.2 else 0)
      (c.k.land.dom ×ˢ (irange 0 2 ×ˢ univ)) :=
    .sum fun i hi => NearlyInternalOn.ite_int_eq NearlyInternalOn.id.snd.fst
      (.const _) (fun _ h => h.2.1.1)
      (fun _ _ => (keys.mp hi).1)
      ((slice i hi).comp (NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.snd)
        (fun _ h => ⟨h.1.1, trivial⟩))
      (.const _)
  exact all.congr (fun _ h => by simp [keys.mpr h.2.1])

lemma ni_i (i) (hi : i ∈ triple) :
    NearlyInternalOn (fun q => c.density q.1 i q.2) (c.k.land.dom ×ˢ univ) := by
  simp only [density, profile]
  have n := (c.receipt i).ni.comp (NearlyInternalOn.id.fst.prod (c.address_ni (keys.mp hi)))
    (fun _ h => ⟨h.1, trivial⟩)
  exact n

variable (hx : x ∈ c.k.land.dom)
include hx

lemma muted (he : c.mute x) : c.density x = 0 :=
  funext fun i => funext fun _ => (c.receipt i).mute_profile hx he _

lemma clear (i) {w} (he : w ∉ c.range x) :
    c.chart i x w = 0 ∧ MovingDomain.cz (c.chart i x) w = 0 :=
  c.shadow hx i ((c.note_tone i).flash x hx) he

lemma roof (i H) : Pool.Roof (sky c.margin) (c.horizon x) H (c.chart i x) where
  opens := open_sky _
  convex := convex_sky _
  on_strip _ _ hy := c.sky_zero (by simpa using hy.1)
  hol := (c.route i hx).hol_chart ((c.note_tone i).flash x hx)
  compact _ e _ _ := (c.clear hx i
    (fun h => e (by simpa using c.licensed h))).1

lemma compact (i) (y) (he : y ∉ Icc 0 (c.horizon x)) :
    c.profile i x y = 0 := by
  change cre (c.chart i x y) = 0
  rw [← MovingDomain.zz_zero, (c.roof hx i 0).compact y he 0 ⟨le_rfl, le_rfl⟩, map_zero]

omit hx in
lemma volume : Supply c.k.land (irange 0 2)
    (fun x => (c.atLabel x).licenses (c.s x)) c.density (c.price (c.A * c.B)) :=
  ⟨c.across_keys c.ni_i, fun _ => c.paid, fun _ hy i _ _ hp => c.compact hy i _ hp⟩

end

/-! ## Raw response -/

section

/-- Response of one clock. -/
def play (x) (t) (i) :=
  (c.s x).batch c.m (c.L i x) (c.density x i) t

def total (x) (t) :=
  (c.s x).raw c.m (c.atLabel x).beats (c.density x) t

lemma total_eq (x t) :
    c.total x t = ∑ i ∈ triple, c.play x t i :=
  isum_eq_finite (fun _ => keys.mp) (fun _ hi h => (h (keys.mpr hi)).elim)

/-- Complex residue of one clock. -/
def answer (T : Tap) (x) (t) (i) :=
  (c.pool t x).res T (sign i) (c.K i x) (c.chart i x)

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

variable (hx : x ∈ c.k.land.dom)
include hx
variable {i : 𝓡}

lemma pulse (hi : i ∈ irange 0 2) (ht : t ∈ c.D) (T : Tap) :
    T.act (c.play x t i) =
      (c.pool t x).ping T (sign i) (c.K i x) (c.horizon x) (c.profile i x) := by
  have hP : ‖c.w‖⁻¹ ≤ c.P := (le_max_left ..).trans (c.stamp hx).prices
  have hw : c.P⁻¹ ^ 8 ≤ ‖c.margin‖ * ‖c.L i x‖ := by
    trop [hP, c.wp, c.L_norm i x, c.nm, c.l_bounds hx, c.one, c.tiny]
  have hf : Glide ‖c.margin‖ (c.profile i x) _ := (c.receipt i).glide hx
  exact Pool.response (a := c.a) (c.stamp hx).resolves hi
    (c.absLK i hx) (c.LK i hx) ht ((c.history hx).D_pos ht).ne' ((c.history hx).r_pos ht).ne'
    (c.horizon_nonneg hx) (fun _ h => h) hw hf (c.compact hx i) T

/-- Response equals real part of residue (we use the real density). -/
lemma heard (hi : i ∈ irange 0 2) (ht : t ∈ c.D) (T : Tap) :
    T.act (c.play x t i) = cre (c.answer T x t i) := by
  let h := (c.pool t x).ht (c.K i x)
  have hp : 0 < h := c.height_pos i hx ht
  have tall : ‖c.h‖ * c.H ^ 2 < ‖h + 1‖ :=
    lt_of_lt_of_le (by trop [c.one, c.high])
      (norm_mono zero_le_one (le_add_of_nonneg_left hp.le))
  have zero (y) : c.chart i x (MovingDomain.zz y (h + 1)) = 0 :=
    (c.clear hx i
      (fun e => tall.not_ge (by simpa using e.2))).1
  rw [c.pulse hx hi ht,
    Pool.residue (f := c.profile i x) (c.roof hx i (h + 1)) hp (lt_add_one h) _ _ (fun _ => rfl)]
  unfold answer Pool.roof
  simp only [zero, zero_mul, intervalIntegral_const, smul_zero, zero_add]

lemma heard_sum (ht : t ∈ c.D) (T : Tap) :
    T.act (c.total x t) = cre (∑ i ∈ triple, c.answer T x t i) := by
  rw [c.total_eq, map_sum, map_sum]
  exact Finset.sum_congr rfl (fun _ hi => c.heard hx (keys.mp hi) ht T)

lemma outside (ht : t ∈ c.D) (out : t ∉ Ioo c.a c.b) : c.total x t = 0 := by
  apply tap_ext
  intro T
  have zero (i) (hi : i ∈ triple) : c.answer T x t i = 0 := by
    obtain ⟨a, b⟩ := c.clear hx i (c.far hx (keys.mp hi) ht out)
    unfold pole at a b
    simp [answer, Pool.res, a, b]
  rw [c.heard_sum hx ht, Finset.sum_eq_zero zero, map_zero, map_zero]

variable (ht : t ∈ Ioo c.a c.b)
include ht

/-- The Cauchy data at the complex pole. -/
lemma inside (i) :
    c.chart i x (c.pole i x t) = c.note i x t ∧
    MovingDomain.cz (c.chart i x) (c.pole i x t) = c.target i x t := by
  have in_time := c.base (Ioo_subset_Icc_self ht)
  have sky := c.sky_pole i hx (c.green.active in_time)
  rw [← c.pole_real i hx in_time] at sky ⊢
  have rt := c.route i hx
  have n := (c.note_tone i).flash x hx
  have z : c.p.rect.Inside (t : 𝓒) := by
    constructor
    · rw [cre_ofReal]; exact ht
    · rw [cim_ofReal]; exact ⟨c.pane.bot, c.pane.top_pos⟩
  refine ⟨rt.value n z, ?_⟩
  apply mul_right_cancel₀ (rt.ne (c.pane.real in_time))
  exact (rt.derivative n z sky).trans
    ((c.strike_tone i).flash x hx |>.slope (c.pane.real in_time))

lemma answer_form (i) (T : Tap) :
    c.answer T x t i = (c.pool t x).gain *
      ((2 * (T.γ : 𝓒) + T.α) * c.note i x t -
       c.r (t, x) *
         (cI * T.α * (c.K i x * c.target i x t) +
          T.β * ((sign i : 𝓒) * c.K i x * c.target i x t))) := by
  obtain ⟨a, b⟩ := c.inside hx ht i
  unfold pole at a b
  rw [answer, Pool.res, a, b, Pool.ht, map_mul, show (c.pool t x).r = c.r (t, x) from rfl]
  ring

lemma answer_sum (T : Tap) :
    ∑ i ∈ triple, c.answer T x t i =
      (c.pool t x).gain *
        ((2 * (T.γ : 𝓒) + T.α) * c.sound c.u x t +
         c.r (t, x) * (T.β * c.sound c.j x t)) := by
  simp only [c.answer_form hx ht, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  rw [c.note_sum hx (c.base (Ioo_subset_Icc_self ht)), c.cancel, c.signed hx]
  ring

lemma output :
    c.total x t = (c.wave t • c.amp (t, x), 2 * c.wave t * (c.amp (t, x)).1) := by
  have hu := c.base (Ioo_subset_Icc_self ht)
  have real (u : 𝓡) (w : 𝓒) : cre (u * w) = u * cre w := by
    rw [cre_mul, cre_ofReal, cim_ofReal, zero_mul, sub_zero]
  apply tap_ext
  intro T
  rw [c.heard_sum hx (c.green.active hu), c.answer_sum hx ht,
    show 2 * (T.γ : 𝓒) + T.α = (↑(2 * T.γ + T.α) : 𝓒) by rw [map_add, map_mul, map_ofNat],
    real, map_add, real, real, real,
    c.sound_real c.u_base hx hu, c.sound_real c.j_base hx hu]
  have hp : (t, x) ∈ c.k.sheet.dom := ⟨hu, hx⟩
  simp only [u, j, Pool.gain, c.r_eq, show (c.pool t x).D = c.det (t, x) from rfl,
    Tap.act_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp [(c.D_pos hp).ne', (c.Q_pos hp).ne']
  ring

omit ht

lemma channel (h : t ∈ c.D) : (c.total x t).1 = c.wave t • c.amp (t, x) := by
  by_cases in_window : t ∈ Ioo c.a c.b
  · rw [c.output hx in_window]
  · have off := c.crest.support t (fun e =>
      in_window ⟨c.left.trans_le e.1, e.2.trans_lt c.right⟩)
    rw [off, zero_smul, c.outside hx h in_window]; rfl

end

/-! ## Energy completion -/

def beats (x) := (c.atLabel x).beats

def column (x) (t) := c.wave t • c.amp (t, x)

lemma rests (x) (he : t ∉ Icc c.e c.g) : c.column x t = 0 := by
  rw [column, c.crest.support t he, zero_smul]

variable (hx : x ∈ c.k.land.dom)
include hx

omit hx in
lemma ni_clock (x) : NearlyInternalOn (c.beats x).rate (c.beats x).keys := ni_fastBeats ..

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

lemma ni_density : NearlyInternalOn (fun z => c.density x z.1 z.2) ((c.beats x).keys ×ˢ univ) :=
  c.volume.ni.holdLeft hx

lemma ni_total : NearlyInternalOn (c.total x) c.D :=
  (c.history hx).ni_raw (c.ni_clock x) (c.ni_density hx)

lemma ni_column : NearlyInternalOn (c.column x) c.D :=
  (c.ni_total hx).fst.congr (fun _ ht => (c.channel hx ht).symm)

/-- Thus delivery is energy completion from rest. -/
lemma exact_delivery (ht : t ∈ c.D) :
    (c.s x).deliver c.m (c.beats x) (c.density x) t =
      (c.s x).fill c.a (c.column x) 0 t := by
  exact (c.history hx).reset (c.ni_clock x) (c.ni_density hx) (c.stamp hx).a ht
    (c.stamp hx).launch (fun _ => c.channel hx)
    (fun _ hu le => c.outside hx hu (fun e => e.1.not_ge le))

omit [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] in
lemma drain :
    intervalIntegral c.a c.b (fun t => (c.s x).duct t (c.column x t)) = 0 :=
  (intervalIntegral_congr (fun t _ => by
    dsimp only [column]
    rw [Seat.duct_smul, smul_eq_mul]))
    |>.trans (c.ends (c.green.old.duct c.bill) hx)

/-- Energy completion preserves compact support here (`drain`). -/
lemma dark (ht : t ∈ c.D) (he : t ∉ Icc c.e c.g) :
    (c.s x).deliver c.m (c.beats x) (c.density x) t = 0 := by
  rw [c.exact_delivery hx ht]
  rcases not_and_or.mp he with early | late
  · exact (c.s x).fill_zero fun _ hu => c.rests x
      (fun e => (hu.2.trans_lt (max_lt c.left (not_le.mp early))).not_ge e.1)
  · have h := c.history hx
    have n := h.ni_duct .id (fun _ hu => hu) (c.ni_column hx)
    rw [Seat.fill, ← n.intervalIntegral_extend h.ord (a := c.a)
      (b := c.b) (c.stamp hx).a (c.stamp hx).b ht,
      c.drain hx, c.rests x he]
    · simp [Seat.tensor]
    · intro _ hu
      rw [c.rests x, Seat.duct_zero]
      exact fun e => ((lt_min c.right (not_le.mp late)).trans_le hu.1).not_ge e.2

omit hx

lemma sale :
    c.Sale c.k c.D c.s c.m c.e c.g c.wave c.amp c.density (c.price (c.A * c.B)) :=
  ⟨c.volume, fun _ => c.muted, fun _ hx _ => c.dark hx,
    fun _ hx _ ht => c.exact_delivery hx (c.green.active ht)⟩

end Concert

/-- Fast column prescription (§RO.b). Margins counted against `H`. -/
theorem Song.Green.sell [FiniteDimensional 𝓡 X] [ModelVectorSpace X X₀]
    {k : Run X} {D : Set 𝓡} {s : X → Seat} {m : Mesh}
    {P H A B : ℝ} {r : Song X} {e g : 𝓡} {wave : 𝓡 → 𝓡}
    {amp : 𝓡 × X → Components} :
    r.Green k D s m P H → Crest r.w r.h e g wave A →
    r.a < e → e ≤ g → g < r.b → H⁻¹ ≤ ‖e - r.a‖ → H⁻¹ ≤ ‖g - r.b‖ →
    MovingDomain.LineExtensionBound k.sheet amp B →
    ∃ f, r.Sale k D s m e g wave amp f (r.price (A * B)) := by
  intro run crest left window right left_gap right_gap bill
  by_cases ne : k.land.dom.Nonempty
  · let c : Concert X := ⟨r, k, D, s, m, P, H, e, g, wave, amp, A, B, ne, run, crest, left, window,
      right, left_gap, right_gap, bill⟩
    exact ⟨_, c.sale⟩
  · have hp : 0 ≤ r.price (A * B) := by
      unfold Song.price; exact div_nonneg (mul_nonneg crest.fee.nonneg bill.nonneg)
        (pow_nonneg (norm_nonneg _) _)
    exact ⟨(fun _ _ _ => 0),
      ⟨NearlyInternalOn.const _,
        fun _ _ _ => (LineExtensionBound.zero _).mono hp, fun _ _ _ _ _ _ => rfl⟩,
      fun _ _ _ => rfl, fun _ hx => (ne ⟨_, hx⟩).elim, fun _ hx => (ne ⟨_, hx⟩).elim⟩

end PressureFeedback.Orr

end

end OAI.MathematicalPhysics.NavierStokes
