module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.API
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfUnary

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix.HalfOutput
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.CovStateMarch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Cost on left-composition inputs; continuity

[V] D1. The right solution also acts cheaply on outputs of the differential
operator. We gain an order by comparing the forcing to an evolution derivative
through the same generator.

Here we show:

* `Bill.localRL`: our local half-wave solution has **no loss** on the appropriate
  local operator outputs
* `half_cv`: joint continuity with parameters
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix

set_option autoImplicit false

open Beam Beam.Path Roll Semi Tay.Component
open Torus hiding Slow D
open scoped Accelerate ComplexConjugate

local notation "ii" => (Deck.spiral)
set_option synthInstance.maxSize 512 -- nested Pi spaces

attribute [local instance] Run.curr
open Gauge
open Stat

-- Avoid unfolding the concrete slots (performance).

attribute [local irreducible] Beam.box

/-! ### Time derivatives -/

lemma listen_pd (M : ℕ) {f : X 4 → Audio} (hf : CPer f) (hd : CPer (pd 0 f))
    (h : Differentiable ℝ f) (t : ℝ) :
    HasDerivAt (listen M f) (listen M (pd 0 f) t) t := by
  refine hasDerivAt_pi.mpr fun i => ?_
  simp only [listen_eq M hf, listen_eq M hd]
  exact hasDerivAt_fc_slice h hd.1 (.proj i.2) _ _

lemma scale_listen (M : ℕ) {f : X 4 → Audio} (hf : CPer f) (c : ℂ) :
    listen M (c • f) = c • listen M f := by
  have hg : CPer (c • f) := ⟨hf.1.const_smul _, hf.2.comp (c • ·)⟩
  funext t i
  rw [listen_eq M hg, Pi.smul_apply, Pi.smul_apply, listen_eq M hf]
  exact congrFun (fc_smul c (fun x => f (X.cons t x) i.2)) _

/-! ### The generator's row and symbol -/

section
variable [Trial] (j : Chunk) (g : Met) (ε : ℝ)

def force (v : Track (size ε)) (t : ℝ) :=
  ii ε • Stat.act (rotor j g ε t) (v t)

/-- Action of generator, scaled by spiral (-iε), between listen and chorus. -/
def feedback (f : X 4 → Audio) :=
  chorus (force j g ε (listen _ f))

/-- Synthesis row with scaled generator built in. -/
def echo (i : Slot (size ε)) (z : X 4) : Audio :=
  ∑ k, (ii ε * rotor j g ε (z 0) i k) •
    (fun a => if k.2 = a then phase k z else 0 : Audio)

lemma feedback_cast (f) :
    feedback j g ε f = castRow (echo j g ε) (listen _ f) := by
  funext z
  simp only [feedback, chorus, castRow_run, force, Stat.act,
    Pi.smul_apply, smul_eq_mul, echo, Finset.mul_sum, Finset.sum_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [smul_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  ring

lemma rotor_per : Per (fun z : X 4 => rotor j g ε (z 0)) := by
  intro z n
  let A := disc j g ε
  let B := row (M := size ε) ε (raw ε A.h A.r)
  have hb (i) : Per (B i) := by
    intro x k
    funext
    simp only [B, row, phase_per i x k, Pi.smul_apply, raw, A, Drum.h, Drum.r, disc_per _ _ _ _ x k]
  change skew (spatial B) _ = skew (spatial B) _
  funext i k
  simp only [skew, spatial, cons_step, hb _ _ _]

lemma echo_per (i) : Per (echo j g ε i) := by
  intro x n
  simp only [echo, rotor_per j g ε x n, phase_per _ x n]

def tick (i : Polar) (_ : Phase) : Audio :=
  fun a => if i = a then 1 else 0

/-- Principal symbol of `echo`. -/
def recoil (p : Phase) (i : Polar) : Audio :=
  (-(disc j g ε).h p) • tick i p

lemma echo_respond (i : Slot (size ε)) (x : X 4) :
    conj (phase i x) • echo j g ε i x =
      (disc j g ε).respond ε (notes ε tick) i x := by
  rw [echo, Drum.respond, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  funext a
  simp only [Drum.ratio, show (disc j g ε).drive ε = rotor j g ε from rfl,
    Pi.smul_apply, smul_eq_mul, notes, tick]
  split <;> ring

end

namespace Bill
section
variable [Run] {p : ℝ} {ε : ℋ ℝ} {g : ℋ Met} (h : Bill p ε g) (j : Chunk)
include h

lemma recoil_spatial : Spatial ε (recoil j g ε) := by
  refine ⟨?_, fun z => ?_, ?_⟩
  · evt []
    intro v x k
    funext i
    simp only [recoil, Drum.h, disc_per j g ε v x k]
    rfl
  · have hf := ((h.guide j).ideal.2 z).fst.neg
    refine (breeze_zero _ _).mpr (Sym.pi fun i => ?_)
    unfold recoil tick
    exact Fresh.smul hf (Fresh.fixed _)
  · evt [(h.guide j).hush, h.wl.pos] with hh he
    intro l hl z
    rw [box_iff, not_le] at hl
    have hn : ε * size ε < ‖ε • lat l‖ + 1 := by
      rw [norm_smul, Real.norm_of_nonneg he.le, norm_lat]
      linarith only [mul_lt_mul_of_pos_left hl he]
    funext i
    simp [recoil, Drum.h, hh _ hn]

omit h in
lemma tick_f (i : ℋ Polar) (z) : Air z 1 (tick i) := by
  obtain ⟨k, hk⟩ := Ev.exists_const i
  unfold tick
  exact (Fresh.fixed (fun a => if k = a then (1:ℂ) else 0)).congr
    (hk.mono fun ht => .of_forall fun _ => by rw [ht])

lemma echo_approx :
    Voiced N (echo j g ε - row ε (recoil j g ε)) (-p) := by
  have u := h.recoil_spatial j
  refine voiced_of h.wl.mag.1 ?_ ?_
  · evt [(row_voice u.per u.calm ε (M := size ε)).per] with hp
    intro i x k
    simp only [Pi.sub_apply, echo_per j g ε i x k, hp i x k]
  · intro i z
    have G := h.guide j
    refine Air.repl ((G.series tick_f i z).first G.tempo) ?_
    evt []
    funext x
    rw [Pi.sub_apply, Pi.sub_apply, smul_sub, echo_respond, row, smul_smul]
    simp [phase, conj_wave, wave_neg_mul, notes, recoil, Drum.v0, Drum.H]

variable {s : Studio} {m : Mode} {e : ℝ} {r : Screen s ε p m e Column}

lemma feedback_leads (hm : m ≠ .sup) {f : ℋ (s.Fields Audio)}
    {q : ℋ (Stage → Column → Audio)} (hf : Leads r f q) :
    Leads r (fun t i k => feedback j g ε (f t i k))
      (fun z l => (-(disc j g ε).h (z.1, z.2.tail)) • q z l) := by
  simp only [feedback_cast]
  refine ((h.recoil_spatial j).leads_approx hm hf _ (h.echo_approx j)).congr (Ev.all rfl) ?_
  evt []
  funext z l a
  simp [Finset.sum_apply, recoil, tick, Complex.real_smul, mul_comm]

end
end Bill

/-! ### The evolution derivative -/

section
variable [Trial] (j : Chunk) (g : Met) (ε : ℝ)

/-- On listening this corresponds to the scaled evolution derivative. -/
def impulse (f : X 4 → Audio) :=
  ii ε • pd 0 f - feedback j g ε f

lemma impulse_exact (hg : Continuous (rotor j g ε))
    {f : X 4 → Audio} (hf : CPer f) (hpd : CPer (pd 0 f)) (hd : Differentiable ℝ f)
    (hb : CPer (feedback j g ε f))
    (hc : Continuous (listen (size ε) (impulse j g ε f)))
    (hs : listen (size ε) f (launch j) = 0)
    {t} (ht : |t| ≤ 2.8) :
    travel j g ε (impulse j g ε f) t = ii ε • listen (size ε) f t := by
  refine march_unique hg hc (launch j) (ii ε • listen (size ε) f)
    (by simp [hs]) ht ?_
  intro t _
  have he : listen (size ε) (feedback j g ε f) =
      force j g ε (listen _ f) := listen_chorus _ hb
  rw [impulse, map_sub, he, scale_listen _ hpd, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply]
  rw [← actC_apply, map_smul, actC_apply, ← force, add_sub_cancel]
  exact (listen_pd _ hf hpd hd t).const_smul _

end

namespace Bill
section
variable [Run] {p : ℝ} {ε : ℋ ℝ} {g : ℋ Met} (h : Bill p ε g) (j : Chunk)
  {s : Studio} {m : Mode} (hm : m ≠ .sup) {e : ℝ}
  {r : Screen s ε p m e Column} {f : ℋ (s.Fields Audio)}
  {q : ℋ (Stage → Column → Audio)}
include h hm

lemma impulse_leads (hf : Leads r f q) :
    Leads r (fun t i k => impulse j g ε (f t i k))
      (fun z l => (z.2 0 + (disc j g ε).h (z.1, z.2.tail)) • q z l) := by
  apply ((leads_iipd hf 0).sub (h.feedback_leads j hm hf)).congr (Ev.all rfl)
  evt []
  simp only [neg_smul, sub_neg_eq_add, add_smul]

/-- On an impulse of input with zero launch (after listening), we can replace
travel by listen times spiral when calculating `post`. -/
lemma impulse_cost (hf : Leads r f q)
    (hs : Ev (∀ t i k, listen (size ε) (f t i k) (launch j) = 0)) :
    PriceT N p p m (e-p) (fun t i k => post j g ε (impulse j g ε (f t i k))) := by
  have ha := h.cast_price j hm (h.ear hm hf.price)
  have hb := h.impulse_leads j hm hf
  have hc := h.ear hm hb.price
  have hd := h.post_cost j hm hb.price
  have hsol : Ev (∀ t i k τ, |τ| ≤ 2.8 →
      travel j g ε (impulse j g ε (f t i k)) τ = ii ε • listen (size ε) (f t i k) τ) := by
    have hp := hf.price.pd s.few s.few' 0
    evt [(h.powered j).uc 0, hf.price.tone.cper, hp.tone.cper, price_diff hf.price,
      (h.feedback_leads j hm hf).price.tone.cper, hc.to_cont, hs] with hg h₁ h₂ h₃ h₄ hc hs
    exact fun t i k _ =>
      impulse_exact _ _ _ hg.continuous (h₁ ..) (h₂ ..) (h₃ t i k) (h₄ ..) (hc ..) (hs ..)
  have he := priceTwist ha (spiral_mag h.wl).1
  rw [neg_add_eq_sub] at he
  refine he.congr ?_
  evt [ha.tone.cper, hd.tone.cper, hsol, h.mute j 1 (by decide), margin_large 1]
    with ha hd hsol hr hz
  funext t i k x
  rw [← per_cell (ha t i k).2 x, ← per_cell (hd t i k).2 x]
  simp only [post, castRow_run, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hm : margin 1 x ≠ 1
  · rw [← part_nil, part, per_cell (tile_per _) x, ← part, hr x hm,
      smul_zero, smul_zero, smul_zero]
  rw [hsol _ _ _ _ ((hz _ (not_not.mp hm)).time.trans (by norm_num)), smul_smul]
  rfl

/-- Same gain/lower cost holds whenever we match an impulse at principal level. -/
lemma post_leads {u : ℋ (s.Fields Audio)} (hf : Leads r f q)
    (hs : Ev (∀ t i k, listen (size ε) (f t i k) (launch j) = 0))
    (hu : Leads r u (fun z l => (z.2 0 + (disc j g ε).h (z.1, z.2.tail)) • q z l)) :
    PriceT N p p m (e-p) (fun t i k => post j g ε (u t i k)) := by
  have hd := hu.sub (h.impulse_leads j hm hf)
  simp only [sub_self] at hd
  refine ((h.post_cost j hm (Leads.at_zero.mp hd)).add (h.impulse_cost j hm hf hs)).congr ?_
  evt []
  funext t i k
  change post j g ε (u t i k - _) + post j g ε _ = _
  simp [post]

end
end Bill

/-! ### Local left action -/

/-- Draw then mask; corresponding to view of an operator output. -/
def draft [Trial] (g : Met) (ε : ℝ) (f : Stereo) :=
  frameIn 1 (draw g ε f)

/-- Shell operator with symbol W. Its impulse matches `forward` on `draft`,
at principal level. -/
def cajole [Trial] (j : Chunk) (g : Met) (ε : ℝ) :=
  matrixOp ε (fun z l => amp (slips j g z l))

namespace Bill
variable [Run] {p : ℝ} {ε : ℋ ℝ} {g : ℋ Met} (h : Bill p ε g) (j : Chunk)
include h

omit h in
lemma cajole_zero :
    Ev (∀ f, CPer (cajole j g ε f) → listen (size ε) (cajole j g ε f) (launch j) = 0) := by
  evt [hub_region] with ht
  intro f hf
  refine listen_slice_zero hf ((launch_abs _).trans (by norm_num))
    (fun z hz he => matrixOp_zero _ (fun ζ a => ?_) _)
  have ha : address j (z, ζ) = 0 := by
    by_contra hn
    have hm := (address_mem hn).1
    simp only [torCell_eq hz] at hm
    exact launch_not (ht _ (paper_hub _ (subset_tsupport _ hm))) (paper_over hm) he
  simp [(script_zero g ha).2.2.2]

lemma via_formula :
    Ev (∀ z l, (∑ k : Column,
        promote (margin 1 z.1 • color g z (unit l)) k.1 k.2 • amp (via j g z k))
      = (z.2 0 + (disc j g ε).h (z.1, z.2.tail)) • amp (slips j g z l)) := by
  apply Ev.forall_iff.mpr
  intro z
  by_cases hz : Ev (address j z ≠ 0)
  swap
  · evt [Ev.not_iff.mpr hz] with hz
    obtain ⟨-, -, hv, hs⟩ := script_zero g (not_not.mp hz)
    simp [hv, hs]
  evt [address_region j hz, zone_region 1, zone_region 4, via_left h.climate j hz ε]
    with hr h₁ h₄ hx
  have h₁ : margin 1 z.1 = 1 := h₁ _ hr
  have h₄ : margin 4 z.1 = 1 := h₄ _ hr
  intro l
  simp only [color, inkFreq_eq, h₁, h₄, one_smul]
  funext i
  have hb (b) : promote b = Tay.cx b := rfl
  simp only [Finset.sum_apply, hb, Tay.cx, amp_eq, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
    ← Complex.ofReal_mul]
  refine Eq.trans ?_ (congrArg Complex.ofReal (hx l i))
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [Complex.ofReal_mul, mul_comm]; rfl

variable {s : Studio} {m : Mode} {e : ℝ}

lemma localRL (hm : m ≠ .sup)
    {f : ℋ (s.Fields CX)} (hf : PriceT N 0 p m e f) :
    PriceT N p p m e (fun t i k => half j g ε (draft g ε (f t i k))) := by
  obtain ⟨r, hr⟩ := leads_basic h.wl hf
  have hd : Leads r (fun t i k => draft g ε (f t i k))
      (fun z l => promote (margin 1 z.1 • color g z (unit l))) := by
    simp only [map_smul]
    exact leads_mul_real (ribbon_margin 1) (leads_draw hr h.climate)
  have hc : Leads r (fun t i k => cajole j g ε (f t i k))
      (fun z l => amp (slips j g z l)) :=
    matrixOp_basic (slip_film h.climate j) hr
  -- Forward leads at the symbol of the impulse on cajole, so
  -- post gains p, exactly cancelling the inverse spiral in half.
  rw [← add_sub_cancel p e]
  refine h.half_from j ?_ (h.post_leads j hm hc ?_ ?_)
  · rw [add_sub_cancel]
    exact (h.jump_cost j hd.price).band_mono (le_max_left ..) (min_le_left ..)
  · evt [cajole_zero (ε := ε) (g := g) j, hc.price.tone.cper] with hz h
    exact fun _ _ _ => hz _ (h ..)
  · exact (matrixOp_leads (forward_film h.climate j) hd).congr (Ev.all rfl)
      ((h.via_formula j).mono fun he => funext fun z => funext (he z))

end Bill

/-! ### Continuity -/

section
variable {A : Type} [TopologicalSpace A]

lemma matrixOp_cv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {b : A → Stage → Column → E} {f : A → Stereo}
    (hb : ∀ l, Continuous (fun t : A × Stage => b t.1 t.2 l))
    (hf : Continuous (Function.uncurry f)) (ε : ℝ) :
    Continuous (Function.uncurry fun a => matrixOp ε (b a) (f a)) := by
  change Continuous (fun t : A × X 4 => matrixOp ε (b t.1) (f t.1) t.2)
  simp only [matrixOp_eq, op_apply, plane]
  refine continuous_finsetSum _ (fun l _ => continuous_finsetSum _ (fun k _ => ?_))
  have hc : Continuous (Function.uncurry fun a => entry l (f a)) :=
    (entryC l).continuous.comp hf
  have he (a) := note_eq k (f := entry l (f a)) (hc.comp (continuous_const.prodMk continuous_id))
  simp only [he]
  exact (((continuous_wave_right _).comp continuous_snd).mul
    ((continuous_param_fc hc k).comp continuous_fst)).smul
    ((hb l).comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))

open Function

lemma generator_cv {M : ℕ} {D : A → Drum}
    (hd : Continuous (uncurry D)) (ε : ℝ) :
    Continuous (uncurry fun a => (D a).drive (M := M) ε) := by
  have hb (i : Slot M) (l : Polar) :
      Continuous (fun t : A × X 4 =>
        row ε (raw ε (D t.1).h (D t.1).r) i t.2 l) := by
    have h := hd.comp (show Continuous (fun t : A × X 4 => (t.1, t.2, η ε i)) by fun_prop)
    simp only [row, Pi.smul_apply, raw]
    refine ((phase_cper i).1.comp continuous_snd).mul (Continuous.add ?_ ?_)
    · split
      · exact continuous_const.mul (Complex.continuous_ofReal.comp h.fst)
      · exact continuous_const
    · exact Complex.continuous_ofReal.comp
        ((continuous_apply _).comp ((continuous_apply _).comp h.snd))
  have ht (i k : Slot M) :
      Continuous (fun t : A × ℝ =>
        spatial (row ε (raw ε (D t.1).h (D t.1).r)) t.2 i k) := by
    refine continuous_param_fc ?_ _
    have h := (hb i k.2).comp (show Continuous (fun s : (A × ℝ) × X 3 =>
      (s.1.1, X.cons s.1.2 s.2)) by fun_prop)
    exact h
  exact continuous_pi fun i => continuous_pi fun l =>
    ((ht i l).sub (ht l i).star).div_const _

end

lemma forward_per [Trial] (j g ε f) : Per (forward j g ε f) := by
  intro x n
  simp only [forward, matrixOp_eq, op_apply, via, address, torCell_per x n,
    plane, per_wave _ x n]

section
open Function
variable [Run] {A : ℋ Type} [∀ [Cur], TopologicalSpace A] [∀ [Cur], Nonempty A]
  {p : ℝ} {ε : ℋ ℝ} (he : WaveLen ε p)
  {g : ℋ (A → Met)} (hg : ∀ a : ℋ A, Climate (g a)) (hc : JMet g)
include he hg hc

lemma spool_cv (j) :
    Ev (Continuous (fun t : A × Phase =>
      spool j (g t.1) ε (torCell t.2.1, t.2.2))) := by
  have hd : JDeck (fun a => deck j (g a)) := by
    refine ⟨hc, hc, hc.plateau_family hg j radius_good.pos radius_good.bd,
      fun _ => Ev.all fun _ _ _ => ?_, fun _ => Ev.all fun _ _ _ => ?_⟩ <;>
      exact joint_const_param contDiffAt_const
  have hr : Pack (fun a => spool j (g a) ε) :=
    hd.reel (fun a => play (hg a) j) he.soft
  have hs : Ev (∀ a, Beam.Path.Room (spool j (g a) ε)) :=
    Ev.forall_dep.mpr fun a => (press he (hg a) j).room
  evt [hr 0, hs] with h hs
  refine cell_joint ?_ (fun a => (hs a).zero)
  exact continuous_iff_continuousAt.mpr fun t => (h t.1 t.2 trivial).continuousAt

lemma half_cv (j) {f : ℋ (A → Stereo)} (hf : Ev (Continuous (uncurry f))) :
    Ev (Continuous (uncurry fun a => half j (g a) ε (f a))) := by
  evt [hf, script_continuous hg hc j, spool_cv he hg hc j] with hf hc hs
  have h₁ : Continuous (uncurry fun a => jump j (g a) ε (f a)) :=
    matrixOp_cv (fun l => promote.continuous.comp ((continuous_apply l).comp hc.1)) hf _
  have h₂ : Continuous (uncurry fun a => forward j (g a) ε (f a)) :=
    matrixOp_cv (fun l => amp.continuous.comp ((continuous_apply l).comp hc.2)) hf _
  have h₃ : Continuous (uncurry fun a => recording j (g a) ε (f a)) :=
    listen_continuous _ h₂ (fun _ => forward_per _ _ _ _)
  have hr : Continuous (uncurry fun a => rotor j (g a) ε) :=
    generator_cv (D := fun a => disc j (g a) ε) (hs.fst.prodMk hs.snd.fst) _
  have hp : Continuous (uncurry fun a => playing j (g a) ε (f a)) :=
    march_continuous hr h₃ _
  have hd (i : Slot (size ε)) :
      Continuous (fun t : A × X 4 => departure j (g t.1) ε i t.2) := by
    change Continuous (fun t : A × X 4 => phase i (torCell t.2) •
      (spool j (g t.1) ε).b (torCell t.2, η ε i) i.2)
    simp only [per_cell (phase_per i)]
    have hv := ((continuous_apply i.2).comp hs.snd.snd).comp
      (show Continuous (fun t : A × X 4 => (t.1, t.2, η ε i)) by fun_prop)
    exact ((phase_cper i).1.comp continuous_snd).smul hv
  have hu := hp.comp (show Continuous (fun t : A × X 4 => (t.1, t.2 0)) by fun_prop)
  have hv := continuous_finsetSum Finset.univ fun i _ =>
    ((continuous_apply i).comp hu).smul (hd i)
  simp only [half_eq, castRow_run]
  exact h₁.add ((continuous_const (y := (ii ε)⁻¹)).smul hv)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix
