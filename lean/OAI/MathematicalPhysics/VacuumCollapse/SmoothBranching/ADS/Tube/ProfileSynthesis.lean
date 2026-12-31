module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.ProfileFog
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.ProfileStation

/-!
# Modulated waves

See ADS `atube`, “Phases, profiles and changes of coordinates”.

A hard mode is carried on joint support. Its modulation `swirl`
by the corresponding charge therefore only needs the phase in ray
charts, with an integer number of turns to ensure single-valuedness.
Here we establish

* family and derivative rules,
* bounds for a single modulation and for the whole synthesis,
* consequences for the physical-field estimates in the continuation
  theorem (`Broadcast`, `Table.bounds`),
* bookkeeping for the `Table` estimates,
* estimates for the input profiles (the `opening`).

See `Modes` for the notions of tone (scaled moment plus phase kick),
support, reality and little range.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Size.Extensions
open scoped Toll.Tactic DecArith FilterAll

open Ultra CEFE
open scoped Matrix ContDiff FastInstances FastInstances.Normed Fleet

open Filter Topology

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [Setup]

/-! ## Families -/

/-- Continuous phase corrections. -/
structure Chorus (c : Par → Chord) : Prop where
  clear (p : Par) : ClearChord (c p)
  cts (s : Bool) : Cts (fun p => c p s)

lemma Chorus.zero : Chorus 0 :=
  ⟨fun _ => ClearChord.zero, fun _ => Cts.fixed contDiff_const⟩

lemma Family.waveScale {f : Par → Fld E} (hf : Family f) (a : ℝ) : Family (a • f) :=
  hf.lin (a • ContinuousLinearMap.id ℝ E)

section
variable [UIdx]

lemma Rack.moment_family (R : Rack) (k : Charge) :
    Family (vary (moment k)) := by
  simp only [moment, Fintype.sum_bool]
  exact ((R.optic_family true).waveScale (beat true k)).add
    ((R.optic_family false).waveScale (beat false k))

lemma Rack.kick_family (R : Rack) {c : Par → Chord} (hc : Chorus c) (k : Charge) :
    Family (fun p => vary (kick (c p) k) p) := by
  simp only [kick, Fintype.sum_bool]
  have h (s : Bool) := (R.collar_family s (f := fun p => c p s)
    (fun p => (hc.clear p).deck _) (fun p z _ => hc.cts s p z)).parts.waveScale (winding s (k s))
  exact (h true).add (h false)

lemma Rack.tone_family (R : Rack) {c : Par → Chord} (hc : Chorus c) (k : Charge) :
    Family (fun p => vary (tone (c p) k) p) :=
  ((R.moment_family k).waveScale (w^2)⁻¹).add (R.kick_family hc k)

variable [Load]

lemma Loaded.moment_fine (L : Loaded) (k : Charge) : Fine (moment k) :=
  Fine.sum (fun s _ => (L.optic_fine s).smul _)

lemma Loaded.kick_fine (L : Loaded) {c : Chord} (hc : ClearChord c) (k : Charge) :
    Fine (kick c k) :=
  Fine.sum (fun s _ => (L.collar_fine s (hc.deck s)
    (fun _ _ => (hc.cd s).contDiffAt)).parts.smul _)

lemma Loaded.tone_fine (L : Loaded) {c : Chord} (hc : ClearChord c) (k : Charge) :
    Fine (tone c k) :=
  ((L.moment_fine k).smul _).add (L.kick_fine hc k)

end

section

variable [UIdx]

private def turn (c : Chord) (s : Bool) (m : ℤ) (z : V 4) : ℝ :=
  m * (z 1 + c s z)

omit [Setup] [UIdx] in
private lemma turnPer {c : Chord} (hc : ClearChord c) (s : Bool) (m : ℤ) :
    RayPer (unitC ∘ turn c s m) := by
  intro z j
  simp only [Function.comp_apply, turn, Pi.add_apply, hc.deck s z j, deckPhase, unitC]
  rw [show (m:ℝ) * (z 1 + 2 * Real.pi * j + c s z) =
    m * (z 1 + c s z) + ↑(j*m)*(2*Real.pi) by push_cast; ring]
  generalize j*m = i
  simp

/- Extend an individual unit factor through `viaCollar`, for family regularity. -/

private def tuft [Load] (c : Chord) (s : Bool) (m : ℤ) : Fld (CX ℝ) :=
  if m = 0 then fun _ => unitC 0
  else viaCollar s (unitC ∘ turn c s m)

private lemma tuftFine [Load] (L : Loaded) {c : Chord} (hc : ClearChord c) (s : Bool) (m : ℤ) :
    Fine (tuft c s m) := by
  unfold tuft
  split
  · exact Fine.const _
  · exact L.collar_fine s (turnPer hc s m) (fun _ _ =>
      (cd_unitC.comp (contDiff_const.mul ((contDiff_apply ℝ ℝ _).add (hc.cd s)))).contDiffAt)

private lemma tuftFamily (R : Rack) {c : Par → Chord} (hc : Chorus c) (s : Bool) (m : ℤ) :
    Family (fun p => vary (tuft (c p) s m) p) := by
  unfold vary tuft
  split
  · exact .fixed (Fine.const _)
  · exact R.collar_family s (fun p => turnPer (hc.clear p) s m) fun p z _ =>
      (tendsCAt_fixed.mul ((Cts.fixed (contDiff_apply ℝ ℝ _) p z).add (hc.cts s p z))).post
        cd_unitC.contDiffAt

private lemma weave [Load] (L : Loaded) {c : Chord} (hc : ClearChord c) {k : Charge}
    {f : Fld (CX E)} (hs : Carried k f) :
    swirl c k f = fun x =>
      scaleC (tuft c true (winding true (k true)) x)
        (scaleC (tuft c false (winding false (k false)) x) (f x)) := by
  funext x
  by_cases hx : x ∈ joint k
  case neg =>
    rw [swirl, hs x hx, (spinC_lin _).map_zero, (linearRight scaleC_bi _).map_zero,
      (linearRight scaleC_bi _).map_zero]
  have T (s : Bool) :
      tuft c s (winding s (k s)) x = unitC (turn c s (winding s (k s)) (back s x)) := by
    unfold tuft
    split
    · rename_i h; simp [turn, h]
    · rename_i h
      have t := L.closure_tube collar_half (hx s (fun he => h (by rw [he, map_zero])))
      have hr := onRay_back (tube_mono collar_inner.le t)
      have ha : ‖transverse (back s x)‖ < _ := (hr.inTube L collar_inner.le).mp t
      exact hr.collar_eq L ha.le (turnPer hc s _)
  rw [T, T, swirl, angle, Fintype.sum_bool]
  exact spinC_add _ _ _

variable [FiniteDimensional ℝ E]

lemma Loaded.swirl_fine [Load] (L : Loaded) {c : Chord} (hc : ClearChord c) {k : Charge}
    {f : Fld (CX E)} (hs : Carried k f) (hf : Fine f) :
    Fine (swirl c k f) := by
  rw [weave L hc hs]
  exact Fine.bi scaleC_bi (tuftFine L hc ..) (Fine.bi scaleC_bi (tuftFine L hc ..) hf)

lemma Rack.swirl_family (R : Rack) {c : Par → Chord} (hc : Chorus c) {k : Charge}
    {f : Par → Fld (CX E)} (hs : ∀ p, vary (Carried k (f p)) p) (hf : Family f) :
    Family (fun p => vary (swirl (c p) k (f p)) p) := by
  unfold vary
  rw [funext fun p => letI := data p; weave (R.loaded p) (hc.clear p) (hs p)]
  exact Family.bi scaleC_bi (tuftFamily R hc ..) (Family.bi scaleC_bi (tuftFamily R hc ..) hf)

lemma Rack.perform_family (R : Rack) {c : Par → Chord} (hc : Chorus c)
    {a : Par → Hard E} (ha : ∀ k, Family (fun p => a p k))
    (hs : ∀ k p, vary (Carried k (a p k)) p)
    (hr : ∀ p, Function.support (a p) ⊆ ↑roll) :
    Family (fun p => vary (perform (c p) (a p)) p) := by
  have eq : (fun p => vary (perform (c p) (a p)) p) =
      ∑ k ∈ roll, fun p => Prod.fst ∘ vary (swirl (c p) k (a p k)) p := by
    funext p
    rw [Finset.sum_apply]
    let := data p
    exact perform_finset (c p) (hr p)
  rw [eq]
  exact Family.sum fun k _ => (R.swirl_family hc (hs k) (ha k)).map linFst

end

/-! ## Derivative -/

section
open SmoothBranching.Extensions
variable [UIdx] [Load]

/-- Derivative of a charged mode, before modulation. -/
def twist (c : Chord) (k : Charge) (i : Fin 4) (f : Fld (CX E)) : Fld (CX E) :=
  fun x => pd i f x + tone c k x i • rotC (f x)

lemma twist_zero (c : Chord) (k : Charge) (i : Fin 4) :
    twist (E := E) c k i 0 = 0 :=
  funext fun _ => by rw [twist, pd_zero, Pi.zero_apply, rotC_lin.map_zero, smul_zero, add_zero]

lemma Carried.twists {k : Charge} {f : Fld (CX E)} (hs : Carried k f) (c : Chord) (i : Fin 4) :
    Carried k (twist c k i f) :=
  fun x hx => by rw [twist, hs.pd i x hx, hs x hx, rotC_lin.map_zero, smul_zero, add_zero]

private def cin (c : Chord) (s : Bool) (m : ℤ) (x : V 4) : V 4 :=
  (m : ℝ) • (optic s x + parts (viaCollar s (c s)) x)

private lemma cinT (c : Chord) (k : Charge) (x : V 4) :
    tone c k x = ∑ s, cin c s (winding s (k s)) x := by
  simp only [tone, moment, kick, cin, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
    Finset.smul_sum, smul_smul, beat_norm, smul_add, Finset.sum_add_distrib]

/- Through one chart we can lift the phase locally. -/

private lemma eventTurn (L : Loaded) {c : Chord} (hc : ClearChord c)
    {x : V 4} {s : Bool} {m : ℤ} (h : m ≠ 0 → x ∈ tube s (0.9*r)) :
    ∃ f : Fld ℝ, DifferentiableAt ℝ f x ∧
      (∀ i, pd i f x = cin c s m x i) ∧
      (∀ᶠ y in 𝓝 x, unitC (f y) = unitC (turn c s m (back s y))) := by
  by_cases hm : m = 0
  · subst m
    exact ⟨0, differentiableAt_const _, fun i => by rw [pd_zero]; simp [cin],
      Eventually.of_forall fun _ => by simp [turn]⟩
  have hr := onRay_back (tube_mono collar_inner.le (h hm))
  let g := liftRay s (back s x)
  let f := viaCollar s (c s)
  have dg : DifferentiableAt ℝ g x := (hr.lift_cd L).differentiableAt (by simp)
  have dg' : DifferentiableAt ℝ (fun y => g y 1) x :=
    differentiableAt_pi.mp dg 1
  have df : DifferentiableAt ℝ f x :=
    (L.collar_fine _ (hc.deck s) fun _ _ => (hc.cd s).contDiffAt).diff _
  refine ⟨(m:ℝ) • ((fun y => g y 1) + f), ((dg'.add df).const_smul _), fun i => ?_, ?_⟩
  · have hz : ‖transverse (back s x)‖ < _ := (hr.inTube L collar_inner.le).mp (h hm)
    rw [pd_const_smul, pd_add dg' df, pd_apply dg, cin, optic, hr.across_eq L hz.le,
      ← hr.jac_lift L]
    rfl
  filter_upwards [hr.lift_on L, (L.open_tube s collar_inner.le).eventually_mem (h hm)]
    with y (h' : OnRay s y (g y)) hy
  have hz : ‖transverse (g y)‖ < _ := (h'.inTube L collar_inner.le).mp hy
  have eq : f y = _ := h'.collar_eq L hz.le (hc.deck s)
  obtain ⟨j, hj⟩ := h'.backDeck L
  rw [Pi.smul_apply, Pi.add_apply, eq, hj]
  exact (turnPer hc s m _ _).symm

omit [Setup] [UIdx] [Load] in
lemma unitC_add (a b : ℝ) :
    unitC (a+b) = scaleC (unitC a) (unitC b) := by
  simp [unitC, scaleC, biC, Real.sin_add, Real.cos_add, add_comm]

private lemma eventAngle (L : Loaded) {c : Chord} (hc : ClearChord c)
    {k : Charge} {x : V 4} (hx : x ∈ joint k) :
    ∃ f : Fld ℝ, DifferentiableAt ℝ f x ∧
      (∀ i, pd i f x = tone c k x i) ∧
      ∀ᶠ y in 𝓝 x, unitC (f y) = unitC (angle c k y) := by
  have h (s : Bool) := eventTurn L hc (m := winding s (k s)) fun hm =>
    L.closure_tube collar_half (hx s fun hz => hm (by rw [hz, map_zero]))
  obtain ⟨f, hf, df, ef⟩ := h true
  obtain ⟨g, hg, dg, eg⟩ := h false
  refine ⟨f+g, hf.add hg, fun i => ?_, ?_⟩
  · rw [pd_add hf hg, df, dg, cinT, Fintype.sum_bool]; rfl
  filter_upwards [ef, eg] with _ ef eg
  rw [Pi.add_apply, unitC_add, ef, eg, angle, Fintype.sum_bool, unitC_add]
  rfl

variable [FiniteDimensional ℝ E]

lemma Loaded.swirl_pd (L : Loaded) {c : Chord} (hc : ClearChord c)
    {k : Charge} {f : Fld (CX E)} (hs : Carried k f) (hf : Fine f) (i : Fin 4) :
    pd i (swirl c k f) = swirl c k (twist c k i f) := by
  funext x
  by_cases hx : x ∈ joint k
  case neg => rw [(hs.swirl c).pd i x hx, ((hs.twists c i).swirl c) x hx]
  obtain ⟨g, hg, dg, eg⟩ := eventAngle L hc hx
  have he : swirl c k f =ᶠ[𝓝 x] fun y => spinC (g y) (f y) := by
    filter_upwards [eg] with y ey
    rw [spinC, ey]
    rfl
  rw [he.pd_eq, pd_spinC hg (hf.diff _), dg, spinC, eg.self_of_nhds]
  rfl

end

/-! ## Charge bounds -/

lemma Size.crest {v : ℝ} {c : Hy E} (hc : Size v c) (p : ℝ) :
    Spot slab p v (fun _ => c) :=
  Spot.const hc

lemma moment_spot [Pick] [Ready] {k : Hy Charge} (hk : Ev (Band k)) :
    Spot slab q₀ 0 (moment k) := by
  simp only [moment, Fintype.sum_bool]
  toll [(beat_cost hk false).crest q₀, (beat_cost hk true).crest q₀, optic_spot true, optic_spot false]

lemma moment_pd_spot [Pick] [Ready] {k : Hy Charge} (hk : Ev (Band k)) (i : Fin 4) :
    Spot slab q₀ 0 (pd i (moment k)) := by
  have opt (s : Bool) : Spot slab q₀ 0 (pd i (optic s)) :=
    season_to_spot (n := 18) (filter_all _ => ((¡loaded).optic_fine s).pd i)
      fun _ hx => (optic_season s hx).pd i
  suffices h : Spot slab q₀ 0
      (beat true k • pd i (optic true) + beat false k • pd i (optic false)) by
    apply h.congr
    filter_upwards [loaded] with _ L
    funext x
    rw [moment, Fintype.sum_bool,
      pd_add (((L.optic_fine true).smul _).diff _) (((L.optic_fine false).smul _).diff _),
      pd_const_smul, pd_const_smul]
    rfl
  toll [(beat_cost hk false).crest q₀, (beat_cost hk true).crest q₀, opt true, opt false]

variable [Pick]

lemma Tune.tone_spot [Ready] {c : Hy Chord} (hc : Tune c)
    {k : Hy Charge} (hk : Ev (Band k)) :
    Spot slab q (-2) (tone c k) := by
  have h := (moment_spot hk).rate (show q₀ ≤ q by unfold q₀ q; darith)
  unfold tone
  toll [h, hc.kickSpot k hk, n2_cost.crest q]

/-! ## Estimates for one mode -/

section
variable [FiniteDimensional ℝ E] [Ready] {c : Hy Chord}
  {k : Hy Charge} {f : HF (CX E)} {v : ℝ} {S : Zone}

lemma Tune.twist_spot (hc : Tune c) (hk : Ev (Band k))
    (h : Ev (S ⊆ slab)) (hf : Spot S 1 v f) (i : Fin 4) :
    Spot S 1 (v-2) (twist c k i f) := by
  unfold twist
  toll [((hc.tone_spot hk).shrink h).rate (show q ≤ 1 by unfold q; darith), hf, hf.pd i]

lemma Tune.swirl_fine (hc : Tune c) (hs : Ev (Carried k f)) (hf : Ev (Fine f)) :
    Ev (Fine (swirl c k f)) :=
  filter_all _ => (¡loaded).swirl_fine ¡hc.clear ¡hs ¡hf

lemma Tune.swirl_pd (hc : Tune c) (hs : Ev (Carried k f)) (hf : Ev (Fine f)) (i : Fin 4) :
    Ev (pd i (swirl c k f) = swirl c k (twist c k i f)) :=
  filter_all _ => (¡loaded).swirl_pd ¡hc.clear ¡hs ¡hf i

lemma Tune.swirl_on (hc : Tune c) (hk : Ev (Band k))
    (h : Ev (S ⊆ slab)) (hs : Ev (Carried k f)) (hf : Spot S 1 v f) :
    Spot S 2 v (swirl c k f) := by
  refine ⟨hc.swirl_fine hs hf.fine, fun l x hx => ?_⟩
  induction l using List.reverseRecOn generalizing f v with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, mul_zero, sub_zero]
    exact (hf.val hx).spin _
  | append_singleton l i ih =>
    simpa only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one,
      mul_add, mul_one, sub_add_eq_sub_sub, sub_right_comm] using
      (ih (filter_all _ => (¡hs).twists c i) (hc.twist_spot hk h hf i)).congr
        (show Ev (pds l (swirl c k (twist c k i f)) x =
            pds (l ++ [i]) (swirl c k f) x) from
          filter_all _ => by rw [← ¡(hc.swirl_pd hs hf.fine i), pds_append]; rfl)

lemma Tune.swirl_spot (hc : Tune c) (hk : Ev (Band k))
    (hs : Ev (Carried k f)) (hf : Spot slab 1 v f) :
    Spot slab 2 v (swirl c k f) :=
  hc.swirl_on hk (.of_forall (fun hx => hx)) hs hf

variable {a : Hy (Hard E)}

lemma Fair.perform_spot (ha : Fair a) (hc : Tune c) (h : Ev (S ⊆ slab))
    (hf : ∀ k : Hy Charge, Ev (Band k) → Spot S 1 v (a k)) :
    Spot S 2 v (perform c a) := by
  apply (Spot.hsum roll_cost _).congr ((ha.little.perform c).mono fun e => e.symm)
  intro k hk
  have hb : Ev (Band k) := hk.mono fun hi => mem_roll.mp hi
  exact (hc.swirl_on hb h (ha.carried k) (hf k hb)).map linFst

lemma Envelope.hard_spot {g : HF E} (ha : Envelope v g a) (hc : Tune c) :
    Spot slab 2 v (perform c a) :=
  ha.toFair.perform_spot hc (.of_forall (fun hx => hx)) (fun k _ => ha.hard k)

lemma Envelope.spot {g : HF E} (ha : Envelope v g a) (hc : Tune c) :
    Spot slab 2 v (g + perform c a) :=
  (ha.soft.rate (by darith)).add (ha.hard_spot hc)

end

/-! ## Algebra of synthesis -/

open Function

section
omit [Setup] [Pick] [NormedSpace ℝ E]

lemma support_cell_subset {a : Hard E} (x : V 4) :
    support (fun k => a k x) ⊆ support a :=
  fun _ h e => h (congrFun e x)

end

lemma Fair.harmonic {a : Hy (Hard E)} (ha : Fair a) :
    Ev (∀ x, Harmonic (fun k => a k x)) :=
  filter_all _ => fun x => ⟨roll.finite_toSet.subset
    ((support_cell_subset x).trans ¡ha.little.subset_roll),
    fun k => (¡ha.legal).reality k x⟩

lemma Fair.embed_perform {a : Hy (Hard E)} (ha : Fair a) (c : Hy Chord) :
    Ev (embedC ∘ perform c a = ∑ k ∈ roll, swirl c k (a k)) := by
  filter_upwards [ha.harmonic, ha.little.subset_roll] with _ hr hs
  funext x
  rw [comp_apply, perform_sing, (hr x).embed_sing, Finset.sum_apply]
  refine finsum_eq_sum_of_support_subset _ (fun k h => hs fun e => h ?_)
  simp only [e, Pi.zero_apply, (spinC_lin _).map_zero]

lemma LittleRange.perform_map {a : Hy (Hard E)} (ha : LittleRange a)
    {L : E → F} (hl : IsLinearMap ℝ L) (c : Hy Chord) :
    Ev (perform c (fun k => mapC L ∘ a k) = L ∘ perform c a) :=
  filter_all _ => funext fun x => sing_map (angleHom c x) hl
    (roll.finite_toSet.subset ((support_cell_subset x).trans ¡ha.subset_roll))
lemma LittleRange.perform_add {a a' : Hy (Hard E)} (ha : LittleRange a)
    (ha' : LittleRange a') (c : Hy Chord) :
    Ev (perform c (a+a') = perform c a + perform c a') :=
  filter_all _ => funext fun x => sing_add (angleHom c x)
    (roll.finite_toSet.subset ((support_cell_subset x).trans ¡ha.subset_roll))
    (roll.finite_toSet.subset ((support_cell_subset x).trans ¡ha'.subset_roll))

section
variable {a : Hy (Hard E)} [FiniteDimensional ℝ E] [Ready]

lemma Fair.perform_fine (ha : Fair a) {c : Hy Chord} (hc : Ev (ClearChord c)) :
    Ev (Fine (perform c a)) := by
  filter_upwards [ha.little.perform c, ha.legal, loaded, hc] with _ he h L hc
  rw [he]
  refine Fine.sum fun k _ => ?_
  exact (L.swirl_fine hc (h.carried k) (h.fine k)).map (L := Prod.fst) linFst

lemma Fair.perform_pd (ha : Fair a) {c : Hy Chord} (hc : Ev (ClearChord c)) (i : Fin 4) :
    Ev (pd i (perform c a) = perform c (fun k => twist c k i (a k))) := by
  have h : LittleRange (fun k => twist c k i (a k)) :=
    ha.little.post fun _ e => filter_all _ => by rw [¡e]; exact twist_zero ..
  filter_upwards [ha.little.perform c, h.perform c, ha.legal, loaded, hc]
    with _ he he' g L hc
  rw [he, he']
  have hf (k : Charge) := L.swirl_fine hc (g.carried k) (g.fine k)
  funext x
  rw [pd_sum, Finset.sum_apply]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← L.swirl_pd hc (g.carried k) (g.fine k)]
    exact pd_fst ((hf k).diff x)
  · exact fun k _ => ((hf k).diff x).fst

end

/-! ## Slotwise estimates for the table -/

variable [Ready]

lemma Fog.fringe {p v c t d : ℝ} {j : ℕ} {f : HF E} (hf : Fog p j v c f)
    (hp : q₀ ≤ p) (hd : p ≤ d)
    (ht : t ≤ v-d*j) (hc : t ≤ c) :
    Spot {x ∈ slab | Away d x} d t f := by
  obtain ⟨_, _, _, h, h', h'', rfl⟩ := hf.casesSum
  refine (((h.spot_away hp hd).add (h'.spot_away hp hd)).mono ht).add ?_
  exact ((h''.rate hd).mono hc).shrink (.of_forall (fun hx => hx.1))

variable {p v c u : ℝ} {j : ℕ}

/-- Transmitted bounds. The field splits into a Fog summand and a
rate-2 contribution negligible away from the core. -/
def Broadcast (p : ℝ) (j : ℕ) (v c u : ℝ) (f : HF E) : Prop :=
  ∃ g : HF E, Fog p j v c g ∧ Spot slab 2 u (f-g) ∧
    ∀ d < 1, Ghost (Spot {x ∈ slab | Away d x} 2) (f-g)

namespace Broadcast

variable {t : ℝ} {f : HF E}

lemma spot (hf : Broadcast p j v c u f) (hp : q₀ ≤ p) (hp' : p ≤ 1)
    (ht : t ≤ v-j) (hc : t ≤ c) (hu : t ≤ u) :
    Spot slab 2 t f := by
  obtain ⟨_, h, hi, _⟩ := hf
  simpa only [sub_add_cancel] using
    (hi.mono hu).add ((h.spot hp hp' ht hc).rate (by darith))

protected lemma pd (hf : Broadcast p j v c u f) (hp : q₀ ≤ p) (hp' : p ≤ 1)
    (ht : t+1 ≤ v-j) (hc : t+1 ≤ c) (hu : t+2 ≤ u) (i : Fin 4) :
    Spot slab 2 t (pd i f) := by
  obtain ⟨g, h, hi, _⟩ := hf
  have h' := (h.spot hp hp' ht hc).pd i
  have b := (hi.mono hu).pd i
  rw [add_sub_cancel_right] at h' b
  refine (b.add (h'.rate (by darith))).congr ?_
  filter_upwards [hi.fine, h.fine] with _ r s
  funext x; rw [Pi.add_apply, ← pd_add (r.diff _) (s.diff _), sub_add_cancel]

lemma fringe (hf : Broadcast p j v c u f) {d : ℝ} (hp : q₀ ≤ p) (hd : p ≤ d) (hd' : d < 1)
    (ht : t ≤ v-d*j) (hc : t ≤ c) :
    Spot {x ∈ slab | Away d x} d t f := by
  obtain ⟨_, h, _, b⟩ := hf
  simpa only [sub_add_cancel] using
    ((b d hd').rate d t).add (h.fringe hp hd ht hc)

end Broadcast

/-- A hard array priced in Specks on every active sheet. -/
def Chime (p v : ℝ) (a : Hy (Hard E)) : Prop :=
  ∀ (s : Bool) (k : Hy Charge), Ev (k s ≠ 0) → Speck p s v (a k)

section
variable {a : Hy (Hard E)}

lemma Chime.spot (ha : Chime p v a) (hp : q₀ ≤ p) (hp' : p ≤ 1)
    (hm : Ev (a 0 = 0)) (k : Hy Charge) :
    Spot slab 1 v (a k) := by
  by_cases hk : Ev (k = 0)
  · exact Spot.zero.congr (filter_all _ => by rw [¡hk, ¡hm])
  obtain ⟨s, hs⟩ := ev_active_sheet (ev_not.mpr hk)
  exact (ha s k hs).spot hp hp'

lemma Chime.fringe (ha : Chime p v a) (hp : q₀ ≤ p) (hp' : p ≤ 1)
    (hm : Ev (a 0 = 0)) {d : ℝ} (hd : d < 1) (k : Hy Charge) :
    Ghost (Spot {x ∈ slab | Away d x} 1) (a k) := by
  by_cases hk : Ev (k = 0)
  · exact fun _ => Spot.zero.congr (filter_all _ => by rw [¡hk, ¡hm])
  obtain ⟨s, hs⟩ := ev_active_sheet (ev_not.mpr hk)
  exact (ha s k hs).away hp hp' hd

lemma Fair.broadcast [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {χ : Hy Chord} {f y : HF E} {L : E → F} (hl : IsLinearMap ℝ L)
    (ha : Fair a) (ht : Tune χ)
    (hy : Ghost (Spot slab 2) (y-(f+perform χ a)))
    (hp : q₀ ≤ p) (hp' : p ≤ 1)
    (hf : Fog p j v c (L ∘ f))
    (hh : Chime p u (fun k => mapC L ∘ a k)) :
    Broadcast p j v c u (L ∘ y) := by
  let m : Hy (Hard F) := fun k => mapC L ∘ a k
  have hm : Fair m := ha.map hl
  have e : Ev (L ∘ (y-(f+perform χ a)) + perform χ m = L ∘ y - L ∘ f) := by
    filter_upwards [ha.little.perform_map hl χ] with _ h
    unfold m; rw [h]
    funext x; simp only [Pi.add_apply, Pi.sub_apply, comp_apply, hl.map_sub, hl.map_add]
    abel
  refine ⟨_, hf, ?_, fun d hd v => ?_⟩
  · refine (((hy u).map hl).add ?_).congr e
    exact hm.perform_spot ht (.of_forall (fun hx => hx)) fun k _ =>
      hh.spot hp hp' hm.mean k
  refine ((((hy v).map hl).shrink ?_).add ?_).congr e
  · exact .of_forall (fun hx => hx.1)
  · exact hm.perform_spot ht (.of_forall (fun hx => hx.1)) fun k _ =>
      hh.fringe hp hp' hm.mean hd k v

end

omit [Pick] [Ready] in
lemma Spot.ofSlots {d : ℝ} {s : Zone} {y : HF Split}
    (hi : Spot s p d (Split.I ∘ y)) (hu : Spot s p d (Split.U ∘ y))
    (hb : Spot s p d (Split.b ∘ y)) (ha : Spot s p d (Split.a ∘ y)) :
    Spot s p d y := by
  change Spot s p d (fun x => ((y x).I, (y x).U, (y x).b, (y x).a))
  toll [hi, hu, hb, ha]

omit [Setup] [Pick] [Ready] in
lemma pd_wave_linear [FiniteDimensional ℝ E] {f : Fld E} {L : E → F}
    (hl : IsLinearMap ℝ L) (hf : Fine f) (i : Fin 4) :
    pd i (L ∘ f) = L ∘ pd i f :=
  funext fun x => by
    change pd i (hl.tubeCL ∘ f) x = _
    rw [pd_comp hl.tubeCL.differentiableAt (hf.diff x), hl.tubeCL.fderiv]
    rfl

namespace Broadcast

section
omit [Setup] [Pick] [Ready]
lemma q0 : q₀ ≤ q := by unfold q₀ q; darith
lemma q1 : q ≤ 1 := by unfold q; darith

private lemma mI : IsLinearMap ℝ Split.I := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
private lemma mU : IsLinearMap ℝ Split.U := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
private lemma mB : IsLinearMap ℝ Split.b := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
private lemma mA : IsLinearMap ℝ Split.a := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

end

variable {y : HF Split}

abbrev Slow (f : HF E) : Prop :=
  Broadcast q 0 2 1.95 2 f

lemma first {L : Split → E} (hl : IsLinearMap ℝ L)
    (h : Slow (L ∘ y)) (hy : Ev (Fine y)) (i : Fin 4) :
    Spot slab 2 0 (L ∘ pd i y) :=
  (h.pd q0 q1 (by rw [Nat.cast_zero]; darith) (by darith) (by darith) i).congr
    (filter_all _ => pd_wave_linear hl ¡hy i)

lemma better {L : Split → E} (hl : IsLinearMap ℝ L)
    (h : Slow (L ∘ y)) (hy : Ev (Fine y)) (i : Fin 4) :
    Spot {x ∈ slab | Away 0.8 x} 0.8 1 (L ∘ pd i y) := by
  have hu := (h.fringe (d := 0.8) (t := 1.9) q0 (by unfold q; darith) (by darith)
    (by rw [Nat.cast_zero]; darith) (by darith)).pd i
  exact (hu.mono (by darith)).congr (filter_all _ => pd_wave_linear hl ¡hy i)

lemma bounds
    (hi : Slow (Split.I ∘ y))
    (hu : Slow (Split.U ∘ y))
    (hb : Broadcast q 1 2 1.95 2 (Split.b ∘ y))
    (ha : Broadcast q 1 2 1.95 0 (Split.a ∘ y)) :
    ThroughBounds y := by
  have i := hi.spot (t := 1.9) q0 q1 (by rw [Nat.cast_zero]; darith) (by darith) (by darith)
  have u := hu.spot (t := 1.9) q0 q1 (by rw [Nat.cast_zero]; darith) (by darith) (by darith)
  have b := hb.spot (t := 1) q0 q1 (by rw [Nat.cast_one]; darith) (by darith) (by darith)
  have h : Spot slab 2 0 y :=
    .ofSlots (i.mono (by darith)) (u.mono (by darith)) (b.mono (by darith))
      (ha.spot q0 q1 (by rw [Nat.cast_one]; darith) (by darith) le_rfl)
  constructor
  · exact h.smooth
  · exact fun x hx => ⟨i.val hx, u.val hx, b.val hx⟩
  · exact fun x j hx => ⟨(hi.first mI h.fine j).val hx, (hu.first mU h.fine j).val hx⟩
  · have a := ha.fringe (d := 0.8) (t := 1) q0 (by unfold q; darith) (by darith)
      (by rw [Nat.cast_one]; darith) (by darith)
    exact fun x j hx => ⟨a.val hx, (hi.better mI h.fine j).val hx,
      (hu.better mU h.fine j).val hx⟩
  · have e : q ≤ 0.001 := by unfold q; darith
    have e' : (0.001:ℝ) < 1 := by darith
    have g : Spot {x ∈ slab | Away 0.001 x} 0.001 1.9 y :=
      .ofSlots
        (hi.fringe q0 e e' (by rw [Nat.cast_zero]; darith) (by darith))
        (hu.fringe q0 e e' (by rw [Nat.cast_zero]; darith) (by darith))
        (hb.fringe q0 e e' (by rw [Nat.cast_one]; darith) (by darith))
        (ha.fringe q0 e e' (by rw [Nat.cast_one]; darith) (by darith))
    exact g.est

end Broadcast

open Broadcast

lemma Table.bounds {χ : Hy Chord} {f y : HF Split} {a : Hy (Hard Split)}
    (ha : Table 2 1.95 0 f a) (ht : Tune χ) (hy : Ghost (Spot slab 2) (y-(f+perform χ a))) :
    ThroughBounds y :=
  Broadcast.bounds
    (ha.toFair.broadcast mI ht hy q0 q1 ha.soft.iFog ha.hardI)
    (ha.toFair.broadcast mU ht hy q0 q1 ha.soft.uFog ha.hardU)
    (ha.toFair.broadcast mB ht hy q0 q1 ha.soft.bFog ha.hardB)
    (ha.toFair.broadcast mA ht hy q0 q1 ha.soft.aFog ha.hardA)

/-! ## Table bookkeeping -/

section

omit [Setup] [Pick] [Ready]

/-- Zip two pairs. -/
def zipC (x : CX E) (y : CX F) : CX (E × F) :=
  ((x.1, y.1), (x.2, y.2))

lemma zipC_lin : IsLinearMap ℝ (uncurry (zipC (E := E) (F := F))) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma zipC_sum (x : CX E) (y : CX F) :
    zipC x y = mapC (fun e => (e, 0)) x + mapC (fun f => (0, f)) y := by
  simp [zipC, mapC]

end

namespace Chime

variable {a a' : Hy (Hard E)}

omit [Ready] in
lemma zero : Chime q v (E := E) 0 :=
  fun _ _ _ => Speck.zero

omit [Ready] in
lemma congr (ha : Chime q v a) (h : Ev (a=a')) :
    Chime q v a' :=
  fun s k hk => (ha s k hk).congr (filter_all _ => congrFun ¡h k)

lemma mono (ha : Chime q v a) (h : u ≤ v) : Chime q u a :=
  fun s k hk => (ha s k hk).mono h

lemma add (ha : Chime q v a) (ha' : Chime q v a') :
    Chime q v (a+a') :=
  fun s k hk => (ha s k hk).add (ha' s k hk)

lemma neg (ha : Chime q v a) : Chime q v (-a) :=
  fun s k hk => (ha s k hk).neg

lemma sub (ha : Chime q v a) (ha' : Chime q v a') :
    Chime q v (a-a') := by
  simp only [sub_eq_add_neg]; exact ha.add ha'.neg

variable [FiniteDimensional ℝ E]

lemma map {L : E → F} (hl : IsLinearMap ℝ L) (ha : Chime q v a) :
    Chime q v (fun k x => mapC L (a k x)) :=
  fun s k hk => (ha s k hk).map (mapC_lin hl)

lemma pair [FiniteDimensional ℝ F] {d : Hy (Hard F)} (ha : Chime q v a)
    (hd : Chime q v d) :
    Chime q v (fun k x => zipC (a k x) (d k x)) := by
  intro s k hk
  refine Speck.map zipC_lin (f := fun x => (a k x, d k x)) ?_
  toll [ha s k hk, hd s k hk]

lemma scale {z : Hy ℝ} (ha : Chime q v a) (hz : Size u z) :
    Chime q (v+u) (z • a) := by
  intro s k hk
  change Speck q s (v+u) (fun x => z • a k x)
  toll [q0, ha s k hk, hz.crest q]

end Chime

namespace Table
open scoped RealArith
variable {f f' : HF Split} {a a' : Hy (Hard Split)}

section
omit [Ready]

lemma chimeI (ha : Table v c u f a) :
    Chime q v (fun k x => mapC Split.I (a k x)) :=
  ha.hardI

lemma chimeU (ha : Table v c u f a) :
    Chime q v (fun k x => mapC Split.U (a k x)) :=
  ha.hardU

lemma chimeB (ha : Table v c u f a) :
    Chime q v (fun k x => mapC Split.b (a k x)) :=
  ha.hardB

lemma chimeA (ha : Table v c u f a) :
    Chime q u (fun k x => mapC Split.a (a k x)) :=
  ha.hardA

lemma zero : Table v c u 0 0 :=
  ⟨.zero, .zero, Chime.zero, Chime.zero, Chime.zero, Chime.zero⟩

end

lemma add (ha : Table v c u f a) (ha' : Table v c u f' a') :
    Table v c u (f+f') (a+a') :=
  ⟨ha.toFair.add ha'.toFair, ha.soft.add ha'.soft,
    ha.chimeI.add ha'.chimeI, ha.chimeU.add ha'.chimeU,
    ha.chimeB.add ha'.chimeB, ha.chimeA.add ha'.chimeA⟩

lemma neg (ha : Table v c u f a) : Table v c u (-f) (-a) :=
  ⟨ha.toFair.neg, ha.soft.neg, ha.chimeI.neg, ha.chimeU.neg, ha.chimeB.neg, ha.chimeA.neg⟩

lemma sub (ha : Table v c u f a) (ha' : Table v c u f' a') :
    Table v c u (f-f') (a-a') := by
  simp only [sub_eq_add_neg]
  exact ha.add ha'.neg

lemma mono (ha : Table v c u f a) {v' c' u' : ℝ} (hv : v' ≤ v) (hc : c' ≤ c) (hu : u' ≤ u) :
    Table v' c' u' f a :=
  ⟨ha.toFair, ha.soft.mono hv hc,
    ha.chimeI.mono hv, ha.chimeU.mono hv, ha.chimeB.mono hv, ha.chimeA.mono hu⟩

lemma chime (ha : Table v c u f a) {t : ℝ} (hv : t ≤ v) (hu : t ≤ u) :
    Chime q t a :=
  (ha.chimeI.mono hv).pair ((ha.chimeU.mono hv).pair
    ((ha.chimeB.mono hv).pair (ha.chimeA.mono hu)))

lemma envelope (ha : Table v c u f a) {t : ℝ}
    (hv : t ≤ v-1) (hc : t ≤ c) (hu : t ≤ u) :
    Envelope t f a :=
  ⟨ha.toFair, (ha.soft.all (q₀_pos.le.trans q0)).spot q0 q1
      (by rwa [Nat.cast_one]) hc,
    (ha.chime (by rarith [hv]) hu).spot q0 q1 ha.toFair.mean⟩

end Table

omit [Ready] in
lemma Fair.smul {a : Hy (Hard E)} (ha : Fair a) (z : Hy ℝ) :
    Fair (z • a) := by
  constructor
  · filter_upwards [ha.legal] with _ h
    refine ⟨⟨?_, ?_⟩, fun k => (h.fine k).smul _, fun k x hx => ?_⟩
    · rw [Pi.smul_apply, h.mean, smul_zero]
    · intro k x; simp only [Pi.smul_apply, h.reality, conjC_lin.map_smul]
    · rw [Pi.smul_apply, Pi.smul_apply, h.carried k x hx, smul_zero]
  · exact ha.little.post fun _ e => filter_all _ => by rw [Pi.smul_apply, ¡e, smul_zero]

lemma Table.scale {t : ℝ} {f : HF Split} {a : Hy (Hard Split)} {z : Hy ℝ}
    (ha : Table v c u f a) (hz : Size t z) :
    Table (v+t) (c+t) (u+t) (z • f) (z • a) :=
  ⟨ha.toFair.smul z, ha.soft.scale q0 hz, ha.chimeI.scale hz,
    ha.chimeU.scale hz, ha.chimeB.scale hz, ha.chimeA.scale hz⟩

omit [Ready] in
lemma FogVector.table_congr {f f' : HF Split} (hf : FogVector p v c f) (e : Ev (f=f')) :
    FogVector p v c f' :=
  ⟨hf.iFog.congr (e.mono (congrArg _)), hf.uFog.congr (e.mono (congrArg _)),
    hf.bFog.congr (e.mono (congrArg _)), hf.aFog.congr (e.mono (congrArg _))⟩

omit [Ready] in
lemma Table.congr {f f' : HF Split} {a a' : Hy (Hard Split)}
    (ha : Table v c u f a) (e : Ev (f=f')) (e' : Ev (a=a')) :
    Table v c u f' a' := by
  refine ⟨ha.toFair.congr e', ha.soft.table_congr e, fun s k h => (ha.hardI s k h).congr ?_,
    fun s k h => (ha.hardU s k h).congr ?_, fun s k h => (ha.hardB s k h).congr ?_,
    fun s k h => (ha.hardA s k h).congr ?_⟩
  all_goals exact filter_all _ => by rw [¡e']

omit [Ready] in
lemma Chime.fair {a : Hy (Hard E)} (ha : Chime p v a)
    (hb : Ev (HardBasic a)) (hl : LittleRange a)
    (hf : ∀ k : Hy Charge, Ev (Fine (a k))) :
    Fair a := by
  refine Fair.intro hl (hb.mono fun h => h.mean) (fun k => hb.mono fun h => h.reality k) hf
    (fun k => ?_)
  have h (s : Bool) : Ev (k s ≠ 0 → InTube s (a k)) :=
    ev_imp.mpr fun h => (ha s k h).supp
  exact filter_all _ => carried_iff.mpr (Bool.forall_bool.mpr ⟨¡(h false), ¡(h true)⟩)

/-! ## Initial synthesis -/

lemma calm_profile : FogVector q 2 1.99 calm := by
  have h := given.calmEst.spot
  exact ⟨(h.map mI).fog, (h.map mU).fog, (h.map mB).fog, (h.map mA).fog⟩

lemma haze_profile (s : Bool) : FogVector q 2 1.99 (haze s) :=
  ⟨(given.hazeI s).fog, (given.hazeU s).fog, (given.hazeB s).fog, (given.hazeA s).fog⟩

lemma base_profile : FogVector q 2 1.99 base := by
  simp only [base, Fintype.sum_bool]
  exact calm_profile.add ((haze_profile true).add (haze_profile false))

lemma tones_fair : Fair tones := by
  have hI : Chime q 2 (fun k => mapC Split.I ∘ tones k) := given.toneI
  have hU : Chime q 2 (fun k => mapC Split.U ∘ tones k) := given.toneU
  have hB : Chime q 2 (fun k => mapC Split.b ∘ tones k) := given.toneB
  have hA : Chime q 0 (fun k => mapC Split.a ∘ tones k) := given.toneA
  have h : (0:ℝ) ≤ 2 := by darith
  have g : Chime q 0 tones := (hI.mono h).pair ((hU.mono h).pair ((hB.mono h).pair hA))
  exact g.fair given.basic given.little fun k => filter_all _ => (¡loaded).tonesFine k

lemma initial_table : Table 2 1.99 0 base tones :=
  ⟨tones_fair, base_profile, given.toneI, given.toneU, given.toneB, given.toneA⟩

lemma opening_spot : Spot slab 2 0 opening := by
  have h : Envelope 0 base tones := initial_table.envelope (by darith) (by darith) le_rfl
  simp only [opening, add_assoc]
  exact (spotRef.rate (by unfold q₀; darith)).add (h.spot Tune.zero)

omit [Pick] in
/-- Synthesis for a family, given mode regularity, the family of
corrections and the support conditions at each parameter. -/
lemma perform_family [FiniteDimensional ℝ E]
    {χ : Hy (Par → Chord)} {a : Hy (Par → Hard E)} (hc : Ev (Chorus χ))
    (hf : Ev (∀ k, Family (fun p => a p k))) (ha : ∀ [Pick], Fair (a param)) :
    Ev (Family (fun p => vary (perform (χ p) (a p)) p)) := by
  have hs : Ev (∀ p, vary (Legal (a p)) p) := all_pick (ha.legal)
  have hr : Ev (∀ p, support (a p) ⊆ ↑roll) := all_pick (ha.little.subset_roll)
  filter_upwards [rack, hc, hf, hs, hr] with _ R hc hf hs hr
  refine R.perform_family hc hf (fun k p => ?_) hr
  let := data p
  exact (hs p).carried k

omit [Pick] [Ready] in
lemma Rack.base_family [UIdx] (R : Rack) : Family (vary base) := by
  simp only [base, Fintype.sum_bool]
  exact R.calmFamily.add ((R.hazeFamily true).add (R.hazeFamily false))

omit [Pick] in
lemma opening_family : Ev (Family (vary opening)) := by
  have h : Ev (Family (vary (perform 0 tones))) :=
    perform_family (a := vary tones) (χ := 0) (.of_forall Chorus.zero)
      (rack.mono fun R k => R.tonesFamily k) tones_fair
  exact filter_all _ => ((¡rack).refFamily.add (¡rack).base_family).add ¡h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
