module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Band
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PhaseKit
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Banner.BanderChart
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Band.Problem.Principal


open OAI.Analysis AsymptoticField SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.Vertical.Band

open PressureFeedback AsymptoticField Set PolarPhase MovingDomain NonlinearStack
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-! ## Rule for phase sections -/

variable [Scale] [par : Params] [Separated par]

/-- Differentiation on phase sections, via the local lifts of the banner. -/
public lemma section_rule {w : Wind KP} {b : Banner KP 5}
    (h : w.Rigged b) (bOK : b.OK)
    {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] {f : Pt KP → E} (hf : RegularOn f w.sky)
    (per : ∀ p ∈ w.sky, ∀ i, f (p + (0, 0, Pi.single i 1)) = f p)
    (θ) {t x} (ht : t ∈ w.c.dom) (hx : x ∈ w.W) :
    RegularAt (w.sect θ f t) x ∧ ∀ v, dirDerivWithin univ v (w.sect θ f t) x =
      dirDerivWithin univ (0, v, b.tiltDir x v) f (t, x, w.phase x + θ) := by
  have o := h.space.symm ▸ bOK.open_W
  have r := hf.holdLeft ht
  have e x (hx : x ∈ w.W) a i : f (t, x, a + Pi.single i 1) = f (t, x, a) := by
    simpa using per (t, x, a) ⟨ht, hx, trivial⟩ i
  unfold Wind.sect
  rw [h.phase]
  refine ⟨(bOK.reg_slice o h.space.subset e r θ).regAt (o.mem_nhds hx), fun v => ?_⟩
  exact (bOK.dirDerivWithin_slice o h.space.subset e r hx θ v).trans
    ((hf.regAt (h.sky_open.mem_nhds ⟨ht, hx, trivial⟩)).dirDerivWithin_right _)

namespace Problem

open Principal Wrapper
open scoped Principal.Fast

variable (r : Problem)

/-! ## The full derivatives -/

/-- True section derivative (conjugated back through the carrier). -/
def trueD : Vec r.R.Op := r.dx + r.d.D

variable {ξ t : 𝓡} {x : AsymptoticVector3} {p : Pt KP}

lemma dir (x j) : (0, asymptoticUnitVec j, r.b.tiltDir x (asymptoticUnitVec j)) =
    ((0, asymptoticUnitVec j, 0) : Pt KP) + ∑ i, r.b.grad i x j • (0, 0, axis i) := by
  rw [Banner.tiltDir_asymptoticUnitVec]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum, axis, Pi.single_apply, -Finset.univ_eq_empty]

lemma amp_D (hξ : ξ ∈ r.I) (hp : p ∈ r.w.sky) (a j) :
    r.amp (r.trueD j a) ξ p =
      cI * (↑(ξ * asymptoticUnitVec 2 j) * r.amp a ξ p) +
        dirDerivWithin univ (0, asymptoticUnitVec j, r.b.tiltDir p.2.1 (asymptoticUnitVec j))
          (r.amp a ξ) p := by
  have hi i : 1 ≤ r.R.lev i := by rw [r.level]; omega
  have carrier : r.amp (r.d.ζ j) ξ p = (↑(ξ * asymptoticUnitVec 2 j) : 𝓒) := r.amp_ζ _ hξ _ hp j
  have frequency i :
      r.amp (r.d.k i j) ξ p = (↑(r.d.ℓ (r.R.lev i) * r.b.grad i p.2.1 j) : 𝓒) := by
    rw [r.level, r.ℓ]
    exact r.amp_k _ _ hξ _ hp j
  rw [r.amp_eq hξ hp, dir]
  simp only [trueD, Pi.add_apply, LinearMap.add_apply, Chart.D_apply,
    Finset.filter_true_of_mem (fun i _ => hi i), dirDerivWithin, map_add, map_smul, map_mul, map_sum]
  simp only [← r.amp_eq, dx, r.angular, r.amp_spatial hξ hp, carrier, frequency,
    smul_eq_mul, dirDerivWithin, map_mul]
  rw [add_left_comm, add_right_inj, add_right_inj]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def]
  have ne := r.ready.length_ne ⟨hi i, (r.R.lt i).trans_eq r.ready.end_eq⟩
  rw [mul_assoc]
  exact inv_mul_cancel_left₀ ne _

/-- Complex carrier section. -/
def chord (a : r.R.A) (ξ : 𝓡) (θ) (t : 𝓡) (x : AsymptoticVector3) :=
  AsymptoticField.wave (ξ * x 2) * r.w.sect θ (r.amp a ξ) t x

/-- `trueD` corresponds to differentiation on these sections. -/
lemma chord_jet (hξ : ξ ∈ r.I) (ht : t ∈ r.w.c.dom) (hx : x ∈ r.w.W) (a θ) :
    RegularAt (r.chord a ξ θ t) x ∧
    ∀ j, dirDerivWithin univ (asymptoticUnitVec j)
      (r.chord a ξ θ t) x = r.chord (r.trueD j a) ξ θ t x := by
  obtain ⟨hr, s⟩ := section_rule r.rig r.fits.ok (r.reg a hξ)
    ((r.isAmp a).cycle _ hξ) θ ht hx
  have l : RegularAt (fun x => ξ * x 2) x := (RegularAt.const ξ).mul (RegularAt.id.apply _)
  refine ⟨l.wave.mul hr, fun j => ?_⟩
  unfold chord
  rw [l.wave.cdr.dirDerivWithin_mul hr.cdr, l.cdr.dirDerivWithin_wave, s,
    (RegularAt.id.apply _).cdr.dirDerivWithin_const_mul,
      RegularAt.id.cdr.dirDerivWithin_apply, dirDerivWithin_id_univ]
  unfold Wind.sect
  rw [r.amp_D hξ (p := (t, x, _)) ⟨ht, hx, trivial⟩,
    show asymptoticUnitVec j 2 =
      asymptoticUnitVec 2 j from by simp [asymptoticUnitVec, Pi.single_apply, eq_comm],
    mul_add, mul_assoc (cI * _), mul_left_comm (cI * _), mul_assoc]

lemma comm (i j a) : r.trueD i (r.trueD j a) = r.trueD j (r.trueD i a) := by
  apply r.amp_ext
  rintro ξ hξ ⟨t, x, α⟩ ⟨ht, hx, -⟩
  let θ := α - r.w.phase x
  have e i j : dirDerivWithin univ (asymptoticUnitVec i)
    (dirDerivWithin univ (asymptoticUnitVec j) (r.chord a ξ θ t)) x =
      r.chord (r.trueD i (r.trueD j a)) ξ θ t x := by
    rw [← (r.chord_jet hξ ht hx _ _).2]
    have o : IsOpen r.w.W := r.rig.space.symm ▸ r.fits.ok.open_W
    exact dirDerivWithin_congr_open o hx (fun y hy => (r.chord_jet hξ ht hy a θ).2 j) _
  have m := (r.chord_jet hξ ht hx a θ).1.dirDerivWithin_comm
    (asymptoticUnitVec i) (asymptoticUnitVec j)
  rw [e, e] at m
  simpa only [Wind.sect, θ, add_sub_cancel] using mul_left_cancel₀ (wave_ne_zero _) m

/-! ## Repair -/

/-- Apply the principal homotopy to both fields,
then restore using the **true** derivative. -/
def repair : Module.End 𝓒 r.Pair :=
  (r.d.blow r.trueD).prodMap (r.d.draw r.trueD)

/-- Transport by an operator that commutes with vertical derivatives
and has local estimates on an entire angle fiber. -/
lemma Control.transport {r : Problem} {a A} (ha : r.Control a A) (L : r.R.A → r.R.A)
    (hc : Function.Commute r.z L) {M : ℝ} (nn : 0 ≤ M)
    (h : ∀ ⦃y b B⦄, r.R.At y b B → r.R.At y (L b) (M * B)) :
    r.Control (L a) (M * A) where
  silent y hy θ := by
    have b : r.R.At y a 0 := fun _ => by rw [ha.silent y hy, norm_zero]
    exact norm_le_zero_iff.mp ((h b θ).trans (mul_zero _).le)
  sharp n := (ha.sharp n).op L hc nn fun b =>
    Realm.norm_le (by positivity) fun y => h (fun _ => Realm.eval_norm_le ..)

/-- The derivative discrepancy on the homotopy costs
at most E⁻²¹, provided we can use the cheap bandwidth. -/
lemma repair_entry {a A} (ha : r.Control a A) (i j) :
    r.Control (r.trueD i (r.d.H j a) - r.d.main i (r.d.H j a))
      ((r.d.E ^ 21)⁻¹ * A) := by
  -- Repair uses H at cost E²/ν; the purely angular
  -- discrepancy on H is already tiny.
  have hom := ha.transport _ (r.ready.commute r.preserves j)
    (by trop []) fun _ _ _ b => r.ready.each b j
  let diff b := r.d.D i (r.d.H j b) - r.d.main i (r.d.H j b)
  have delta : r.Control (diff a) ((r.d.E ^ 21)⁻¹ * A) := by
    refine ha.transport diff (fun b => ?_) (by trop []) fun _ _ _ b => ?_
    · unfold diff
      rw [map_sub, r.preserves.full, r.preserves.main, r.ready.commute r.preserves]
    · rw [inv_mul_eq_div]; exact r.ready.delta_H b i j
  rw [trueD, Pi.add_apply, LinearMap.add_apply, add_sub_assoc]
  change r.Control (_ + diff a) _
  constructor
  · intro y hy θ
    rw [map_add, r.silent_dx hom.silent i y hy, delta.silent y hy, zero_add]
  · intro n
    refine (((hom.sharp (n + 1)).dx i).mono ?_).add (delta.sharp n)
    have w : r.W * pr 363 = r.d.ν := by
      rw [W, width, pr, ← Real.exp_add, sub_add_cancel]
    trop [w, (ha.sharp 0).nn]

variable {A : ℝ}

/-- Estimate on fields, in terms of the forcing. -/
lemma repair_bound {x} (hx : r.Fields x) (h : r.Ball A (r.T x)) :
    r.Ball (r.d.E * A) (r.repair x).1 ∧
      r.Ball (r.d.E * A) (r.repair x).2 ∧
      r.Ball (r.d.E⁻¹ * A) (r.T (r.repair x - x)) := by
  obtain ⟨a, b⟩ := r.backward hx h
  let C := (r.d.E ^ 21)⁻¹ * (r.d.E * A)
  have err : r.Ball C (r.repair x - x).1 ∧ r.Ball C (r.repair x - x).2 := by
    constructor <;> intro i <;>
      simp only [repair, LinearMap.prodMap_apply, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
    · nth_rw 2 [← r.ready.blow_sol hx.sol]
      rw [Chart.blow_apply, Chart.blow_apply, ← Finset.sum_sub_distrib]
      refine r.control_sum fun j => ?_
      rw [sub_sub_sub_comm]
      exact (r.repair_entry (a i) j j).sub (r.repair_entry (a j) j i)
    · nth_rw 2 [← r.ready.draw_grad hx.grad]
      rw [Chart.draw_apply, Chart.draw_apply, ← Finset.sum_sub_distrib]
      exact r.control_sum fun j => r.repair_entry (b j) i j
  have le : C ≤ r.d.E * A := by unfold C; trop [h.nn]
  exact ⟨by simpa using (err.1.mono le).add a, by simpa using (err.2.mono le).add b,
    (r.forward err.1 err.2).mono (by unfold C; trop [h.nn])⟩

/-- True equation, true div-curl constraints. -/
lemma solve {f} (hf : r.Ball A f) :
    ∃ a b, r.Ball (r.d.E * A) a ∧ r.Ball (r.d.E * A) b ∧
      Principal.div r.trueD a = 0 ∧ ClosedFor r.trueD b ∧ r.T (a, b) = f := by
  let err := r.T.comp r.repair - r.T
  have small {x} (hx : r.Fields x) (h : r.Ball A (r.T x)) :
      r.Ball A (err x) ∧ ‖err x‖ ≤ r.d.E⁻¹ * ‖r.T x‖ := by
    rw [show err x = r.T (r.repair x - x) by rw [map_sub]; rfl]
    exact ⟨(r.repair_bound hx h).2.2.mono (by trop [h.nn]),
      (r.repair_bound hx h.improve).2.2.norm⟩
  obtain ⟨x, hx, h, eq⟩ := r.correct (S := r.Ball A)
    (fun _ hg => r.true_total hg.silent) (fun _ _ => Ball.sub)
    (r.closed_ball A) @small hf
  obtain ⟨a, b, _⟩ := r.repair_bound hx h
  exact ⟨_, _, a, b, r.d.div_blow _ r.comm _, r.d.closed_draw _ r.comm _, eq⟩

/-! ## Recovery on real carrier sections -/

/-- The family of vector amplitudes, ready for `play`. -/
def voice (a : Vec r.R.A) : Packet :=
  fun ξ p i => r.amp (a i) ξ p

/-- Action of `play` on one component, at a label. -/
def ear (ξ : 𝓡) (x : AsymptoticVector3) : 𝓒 →L[𝓡] 𝓡 :=
  cre.comp (ContinuousLinearMap.mul _ _ (AsymptoticField.wave (ξ * x 2)))

lemma dirDerivWithin_play (hξ : ξ ∈ r.I) (ht : t ∈ r.w.c.dom) (hx : x ∈ r.w.W) (a θ i j) :
    dirDerivWithin univ (asymptoticUnitVec i) (r.w.sect θ (play (r.voice a) ξ) t) x j =
      ear ξ x (r.amp (r.trueD i (a j)) ξ (t, x, r.w.phase x + θ)) := by
  have rc k := (r.chord_jet hξ ht hx (a k) θ).1
  change dirDerivWithin univ _ (fun x k => cre (r.chord (a k) ξ θ t x)) x j = _
  rw [CDR.dirDerivWithin_pi (fun k => ((rc k).clm cre).cdr)]
  beta_reduce
  rw [(rc j).cdr.dirDerivWithin_clm, (r.chord_jet hξ ht hx _ _).2]
  rfl

lemma solenoidal {a} (ha : Principal.div r.trueD a = 0)
    (hξ : ξ ∈ r.I) (ht : t ∈ r.w.c.dom) (hx : x ∈ r.w.W) (θ) :
    cdiv univ (r.w.sect θ (play (r.voice a) ξ) t) x = 0 := by
  have hp : (t, x, r.w.phase x + θ) ∈ r.w.sky := ⟨ht, hx, trivial⟩
  simp only [cdiv, r.dirDerivWithin_play hξ ht hx, r.amp_eq hξ hp, ← map_sum]
  rw [← div_apply, ha, map_zero, map_zero]

lemma irrotational {a} (ha : ClosedFor r.trueD a)
    (hξ : ξ ∈ r.I) (ht : t ∈ r.w.c.dom) (hx : x ∈ r.w.W) (θ) :
    ccurl univ (r.w.sect θ (play (r.voice a) ξ) t) x = 0 := by
  simp only [ccurl, r.dirDerivWithin_play hξ ht hx, ha 0 1, ha 1 2, ha 2 0, sub_self]
  funext i; fin_cases i <;> rfl

lemma play_symbol (a ξ p i) :
    play (r.voice a) ξ p i = ear ξ p.2.1 (r.amp (a i) ξ p) := rfl

lemma play_primitive (hξ : ξ ∈ r.I) (hp : p ∈ r.w.sky) (a) :
    r.w.lift (play (r.voice a) ξ) p = play (r.voice (vec r.R.P a)) ξ p := by
  have n i : NearlyInternalOn (fun t => r.amp (a i) ξ (t, p.2)) (uIcc r.w.anchor p.1) :=
    ((r.reg _ hξ).ni.holdRight hp.2).mono (r.rig.ord.uIcc_subset r.rig.anchor hp.1)
  have v : NearlyInternalOn (fun t => play (r.voice a) ξ (t, p.2)) (uIcc r.w.anchor p.1) :=
    .pi fun i => (n i).clm (ear ξ p.2.1)
  funext i
  rw [play_symbol, vec_apply, r.prim _ hξ hp, primitive, ← intervalIntegral_clm (n i)]
  exact (intervalIntegral_clm v (ContinuousLinearMap.proj i)).symm

lemma play_matrix (hξ : ξ ∈ r.I) (hp : p ∈ r.w.sky) {G : Principal.Mat r.R.A} {M : AsymptoticMatrix3}
    (hm : ∀ i j, r.amp (G i j) ξ p = M i j) (a) :
    M *ᵥ play (r.voice a) ξ p = play (r.voice (G *ᵥ a)) ξ p := by
  funext i
  simp only [Matrix.mulVec, dotProduct, play_symbol, r.amp_eq hξ hp, map_sum, map_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← r.amp_eq _ _ (G i j), hm, ← Algebra.smul_def, map_smul, smul_eq_mul]

lemma law (hξ : ξ ∈ r.I) (hp : p ∈ r.w.sky)
    {a b f} (eq : r.T (a, b) = vec r.R.P f) :
    r.w.G p *ᵥ play (r.voice a) ξ p + play (r.voice b) ξ p +
      r.w.B p *ᵥ r.w.lift (play (r.voice a) ξ) p = r.w.lift (play (r.voice f) ξ) p := by
  have e := r.actual ξ hξ p hp
  rw [r.play_primitive hξ hp, r.play_primitive hξ hp, ← eq,
      r.play_matrix hξ hp (fun i j => (e i j).1),
      r.play_matrix hξ hp (fun i j => (e i j).2),
      add_right_comm, balance_apply]
  funext i
  simp only [Pi.add_apply, play_symbol, r.amp_eq hξ hp, map_add]

/-! ### Packet input/output -/

/-- Encode the input by symbols; check the support and bandwidth. -/
lemma load (nn : 0 ≤ A) (hf : Pays r.w r.h r.I A r.input) :
    ∃ a, (∀ ξ ∈ r.I, EqOn (r.voice a ξ) (r.input ξ) r.w.sky) ∧ r.Ball A a := by
  have d i : r.IsAmp (fun ξ p => r.input ξ p i) :=
    { ni := hf.ni.apply i
      ledger := ⟨_, fun ξ hx =>
        ((hf.file ξ hx).apply i).restrict (Wind.ledger_sub (le_max_right ..))⟩
      cycle := fun _ hx _ hp j => congrFun (hf.cycle _ hx _ hp j) i
      gate := fun _ hx _ hp u hu => congrFun (hf.allow _ hx _ hp u hu) i }
  refine ⟨fun i => (d i).pack,
    fun _ hx _ hp => funext fun i => (d i).amp_pack hx hp,
    fun i => ⟨(r.silent_amp _).mpr ?_, (r.vertical_iff _ nn).mpr
      fun ξ hx => ((hf.file ξ hx).apply i).congr (fun _ hp => (d i).amp_pack hx hp)⟩⟩
  intro ξ hx p hp hm
  rw [(d i).amp_pack hx hp]
  rcases hm with h | (h | h)
  · exact congrFun (hf.core ξ hx p hp h.2) i
  · exact congrFun (hf.quiet ξ hx p hp h) i
  · exact congrFun (h hp) i

lemma unload {a} (ha : r.Ball A a) :
    Pays r.w r.h r.I A (r.voice a) ∧
    ∀ ξ ∈ r.I, EqOn (r.input ξ) 0 r.w.sky → EqOn (r.voice a ξ) 0 r.w.sky := by
  have zero : ∀ ξ ∈ r.I, ∀ p ∈ r.w.sky, p.2.1 ∈ r.off ξ p.1 → r.voice a ξ p = 0 :=
    fun ξ hx p hp hm => funext fun i => (r.silent_amp _).mp (ha i).silent ξ hx p hp hm
  refine ⟨?_, fun _ hx h _ hp => zero _ hx _ hp (.inr (.inr h))⟩
  exact
    { ni := .pi fun i => (r.isAmp (a i)).ni
      file := fun ξ hx => LineExtensionBound.pi ha.nn fun i =>
        (r.vertical_iff _ ha.nn).mp (ha i).sharp ξ hx
      cycle := fun _ hx _ hp j => funext fun i => (r.isAmp (a i)).cycle _ hx _ hp j
      allow := fun _ hx _ hp u hu => funext fun i => (r.isAmp (a i)).gate _ hx _ hp u hu
      core := fun _ hx _ hp h => zero _ hx _ hp (.inl ⟨hp.2.1, h⟩)
      quiet := fun _ hx _ hp h => zero _ hx _ hp (.inr (.inl h)) }

lemma solution (nn : 0 ≤ A) (hf : Pays r.w r.h r.I A r.input) :
    ∃ a b, Solution r.w r.h r.I (exp (par.B 362.9) * A) r.input a b := by
  obtain ⟨s, es, hs⟩ := r.load nn hf
  obtain ⟨a, b, ha, hb, div, curl, eq⟩ := r.solve hs.prim
  have le : r.d.E * A ≤ exp (par.B 362.9) * A :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by separate)) nn
  obtain ⟨pa, za⟩ := r.unload (ha.mono le)
  obtain ⟨pb, zb⟩ := r.unload (hb.mono le)
  refine ⟨_, _, pa, pb, fun _ hξ h => ⟨za _ hξ h, zb _ hξ h⟩,
    fun _ hξ θ _ ht _ hx => r.solenoidal div hξ ht hx θ,
    fun _ hξ θ _ ht _ hx => r.irrotational curl hξ ht hx θ,
    fun ξ hξ p hp => (r.law hξ hp eq).trans (intervalIntegral_congr fun t ht => ?_)⟩
  have h : (t, p.2) ∈ r.w.sky := ⟨r.rig.ord.uIcc_subset r.rig.anchor hp.1 ht, hp.2⟩
  unfold play
  rw [es ξ hξ h]

end Problem

/-- Inversion on bands of vertical packet frequencies. -/
public theorem band [PolarPhase.Kit] [Geo.SpanTheory]
    {b : Banner KP 5} {w : Wind KP} {l : Ladder}
    (hw : w.Rigged b) (ready : w.Ready b) (mount : Mount b l w.c) (grade : l.Grade b w.c)
    (matches' : w.Matches l) : b.OK ∧ Reducible w := by
  obtain ⟨world, frame, fits, rates, times, steps, rfl⟩ := mount
  refine ⟨fits.ok, ?_⟩
  intro h I high A nn f hf
  let r : Problem :=
    ⟨b, w, I, h, f, high, hw, ready, inferInstance, Kit.rp hw.surface, world, frame,
      fits, rates, times, steps, grade, matches'⟩
  exact r.solution nn hf

end PressureFeedback.Vertical.Band

end

end OAI.MathematicalPhysics.NavierStokes
