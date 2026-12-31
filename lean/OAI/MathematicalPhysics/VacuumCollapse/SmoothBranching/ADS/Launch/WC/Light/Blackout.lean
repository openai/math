module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Light.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsJacMode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsBeacons
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyAreaPolar

/-!
# Free waves leaving a hole

Modify a gravitational wave to vanish near the centre, making only a
small change in curvature data in L². Used for the auxiliary knobs
(ADS aexit). We do the cutoff on TT initial data with a potential,
maintaining the constraint exactly. Thus we do not need as precise a
volume saving as one could have by further gauge arrangement.

The input is spatial TT data already doubled, in right frame components.
Subtract a copy localized near the centre with radius of order `R`, and
its reflected conjugate. On the hemisphere the change is supported
in `χ ≤ 4R`. It has amplitude like `R⁻¹`, relative to bounds on all
input jets (`Tame`). The output supports evolution that is zero in a
corresponding spacetime region by finite speed.

We relate this to the desired mode combinations at a chosen instant
(`code`, `Tame.tail`, `aim_tame`) with the reversal convention for
chirality and signs. `find_signal` gives free Weyl data in our launch
scales (`R` a power of the launch time, larger than the launch slab).
Later we'll realize these as curvature of vacuum variations and take
linear combinations. At slice level `Aimed` gives convenient bookkeeping
for linear combinations and `Aimed.quality` gives the volume saving.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Light

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix Ultra.Auction
open Ultra TT Matrix Filter
open scoped Real ComplexConjugate ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

section

abbrev Slice := S3 → CM 3
abbrev Pulse := ESU → CM 3

structure Double (f : Slice) : Prop where
  tt : IsTT f
  mirror : TT.mirror f = bar f

structure FieldFree (u : Pulse) : Prop where
  wave : Free u
  mirror : TT.flip u = bar u

/-! ## Cotton bounds -/

private def curlMap : CM 3 × (Fin 3 → CM 3) →L[ℝ] CM 3 :=
  let L : CM 3 × (Fin 3 → CM 3) →ₗ[ℂ] CM 3 :=
    { toFun := fun p => WCart.symcurl p.1 p.2
      map_add' := by
        intro a b
        ext i j : 2
        simp only [WCart.symcurl, Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.add_apply, of_apply]
        ring
      map_smul' := by
        intro c a
        ext i j : 2
        simp only [WCart.symcurl, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.smul_apply,
          RingHom.id_apply, of_apply, smul_eq_mul]
        ring }
  (L.restrictScalars ℝ).toContinuousLinearMap

variable {b : Budget}

section
variable {s A : Hy ℝ} {q : Hy S3} {f : Hy Slice}

theorem W.pair {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Hy (S3 → E)} {v : Hy (S3 → F)}
    (hu : W b s A q u) (hv : W b s A q v) :
    W b s A q (fun x => (u x, v x)) :=
  ((hu.clm (ContinuousLinearMap.inl ℝ E F)).add
    (hv.clm (ContinuousLinearMap.inr ℝ E F))).congr <|
      .of_forall (by intro; funext; simp)

theorem W.curl (h : W b s A q f) (hs : 1 ≲[b] s) :
    W b s (s * A) q (TT.curl f) := by
  have h' : W b s (s * A) q f := h.grow (by aprice [hs])
  have hd : W b s (s * A) q (fun x i => Qderiv i f x) :=
    W.pi fun _ => h.D _
  exact (h'.pair hd).clm curlMap

theorem W.lap (h : W b s A q f) :
    W b s (s * (s * A)) q (S3.lap f) :=
  (W.sum (u := fun i => Qderiv i (Qderiv i f)) Finset.univ
    (fun i _ => (h.D i).D i)).congr (.of_forall (by intro; funext; simp [S3.lap]))

theorem W.cotton (h : W b s A q f) (hs : 1 ≲[b] s) :
    W b s (s * (s * (s * A))) q (TT.cotton f) := by
  apply W.curl _ hs
  have hf := h.curl hs
  apply W.add
  · exact (hf.curl hs).sub (hf.grow (by aprice [hs]))
  · exact h.lap.clm ((4 : ℂ)⁻¹ • ContinuousLinearMap.id ℝ (CM 3))

end

section
variable {f g : Slice} {q : S3}

theorem D_germ (h : f =ᶠ[𝓝 q] g) (i : Fin 3) :
    Qderiv i f =ᶠ[𝓝 q] Qderiv i g :=
  h.eventuallyEq_nhds.mono fun _ he => frD_congr _ _ he

theorem curl_germ (h : f =ᶠ[𝓝 q] g) : curl f =ᶠ[𝓝 q] curl g := by
  filter_upwards [h, eventually_all.mpr (D_germ h)] with x hx hd
  simp only [curl, hx, hd]

theorem lap_germ (h : f =ᶠ[𝓝 q] g) : S3.lap f =ᶠ[𝓝 q] S3.lap g := by
  filter_upwards [eventually_all.mpr (fun i => D_germ (D_germ h i) i)] with x hx
  simp [S3.lap, hx]

theorem cotton_germ (h : f =ᶠ[𝓝 q] g) : cotton f =ᶠ[𝓝 q] cotton g := by
  apply curl_germ
  exact ((curl_germ (curl_germ h)).sub (curl_germ h)).add
    ((lap_germ h).mono fun _ e => congrArg ((4 : ℂ)⁻¹ • ·) e)

end

/-! ## Reality projection -/

/-- Entrywise conjugation. -/
def starM : CM 3 →L[ℝ] CM 3 :=
  let L : CM 3 →ₗ[ℝ] CM 3 :=
    { toFun := fun m => m.map (starRingEnd ℂ)
      map_add' := by
        intro m n
        ext i j : 2
        simp
      map_smul' := by
        intro c m
        ext i j : 2
        simp }
  L.toContinuousLinearMap

def barM : Slice →ₗ[ℝ] Slice where
  toFun := bar
  map_add' _ _ := funext fun _ => map_add starM _ _
  map_smul' _ _ := funext fun _ => map_smul starM _ _

def mirrorAt (q : S3) : CM 3 →ₗ[ℂ] CM 3 where
  toFun := mirrorPoint q
  map_add' := by intro; simp [mirrorPoint, mul_add, add_mul]
  map_smul' := by intro; simp [mirrorPoint]

def mirrorM : Slice →ₗ[ℂ] Slice where
  toFun := mirror
  map_add' _ _ := funext fun _ => map_add (mirrorAt _) _ _
  map_smul' _ _ := funext fun _ => map_smul (mirrorAt _) _ _

theorem Tame.bar {f : Hy Slice} (h : Tame b f) : Tame b (TT.bar f) :=
  h.clm starM

theorem Tame.mirror [Theory] {f : Hy Slice} (h : Tame b f) : Tame b (TT.mirror f) :=
  (h.comp S3.cd_mirror).vary (fun q => (mirrorAt q).restrictScalars ℝ)
    (fun _ => Theory.cm_mirror cm_const)

theorem bar_bar (f : Slice) : bar (bar f) = f := by ext; simp [bar]

variable [Theory]

theorem tt_zero : IsTT 0 := by
  have h := Theory.tt_cotton (f := 0) cm_const (fun _ => IsSTF.zero)
  simpa only [zero_smul] using Theory.tt_smul 0 h

theorem tt_sub {f g} (hf : IsTT f) (hg : IsTT g) : IsTT (f - g) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ g]
  exact Theory.tt_add hf (Theory.tt_smul _ hg)

theorem tt_sum {ι : Type} {f : ι → Slice} (t : Finset ι)
    (hf : ∀ i ∈ t, IsTT (f i)) : IsTT (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tt_zero
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact Theory.tt_add (hf i (by simp))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem Double.sub {f g} (hf : Double f) (hg : Double g) : Double (f - g) := by
  refine ⟨tt_sub hf.tt hg.tt, ?_⟩
  change mirrorM _ = barM _
  rw [map_sub, map_sub]
  exact congrArg₂ (· - ·) hf.mirror hg.mirror

theorem Double.bar {f} (hf : Double f) : Double (TT.bar f) :=
  ⟨Theory.tt_bar hf.tt, by rw [Theory.mirror_bar, hf.mirror]⟩

theorem double_of_slice {f} (hf : IsTT f) : Double (f + mirror (bar f)) := by
  refine ⟨Theory.tt_add hf (Theory.tt_mirror (Theory.tt_bar hf)), ?_⟩
  rw [Theory.mirror_add, Theory.mirror_mirror,
    show bar (_ + _) = _ from map_add barM _ _]
  change _ = bar _ + bar _
  rw [← Theory.mirror_bar, bar_bar, add_comm]

/-! ## Local copy and blackout -/

def pot (f : Slice) := erase (ofCotton f)

def localCopy (r : ℝ) (f : Slice) :=
  cotton (fun x => cut r x • pot f x)

def blackout (r : ℝ) (f : Slice) : Slice :=
  f - (localCopy r f + mirror (bar (localCopy r f)))

section
variable {f : Slice}

theorem smooth_pot (h : IsTT f) : Cm S3 ∞ (pot f) :=
  erase_cm (Theory.ofCotton_spec h).1.smooth

theorem pot_double (h : IsTT f) : DoubleZero (pot f) :=
  erase_double (Theory.ofCotton_spec h).1.smooth (Theory.ofCotton_spec h).1.stf

theorem cotton_pot (h : IsTT f) : cotton (pot f) = f := by
  have H := (Theory.ofCotton_spec h).1.smooth
  have hs {g : Slice} {v : S3 → CV 3} (hg : Cm S3 ∞ (g - gradient v)) (hv : Cm S3 ∞ v) :
      cotton (g - gradient v) = cotton g := by
    have ht := Theory.cotton_add hg (gradient_cm hv)
    rwa [sub_add_cancel, show cotton (gradient v) = 0 from Theory.cotton_grad hv,
      add_zero, eq_comm] at ht
  exact (hs (erase_cm H) (vTwo_cm _)).trans
    ((hs (erase₀_cm H) (vOne_cm _)).trans (Theory.ofCotton_spec h).2)

theorem cotton_zero : cotton 0 = 0 := by
  have h : Cm S3 ∞ (0 : Slice) := cm_const
  simpa using Theory.cotton_add h h

theorem tt_copy (h : IsTT f) (r : ℝ) : IsTT (localCopy r f) :=
  Theory.tt_cotton ((cut_cm r).smul (smooth_pot h))
    (fun x => (erase_stf (Theory.ofCotton_spec h).1.stf x).smul _)

theorem double_blackout (h : Double f) (r : ℝ) : Double (blackout r f) :=
  h.sub (double_of_slice (tt_copy h.tt r))

variable {r : ℝ} {q : S3}

theorem copy_one (h : IsTT f) (hp : 0 < r) (hr : r < π) (hq : S3.chi q < r) :
    localCopy r f q = f q := by
  have he : (fun x => cut r x • pot f x) =ᶠ[𝓝 q] pot f := by
    filter_upwards [S3.continuous_chi.continuousAt (ge_mem_nhds hq)] with x hx
    rw [cut_one hp hr hx, one_smul]
  exact (cotton_germ he).eq_of_nhds.trans (congrFun (cotton_pot h) _)

theorem copy_zero (hp : 0 < r) (hq : 4*r < S3.chi q) : localCopy r f q = 0 := by
  have he : (fun x => cut r x • pot f x) =ᶠ[𝓝 q] 0 := by
    filter_upwards [S3.continuous_chi.continuousAt (le_mem_nhds hq)] with x hx
    rw [cut_zero hp hx, zero_smul, Pi.zero_apply]
  exact (cotton_germ he).eq_of_nhds.trans (congrFun cotton_zero _)

theorem blackout_north (hp : 0 < r) (hs : r < π / 8) (hq : S3.chi q ≤ π / 2) :
    blackout r f q = f q - localCopy r f q := by
  have hx : 4*r < S3.chi (S3.mirror q) := by
    unfold S3.chi at hq ⊢
    rw [S3.z_mirror, Real.arccos_neg]
    linarith
  change _ - (_ + mirrorAt q (starM (localCopy r f _))) = _
  rw [copy_zero hp hx, map_zero, map_zero, add_zero]

theorem blackout_zero (h : IsTT f) (hp : 0 < r) (hs : r < π / 8) (hq : S3.chi q < r) :
    blackout r f q = 0 := by
  rw [blackout_north hp hs (by linarith), copy_one h hp (by linarith) hq, sub_self]

end

section
variable {f : Hy Slice} {r : Hy ℝ}

theorem Tame.pot (h : Tame b f) (ht : Ev (IsTT f)) : Tame b (Light.pot f) := by
  refine Tame.erase (Tame.of_sup (ht.mono fun t => (Theory.ofCotton_spec t).1.smooth)
    (fun n => ?_))
  obtain ⟨k, C, -, hC⟩ := Theory.ofCotton_est n
  exact smaller (times_bound C (h.sup k)) (ht.mono fun t => ⟨frSup_nonneg, hC _ t⟩)

theorem Tame.copy (h : Tame b f) (ht : Ev (IsTT f))
    (hp : Ev (0 < r)) (hs : r ≺ 1) (hb : 1 ≲[b] r) :
    Tame b (localCopy r f) := by
  intro q
  have hc : W b 1 1 q (cut r) :=
    (cut_W hp (by aprice [hs])).weaken (by aprice [hb]) (.refl _)
  have h := (hc.smul (h.pot ht q)).cotton (.refl _)
  simp only [one_mul] at h
  exact h

theorem Tame.blackout (h : Tame b f) (ht : Ev (IsTT f))
    (hp : Ev (0 < r)) (hs : r ≺ 1) (hb : 1 ≲[b] r) :
    Tame b (Light.blackout r f) := by
  have c := h.copy ht hp hs hb
  exact h.sub (fun q => (c q).add (c.bar.mirror q))

theorem copy_bound (h : Tame b f) (ht : Ev (IsTT f))
    (hp : Ev (0 < r)) (hs : r ≺ 1)
    {q : Hy S3} (hq : S3.chi q ≲ r) :
    ‖localCopy r f q‖ ≲[b] r⁻¹ := by
  have hpw := (h.pot ht).at_double (ht.mono pot_double) hp hs hq
  have hcut := (cut_W hp (by aprice [hs])).smul hpw
  have he := (hcut.cotton (by aprice [hp, hs])).norm
  exact he.trans (by aprice [hp])

theorem blackout_bound (h : Tame b f) (ht : Ev (IsTT f))
    (hp : Ev (0 < r)) (hs : r ≺ 1)
    {q : Hy S3} (hq : S3.chi q ≲ r) :
    ‖blackout r f q - f q‖ ≲[b] r⁻¹ := by
  refine switch (copy_bound h ht hp hs hq) ?_
  have hi : Ev (r < π / 8) := by aprice [hs, Real.pi_pos]
  have hx : Ev (S3.chi q ≤ π / 2) := by aprice [hq, hs, Real.pi_pos]
  filter_upwards [hp, hi, hx] with _ hp hi hx
  rw [blackout_north hp hi hx, sub_right_comm, sub_self, zero_sub, norm_neg]

end

/-! ## Evolve the modified data -/

def play (s : ℝ) (f : Slice) : Pulse :=
  evol f ∘ ESU.shift (-s)

theorem Double.play {f : Slice} (h : Double f) (s : ℝ) : FieldFree (Light.play s f) := by
  have hfree := Theory.free_evol h.tt
  refine ⟨⟨hfree.smooth.comp (ESU.cd_shift _), fun _ => hfree.stf _, ?_⟩, ?_⟩
  · funext z
    change WCart.dirac _ _ _ = 0
    have he : jet (Light.play s f) z = jet (evol f) (ESU.shift (-s) z) :=
      funext fun _ => Ederiv_shift ..
    rw [he]
    exact congrFun hfree.dirac _
  · exact funext fun z => congrFun (Theory.reality_evol h.tt h.mirror) (ESU.shift (-s) z)

theorem slice_play {f : Slice} (h : IsTT f) (s : ℝ) : slice s (play s f) = f := by
  have he (q : S3) : ESU.shift (-s) (s, q) = (0, q) := by simp [ESU.shift]
  exact (funext fun q => congrArg (evol f) (he q)).trans (Theory.evol_zero h)

theorem play_bound {f : Hy Slice} (h : Tame b f) (ht : Ev (IsTT f))
    (s : Hy ℝ) (n : ℕ) (z : Hy ESU) :
    eNorm n (play s f) z ≲[b] 1 := by
  obtain ⟨k, C, -, hC⟩ := Theory.evol_est n
  refine smaller (times_bound C (h.sup k)) ?_
  filter_upwards [ht] with _ hf
  unfold play
  rw [Function.comp_def, eNorm_shift]
  exact ⟨frNorm_nonneg, hC _ hf _⟩

theorem play_zero {r s : ℝ} {f : Slice} (h : Double f) (hp : 0 < r) (hr : r < π / 8)
    {x : ESU} (hx : |x.1 - s| + S3.chi x.2 < r / 2) :
    play s (blackout r f) x = 0 := by
  refine Theory.cone_evol (double_blackout h r).tt _ (fun n => ?_)
  have ha : S3.chi x.2 < π := by linarith [abs_nonneg (x.1 - s)]
  have hb := polar_shift ha (-(x.1 - s)) n
  rw [abs_neg] at hb
  have hh : S3.chi (S3.polar (-(x.1 - s)) n * x.2) < r := by linarith
  exact (S3.continuous_chi.continuousAt.eventually (gt_mem_nhds hh)).mono
    (fun _ hy => blackout_zero h.tt hp hr hy)

/-! ## Launch amplitudes and chiral data

Amplitudes of both signs encode a `Double` via the negative signs (the others
are conjugate by reality). We work here at a chosen instant `t`, translating
to the past-time convention and real electric/magnetic format of `eyeMix`.
-/

open Soft Wave.WStable CEFE
open scoped FastInstances.Euclidean

section
omit [Theory]

def bothParts : CM 3 →L[ℝ] Mat 3 3 × Mat 3 3 :=
  let L : CM 3 →ₗ[ℝ] Mat 3 3 × Mat 3 3 :=
    { toFun := fun z => (z.map Complex.re, -(z.map Complex.im))
      map_add' := by
        intros; ext <;> simp [add_comm]
      map_smul' := by
        intros; ext <;> simp }
  L.toContinuousLinearMap

def eyePair : Mat 3 3 × Mat 3 3 →L[ℝ] Two LorAlg :=
  let L : Mat 3 3 × Mat 3 3 →ₗ[ℝ] Two LorAlg :=
    { toFun := fun p => packEye p.1 p.2
      map_add' := by
        intro a b
        unfold packEye
        unfold Two LorAlg
        ext <;> simp [col, add_comm]
      map_smul' := by
        intro c a
        unfold packEye
        unfold Two LorAlg
        ext <;> simp [col] }
  L.toContinuousLinearMap

def eye : CM 3 →L[ℝ] Two LorAlg :=
  eyePair.comp bothParts

theorem eye_eq (z) : eye z = packEye (bothParts z).1 (bothParts z).2 := rfl

/-- Take a negative-frequency sum at `-t`, then add its reflected
conjugate, and reverse the polarity for the past-time convention. -/
def reversed : Slice →ₗ[ℝ] Slice := barM + (mirrorM.restrictScalars ℝ)

private def firstPair (c : ℂ) (A B : CM 3) : Mat 3 3 × Mat 3 3 :=
  ((c • A).map Complex.re, (c • (-B)).map Complex.re)

private theorem secondPair (c : ℂ) (A B : CM 3) :
    firstPair (conj c) (starM A) (starM B) = firstPair c A B := by
  have e (z : CM 3) i j : starM z i j = conj (z i j) := rfl
  ext <;> simp [firstPair, e]

private theorem pairSum (c : ℂ) (A B : CM 3) :
    let v := firstPair c ((2:ℂ)⁻¹ • (A+B)) ((Complex.I/2) • (A-B))
    v + v = bothParts (starM (c • A) + c • B) := by
  have e (z : CM 3) i j : starM z i j = conj (z i j) := rfl
  dsimp only
  rw [show bothParts _ = (_, _) from rfl]
  ext <;> simp [firstPair, e] <;> ring

private theorem eye_pair (c : ℂ) (m : GMode) (t : ℝ) (q : S3) :
    eyeOne (.neg, m) c (t, q) + eyeOne (.pos, m) (conj c) (t, q) =
      eye (reversed (c • slice (-t) (graviton m.fock)) q) := by
  let x : ESU := (-t, q)
  let g := graviton m.fock
  let f := slice (-t) g
  change eyePair (firstPair c (electric g x) (magnetic g x)) +
    eyePair (firstPair (conj c) (starM (electric g x)) (starM (magnetic g x))) =
    eyePair (bothParts (starM (c • g x) + mirrorM (c • f) q))
  rw [secondPair, ← map_add, map_smul mirrorM]
  exact congrArg eyePair (pairSum c (f q) (mirrorM f q))

section
variable [Request] [Design] [Moment]

def down : Finset Cal :=
  Finset.univ.filter fun i => i.sign = .neg

private theorem sum_down {α : Type} [AddCommMonoid α] (f : Cal → α) :
    ∑ i, f i = ∑ i ∈ down, (f i + f i.flip) := by
  rw [Finset.sum_add_distrib, down]
  refine (Finset.sum_filter_add_sum_filter_not Finset.univ _ f).symm.trans
    (congrArg (_ + ·) ?_)
  symm
  exact Finset.sum_nbij' Cal.flip Cal.flip
    (by simp; intro i; cases i.sign <;> decide) (by simp; intro i; cases i.sign <;> decide)
    (fun i _ => i.flip_flip) (fun i _ => i.flip_flip) (fun _ _ => rfl)

def rawSum (t : ℝ) : Tune →ₗ[ℂ] Slice where
  toFun x := ∑ i ∈ down, x i • slice (-t) (graviton i.tone.2.fock)
  map_add' _ _ := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c _ := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- Slice encoding with the interpretation of `eyeMix` on real tunes. -/
def code (t : ℝ) : Tune →ₗ[ℝ] Slice := reversed ∘ₗ (rawSum t).restrictScalars ℝ

theorem code_eq (t : ℝ) (x : Tune) :
    code t x = bar (rawSum t x) + mirror (rawSum t x) :=
  rfl

theorem code_eye (t : ℝ) {x : Tune} (hx : Tune.real x) (q : S3) :
    eye (code t x q) = eyeMix x (t, q) := by
  change eye (reversed (∑ i ∈ down, x i • slice (-t) (graviton i.tone.2.fock)) q) = _
  rw [map_sum, Finset.sum_apply, map_sum, eyeMix, sum_down]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have he : x i.flip = conj (x i) := by
    conv_lhs => rw [← hx]
    rw [Tune.rev_apply, Cal.flip_flip]
  rw [he]
  rcases i with ⟨⟨s, m⟩, h⟩
  have hs : s = .neg := (Finset.mem_filter.mp hi).2
  subst s
  exact (eye_pair ..).symm

private def drop (i : Cal) := i.tone.2

private theorem uniq_down : Set.InjOn drop ↑down := by
  intro i hi j hj h
  apply Cal.ext
  exact Prod.ext ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) h

private def seek (c : GMode → ℂ) : Tune :=
  WithLp.toLp 2 fun i => if i.sign = .neg then c (drop i) else conj (c (drop i))

private theorem seek_real (c) : Tune.real (seek c) := by
  unfold Tune.real
  ext i
  rw [Tune.rev_apply]
  rcases i with ⟨⟨s, m⟩, h⟩
  cases s
  · rfl
  · exact starRingEnd_self_apply _

private theorem raw_seek (c) (t : ℝ) :
    rawSum t (seek c) = ∑ m ∈ down.image drop, c m • slice (-t) (graviton m.fock) := by
  rw [Finset.sum_image uniq_down]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he : seek c i = c (drop i) := ite_eq_left (Finset.mem_filter.mp hi).2
  rw [he]
  rfl

end

end

private theorem tt_spatial (m : GMode) : IsTT m.spatial :=
  Theory.both_tt (Theory.both_spatial _) (.inl rfl)

private def phase (t : ℝ) (m : GMode) :=
  Complex.exp (-Complex.I * m.freq * ↑t)

omit [Theory] in
private theorem phase_norm (t : ℝ) (m : GMode) : ‖phase t m‖ = 1 := by
  simp [phase, Complex.norm_exp]

private theorem slice_fock (t : ℝ) (m : GMode) :
    slice t (graviton m.fock) = phase t m • m.spatial :=
  funext fun _ => Theory.graviton_fock ..

section
variable [Request] [Design] [Moment]

theorem raw_tt (t : ℝ) (x : Tune) : IsTT (rawSum t x) :=
  tt_sum _ fun _ _ => Theory.tt_smul _ (by
    rw [slice_fock]
    exact Theory.tt_smul _ (tt_spatial _))

theorem code_double (t : ℝ) (x : Tune) : Double (code t x) := by
  have h := double_of_slice (Theory.tt_bar (raw_tt t x))
  rw [bar_bar] at h
  exact h

end

section
variable [Request] [Design] [Scene]

/-- Approximate by the medium-cutoff amplitudes. -/
theorem Tame.tail {f : Hy Slice} (h : Tame b f) (hd : Ev (Double f)) (t : Hy ℝ) :
    ∃ x : (∀ [UIdx], Tune), Ev (Tune.real x) ∧
      ∀ q : Hy S3, ‖f q - code t x q‖ ≲[b] mid⁻¹ := by
  obtain ⟨C, -, hc⟩ := Theory.tt_approx
  have hs : Ev (∃ x : Tune, Tune.real x ∧ ∀ q : S3, ‖f q - code t x q‖ ≤
      ‖starM‖ * (C / mid * qSup 100 (TT.bar f) Set.univ)) := by
    classical
    filter_upwards [hd] with _ hf
    have hlist (m : GMode) (hm : (m.freq : ℝ) < mid) :
        m ∈ down.image drop :=
      Finset.mem_image.mpr ⟨⟨(.neg, m), hm.le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    obtain ⟨c, hc⟩ := hc _ hf.bar.tt hf.bar.mirror (-t) mid mid_pos _ hlist
    rw [← raw_seek c t] at hc
    refine ⟨seek c, seek_real c, fun q => ?_⟩
    let g := rawSum t (seek c)
    have he : TT.bar (code t (seek c)) = g + TT.bar (TT.mirror g) := by
      rw [code_eq]
      exact (map_add barM _ _).trans (congrArg (· + _) (bar_bar g))
    dsimp only at hc
    rw [← he] at hc
    have he' : f q - code t (seek c) q =
        starM (TT.bar f q - TT.bar (code t (seek c)) q) := by
      rw [map_sub]
      exact congrArg₂ (· - ·) (congrFun (bar_bar f) q).symm (congrFun (bar_bar _) q).symm
    rw [he']
    exact (starM.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hc q) (norm_nonneg _))
  obtain ⟨x, hx⟩ := ev_exists'.mp hs
  refine ⟨x, hx.mono (fun e => e.1), fun q => ?_⟩
  refine smaller ?_ (hx.mono fun e => ⟨norm_nonneg _, e.2 q⟩)
  aprice [h.bar.sup 100]

end

/-! ## Low amplitudes -/

section
variable [Request] [Design] [Moment]

open scoped Finset
omit [Theory]

private def few : Finset Cal :=
  down.filter fun i => (i.vol : ℝ) ≤ low

private theorem few_size : (#few : ℝ) ≤ (low + 5)^3 := by
  let b := Finset.range (⌊low⌋₊ + 5)
  let p (m : GMode) := (m.1, m.2.1.val, m.2.2.val)
  have hl : #few ≤ #(b ×ˢ b ×ˢ b) := by
    apply Finset.card_le_card_of_injOn (p ∘ drop)
    · rintro ⟨⟨s, n, i, j⟩, h⟩ hi
      have hn : n + 3 ≤ ⌊low⌋₊ := Nat.le_floor (Finset.mem_filter.mp hi).2
      change (n, i.val, j.val) ∈ b ×ˢ b ×ˢ b
      simp only [Finset.mem_product, b, Finset.mem_range]
      omega
    · intro i hi j hj hx
      apply uniq_down (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
      rcases i with ⟨⟨s, n, k, l⟩, h⟩
      rcases j with ⟨⟨s', n', i', j'⟩, h'⟩
      simp only [Function.comp_apply, drop, p, Prod.mk.injEq] at hx
      rcases hx with ⟨rfl, hk, hl⟩
      cases Fin.ext hk
      cases Fin.ext hl
      rfl
  simp [b] at hl
  calc
    _ ≤ ((⌊low⌋₊ : ℝ) + 5) ^ 3 := by rw [pow_succ', sq]; exact_mod_cast hl
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (add_le_add_left (Nat.floor_le low_pos.le) _) _

end

omit [Theory] in
private theorem scale_jet {f : Slice} (hf : Cm S3 ∞ f)
    (z : ℂ) (n : ℕ) (q : S3) :
    qNorm n (z • f) q ≤ ‖z‖ * qSup n f Set.univ := by
  let L := z • ContinuousLinearMap.id ℝ (CM 3)
  have hl : ‖L‖ ≤ ‖z‖ := L.opNorm_le_bound (norm_nonneg _) fun x => (norm_smul z x).le
  exact (S3.isDFrame.frNorm_clm ((hf q).order n) L).trans
    (mul_le_mul hl (jet_sup hf _ _) frNorm_nonneg (norm_nonneg _))

variable [Request] [Design]

section
variable [Moment]

private theorem raw_size (t : ℝ) {x : Tune} (hx : Tune.cut low x = x)
    {n : ℕ} {C : ℝ} (hc : 0 < C)
    (hb : ∀ k : GMode, qSup n k.spatial Set.univ ≤ C * (k.freq : ℝ) ^ (n+20))
    (q : S3) :
    qNorm n (rawSum t x) q ≤ (low + 5)^3 * (‖x‖ * (C * low ^ (n+20))) := by
  let f (i : Cal) := x i • slice (-t) (graviton i.tone.2.fock)
  have he : rawSum t x = fun p => ∑ i ∈ few, f i p := by
    have hf : ∑ i ∈ few, f i = ∑ i ∈ down, f i := by
      apply Finset.sum_subset (Finset.filter_subset ..)
      intro i hi hj
      have hil : ¬(i.vol : ℝ) ≤ low := fun h => hj (Finset.mem_filter.mpr ⟨hi, h⟩)
      have he : x i = 0 := by rw [← hx, Tune.cut_apply, ite_eq_right hil]
      exact (congrArg (· • _) he).trans (zero_smul _ _)
    change ∑ i ∈ down, f i = _
    rw [← hf]
    exact funext fun _ => Finset.sum_apply ..
  have hc' (i : Cal) : Cm S3 ∞ (f i) := by
    unfold f
    rw [slice_fock]
    exact (Theory.tt_smul _ (Theory.tt_smul _ (tt_spatial _))).smooth
  have hl := low_pos
  rw [he]
  calc
    _ ≤ ∑ i ∈ few, qNorm n (f i) q :=
      S3.isDFrame.frNorm_sum fun i _ => (hc' i q).order n
    _ ≤ ∑ _i ∈ few, ‖x‖ * (C * low ^ (n+20)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      unfold f
      rw [slice_fock, smul_smul]
      refine (scale_jet (tt_spatial _).smooth _ _ _).trans ?_
      rw [norm_mul, phase_norm, mul_one]
      refine mul_le_mul (PiLp.norm_apply_le x i) ((hb _).trans ?_)
        frSup_nonneg (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Finset.mem_filter.mp hi).2 _) hc.le
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right few_size (by positivity)

end

open scoped Price
variable [Scene] [Sparse] [Years.Dial] [Beacons]

theorem aim_tame [BeaconsOK] (a : Axle) (t : Hy ℝ) :
    Tame bh (code t (aimMode a)) := by
  have hl : low ≲[bh] 1 := by unfold low; price []
  have hc : cost ≲[bh] 1 := by unfold cost; price []
  have ha : ‖aimMode a‖ ≲[bh] 1 := by
    refine smaller (a := cost ^ 2 * ‖a‖) (by aprice [hc]) ?_
    filter_upwards [BeaconsOK.price] with _ hp
    exact ⟨norm_nonneg _, (aimMode.le_opNorm a).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))⟩
  have h : Tame bh (rawSum t (aimMode a)) := by
    refine Tame.of_jet (.of_forall (raw_tt _ _).smooth) fun n q => ?_
    obtain ⟨C, hc, hb⟩ := Theory.spatial_est n
    have hp : (low + 5)^3 ≲[bh] 1 := by aprice [hl]
    have hn (k : ℕ) : low ^ k ≲[bh] 1 := by aprice [hl]
    have hu := hp.mul (ha.mul (times_bound C (hn (n+20))))
    simp only [mul_one] at hu
    exact smaller hu
      (BeaconsOK.low.mono fun he => ⟨frNorm_nonneg, raw_size _ (he a) hc hb _⟩)
  exact fun _ => (h.bar _).add (h.mirror _)

end

/-! ## Near-target data after the cutoff -/

open Soft Wave.WStable CEFE MeasureTheory
open scoped FastInstances.Euclidean Price

def north : Set S3 := {q | 0 ≤ S3.z q}

theorem north_chi {q} (h : q ∈ north) : S3.chi q ≤ π / 2 :=
  (Real.arccos_le_arccos h).trans Real.arccos_zero.le

section
variable [Request] [Design] [Scene]

/-- Approximation on the hemisphere by a real tune, changing the data
only within `D` there. Error size `A` within budget. -/
structure Shot (b : Budget) (D : Hy (Set S3)) (A : Hy ℝ)
    (f : Hy Slice) (x : ∀ [UIdx], Tune) : Prop where
  real : Ev (Tune.real x)
  continuous : Ev (Continuous f)
  eq : Ev (Set.EqOn f (code r0 x) (north \ D))
  cost (q : Hy S3) : Ev (q ∈ north ∧ q ∈ D) → ‖f q - code r0 x q‖ ≲[b] A

variable {b : Budget} {D : Hy (Set S3)} {A B : Hy ℝ}
  {f g : Hy Slice} {x y : ∀ [UIdx], Tune}

theorem Shot.zero : Shot b D A 0 0 where
  real := .of_forall (map_zero _)
  continuous := .of_forall continuous_const
  eq := .of_forall (by simp [Set.EqOn])
  cost _ _ := by simp; aprice []

theorem Shot.add (h : Shot b D A f x) (k : Shot b D A g y) :
    Shot b D A (f+g) (x+y) where
  real := by
    filter_upwards [h.real, k.real] with _ hr kr
    rw [Tune.real, map_add, hr, kr]
  continuous := by
    filter_upwards [h.continuous, k.continuous] with _ hc kc using hc.add kc
  eq := by
    filter_upwards [h.eq, k.eq] with _ he ke
    rw [map_add]
    exact fun _ h => congrArg₂ (· + ·) (he h) (ke h)
  cost q hq := by
    simp only [map_add, Pi.add_apply, add_sub_add_comm]
    exact add_bound (h.cost q hq) (k.cost q hq)

theorem Shot.smul (h : Shot b D A f x) (c : Hy ℝ) (hc : c * A ≲[b] B) :
    Shot b D B (c • f) (c • x) where
  real := h.real.mono fun hr => by rw [Tune.real, map_smul, hr]
  continuous := h.continuous.mono fun hf => continuous_const.smul hf
  eq := h.eq.mono fun he => by rw [map_smul]; exact fun _ h => congrArg (c • ·) (he h)
  cost q hq := by
    simp only [map_smul, Pi.smul_apply, ← smul_sub, norm_smul]
    exact ((by aprice [] : ‖c‖ ≲[b] c).mul (h.cost q hq)).trans hc

end

section
variable [Request] [Design]

@[local price_def] def radius [Moment] : ℝ := r0 ^ (0.7 : ℝ)

def cap [Moment] : Set S3 := {q | S3.chi q ≤ 4 * radius}

section
variable [Scene] [Years.Dial] [Beacons]

/-- The two approximation requirements, for price proportional to `p`
and target given by knob `a`. -/
structure Aimed (p : Hy ℝ) (f : Hy Slice) (a : Hy Axle) : Prop where
  near : Shot bh cap (p * radius⁻¹) f (aimMode a)
  tail : ∃ x, Shot b0 Set.univ (p * mid⁻¹) f x

variable {p p' : Hy ℝ} {f g : Hy Slice} {a a' : Hy Axle}

theorem Aimed.zero : Aimed p 0 0 where
  near := by simp only [map_zero]; exact .zero
  tail := ⟨0, .zero⟩

theorem Aimed.add (h : Aimed p f a) (k : Aimed p g a') : Aimed p (f+g) (a+a') where
  near := by simp only [map_add]; exact h.near.add k.near
  tail := by
    obtain ⟨_, hx⟩ := h.tail
    obtain ⟨_, hy⟩ := k.tail
    exact ⟨_, hx.add hy⟩

theorem Aimed.smul (h : Aimed p f a) (c : Hy ℝ) (hc : c * p ≲ p') :
    Aimed p' (c • f) (c • a) where
  near := by simp only [map_smul]; exact h.near.smul _ (by aprice [hc])
  tail := by
    obtain ⟨_, hx⟩ := h.tail
    exact ⟨_, hx.smul _ (by aprice [hc])⟩

/-- For producing a launched field from free Weyl data. -/
structure Signal (f : Hy Slice) (a : Hy Axle) (u : Hy Pulse) : Prop where
  free : Ev (FieldFree u)
  cost (n : ℕ) (p : Hy ESU) : eNorm n u p ≲[b0] 1
  slice : Ev (TT.slice r0 u = f)
  aimed : Aimed 1 f a
  zero : Ev (∀ x : ESU, |x.1 - r0| + S3.chi x.2 < radius / 2 → u x = 0)

theorem find_signal [Sparse] [BeaconsOK] [Theory] (a : Axle) :
    ∃ f u, Signal f a u := by
  let v : Hy Slice := code r0 (aimMode a)
  let f : Hy Slice := blackout radius v
  have hp : Ev (0 < radius) := by price []
  have hs : radius ≺ 1 := by price []
  have hr : Ev (radius < π / 8) := by aprice [hs, Real.pi_pos]
  have hv : Tame bh v := aim_tame a r0
  have hd : Ev (Double v) := .of_forall (code_double ..)
  have ht := hd.mono fun h => h.tt
  have hf : Ev (Double f) := hd.mono fun h => double_blackout h _
  have hv' : Tame b0 v := fun q => (hv q).mono bh_le_b0
  have hf' : Tame b0 f := hv'.blackout ht hp hs (by price [])
  have hft := hf.mono fun h => h.tt
  have hc := hft.mono fun h => h.smooth.continuous
  refine ⟨f, play r0 f, hf.mono (fun h => h.play _), play_bound hf' hft r0,
    hft.mono (fun h => slice_play h _), ⟨?_, ?_⟩, ?_⟩
  · simp only [one_mul]
    refine ⟨BeaconsOK.real.mono (fun h => h _), hc, ?_, fun q hq => ?_⟩
    · filter_upwards [hp, hr] with _ hp hr q hq
      change blackout radius v q = _
      rw [blackout_north hp hr (north_chi hq.1),
        copy_zero hp (lt_of_not_ge hq.2), sub_zero]
    · exact blackout_bound hv ht hp hs
        (by
          have he : Ev (0 ≤ S3.chi q ∧ S3.chi q ≤ 4 * radius) :=
            hq.mono fun h => ⟨S3.chi_nonneg _, h.2⟩
          aprice [he])
  · obtain ⟨x, hx, ht⟩ := hf'.tail hf r0
    simp only [one_mul]
    exact ⟨x, hx, hc, .of_forall (by simp), fun q _ => ht q⟩
  · filter_upwards [hp, hr, hd] with _ hp hr hd x hx using play_zero hd hp hr hx

end

end

/-! ## Volume saving -/

open Set

private theorem ae_north :
    ∀ᵐ q ∂area3.restrict north, 0 < S3.z q := by
  have hm : MeasurableSet {q | ¬ 0 < S3.z q} :=
    ((S3.cm_z (k := 0)).continuous.measurable measurableSet_Ioi).compl
  unfold north
  rw [ae_iff, ← lintegral_indicator_one hm, S3.change_latitude_half.lintegral]
  convert lintegral_zero using 1
  apply lintegral_congr_ae
  have hf : ∀ᵐ p ∂((volume : Measure ℝ).prod area2), p.1 ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ x : ℝ, x ≠ 0 from by simp [ae_iff])
  refine (ae_restrict_iff' (measurableSet_Ico.prod MeasurableSet.univ)).mpr ?_
  filter_upwards [hf] with p hp hp'
  have he : S3.z (S3.latitude p.2 p.1) = p.1 :=
    S3.z_latitude _ ⟨le_trans (by norm_num) hp'.1.1, hp'.1.2.le⟩
  have hz := hp'.1.1.lt_of_ne (Ne.symm hp)
  simp [he, hz]

/-- Test the slice of an actual field; the identification with the
given TT slice need only hold in the strict interior. -/
def shows (f : Slice) (F : S3 → Two LorAlg) : Prop :=
  ∀ q : S3, 0 < S3.z q → F q = eye (f q)

variable [Request] [Design]

def error [Moment] (F : S3 → Two LorAlg) (x : Tune) :=
  ∫ q in north, ‖F q - eyeMix x (r0, q)‖ ^ 2 ∂area3

section
variable [Moment]

private theorem error_bound [Theory] {D : Set S3} (hd : MeasurableSet D)
    {f : Slice} {F : S3 → Two LorAlg} (hf : Continuous f) (hs : shows f F)
    {x : Tune} (hx : Tune.real x)
    (he : EqOn f (code r0 x) (north \ D)) {B : ℝ}
    (hb : ∀ q ∈ north ∩ D, ‖f q - code r0 x q‖ ≤ B) :
    error F x ≤ area3.real D * (‖eye‖ * B) ^ 2 := by
  have hn : MeasurableSet north := S3.measurableSet_hemi
  let u q := f q - code r0 x q
  have hg : Continuous u := hf.sub (code_double _ _).tt.smooth.continuous
  let v q := ‖eye (u q)‖ ^ 2
  have hi : Integrable v area3 :=
    ((eye.continuous.comp hg).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ q in north, v q ∂area3 := by
      refine integral_congr_ae ?_
      filter_upwards [ae_north] with q hq
      simp only [v, u, map_sub, hs q hq, code_eye _ hx]
    _ ≤ ∫ _q in D, (‖eye‖ * B) ^ 2 ∂area3 := by
      rw [← integral_indicator hn, ← integral_indicator hd]
      apply integral_mono (hi.indicator hn) ((integrable_const _).indicator hd)
      intro q
      by_cases hq : q ∈ north
      · rw [indicator_of_mem hq]
        by_cases hD : q ∈ D
        · rw [indicator_of_mem hD]
          refine pow_le_pow_left₀ (norm_nonneg _) ((eye.le_opNorm _).trans ?_) _
          exact mul_le_mul_of_nonneg_left (hb _ ⟨hq, hD⟩) (norm_nonneg _)
        · rw [indicator_of_notMem hD]
          simp [v, u, he (show q ∈ north \ D from ⟨hq, hD⟩)]
      · rw [indicator_of_notMem hq]
        exact indicator_nonneg (fun _ _ => sq_nonneg _) _
    _ = _ := setIntegral_const _

end

private theorem m_cap [Moment] : MeasurableSet cap :=
  S3.continuous_chi.measurable measurableSet_Iic

private theorem area_cap [Moment] (hp : 0 < radius) (hs : 4 * radius ≤ 1) :
    area3.real cap ≤ 512 * (4 * radius)^3 := by
  have hsub : cap ⊆ Metric.closedBall (1 : S3) (4 * radius) := by
    intro q hq
    change S3.chi q ≤ 4 * radius at hq
    change dist q.val (1 : S3).val ≤ _
    rw [dist_eq_norm, S3.val_one]
    exact (norm_le_rad _).trans ((chord_le (by linarith [Real.two_le_pi])).trans hq)
  exact (measureReal_mono hsub).trans (S3.area_closedBall _ (by positivity) hs).2

variable [Scene] [Theory]

private theorem Shot.error {b : Budget} {D : Hy (Set S3)} {p r target : Hy ℝ}
    {f : Hy Slice} {x : ∀ [UIdx], Tune} (h : Shot b D (p * r) f x)
    (hd : Ev (MeasurableSet D)) {F : Hy (S3 → Two LorAlg)} (hf : Ev (shows f F))
    (ht : Ev (0 < target)) (ha : area3.real D * r ^ 2 ≺[b] target) :
    Ev (Light.error F x ≤ target * p ^ 2) := by
  obtain ⟨C, hC, -, hB⟩ := b.uniform (fun q => q ∈ north ∩ D)
    (fun q => ‖f q - code r0 x q‖) (fun _ => p * r) (fun q hq => h.cost q hq)
  have hc : C ≲[b] 1 := b.bound_one.mpr hC
  have hl : Ev ((area3.real D * r ^ 2) * (‖eye‖ * C)^2 ≤ target) := by
    aprice [ha, hc, ht]
  filter_upwards [h.continuous, h.real, h.eq, hd, hf, hB, hl] with _ hs hx he hd hf hb hl
  refine (error_bound hd hs hf hx he (fun q hq => (le_abs_self _).trans (hb q hq))).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right hl (sq_nonneg p))
  rw [mul_pow, mul_pow C, sq_abs]
  exact le_of_eq (by ring)

attribute [local price_def] radius
variable [Sparse] [Years.Dial] [Beacons]

theorem Aimed.quality {p : Hy ℝ} {f : Hy Slice} {a : Hy Axle} (h : Aimed p f a)
    {F : Hy (S3 → Two LorAlg)} (hf : Ev (shows f F)) :
    Ev (error F (aimMode a) ≤ r0 ^ (0.4 : ℝ) * p ^ 2 ∧
      ∃ x : Tune, Tune.real x ∧ error F x ≤ mid⁻¹ * p ^ 2) := by
  obtain ⟨x, hx⟩ := h.tail
  have ha : Ev (0 ≤ area3.real cap ∧ area3.real cap ≤ 512 * (4 * radius)^3) := by
    have hr : Ev (0 < radius ∧ 4 * radius ≤ 1) := by price []
    exact hr.mono fun he => ⟨measureReal_nonneg, area_cap he.1 he.2⟩
  have hb : area3.real cap * radius⁻¹ ^ 2 ≺[bh] r0 ^ (0.4 : ℝ) := by price [ha]
  have ht : mid⁻¹ ≺[b0] 1 := by unfold mid Years.chi; price []
  have hp : Ev (0 < mid⁻¹) := .of_forall (inv_pos.mpr mid_pos)
  filter_upwards [h.near.error (.of_forall m_cap) hf (by price []) hb,
    hx.real,
    hx.error (.of_forall MeasurableSet.univ) hf hp (by aprice [ht, hp])]
    with _ hn hr he
  exact ⟨hn, _, hr, he⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Light
