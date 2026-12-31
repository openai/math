module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.ProcessorSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.TerminalSpec
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Machine
import OAI.MathematicalPhysics.NewtonianGravity.NC.LateCore
import OAI.MathematicalPhysics.NewtonianGravity.NC.List
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Three.Buffers
import OAI.MathematicalPhysics.NewtonianGravity.NC.At
import OAI.MathematicalPhysics.NewtonianGravity.NC.RunsQ

/-!
# Extracting bit algorithms (§T(iii))

The encounter theorem uses contextual predictors which work very well
for composition. Here are direct computational corollaries, in terms of
the supplied operands, a consistent answer, machine steps and space.
Importantly, on the predicted ranges **all** real inputs have polynomial-length
approximants of the necessary accuracy.

* Terminal and action-unit predictions:
  `Terminal.Works.answers`, `ChartsSpec.answers`.
* Placements: `CK.CoarseSpec.answers`, `CK.PlaceSpec.answers`.
* Decoding: `BusDecode.answers`, `BusDecode.answers_rep`
  (`repData_spec` for representative convention).

For example if `h : t.Works S k a K`,
`h.answers.answers q hq 2` gives an algorithm for `h.predict` at
precision q (in its permitted range), with additional input a word
of bit length ≤ (n+2)² encoding a vector within L^{−(q+100)}.
When inspecting theorem types, one can use `set_option pp.proofs true`
to show the argument of `AnswersFor`.

We use the project's encoding and coordinate conventions (`code`, `unword`).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter NC

variable {A E F : Type} [Encode A]
variable [gE : NormedAddCommGroup E] [sE : NormedSpace ℝ E] [cE : Coord E]
variable [gF : NormedAddCommGroup F] [sF : NormedSpace ℝ F] [cF : Coord F]

/-- Ordinary bit algorithm for numerical answers with exact operands.

Whenever `R n a y`, `a` is a valid operand and `y` a target. For all sufficiently
large size indices n and all valid operands, the reply is suitable to accuracy p
for every associated target, and its bits come from a fixed machine. Space and
time at rate r; input and output bit lengths and permitted read addresses
polynomial in n. No claims on invalid input.

Here and below we specify bit ranges; words are zero-padded.
-/
def Answers (r p : ℝ) (R : ℕ → A → F → Prop) : Prop :=
  ∃ (M : Machine) (d k j : ℕ) (reply : ℕ → A → RWord),
    ∀ s : ℝ, r < s →
      ∀ᶠ n in atTop, ∀ a y, R n a y →
        (code a).size ≤ (n + 2) ^ d ∧
        dist y (unword F (reply n a)) ≤ scaleL n ^ (-p) ∧
        (code (reply n a)).size ≤ (n + 2) ^ k ∧
        ∀ i, i < (n + 2) ^ k → ∃ space ≤ ⌊s * n⌋₊, ∃ steps ≤ 2 ^ ⌊s * n⌋₊,
          M.InTime (code a).testBit space (Set.Iio ((n + 2) ^ j))
            (M.init n i 0) ((code (reply n a)).testBit i) steps

section
-- Infer structures from the task instead of separately synthesizing them.
variable {gE sE cE gF sF cF}

/-- Answers for all the powers and at the rate in a `Predict` claim.
Inputs are the discrete operand plus a word supplying the numerical inputs.
Choose its polynomial length bound at least n²
to cover the guarantee of existence; the required input accuracy power
is requested power q plus d as in that claim.

Use the predictor argument just to designate the task (so all parameters,
even the coordinate choices, are inferred from it). -/
structure AnswersFor
    {r p d : ℝ} {R : ℕ → A → E → F → Prop} (_ : Predict r p d R) : Prop where
  available (q : ℝ) : ∀ᶠ n in atTop, ∀ a x y, R n a x y →
    ∃ w, (code w).size ≤ n ^ 2 ∧ dist x (unword E w) ≤ scaleL n ^ (-(q + d))
  answers (q : ℝ) (hq : q ∈ Set.Icc 0 p) (u : ℕ) :
    Answers r q (fun n (z : A × RWord) y =>
      (code z.2).size ≤ (n + 2) ^ u ∧
      ∃ x, R n z.1 x y ∧ dist x (unword E z.2) ≤ scaleL n ^ (-(q + d)))

end

/-! ## Extraction -/

private theorem extract {r p : ℝ} {R : ℕ → A → F → Prop}
    (alg : PredictA r p R) (hr : 0 ≤ r)
    (small : ∀ {ι : Type} {l : Filter ι} {n : ι → ℕ} {a : ι → A} {y : ι → F},
      Tendsto n l atTop → (∀ᶠ i in l, R (n i) (a i) (y i)) →
      NC.IsPoly l n (fun i => (code (a i)).size)) :
    Answers r p R := by
  -- Context over all valid operands with hidden target.
  let l := wide atTop (fun n => {z : A × F | R n z.1 z.2})
  have big : Tendsto Prod.fst l atTop := wide_fst
  have mem : ∀ᶠ i in l, R i.1 i.2.1 i.2.2 := wide_mem
  let C : Ctx (ℕ × A × F) :=
    ⟨Prod.fst, l, fun i => code i.2.1, small big mem⟩
  obtain ⟨d, hd⟩ := C.small
  obtain ⟨w, runs, approx⟩ := alg (C := C) big (.of_encode .inp) mem
  -- Reply depends only on n and operand, by determinism.
  obtain ⟨S, hS, loc⟩ := runs.local
  have : Function.FactorsThrough (fun i : S => w i) (fun i => (i.val.1, i.val.2.1)) :=
    fun i j e => loc i i.property j j.property (Prod.mk.inj e).1
      (congrArg code (Prod.mk.inj e).2)
  obtain ⟨reply, eq⟩ := (Function.factorsThrough_iff _).mp this
  -- Machine resource bounds.
  rw [Runs, Computes] at runs
  obtain ⟨M, k, j, cost, rate, correct⟩ := runs
  refine ⟨M, d, k, j, fun n a => reply (n, a), fun s hs => ?_⟩
  have time := (M.timeout_rate rate).eventually_lt_mul big ((max_eq_right hr).trans_lt hs)
  have ev := (hd.and approx).and (correct.and (time.and (eventually_mem_set.mpr hS)))
  refine (eventually_wide.mp ev).mono fun n hn a y valid => ?_
  obtain ⟨⟨len, he⟩, ⟨hsz, bit⟩, bound, member⟩ := hn (a, y) valid
  have hw : w (n, a, y) = reply (n, a) := congrFun eq ⟨_, member⟩
  dsimp only
  rw [← hw]
  refine ⟨len, he, hsz, fun i hi => ?_⟩
  obtain ⟨steps, hsteps, hle⟩ := (bit i hi).inTime
  have t := Nat.le_floor bound.le
  exact ⟨_, le_trans (Nat.le_add_right _ _) t, steps,
    hle.trans (Nat.pow_le_pow_right (by decide) t), hsteps⟩

/-! ## Short approximants -/

private theorem scalarWord (l : ℕ) (B : ℕ) (hB : B = 2 ^ l) (x : ℝ) (hx : ‖x‖ ≤ B) :
    ∃ q : ℤ × ℕ, (code q).size ≤ 2 * (2 * l + 3) ∧ dist x (q.1 / (q.2 : ℝ)) ≤ (B : ℝ)⁻¹ := by
  have h : (1 : ℝ) ≤ B := Nat.one_le_cast.mpr (hB ▸ Nat.two_pow_pos _)
  let z := ⌊x * B⌋
  have lo : (z : ℝ) ≤ x * B := Int.floor_le _
  have hi : x * B < (z : ℝ) + 1 := Int.lt_floor_add_one _
  have bound : z.natAbs ≤ 2 ^ (2 * l + 1) := by
    rw [pow_succ, mul_comm 2 l, pow_mul, ← hB, ← Nat.cast_le (α := ℝ)]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    est [lo, hi, hx, h]
  refine ⟨(z, B), (size_code_pair ..).trans (Nat.mul_le_mul_left _ (max_le ?_ ?_)), ?_⟩
  · exact (size_code_int z).trans (Nat.succ_le_succ
      ((Nat.size_le_size bound).trans Nat.size_pow.le))
  · rw [code_nat, hB, Nat.size_pow]
    omega
  · change dist x ((z : ℝ) / B) ≤ _
    est [lo, hi, h]

private theorem enoughBits (d k : ℕ) :
    ∀ᶠ n in atTop, 2 * (d * (2 * (2 * (n * k) + 3) + 1)) ≤ n ^ 2 := by
  filter_upwards [eventually_ge_atTop (2 * d * (4 * k + 7)), eventually_ge_atTop 1] with n h hn
  calc
    _ ≤ 2 * (d * (2 * (2 * (n * k) + 3 * n) + n)) := by gcongr; omega
    _ = (2 * d * (4 * k + 7)) * n := by ring
    _ ≤ n ^ 2 := (Nat.mul_le_mul_right n h).trans_eq (sq _).symm

private theorem shortWord (p : ℝ) :
    ∀ᶠ n in atTop, ∀ x : E, ‖x‖ ≤ scaleL n ^ 10 →
      ∃ w, (code w).size ≤ n ^ 2 ∧ dist x (unword E w) ≤ scaleL n ^ (-p) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max 11 (p + 1))
  let e := Coord.e E
  have large (c : ℝ) : ∀ᶠ n in atTop, c ≤ scaleL n :=
    scaleL.tendsto.eventually (eventually_ge_atTop c)
  filter_upwards [large ‖e.toContinuousLinearMap‖, large ‖e.symm.toContinuousLinearMap‖,
    enoughBits (Coord.d E) k] with n hf hb hbits x hx
  let B := 2 ^ (n * k)
  have hB : (B : ℝ) = scaleL n ^ k := by simp only [B, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
  have h : 1 ≤ scaleL n := one_le_pow₀ one_le_two
  have he : ‖e x‖ ≤ (B : ℝ) := by
    refine (e.toContinuousLinearMap.le_of_opNorm_le_of_le hf hx).trans ?_
    rw [hB, ← pow_succ']
    exact pow_le_pow_right₀ h (by exact_mod_cast (le_max_left ..).trans hk.le)
  choose q len ok using fun i =>
    scalarWord (n * k) B rfl (e x i) ((norm_le_pi_norm (e x) i).trans he)
  refine ⟨List.ofFn q, (size_code_list_le (w := 2 * (2 * (n * k) + 3)) ?_).trans ?_, ?_⟩
  · rintro z hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    exact len i
  · rw [List.length_ofFn]
    exact hbits
  · have lim : scaleL n * (B : ℝ)⁻¹ ≤ scaleL n ^ (-p) := by
      have h' := zero_lt_one.trans_le h
      have r := Real.rpow_le_rpow_of_exponent_le h (show (1 : ℝ) - k ≤ -p by est [hk])
      rw [Real.rpow_sub h', Real.rpow_one, Real.rpow_natCast, ← hB, div_eq_mul_inv] at r
      exact r
    rw [unword]
    conv_lhs => lhs; rw [← e.symm_apply_apply x]
    refine (e.symm.toContinuousLinearMap.dist_le_opNorm ..).trans
      ((mul_le_mul hb ?_ dist_nonneg (zero_le_one.trans h)).trans lim)
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    simp only [List.getElem?_ofFn, dite_eq_left i.isLt]
    exact ok i

/-! ## Prediction on real arguments -/

private theorem smallProd {B ι : Type} [Encode B] {l : Filter ι} {n : ι → ℕ} {z : ι → A × B}
    (ha : NC.IsPoly l n (fun i => (code (z i).1).size))
    (hb : NC.IsPoly l n (fun i => (code (z i).2).size)) :
    NC.IsPoly l n (fun i => (code (z i)).size) :=
  ((NC.IsPoly.const 2).mul (ha.max hb)).mono <| .of_forall fun _ => size_code_pair ..

variable {D : Dim} {k : Knobs}
variable {gE sE cE gF sF cF}

private theorem extractReal {R : ℕ → Setting D → E → F → Prop} {r p d : ℝ}
    (alg : Predict r p d R) (hr : 0 ≤ r)
    (range : ∀ᶠ n in atTop, ∀ s x y, R n s x y → s.Fits k n ∧ ‖x‖ ≤ scaleL n ^ 10) :
    AnswersFor alg where
  available q :=
    (range.and (shortWord (E := E) (q + d))).mono fun _ ⟨b, app⟩ _ x _ h => app x (b _ _ _ h).2
  answers q hq u := by
    refine extract ?_ hr ?_
    · intro ι C z y big runs valid
      obtain ⟨x, hx⟩ := Filter.skolem.mp (valid.mono fun _ => And.right)
      exact alg.approx q hq.1 hq.2 big runs.fst ⟨_, runs.snd, hx.mono (fun _ => And.right)⟩
        (hx.mono fun _ => And.left)
    · intro ι l n z y big valid
      refine smallProd (Setting.poly (k := k) ?_) ⟨u, valid.mono (fun _ => And.left)⟩
      exact ((big.eventually range).and valid).mono fun _ ⟨b, _, _, h, _⟩ => (b _ _ _ h).1

/-! ## The encounter algorithms -/

variable {S : Setup D} {j : ℝ} {K : D.Env} {m : ℕ}

/-- Action unit S and derivatives. -/
theorem ChartsSpec.answers {ch}
    (h : ChartsSpec S k j m ch) (hK : Dim.Bounded S.idx K) :
    AnswersFor (h.predict K hK) := by
  obtain ⟨B, hB⟩ := hK.compact.exists_bound_of_continuousOn continuousOn_id
  refine extractReal (k := k) _ (k.lo_pos _).le ?_
  filter_upwards [((tendsto_pow_atTop (by decide : 10 ≠ 0)).comp scaleL.tendsto).eventually
    (eventually_ge_atTop B)] with n hn s x y hx
  obtain ⟨hp, hb⟩ := max_le_iff.mp ((hB _ hx.2.1.mem).trans hn)
  exact ⟨hx.1.fits, max_le ((norm_snd_le _).trans hp) hb⟩

namespace Terminal

variable {t : Terminal D} {a : Two.Final.Access D.d}

/-- Terminal prediction and derivatives. -/
theorem Works.answers (h : t.Works S k a K) :
    AnswersFor h.predict :=
  extractReal _ (k.lo_pos _).le <|
    h.input.mono fun _ b _ _ _ hx => ⟨hx.1.config.fits, b _ _ _ hx⟩

end Terminal

private theorem smallFinite {ι : Type} [Finite A] {l : Filter ι} {n : ι → ℕ} {a : ι → A} :
    NC.IsPoly l n (fun i => (code (a i)).size) := by
  obtain ⟨b, hb⟩ := (Set.finite_range (fun z : A => (code z).size)).bddAbove
  exact (NC.IsPoly.const b).mono (.of_forall fun i => hb (Set.mem_range_self (a i)))

namespace CK

/-- Coarse placements even on dummy words. -/
theorem CoarseSpec.answers {centers coarse} (h : CoarseSpec (D := D) centers coarse) (p : ℝ) :
    Answers 0 p (fun n (z : Header D × Side) y => z.1.Fits n ∧ y = coarse n z.1 z.2) := by
  refine extract ?_ le_rfl ?_
  · intro ι C z y _ runs valid
    exact ((h.runs_coarse .self .n runs.fst.up runs.snd.up).approx p).congr
      (valid.mono fun _ v => v.2.symm)
  · intro ι l n z y _ valid
    exact smallProd (Header.poly (valid.mono fun _ => And.left)).poly smallFinite

/-- Full placements even on dummy words. -/
theorem PlaceSpec.answers {centers r} (h : PlaceSpec (D := D) k centers r) (p : ℝ) :
    Answers 0 p (fun n (z : Setting D × Side) y => z.1.Fits k n ∧ y = r.full n z.1 z.2) := by
  refine extract ?_ le_rfl ?_
  · intro ι C z y _ runs valid
    exact ((h.runs_full .self .n runs.fst.up runs.snd.up).approx p).congr
      (valid.mono fun _ v => v.2.symm)
  · intro ι l n z y _ valid
    exact smallProd (Setting.poly (valid.mono fun _ => And.left)) smallFinite

end CK

/-- Decoding normalized data. -/
theorem BusDecode.answers {bus} (h : BusDecode S k j m bus) (hK : Dim.Bounded S.idx K)
    (c : ℝ) (hc : 1 ≤ c) :
    Answers k.req k.PM (DecodeQuery S k j m bus K c) := by
  refine extract (h.predict K hK c hc) (k.lo_pos _).le ?_
  intro ι l n z p big valid
  refine smallProd (Setting.poly (valid.mono fun _ v => v.1.fits)) (smallProd ?_ smallFinite)
  refine (NC.IsPoly.self.pow 2).mono ?_
  filter_upwards [big.eventually (h.size K hK), valid] with i b ⟨ready, _, _, _, near, eq, _⟩
  rw [eq]
  exact b _ ready _ _ _ near

/-! ## Decoding also to a specified similarity representative -/

open scoped Topology

/-- NC-analytic postprocessing on a compact range. Compose in contextual form,
with Lipschitz control on approximate data. `ans` is used only for the input length bound. -/
private theorem post {r p : ℝ} {R : ℕ → A → E → Prop} (alg : PredictA r p R)
    (ans : Answers r p R) (hr : 0 ≤ r) (hp : 1 ≤ p)
    {J : Set (ℝ × E)} (cmp : IsCompact J)
    (rng : ∀ n a x, R n a x → ((scaleL n)⁻¹, x) ∈ J)
    (f : ℝ × E → F) (hf : ∀ z ∈ J, NCAt f z) :
    Answers r (p - 2) (fun n a y => ∃ x, R n a x ∧ y = f ((scaleL n)⁻¹, x)) := by
  refine extract ?_ hr ?_
  · intro ι C a y big runs valid
    let L i := scaleL (C.n i)
    have t : Tendsto L C.l atTop := scaleL.tendsto.comp big
    obtain ⟨x, hx⟩ := Filter.skolem.mp valid
    obtain ⟨w, hw, e⟩ := alg big runs (hx.mono fun _ => And.left)
    let z i := ((L i)⁻¹, x i)
    let v i := ((L i)⁻¹, unword E (w i))
    have mem : ∀ᶠ i in C.l, z i ∈ J := hx.mono fun _ hi => rng _ _ _ hi.1
    have ran : RunsR (.rate r) C v :=
      (RunsQ.runsR (by unfold L scaleL; nc)).pair (.unword hw)
    have err : ∀ᶠ i in C.l, dist (v i) (z i) ≤ L i ^ (-p) :=
      e.mono fun i hi => by
        rw [dist_comm, Prod.dist_eq]
        exact max_le ((dist_self _).le.trans (dist_nonneg.trans hi)) hi
    have small : Tendsto (fun i => dist (z i) (v i)) C.l (𝓝 0) :=
      squeeze_zero' (.of_forall fun _ => dist_nonneg)
        (err.mono fun _ h => (dist_comm ..).trans_le h)
        ((scaleL.tendsto_zero (neg_lt_zero.mpr (zero_lt_one.trans_le hp))).comp big)
    have lands := ((Lands.of_mem cmp mem).congr_dist small).tendsto_nhdsSet
    refine ((NCAt.runsR_compact cmp hf ran lands).approx _).of_dist big ?_
    have := Coord.finiteDimensional E
    have := Coord.finiteDimensional F
    have := FiniteDimensional.complete ℝ F
    obtain ⟨C₀, -, δ, hδ, lip⟩ := lip_buffer cmp (fun z hz => (hf z hz).1)
    filter_upwards [t.eventually (eventually_ge_atTop C₀), small.eventually (ge_mem_nhds hδ),
      mem, err, hx] with i hc hs hm he hx
    rw [hx.2]
    calc
      _ ≤ _ := lip _ hm _ ((dist_comm ..).trans_le hs)
      _ ≤ L i * L i ^ (-p) := mul_le_mul hc he dist_nonneg (by unfold L; positivity)
      _ = L i ^ (-(p - 2 + 1)) := by
        rw [show -(p - 2 + 1) = 1 + -p by ring, Real.rpow_add (by unfold L; positivity),
          Real.rpow_one]
  · intro ι l n a y big valid
    obtain ⟨_, d, _, _, _, h⟩ := ans
    exact ⟨d, ((big.eventually (h _ (lt_add_one _))).and valid).mono fun _ ⟨b, _, v, _⟩ =>
      (b _ _ v).1⟩

open Dim

/-- Representative data as a function of inverse scale and normalized record:
masses, energy and base. -/
noncomputable def repData (I : D.Idx) (x : ℝ × D.CF) :=
  let r := x.1
  let p := x.2
  let s := p.refSpinor
  (p.w.mass I, (p.inputs I (r, r • 1, r) s).e, p.base I s)

/-- This really is recovery up to rotation and Newtonian similarity;
frame identity and unit speed convention (c=1). -/
theorem repData_spec (I : D.Idx) (n : ℕ) (w : D.Weights) (e : ℝ) (b : D.Base)
    (h : (D.physical n w e).Good I b) :
    let y := repData I ((scaleL n)⁻¹, (D.physical n w e).cf I b)
    y.2.2.2.frame = 1 ∧ (D.physical n w y.2.1).c I y.2.2.1 = 1 ∧
    ∃ g : D.Symmetry, g.Diag ∧ y = (w.mass I, g.energy * e, g.base b) := by
  let θ := D.physical n w e
  let p := θ.cf I b
  have hp : p.Good := h.good_cf
  refine ⟨hp.frame_refSpinor,
    (hp.c_inputs I θ.1 hp.refSpinor_ne_zero).trans hp.c_refSpinor, ?_⟩
  obtain ⟨g, hd, hs⟩ := D.exists_spinor h.spin hp.refSpinor_ne_zero
  refine ⟨g, hd, Prod.ext rfl ?_⟩
  have hb := h.symmetry g
  have eq := h.cf_symmetry g hd
  change (g.base b).2 = _ at hs
  have i := hb.inputs_cf
  have u := hb.base_cf
  rw [eq, hs] at i u
  exact Prod.ext (congrArg Inputs.e i) u

open scoped FastNormed FastBox FastBoxCLM FastCoord in
set_option maxSynthPendingDepth 3 in
private theorem nc_repData (I : D.Idx) (x : ℝ × D.CF) (h : x.2.Good) :
    NCAt (repData I) x := by
  have r := (NCAt.id (x := x)).fst
  have p := (NCAt.id (x := x)).snd
  have ps := h.ncAt_refSpinor.fun_comp p
  have pair := p.fst.snd.pair p.snd.fst
  have mass := (h.pos.ncAt_mass I).fun_comp (x := x) pair
  have base := (h.ncAt_base I h.refSpinor_ne_zero).fun_comp (x := x) (p.pair ps)
  have field : NCAt (fun x => ((x.1, x.1 • 1, x.1) : D.Field)) x :=
    r.pair ((r.smul (by nc)).pair r)
  have inp := (h.ncAt_inputs I _ h.refSpinor_ne_zero).fun_comp (x := x) (p.pair (field.pair ps))
  exact mass.pair (inp.snd.snd.pair base)

/-- Decoding to masses, representative energy and base; see `repData_spec`. -/
theorem BusDecode.answers_rep {bus} (h : BusDecode S k j m bus) (hK : Bounded S.idx K)
    (c : ℝ) (hc : 1 ≤ c) :
    Answers k.req (k.PM - 2) (fun n a y =>
      ∃ p, DecodeQuery S k j m bus K c n a p ∧ y = repData S.idx ((scaleL n)⁻¹, p)) := by
  let data (x : D.Inputs × D.Base) := (x.1.lam, x.1.cf S.idx x.2)
  have cont : ContinuousOn data K := fun x hx =>
    ((continuous_fst.fst.fst.continuousAt).prodMk
      (hK.good x hx).ncAt_cf.1.continuousAt).continuousWithinAt
  refine post (h.predict K hK c hc) (h.answers hK c hc) (k.lo_pos _).le (k.one_le_hi _)
    (hK.compact.image_of_continuousOn cont) ?_ _ ?_
  · rintro n a _ ⟨_, _, _, _, near, _, rfl, _⟩
    exact ⟨_, near.mem, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact nc_repData _ _ (hK.good x hx).good_cf

end OAI.MathematicalPhysics.NewtonianGravity.Three
