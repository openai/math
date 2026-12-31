module

public import OAI.Analysis.AsymptoticField.MotionJet.GermDictionary.Definition
import OAI.Analysis.AsymptoticField.MotionJet.GermDictionary.Generators
import OAI.Analysis.AsymptoticField.VectorIdentities
import OAI.Analysis.AsymptoticField.StandardScale.ArchBase
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol
import OAI.Analysis.AsymptoticField.Step
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Tactic.TinyLinarith.SmallLinearGoals


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

noncomputable section

namespace MotionJet.GermDictionary
open Set Metric
open scoped FastCol Matrix
variable [Scale]

namespace Schedule

/-- Use N slots, padded on both sides by N empty slots. -/
def N := cfloor clogN

def L := 3 * N

abbrev Keys := irange 0 (N - 1)

lemma int : N ∈ cInt := cfloor_mem _

lemma huge (n : ℕ) : ↑n ≤ N := by
  rw [N, le_cfloor (natCast_mem cInt n)]
  exact (natCast_lt_clogN n).le

lemma active (n : ℕ) : (n : 𝓡) ∈ Keys :=
  ⟨natCast_mem cInt _, Nat.cast_nonneg _, le_sub_iff_add_le.mpr (by simpa using huge (n + 1))⟩

lemma pos : 0 < N := one_pos.trans_le (by simpa using huge 1)

lemma norm_N : ‖N‖ = 1 :=
  le_antisymm ((norm_mono pos.le (cfloor_le _)).trans_eq norm_clogN)
    (one_le_norm_int int pos.ne')

lemma pos_L : 0 < L := mul_pos (by norm_num) pos

lemma norm_L : ‖L‖ = 1 := by rw [L, norm_mul, norm_ofNat_col, norm_N, one_mul]

/-! ## Assigning slots to buttons on the parameter array -/

open Filter

abbrev Buttons (i : ℕ) := Fin (size i)

def button (i : ℕ) (x : ℝ) : Buttons i :=
  let n := ⌊x + 1 / 2⌋.toNat
  if h : n < size i then ⟨n, h⟩ else ⟨0, by simp [size]⟩

def addr (k : 𝓡) := Ultra.mk fun i => button i (reprSeq k i)

variable {k : 𝓡}

lemma button_represents (hk : k ∈ Keys) {x : RepresentativeSequence ℝ} (hx : Represents x k) :
    RepInt (fun i => (button i (x i)).val) k := by
  let j (i) := ⌊x i + 1 / 2⌋
  have hj : RepInt j k := repInt_round hx hk.1
  apply Represents.congr hj
  have hk' : k < clogN :=
    lt_of_lt_of_le (lt_of_le_of_lt hk.2.2 (sub_lt_self N one_pos)) (cfloor_le _)
  filter_upwards [(RepInt.zero.le_iff hj).mp hk.2.1,
    hj.lt represents_clogN hk'] with i hlo hhi
  have hm : (j i).toNat < size i := by
    rw [← Nat.cast_lt (α := ℤ), Int.toNat_of_nonneg hlo]
    unfold size
    exact_mod_cast hhi.trans (Nat.lt_floor_add_one _)
  dsimp [j] at *
  simp only [button, dite_eq_left hm, Int.toNat_of_nonneg hlo]

lemma inj : InjOn addr Keys :=
  fun _ hk _ hl h =>
    ((button_represents hk (represents_reprSeq _)).eq_iff
      (button_represents hl (represents_reprSeq _))).mpr <|
      (Ultra.mk_eq_mk.mp h).mono fun _ h => congrArg (fun x => (x.val : ℤ)) h

lemma ni_addr : NearlyInternalOn addr Keys :=
  ⟨button, fun _ _ hk hx => Ultra.represents_iff.mpr <| Ultra.mk_eq_mk.mpr <|
    (((button_represents hk hx).eq_iff (button_represents hk (represents_reprSeq _))).mp rfl).mono
      fun _ h => Fin.ext (Int.ofNat_inj.mp h)⟩

def readKey (q : Q) (k : 𝓡) : 𝓡 := cget q (addr k)

lemma unit (hk : k ∈ Keys) :
    ∃ q, ‖q‖ ≤ 1 ∧ readKey q k = 1 ∧ ∀ j ∈ Keys, j ≠ k → readKey q j = 0 := by
  classical
  let h := represents_reprSeq (addr k)
  refine ⟨cbasis (addr k), (norm_cbasis _).le,
    Represents.eq (h.cbasis.cget h) (by simpa using Represents.one), ?_⟩
  intro j hj hne
  have he : Ev i, reprSeq (addr j) i ≠ reprSeq (addr k) i :=
    ultra.eventually_not.mpr fun h => hne <| inj hj hk <| by
      simpa [Ultra.mk_reprSeq] using Ultra.mk_eq_mk.mpr h
  exact Represents.eq (h.cbasis.cget (represents_reprSeq _))
    (Represents.zero.congr (he.mono fun _ h => by simp [h]))

/-! ## Unit pulses -/

def a (j : 𝓡) := -1 - 3 * j
def r := 3 * L

def pulse (j t) := r * stepDot (a j + r * t)

lemma regular_step (j) : Regular (fun t => stepDot (a j + r * t)) :=
  regular_stepDot.after (by fun_prop)

lemma regular_pulse (j) : Regular (pulse j) :=
  (RegularOn.const _).mul (regular_step j)

lemma jetNorm_pulse (j t) : JetBound (closedBall 0 1) (pulse j) t 1 := by
  have nr : ‖r‖ = 1 := by rw [r, norm_mul, norm_ofNat_col, norm_L, one_mul]
  refine ((JetBound.const _).mul ((jetNorm_stepDot _).comp_affine_one _ _ ?_)).mono (by simp [nr])
  simp [MapsTo, norm_mul, nr]

variable {j t : 𝓡}

lemma hit (h : pulse j t ≠ 0) : L * t - j ∈ Ioo (1 / 3) (2 / 3) := by
  obtain ⟨lo, hi⟩ := not_not.mp (mt stepDot_silent (right_ne_zero_of_mul h))
  rw [a, r, mul_assoc] at lo hi
  constructor <;> tiny_linarith

lemma toss (hk : k ∈ Keys) (x : AsymptoticVector3) :
    intervalIntegral 0 1 (fun t => pulse (N + k) t • x) = x := by
  refine (intervalIntegral_clm ((regular_pulse _).ni.mono (subset_univ _))
    (.toSpanSingleton 𝓡 x)).trans ?_
  suffices e : intervalIntegral 0 1 (pulse (N + k)) = 1 by simp [e]
  refine (intervalIntegral_const_mul ((regular_step _).ni.mono (subset_univ _)) r).trans ?_
  rw [← smul_eq_mul]
  simp_rw [mul_comm r]
  rw [intervalIntegral_affine (regular_stepDot.ni.mono (subset_univ _)),
    stepDot, intervalIntegral_dirDerivWithin regular_cstep, zero_mul,
    add_zero, one_mul, a, r, L, cstep_one_of_one_le, cstep_zero_of_nonpos, sub_zero, one_smul]
  · tiny_linarith [hk.2.1, pos]
  · tiny_linarith [hk.2.2, pos]

lemma unique (hj : j ∈ cInt) (ht : L * t - j ∈ Icc 0 1)
    (hk : k ∈ cInt) (h : pulse k t ≠ 0) : j = k := by
  obtain ⟨_, _⟩ := ht
  obtain ⟨_, _⟩ := hit h
  exact cInt_eq hj hk (abs_lt.mpr ⟨by tiny_linarith, by tiny_linarith⟩)

/-! ## Synthesis -/

def gain (t k) (q : Q) := pulse (N + k) t * readKey q k

def kick (q : Q) (z : 𝓡 × AsymptoticVector3) (k : 𝓡) :=
  gain z.1 k q • Whistle.play k z.2

def device : Engine where
  L := L
  P j := Whistle.p (j - N)
  v q t x := isum 0 (N - 1) (kick q (t, x))

lemma joint {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}
    {q : X → Q} {z : X → 𝓡 × AsymptoticVector3} {k : X → 𝓡}
    (hq : NearlyInternalOn q S) (hz : NearlyInternalOn z S)
      (hk : NearlyInternalOn k S) (hm : MapsTo k S Keys) :
    NearlyInternalOn (fun x => kick (q x) (z x) (k x)) S := by
  have ha : NearlyInternalOn (fun x => a (N + k x) + r * (z x).1) S := by unfold a; fun_prop
  have hp := (NearlyInternalOn.const r).mul (regular_stepDot.ni.after ha)
  have hv := ni_cget.after (hq.prod (ni_addr.comp hk hm))
  have hb := Whistle.ni.after (hz.snd.prod hk)
  exact (hp.mul hv).smul hb

lemma smooth (q) : Regular (Function.uncurry (device.v q)) ∧
    ∀ z, JetBound (closedBall 0 1) (Function.uncurry (device.v q)) z ‖q‖ := by
  have jet (z k) : JetBound (closedBall 0 1) (fun z => kick q z k) z ‖q‖ := by
    refine ((((jetNorm_pulse _ _).comp_fst ?_).mul (.const _)).smul
      ((Whistle.jetNorm _ _).comp_snd ?_)).mono (by rw [one_mul, mul_one]; exact norm_cget_le ..)
    all_goals
      rintro v hv
      simp only [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hv ⊢
    exacts [hv.1, hv.2]
  obtain ⟨hr, hj⟩ := regularOn_cjet_isum (U := univ) (a := 0) (b := N - 1) (f := kick q)
    ⟨closedBall_mem_nhds _ one_pos, by simp⟩
    (joint (NearlyInternalOn.const q) NearlyInternalOn.id.fst NearlyInternalOn.id.snd
      (fun _ h => h.2))
    (fun k _ => (((regular_pulse _).after RegularOn.id.fst).mul (.const _)).smul
      ((Whistle.reg _).after RegularOn.id.snd))
    (fun _ _ _ _ => jet ..)
  rw [isize_zero int pos.le, norm_N, one_mul] at hj
  exact ⟨hr, fun z => hj _ (mem_univ _)⟩

lemma reaches (n : ℕ) : ∃ q, ‖q‖ ≤ 1 ∧ device.output q = Whistle.play n := by
  obtain ⟨q, hq, ho, hz⟩ := unit (active n)
  refine ⟨q, hq, ?_⟩
  funext x
  have hs (t) : device.v q t x = pulse (N + n) t • Whistle.play n x :=
    (isum_eq_single (active n) (fun j hj hn => by simp [kick, gain, hz j hj hn])).trans
      (by simp [kick, gain, ho])
  unfold Engine.output
  simp_rw [hs]
  exact toss (active n) _

/-- Solo whistle at any time. -/
lemma solo (t) : ∃ k ∈ Keys, ∀ q, device.v q t = fun x => gain t k q • Whistle.play k x := by
  suffices hm : ∃ k ∈ Keys, ∀ j ∈ Keys, j ≠ k → pulse (N + j) t = 0 by
    obtain ⟨k, hk, hz⟩ := hm
    exact ⟨k, hk, fun _ => funext fun _ => isum_eq_single hk
      (fun j hj hn => by simp [kick, gain, hz j hj hn])⟩
  by_cases h : ∃ k ∈ Keys, pulse (N + k) t ≠ 0
  · obtain ⟨k, hk, h⟩ := h
    obtain ⟨_, _⟩ := hit h
    refine ⟨k, hk, fun j hj hne => by_contra fun h' => ?_⟩
    exact hne (add_left_cancel (unique (cInt.add_mem int hk.1)
      ⟨by tiny_linarith, by tiny_linarith⟩ (cInt.add_mem int hj.1) h').symm)
  · push Not at h
    exact ⟨_, active 0, fun j hj _ => h j hj⟩

lemma spec : device.Spec where
  L_int := cInt.mul_mem (by norm_num) int
  L_pos := pos_L
  L_norm := norm_L
  ni_P := Whistle.ni_p.after (NearlyInternalOn.id.sub (NearlyInternalOn.const N))
  projector _ _ := Whistle.idem _
  trace _ _ := Whistle.trace _
  bound _ _ := Whistle.bounded _
  ni := NearlyInternalOn.isum (f := fun p : Q × 𝓡 × AsymptoticVector3 => kick p.1 p.2)
    (joint NearlyInternalOn.id.fst.fst NearlyInternalOn.id.fst.snd NearlyInternalOn.id.snd
      (fun _ h => h.2))
  add q q' t x := by
    obtain ⟨_, _, e⟩ := solo t
    simp [e, gain, readKey, cget_add, mul_add, add_smul]
  smul c q t x := by
    obtain ⟨_, _, e⟩ := solo t
    simp only [e, gain, readKey, cget_smul, smul_eq_mul]
    rw [← mul_smul, mul_left_comm]
  reg q := (smooth q).1
  jetNorm q := (smooth q).2
  div q t x := by
    obtain ⟨_, _, e⟩ := solo t
    rw [e, cdiv_smul_post, Whistle.divergence, smul_zero]
  supp {q t x} h := by
    obtain ⟨k, hk, e⟩ := solo t
    rw [e, smul_ne_zero_iff] at h
    refine ⟨lt_of_not_ge (fun hx => h.2 (Whistle.silent k hx)), ?_⟩
    obtain ⟨_, _⟩ := hit (left_ne_zero_of_mul h.1)
    constructor <;> apply lt_of_mul_lt_mul_left _ pos_L.le <;> tiny_linarith
      [show L = 3 * N from rfl, hk.2.1, hk.2.2]
  slot {j} hj {t} ht {q x} h := by
    obtain ⟨k, hk, e⟩ := solo t
    rw [e, smul_ne_zero_iff] at h
    have hp := left_ne_zero_of_mul h.1
    rw [unique hj.1 ht (cInt.add_mem int hk.1) hp]
    exact hit hp
  shear {j} hj {t} ht q {x} hx := by
    obtain ⟨k, hk, e⟩ := solo t
    rw [e]
    by_cases h : gain t k q = 0
    · simp [h]
    have hp : device.P j = Whistle.p k := by
      change Whistle.p (j - N) = _
      rw [unique hj.1 ht (cInt.add_mem int hk.1) (left_ne_zero_of_mul h), add_sub_cancel_left]
    rw [hp, Matrix.mulVec_smul]
    obtain ⟨ha, hb⟩ := Whistle.shear k hx
    simp [ha, hb]

end Schedule

/-- The dictionary works. -/
public theorem good : Good d :=
  Classical.epsilon_spec (p := Good)
    ⟨_, Whistle.fills Schedule.spec Schedule.reaches⟩

end MotionJet.GermDictionary

end

end OAI.Analysis.AsymptoticField
