module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelExtra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstPost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelFilter -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcAttain

-- internal

/-!
# Splitting slow mail into packets

Proof of `split_mail` at the bottom. Throughout, messages may form an
internal family.

* Significant axial frequencies have magnitude of order 0, using all
  the primitives. By saturation (`Wide`), enclose these magnitudes
  uniformly in a single subpower range.
* `Choir`: choose tones (geometric progression); narrow windows
  around these and their negatives sum to 1 on the desired range.
* By saturation again (`Room`), choose a subpower parcel width,
  sufficient for spatial support and kernel localization.
* `piece`: filter the message around each **negative** frequency.
  This produces a packed profile: the frequency window induces the
  required narrowness.
* `twice_chorus`: summing twice their real parts recovers the message
  modulo dust (conjugating reflects the window).
* `send`: correct for the residual and seal, yielding caged profiles
  and exact summation. All slow parcels have definitionally the same
  cage and cutoff (given the width), regardless of tone.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open Set Filter Topology

open Ep (K H)

-- begin internal

open Net Gauge Parcel PO

namespace Mail
open scoped Sat.Tactic

abbrev Msg := X 3 → X 2
abbrev C := Fin 2 → ℂ

def embed : X 2 →L[ℝ] C := ContinuousLinearMap.pi
  fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

/-! ## Frequency support from arbitrary primitives -/

structure Light (f : ℋ Msg) : Prop where
  sym (x : ℋ (X 3)) : K.g.Sym ⊤ f x 1 1
  small (x : ℋ (X 3)) (h : ¬ Ev (f x = 0)) :
    K.Bd 0 x ∧ K.Lo 0 (X.tail x)

variable {f : ℋ Msg}

theorem primitive (hf : LeanMail f) (j : ℕ) :
    ∃ g : ℋ Msg, Light g ∧ Ev (pds (List.replicate j 0) g = f) := by
  obtain ⟨g, r, he, hg, hr, h⟩ := hf j
  refine ⟨g, ⟨hg, fun x hx => ?_⟩, he⟩
  rw [← Ev.not_iff] at hx
  have z : Ev (1 ≤ r ∧ ‖x‖ ≤ r ∧ r⁻¹ ≤ ‖X.tail x‖) := by
    evt [h, hx]; exact ⟨h.1, h.2 x hx⟩
  simp only [Ev.and_iff] at z
  constructor <;> dust [hr, z]

theorem light (hf : LeanMail f) : Light f := by
  obtain ⟨g, hg, he⟩ := primitive hf 0
  change Ev (g = f) at he
  refine ⟨fun x => (hg.sym x).congr ?_, fun x hx => hg.small x ?_⟩
  · evt [he]; rw [he]
  intro h
  apply hx
  evt [he, h]
  rw [← he, h]

def ink (f : Msg) : X 3 → C := embed ∘ f

theorem Light.sym_ink (hf : Light f) (x : ℋ (X 3)) : K.g.Sym ⊤ (ink f) x 1 1 :=
  (hf.sym x).clm embed

section
variable [Epoch] {k : ℋ Key}

theorem Light.sample (hf : Light f) : Sample (ink f) 1 := by
  refine ⟨fun x => (hf.sym_ink x).cost (fun i => ?_), fun i x hx => ?_⟩
  · simp only [Pi.one_apply]; dust [p_pos]
  have hz : Ev (f x = 0) := by
    by_contra h
    have e : Ev (‖x i‖ ≤ ‖x‖) := Ev.all (norm_le_pi_norm x i)
    dust [e, hx, (hf.small x h).1, p_pos]
  evt [hz]; simp [ink, hz]

theorem Light.ft (hf : Light f) (k : ℋ Key) : K.g.Dom (ft (ink f) k) 1 :=
  dom_ft (fun _ _ => (hf.sym_ink _).val) k

theorem primitive_ft {g : ℋ Msg} (hg : Light g) (j : ℕ) (he : Ev (pds (List.replicate j 0) g = f))
    (hk : Ev (k ∈ keys)) :
    Dust (ft (ink f) k - (imaginary (eta k 0))^j • ft (ink g) k) 1 := by
  refine (hg.sample.ft_rep 0 j hk).congr ?_
  have ee : Ev (∀ y, pds (List.replicate j 0) (ink g) y = ink f y) := by
    refine Ev.forall_iff.mpr fun y => ?_
    evt [he, (hg.sym y).uc j le_top] with he hg
    rw [← he]
    exact pds_clm embed _ (by simpa using hg)
  evt [ee]; rw [funext ee]

theorem significant (hf : LeanMail f) (hk : Ev (k ∈ keys))
    (hn : ¬ K.Negl (ft (ink f) k)) : K.Mag 0 (eta k 0) := by
  have hi : K.g.Dom (eta k 0) 1 := not_not.1 fun h =>
    hn (by dust +defeq [ft_decay (light hf).sym_ink ((light hf).sample.focus 0) hk h])
  have lo : K.Lo 0 (eta k 0) := by
    by_contra h
    obtain ⟨d, hd, hb⟩ := Scale.not_lo_iff.1 h
    have hi : K.Bd d (imaginary (eta k 0)) := by unfold imaginary; dust [hb]
    apply hn
    intro a
    obtain ⟨j, hj⟩ := exists_nat_gt (a/d)
    rw [div_lt_iff_of_neg hd] at hj
    obtain ⟨g, hg, he⟩ := primitive hf j
    dust +defeq [hj, hi.pow j, hg.ft k, primitive_ft hg j he hk]
  dust [hi, lo]

end

/-! ## Choosing tones -/

def q : ℝ := 1.005
theorem q_one : 1 < q := by norm_num [q]
theorem q_pos : 0 < q := zero_lt_one.trans q_one

def gate (x : ℝ) := Real.smoothTransition (100*(x-1))

/-- Window around +1; telescopes in geometric progression. -/
def sing (x : ℝ) := gate x - gate (x/q)

theorem gate_zero {x : ℝ} (h : x ≤ 1) : gate x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem gate_one {x : ℝ} (h : 1.01 ≤ x) : gate x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem sing_tuned {x : ℝ} (h : sing x ≠ 0) : |x - 1| ≤ 0.02 := by
  rw [abs_sub_le_iff]
  by_contra hh
  apply h
  rcases not_and_or.mp hh with hu|hl
  · have hu : 0.02+1 ≤ x := le_sub_iff_add_le.mp (le_of_not_ge hu)
    have hq : 1.01 ≤ x/q := (le_div_iff₀ q_pos).mpr (le_trans (by norm_num [q]) hu)
    rw [sing, gate_one hq, gate_one (le_trans (by norm_num) hu), sub_self]
  · have hx : x ≤ 1 := by linarith only [hl]
    rw [sing, gate_zero hx, gate_zero ((div_le_one q_pos).mpr (hx.trans q_one.le)), sub_self]

theorem sing_pulse : Pulse sing := by
  refine ⟨?_, 2, fun x hx => ?_⟩
  · have h : ContDiff ℝ (↑(⊤ : ℕ∞)) gate :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    have hm : ContDiff ℝ (↑(⊤ : ℕ∞)) sing := h.sub (h.comp (by fun_prop))
    exact fun _ => hm.contDiffAt
  · by_contra he
    rcases le_abs.mp hx with hx|hx <;> linarith [abs_le.mp (sing_tuned he)]

def sweep (r : ℝ) (i : ℕ) := q^i / r

def chime (I : Finset ℕ) (N : ℕ → ℝ) (a : ℝ) :=
  ∑ i ∈ I, sing (a/N i)

theorem chime_val {r : ℝ} (hr : 0 < r) {J : ℕ} (hJ : r^2 ≤ q^J)
    {a : ℝ} (ha : a ≤ r) :
    chime (Finset.range J) (sweep r) a = gate (a*r) := by
  have endpt : a / sweep r J ≤ 1 := by
    have qp := q_pos
    unfold sweep
    rw [div_le_one (by positivity)]
    exact ha.trans ((le_div_iff₀ hr).2 (by rwa [← sq]))
  let f := fun i => gate (a / sweep r i)
  have he (i : ℕ) : sing (a / sweep r i) = f i - f (i+1) := by
    unfold sing f sweep
    rw [pow_succ, div_div, mul_div_right_comm]
  simp only [chime, he, Finset.sum_range_sub', f, gate_zero endpt, sub_zero]
  rw [sweep, pow_zero, one_div, div_inv_eq_mul]

theorem chime_sum {r : ℝ} (hr : 0 < r) {J : ℕ} (hJ : r^2 ≤ q^J)
    {a : ℝ} (ha : |a| ≤ r) (hb : 2 ≤ |a| * r) :
    chime (Finset.range J) (sweep r) (-a) + chime (Finset.range J) (sweep r) a = 1 := by
  rw [chime_val hr hJ ((neg_le_abs _).trans ha), chime_val hr hJ ((le_abs_self _).trans ha)]
  rcases abs_cases a with h|h
  · rw [h.1] at hb
    rw [gate_zero (by linarith only [hb]), gate_one (by linarith only [hb]), zero_add]
  · rw [h.1] at hb
    rw [gate_one (by linarith only [hb]), gate_zero (by linarith only [hb]), add_zero]

variable [Epoch] {S : ℋ (Set Msg)} {I : ℋ (Finset ℕ)} {N : ℋ (ℕ → ℝ)}

/-- A finite-subpower frequency partition adapted to the internal set of messages. -/
structure Choir (S : ℋ (Set Msg)) (I : ℋ (Finset ℕ)) (N : ℋ (ℕ → ℝ)) : Prop where
  start : Ev (0 ∈ I)
  card : K.Bd 0 (I.card : ℋ ℝ)
  pitch (i : ℋ ℕ) (_ : Ev (i ∈ I)) : Ev (0 < N i) ∧ K.Mag 0 (N i)
  sum (f : ℋ Msg) (_ : Ev (f ∈ S))
    (k : ℋ Key) (_ : Ev (k ∈ keys)) (_ : ¬ K.Negl (ft (ink f) k)) :
    Ev (chime I N (-eta k 0) + chime I N (eta k 0) = 1)

/-- All significant axial frequency magnitudes lie in `[2/r,r]` (for r positive). -/
def Wide (S : ℋ (Set Msg)) (r : ℋ ℝ) : Prop :=
  ∀ f : ℋ Msg, Ev (f ∈ S) → ∀ k : ℋ Key, Ev (k ∈ keys) →
    ¬ K.Negl (ft (ink f) k) → Ev (|eta k 0| ≤ r) ∧ Ev (2 ≤ |eta k 0| * r)

omit [Epoch] in
theorem short_J (J : ℕ) : 0.005 * J ≤ q^J := by
  have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 0.005) J
  rw [show (1 : ℝ)+0.005 = q by norm_num [q]] at h
  linarith

theorem choir (h : ∀ f : ℋ Msg, Ev (f ∈ S) → LeanMail f) :
    ∃ I : ℋ (Finset ℕ), ∃ N : ℋ (ℕ → ℝ), Choir S I N := by
  obtain ⟨r, hr, h1, hw⟩ := Sat.large_unit (P := Wide S) (by unfold Wide; sati) K (by
    intro a ha f hf k hk hn
    constructor <;> dust +defeq [ha, significant (h f hf) hk hn])
  have hr' : Ev (0 < r) := by evt [h1]; exact zero_lt_one.trans_le h1
  obtain ⟨J, hJ⟩ : ∃ J : ℋ ℕ, Ev (q^J ≤ r^2 ∧ r^2 < q^(J+1)) := by
    have h : Ev (∃ J : ℕ, q^J ≤ r^2 ∧ r^2 < q^(J+1)) :=
      h1.mono fun h1 => exists_nat_pow_near (one_le_pow₀ h1) q_one
    exact Ev.exists_iff.mp h
  refine ⟨Finset.range (J+1), sweep r, Ev.all (Finset.mem_range.2 (Nat.zero_lt_succ _)), ?_, ?_, ?_⟩
  · simp only [Finset.card_range, Nat.cast_add, Nat.cast_one]
    have e : Ev (‖(J : ℝ)‖ ≤ 200*r^2) := by
      evt [hJ]
      rw [Real.norm_of_nonneg (by positivity)]
      linarith [(short_J J).trans hJ.1]
    dust +defeq [e, hr]
  · intro i hi
    have e : Ev (1 ≤ q^i ∧ q^i ≤ r^2) := by
      evt [hi, hJ]
      exact ⟨one_le_pow₀ q_one.le, (pow_le_pow_right₀ q_one.le
        (Nat.le_of_lt_succ (Finset.mem_range.1 hi))).trans hJ.1⟩
    unfold sweep
    refine ⟨hr'.mono (fun h => div_pos (pow_pos q_pos _) h), ?_⟩
    rw [Ev.and_iff] at e
    dust +defeq [h1, hr, e.1, e.2]
  · intro f hf k hk hn
    obtain ⟨ha, hb⟩ := hw f hf k hk hn
    evt [hr', hJ, ha, hb]
    exact chime_sum hr' hJ.2.le ha hb

/-! ## Choosing width -/

def song : Option ℤ → ℝ → ℝ
  | none => sing
  | some e => radPow e

omit [Epoch] in
theorem song_pulse : ∀ d, Pulse (song d)
  | none => sing_pulse
  | some e => Pulse.rad e

/-- Input support and significant longitudinal shifts fit well within width W. -/
structure Room (S : ℋ (Set Msg)) (I : ℋ (Finset ℕ)) (N : ℋ (ℕ → ℝ)) (W : ℋ ℝ) : Prop where
  wide (n : ℕ) : Ev (n ≤ W)
  input (f : ℋ Msg) (_ : Ev (f ∈ S)) (x : ℋ (X 3)) (_ : ¬ Ev (f x = 0)) (n : ℕ) :
    Ev (n * ‖x‖ ≤ W) ∧ Ev (n ≤ ‖X.tail x‖ * W)
  shift (i : ℋ ℕ) (_ : Ev (i ∈ I)) (d : Option ℤ)
      (j : ℋ ℤ) (_ : Ev (j ∈ line)) (_ : ¬ K.Negl (kernel (song d) (N i) j)) (n : ℕ) :
    Ev (n * |step j| ≤ W)

variable {W : ℋ ℝ}

theorem width (hc : Choir S I N) (h : ∀ f : ℋ Msg, Ev (f ∈ S) → LeanMail f) :
    ∃ w : ℋ ℝ, K.Bd 0 w ∧ Ev (1 ≤ w) ∧ ∀ W : ℋ ℝ, Ev (w ≤ W) → Room S I N W := by
  refine Sat.large_unit (P := fun w => ∀ W : ℋ ℝ, Ev (w ≤ W) → Room S I N W) (by sati) K ?_
  intro a ha W hw
  refine ⟨fun n => ?_, ?_, ?_⟩
  · dust +defeq [ha, hw]
  · intro f hf x hx n
    obtain ⟨b, l⟩ := (light (h f hf)).small x hx
    constructor <;> dust +defeq [b, l, ha, hw]
  · intro i hi d j hj hn n
    have hN := (hc.pitch i hi).2
    have hb : K.Bd 0 (N i * step j) := by
      by_contra he
      exact hn ((song_pulse d).kernel_decay hN.lo (by dust [hN, p_pos]) hj he)
    dust +defeq [hb, hN, ha, hw]

structure Ready (S : ℋ (Set Msg)) (I : ℋ (Finset ℕ)) (N : ℋ (ℕ → ℝ)) (W : ℋ ℝ) : Prop
    extends Choir S I N, Room S I N W where
  bd : K.Bd 0 W
  light (f : ℋ Msg) (_ : Ev (f ∈ S)) : Light f

variable {i : ℋ ℕ} {x : ℋ (X 3)} {n : ℋ ℝ}

namespace Ready

theorem parcel (h : Ready S I N W) (hi : Ev (i ∈ I)) : Shape (slow (N i) W) where
  pos := (h.pitch i hi).1
  width := h.bd
  wide := h.wide
  slow _ := ⟨(h.pitch i hi).2, Ev.all rfl⟩
  ribbon hr := by simp [slow] at hr
  phase x := fun _ _ => Ev.all contDiffAt_const
  grad x j := by
    have e : pd j (fun _ : X 3 => (0 : ℝ)) = fun _ => 0 := funext fun _ => pd_const j _
    simp only [slow, e]
    exact Sym.zero
  room _ e j hj he :=
    not_not.1 fun hn => he (h.shift i hi (some e) j hj hn)

theorem fit (h : Ready S I N W) (hi : Ev (i ∈ I)) : Fit (slow (N i) W) sing :=
  ⟨sing_pulse, h.shift i hi none⟩

theorem heart (h : Ready S I N W) (hf : Ev (f ∈ S)) (hn : ¬ Ev (f x = 0)) :
    Heart (slow n W) x where
  small j := (h.input f hf x hn j).1
  off j := (h.input f hf x hn j).2
  shutter hr := by simp [slow] at hr
  ribbon hr := by simp [slow] at hr

omit [Epoch] in
theorem peel_eq [Cur] (n W : ℝ) (g : X 3 → C) : (slow n W).peel g = g := by
  ext; simp [peel, slow, cis_zero]

theorem env (h : Ready S I N W) (hf : Ev (f ∈ S)) : Envelope (slow n W) (ink f) 1 where
  env x _ := by simp only [peel_eq]; exact (h.light f hf).sym_ink x
  tail x _ ht := by
    have hx : Ev (f x = 0) := not_not.1 fun hn => ht (h.heart hf hn)
    have e : Ev (ink f x = 0) := by evt [hx]; simp [ink, hx]
    dust [e]

variable [Ladder]

/-- All slow cuts coincide. -/
theorem seal_eq (h : Ready S I N W) (hf : Ev (f ∈ S)) :
    Ev ((slow (N 0) W).sealAt (ink f) = ink f) := by
  suffices e : Ev (∀ y, (slow (N 0) W).sealAt (ink f) y = ink f y) from e.mono (fun e => funext e)
  rw [Ev.forall_iff]
  intro y
  by_cases hy : Ev (f y = 0)
  · evt [hy]; simp [sealAt, ink, hy]
  · evt [(h.heart hf hy).cut (h.parcel h.start)] with e
    rw [sealAt, e.self_of_nhds, one_smul]

end Ready

/-! ## Pieces and exact summation -/

def piece [Cur] (f : Msg) (n : ℝ) : X 3 → C :=
  synth (fun k => sing (-eta k 0 / n) • ft (ink f) k)

theorem Ready.piece_packed [Ladder] (h : Ready S I N W) (hf : Ev (f ∈ S))
    (hi : Ev (i ∈ I)) : Packed (slow (N i) W) (piece f (N i)) 1 := by
  let p : ℋ Parcel := slow (N i) W
  have hp : Shape p := h.parcel hi
  have hg : Envelope p (ink f) 1 := h.env hf
  have hm : Fit p sing := h.fit hi
  refine ((hm.filter hp hg).packed ?_).congr hp ?_
  · intro k hk ht
    have hz : Ev (sing (-eta k 0 / p.tone) = 0) := by
      by_contra hn
      apply ht
      intro m
      evt [Ev.not_iff.mpr hn] with hn
      exact (sing_tuned hn).trans (le_add_of_nonneg_right (by positivity))
    have e : Ev (sing (-eta k 0 / p.tone) • p.hear (ink f) k = 0) := by evt [hz]; rw [hz, zero_smul]
    dust [hm.freq hp hg hk, e]
  · have e : Ev (p.sealAt (ink f) = ink f) := h.seal_eq hf
    evt [e]
    intro x _
    simp only [filterAt, hear, e]
    exact EventuallyEq.rfl

open scoped ComplexConjugate

def bar : C →L[ℝ] C := ContinuousLinearMap.pi
  fun i => Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj i)

omit [Epoch] in
theorem bar_smul (a : ℂ) (u : C) : bar (a • u) = conj a • bar u := by
  funext j
  exact map_mul conj a (u j)

omit [Epoch] in
theorem bar_ink (f : Msg) (x : X 3) : bar (ink f x) = ink f x :=
  funext fun _ => Complex.conj_ofReal _

section
variable [Cur]

def chorus (I : Finset ℕ) (N : ℕ → ℝ) (f : Msg) (x : X 3) :=
  ∑ i ∈ I, piece f (N i) x

def residual (I : Finset ℕ) (N : ℕ → ℝ) (f : Msg) (x : X 3) :=
  (1/2 : ℝ) • (ink f x - (chorus I N f x + bar (chorus I N f x)))

theorem conj_plane (k : Key) (x : X 3) : conj (plane k x) = plane (-k) x := by
  simp [plane, cis, eta_neg, ← Complex.exp_conj]

theorem bar_ft (f : Msg) (k : Key) : bar (ft (ink f) k) = ft (ink f) (-k) := by
  simp only [ft, map_smul, map_sum, bar_smul, bar_ink, conj_plane]

theorem twice_chorus (I : Finset ℕ) (N : ℕ → ℝ) (f : Msg) (x : X 3) :
    chorus I N f x + bar (chorus I N f x) =
      synth (fun k => (chime I N (-eta k 0) + chime I N (eta k 0)) • ft (ink f) k) x := by
  have h : chorus I N f x = synth (fun k => chime I N (-eta k 0) • ft (ink f) k) x := by
    simp only [chorus, piece, synth, chime, Finset.sum_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
  rw [h]
  simp only [synth, map_sum, bar_smul, map_smul, bar_ft, conj_plane,
    add_smul, smul_add, Finset.sum_add_distrib, add_right_inj]
  refine Finset.sum_nbij' (fun k => -k) (fun k => -k)
    (fun k hk => key_neg hk) (fun k hk => key_neg hk)
    (fun k _ => neg_neg k) (fun k _ => neg_neg k) (fun k _ => ?_)
  rw [eta_neg, Pi.neg_apply]

def send (I : Finset ℕ) (N : ℕ → ℝ) (W : ℝ) (f : Msg) (i : ℕ) : X 3 → C :=
  (slow (N 0) W).sealAt
    (fun x => piece f (N i) x + (if i = 0 then (1 : ℝ) else 0) • residual I N f x)

theorem exact_sum (I : Finset ℕ) (N : ℕ → ℝ) (W : ℝ) (f : Msg)
    (he : (slow (N 0) W).sealAt (ink f) = ink f) (hi : 0 ∈ I)
    (x : X 3) (j : Fin 2) :
    f x j = ∑ i ∈ I, 2 * (send I N W f i x j).re := by
  have h : ∑ i ∈ I, send I N W f i x =
      (slow (N 0) W).cut x • (chorus I N f x + residual I N f x) := by
    simp [send, sealAt, ← Finset.smul_sum, Finset.sum_add_distrib, hi, chorus]
  rw [← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_apply, h, residual]
  have eb (z : C) : bar z j = conj (z j) := rfl
  change (ink f x j).re = _
  have h' := congrArg Complex.re (congrFun (congrFun he x) j)
  refine h'.symm.trans ?_
  simp only [sealAt, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, eb, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.add_re, Complex.sub_re, Complex.conj_re]
  ring

end

theorem chime_bd (h : Ready S I N W) (a : ℋ ℝ) : K.Bd 0 (chime I N a) := by
  apply Scale.Bd.zero_iff.2
  refine (Dom.hsum_card (fun i _ => (sing_pulse.sym (a/N i)).val)).trans ?_
  dust [h.card]

namespace Ready

theorem residual_small (h : Ready S I N W) (hf : Ev (f ∈ S)) (hx : Ev (x ∈ tile)) :
    Dust (residual I N f x) 1 := by
  suffices e : Dust (ink f x - (chorus I N f x + bar (chorus I N f x))) 1 by
    unfold residual
    dust [e]
  refine ((h.light f hf).sample.rec_val hx).symm.trans ?_
  simp only [twice_chorus, synth, ← Finset.sum_sub_distrib]
  refine Dust.sum keys_modt fun k hk => ?_
  by_cases hn : K.Negl (ft (ink f) k)
  · dust +defeq [hn, chime_bd h (eta k 0), chime_bd h (-eta k 0), dom_plane k x]
  apply Dust.of_eq
  evt [h.sum f hf k hk hn] with e
  rw [e, one_smul]

variable [Ladder]

theorem chorus_sym (h : Ready S I N W) (hf : Ev (f ∈ S))
    (hx : Ev (x ∈ (slow (N 0) W).box)) :
    K.g.Sym ⊤ (chorus I N f) x 1 1 := by
  unfold chorus
  refine (sym_sum (A := 1) (fun i hi => ?_)).mono (by dust [h.card])
  have g := (h.piece_packed hf hi).env x hx
  simp only [peel_eq] at g
  exact g

/-- The residual contribution is packed in its own right: it satisfies the required
envelope bound and its values are dust, so both spatial and frequency tail conditions
hold. -/
theorem residual_packed (h : Ready S I N W) (hf : Ev (f ∈ S)) (hi : Ev (i ∈ I)) :
    Packed (slow (N i) W) (residual I N f) 1 := by
  have hd (x : ℋ (X 3)) (hx : Ev (x ∈ (slow (N i) W).box)) :=
    h.residual_small hf (x := x) (by evt [hx, (h.parcel hi).box_tile] with hx e; exact e hx)
  refine Envelope.of_dust ⟨?_, fun x hx _ => hd x hx⟩ (h.parcel hi) Packed.zero ?_
  · intro x hx
    have g := h.chorus_sym hf (x := x) hx
    simp only [peel_eq]
    exact ((Sym.const Dom.self_norm).smul
      (((h.light f hf).sym_ink x).sub (g.add (g.clm bar)))).mono (by dust [])
  · intro x hx
    simpa using hd x hx

theorem packed (h : Ready S I N W) (hf : Ev (f ∈ S)) (hi : Ev (i ∈ I)) :
    Packed (slow (N i) W) (send I N W f i) 1 := by
  have hd : K.g.Dom (if i = 0 then (1 : ℝ) else 0) 1 :=
    Dom.of_le (by evt []; split <;> simp)
  exact ((h.piece_packed hf hi).add
    (((h.residual_packed hf hi).real_smul hd).mono (by dust []))).seal (h.parcel hi)

end Ready
end Mail

-- end internal

public section

variable [Epoch] [Ladder]
open Mail -- internal

/-- Exact compact splitting into real-part pairs, with tones fixed uniformly
over an internal set of messages. The lower threshold on packet width is
subpower. -/
theorem split_mail {S : ℋ (Set (X 3 → X 2))}
    (h : ∀ f : ℋ (X 3 → X 2), Ev (f ∈ S) → LeanMail f) :
    ∃ I : ℋ (Finset ℕ), ∃ N : ℋ (ℕ → ℝ), ∃ W₀ : ℋ ℝ,
      K.Bd 0 (fun [_] => (I.card : ℝ)) ∧ K.Bd 0 W₀ ∧ Ev (0 < W₀) ∧
      ∀ W : ℋ ℝ, K.Bd 0 W → Ev (W₀ ≤ W) →
       (∀ i : ℋ ℕ, Ev (i ∈ I) → Shape (Parcel.slow (N i) W)) ∧
       ∀ f : ℋ (X 3 → X 2), Ev (f ∈ S) →
         ∃ g : ℋ (ℕ → X 3 → Fin 2 → ℂ),
           Ev (∀ x j, f x j = ∑ i ∈ I, 2 * (g i x j).re) ∧
           Ev (∀ i ∈ I, ∀ x, g i x ≠ 0 → x ∈ (Parcel.slow (N i) W).cage) ∧
           ∀ i : ℋ ℕ, Ev (i ∈ I) → Packed (Parcel.slow (N i) W) (g i) 1 := /-impl-/ by
  obtain ⟨I, N, hc⟩ := choir h
  obtain ⟨W₀, hw₀, hpos, hr⟩ := width hc h
  refine ⟨I, N, W₀, hc.card, hw₀, hpos.mono (fun e => zero_lt_one.trans_le e), fun W hw hww => ?_⟩
  have p : Mail.Ready S I N W :=
    ⟨hc, hr _ hww, hw, fun f hf => light (h f hf)⟩
  refine ⟨fun i hi => p.parcel hi, fun f hf => ⟨send I N W f, ?_, ?_, fun i hi => p.packed hf hi⟩⟩
  · evt [p.seal_eq hf, p.start] with e hi
    exact exact_sum _ _ _ _ e hi
  · evt [(p.parcel p.start).cut_off] with hc
    intro i _ x hx
    by_contra he
    apply hx
    rw [send, sealAt, (hc x he).self_of_nhds]
    exact zero_smul _ _

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
