module

public import OAI.NumberTheory.Langlands.Fr.Pickup.Kit.ObservationTransfer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.FlatDuet.Flat
public import OAI.NumberTheory.Langlands.EN.HeatSplitAPI
import OAI.NumberTheory.Langlands.Fr.TwinBasic
import OAI.NumberTheory.Langlands.Fr.FramedBasic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.ListenOps
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.EN.CapBasic
import OAI.NumberTheory.Langlands.CAT0Basic

/-! Propagate struck-catalyst observation to every scale. -/

public section
namespace OAI.NumberTheory.Langlands.Fr.Pickup

open EN Lab LatticeModifications Period ArithmeticShtukas.Pulse

variable {p : Nat.Primes} {G : Geo finiteKit} {A : Lab finiteKit}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Pickup p G A ι}
    {M N K : ℝ → Fr p ι} {w s t : ℝ}
    {b c : GL ι ℚ_[p.val]}


namespace Kit

variable (k : Kit P w)
include k

private lemma listen_norm (ht : 0 ≤ t) (hb : Bounds P.g b M t) :
    dist (listen (P.D b) (P.view b) (P.X M b t)) 0 ^ 2 =
      t^2 * (w * rate P.g M) := by
  rw [listen, dist_push_zero, dist_tens_zero_sq, dist_self, k.norm ht hb]
  ring

private lemma sustain (hs : 0 < s) (hst : s ≤ t) (hb : Bounds P.g b M t)
    (h : P.Strikes M b s) : P.Strikes M b t := by
  have := k.control
  have := k.split
  have ht := hs.trans_le hst
  have p := div_pos hs ht
  have q := (div_le_one ht).mpr hst
  have ray :
      listen (P.D b) (P.view b) (P.X M b s) =
      interp 0 (listen (P.D b) (P.view b) (P.X M b t)) (s/t) := by
    apply eq_interp p.le q <;> rw [← sq_le_sq₀ dist_nonneg
      (mul_nonneg (by linarith) dist_nonneg), mul_pow, dist_comm 0, k.listen_norm ht.le hb,
        ← mul_assoc, ← mul_pow]
    · rw [k.listen_norm hs.le (hb.mono hst), div_mul_cancel₀ _ ht.ne']
    · rw [dist_comm, dist_listen, k.dist_sq hs.le hst hb, sub_mul,
        div_mul_cancel₀ _ ht.ne', one_mul]
  exact struck_end p q (low_listen _ (k.low ht.le hb)) (ray ▸ h)

variable [Digit.API] [Fr.API p] [FlatDuet]

lemma pass (ht : 0 ≤ t) (hst : t ≤ s) (hm : Bounds P.g b M s) (hn : Bounds P.g b N t)
    (sub : SubTo t M N) (h : P.Strikes M b s) : P.Strikes N b t := by
  have := k.control
  have := k.split
  exact FlatDuet.struck ((k.caps ht hn).mono le_rfl hst) (k.caps (ht.trans hst) hm)
    (k.emits ht hst hm hn sub) h

lemma strikes (h : P.Receives M) (ht : 0 ≤ t) (hb : Bounds P.g b M t) :
    P.Strikes M b t := by
  obtain ⟨s, hs, c, hc, struck⟩ := h.strikes
  rcases le_total s t with hst|hts
  · exact k.sustain hs hst hb
      (k.strikes_precision h.toInside hs.le hc (hb.mono hst) struck)
  · exact k.strikes_precision h.toInside ht (hc.mono hts) hb
      (k.pass ht hts hc (hc.mono hts) (.refl _) struck)

lemma receives_sub (h : P.Receives M) (hn : Inside P.g N)
    (ht : 0 < t) (sub : SubTo t M N) : P.Receives N :=
  let ⟨_, hm, hn'⟩ := ((h.toInside.eventually t).and (hn.eventually t)).exists
  ⟨hn, t, ht, _, hn', k.pass ht.le le_rfl hm hn' sub (k.strikes h ht.le hm)⟩

lemma heard [HeatSplitAPI] (h : P.Receives M) (ht : 0 ≤ t) (hb : Bounds P.g b M t) :
    Heard (P.D b) (P.view b) t (P.X M b t) (P.Z M t) := by
  have := k.control
  have := k.split
  obtain ⟨y, hy⟩ := struck_heard (k.caps ht hb) (k.strikes h ht hb)
  have hz : ∃ c, Bounds P.g c M t ∧ Heard (P.D c) (P.view c) t (P.X M c t) (P.Z M t) := by
    unfold Z
    exact Classical.epsilon_spec (p := fun z =>
      ∃ c, Bounds P.g c M t ∧ Heard (P.D c) (P.view c) t (P.X M c t) z) ⟨y, b, hb, hy⟩
  obtain ⟨_, hc, hz⟩ := hz
  exact k.heard_precision h.toInside ht hc hb hz

end Kit
end OAI.NumberTheory.Langlands.Fr.Pickup
