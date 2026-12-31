module

public import OAI.NumberTheory.Langlands.Fr.Pickup.Kit.Activation
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.ObservationEcho
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.ListenOps
import OAI.NumberTheory.Langlands.Fr.TwinBasic
import OAI.NumberTheory.Langlands.Fr.FramedBasic
import OAI.NumberTheory.Langlands.Tits
import OAI.NumberTheory.Langlands.EN.CapBasic

/-! Observation API proof. -/

public section
namespace OAI.NumberTheory.Langlands.Fr.Pickup

open EN Lab LatticeModifications Period ArithmeticShtukas.Pulse

variable {p : Nat.Primes} {G : Geo finiteKit} {A : Lab finiteKit}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Pickup p G A ι}
    {M N K : ℝ → Fr p ι} {w s t : ℝ}
    {b c : GL ι ℚ_[p.val]}


namespace Kit

variable [Digit.API] [Fr.API p] [FlatDuet] [HeatSplitAPI]
variable (k : Kit P w)
include k

lemma dist_obs (ht : 0 ≤ t) (hst : t ≤ s)
    (h : P.Receives M) (h' : P.Receives N) (hk : P.Receives K)
    (hm : Bounds P.g b M s) (hn : Bounds P.g b N t) (hb : Bounds P.g b K s)
    (sub : SubTo s K M) (sub' : SubTo t K N) :
    dist (P.Z M s) (P.Z N t) = dist (P.X M b s) (P.X N b t) := by
  have := k.control
  have := k.split
  have hs := ht.trans hst
  exact FlatDuet.dist (k.caps hs hm) ((k.caps ht hn).mono le_rfl hst) (k.caps hs hb)
    (k.emits hs le_rfl hb hm sub) (k.emits ht hst hb hn sub') (k.strikes hk hs hb)
    (k.heard h hs hm) ((k.heard h' ht hn).reheat ht hst)

lemma zero_Z (h : P.Receives M) : P.Z M 0 = 0 := by
  obtain ⟨_, hb⟩ := (h.toInside.eventually 0).exists
  have d := (k.heard h le_rfl hb).dist_zero_le le_rfl
  rwa [k.cold hb, dist_self, dist_le_zero] at d

lemma dist_sq_Z (h : P.Receives M) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (P.Z M s) (P.Z M t) ^ 2 = (s-t)^2 * (w * rate P.g M) := by
  wlog hst : t ≤ s generalizing t s
  · rw [dist_comm, this ht hs (le_of_not_ge hst), sub_sq_comm]
  obtain ⟨_, hb⟩ := (h.toInside.eventually s).exists
  rw [k.dist_obs ht hst h h h hb (hb.mono hst) hb (.refl _) (.refl _), k.dist_sq ht hst hb]

lemma norm_Z (h : P.Receives M) (ht : 0 ≤ t) :
    dist (P.Z M t) 0 ^ 2 = t^2 * (w * rate P.g M) := by
  simpa only [k.zero_Z h, sub_zero] using k.dist_sq_Z h ht le_rfl

private lemma ray_Z (h : P.Receives M) : IsGeoRay (P.Z M) := by
  intro s t hs ht
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
  rw [mul_pow, sq_abs, k.dist_sq_Z h hs ht, k.zero_Z h, k.norm_Z h zero_le_one, one_pow, one_mul]

lemma ray_dir (h : P.Receives M) :
    ∀ t, 0 ≤ t → (P.dir M).ray 0 t = P.Z M t :=
  Classical.epsilon_spec (p := fun ξ : Tits (State G A) =>
    ∀ t, 0 ≤ t → ξ.ray 0 t = P.Z M t)
    ⟨titsEnd (P.Z M), fun t ht => by
      simpa only [k.zero_Z h] using (k.ray_Z h).titsEnd_ray ht⟩

lemma overlap_obs (h : P.Receives M) (h' : P.Receives N) (hc : P.Common M N)
    (ht : 0 ≤ t) (hst : t ≤ s) :
    pairing (P.Z M s) (P.Z N t) = w * P.overlap M N s t := by
  have hs := ht.trans hst
  obtain ⟨_, hk, l, r⟩ := hc
  obtain ⟨_, hm, hn, hb⟩ := ((h.toInside.eventually s).and
    ((h'.toInside.eventually t).and (hk.toInside.eventually s))).exists
  rw [← k.pairing_X ht hst hm hn, pairing, pairing,
    k.norm_Z h hs, k.norm_Z h' ht, k.norm hs hm, k.norm ht hn,
    k.dist_obs ht hst h h' hk hm hn hb (l _) (r _)]

lemma overlap_obs_le (h : P.Receives M) (h' : P.Receives N)
    (ht : 0 ≤ t) (hst : t ≤ s) :
    w * P.overlap M N s t ≤ pairing (P.Z M s) (P.Z N t) := by
  have hs := ht.trans hst
  obtain ⟨_, hm, hn⟩ := ((h.toInside.eventually s).and (h'.toInside.eventually t)).exists
  rw [← k.pairing_X ht hst hm hn, pairing, pairing,
    k.norm_Z h hs, k.norm_Z h' ht, k.norm hs hm, k.norm ht hn]
  gcongr
  have d := (k.heard h hs hm).dist_le ((k.heard h' ht hn).reheat ht hst)
  rwa [dist_listen] at d

theorem laws : P.Laws w where
  player := k.play.toPlayer
  exists_bounds h t :=
    let ⟨_, hb⟩ := (h.eventually t).exists
    ⟨_, hb⟩
  twin_mono h h' _ _ ht hst := h.twin_mono h' ht hst
  twin_sub h h' _ ht hn := h.twin_sub h' ht hn
  uniform ht hb he :=
    letI := k.control
    struck_uniform (k.low ht hb) he
  sub h h' _ ht hn := k.receives_sub h h' ht hn
  heard h _ _ ht hb _ hT := (k.heard h ht hb).reheat ht hT
  emit h _ _ ht hb := (k.heard h ht hb).echo
    (k.emits ht le_rfl hb hb (.refl _)) (k.caps ht hb).high
  push h _ _ ht hb _ e he :=
    letI := k.control
    (k.heard h ht hb).split_push (k.caps ht hb) e he
  low h t ht :=
    letI := k.control
    let ⟨_, hb⟩ := (h.toInside.eventually t).exists
    (k.heard h ht hb).low (k.low ht hb)
  lon h t ht :=
    let ⟨_, hb⟩ := (h.toInside.eventually t).exists
    ((k.heard h ht hb).lon ht).trans (k.lon ht hb)
  ray h _ ht := k.ray_dir h _ ht
  speed {M} h := by
    have d := (P.dir M).dist_ray 0 zero_le_one le_rfl
    rw [k.ray_dir h 1 zero_le_one, Tits.ray_zero, sub_zero, abs_one, one_mul] at d
    rw [← d, k.norm_Z h zero_le_one, one_pow, one_mul]
  overlap_le h h' _ _ ht hst := k.overlap_obs_le h h' ht hst
  overlap_eq h h' hc _ _ ht hst := k.overlap_obs h h' hc ht hst

end Kit
end OAI.NumberTheory.Langlands.Fr.Pickup

namespace OAI.NumberTheory.Langlands.Fr

open EN LatticeModifications ArithmeticShtukas.Pulse

theorem observation [Digit.API] [PlayedAPI] [FlatDuet] [HeatSplitAPI]
    (frame : ∀ p : Nat.Primes, Fr.API p) : Observation where
  laws {p} _ _ _ _ _ _ _ k :=
    letI := frame p
    Pickup.Kit.laws ⟨k.play _⟩

end OAI.NumberTheory.Langlands.Fr
