module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Digit.RampaAPI

/-!
# Recovering a scale window on Archimedean balls
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Digit

variable {R V X Y L : Type} [Ring R]
  [AddCommGroup V] [Module R V] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup L] [Module R L]
  {B : Ball R V}

structure Test (B : Ball R V) (ice : HR → Submodule R Y)
    (lat : L →ₗ[R] Y) (red : L →ₗ[R] V) (hz : HZ →+* Module.End R Y) : Prop where
  mono {r s : HR} (hr : 1 ≤ r) (h : r ≤ s) : ice r ≤ ice s
  scale {d : HZ} (hd : Den d) {r : HR} (hr : 1 ≤ r) :
    Set.BijOn (hz d) (ice r) (ice (d.intReal * r))
  stable (d : HZ) (p : L) :
    ∃ q, lat q = hz d (lat p) ∧ red q = B.hz d (red p)
  round (y : Y) : ∃ p, lat p - y ∈ ice 1
  low {r : HR} (hr : 1 ≤ r) {p : L} : lat p ∈ ice r → red p ∈ B.b r
  lift {r : HR} (hr : 1 ≤ r) {v : V} :
    v ∈ B.b r → ∃ d : HZ, Den d ∧ ∃ p, red p = B.hz d v ∧ lat p ∈ ice (d.intReal * r)
  detect {d : HZ} (hd : Den d) {p : L} :
    red p = 0 → lat p ∈ ice (d.intReal * topCut) → lat p ∈ ice d.intReal

variable {ice : HR → Submodule R Y} {lat : L →ₗ[R] Y} {red : L →ₗ[R] V}
  {hz : HZ →+* Module.End R Y}

namespace Test

variable (h : Test B ice lat red hz)
include h

lemma lat_mem {p : L} {y : ice topCut} (hy : lat p - (y : Y) ∈ ice 1) :
    lat p ∈ ice topCut :=
  sub_add_cancel (lat p) (y : Y) ▸
    (ice _).add_mem (h.mono le_rfl topCut_ge hy) y.property

lemma aligns (W : Window B X) :
    Aligns W ice lat red (encode W ice lat red) := by
  -- For each y choose some x working for all roundings p simultaneously.
  have hex (y : ice topCut) :
      ∃ x, ∀ p, lat p - (y : Y) ∈ ice 1 → W.Rep 1 (red p) x := by
    obtain ⟨q, hq⟩ := h.round y
    have : red q ∈ B.b topCut := h.low topCut_ge (h.lat_mem hq)
    refine ⟨_, fun p hp => (W.rep_one ⟨red q, this⟩).change ?_⟩
    change red p - red q ∈ _
    rw [intReal_one, ← map_sub]
    apply h.low le_rfl
    rw [map_sub, ← sub_sub_sub_cancel_right (lat p) (lat q) (y : Y)]
    exact (ice _).sub_mem hp hq
  choose f hf using hex
  apply Classical.epsilon_spec
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ }, fun y p => hf y p⟩
  · intro y z
    obtain ⟨p,hp⟩ := h.round y
    obtain ⟨q,hq⟩ := h.round z
    have ha := (hf y p hp).add (hf z q hq)
    rw [← map_add] at ha
    refine (hf _ _ ?_).unique ha Den.one
    rw [map_add, Submodule.coe_add, add_sub_add_comm]
    exact (ice _).add_mem hp hq
  · intro r y
    obtain ⟨p,hp⟩ := h.round y
    have hs := (hf y p hp).smul r
    rw [← map_smul] at hs
    refine (hf _ _ ?_).unique hs Den.one
    rw [map_smul, Submodule.coe_smul_of_tower, ← smul_sub]
    exact (ice _).smul_mem r hp

variable (W : Window B X)

lemma scale_one {d : HZ} (hd : Den d) :
    Set.BijOn (hz d) (ice 1) (ice d.intReal) := by simpa using h.scale hd le_rfl

lemma rep {d : HZ} (hd : Den d) {y : ice topCut} {p : L}
    (hp : lat p - hz d y ∈ ice d.intReal) :
    W.Rep d (red p) (encode W ice lat red y) := by
  obtain ⟨q,hq⟩ := h.round y
  have hr := (h.aligns W y q hq).mul_left hd Den.one
  rw [mul_one] at hr
  obtain ⟨t,hlt,hrt⟩ := h.stable d q
  apply hr.change
  rw [← hrt, ← map_sub]
  apply h.low hd.one_le
  rw [map_sub, hlt, ← sub_sub_sub_cancel_right (lat p) _ (hz d y), ← map_sub]
  exact (ice _).sub_mem hp ((h.scale_one hd).mapsTo hq)

lemma surj : Function.Surjective (encode W ice lat red) := by
  intro x
  obtain ⟨⟨v,hv⟩, rfl⟩ := W.surj x
  obtain ⟨d,hd,p,hr,hp⟩ := h.lift topCut_ge hv
  obtain ⟨y,hy,he⟩ := (h.scale hd topCut_ge).surjOn hp
  have hr' := h.rep W hd (y := ⟨y,hy⟩) (p := p) (by simp [he])
  rw [hr] at hr'
  exact ⟨_, hr'.unique (W.rep_π d ⟨v,hv⟩) hd⟩

/-- De-smudge at the lattice level for elements of ice topCut.
No need to divide in L; divide in ice only. -/
lemma reflect_low {p : L} (hp : lat p ∈ ice topCut)
    (hr : red p ∈ B.b 1) : lat p ∈ ice 1 := by
  obtain ⟨d,hd,q,hq,hq'⟩ := h.lift le_rfl hr
  rw [mul_one] at hq'
  obtain ⟨t,ht,e⟩ := h.stable d p
  have htop := h.scale hd topCut_ge
  have small : lat (t-q) ∈ ice d.intReal := by
    apply h.detect hd
    · rw [map_sub, hq, e, sub_self]
    · rw [map_sub, ht]
      exact (ice _).sub_mem (htop.mapsTo hp) (h.mono hd.one_le
        (le_mul_of_one_le_right (zero_le_one.trans hd.one_le) topCut_ge) hq')
  have small' : hz d (lat p) ∈ ice d.intReal := by
    rw [← ht, ← sub_add_cancel t q, map_add]
    exact (ice _).add_mem small hq'
  obtain ⟨y,hy,he⟩ := (h.scale_one hd).surjOn small'
  exact (htop.injOn (h.mono le_rfl topCut_ge hy) hp he) ▸ hy

theorem valid : Valid W ice lat red hz where
  round := h.round
  rep hd := h.rep W hd
  surj := h.surj W
  ker {y} := by
    obtain ⟨p,hp⟩ := h.round y
    rw [(h.aligns W y p hp).zero_iff Den.one, intReal_one]
    constructor
    · intro hr
      have hl := h.reflect_low (h.lat_mem hp) hr
      simpa using (ice _).sub_mem hl hp
    · intro hy
      apply h.low le_rfl
      exact sub_add_cancel (lat p) (y : Y) ▸ (ice _).add_mem hp hy

end Test
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Digit
