module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Afterglow
public import OAI.NumberTheory.Langlands.ToriRaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Synch

/-!
# Timing against the CM reference tag

On low legs the limiting tag is the fixed beta, not residual.
Reserve a shallow positive depth against residual uniformly, and
arbitrarily large depth against lids at late appointments.
This distinction matters in applying finite sensor menus.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}


namespace Sunup
open FieldSetup Coil

variable (p : Nat.Primes)

def base := (beta p).deep.choose

lemma base_pos : 0 < base p := (beta p).deep.choose_spec.1

def depth (N : ℕ) := (p.val : ℝ)^N * base p

lemma depth_limit : Tendsto (depth p) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast p.2.one_lt :
    (1:ℝ) < p.val)).atTop_mul_const (base_pos p)

lemma deeper (N) : base p ≤ depth p N :=
  le_mul_of_one_le_left (base_pos p).le
    (one_le_pow₀ (by exact_mod_cast p.2.one_lt.le))

variable (g) in
lemma shallow :
    TagSynch (base p) (g.lids p) (fun _ => Tag.residual _ _) := by
  rintro ((i|i)|i)
  · rw [Config.lids_low]
    exact (beta p).deep.choose_spec.2
  · rw [Config.lids_high, show pTag p = Tag.residual _ _ from rfl, sub_self]
    exact zero_mem _
  exact Fin.elim0 i

lemma high {N : ℕ} {k : ℤ} (h : N ≤ k) :
    (Tag.F k (beta p)).α - p.val ∈ Tags.integralDepth p.val _ (depth p N) := by
  have le := zpow_le_zpow_right₀ (by exact_mod_cast p.2.one_lt.le :
      (1:ℝ) ≤ p.val) h
  rw [zpow_natCast] at le

  apply Tags.integralDepth_antitone (mul_le_mul_of_nonneg_right le (base_pos p).le)
  simpa only [map_sub,map_natCast] using!
    (Tags.frob_zpow_mem_integralDepth k).mpr (beta p).deep.choose_spec.2

lemma turns {N : ℕ} {k : g.d.High → ℤ} (h : ∀ i, N ≤ k i) :
    TagSynch (depth p N) (g.tags p (g.d.highFold k).turn) (g.lids p) := by
  rintro ((i|i)|i)
  · rw [Config.tags_inl,Config.lids_low,
        show (g.d.highFold k).turn (.inl i) = 0 from rfl,Tag.F_zero,sub_self]
    exact zero_mem _
  · rw [Config.tags_inl,Config.lids_high]
    exact high p (h i)
  exact Fin.elim0 i

end Sunup


/-- A depth achieved eventually is inherited by a limit tag. -/
lemma synch_of_limit {p : Nat.Primes} {d : ℝ} {z y : g.clock.Panel → StringTag p}
    {t : I → g.clock.Panel → StringTag p}
    (lim : ∀ k D, ∀ᶠ i in U.f, (t i k).α - (z k).α ∈ Tags.integralDepth _ _ D)
    (near : ∀ᶠ i in U.f, TagSynch d (t i) y) : TagSynch d z y := by
  have close : ∀ᶠ i in U.f, TagSynch d (t i) z :=
    eventually_all.mpr fun k => lim k d
  obtain ⟨_,h,l⟩ := (close.and near).exists
  exact h.symm.trans l

namespace Afterglow
variable {s : Stage g.d.N} {q : Donor K} {x : Afterglow g s q I}

lemma Late.synch {N} (h : x.Late U N) :
    ∀ᶠ i in U.f, TagSynch (Sunup.depth q.p N)
      (g.tags q.p (g.d.highFold (x.visit.k i)).turn) (g.lids q.p) :=
  h.mono fun _ hi => Sunup.turns _ fun _ => hi.high _

lemma Good.atZero {b} (h : x.Good U b) : x.Late U 0 :=
  h.nonneg.mono fun _ hi => ⟨fun a => hi a, fun _ => abs_nonneg _⟩

end Afterglow
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

