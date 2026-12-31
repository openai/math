module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial.Success
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.WindOps

/-!
# Freeze a probe on lag fibers

The pre-offsets may be chosen on the lag timeline. Eligibility
survives freezing to the limit on each lag fiber.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial

open Filter _root_.Topology LatticeModifications

variable {I A : Type}

abbrev Sweep.Times (k : Sweep I A) := Σ _ : I, k.J
abbrev Sweep.during (k : Sweep I A) (U : UFrame I) : UFrame k.Times := U.bind k.frame

section
variable {X : Type} [TopologicalSpace X] {U : UFrame I} {k : Sweep I A}

private lemma condense [RegularSpace X] {f : k.Times → X} {g : I → X} {a : X}
    (h : Tendsto f (k.during U).f (𝓝 a))
    (hg : ∀ᶠ i in U.f, Tendsto (fun j => f ⟨i,j⟩) (k.frame i).f (𝓝 (g i))) :
    Tendsto g U.f (𝓝 a) := by
  intro s hs
  change ∀ᶠ i in U.f, g i ∈ s
  obtain ⟨d,hd,c,sub⟩ := exists_mem_nhds_isClosed_subset hs
  filter_upwards [U.eventually_bind.mp (h.eventually (show ∀ᶠ x in 𝓝 a, x ∈ d from hd)), hg]
    with i hi gi
  exact sub (c.mem_of_tendsto gi hi)

end

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {s : Stage g.d.N} {k : Sweep I s.Packet}

/-- Freeze pre-motion on each lag fiber independently. -/
def frozen (e : Excursion g K s k.Times) : Excursion g K s I :=
  ⟨e.d, e.n, fun i => (k.frame i).f.limUnder fun j => e.pre ⟨i,j⟩⟩

variable {U : UFrame I} {e : Excursion g K s k.Times} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I} {S : Finset Nat.Primes}

lemma fiber_pre (h : e.OK S (k.during U)) :
    ∀ᶠ i in U.f,
      Tendsto (fun j => e.pre ⟨i,j⟩) (k.frame i).f (𝓝 ((frozen e).pre i)) := by
  obtain ⟨g,lim⟩ := h.lim
  obtain ⟨D,c,hd⟩ := exists_compact_mem_nhds g
  have h' : ∀ᶠ ij in (k.during U).f, e.pre ij ∈ D := lim hd
  filter_upwards [U.eventually_bind.mp h'] with i h
  obtain ⟨a, _, t⟩ := c.ultrafilter_le_nhds ((k.frame i).ultra.map (fun j => e.pre ⟨i,j⟩))
    (le_principal_iff.mpr h)
  have t' : Tendsto (fun j => e.pre ⟨i,j⟩) (k.frame i).f (𝓝 a) := t
  exact (limUnder_eq_iff ⟨a,t'⟩).mp rfl

lemma fiber_hue (h : e.OK S (k.during U)) :
    ∀ᶠ i in U.f, ∀ c,
      Tendsto (fun j => e.hue ⟨i,j⟩ c) (k.frame i).f (𝓝 ((frozen e).hue i c)) :=
  (fiber_pre h).mono fun _ hi _ => Config.tendsto_relag hi tendsto_const_nhds

theorem eligible_frozen (h : e.Eligible S (k.during U) (x.reindex Sigma.fst)) :
    (frozen e).Eligible S U x where
  nonempty := h.nonempty
  all a ha := by
    obtain ⟨c,lim,hr⟩ := h.all a ha
    exact ⟨c, condense lim ((fiber_hue h.ok).mono fun _ hi => hi _), hr⟩
  ok := {
    prime := h.ok.prime
    stabilizes := h.ok.stabilizes
    kernel := by
      filter_upwards [fiber_pre h.ok, U.eventually_bind.mp h.ok.kernel] with i ti hi a
      have t : Tendsto (fun j => e.curr ⟨i,j⟩) (k.frame i).f (𝓝 ((frozen e).curr i)) :=
        ti.mul tendsto_const_nhds
      have tg := (g.frob.continuous.tendsto _).comp (tendsto_pi_nhds.mp t a)
      exact isClosed_singleton.mem_of_tendsto tg (hi.mono fun _ hk => hk a)
    lim := by
      obtain ⟨c,l⟩ := h.ok.lim
      exact ⟨c, condense l (fiber_pre h.ok)⟩
  }

lemma fiber_roll (h : e.OK S (k.during U)) :
    ∀ᶠ i in U.f, Tendsto
      (fun j => e.roll ⟨i,j⟩ (k.turns i j) * ((frozen e).roll i (k.turns i j))⁻¹)
      (k.frame i).f (𝓝 1) := by
  filter_upwards [fiber_pre h] with i hi
  have t := hi.mul (tendsto_const_nhds (x := ((frozen e).pre i)⁻¹))
  rw [mul_inv_cancel] at t
  refine t.congr fun j => ?_
  change _ = _ * e.d.frobs _ * (_ * e.d.frobs _)⁻¹
  simp [mul_assoc]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial
