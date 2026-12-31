module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Ruby
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.AimRegular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.SlotRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RubyBox

/-!
# Ruby laws at focus
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter
open scoped Topology

theorem Box.exists_small_depth (x : ℝ) {L : ℝ} (hL : 0 < L) {u : ℝ} (hu : 0 < u)
    (p : Nat.Primes) {s : ℝ} (hs : 0 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Box L, x ∈ B.band.interior ∧ B.mass < u ∧
      max (s * Real.exp x - ε) 0 ≤ B.lowerDepth p s := by
  have h1 : ∀ᶠ δ in 𝓝 (0:ℝ), x+δ-(x-δ) < L :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa)
  have h2 : ∀ᶠ δ in 𝓝 (0:ℝ), δ * (x+δ-(x-δ)) < u :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa)
  have h3 : ∀ᶠ δ in 𝓝 (0:ℝ), s * Real.exp x - ε <
      max (s - δ * logPrime p) 0 * Real.exp (x-δ) :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds
      (by simpa [max_eq_left hs])
  obtain ⟨δ,hδ,j,k,r⟩ := (eventually_mem_nhdsWithin.and
    ((h1.and (h2.and h3)).filter_mono nhdsWithin_le_nhds) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), _).exists
  change 0 < δ at hδ
  have a := sub_lt_self x hδ
  have b : x < x + δ := lt_add_of_pos_right x hδ
  refine ⟨⟨⟨x-δ,x+δ,a.trans b,j.le⟩,δ,hδ⟩,⟨a,b⟩,k,max_le r.le ?_⟩
  exact mul_nonneg (le_max_right ..) (Real.exp_pos _).le

namespace KernelSource

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem eventually_fit (k : KernelSource R G) (w : ℝ) {z : TimeGroup G}
    {L : ℝ} {B : Box L} (hx : z.1.toAdd ∈ B.band.interior) :
    ∀ᶠ f in k.focusing w z, f ≤ B.profile := by
  have h : Continuous (fun y : TimeGroup G => y.1.toAdd) := continuous_fst
  filter_upwards [k.eventually_focus w
    ((h.tendsto z) (Ioc_mem_nhds hx.1 hx.2)) B.pos] with f hf y
  rw [Box.profile_apply]
  split
  · exact hf.le y
  · rename_i he
    exact le_of_eq (not_ne_iff.mp (fun hy => he (hf.support hy)))

end KernelSource

end OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Arith Filter
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {l : t.Label G}

theorem Engaged.rubyLaws [T2Space G] [SecondCountableTopology G] [R.Ambient] [KernelAPI]
    (hl : l.Engaged) {s : Sample P G} {m : ℝ} (hk : l.source.Good s m)
    {F : Filter (Profile G)} {z : TimeGroup G} (hF : F ≤ l.source.focusing 1 z) :
    l.RubyLaws F (TimeGroup.scale z) := by
  have hr {u} (hu : 0 < u) : ∀ᶠ f in F, (t.T u).Rational (l.kernel u f) :=
    (KernelSource.aims_of_le (hF.trans
      (hk.regular.focusing_eq zero_lt_one hu z).le)).rational hk.toRankLaws hu tendsto_const_nhds
  have aux {p} (hp : p ∈ t.uses) {u v} (hu : 0 < u) (hv : u ≤ v) {ε} (hε : 0 < ε) :
      ∀ᶠ f in F, l.Red p u v f ∧
        (P.place p).VanishesTo (l.ruby p u v f) (max ((v-u) * TimeGroup.scale z - ε) 0) := by
    obtain ⟨B,hx,hb,d⟩ :=
      Box.exists_small_depth z.1.toAdd hl.tape.pos hu p (sub_nonneg.mpr hv) hε
    filter_upwards [(l.source.eventually_fit 1 hx).filter_mono hF, hr hu, hr (hu.trans_le hv)]
      with f hf h1 h2
    obtain ⟨a,b⟩ := hl.red_box hp hb hv hf h1 h2
    exact ⟨a, fun _ _ ha he => b ha (he.trans d)⟩
  exact ⟨hl.tape, fun hp hu hv => (aux hp hu hv zero_lt_one).mono fun _ h => h.1,
    fun hp hu hv _ e => (aux hp hu hv e).mono fun _ h => h.2⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
