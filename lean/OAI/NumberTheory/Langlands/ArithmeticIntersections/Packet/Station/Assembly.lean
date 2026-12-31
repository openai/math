module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Result
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WeakEnergy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Lens
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Chart
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.RunIndisc
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.RunExists
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.LensApply
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StabilizeConstruction.StabilizeClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.Placement

/-!
# Station: indiscernibilize, stabilize and assemble
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup
open scoped Topology

namespace Station

open Epoch

private theorem ramsey_real : ∃ P : Plan ℝ, P.Ramsey := by
  let P : Plan ℝ :=
    { Index := Place
      u := orderFrame
      ci := inferInstance
      pos := fun k x => ⌊clock k (Real.exp x) - clock k 0⌋
      lt := by
        intro x y h
        filter_upwards [(clock_gap (Real.exp_lt_exp.mpr h)).eventually
          (eventually_ge_atTop 1)] with k hk
        have := Int.floor_mono (show (clock k (Real.exp x) - clock k 0) + 1 ≤
          clock k (Real.exp y) - clock k 0 from by linarith)
        rw [Int.floor_add_one] at this
        exact lt_of_lt_of_le (lt_add_one _) this }
  refine ⟨P, ?_⟩
  intro κ _ _ e e' he he'
  let extend (e : κ → ℝ) : WithBot κ → ℝ := WithBot.recBotCoe 0 (Real.exp ∘ e)
  have mono (e : κ → ℝ) (h : StrictMono e) : StrictMono (extend e) := by
    intro i j h'
    induction j using WithBot.recBotCoe with
    | bot => exact (not_lt_bot h').elim
    | coe j =>
      induction i using WithBot.recBotCoe with
      | bot => exact Real.exp_pos (e j)
      | coe i => exact Real.exp_lt_exp.mpr (h (WithBot.coe_lt_coe.mp h'))
  have : Finite (WithBot κ) := inferInstanceAs (Finite (Option κ))
  exact clock_indisc (mono e he) (mono e' he')
    (fun a (i : κ) => ⌊a i - a ⊥⌋)
    (by intros; funext; rw [add_sub_add_right_eq_sub])

theorem exists_ramsey (ι : Type) [LinearOrder ι] : ∃ P : Plan ι, P.Ramsey := by
  obtain ⟨p,hp⟩ := ramsey_real
  let u : UFrame (Finset ι) := ⟨Ultrafilter.of atTop⟩
  let f (s : Finset ι) (i : ι) : ℝ := (s.filter (· < i)).card
  have h {i j : ι} (hij : i < j) : ∀ᶠ s in u.f, f s i < f s j := by
    apply Ultrafilter.of_le
    filter_upwards [eventually_finset_mem_atTop i] with s hs
    refine Nat.cast_lt.mpr (Finset.card_lt_card ⟨?_,?_⟩)
    · intro x hx
      have hh := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hh.1,hh.2.trans hij⟩
    · exact fun r => lt_irrefl i (Finset.mem_filter.mp
        (r (Finset.mem_filter.mpr ⟨hs,hij⟩))).2
  let P : Plan ι :=
    { Index := Finset ι × p.Index
      u := u.prod p.u
      ci := inferInstance
      pos := fun x => p.pos x.2 ∘ f x.1
      lt := fun hij => u.eventually_prod.mpr ((h hij).mono fun _ hs => p.lt hs) }
  refine ⟨P,?_⟩
  intro κ _ _ e e' he he'
  have mono (e : κ → ι) (he : StrictMono e) : ∀ᶠ s in u.f, StrictMono (f s ∘ e) := by
    simp only [StrictMono,eventually_all]
    exact fun _ _ lt => h (he lt)
  ext t
  change (∀ᶠ s in u.f, t ∈ p.u.f.map (fun k => p.pos k ∘ (f s ∘ e))) ↔
         (∀ᶠ s in u.f, t ∈ p.u.f.map (fun k => p.pos k ∘ (f s ∘ e')))
  refine eventually_congr ?_
  filter_upwards [mono e he, mono e' he'] with _ hs ht using by rw [hp _ _ hs ht]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  {K : WordKit} [T2Space G]

open scoped ENNReal

theorem formula_of_energized {ι : Type} [LinearOrder ι] [NoMinOrder ι]
    {B : Station G ι K} {T : K.Stabilization} {m : B.MDS}
    {h : ℝ → Profile G → ℝ≥0∞} {E : (TimeGroup G → ℝ) → ℝ≥0∞}
    (he : (B.forum T m).Energized h E) :
    B.Formula T h E := by
  refine formula_of_cost m T he.affine he.energy (fun i p hp b hb f => ?_)
  have := he.cost_eq i p b hb f
  rw [slot_forum_high _ _ _ _ hp, size_high p hp] at this
  exact this

theorem certify [SecondCountableTopology G] [WeakEnergy]
    (B : Station G ℝ K) (T : K.Stabilization) (m : B.MDS) (h : B.Indisc T) :
    ∃ h E, (B.forum T m).Energized h E :=
  WeakEnergy.certify _ (B.weak_forum T m) (B.indisc_forum T m h)

theorem assemble [PrepTheory] [WeakEnergy] : Theorem := by
  intro G _ _ _ _ _ _ _ _ K A h
  have m := interpolation A h
  obtain ⟨P,hp⟩ := exists_ramsey ℝ
  obtain ⟨L,B,⟨R⟩⟩ := A.exists_run P
  let T := L.stabilize
  obtain ⟨_,_,he⟩ := certify B T (R.mds m) (R.indisc hp T)
  exact ⟨m,P,L,B,T,⟨R⟩,R.mds m,R.indisc hp T,_,_,formula_of_energized he⟩

end Station
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
