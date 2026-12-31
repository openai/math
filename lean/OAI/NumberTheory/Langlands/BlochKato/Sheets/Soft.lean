module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Permit
public import OAI.NumberTheory.Langlands.BlochKato.Radar.JetLaws

/-!
# Soft phase fields
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section _root_.MeasureTheory _root_.Topology Filter
open Transverse
open scoped ENNReal NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {R : Radar F} {M : F.Model} {p : Nat.Primes}

namespace Soft
variable {x y : PhasePair G p → F}

theorem simple (f : SimpleFunc (PhasePair G p) F) : Soft R (fun z => f z) :=
  ⟨fun _ => f, .of_forall fun z => by simp⟩

theorem const (x : F) : Soft R (fun _ : PhasePair G p => x) :=
  simple (SimpleFunc.const _ x)

theorem congr (h : Soft R x) (e : x =ᵐ[legMeasure G p] y) : Soft R y := by
  obtain ⟨a,t⟩ := h
  exact ⟨a, (t.and e).mono fun z ⟨u,v⟩ => by rw [← v]; exact u⟩


theorem bind {ι : Type*} (u : SimpleFunc (PhasePair G p) ι)
    {x : ι → PhasePair G p → F} (h : ∀ i, Soft R (x i)) :
    Soft R (fun z => x (u z) z) := by
  choose a ha using h
  refine ⟨fun n => u.bind (fun i => a i n), ?_⟩
  filter_upwards [(eventually_all_finset u.range).mpr (fun i _ => ha i)] with z hz
  exact hz (u z) (u.mem_range_self z)

private theorem combine (hx : Soft R x) (hy : Soft R y) (op : F → F → F)
    (h : ∀ g : Gap F, ∀ a b c d, g (op a c) (op b d) ≤ g a b + g c d) :
    Soft R (fun z => op (x z) (y z)) := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  refine ⟨fun n => ((u n).pair (v n)).map (Function.uncurry op), ?_⟩
  filter_upwards [hu,hv] with z a b
  have l := a.1.add b.1
  have r := a.2.add b.2
  rw [add_zero] at l r
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
      (fun _ => zero_le) (fun _ => h _ _ _ _ _),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds r
      (fun _ => zero_le) (fun _ => h _ _ _ _ _)⟩

theorem inf (hx : Soft R x) (hy : Soft R y) : Soft R (fun z => x z ⊓ y z) :=
  hx.combine hy _ Gap.inf_cross

theorem sup (hx : Soft R x) (hy : Soft R y) : Soft R (fun z => x z ⊔ y z) :=
  hx.combine hy _ Gap.sup_cross

theorem bind_meas {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} (u : SimpleFunc α ι)
    {f : ι → α → β} (h : ∀ i, AEMeasurable (f i) μ) :
    AEMeasurable (fun z => f (u z) z) μ := by
  let s (i : u.range) := {x | u x = i.val}
  have hs : ⋃ i, s i = Set.univ := Set.eq_univ_of_forall fun z =>
    Set.mem_iUnion.mpr ⟨⟨_, u.mem_range_self z⟩,rfl⟩
  rw [← Measure.restrict_univ (μ := μ), ← hs]
  refine AEMeasurable.iUnion fun i => ((h i.val).restrict).congr ?_
  filter_upwards [ae_restrict_mem (s := s i) (u.measurableSet_fiber _)] with z hz
  change u z = i.val at hz
  rw [hz]

theorem gap (hx : Soft R x) (hy : Soft R y) (jet : R.JetLaws) (hp : p ∈ B.good) :
    AEMeasurable (fun z => R.j p z (x z) (y z)) (legMeasure G p) := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun n z => R.j p z (u n z) (v n z)) (fun n =>
      bind_meas (u n) (f := fun i z => R.j p z i (v n z)) fun i =>
      bind_meas (v n) (jet.meas hp i)) ?_
  filter_upwards [hu,hv] with z a b
  let g := R.j p z
  have tri (a b c d) : g a b ≤ g c d + (g a c + g d b) := by
    refine (g.triangle a c b).trans ((add_le_add le_rfl (g.triangle c d b)).trans ?_)
    rw [add_left_comm]
  have t := tendsto_const_nhds (x := g (x z) (y z)) (f := (atTop : Filter ℕ))
  have l := (ENNReal.tendsto_sub (Or.inr (by simp))).comp (t.prodMk_nhds (a.2.add b.1))
  have r := t.add (a.1.add b.2)
  rw [add_zero, tsub_zero] at l
  rw [add_zero, add_zero] at r
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le l r
    (fun n => tsub_le_iff_right.mpr (tri _ _ _ _)) (fun _ => tri _ _ _ _)

theorem monoCut (hx : Soft R x) (jet : R.JetLaws) (hp : p ∈ B.good) (a b : ℝ) :
    Soft R (fun z => F.monoCut p a b (x z)) := by
  obtain ⟨u,hu⟩ := hx
  refine ⟨fun n => (u n).map (F.monoCut p a b), ?_⟩
  filter_upwards [hu] with z hz
  simp only [SimpleFunc.map_apply, Fam.monoCut, (jet.inv_j hp z).cut]
  exact hz

variable {ι : Type*} {f : ι → PhasePair G p → F}

theorem fin_sup (s : Finset ι) (h : ∀ i, Soft R (f i)) :
    Soft R (fun z => s.sup (fun i => f i z)) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sup_empty]; exact const _
  | insert i s _ ih => simp only [Finset.sup_insert]; exact (h i).sup ih

theorem iSup [Finite ι] (h : ∀ i, Soft R (f i)) :
    Soft R (fun z => ⨆ i, f i z) := by
  let := Fintype.ofFinite ι
  simpa only [Finset.sup_univ_eq_iSup] using fin_sup Finset.univ h

theorem fin_inf (s : Finset ι) (h : ∀ i, Soft R (f i)) :
    Soft R (fun z => s.inf (fun i => f i z)) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.inf_empty]; exact const _
  | insert i s _ ih => simp only [Finset.inf_insert]; exact (h i).inf ih

theorem iInf [Finite ι] (h : ∀ i, Soft R (f i)) :
    Soft R (fun z => ⨅ i, f i z) := by
  let := Fintype.ofFinite ι
  simpa only [Finset.inf_univ_eq_iInf] using fin_inf Finset.univ h

theorem span {s T} (l : SimpleFunc (PhasePair G p) (Permit.Band s T))
    (hx : Soft R x) (jet : R.JetLaws) (hp : p ∈ B.good) :
    Soft R (fun z => Permit.span p (l z) (x z)) :=
  bind l (x := fun L z => Permit.span p L (x z)) fun L =>
    fin_sup L (fun _ => hx.monoCut jet hp _ _)

theorem gaps (hx : Soft R x) (jet : R.JetLaws) (hp : p ∈ B.good) : Gaps R x where
  rhs _ := gap (const _) hx jet hp
  lhs _ _ _ := gap ((hx.inf (const _)).sup (const _)) (const _) jet hp

end Soft

theorem Centers.level {S} {t : Trial F S} (h : Centers R M t) (jet : R.JetLaws) :
    t.Level R M :=
  ⟨fun p hp => h.good ⟨p,hp⟩,
    fun p => ⟨(h.center p).floats, fun s t => ((h.center p).soft s t).gaps jet (h.good p)⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.Sheets
