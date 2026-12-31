module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.PayrollLimit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Topology
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ListsBasic

/-!
# A short spark whose turn still accounts for clearance
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas


open LatticeModifications Filter Topology
variable {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {v : Vista g K} {d : Donor K} {k : g.d.High → ℤ}

/-- One room's eligibility simultaneously here and after recutting. -/
lemma Vista.Safe.downspark (h : v.Safe d (g.d.highFold k))
    (nn : 0 ≤ k) (mono : Monotone k) (n : ℕ) (avoid : Supply.Face) :
    ∃ b : Spark g, b.slot = n ∧ Disjoint b.face avoid ∧ b.Short ∧
      (b.rotated d k).All (v.soloPlan d k).Fits := by
  let r := g.clock.extend (g.d.highLag d.p k)
  have room (i) : r i < v.B := by
    cases i
    · exact h.bound _
    · exact v.clear.P_pos
  have gap : ∀ᶠ e in 𝓝 (0:ℝ), ∀ i, e < v.B - r i := by
    rw [eventually_all]
    exact fun i => eventually_lt_nhds (sub_pos.mpr (room i))
  obtain ⟨e,⟨gaps,half⟩,pos⟩ := (((gap.and (eventually_lt_nhds
    (show (0:ℝ) < 1/2 by norm_num))).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))).exists
  change 0 < e at pos
  obtain ⟨t,rat,strict,tiny⟩ := g.clock.exists_short_strict g.d.nodup_order pos
  have rng : g.d.Range g.clock e t :=
    ⟨⟨strict, fun j => (tiny j).1, fun _ _ => (tiny _).2.trans half⟩, fun j => (tiny j).2⟩
  obtain ⟨s,disj,ok⟩ := Spark.exists_near n avoid t rng.eventually
  let b : Spark g := ⟨n,t,s⟩
  have sh : b.Short := ⟨fun a => (ok a).mono half.le, Spark.rat rat⟩
  refine ⟨b,rfl,disj,sh,(b.atTurn_all _).mpr fun a => Vista.cut_fits.mpr ?_⟩
  refine ⟨⟨⟨(ok a).regular.shift_highLag (fun i => nn i) mono _, ?_⟩,
    (sh.rat a).shift_lag d.p.property.pos (g.d.highFold k)⟩,
    (sh.short a).chamber_shift d.p.property.one_lt k⟩
  intro j
  rw [ClockData.shift_apply]
  exact (lt_sub_iff_add_lt.mp ((ok a).lt j |>.trans (gaps _)))

lemma Vista.Call.downspark (h : v.Call d k) (n : ℕ) (avoid : Supply.Face) :
    ∃ b : Spark g, b.slot = n ∧ Disjoint b.face avoid ∧ b.Short ∧
      (b.rotated d k).All (v.soloPlan d k).Fits :=
  h.safe.downspark h.nonneg h.mono n avoid

end OAI.NumberTheory.Langlands.ArithmeticShtukas
