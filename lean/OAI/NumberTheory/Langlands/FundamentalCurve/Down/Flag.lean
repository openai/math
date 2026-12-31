module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Sounding
import OAI.NumberTheory.Langlands.Meter.Joint

/-! Ward meters are determined by record-coordinate events and all two-sided threshold flags. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Set Filter Var

variable {L : Type} [Lattice L] [BoundedOrder L] [Ranked L]

private theorem both_sides {m n : Meter L ℝ}
    (ge : ∀ x, m.cell (Ici x) = n.cell (Ici x))
    (le : ∀ x, m.cell (Iic x) = n.cell (Iic x)) :
    m = n := by
  apply Meter.ext_of_generateFrom (borel_eq_generateFrom_Ici ℝ).symm
  rintro _ ⟨x,rfl⟩
  refine ⟨ge _,?_⟩
  obtain ⟨u,h,lt,t⟩ := exists_seq_strictMono_tendsto x
  rw [compl_Ici, show Iio x = ⋃ i, Iic (u i) by
    ext y
    simp only [mem_Iio,mem_iUnion,mem_Iic]
    exact ⟨fun h => (t.eventually (lt_mem_nhds h)).exists.imp fun _ => le_of_lt,
      fun ⟨i,h⟩ => h.trans_lt (lt i)⟩]
  let := Ranked.metricSpace L
  let : RankMetric L := ⟨fun _ _ => rfl⟩
  have hm : Monotone (fun i => Iic (u i)) :=
    fun _ _ e => Iic_subset_Iic.mpr (h.monotone e)
  exact tendsto_nhds_unique ((m.tendsto_cell_iUnion (fun _ => measurableSet_Iic) hm).congr
    (fun _ => le _)) (n.tendsto_cell_iUnion (fun _ => measurableSet_Iic) hm)

private theorem ext_sub {V : Type} [MeasurableSpace V] {p : V → Prop}
    {m n : Meter L (Subtype p)}
    (e : m.map Subtype.val measurable_subtype_coe = n.map Subtype.val measurable_subtype_coe) :
    m = n := by
  apply Meter.ext
  rintro _ ⟨E,hE,rfl⟩
  simpa only [Meter.cell_map _ hE] using congrArg (fun m => m.cell E) e

variable {M : ModeAlg} {Λ I : Type} [MeasurableSpace Λ] [Fintype I]

namespace Ward

omit [MeasurableSpace Λ] in
private theorem zero_flag (b : Bool) (k : I → Knob M) (t : ℝ) :
    flag (Λ := Λ) b k 0 t = if t ≤ 0 then univ else ∅ := by
  ext w
  change (t ≤ Pier.wage b * w.read k 0) ↔ _
  rw [show w.read k 0 = 0 from w.2.property.vanish k 0 (fun _ => .inl rfl), mul_zero]
  split <;> simp_all

theorem unique_meter {m n : Meter L (Ward M Λ I)}
    (record : ∀ E, MeasurableSet E → m.cell (Prod.fst ⁻¹' E) = n.cell (Prod.fst ⁻¹' E))
    (flags : ∀ x, x ≠ 0 → ∀ b k t, m.cell (flag b k x t) = n.cell (flag b k x t)) :
    m = n := by
  apply Meter.ext_prod
  · apply Meter.ext
    intro E hE
    rw [Meter.cell_fst _ hE, Meter.cell_fst _ hE, record _ hE]
  apply ext_sub
  apply Meter.ext_pi; intro k
  apply Meter.ext_pi; intro x
  suffices h : m.map _ (meas k x) = n.map _ (meas k x) by
    simp only [Meter.marginal, Meter.snd, Meter.map_map]
    exact h
  have f (b t) : m.cell (flag b k x t) = n.cell (flag b k x t) := by
    by_cases hx : x = 0
    · rw [hx,zero_flag]
      split <;> simp
    exact flags x hx ..
  apply both_sides
  · intro t
    rw [Meter.cell_map _ measurableSet_Ici,Meter.cell_map _ measurableSet_Ici,
      show read (Λ := Λ) k x ⁻¹' Ici t = flag true k x (2*t) by
        ext; simp [flag,Pier.wage]]
    exact f ..
  · intro t
    rw [Meter.cell_map _ measurableSet_Iic,Meter.cell_map _ measurableSet_Iic,
      show read (Λ := Λ) k x ⁻¹' Iic t = flag false k x (-2*t) by
        ext; simp [flag,Pier.wage]]
    exact f ..

end Ward
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
