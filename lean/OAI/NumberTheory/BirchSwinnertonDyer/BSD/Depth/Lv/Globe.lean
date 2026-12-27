module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Focus


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.P3.Vol BSD.P3.Germ Filter Topology

namespace BSD.Depth.Lv

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℂ C] [CostLinear ℂ C]
  {X Y : DSeq (Formal C)} {l : Label} {F G : Mat X Y} {v : ℂ → Mat X.base Y.base}

/-- Expansion on a disk. -/
def Expansion (D : Disk) (l : Label) (v : ℂ → Mat X.base Y.base) (F : Mat X Y) : Prop :=
  LBound D.r l F ∧ ∀ z ∈ D.set, v z = F.eval (z - D.c)

theorem expansion (h : EBound l F) (D : Disk) :
    Expansion D l (fun z => F.eval z) (F.center D.c 1) := by
  refine ⟨DWt.toLocal (h.center _ _) _,fun z _ => ?_⟩
  rw [h.entireEntries.eval_center]; simp

theorem Expansion.unique {D E : Disk} {m}
    (h : Expansion D l v F) (k : Expansion E m v G)
    (hd : 0 < D.r) (he : 0 < E.r) (hc : D.c = E.c) : F = G := by
  apply Mat.ext
  intro y x
  refine (h.1.isLocal y x).ext (𝕜 := ℂ) (k.1.isLocal y x) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0:ℂ) hd, Metric.closedBall_mem_nhds (0:ℂ) he]
    with z hz hz'
  have a := h.2 (z+D.c) (Disk.mem.mpr (by simpa using hz))
  have b := k.2 (z+E.c) (Disk.mem.mpr (by simpa using hz'))
  rw [add_sub_cancel_right,hc] at a
  rw [add_sub_cancel_right,a] at b
  exact congrArg (fun M => M y x) b

theorem plane_iff (v : ℂ → Mat X.base Y.base) (l : Label) :
    (∃ F : Mat X Y, EBound l F ∧ v = fun z => F.eval z) ↔
      ∀ D, 0 < D.r → ∃ F : Mat X Y, Expansion D l v F := by
  constructor
  · rintro ⟨F,h,rfl⟩ D _
    exact ⟨_, expansion h D⟩
  intro h
  obtain ⟨F,hF⟩ := h ⟨0,1,zero_le_one⟩ one_pos
  have f (r : ℝ) (hr : 0 < r) : Expansion ⟨0,r,hr.le⟩ l v F := by
    obtain ⟨_,k⟩ := h ⟨0,r,hr.le⟩ hr
    exact (k.unique hF hr one_pos rfl) ▸ k
  refine ⟨F,eWt_iff.mpr fun r hr =>
    (f (r+1) (by linarith)).1.lrestrict (le_add_of_nonneg_right zero_le_one),funext fun z => ?_⟩
  simpa using (f (‖z‖+1) (by positivity)).2 z (Disk.mem.mpr (by simp))

end BSD.Depth.Lv

end OAI.NumberTheory.BirchSwinnertonDyer
