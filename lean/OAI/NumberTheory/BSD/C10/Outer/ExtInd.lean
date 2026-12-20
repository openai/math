module

public import OAI.NumberTheory.BSD.C10.Indice
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.PointedLimit

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.BSD.C10

/-- Index for the outer realization, with selection type α. -/
abbrev ExtInd (α : Type) := α × ℕ × Ind

namespace ExtInd

variable (α : Type)

/-- Keep only the (spread,wave) index. -/
def forget (i : ExtInd α) : Ind := i.2.2

variable [Preorder α] [(atTop : Filter α).NeBot]

/-- Outer selection ultrafilter. -/
def sel : Ultrafilter α := Ultrafilter.of atTop

lemma sel_le : (sel α : Filter α) ≤ atTop := Ultrafilter.of_le _

/-- Ultrafilter for the outer realization. -/
def ultra : Ultrafilter (ExtInd α) :=
  (sel α).bind fun s => free.bind fun n => indFilter.map fun i => (s,n,i)

lemma eventually_ultra {P : ExtInd α → Prop} :
    (∀ᶠ i in ultra α, P i) ↔ (∀ᶠ s in sel α, ∀ᶠ n in free, ∀ᶠ i in indFilter, P (s,n,i)) :=
  Iff.rfl

lemma tendsto_sel : Tendsto (fun i : ExtInd α => i.1) (ultra α) (sel α) := by
  rw [tendsto_iff_forall_eventually_mem]
  intro S h
  exact (eventually_ultra α).mpr (Eventually.mono h fun _ hs => .of_forall fun _ =>
    .of_forall fun _ => hs)

lemma tendsto_sel_atTop : Tendsto (fun i : ExtInd α => i.1) (ultra α) atTop :=
  (tendsto_sel α).mono_right (sel_le α)

lemma tendsto_quad : Tendsto (fun i : ExtInd α => i.2.1) (ultra α) free := by
  rw [tendsto_iff_forall_eventually_mem]
  intro S h
  exact (eventually_ultra α).mpr (.of_forall fun _ =>
    Eventually.mono h fun _ hn => .of_forall fun _ => hn)

lemma tendsto_quad_atTop : Tendsto (fun i : ExtInd α => i.2.1) (ultra α) atTop :=
  (tendsto_quad α).mono_right free_le

lemma tendsto_forget : Tendsto (forget α) (ultra α) indFilter := by
  rw [tendsto_iff_forall_eventually_mem]
  intro S h
  exact (eventually_ultra α).mpr (.of_forall fun _ => .of_forall fun _ => h)

instance free_ultra : Transcendence.Schanuel.CAT.UL.Free (ultra α) :=
  ⟨_, tendsto_quad_atTop α⟩

variable {α}

/-- Iterated limits. -/
lemma tendsto_ultra {β : Type*} [TopologicalSpace β] {f : ExtInd α → β} {b : β}
    (g : α → ℕ → β) (h : α → β)
    (h₁ : ∀ᶠ s in sel α, ∀ᶠ n in free,
      Tendsto (fun i => f (s,n,i)) indFilter (𝓝 (g s n)))
    (h₂ : ∀ᶠ s in sel α, Tendsto (g s) free (𝓝 (h s)))
    (h₃ : Tendsto h (sel α) (𝓝 b)) :
    Tendsto f (ultra α) (𝓝 b) := by
  rw [tendsto_nhds]
  intro V hV hb
  change ∀ᶠ i in ultra α, f i ∈ V
  rw [eventually_ultra]
  filter_upwards [h₁, h₂, h₃.eventually_mem (hV.mem_nhds hb)] with s hs hs₂ hs₃
  filter_upwards [hs, hs₂.eventually_mem (hV.mem_nhds hs₃)] with n hn hn'
  exact hn.eventually_mem (hV.mem_nhds hn')

end ExtInd
end OAI.NumberTheory.BSD.C10
