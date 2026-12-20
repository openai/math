module
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Powers
public import OAI.NumberTheory.HeckeWeil.G.UBlocks

/-!
# Graph laws on ultralimit webs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Graph

open OAI.NumberTheory.HeckeWeil AR G Filter

open OAI.NumberTheory.Transcendence.Schanuel.CAT UL G.Ultra
open scoped Topology

variable {ι : Type 1} (u : Ultrafilter ι) {F : ι → Frame}

/-- Pointwise powers. -/
@[instance_reducible] def ultraPowers (A : ∀ i, Powers (F i)) :
    Powers (frame u F) where
  obj n i := (A i).obj n
  glue n m k h := Ultra.total u (fun i => (A i).glue n m k h)

theorem ultraPowers_usual (A : frame u F) :
    ultraPowers u (fun i => usual (A i)) = usual A := by
  refine (ultraPowers u _).eq_usual A rfl (fun _ => rfl) (fun m => ?_) (fun n m k h => ?_)
  · rw [swap_total, unitor_total, seq_total]
    rfl
  · change _ ≍ (_ ≫ᵍ _ ⊠ᵍ Ultra.total u _)
    rw [assoc_total, id_total, par_total, seq_total]
    rfl

namespace General

variable [∀ i, Copies (F i)] (A : ∀ i, Powers (F i))

theorem sumGate_ultra (J I L : Slots) (n : ℕ) (e : (J × I) ≃ L) :
    sumGate (ultraPowers u A) J I L n e = Ultra.total u (fun i => sumGate (A i) J I L n e) := by
  simp only [sumGate, assoc_total, inv_total, fuse_total, id_total, par_total, perm_total,
    seq_total]
  rfl

theorem cylGate_ultra (I : Slots) (n m k : ℕ) (h : n + m = k) :
    cylGate (ultraPowers u A) I n m k h = Ultra.total u (fun i => cylGate (A i) I n m k h) := by
  unfold cylGate ultraPowers
  simp only [assoc_total, id_total, par_total, seq_total]
  rfl

theorem swapGate_ultra (n m k : ℕ) (h : n + m = k) :
    swapGate (ultraPowers u A) n m k h = Ultra.total u (fun i => swapGate (A i) n m k h) := by
  unfold swapGate
  rw [← ctrl_total]
  refine congrArg _ (funext fun i => ?_)
  cases i
  · rfl
  · simp only [ultraPowers, inv_total, swap_total, seq_total]

variable {u A} [Free u] {W : ∀ i, Web (F i)}
    [∀ i, Lat (W i)] [∀ i, Blocks (W i)]
    {K : Type} [Field K]

/-- The graph laws pass to ultralimits. -/
theorem laws_ultra {t : ι → ℝ} {a : ℝ}
    (ht : Tendsto t u (𝓝 a))
    (x : ∀ i, Plots K (W i) (A i)) (y : Plots K (web u W) (ultraPowers u A))
    (hx : ∀ i, Laws (t i) (x i))
    (hy : ∀ {I n} (c : Code K I n), Lim (fun i => x i c) (y c)) :
    Laws a y where
  range c :=
    ⟨(lim_anchor ht.neg).le (hy c) (.of_forall fun i => ((hx i).range c).1),
     (hy c).le lim_zero (.of_forall fun i => ((hx i).range c).2)⟩
  shape c :=
    tendsto_nhds_unique_of_eventuallyEq ((hy c).size.pow 2)
      (ht.neg.mul (hy c).len) (.of_forall fun i => (hx i).shape c)
  axes {I n} c h := by
    refine (hy c).eq (lim_stack I ?_) (fun i => (hx i).axes c h)
    intro j
    split
    · exact lim_anchor ht.neg
    · exact lim_zero
  sum J I L n e c z h := by
    rw [sumGate_ultra]
    exact (hy z).eq ((lim_stack J (fun j => hy (c j))).gact _)
      (fun i => (hx i).sum _ _ _ _ _ _ _ h)
  cyl I n m k e c z h := by
    rw [cylGate_ultra]
    exact (hy z).eq (((hy c).gten lim_zero).gact _)
      (fun i => (hx i).cyl _ _ _ _ _ _ _ h)
  swap n m k e z h := by
    rw [swapGate_ultra]
    refine (hy z).eq (((lim_stack .two ?_).gmix _ _).gact _)
      (fun i => (hx i).swap _ _ _ _ _ h)
    intro j
    cases j
    · exact lim_anchor ht.neg
    · exact lim_zero

end General
end OAI.NumberTheory.BSD.RADCOM.Graph
