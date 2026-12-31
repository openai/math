module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Thin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Budget
public import OAI.NumberTheory.Langlands.CutPays
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StripPack.DarbouxLower

/-!
# Obtaining budgets on a stage
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}

/-- Every positive depth below f works on all sufficiently small bins,
at almost every inverse shift. -/
def Bins (f : Profile G) (P : Cell G → ℝ → Prop) : Prop :=
  ∀ᵐ x ∂kappa G, ∀ d, 0 < d → d < f x → ∀ᶠ c in Cell.near x, P c d

theorem Bins.mono {f : Profile G} {P Q : Cell G → ℝ → Prop} (b : Bins f P)
    (h : ∀ c d, 0 < d → P c d → Q c d) : Bins f Q :=
  Eventually.mono b fun _ e d hd de => (e d hd de).mono fun c => h c d hd

namespace PreForum

variable (T : PreForum G ι S)

theorem exact_horizon {i j : ι} (h : i < j) (c : Cell G) {d : ℝ} (hd : 0 ≤ d) :
    (T.horizon j i c d).FlatExact (T.gauge j) :=
  RawPP.Height.Pays.flatExact (T.pays j (fun _ : Unit => i) (fun _ => c) (fun _ => d) (fun _ => h) (fun _ => hd)
    (by intro x y ne; exact absurd (Subsingleton.elim x y) ne))
      (fun _ => zero_le_one) (i := ()) zero_lt_one

variable {κ : Type} [Fintype κ] {r : ℝ}

private theorem budget_packs (B : κ → StripPack G)
    (e : r ≤ ∑ k, (B k).profile.mass)
    {i : κ → ι} {j : ι} (hi : ∀ k, i k < j) (inj : Function.Injective i)
    {P : S.Window → Prop}
    (p : ∀ k a, P (T.horizon j (i k) ((B k).strip a).cell ((B k).strip a).age)) :
    (T.gauge j).Budget r P := by
  let u : (Σ k, (B k).ι) → Strip G := fun a => (B a.1).strip a.2
  refine ⟨(Σ k, (B k).ι), inferInstance,
    (fun a => T.horizon j (i a.1) (u a).cell (u a).age),
    @PreForum.pays _ _ _ _ _ _ _ _ _ _ T j (Σ k, (B k).ι) inferInstance (fun a => i a.1)
    (fun a => (u a).cell) (fun a => (u a).age) (fun a => hi a.1)
    (fun a => (u a).pos.le) ?_, ?_, fun a => p a.1 a.2⟩
  · rintro ⟨k, a⟩ ⟨l, b⟩ ne eq
    obtain rfl : k = l := inj eq
    exact (B k).disjoint fun h => ne (by cases h; rfl)
  · rw [Fintype.sum_sigma]
    apply e.trans
    refine Finset.sum_le_sum fun k _ => ?_
    rw [StripPack.mass_profile]
    refine Finset.sum_le_sum fun a _ => ?_
    dsimp only [u]
    rw [Strip.mass_eq, T.scale (hi k) _ ((B k).strip a).pos.le]

variable [T2Space G] [SecondCountableTopology G]
variable {α : Type*} {l : Filter α}

theorem eventually_budget_family {f : κ → Profile G} (hr : r < ∑ k, (f k).mass)
    {i : α → κ → ι} {j : α → ι}
    (h : ∀ᶠ x in l, (∀ k, i x k < j x) ∧ Function.Injective (i x))
    {P : α → S.Window → Prop}
    (p : ∀ k, Bins (f k) (fun c d => ∀ᶠ x in l, P x (T.horizon (j x) (i x k) c d))) :
    ∀ᶠ x in l, (T.gauge (j x)).Budget r (P x) := by
  have ex : ∃ ε : ℝ, 0 < ε ∧ r < ∑ k, ((f k).mass - ε) := by
    have c : Continuous (fun ε => ∑ k, ((f k).mass - ε)) := by fun_prop
    have a : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    exact (a.and ((c.continuousAt (x := 0)).continuousWithinAt.eventually
      (eventually_gt_nhds (by simpa using hr)))).exists
  obtain ⟨ε, he, e⟩ := ex
  choose B win mass using fun k => StripPack.exists_lower_sum (f k) _ (p k) he
  have k : r ≤ ∑ k, (B k).profile.mass :=
    e.le.trans (Finset.sum_le_sum fun k _ => (mass k).le)
  filter_upwards [h, eventually_all.mpr (fun k => eventually_all.mpr (win k))]
    with x hx w using T.budget_packs B k hx.1 hx.2 w

theorem eventually_budget {f : Profile G} (hr : r < f.mass)
    {i j : α → ι} (h : ∀ᶠ x in l, i x < j x) {P : α → S.Window → Prop}
    (p : Bins f (fun c d => ∀ᶠ x in l, P x (T.horizon (j x) (i x) c d))) :
    ∀ᶠ x in l, (T.gauge (j x)).Budget r (P x) :=
  T.eventually_budget_family (f := fun _ : Unit => f) (by simpa)
    (i := fun x _ => i x)
    (h.mono fun _ hx => ⟨fun _ => hx, fun _ _ _ => Subsingleton.elim ..⟩) (fun _ => p)

/-- Uniform version. -/
theorem eventually_budget_all {f : Profile G} (hr : r < f.mass)
    {P : α → ι → ι → S.Window → Prop}
    (p : Bins f (fun c d => ∀ᶠ x in l, ∀ i j, i < j → P x i j (T.horizon j i c d))) :
    ∀ᶠ x in l, ∀ i j, i < j → (T.gauge j).Budget r (P x i j) := by
  let ρ := {s : ι × ι // s.1 < s.2}
  let L := l.curry (⊤ : Filter ρ)
  have k : ∀ᶠ u in L, (T.gauge u.2.val.2).Budget r (P u.1 u.2.val.1 u.2.val.2) := by
    apply T.eventually_budget hr (i := fun u => u.2.val.1) (.of_forall fun u => u.2.prop)
    filter_upwards [p] with y py
    intro d hd he
    obtain ⟨U, u, h⟩ := py d hd he
    refine ⟨U, u, fun c hc => eventually_curry_iff.mpr ?_⟩
    filter_upwards [h c hc] with x hx using .of_forall fun v => hx _ _ v.prop
  rw [eventually_curry_iff] at k
  filter_upwards [k] with x hx using fun i j h => eventually_top.mp hx ⟨(i, j), h⟩

end PreForum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
