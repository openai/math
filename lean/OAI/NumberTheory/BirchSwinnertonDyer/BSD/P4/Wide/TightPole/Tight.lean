module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TideGauge

/-! Fixed-support polynomial poles. -/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.TightPole

open BSD.Bound
variable {I J V : Type} {u : I → ℝ} {a b c : I → Pole V}

theorem comp (ha : TightPole u a) (s : J → I) : TightPole (u ∘ s) (a ∘ s) where
  supp := let ⟨t,h⟩ := ha.supp; ⟨t, fun j => h (s j)⟩
  eval v := (ha.eval v).comp s

theorem mono (ha : TightPole u a) {w} (e : Poly w u) : TightPole w a :=
  ⟨ha.supp, fun v => (ha.eval v).mono e⟩

theorem const (u : I → ℝ) (a : Pole V) : TightPole u (fun _ => a) :=
  ⟨⟨a.support, fun _ => le_rfl⟩, fun _ => Poly.const ..⟩

private theorem fin_sum (s : Finset V) (f : I → V → ℝ) (hf : ∀ v, Poly u (fun i => f i v)) :
    Poly u (fun i => ∑ v ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact .const ..
  | insert v s h ih => simp only [Finset.sum_insert h]; exact (hf v).add ih


theorem height_poly (ha : TightPole u a) (h : V → ℝ) :
    Poly u (fun i => height h (a i)) := by
  obtain ⟨s,hs⟩ := ha.supp
  refine ((Poly.const u (placeHeight h s)).add (fin_sum s (fun i v => |a i v|) (fun v => (ha.eval v).abs))).of_le' ?_
  intro i
  rw [abs_of_nonneg (height_nonneg ..)]
  exact add_le_add (placeHeight_mono h (hs i))
    (Finset.sum_le_sum_of_subset_of_nonneg (hs i) (by intros; positivity))

theorem degree (ha : TightPole u a) : Poly u (fun i => deg (a i)) :=
  (ha.height_poly 0).of_le' (fun _ => abs_deg_le_height ..)

theorem small (ha : TightPole u a) (h : V → ℝ) : SmallPole h u a :=
  (ha.height_poly h).moderate

theorem triangle (ha : TightPole u a) (hb : TightPole u b)
    (e : ∀ i v, |c i v| ≤ |a i v| + |b i v|) : TightPole u c where
  supp := by
    classical
    obtain ⟨s,hs⟩ := ha.supp
    obtain ⟨t,ht⟩ := hb.supp
    refine ⟨s ∪ t, fun i v h => Finset.mem_union.mpr ?_⟩
    by_contra! hv
    have va : v ∉ (a i).support := fun m => hv.1 (hs i m)
    have vb : v ∉ (b i).support := fun m => hv.2 (ht i m)
    simp at h va vb
    simpa [va,vb,h] using e i v
  eval v := ((ha.eval v).abs.add (hb.eval v).abs).of_le' (fun i => e i v)


theorem add (ha : TightPole u a) (hb : TightPole u b) : TightPole u (a+b) :=
  ha.triangle hb (fun _ _ => abs_add_le ..)

theorem piece (ha : TightPole u a) (hb : TightPole u b)
    (e : ∀ i v, c i v = a i v ∨ c i v = b i v) : TightPole u c :=
  ha.triangle hb fun i v => by rcases e i v with h|h <;> simp [h]

theorem sup (ha : TightPole u a) (hb : TightPole u b) : TightPole u (a ⊔ b) :=
  ha.piece hb (fun _ _ => max_choice ..)

theorem single (v : V) {x} (hx : Poly u x) : TightPole u (fun i => Finsupp.single v (x i)) where
  supp := ⟨{v}, fun _ => Finsupp.support_single_subset⟩
  eval w := by
    by_cases e : v = w
    · subst w; simpa
    · simpa [e] using (Poly.const u 0)

theorem update (ha : TightPole u a) (v : V) {x} (hx : Poly u x) :
    TightPole u (fun i => (a i).update v (x i)) := by
  apply ha.piece (single v hx)
  intro i w
  by_cases e : w = v
  · right; subst w; simp [update_self_apply]
  · left; exact update_of_ne _ _ e


theorem induction (ha : TightPole u a) (hb : TightPole u b)
    {P : (I → Pole V) → Prop} (refl : P a)
    (step : ∀ {v c d}, TightPole u c → TightPole u d →
      a ≤ c → (∀ i, Bump v (c i) (d i)) → P c → P d) (hab : a ≤ b) : P b := by
  classical
  suffices ∀ (s : Finset V), (∀ i, changes (a i) (b i) ⊆ s) → P b by
    obtain ⟨s,hs⟩ := ha.supp
    obtain ⟨t,ht⟩ := hb.supp
    exact this (s ∪ t) (fun i => (Finsupp.support_sub.trans (Finset.union_subset_union (hs i) (ht i))))
  intro s
  induction s using Finset.induction_on generalizing b with
  | empty =>
    intro h
    have : a = b := by
      ext i v
      by_contra! e
      exact Finset.notMem_empty v (h i (mem_changes.mpr e))
    exact this ▸ refl
  | insert v s _ ih =>
    intro h
    let mc := hb.update v (ha.eval v)
    have ac : a ≤ (fun i => (b i).update v (a i v)) :=
      fun i => le_update (hab i) le_rfl
    refine step mc hb ac (fun i => Bump.of_update (hab i v)) (ih mc ac ?_)
    intro i w hw
    rw [mem_changes] at hw
    by_cases e : w = v
    · rw [e, update_self_apply] at hw
      exact False.elim (hw rfl)
    rw [update_of_ne _ _ e] at hw
    exact (Finset.mem_insert.mp (h i (mem_changes.mpr hw))).resolve_left e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.TightPole
