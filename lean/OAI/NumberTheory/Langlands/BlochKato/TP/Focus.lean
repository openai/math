module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Source
public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Stock

/-!
# Contexts for iterating the Room step

Always index on the full scene (even for bands not yet used).
Before a step extract a P slot by overwriting the one in that axis.
After the step route the new band slot to that axis.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join

open Script Twist ArithmeticGeometry.Langlands.Script
open scoped Ac

namespace Walk

open Dock Function

variable {P α μ : Type} [DecidableEq α]

abbrev Desk (P α μ : Type) := Form P (Scene P α μ) μ

variable (i : α)

def thread (p : Scene P α μ) (x : P) : Scene P α μ :=
  (update p.1 i x, p.2)

def focus (q : P × Scene P α μ) : Scene P α μ :=
  thread i q.2 q.1

theorem surj_focus : Surjective (focus (P := P) (μ := μ) i) :=
  fun p => ⟨(p.1 i, p), Prod.ext (update_eq_self _ _) rfl⟩

private theorem update_inf {β : Type} [Lattice β] (p q : α → β) (x y : β) :
    update (p ⊓ q) i (x ⊓ y) = update p i x ⊓ update q i y := by
  funext j
  by_cases h : j = i <;> simp [h]

private theorem update_add {β : Type} [Add β] (p q : α → β) (x y : β) :
    update (p+q) i (x+y) = update p i x + update q i y := by
  funext j
  by_cases h : j = i <;> simp [h]

section
variable [Lattice P]

theorem focus_inf (x y : P × Scene P α μ) :
    focus i (x ⊓ y) = focus i x ⊓ focus i y :=
  Prod.ext (update_inf ..) rfl

theorem mono_focus : Monotone (focus (P := P) (μ := μ) i) :=
  fun _ _ h => inf_eq_left.mp (by rw [← focus_inf, inf_eq_left.mpr h])

theorem mono_thread (p : Scene P α μ) : Monotone (thread i p) :=
  fun _ _ h => ⟨mono_update _ _ h, le_rfl⟩

end

variable [AddCommGroup P]

theorem focus_add (x y : P × Scene P α μ) :
    focus i (x+y) = focus i x + focus i y :=
  Prod.ext (update_add ..) rfl

theorem focus_here (x : P) :
    focus (μ := μ) i (x, 0) = (Pi.single i x, 0) := by
  refine Prod.ext ?_ rfl
  funext j
  by_cases h : j = i <;> simp [focus, thread, h]

def shelve (p : Scene P α μ) : Desk P α μ :=
  ((p.1 i, (update p.1 i 0, update p.2 i 0)), p.2 i)

private theorem erase_add {β : Type} [AddCommGroup β] (p q : α → β) :
    update (p+q) i 0 = update p i 0 + update q i 0 := by
  rw [← update_add, add_zero]

theorem shelve_add (p q : Scene P α μ) :
    shelve i (p+q) = shelve i p + shelve i q :=
  Prod.ext (Prod.ext rfl (Prod.ext (erase_add ..) (erase_add ..))) rfl

private theorem erase_inf {β : Type} [Zero β] [Lattice β] (p q : α → β) :
    update (p ⊓ q) i 0 = update p i 0 ⊓ update q i 0 := by
  rw [← update_inf, inf_idem]

theorem shelve_inf [Lattice P] (p q : Scene P α μ) :
    shelve i (p ⊓ q) = shelve i p ⊓ shelve i q :=
  Prod.ext (Prod.ext rfl (Prod.ext (erase_inf ..) (erase_inf ..))) rfl

theorem mono_shelve [Lattice P] : Monotone (shelve (P := P) (μ := μ) i) :=
  fun _ _ h => inf_eq_left.mp (by rw [← shelve_inf, inf_eq_left.mpr h])

theorem focus_shelve (p : Scene P α μ) :
    focus i (shelve i p).1 = (p.1, update p.2 i 0) := by
  simp [focus, thread, shelve]

theorem focus_thread (p : Scene P α μ) (j : α) (x : P) :
    focus i (shelve i (thread j p x)).1 = thread j (p.1, update p.2 i 0) x := by
  rw [focus_shelve]
  rfl

private theorem erase_single {β : Type} [Zero β] (x : β) :
    update (Pi.single i x) i 0 = (0 : α → β) := by
  funext j
  by_cases h : j = i <;> simp [h]

variable [Lattice P] (b : Piers P)

theorem shelve_flash (d : Base μ) :
    shelve i (flash b i d) = ((b.pin d.1, 0), d.2) := by
  simp [shelve, flash, erase_single]

theorem flash_old {j : α} (h : j ≠ i) (d : Base μ) :
    focus i (shelve i (flash b j d)).1 = flash b j d ∧
      (shelve i (flash b j d)).2 = 0 := by
  rw [focus_shelve]
  have z : (flash b j d).2 i = 0 := by simp [flash, h.symm]
  exact ⟨Prod.ext rfl ((congrArg (update _ i) z.symm).trans (update_eq_self ..)), z⟩

/-- Volume when bands on axes in s have already joined. -/
def yard (s : Finset α) (p : Scene P α μ) :=
  Yvol b p.1 * ∏ j ∈ s, bandVol (p.2 j)

theorem yard_ins (s : Finset α) (hi : i ∉ s) (p : Scene P α μ) :
    yard b (insert i s) p =
      yard b s (focus i (shelve i p).1) * bandVol (shelve i p).2 := by
  have e : ∏ j ∈ s, bandVol (p.2 j) = ∏ j ∈ s, bandVol (update p.2 i 0 j) :=
    Finset.prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_of_not_mem hj hi)]
  rw [focus_shelve]
  unfold yard
  rw [Finset.prod_insert hi, mul_assoc, mul_comm (bandVol _), e]
  rfl

variable [Fintype α]

theorem yard_focus (s : Finset α) :
    ∃ wt : Scene P α μ → ℝ, ∀ q, yard b s (focus i q) = b.size q.1 * wt q.2 := by
  refine ⟨fun p => (∏ j ∈ Finset.univ.erase i, b.size (p.1 j)) *
    ∏ j ∈ s, bandVol (p.2 j), ?_⟩
  rintro ⟨x, p⟩
  rw [yard, Yvol, finprod_eq_prod_of_fintype,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc]
  dsimp only [focus, thread]
  rw [update_self]
  congr 2
  exact Finset.prod_congr rfl fun j h => by rw [update_of_ne (Finset.mem_erase.mp h).1]

omit [DecidableEq α] in
theorem yard_end (p : Scene P α μ) :
    yard b Finset.univ p = jointVol b p := by
  rw [yard, jointVol, finprod_eq_prod_of_fintype]

end Walk
end OAI.NumberTheory.Langlands.BlochKato.TP.Join

/-! ### Helpers on changing context grids -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid

variable {P Q : Type} [SemilatticeSup P] [SemilatticeSup Q] [Nonempty P] [Nonempty Q]
  {C : Ac.{0}} [Abel C] (g : Grid C Q) (j : P → Q) (m : Monotone j)

theorem reindexHom_commute {R S : Type} [Semiring R] [Semiring S]
    (f : R →+* g.Actor) (f' : S →+* g.Actor) (k k') {x y}
    (h : Commute (f x) (f' y)) :
    Commute (g.reindexHom j m f k x) (g.reindexHom j m f' k' y) := by
  apply Actor.ext
  intro v
  apply g.reindexSpace_injective j m
  rw [Actor.mul_apply, Actor.mul_apply]
  simp only [reindexSpace_reindexHom]
  rw [← Actor.mul_apply, h.eq, Actor.mul_apply]

variable (s : Function.Surjective j)

/-- Lift actors to a surjective reindexing. -/
def along (s : Function.Surjective j) : g.Actor →+* (g.reindex j m).Actor :=
  g.reindexHom j m (.id _) (by
    intro a
    exact g.mem_onActors_of_cofinal j m (fun q => (s q).imp fun _ e => e.ge) a)

theorem along_sends {a : g.Actor} {p q} (h : a.Sends (j p) (j q)) :
    (g.along j m s a).Sends p q :=
  (g.reindexHom_sends ..).mpr h

theorem along_shifts [Add P] [Add Q] (add : ∀ p q, j (p+q) = j p + j q)
    {a : g.Actor} {p} (h : a.Shifts (j p)) :
    (g.along j m s a).Shifts p := by
  intro x
  apply along_sends
  rw [add]
  exact h _

theorem reindex_eq {j' : P → Q} (m') (e : ∀ p, j p = j' p) :
    g.reindex j m = g.reindex j' m' := by
  cases funext e
  rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
