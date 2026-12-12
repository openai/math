import Mathlib.Algebra.Order.BigOperators.Group.Finset
import OAI.CategoryTheory.DG.SplitRestriction

/-!
Nonnegative weights on ordered slots are transported, split and reflected. The total weight controls
the order under active and inert maps.
-/

namespace OAI.CategoryTheory.WeightedDiagram

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open DG _root_.CategoryTheory Category Function

universe v u
variable {J : Type u} [Category.{v} J] [HasProjections J]

variable {x y z : J}

abbrev Weight (x : J) := Slot x → ℤ

namespace Weight

local instance instSlots (x : J) : Fintype (Slot x) :=
  Fintype.ofFinite _

/-- Total weight. -/
def total (m : Weight x) : ℤ := ∑ s, m s

lemma total_mono {m n : Weight x} (h : m ≤ n) :
    total m ≤ total n := Finset.sum_le_sum (fun s _ => h s)

lemma total_zero : total (0 : Weight x) = 0 := by simp [total]

lemma empty_total (hx : IsEmpty (Slot x)) (m : Weight x) : total m = 0 := by
  simp [total]

open scoped Classical in
def send (f : x ⟶ y) (m : Weight x) : Weight y :=
  fun t => ∑ s, if slotMap f s = some t then m s else 0

lemma send_zero (f : x ⟶ y) : send f 0 = 0 := by funext; simp [send]

lemma send_mono (f : x ⟶ y) {m n : Weight x} (h : m ≤ n) :
    send f m ≤ send f n := by
  intro t
  exact Finset.sum_le_sum (fun s _ => by split <;> [exact h s; exact le_rfl])

lemma le_of_total (hx : arity x = 1) {m n : Weight x} (h : total m ≤ total n) : m ≤ n := by
  have h' := (Nat.card_eq_one_iff_unique.mp hx).1
  intro s
  simpa [total, Fintype.sum_subsingleton _ s] using h

lemma one_exists (hx : arity x = 1) (i : ℤ) : ∃ m : Weight x, total m = i := by
  obtain ⟨_, ⟨s⟩⟩ := Nat.card_eq_one_iff_unique.mp hx
  exact ⟨fun _ => i, Fintype.sum_subsingleton _ s⟩

lemma send_id (m : Weight x) : send (𝟙 x) m = m := by
  funext t
  classical
  unfold send
  rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
  · rw [slotMap_id, ite_eq_left rfl]
  · intro u _ h; rw [slotMap_id, ite_eq_right (by simpa using h)]

lemma send_comp (f : x ⟶ y) (g : y ⟶ z) (m : Weight x) :
    send (f ≫ g) m = send g (send f m) := by
  classical
  funext t
  symm
  simp only [send, slotMap_comp, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  cases slotMap f s with
  | none => simp
  | some r =>
    rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
    · simp
    · intro u _ h; simp [Ne.symm h]

open scoped Classical in
lemma total_send (f : x ⟶ y) (m : Weight x) :
    total (send f m) = ∑ s, if s ∈ live f then m s else 0 := by
  unfold total send
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp only [mem_live]
  cases slotMap f s <;> simp

lemma total_active {f : x ⟶ y} (hf : Active f) (m : Weight x) :
    total (send f m) = total m := by simp [total_send, active_iff_live.mp hf]; rfl

lemma total_split {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q) (m : Weight x) :
    total (send p m) + total (send q m) = total m := by
  rw [total_send, total_send, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : s ∈ live p <;> simp [c.compl, h]

lemma get_inert {p : x ⟶ y} (h : Inert p) (m : Weight x) {s t}
    (w : slotMap p s = some t) : send p m t = m s := by
  classical
  unfold send
  rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
  · simp [w]
  · exact fun u _ ne => ite_eq_right (fun e => ne ((h t).unique e w))

lemma le_split {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q) (m n : Weight x) :
    send p m ≤ send p n ∧ send q m ≤ send q n ↔ m ≤ n := by
  refine ⟨fun h s => ?_, fun h => ⟨send_mono _ h, send_mono _ h⟩⟩
  by_cases a : s ∈ live p
  · obtain ⟨t, w⟩ := a
    simpa only [get_inert (HasProjections.proj_inert c.fst) _ w] using h.1 t
  · obtain ⟨t, w⟩ : s ∈ live q := c.compl.symm ▸ a
    simpa only [get_inert (HasProjections.proj_inert c.snd) _ w] using h.2 t

lemma exists_split {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q)
    (a : Weight y) (b : Weight z) :
    ∃ m, send p m = a ∧ send q m = b := by
  let m (s : Slot x) := ((slotMap p s).map a).getD (((slotMap q s).map b).getD 0)
  have hp := HasProjections.proj_inert c.fst
  have hq := HasProjections.proj_inert c.snd
  refine ⟨m, ?_, ?_⟩
  · funext t
    obtain ⟨s, w⟩ := (hp t).exists
    rw [get_inert hp _ w]
    simp [m, w]
  · funext t
    obtain ⟨s, w⟩ := (hq t).exists
    rw [get_inert hq _ w]
    have wn : slotMap p s = none := by
      have hs : s ∈ live q := ⟨_, w⟩
      rw [c.compl, Set.mem_compl_iff, mem_live] at hs
      cases e : slotMap p s
      · rfl
      · exact (hs ⟨_, e⟩).elim
    simp [m, wn, w]

lemma le_active_inert {f : x ⟶ y} (hf : Active f) (h : Inert f)
    (m n : Weight x) : send f m ≤ send f n ↔ m ≤ n := by
  refine ⟨fun le s => ?_, send_mono f⟩
  obtain ⟨t, w⟩ := hf s
  simpa only [get_inert h _ w] using le t

lemma send_surj {f : x ⟶ y} (h : Inert f) : Surjective (send f) := by
  intro n
  refine ⟨fun s => ((slotMap f s).map n).getD 0, ?_⟩
  funext t
  obtain ⟨s, w⟩ := (h t).exists
  rw [get_inert h _ w]
  simp [w]

/-- Weight coordinates are detected by total weights at projections. -/
lemma ext {m n : Weight x}
    (h : ∀ {y} (p : x ⟶ y), Projects p → total (send p m) = total (send p n)) :
    m = n := by
  funext s
  obtain ⟨y, p, hp, w⟩ := HasProjections.proj_exists x {s}
  have d (u : Weight x) : total (send p u) = u s := by
    rw [total_send, Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
    · exact ite_eq_left (w.symm ▸ rfl)
    · intro t _ ne
      exact ite_eq_right (w.symm ▸ ne)
  exact (d m).symm.trans ((h p hp).trans (d n))

variable {F : J ⥤ J} (k : PreservesSlots F)

def reflect (m : Weight x) : Weight (F.obj x) :=
  fun t => -m ((k.equivalence x).symm t)

lemma reflect_apply (m : Weight x) (s : Slot x) :
    reflect k m (k.equivalence x s) = -m s := by simp [reflect]

lemma reflect_zero : reflect k (0 : Weight x) = 0 := by
  funext; simp [reflect]

lemma reflect_anti {m n : Weight x} (h : m ≤ n) :
    reflect k n ≤ reflect k m := fun _ => neg_le_neg (h _)

lemma total_reflect (m : Weight x) :
    total (reflect k m) = -total m := by
  unfold total
  rw [← (k.equivalence x).sum_comp]
  simp only [reflect_apply, Finset.sum_neg_distrib]

lemma send_reflect (m : Weight x) (f : x ⟶ y) :
    send (F.map f) (reflect k m) = reflect k (send f m) := by
  funext t
  obtain ⟨s, rfl⟩ := (k.equivalence y).surjective t
  rw [reflect_apply]
  unfold send
  rw [← (k.equivalence x).sum_comp, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [k.slotMap_map, reflect_apply]
  cases slotMap f r with
  | none => simp
  | some u =>
    rw [Option.map_some]
    by_cases h : u = s
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right (fun e => h ((k.equivalence y).injective (Option.some.inj e))),
        ite_eq_right (fun e => h (Option.some.inj e)), neg_zero]

lemma total_eq (e : x = y) (m : Weight x) :
    total (send (eqToHom e) m) = total m := by
  subst e
  rw [eqToHom_refl, send_id]

lemma reflect_twice (sq : F ⋙ F = 𝟭 J) (e : x = F.obj (F.obj x)) (m : Weight x) :
    reflect k (reflect k m) = send (eqToHom e) m := by
  suffices send (eqToHom e.symm) (reflect k (reflect k m)) = m by
    conv_rhs => rw [← this, ← send_comp, eqToHom_trans, eqToHom_refl, send_id]
  refine ext fun {z} p _ => ?_
  have d : F.obj (F.obj z) = z := congrArg (fun G => Functor.obj G z) sq
  have hp : eqToHom e.symm ≫ p = F.map (F.map p) ≫ eqToHom d := by
    change _ = (F ⋙ F).map p ≫ _
    rw [Functor.congr_hom sq p, assoc, assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rfl
  rw [← send_comp, hp, send_comp, total_eq, send_reflect, send_reflect,
    total_reflect, total_reflect, neg_neg]

end Weight

end

end OAI.CategoryTheory.WeightedDiagram
