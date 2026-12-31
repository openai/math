module

public import OAI.NumberTheory.Langlands.EN.EntropyHeat
public import OAI.NumberTheory.Langlands.EN.ReadCap
import OAI.NumberTheory.Langlands.EN.CapBasic
public import OAI.NumberTheory.Langlands.EN.CapDefs
public import OAI.NumberTheory.Langlands.EN.Carries
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Gates, tensors and heating

Compatibility rules for heat and entropy under changes of coordinates
and tensor products. These imply various preservation rules for emission
and caps.
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open Lab _root_.Filter Topology

variable {K : LabelKit} {G : Geo K} {A B C D : Lab K} {t : ℝ}

lemma entropy_push (e : Gate A C) (q : Piece C D) (x : State G A) :
    entropy q (push e x) = entropy (q.pull e) x := by
  rw [← neg_inj]
  apply tendsto_nhds_unique (tendsto_neg_entropy ..)
  exact (tendsto_neg_entropy (q.pull e) x).congr fun _ => by
    rw [readLine_pull, ← pairing_push e, push_push_symm]

lemma entropy_push_of (e : Gate A C) (p : Piece A B) (q : Piece C D)
    (h : ∀ a b, p a = p b ↔ q (e a) = q (e b)) (x : State G A) :
    entropy q (push e x) = entropy p x := by
  rw [entropy_push, entropy_eq p (q.pull e) h]

lemma heat_push (e : Gate A C) (q : Piece C D) (x : State G A) (t : ℝ) :
    heat q (push e x) t = push e (heat (q.pull e) x t) := by
  rcases le_total t 0 with ht|ht
  · rw [heat_nonpos _ _ ht, heat_nonpos _ _ ht]
  refine heat_eq_of_le _ _ _ ht ?_ ?_
  · rw [dist_push, dist_heat_self_sq _ _ ht]
  · rw [entropy_push, entropy_push, entropy_heat _ _ ht]

lemma push_heat (e : Gate A C) (p : Piece A B) (q : Piece C D)
    (h : ∀ a b, p a = p b ↔ q (e a) = q (e b)) (x : State G A) (t : ℝ) :
    push e (heat p x t) = heat q (push e x) t := by
  rw [heat_push, heat_eq p (q.pull e) h]

lemma push_heat_coord (p : Piece A B) (x : State G A) (t : ℝ) :
    push p.coord (heat p x t) = heat (.fst ..) (push p.coord x) t :=
  push_heat _ _ _ (fun _ _ => Iff.rfl) x t

lemma Carries.heat_rel {e : Gate A C} {x : State G A} {y : State G C}
    (k : Carries e x y) (p : Piece A B) (q : Piece C D)
    (h : ∀ a b, p a = p b ↔ q (e a) = q (e b)) (t : ℝ) :
    Carries e (heat p x t) (heat q y t) := by
  rw [Carries, push_heat e p q h, k.eq]

lemma displacement_heat (p : Piece A B) (e : Gate A A)
    (h : ∀ a b, p a = p b ↔ p (e a) = p (e b)) (x : State G A) (t : ℝ) :
    displacement e (heat p x t) ≤ displacement e x := by
  rw [displacement, push_heat e p p h]
  exact dist_heat_le ..

lemma entropy_prod (p : Piece A B) (q : Piece C D) (x : State G A) (y : State G C) :
    entropy (p.prod q) (x ⊗ₑ y) = entropy p x + entropy q y := by
  rw [← neg_inj, neg_add]
  apply tendsto_nhds_unique (tendsto_neg_entropy ..)
  exact ((tendsto_neg_entropy p x).add (tendsto_neg_entropy q y)).congr fun _ => by
    rw [readLine_prod, pairing_tens, add_div]

lemma heat_prod (p : Piece A B) (q : Piece C D) (x : State G A) (y : State G C) (t : ℝ) :
    heat (p.prod q) (x ⊗ₑ y) t = heat p x t ⊗ₑ heat q y t := by
  rcases le_total t 0 with ht|ht
  · simp only [heat_nonpos _ _ ht]
  refine heat_eq_of_le _ _ _ ht ?_ ?_
  · rw [dist_tens_sq, dist_heat_self_sq _ _ ht, dist_heat_self_sq _ _ ht, rate_prod, mul_add]
  · rw [entropy_prod, entropy_prod, entropy_heat _ _ ht, entropy_heat _ _ ht, rate_prod,
      mul_add, add_sub_add_comm]

lemma displacement_heat_prod (p : Piece A B) (q : Piece C D)
    (e : Gate (A.prod C) (A.prod C))
    (h : ∀ a b, p.prod q a = p.prod q b ↔ p.prod q (e a) = p.prod q (e b))
    (x : State G A) (y : State G C) (t : ℝ) :
    displacement e (heat p x t ⊗ₑ heat q y t) ≤ displacement e (x ⊗ₑ y) := by
  rw [← heat_prod]
  exact displacement_heat _ e h _ t

lemma Piece.prod_eq_iff (p : Piece A B) (q : Piece C D) (a b : A.prod C) :
    p.prod q a = p.prod q b ↔ p a.1 = p b.1 ∧ q a.2 = q b.2 := Prod.mk.injEq .. |>.to_iff

lemma entropy_comp_fst (p : Piece A B) (x : State G A) (y : State G C) :
    entropy (p.comp (.fst A C)) (x ⊗ₑ y) = entropy p x := by
  rw [entropy_eq _ (p.prod (.empty C)) (by intro a b; rw [Piece.prod_eq_iff]; simp),
    entropy_prod, entropy_empty, add_zero]

lemma heat_comp_fst (p : Piece A B) (x : State G A) (y : State G C) (t : ℝ) :
    heat (p.comp (.fst A C)) (x ⊗ₑ y) t = heat p x t ⊗ₑ y := by
  rw [heat_eq _ (p.prod (.empty C)) (by intro a b; rw [Piece.prod_eq_iff]; simp),
    heat_prod, heat_empty]

lemma entropy_fst (x : State G A) (y : State G C) :
    entropy (.fst A C) (x ⊗ₑ y) = -lon x := by
  rw [entropy_eq _ ((Piece.all A).comp (.fst A C)) (by simp), entropy_comp_fst, entropy_all]

lemma heat_fst (x : State G A) (y : State G C) (ht : 0 ≤ t) :
    heat (.fst A C) (x ⊗ₑ y) t = warm x t ⊗ₑ y := by
  rw [heat_eq _ ((Piece.all A).comp (.fst A C)) (by simp), heat_comp_fst, heat_all _ ht]

lemma entropy_comp_snd (p : Piece C B) (x : State G A) (y : State G C) :
    entropy (p.comp (.snd A C)) (x ⊗ₑ y) = entropy p y := by
  rw [entropy_eq _ ((Piece.empty A).prod p) (by intro a b; rw [Piece.prod_eq_iff]; simp),
    entropy_prod, entropy_empty, zero_add]

lemma heat_comp_snd (p : Piece C B) (x : State G A) (y : State G C) (t : ℝ) :
    heat (p.comp (.snd A C)) (x ⊗ₑ y) t = x ⊗ₑ heat p y t := by
  rw [heat_eq _ ((Piece.empty A).prod p) (by intro a b; rw [Piece.prod_eq_iff]; simp),
    heat_prod, heat_empty]

lemma entropy_snd (x : State G A) (y : State G C) :
    entropy (.snd A C) (x ⊗ₑ y) = -lon y := by
  rw [entropy_eq _ ((Piece.all C).comp (.snd A C)) (by simp), entropy_comp_snd, entropy_all]

lemma heat_snd (x : State G A) (y : State G C) (ht : 0 ≤ t) :
    heat (.snd A C) (x ⊗ₑ y) t = x ⊗ₑ warm y t := by
  rw [heat_eq _ ((Piece.all C).comp (.snd A C)) (by simp), heat_comp_snd, heat_all _ ht]

lemma heated_left_of_dist (x : State G (A.prod B)) (u : State G A) (v : State G B)
    (ht : 0 ≤ t)
    (h : ∀ s, t ≤ s → dist x (warm u s ⊗ₑ v) ^ 2 = s ^ 2 * rate G A) :
    heat (.fst A B) x t = warm u t ⊗ₑ v ∧ entropy (.fst A B) x = -lon u := by
  rw [← heat_fst u v ht, ← entropy_fst u v]
  exact heat_of_dist _ x _ ht fun s hs => by rw [heat_fst u v (ht.trans hs), h s hs]

lemma heated_right_of_dist (x : State G (A.prod B)) (u : State G A) (v : State G B)
    (ht : 0 ≤ t)
    (h : ∀ s, t ≤ s → dist x (u ⊗ₑ warm v s) ^ 2 = s ^ 2 * rate G B) :
    heat (.snd A B) x t = u ⊗ₑ warm v t ∧ entropy (.snd A B) x = -lon v := by
  rw [← heat_snd u v ht, ← entropy_snd u v]
  exact heat_of_dist _ x _ ht fun s hs => by rw [heat_snd u v (ht.trans hs), h s hs]

lemma disp_heat (p : Piece A B) (L : ALab K) (f : Map A L.lab)
    (x : State G A) (y : State G L.lab) (t : ℝ) :
    disp L f (heat p x t) y ≤ disp L f x y := by
  have h := displacement_heat_prod p (.empty L.lab) (shear L f)
    (fun _ _ => by rw [Piece.prod_eq_iff, Piece.prod_eq_iff]; exact Iff.rfl) x y t
  rw [heat_empty] at h
  exact h

lemma disp_heat_heat (p : Piece A B) (L : ALab K) (q : Piece L.lab C) (hq : IsQuotient L q)
    (f : Map A L.lab) (hf : ∀ a b, p a = p b → q (f a) = q (f b))
    (x : State G A) (y : State G L.lab) (t : ℝ) :
    disp L f (heat p x t) (heat q y t) ≤ disp L f x y := by
  rw [disp]
  apply displacement_heat_prod
  intro a b
  rw [Piece.prod_eq_iff, Piece.prod_eq_iff, shear_apply, shear_apply]
  apply and_congr_right
  intro h
  exact (hq.add_iff _ _ (hf _ _ h)).symm

lemma disp_heat_warm (p : Piece A B) (L : ALab K) (f : Map A L.lab)
    (hf : ∀ a b, p a = p b → f a = f b)
    (x : State G A) (y : State G L.lab) (ht : 0 ≤ t) :
    disp L f (heat p x t) (warm y t) ≤ disp L f x y := by
  rw [← heat_all y ht]
  exact disp_heat_heat p L _ (isQuotient_all L) f hf x y t

variable {L : ALab K} {f : Map A L.lab} {x : State G A} {y : State G L.lab}

lemma Emit.heat_left (h : Emit L f x y) (p : Piece A B) (t : ℝ) :
    Emit L f (heat p x t) y :=
  disp_eq_zero.mp (le_antisymm ((disp_heat ..).trans_eq h.disp_zero) (disp_nonneg ..))

lemma Emit.heat_both (h : Emit L f x y) (p : Piece A B)
    (q : Piece L.lab C) (hq : IsQuotient L q) (hf : ∀ a b, p a = p b → q (f a) = q (f b)) (t : ℝ) :
    Emit L f (heat p x t) (heat q y t) :=
  disp_eq_zero.mp (le_antisymm ((disp_heat_heat _ _ _ hq _ hf x y t).trans_eq h.disp_zero)
    (disp_nonneg ..))

lemma Emit.heat_warm (h : Emit L f x y) (p : Piece A B)
    (hf : ∀ a b, p a = p b → f a = f b) (ht : 0 ≤ t) :
    Emit L f (heat p x t) (warm y t) := by
  rw [← heat_all y ht]
  exact h.heat_both p _ (isQuotient_all L) hf t

variable {l u : ℝ} {s : Shift A L}

lemma Low.heat_keep (h : Low L f x l) (p : Piece A B) (t : ℝ) :
    Low L f (heat p x t) l :=
  Emit.heat_left h p t

lemma Low.heat_add (h : Low L f x l) (p : Piece A B)
    (hf : ∀ a b, p a = p b → f a = f b) (ht : 0 ≤ t) :
    Low L f (heat p x t) (l+t) := by
  rw [Low, ← warm_anchor]
  exact Emit.heat_warm h p hf ht

lemma High.heat_keep (h : High s x u) (p : Piece A B)
    (hp : ∀ a c, p (s a c) = p a) (t : ℝ) :
    High s (heat p x t) u := by
  rw [High]
  let e := Piece.empty L.lab
  suffices push s.gate (heat (e.prod p) (anchor G _ u ⊗ₑ x) t) =
      heat (e.prod p) (anchor G _ u ⊗ₑ x) t by
    simpa only [e, heat_prod, heat_empty]
  unfold High at h
  rw [push_heat _ _ (e.prod p) _ _ _, h]
  intro a b
  rw [Piece.prod_eq_iff, Piece.prod_eq_iff]
  change _ ↔ e a.1 = e b.1 ∧ p (s a.2 a.1) = p (s b.2 b.1)
  rw [hp, hp]

lemma High.heat_add (h : High s x u) (p : Piece A B)
    (hp : ∀ a b c, p (s a c) = p (s b c) ↔ p a = p b) (ht : 0 ≤ t) :
    High s (heat p x t) (u+t) := by
  unfold High at *
  rw [← warm_anchor, ← heat_all _ ht, ← heat_prod, push_heat _ _ ((Piece.all _).prod p)
    _ _ _, h]
  rintro ⟨c,a⟩ ⟨d,b⟩
  rw [Piece.prod_eq_iff, Piece.prod_eq_iff]
  change c = d ∧ p a = p b ↔ c = d ∧ p (s a c) = p (s b d)
  apply and_congr_right
  rintro rfl
  exact (hp ..).symm

lemma Caps.heat_cap (h : Caps L y l u)
    (p : Piece L.lab B) (hp : IsQuotient L p) (ht : 0 ≤ t) :
    Caps L (heat p y t) l (u+t) :=
  ⟨h.le.trans (le_add_of_nonneg_right ht), h.low.heat_keep p t, h.high.heat_add p hp ht⟩

lemma IsEven.heat_even (h : IsEven L y)
    (p : Piece L.lab B) (hp : IsQuotient L p) (t : ℝ) :
    IsEven L (heat p y t) := by
  unfold IsEven at *
  rw [push_heat _ _ p (fun a b => (hp.neg a b).symm), h]

end OAI.NumberTheory.Langlands.EN
