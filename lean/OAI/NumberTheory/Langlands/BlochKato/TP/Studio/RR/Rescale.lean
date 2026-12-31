module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Brush
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Tracepen
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Axial

/-!
# Exactness by width-adjusted ranks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

open Pebble
variable {E : Point} {A F : Type} [AddCommGroup A] [Module E.R A]
  [AddCommGroup F] [Module E.R F]
  [Clear E A] [Clear E F]
variable {P : Type*} [AddCommGroup P] [Fuel P] [Lattice P]

/-- Nested rectangular systems. Translate lower box B to upper
box D+B to compare equal widths. -/
structure Nested (t : Weight) (W : Box P → Pebble E A) (u : Weight)
    (V : Box P → Pebble E A) (D : Box P) : Prop where
  lower : Rect t W
  upper : Rect u V
  le : ∀ B, W B ≤ V B
  shift : t = u.atBox D

variable {t t' u u' : Weight}
  {W V : Box P → Pebble E A} {W' V' : Box P → Pebble E F}
  {D : Box P}

theorem Nested.rk_eq (n : Nested t W u V D) (B) :
    rk (W B) = rk (V (D+B)) := by
  rw [n.lower.len,n.upper.len,n.shift,u.atBox_add]

structure Traffic (t : Weight) (W : Box P → Pebble E A) (u : Weight)
    (V : Box P → Pebble E F) (f : A → F) : Prop where
  left : Rect t W
  right : Rect u V
  same : t.w = u.w
  map : Draws (inks W) (inks V) f

variable [IsOrderedAddMonoid P] [Flowing P] {f : A → F}

namespace Traffic
variable (h : Traffic t W t' W' f)

private theorem money_add (B : Box P) (i : ℕ) (x y : P)
    (d : Apart x y) (eq : mass x + mass y = (t.atBox B).w i) :
    rk (h.map B).blot = rk (h.map (cut B i x)).blot + rk (h.map (cut B i y)).blot := by
  rw [(h.map B).blot_sup (h.map (cut B i x)) (h.map (cut B i y)) (h.left.crt d eq.le).symm]
  apply rk_of_disjoint
  exact Disjoint.mono (h.map _).blot_le (h.map _).blot_le
    (h.right.disjoint d (by rw [eq,t'.atBox_w,t.atBox_w,h.same]))

theorem ink_axial : Axial t (fun B => rk (h.map B).blot) := by
  intro B i
  let m x := rk (h.map (put B i x)).blot
  have split z x y (d : Apart x y) (eq : mass x + mass y = t.w i + mass z) :
      m z = m (z-y) + m (z-x) := by
    rw [add_comm]
    simpa only [put_cut] using
      money_add h (put B i z) i x y d (by rwa [t.atBox_w,put_at])
  obtain ⟨c,k⟩ := proportional _ m (fun _ => rk_nn _) split
  refine ⟨c, fun z => ?_⟩
  rcases le_total 0 (t.w i + mass z) with nn | neg
  · rw [max_eq_left nn]; exact k z nn
  rw [max_eq_right neg, zero_mul]
  dsimp only
  have l := rk_mono (h.map (put B i z)).blot_le
  refine le_antisymm (l.trans ?_) (rk_nn _)
  rw [h.right.dies (i := i) (by rwa [t'.atBox_w,put_at,← h.same]),Valley.zero]

theorem wipe_axial : Axial t (fun B => rk (h.map B).wipe) := by
  convert Axial.sub (axial_vol t) h.ink_axial using 1
  funext B
  rw [← h.left.len, ← (h.map B).split, add_sub_cancel_left]

theorem transport (k : Traffic u V u' V' f) (n : Nested t W u V D) (B) :
    rk (h.map B).blot = rk (k.map (D+B)).blot ∧ rk (h.map B).wipe = rk (k.map (D+B)).wipe := by
  have eq : (t.atBox B).w = (u.atBox (D+B)).w := by rw [n.shift,u.atBox_add]
  have l := h.ink_axial.compare k.ink_axial
    (fun C => rk_mono ((h.map C).blot_mono _ (n.le C))) eq
  have r := h.wipe_axial.compare k.wipe_axial
    (fun C => rk_mono ((h.map C).wipe_mono _ (n.le C))) eq
  have add := n.rk_eq B
  rw [← (h.map B).split, ← (k.map (D+B)).split] at add
  constructor <;> linarith
end Traffic

variable {G : Type} [AddCommGroup G] [Module E.R G] [Clear E G]
  {t'' u'' : Weight} {W'' V'' : Box P → Pebble E G} {g : F → G}

theorem Nested.ses (n : Nested t W u V D) (n' : Nested t' W' u' V' D)
    (n'' : Nested t'' W'' u'' V'' D) (w : t.w = t'.w) (w' : t''.w = t'.w)
    (l : Draws (inks W) (inks W') f) (l' : Draws (inks W') (inks W'') g)
    (r : Draws (inks V) (inks V') f) (r' : Draws (inks V') (inks V'') g) :
    DrawsSES (inks W) (inks W') (inks W'') f g ↔ DrawsSES (inks V) (inks V') (inks V'') f g := by
  have w₁ : u.w = u'.w := by
    rw [n.shift,n'.shift] at w
    ext i; simpa only [Weight.atBox_w,add_left_inj] using congrFun w i
  have w₂ : u'.w = u''.w := by
    rw [n''.shift,n'.shift] at w'
    ext i; simpa only [Weight.atBox_w,add_left_inj] using congrFun w'.symm i
  have same B : DrawSES (inks W B) (inks W' B) (inks W'' B) f g ↔
      DrawSES (inks V (D+B)) (inks V' (D+B)) (inks V'' (D+B)) f g := by
    have a := Traffic.transport ⟨n.lower, n'.lower, w, l⟩
      ⟨n.upper, n'.upper, w₁, r⟩ n B
    have b := Traffic.transport ⟨n'.lower, n''.lower, w'.symm, l'⟩
      ⟨n'.upper, n''.upper, w₂, r'⟩ n' B
    have c := Traffic.transport ⟨n.lower, n''.lower, w.trans w'.symm, l'.comp l⟩
      ⟨n.upper, n''.upper, w₁.trans w₂, r'.comp r⟩ n B
    rw [(l B).ses (l' B), (r _).ses (r' _), a.1,b.1,c.1,b.2,n.rk_eq,n''.rk_eq]
  constructor
  · intro h B
    simpa using (same (B-D)).mp (h _)
  · exact fun h B => (same B).mpr (h _)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
