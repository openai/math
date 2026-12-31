module

public import OAI.NumberTheory.Langlands.EN.Tag

/-!
# Exact splitting time

P7 wave-entropy `Wflag:prop:EN7-split`.

`EmHeatTheorem`: For an emitter, the whole quotient heating ray
has an explicit formula in the lattice.
`Em.heat_split`: once the cap width is reached it splits exactly
(even for nonsplit flags).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open ALab

/-- Heating ray formula. -/
class EmHeatTheorem : Prop extends EmPaddingTheorem where
  formula {K : LabelKit} {G : Geo K} [Control G] [Split G]
    {A L Q} (p : Flag A L Q) {a} {x : Em G L} (hx : Em.c G L a ≤ x) (s : ℝ) :
    heat p.piece x.state s =
      (x ⊔ (shift (x.quot p) s).inverse p.p a).state

namespace Em

variable [EmHeatTheorem] {K : LabelKit} {G : Geo K} [Control G] [Split G]
variable {A L Q : ALab K} (p : Flag A L Q)

theorem exists_heated (x : Em G L) (s : ℝ) :
    Capped L (heat p.piece x.state s) ∧
      Emits L (heat p.piece x.state s) (heat p.piece x.state s) := by
  obtain ⟨a, -, -, hx, -⟩ := x.bounded
  rw [EmHeatTheorem.formula p hx]
  exact ⟨capped _, emits _⟩

/-- Heat the quotient in an emitter. -/
def heated (x : Em G L) (s : ℝ) : Em G L :=
  ⟨_, (exists_heated p x s).1, (exists_heated p x s).2⟩

variable {a b s t : ℝ} {x : Em G L}

@[simp] theorem state_heated (x : Em G L) (s : ℝ) :
    (x.heated p s).state = heat p.piece x.state s := rfl

theorem heated_eq (hx : c G L a ≤ x) (s : ℝ) :
    x.heated p s = x ⊔ (shift (x.quot p) s).inverse p.p a :=
  ext (EmHeatTheorem.formula p hx s)

theorem heated_nonpos (x : Em G L) (hs : s ≤ 0) : x.heated p s = x :=
  ext (Tits.ray_nonpos _ _ hs)

theorem quot_heated (x : Em G L) (hs : 0 ≤ s) :
    (x.heated p s).quot p = shift (x.quot p) s := by
  obtain ⟨a, -, -, hx, -⟩ := x.bounded
  have h : x.quot p ≤ shift (x.quot p) s :=
    (shift_zero _).symm.le.trans (shift_mono le_rfl hs)
  rw [heated_eq p hx, quot_sup_inverse p hx ((c_le_quot p hx).trans h), sup_eq_right.mpr h]

theorem ker_heated (x : Em G L) (s : ℝ) : (x.heated p s).ker p = x.ker p := by
  rcases le_total s 0 with h | h
  · rw [heated_nonpos p x h]
  obtain ⟨a, -, -, hx, -⟩ := x.bounded
  have h' : x.quot p ≤ shift (x.quot p) s :=
    (shift_zero _).symm.le.trans (shift_mono le_rfl h)
  rw [heated_eq p hx, ker_sup_inverse p hx ((c_le_quot p hx).trans h')]

theorem rk_heated (x : Em G L) (hs : 0 ≤ s) :
    rk (x.heated p s) = rk x + s * rate G Q.lab := by
  rw [← rk_quot_add_ker p, quot_heated p x hs, ker_heated, rk_shift, mass_eq,
    ← x.rk_quot_add_ker p]
  ring

theorem le_heated (x : Em G L) (s : ℝ) : x ≤ x.heated p s := by
  obtain ⟨a, -, -, hx, -⟩ := x.bounded
  rw [heated_eq p hx]
  exact le_sup_left

theorem heated_le_iff (y : Em G L) (s : ℝ) :
    x.heated p s ≤ y ↔ x ≤ y ∧ shift (x.quot p) s ≤ y.quot p := by
  obtain ⟨a, -, -, hx, -⟩ := x.bounded
  rw [heated_eq p hx, sup_le_iff, inverse_p_le]
  exact and_congr_right fun h => and_iff_right (hx.trans h)

theorem heated_mono {y : Em G L} (h : x ≤ y) (k : s ≤ t) : x.heated p s ≤ y.heated p t :=
  (heated_le_iff ..).mpr ⟨h.trans (le_heated ..),
    (shift_mono (quot_mono p h) k).trans ((heated_le_iff p (y.heated p t) t).mp le_rfl).2⟩

theorem heated_le_shift (x : Em G L) (hs : 0 ≤ s) : x.heated p s ≤ shift x s := by
  rw [heated_le_iff]
  refine ⟨(shift_zero _).symm.le.trans (shift_mono le_rfl hs), ?_⟩
  exact (quot_translate p x s).ge

/-- Exact splitting past the cap width. -/
theorem heat_split (h : Caps L x.state a b) (hs : b - a ≤ s) :
    push p.coord (heat p.piece x.state s) =
      warm (x.quot p).state s ⊗ₑ (x.ker p).state := by
  obtain ⟨hab, ha, hb⟩ := (caps_iff ..).mp h
  rw [EmHeatTheorem.formula p ha]
  refine coord_sup_inverse p hab ha hb ?_
  calc
    _ = shift (c G Q a) (b-a) := by rw [shift_eq, translate_c, add_sub_cancel]
    _ ≤ _ := shift_mono (c_le_quot p ha) hs

theorem heat_fst_split {x : Em G (Q.prod A)} (h : Caps (Q.prod A) x.state a b)
    (hs : b - a ≤ s) :
    heat (.fst Q.lab A.lab) x.state s =
      warm (x.quot (.split Q A)).state s ⊗ₑ (x.ker (.split Q A)).state := by
  have e := heat_split (.split Q A) h hs
  rw [Flag.piece, Flag.split_coord, push_refl] at e
  exact e

theorem heat_snd_split {x : Em G (A.prod Q)} (h : Caps (A.prod Q) x.state a b)
    (hs : b - a ≤ s) :
    heat (.snd A.lab Q.lab) x.state s =
      (x.ker (.right A Q)).state ⊗ₑ warm (x.quot (.right A Q)).state s := by
  have e := heat_split (.right A Q) h hs
  rw [Flag.piece, Flag.right_coord, push_eq_iff] at e
  exact e.trans (push_swap ..)

end Em
end OAI.NumberTheory.Langlands.EN
