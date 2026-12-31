module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Reel.Activation
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.ShapeBounds

/-!
# Slicing one active axis
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open scoped Ac

variable {R : Ac.{0}} [Tensor R]

namespace Reel

variable {S : WireSys R} {K : Type} [TopologicalSpace K] [MeasurableSpace K]

/-- Interval grades on a reading. -/
structure Strip (p q : WinRead S) (a b : ℝ) (U : R) where
  map : LatticeHom (p.pred U) (q.pred U)
  bot : map ⊥ = q.mark b U
  top : map ⊤ = q.mark a U
  gaps (x y) : gap (map x) (map y) = gap x y
  sp (x) : map (p.sp x) = map ⊤ ⊓ (q.sp x ⊔ map ⊥)
  mark t : map (p.mark t U) = map ⊤ ⊓ (q.mark (t + a) U ⊔ map ⊥)

structure Strips (p : ℝ → WinRead S) : Prop where
  strip {d D a b : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hb : b ≤ D) (he : b - a = d) (U) :
    Nonempty (Strip (p d) (p D) a b U)

def Strip.revHom {p q : WinRead S} {a b U} (f : Strip p q a b U) :
    LatticeHom (Tint (p.pred U)) (Tint (q.pred U)) where
  toFun x := rev (f.map x)
  map_sup' x y := f.map.map_inf' x y
  map_inf' x y := f.map.map_sup' x y

variable {I C : Type} [Fintype I] [Finite C] {u w : Shape I} (z : Reel S K)
    (s : u.Slice w)

def bump (a : ℝ) {U : R} : KeyIn S U → KeyIn S U
  | .inl x => .inl x
  | .inr t => .inr (t+a)

lemma signal_bump (r : Line z.σ (ExceptOne s.i) C) (k) :
    z.signal s.i r (k.bySlice s) = bump s.a (z.signal s.i r k) := by
  cases k with
  | axis j t =>
    rw [Seed.bySlice]
    by_cases n : j = s.i
    · subst j; rw [s.shift_self,signal_axis,signal_axis]; rfl
    rw [s.shift_other n,add_zero,signal,dite_eq_right n]
    rfl
  | packet j =>
    simp only [Seed.bySlice,signal]
    split <;> rfl
  | rail => rfl

variable {p : ℝ → WinRead S}
    (g : ∀ d, (p d).Good d) (h : Strips p)
include g h

lemma slice_step (r : Line z.σ (ExceptOne s.i) C) :
    (z.play s.i r (p (u s.i))).SliceScores (z.play s.i r (p (w s.i))) s := by
  obtain ⟨f⟩ := h.strip (u.pos s.i) s.nonneg s.le s.width (z.room r)
  refine Stage.Slice.scores ⟨f.revHom,?_,?_,?_,?_⟩
  · intro x y
    let a : (p (u s.i)).pred (z.room r) := x
    let b : (p (u s.i)).pred (z.room r) := y
    change w.vol * gap (rev (f.map a)) (rev (f.map b)) = u.vol * gap (rev a) (rev b)
    rw [gap_rev,gap_rev,f.gaps]
    have den (d) (hd : 0 < d) :
        gap (⊤ : (p d).pred (z.room r)) ⊥ = d * S.mass (z.room r) := by
      rw [gap,top_inf_eq,RankPP.rk_bot,sub_zero,tint_read_size (g d) hd]
    rw [den _ (u.pos s.i),den _ (w.pos s.i)]
    have aux (c d e v : ℝ) : v * (c / (d*e)) = v/d * (c/e) := by rw [div_mul_div_comm,mul_div_assoc]
    rw [aux,aux _ _ _ u.vol,s.vol_div]
  · rw [play_mark]; exact congrArg rev f.top
  · rw [play_mark]; exact congrArg rev f.bot
  · intro k
    change rev (f.map (watch _ (z.signal s.i r k))) =
      rev (f.map ⊤ ⊓ (watch _ (z.signal s.i r (k.bySlice s)) ⊔ f.map ⊥))
    rw [signal_bump]
    cases z.signal s.i r k with
    | inl => exact congrArg rev (f.sp _)
    | inr => exact congrArg rev (f.mark _)

variable {z}

lemma slice (l m : Line z.σ I C) (s' : l.w.Slice m.w) (hv : l.v = m.v) (hs : l.shade = m.shade) :
    (z.play s'.i (l.erase s'.i) (p (l.w s'.i))).SliceScores
      (z.play s'.i (m.erase s'.i) (p (m.w s'.i))) s' := by
  have e : l.erase s'.i = m.erase s'.i :=
    Line.ext (Shape.ext (funext fun j => s'.other j j.property)) hv
      (congrArg (· ∘ Subtype.val) hs)
  rw [e]
  exact z.slice_step s' g h _

end Reel

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
