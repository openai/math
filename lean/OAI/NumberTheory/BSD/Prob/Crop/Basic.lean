module
public import OAI.NumberTheory.BSD.Prob.Penalty.Degree
import OAI.NumberTheory.BSD.Prob.Degree.Opt

/-!
# Cropping a degree

A view into an interval of another rank lattice (an order and relative-length
isomorphism onto that interval). And the corresponding relation on degrees:
the degree `D` on the small lattice is obtained from the ambient degree `E`
by restricting to this interval and shifting by `b` (added to slopes).

Useful e.g. for a strict subquotient. This file includes transport of basic
properties, calls and optima, pressure.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open ShaFiniteness HeckeWeil.AR

variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]

/-- An interval inclusion. -/
structure Folio (f : L → M) : Prop where
  le_iff {x y} : f x ≤ f y ↔ x ≤ y
  surj {z} : f ⊥ ≤ z → z ≤ f ⊤ → ∃ x, f x = z
  len_eq (x) : len (f x) - len (f ⊥) = len x

/-- `E.Crops f D b`: restricting `E` to the interval `f`, then shifting by
`b`, gives exactly `D`. -/
structure Degree.Crops (E : Degree M) (f : L → M) (D : Degree L) (b : ℝ)
    : Prop extends Folio f where
  reg_iff {x} : E.reg (f x) ↔ D.reg x
  d_eq {x} : D.reg x → D.d x = E.d (f x) - E.d (f ⊥) + b * len x

variable {f : L → M} {g : M → N}

namespace Folio

variable (hf : Folio f)
include hf

lemma mono : Monotone f := fun _ _ h => hf.le_iff.mpr h
lemma lo (x) : f ⊥ ≤ f x := hf.mono bot_le
lemma hi (x) : f x ≤ f ⊤ := hf.mono le_top
lemma injective : Function.Injective f :=
  fun _ _ h => le_antisymm (hf.le_iff.mp h.le) (hf.le_iff.mp h.ge)

lemma surj_of {x y z} (hx : f x ≤ z) (hy : z ≤ f y) : ∃ t, f t = z :=
  hf.surj ((hf.lo x).trans hx) (hy.trans (hf.hi y))

lemma inf (x y) : f (x ⊓ y) = f x ⊓ f y := by
  refine le_antisymm (le_inf (hf.mono inf_le_left) (hf.mono inf_le_right)) ?_
  obtain ⟨z,hz⟩ := hf.surj_of (le_inf (hf.lo x) (hf.lo y)) inf_le_left
  rw [← hz, hf.le_iff, le_inf_iff, ← hf.le_iff, ← hf.le_iff, hz]
  exact ⟨inf_le_left, inf_le_right⟩

lemma sup (x y) : f (x ⊔ y) = f x ⊔ f y := by
  refine le_antisymm ?_ (sup_le (hf.mono le_sup_left) (hf.mono le_sup_right))
  obtain ⟨z,hz⟩ := hf.surj_of le_sup_left (sup_le (hf.hi x) (hf.hi y))
  rw [← hz, hf.le_iff, sup_le_iff, ← hf.le_iff, ← hf.le_iff, hz]
  exact ⟨le_sup_left, le_sup_right⟩

lemma len_sub (x y) : len (f x) - len (f y) = len x - len y := by
  rw [← hf.len_eq x, ← hf.len_eq y, sub_sub_sub_cancel_right]

lemma gap_eq (x y) : gap (f x) (f y) = gap x y := by
  rw [HeckeWeil.AR.gap_eq, HeckeWeil.AR.gap_eq, ← hf.inf, hf.len_sub]

lemma dist_eq (x y) : dist (f x) (f y) = dist x y := by
  rw [RankLat.dist_eq_d1, RankLat.dist_eq_d1, d1, d1, hf.gap_eq, hf.gap_eq]

lemma isometry : Isometry f := isometry_iff_dist_eq.mpr hf.dist_eq
lemma continuous : Continuous f := hf.isometry.continuous

omit hf

lemma id : Folio (fun x : L => x) where
  le_iff := Iff.rfl
  surj _ _ := ⟨_,rfl⟩
  len_eq _ := by simp

lemma icc (a b : L) [Fact (a ≤ b)] : Folio (Subtype.val : Set.Icc a b → L) where
  le_iff := Iff.rfl
  surj ha hb := ⟨⟨_,ha,hb⟩, rfl⟩
  len_eq _ := rfl

lemma comp (hg : Folio g) (hf : Folio f) : Folio (fun x => g (f x)) where
  le_iff := hg.le_iff.trans hf.le_iff
  surj h h' := by
    obtain ⟨y,rfl⟩ := hg.surj_of h h'
    obtain ⟨x,rfl⟩ := hf.surj (hg.le_iff.mp h) (hg.le_iff.mp h')
    exact ⟨x,rfl⟩
  len_eq x := (hg.len_sub ..).trans (hf.len_eq x)

end Folio

namespace Degree.Crops

variable {D : Degree L} {E : Degree M} {F : Degree N} {b c : ℝ} {x y : L}
variable (h : E.Crops f D b)
include h

lemma reg (hx : D.reg x) : E.reg (f x) := h.reg_iff.mpr hx
lemma reg_bot : E.reg (f ⊥) := h.reg D.reg_bot
lemma reg_top : E.reg (f ⊤) := h.reg D.reg_top

lemma d_sub (hx : D.reg x) (hy : D.reg y) :
    D.d x - D.d y = E.d (f x) - E.d (f y) + b * (len x - len y) := by
  rw [h.d_eq hx, h.d_eq hy, add_sub_add_comm, sub_sub_sub_cancel_right, mul_sub]

lemma unique {D' : Degree L} (h' : E.Crops f D' b) : D = D' := by
  refine D.ext _ (fun _ => h.reg_iff.symm.trans h'.reg_iff) ?_
  intro x hx
  rw [h.d_eq hx, h'.d_eq (h'.reg_iff.mp (h.reg hx))]

omit h

lemma trans (hg : F.Crops g E c) (hf : E.Crops f D b) :
    F.Crops (fun x => g (f x)) D (c + b) where
  toFolio := hg.toFolio.comp hf.toFolio
  reg_iff := hg.reg_iff.trans hf.reg_iff
  d_eq hx := by
    rw [hf.d_eq hx, hg.d_sub (hf.reg hx) hf.reg_bot, hf.len_eq, add_mul, add_assoc]

lemma refl (D : Degree L) : D.Crops (fun x => x) D 0 where
  toFolio := .id
  reg_iff := Iff.rfl
  d_eq _ := by simp

lemma of_shift (D : Degree L) (b : ℝ) : D.Crops (fun x => x) (D.shift b) b where
  toFolio := .id
  reg_iff := Iff.rfl
  d_eq hx := by
    rw [D.d_shift hx, D.d_bot, sub_zero]

lemma restrict (hf : Folio f) (hb : E.reg (f ⊥)) (ht : E.reg (f ⊤)) :
    E.Crops f (E.restrict f hb ht hf.inf hf.sup) 0 where
  toFolio := hf
  reg_iff := Iff.rfl
  d_eq hx := by
    rw [E.d_restrict hx, zero_mul, add_zero]

lemma restrict_shift (hf : Folio f) (hb : E.reg (f ⊥)) (ht : E.reg (f ⊤)) (c : ℝ) :
    E.Crops f ((E.restrict f hb ht hf.inf hf.sup).shift c) c := by
  simpa only [zero_add] using (restrict hf hb ht).trans (of_shift _ c)

lemma interval_shift [Fact (x ≤ y)] (hx : D.reg x) (hy : D.reg y) (c : ℝ) :
    D.Crops Subtype.val ((D.interval hx hy).shift c) c :=
  restrict_shift (E := D) (.icc x y) hx hy c

include h

lemma shift (c : ℝ) : E.Crops f (D.shift c) (b + c) := h.trans (of_shift D c)

lemma closed (hc : E.Closed) : D.Closed := by
  rw [h.unique (restrict_shift h.toFolio h.reg_bot h.reg_top b)]
  exact (hc.restrict h.continuous).shift b

lemma objective (hx : D.reg x) (hy : D.reg y) (s : ℝ) :
    D.d y - D.d x - s * (len y - len x) =
      E.d (f y) - E.d (f x) - (s - b) * (len (f y) - len (f x)) := by
  rw [h.d_sub hy hx, h.len_sub, sub_mul]
  abel

lemma callBetween (hx : D.reg x) (y) (s : ℝ) :
    D.callBetween x y s = E.callBetween (f x) (f y) (s - b) := by
  refine congrArg sSup ?_
  ext
  constructor
  · rintro ⟨z,⟨hz,hl,hu⟩,rfl⟩
    exact ⟨f z,⟨h.reg hz,h.mono hl,h.mono hu⟩,(h.objective hx hz s).symm⟩
  · rintro ⟨z,⟨hz,hl,hu⟩,rfl⟩
    obtain ⟨w,rfl⟩ := h.surj_of hl hu
    exact ⟨w,⟨h.reg_iff.mp hz,h.le_iff.mp hl,h.le_iff.mp hu⟩,h.objective hx (h.reg_iff.mp hz) s⟩

lemma putBetween (hx : D.reg x) (hy : D.reg y) (s : ℝ) :
    D.putBetween x y s = E.putBetween (f x) (f y) (s - b) := by
  rw [Degree.putBetween, Degree.putBetween, h.callBetween hx, sub_add,
    sub_add, h.objective hx hy s]

lemma call (s : ℝ) : D.call s = E.callBetween (f ⊥) (f ⊤) (s - b) :=
  h.callBetween D.reg_bot ⊤ s

lemma put (s : ℝ) : D.put s = E.putBetween (f ⊥) (f ⊤) (s - b) :=
  h.putBetween D.reg_bot D.reg_top s

lemma optBetween_iff (hx : D.reg x) {z s} :
    E.OptBetween (f x) (f y) (s - b) (f z) ↔ D.OptBetween x y s z := by
  constructor
  · intro h'
    have hz := h.reg_iff.mp h'.reg
    refine ⟨hz, h.le_iff.mp h'.lo, h.le_iff.mp h'.hi, ?_⟩
    rw [h.callBetween hx, h.objective hx hz, h'.eqBetween]
  · intro h'
    refine ⟨h.reg h'.reg, h.mono h'.lo, h.mono h'.hi, ?_⟩
    rw [← h.callBetween hx, ← h.objective hx h'.reg, h'.eqBetween]

lemma strictBetween (hc : E.Closed) (hx : D.reg x) (hxy : x ≤ y) (s) :
    f (D.strictBetween x y s) = E.strictBetween (f x) (f y) (s - b) := by
  have hi := (h.optBetween_iff hx).mpr ((h.closed hc).opt_strictBetween hx hxy s)
  refine le_antisymm ?_ hi.strictBetween_le
  have lo := hc.opt_strictBetween (h.reg hx) (h.mono hxy) (s - b)
  obtain ⟨z, hz⟩ := h.surj_of lo.lo lo.hi
  rw [← hz] at lo ⊢
  exact h.mono ((h.optBetween_iff hx).mp lo).strictBetween_le

lemma weakBetween (hc : E.Closed) (hx : D.reg x) (hxy : x ≤ y) (s) :
    f (D.weakBetween x y s) = E.weakBetween (f x) (f y) (s - b) := by
  have lo := (h.optBetween_iff hx).mpr ((h.closed hc).opt_weakBetween hx hxy s)
  refine le_antisymm lo.le_weakBetween ?_
  have hi := hc.opt_weakBetween (h.reg hx) (h.mono hxy) (s - b)
  obtain ⟨z, hz⟩ := h.surj_of hi.lo hi.hi
  rw [← hz] at hi ⊢
  exact h.mono ((h.optBetween_iff hx).mp hi).le_weakBetween

end Degree.Crops

lemma Folio.cost_eq (hf : Folio f) (p : Penalty L) (x) :
    (p.push f).cost (f x) = p.cost x := by
  rw [Penalty.push_cost, Penalty.cost]
  exact p.sum_congr fun _ _ => hf.gap_eq ..

namespace Degree.Crops

variable {D : Degree L} {E : Degree M} {b : ℝ}
variable (h : E.Crops f D b)
include h

lemma penalize (p : Penalty L) :
    (E.penalize (p.push f)).Crops f (D.penalize p) b where
  toFolio := h.toFolio
  reg_iff := h.reg_iff
  d_eq hx := by
    rw [D.d_penalize hx, E.d_penalize (h.reg hx), E.d_penalize h.reg_bot,
      h.d_eq hx, h.cost_eq, h.cost_eq, Penalty.cost_bot]
    abel

lemma pressureBetween {x} (hx : D.reg x) (y t) (p : Penalty L) :
    D.pressureBetween x y t p = E.pressureBetween (f x) (f y) (t + b) (p.push f) := by
  rw [Degree.pressureBetween, Degree.pressureBetween, (h.penalize p).callBetween hx,
    neg_add, sub_eq_add_neg]

lemma pressure (t) (p : Penalty L) :
    D.pressure t p = E.pressureBetween (f ⊥) (f ⊤) (t + b) (p.push f) :=
  h.pressureBetween D.reg_bot ⊤ t p

end Degree.Crops
end OAI.NumberTheory.BSD
