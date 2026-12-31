module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Cord

/-!
# Slot maps on a cord
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open Function Studio Studio.Fabric Studio.Fabric.Op CX Scale


variable {J L : Type}

section

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F : Fabric R D} [Fintype L] (u : Cord F J L)
variable {s t : Set D} {a b d e : D} {i k : ℤ}

theorem through_apply (x : L → (F.slot s d).H i) (j) :
    through u x j = ∑ l, ((u j l).every s d).H i (x l) := rfl

theorem through_natural (f : (F.slot s d).H i →ₗ[R] (F.slot t e).H k)
    (h : ∀ j l y, ((u j l).every t e).H k (f y) = f (((u j l).every s d).H i y))
    (x : L → (F.slot s d).H i) :
    through u (fun l => f (x l)) = fun j => f (through u x j) := by
  funext j
  rw [through_apply, through_apply, map_sum]
  simp_rw [h]

theorem through_up (de : d ≤ e) (x : L → (F.slot s d).H i) :
    through u ((F.up s de).H i ∘ x) = (F.up s de).H i ∘ through u x :=
  through_natural u _ (fun j l => DC.square_H ((u j l).every_up s de) i) x

theorem through_res (h : s ⊆ t) (x : L → (F.slot s d).H i) :
    through u ((F.res h d).H i ∘ x) = (F.res h d).H i ∘ through u x :=
  through_natural u _ (fun j l => DC.square_H ((u j l).every_res h d) i) x

theorem through_to (de : d ≤ e) (f : F.To s d t e) (x : L → (F.slot s d).H i) :
    through u (f.map.H i ∘ x) = f.map.H i ∘ through u x :=
  through_natural u _ (fun j l => DC.square_H ((u j l).every_to de f f) i) x

theorem through_delta (h : F.Row s t d e) (ik : i+1=k)
    (x : L → (F.slot t e).H i) :
    through u (F.delta s t d e i k ∘ x) = F.delta s t d e i k ∘ through u x :=
  through_natural u _ (fun j l => (u j l).every_delta h h ik) x

theorem through_ratio (f : F.Ratio s a b) (de : d + (b-a) ≤ e)
    (x : L → (F.slot s d).H i) :
    through u ((f.op.map de).H i ∘ x) = (f.op.map de).H i ∘ through u x :=
  through_natural u _ (fun j l => DC.square_H
    (f.inter f ((u j l).cut (Set.empty_subset _))
      (add_zero d).le (add_zero e).le de de) i) x

variable (W : Type) [Fintype W] [DecidableEq W]

theorem through_ml (x : W × L → (F.slot s d).H i) (w : W) (j) :
    through (ml W u) x (w,j) = through u (fun l => x (w,l)) j := by
  rw [through, mcut, mrestrict_ml, mh_ml]

theorem through_mr (x : L × W → (F.slot s d).H i) (j) (w : W) :
    through (mr W u) x (j,w) = through u (fun l => x (l,w)) j := by
  rw [through, mcut, mrestrict_mr, mh_mr]

variable {u}

theorem Firm.ml (h : Firm u) : Firm (ml W u) := by
  intro s d i x y e
  funext ⟨w,l⟩
  have eq : (fun l => x (w,l)) = (fun l => y (w,l)) := by
    apply h
    funext j
    rw [← through_ml, ← through_ml, e]
  exact congrFun eq l

theorem Firm.mr (h : Firm u) : Firm (mr W u) := by
  intro s d i x y e
  funext ⟨l,w⟩
  have eq : (fun l => x (l,w)) = (fun l => y (l,w)) := by
    apply h
    funext j
    rw [← through_mr, ← through_mr, e]
  exact congrFun eq l

end

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : Batch} {E : Point} {X : Hull E I K}

namespace Steady

variable {u : Cord X.F J L}
variable {s : Set (HD I K)} {d : HD I K} {i : ℤ}

theorem through_dot [Fintype L] (h : Steady X u) (x : L → X.co s d i) :
    through u ((X.spin.act I.e s d).H i ∘ x) =
      (X.spin.act I.e s d).H i ∘ through u x :=
  through_natural u _ (fun j l y =>
    (((h.stirs j l).cut (Set.empty_subset s)).H (add_zero d).le .e .e i y).symm) x

theorem dots [Fintype L] (h : Steady X u) {x : L → X.co s d i}
    (hx : ∀ l, x l ∈ X.dot s d i) : ∀ j, through u x j ∈ X.dot s d i := by
  have e : (X.spin.act I.e s d).H i ∘ x = x := funext hx
  exact congrFun ((h.through_dot x).symm.trans (congrArg _ e))

theorem dots_iff [Fintype L] (h : Steady X u) (f : Firm u) {x : L → X.co s d i} :
    (∀ j, through u x j ∈ X.dot s d i) ↔ ∀ l, x l ∈ X.dot s d i := by
  constructor
  · intro hh
    have : (X.spin.act I.e s d).H i ∘ x = x :=
      f ((h.through_dot x).trans (funext hh))
    exact congrFun this
  exact h.dots

theorem ml (h : Steady X u) (W : Type) [DecidableEq W] : Steady X (ml W u) := by
  constructor
  intro j l
  rw [ml_apply]
  split
  · exact h.stirs ..
  simp [Op.Stirs]

theorem mr (h : Steady X u) (W : Type) [DecidableEq W] : Steady X (mr W u) := by
  constructor
  intro j l
  rw [mr_apply]
  split
  · exact h.stirs ..
  simp [Op.Stirs]

end Steady
end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
