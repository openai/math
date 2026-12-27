module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PinSupply
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CtrlTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Nimble
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Basic

/-!
# Fans of narrower wires

A fringe f on a plot is a controlled, fiberwise finite (nonempty) collection of
disjoint pins at finite places. On the same plot: total; on the fiber plot:
piece, rest.

A fan `f.Fan x A N D` certifies the following pattern:
    D = A + total(x)
    N = A↑ + piece(x)
where ↑ denotes reindexing from base to fiber plot.

Any D above a width threshold has such a presentation making A exactly that
width (at x), N slightly larger, with other widths & seam parts unchanged.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {α β I : Type}

structure Fringe (b : Budget α) where
  pins : PinBatch b.u
  pos (i : α) : 0 < pins.n i
  depth : Ctrl b.u ℝ
  depth_nonneg : 0 ≤ depth

namespace Fringe

variable {b : Budget α} (f : Fringe b)

abbrev fiber (i : α) := Fin (f.pins.n i)

def first (i : α) : f.fiber i := ⟨0,f.pos i⟩

instance (i : α) : Nonempty (f.fiber i) := ⟨f.first i⟩

lemma fits : b.Fits (fun i => Shape.of (f.fiber i)) := by
  apply Budget.scaledModerate_of_expLin
  change ExpLin b.u (fun i => ↑(Fintype.card (f.fiber i)))
  simpa [fiber] using f.pins.exp_n

def patch (i) (s : Finset (f.fiber i)) : Pole := f.depth i • f.pins.mask i s

lemma patch_add (i) {s t : Finset (f.fiber i)} (h : Disjoint s t) :
    f.patch i (s ∪ t) = f.patch i s + f.patch i t := by
  rw [patch, PinBatch.mask, Finset.sum_union h, smul_add]
  rfl

lemma patch_nonneg (i s) : 0 ≤ f.patch i s :=
  smul_nonneg (f.depth_nonneg i) (f.pins.mask_nonneg i s)

lemma patch_mono (i) : Monotone (f.patch i) := by
  intro s t h
  nth_rw 1 [show t = s ∪ (t \ s) from (Finset.union_sdiff_of_subset h).symm]
  rw [f.patch_add _ Finset.disjoint_sdiff]
  exact le_add_of_nonneg_right (f.patch_nonneg _ _)

lemma patch_empty (i) : f.patch i ∅ = 0 := by simp [patch, PinBatch.mask]

lemma patch_apart (i) {s t : Finset (f.fiber i)} (h : Disjoint s t) :
    apart (f.patch i s) (f.patch i t) := by
  intro x
  simp only [patch, Pole.smul_apply]
  exact ((f.pins.mask_apart i s h) x).imp (mul_eq_zero_of_right _) (mul_eq_zero_of_right _)

lemma apart_patch_arch (i s) (d : ℝ) : apart (f.patch i s) (d • Pole.H) := by
  rintro (x|x)
  · simp only [patch, Pole.smul_apply, f.pins.mask_inl]
    split
    · next h =>
      obtain ⟨j,_,e⟩ := h
      right
      simp [Pole.H,Pole.atBase_inl,e,PinBatch.place]
    · left; simp
  · left; simp [patch]

def reindex {c : Budget β} (r : β → α) (hr : Lin c.u (b.u ∘ r)) : Fringe c where
  pins := f.pins.reindex r hr
  pos i := f.pos (r i)
  depth := Ctrl.reindex r hr f.depth
  depth_nonneg i := f.depth_nonneg (r i)

def total : Ctrl b.u Pole := f.depth • f.pins.total

lemma total_apply (i : α) : f.total i = f.patch i Finset.univ := rfl

lemma total_nonneg : 0 ≤ f.total := fun i => f.patch_nonneg i _

lemma apart_arch (d : Ctrl b.u ℝ) : apart f.total (d • Ctrl.const _ Pole.H) :=
  fun i => f.apart_patch_arch i _ _

abbrev drop : (Σ i, f.fiber i) → α := Sigma.fst
abbrev top : Budget (Σ i, f.fiber i) := b.comp f.drop

lemma lin : Lin f.top.u (b.u ∘ f.drop) := .refl _

abbrev up : OTb b I →+o OTb f.top I := Twist.reindexHom f.drop f.lin

abbrev dup : Ctrl b.u ℝ →+o Ctrl f.top.u ℝ := Ctrl.reindexOrderHom f.drop f.lin

def pick (s : (ij : Σ i, f.fiber i) → Finset (f.fiber ij.1)) : Ctrl f.top.u Pole :=
  f.dup f.depth •
    (⟨_, (f.pins.reindex f.drop f.lin).mask_controlled s⟩ : Ctrl _ Pole)

def piece : Ctrl f.top.u Pole := f.pick fun ij => {ij.2}

def rest : Ctrl f.top.u Pole := f.pick fun ij => {ij.2}ᶜ

lemma piece_apply (i j) : f.piece ⟨i,j⟩ = f.patch i {j} := rfl

lemma rest_apply (i j) : f.rest ⟨i,j⟩ = f.patch i {j}ᶜ := rfl

lemma piece_nonneg : 0 ≤ f.piece := fun ij => f.patch_nonneg ij.1 {ij.2}

lemma rest_nonneg : 0 ≤ f.rest := fun ij => f.patch_nonneg ij.1 {ij.2}ᶜ

lemma piece_apart : apart f.piece f.rest :=
  fun ij => f.patch_apart ij.1 (s := {ij.2}) disjoint_compl_right

lemma piece_add : f.piece + f.rest = Ctrl.reindex f.drop f.lin f.total := by
  apply Ctrl.ext
  funext ⟨i,j⟩
  change f.patch i {j} + f.patch i {j}ᶜ = f.patch i Finset.univ
  rw [← f.patch_add _ disjoint_compl_right, Finset.union_compl]

lemma mass_piece : mass f.piece = f.dup f.depth := by
  apply Ctrl.ext
  funext ⟨i,j⟩
  change mass (f.patch i {j}) = f.depth i
  simp [patch]

lemma apart_rest_arch (d : Ctrl f.top.u ℝ) : apart f.rest (d • Ctrl.const _ Pole.H) :=
  fun _ => f.apart_patch_arch _ _ _

open Twist

structure Fan (x : I) (A : OTb b I) (N : OTb f.top I) (D : OTb b I) : Prop where
  small : N = f.up A + unary x f.piece
  large : D = A + unary x f.total

lemma exists_fringe {w : Ctrl b.u ℝ} (hw : 0 ≤ w)
    {c : α → ℝ} (hc : Lin b.u c) :
    ∃ f : Fringe b, mass f.total = w ∧ ∀ i, f.depth i ≤ Real.exp (c i) := by
  obtain ⟨P,d,_,hd0,hd,hm⟩ := PinBatch.exists_supply (w + Ctrl.const _ 1)
    (fun i => add_nonneg (hw i) zero_le_one) (ExpLin.const _ 0) hc
  have eqn (i) : d i * P.n i = w i + 1 := by
    simpa using congrArg (fun x => x i) hm

  have hn (i) : 0 < (P.n i : ℝ) :=
    pos_of_mul_pos_right (by rw [eqn]; exact add_pos_of_nonneg_of_pos (hw i) zero_lt_one) (hd0 i)
  let d' (i) := w i / P.n i
  have d'0 i : 0 ≤ d' i := div_nonneg (hw i) (hn i).le
  have d'e i : d' i ≤ Real.exp (c i) := by
    refine le_trans ((div_le_iff₀ (hn i)).mpr ?_) (hd i)
    rw [eqn]; simp
  let dc : Ctrl b.u ℝ := ⟨d', hc.exp.of_le' (fun i =>
    (abs_of_nonneg (d'0 i)).le.trans (d'e i))⟩
  refine ⟨⟨P,fun i => by exact_mod_cast hn i, dc,d'0⟩, Ctrl.ext ?_, d'e⟩
  funext i
  change mass (d' i • P.total i) = w i
  simp [d',(hn i).ne']

lemma exists_fan [Finite I] {x : I} {D : OTb b I} {w : Ctrl b.u ℝ} (hw : w ≤ D.width x)
    {c : α → ℝ} (hc : Lin b.u c) :
    ∃ f : Fringe b, ∃ A N, f.Fan x A N D ∧ A.width x = w ∧
      ∀ i, f.depth i ≤ Real.exp (c i) := by
  obtain ⟨f,hf,he⟩ := exists_fringe (sub_nonneg.mpr hw) hc
  exact ⟨f,D - unary x f.total,_,⟨rfl,by simp⟩,by simp [hf],he⟩

namespace Fan

variable {f} {x : I} {A D : OTb b I} {N : OTb f.top I}
  (fan : f.Fan x A N D)

include fan

lemma up_eq : f.up D = N + unary x f.rest := by
  rw [fan.small,add_assoc,← unary_add,f.piece_add,fan.large]
  rw [map_add]
  congr 1; exact reindex_unary _ _ _ _

lemma AD : A ≤ D := by
  rw [fan.large]
  exact le_add_of_nonneg_right (unary_nonneg _ f.total_nonneg)

lemma AN : f.up A ≤ N := by
  rw [fan.small]
  exact le_add_of_nonneg_right (unary_nonneg _ f.piece_nonneg)

lemma ND : N ≤ f.up D := by
  rw [fan.up_eq]
  exact le_add_of_nonneg_right (unary_nonneg _ f.rest_nonneg)

lemma shift (T : OTb b I) : f.Fan x (A+T) (N+f.up T) (D+T) :=
  ⟨by rw [map_add,fan.small,add_right_comm], by rw [fan.large,add_right_comm]⟩

lemma sub (T : OTb b I) : f.Fan x (A-T) (N-f.up T) (D-T) := by
  rw [sub_eq_add_neg,sub_eq_add_neg,sub_eq_add_neg,← map_neg]
  exact fan.shift (-T)

lemma inflate {J : Type} (g : I ↪ J) (r : Ctrl b.u Pole) :
    f.Fan (g x) (A.inflate r g) (N.inflate (Ctrl.reindex f.drop f.lin r) g) (D.inflate r g) := by
  constructor
  · rw [fan.small,inflate_add,extend_unary]
    congr 1; exact (reindex_inflate ..).symm
  · simp [fan.large,inflate_add]

lemma boxplus (E : OTb b I) (r : Ctrl b.u Pole) :
    f.Fan x (A.boxplus r E) (N.boxplus (Ctrl.reindex f.drop f.lin r) (f.up E)) (D.boxplus r E) := by
  have h : f.up (base (I := I) r) = base (Ctrl.reindex f.drop f.lin r) := reindex_base ..
  rw [Twist.boxplus, Twist.boxplus, Twist.boxplus,← h, add_sub_assoc, add_sub_assoc, add_sub_assoc, ← map_sub]
  exact fan.shift _

lemma boxplus' (E : OTb b I) (r : Ctrl b.u Pole) :
    f.Fan x (E.boxplus r A) ((f.up E).boxplus (Ctrl.reindex f.drop f.lin r) N)
        (E.boxplus r D) := by
  simpa only [Twist.boxplus,add_comm] using fan.boxplus E r

lemma relax {c : Budget α} (hc : Lin c.u b.u) :
    (f.reindex (c := c) id hc).Fan x (A.reindex id hc)
      (N.reindex id (hc.comp f.drop)) (D.reindex id hc) := by
  constructor
  · rw [fan.small,reindex_add,reindex_unary]; rfl
  · rw [fan.large,reindex_add,reindex_unary]; rfl

variable [Finite I] {m : I → Ctrl b.u ℝ} {e : Ctrl b.u ℝ}

lemma widthN : N.width x = f.dup (A.width x + f.depth) := by
  rw [fan.small,width_add,Pi.add_apply,width_unary_eq,map_add,f.mass_piece]
  congr 1; exact width_reindex ..

omit [Finite I] in
lemma wideD (h : A.WideWith m) : D.WideWith m := by
  rw [fan.large]
  exact h.add_unary x f.total_nonneg

lemma wideN (h : A.WideWith m) : N.WideWith (f.dup ∘ m) := by
  rw [fan.small]
  exact (h.reindex f.drop f.lin).add_unary x f.piece_nonneg

lemma nimbleA (h : D.Nimble x m e) : A.Nimble x m e := by
  simpa [fan.large] using h.sub_here f.total

lemma nimbleN (h : D.Nimble x m e) : N.Nimble x (f.dup ∘ m) (f.dup e) := by
  rw [fan.small]
  exact ((fan.nimbleA h).map (GeoMap.reindex Pole Seam f.drop f.lin)).add_here f.piece

end Fan
end Fringe

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
