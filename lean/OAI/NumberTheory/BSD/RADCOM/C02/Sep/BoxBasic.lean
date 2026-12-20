module

public import OAI.NumberTheory.BSD.RADCOM.C02.Box
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Elementary calculus of boxes

Isomorphisms, powers and rescoring. A weaker fullness condition
than `Good` suffices for finiteness of volume: linear independence
of the rows, with extra letters grouped into columns.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.QBox

open scoped Classical

variable {A B D E F G : Type}

/-- Full row rank. -/
def Full (x : QBox A E) : Prop :=
  LinearIndependent ℚ (fun a (p : x.C × E) => x.col p.1 a p.2)

/-- Change scores at the center. -/
@[instance_reducible] def rescore (x : QBox A E) (s : x.C → ℝ) : QBox A E :=
  { x with s }

/-- Isomorphism covering specified row and letter bijections. -/
def Iso (x : QBox A E) (y : QBox B F) (e : A ≃ B) (f : E ≃ F) : Prop :=
  ∃ g : x.C ≃ y.C, (∀ c, x.s c = y.s (g c)) ∧
    (∀ c a i, x.col c a i = y.col (g c) (e a) (f i))

/-- Tensor power. -/
@[instance_reducible] def power (x : QBox A E) (J : Type) [Fintype J] :
    QBox (J → A) (J → E) where
  C := J → x.C
  s c := ∑ j, x.s (c j)
  col c a i := ∏ j, x.col (c j) (a j) (i j)

variable {x x' : QBox A E}

lemma full_iff [Fintype A] :
    x.Full ↔ ∀ b : A → ℚ, (∀ c i, ∑ a, b a * x.col c a i = 0) → ∀ a, b a = 0 := by
  simp [Full, Fintype.linearIndependent_iff, funext_iff]

lemma Full.rescore (hx : x.Full) (s) : (x.rescore s).Full := hx
lemma Full.shift (hx : x.Full) (s) : (x.shift s).Full := hx

lemma Has.sum_zero [Fintype A] {v r} (hv : x.Has v r) {b : A → ℚ} (i : E)
    (h : ∀ c, ∑ a, b a * x.col c a i = 0) :
    ∑ a, b a * v a i = 0 := by
  obtain ⟨d,_,hd⟩ := hv
  simp_rw [hd, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun c _ => by
    simp_rw [mul_left_comm _ (d c), ← Finset.mul_sum, h, mul_zero]

lemma Full.mono [Finite A] (hx : x.Full) (h : x ≤ x') : x'.Full := by
  let := Fintype.ofFinite A
  exact full_iff.mpr fun b hb => full_iff.mp hx b fun c i =>
    (column_le h c).sum_zero i (fun d => hb d i)

lemma Full.concat [Finite A] (hx : x.Full) (x' : QBox A E) : (x.concat x').Full :=
  hx.mono (x.le_concat_left x')

lemma Good.full [Finite A] [Nonempty E] (hx : x.Good) : x.Full := by
  let := Fintype.ofFinite A
  obtain ⟨_,hx⟩ := hx
  obtain ⟨i⟩ := ‹Nonempty E›
  refine full_iff.mpr fun b hb a => ?_
  simpa [delta] using (hx (delta a i)).sum_zero i (fun c => hb c i)

lemma Good.rescore (hx : x.Good) (s) : (x.rescore s).Good := by
  obtain ⟨r,h⟩ := (Set.finite_range s).bddBelow
  obtain ⟨_,hx⟩ := hx
  refine ⟨r,fun v => ?_⟩
  obtain ⟨b,_,hb⟩ := hx v
  exact ⟨b, fun c _ => h (Set.mem_range_self c), hb⟩

lemma rescore_mono (x : QBox A E) {s t} (h : s ≤ t) :
    x.rescore s ≤ x.rescore t :=
  le_of_columns fun c => ((x.rescore t).column c).down (h c)

lemma shift_mono {s t : ℝ} (h : x ≤ x') (e : s ≤ t) :
    x.shift s ≤ x'.shift t :=
  le_of_columns fun c => ((column_le h c).shift t).down (by simpa [shift])

@[simp] lemma shift_zero (x : QBox A E) : x.shift 0 = x := by simp [shift]

@[simp] lemma shift_shift (x : QBox A E) (s t : ℝ) :
    (x.shift s).shift t = x.shift (s+t) := by simp [shift, add_assoc]

variable {y : QBox B F} {e : A ≃ B} {f : E ≃ F}

lemma Full.prod [Finite A] [Finite B] (hx : x.Full) (hy : y.Full) :
    (x.prod y).Full := by
  let := Fintype.ofFinite A; let := Fintype.ofFinite B
  refine full_iff.mpr ?_
  rintro w hw ⟨a,b⟩
  refine full_iff.mp hy (fun b => w (a,b)) (fun d j => ?_) b
  refine full_iff.mp hx (fun a => ∑ b, w (a,b) * y.col d b j) (fun c i => ?_) a
  specialize hw (c,d) (i,j)
  rw [Fintype.sum_prod_type] at hw
  simp_rw [Finset.sum_mul]
  convert hw using 1
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rw [mul_assoc, mul_comm (y.col d b j)]
    rfl

lemma Iso.refl (x : QBox A E) : x.Iso x (.refl _) (.refl _) :=
  ⟨.refl _, fun _ => rfl, fun _ _ _ => rfl⟩

lemma Iso.symm (h : x.Iso y e f) : y.Iso x e.symm f.symm := by
  obtain ⟨g,hs,hc⟩ := h
  exact ⟨g.symm, by simp [hs], by simp [hc]⟩

lemma Iso.trans {z : QBox D G} {e' f'} (h : x.Iso y e f) (k : y.Iso z e' f') :
    x.Iso z (e.trans e') (f.trans f') := by
  obtain ⟨g,hs,hc⟩ := h
  obtain ⟨i,is,ic⟩ := k
  exact ⟨g.trans i, by simp [hs,is], by simp [hc,ic]⟩

lemma Iso.congr {e' : A ≃ B} {f' : E ≃ F} (h : x.Iso y e f)
    (he : ∀ a, e a = e' a) (hf : ∀ i, f i = f' i) : x.Iso y e' f' :=
  (Equiv.ext he) ▸ (Equiv.ext hf) ▸ h

lemma iso_perm (x : QBox A E) (e : A ≃ B) :
    x.Iso (x.perm e) e (.refl _) :=
  ⟨.refl _, fun _ => rfl, by simp [perm]⟩

lemma iso_relabel (x : QBox A E) (f : E ≃ F) :
    x.Iso (x.relabel f) (.refl _) f :=
  ⟨.refl _, fun _ => rfl, by simp [relabel]⟩

lemma Iso.concat {y' : QBox B F} (h : x.Iso y e f) (k : x'.Iso y' e f) :
    (x.concat x').Iso (y.concat y') e f := by
  obtain ⟨g,hs,hc⟩ := h
  obtain ⟨i,is,ic⟩ := k
  exact ⟨g.sumCongr i, Sum.rec hs is, Sum.rec hc ic⟩

lemma iso_concat_flip (x x' : QBox A E) :
    (x.concat x').Iso (x'.concat x) (.refl _) (.refl _) :=
  ⟨.sumComm .., by rintro (_|_) <;> rfl, by rintro (_|_) _ _ <;> rfl⟩

lemma Iso.le (h : x.Iso x' (.refl _) (.refl _)) : x ≤ x' := by
  obtain ⟨g,hs,hc⟩ := h
  refine le_of_columns fun c => ?_
  rw [hs, funext (fun a => funext (hc c a))]
  exact x'.column (g c)

lemma Iso.perm_relabel_le (h : x.Iso y e f) : (x.perm e).relabel f ≤ y :=
  (((x.iso_perm e).trans ((x.perm e).iso_relabel f)).symm.trans h |>.congr
    (by simp) (by simp)).le

lemma Good.iso (hx : x.Good) (h : x.Iso y e f) : y.Good :=
  ((hx.perm e).relabel f).mono h.perm_relabel_le

lemma Full.iso [Finite B] (hx : x.Full) (h : x.Iso y e f) : y.Full := by
  let := Fintype.ofFinite B; let := Fintype.ofEquiv B e.symm
  obtain ⟨g,_,hc⟩ := h
  refine full_iff.mpr fun w hw b => ?_
  obtain ⟨a,rfl⟩ := e.surjective b
  refine full_iff.mp hx (w ∘ e) (fun c i => ?_) a
  simp_rw [hc]
  exact (e.sum_comp (fun b => w b * y.col (g c) b (f i))).trans (hw _ _)

lemma Iso.prod {D D' G G' : Type} {z : QBox D G} {w : QBox D' G'} {p q}
    (h : x.Iso y e f) (k : z.Iso w p q) :
    (x.prod z).Iso (y.prod w) (e.prodCongr p) (f.prodCongr q) := by
  obtain ⟨g,hs,hc⟩ := h
  obtain ⟨i,is,ic⟩ := k
  exact ⟨g.prodCongr i, by simp [QBox.prod, hs,is], by simp [QBox.prod, hc,ic]⟩


variable {I J : Type} [Fintype I] [Fintype J]

lemma Iso.power (h : x.Iso y e f) (i : I ≃ J) :
    (x.power I).Iso (y.power J) (i.arrowCongr e) (i.arrowCongr f) := by
  obtain ⟨g,hs,hc⟩ := h
  refine ⟨i.arrowCongr g, fun c => ?_, fun c a k => ?_⟩
  · exact Fintype.sum_equiv i _ _ (fun j => by
      change x.s (c j) = y.s (g (c (i.symm (i j))))
      simp [hs])
  · exact Fintype.prod_equiv i _ _ (fun j => by
      change x.col (c j) (a j) (k j) =
        y.col (g (c (i.symm (i j)))) (e (a (i.symm (i j)))) (f (k (i.symm (i j))))
      simp [hc])

lemma iso_power_sum (x : QBox A E) (I J : Type) [Fintype I] [Fintype J] :
    (x.power (I ⊕ J)).Iso ((x.power I).prod (x.power J))
      (.sumArrowEquivProdArrow ..) (.sumArrowEquivProdArrow ..) :=
  ⟨.sumArrowEquivProdArrow .., fun _ => Fintype.sum_sum_type _, fun _ _ _ => Fintype.prod_sum_type _⟩

lemma iso_power_one (x : QBox A E) (I : Type) [Fintype I] [Unique I] :
    (x.power I).Iso x (.funUnique ..) (.funUnique ..) :=
  ⟨.funUnique .., fun _ => Fintype.sum_unique _, fun _ _ _ => Fintype.prod_unique _⟩


lemma on_letters (p : (I : Type) → [Fintype I] → [Nonempty I] → Prop)
    (one : p Unit)
    (more : ∀ (I : Type) [Fintype I] [Nonempty I], p I → p (I ⊕ Unit))
    (congr : ∀ (I J : Type) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J],
      (I ≃ J) → p I → p J)
    (I : Type) [Fintype I] [Nonempty I] : p I := by
  have hp := Fintype.card_pos (α := I)
  obtain ⟨n,hn⟩ : ∃ n, Fintype.card I = n+1 :=
    ⟨Fintype.card I - 1, (Nat.sub_add_cancel hp).symm⟩
  clear hp
  induction n generalizing I with
  | zero => exact congr Unit I (Fintype.equivOfCardEq (by simp [hn])) one
  | succ n ih =>
    exact congr _ I (Fintype.equivOfCardEq (by simp [hn])) (more _ (ih (Fin (n+1)) (by simp)))

lemma Full.power [Finite A] (hx : x.Full) (I : Type) [Fintype I] [Nonempty I] :
    (x.power I).Full := by
  have h := hx.iso (x.iso_power_one Unit).symm
  exact on_letters (fun I _ _ => (x.power I).Full) h
    (fun J _ _ ih => (ih.prod h).iso (x.iso_power_sum J Unit).symm)
    (fun _ _ _ _ _ _ e ih => ih.iso ((Iso.refl x).power e)) I

end OAI.NumberTheory.BSD.RADCOM.QBox
