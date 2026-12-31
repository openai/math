module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Platen.Roller

/-!
# Turning bath reads
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Code ED.Torsion ArithmeticGeometry.Langlands.Script Generic Sea
open scoped Ac Scalar

variable {C : Ac.{0}} [Tensor C] [Scalar C] [Sea C] [OpenSea C]
variable {d e : Type} [Fintype d] [Fintype e] {Y Z : C}
variable [Division] [TorsionData] [TorsionLaws] [Framed.FlatProductLaw]

namespace Platen

open CategoryTheory.Langlands

variable (p : Platen d Y) (q : Platen e Z)

def pane (f : Fun (d ⊕ d)) (g : Fun (e ⊕ e)) : Fun ((d ⊕ e) ⊕ (d ⊕ e)) :=
  fun t => f (t ∘ Sum.map Sum.inl Sum.inl) * g (t ∘ Sum.map Sum.inr Sum.inr)

variable {A B : Width d} {U V : Width e}

def Rolled (A B : Width d) (U V : Width e) (f : Fun (d ⊕ d)) (g : Fun (e ⊕ e)) : Prop :=
  (p.duo q).bath.look ((A.sum U).sum (B.sum V)) (pane f g) ≫ₐ
    (tInterchange p.D q.D Y Z).hom =
  (tInterchange ..).hom ≫ₐ
    p.bath.look (A.sum B) f ⊗ₐ q.bath.look (U.sum V) g

lemma rolled_cell {a b u v} (ha : a ∈ gamma A) (hb : b ∈ gamma B)
    (hu : u ∈ gamma U) (hv : v ∈ gamma V) :
    Rolled p q A B U V (crossFn a b) (crossFn u v) := by
  have e : pane (crossFn a b) (crossFn u v) =
      crossFn (crossFn a u) (crossFn b v) := funext fun _ => mul_mul_mul_comm ..
  rw [Rolled, e]
  apply ((p.across p.D).data.tensor (q.across q.D).data).toOn.ext_in
  rintro ⟨i,j⟩
  change _ ≫ₐ ((p.D ◁ₐ p.cut.proj i) ⊗ₐ (q.D ◁ₐ q.cut.proj j)) =
    _ ≫ₐ ((p.D ◁ₐ p.cut.proj i) ⊗ₐ (q.D ◁ₐ q.cut.proj j))
  rw [Mor.seq_assoc, Mor.seq_assoc, tMap_seq_tMap, p.bath_look, q.bath_look, tMap_seq,
      ← Mor.seq_assoc (tInterchange ..).hom, turn, ← Mor.seq_assoc, (p.duo q).bath_look]
  rw [Still.duo_look (f := crossFn a u) (g := crossFn b v) _ _ (gamma_box ha hu) (gamma_box hb hv)]
  dsimp only [duo]
  rw [Still.duo_look _ _ ha hu, Still.duo_look _ _ hb hv,
      Still.duo_look _ _ ha hb, Still.duo_look _ _ hu hv,
      Mor.seq_assoc, Mor.seq_assoc, tInterchange_nat]

lemma rolled [Division.Laws] {f g} (hf : f ∈ gamma (A.sum B)) (hg : g ∈ gamma (U.sum V)) :
    Rolled p q A B U V f g := by
  refine gamma_box_induction hf (motive := fun f => Rolled p q A B U V f g) ?_ ?_
  · intro a ha b hb
    refine gamma_box_induction hg (motive := Rolled p q A B U V (crossFn a b))
      (fun u hu v hv => rolled_cell p q ha hb hu hv) ?_
    intro u v ihu ihv
    have e : pane (crossFn a b) (u+v) = pane (crossFn a b) u + pane (crossFn a b) v :=
      funext fun _ => mul_add ..
    rw [Rolled,e,map_add,map_add,Mor.add_seq,ihu,ihv,tMap_add,Mor.seq_add]
  · intro a b ia ib
    have e : pane (a+b) g = pane a g + pane b g := funext fun _ => add_mul ..
    rw [Rolled,e,map_add,map_add,Mor.add_seq,ia,ib,add_tMap,Mor.seq_add]

variable [Division.Laws]

omit [Division] [TorsionData] [TorsionLaws] [Framed.FlatProductLaw] [Division.Laws] in
lemma blank (d e : Type) [Fintype d] [Fintype e] :
    (0 : Width d).sum (0 : Width e) = 0 := by
  apply Subtype.ext; ext (_|_) (_|_) : 1 <;> simp

lemma mix_left (m : ℕ) (i : d) {f g} (hf : f ∈ unary 2) (hg : g ∈ unary 2) :
    (p.duo q).bath.mix (step m (.inl i)) f g ≫ₐ
      (tInterchange p.D q.D Y Z).hom =
    (tInterchange ..).hom ≫ₐ p.bath.mix (step m i) f g ▷ₐ (q.D ⊗ₒ Z) := by
  have w : quad (step (d := d ⊕ e) m (.inl i)) = (quad (step m i)).sum 0 := by
    apply Subtype.ext; ext (_|_) (_|_) : 1 <;> simp [quad,step,Pi.single_apply]
    split_ifs <;> simp_all
  have b : pane (e := e) (mixFn (-step m i) (step m i) f g) 1 =
      mixFn (-step m (.inl i)) (step m (.inl i)) f g := by
    funext t
    simp [pane,mixFn,pull,plusV_dot,minusV_dot,step]
  have h := p.rolled q (mixFn_mem (-step m i) (step m i) hf hg)
    (U := 0) (V := 0) (g := 1) (by rw [blank]; exact gamma_one)
  rw [Rolled,b,blank,q.bath.look_one,quad_neg] at h
  rw [Still.mix,Still.mix,quad_neg,quad_neg,w]; exact h

lemma mix_right (m : ℕ) (i : e) {f g} (hf : f ∈ unary 2) (hg : g ∈ unary 2) :
    (p.duo q).bath.mix (step m (.inr i)) f g ≫ₐ
      (tInterchange p.D q.D Y Z).hom =
    (tInterchange ..).hom ≫ₐ (p.D ⊗ₒ Y) ◁ₐ q.bath.mix (step m i) f g := by
  have w : quad (step (d := d ⊕ e) m (.inr i)) = Width.sum 0 (quad (step m i)) := by
    apply Subtype.ext; ext (_|_) (_|_) : 1 <;> simp [quad,step,Pi.single_apply]
    split_ifs <;> simp_all
  have b : pane (d := d) 1 (mixFn (-step m i) (step m i) f g) =
      mixFn (-step m (.inr i)) (step m (.inr i)) f g := by
    funext t
    simp [pane,mixFn,pull,plusV_dot,minusV_dot,step]
  have h := p.rolled q (A := 0) (B := 0) (f := 1) (by rw [blank]; exact gamma_one)
    (mixFn_mem (-step m i) (step m i) hf hg)
  rw [Rolled,b,blank,p.bath.look_one,quad_neg] at h
  rw [Still.mix,Still.mix,quad_neg,quad_neg,w]; exact h

omit [Division.Laws] [OpenSea C] [Framed.FlatProductLaw] in
lemma tint (x : Still (d ⊕ d) Y) {B : C} (y : Still (e ⊕ e) B)
    (u v) (ψ : Mor B B →ₐ[k C] Mor Z Z) (t : Mor Y Z) {f}
    (h : ∀ i, x.mix u f (Pattern.col i) ≫ₐ t = t ≫ₐ ψ (y.mix v f (Pattern.col i))) (c) :
    x.bleach u c f ≫ₐ t = t ≫ₐ ψ (y.bleach v c f) := by
  rw [Still.bleach,Still.bleach,map_add,map_smul,Algebra.smul_def, Algebra.smul_def,
    Mor.add_seq,Mor.seq_add,h,Mor.mul_def,Mor.mul_def]
  rw [Mor.seq_assoc, show algebraMap _ _ c ≫ₐ t = t ≫ₐ algebraMap _ _ c from Sea.natural t c,
    ← Mor.seq_assoc,h,Mor.seq_assoc]

lemma bleach_left (m : ℕ) (i : d) (c) {f} (hf : f ∈ unary 2) :
    (p.duo q).bath.bleach (step m (.inl i)) c f ≫ₐ
      (tInterchange p.D q.D Y Z).hom =
    (tInterchange ..).hom ≫ₐ p.bath.bleach (step m i) c f ▷ₐ (q.D ⊗ₒ Z) :=
  tint _ p.bath _ (step m i) (Sea.right _ _) _
    (fun j => p.mix_left q m i hf (col_mem j)) c

lemma bleach_right (m : ℕ) (i : e) (c) {f} (hf : f ∈ unary 2) :
    (p.duo q).bath.bleach (step m (.inr i)) c f ≫ₐ
      (tInterchange p.D q.D Y Z).hom =
    (tInterchange ..).hom ≫ₐ (p.D ⊗ₒ Y) ◁ₐ q.bath.bleach (step m i) c f :=
  tint _ q.bath _ (step m i) (Sea.left _ _) _
    (fun j => p.mix_right q m i hf (col_mem j)) c

end Platen

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
