module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Power
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Fan

@[expose] public section
noncomputable section

/-!
# Trilinear residual

R(x,y,z) = xyz − K(x,yz) − K(y,zx) − K(z,xy).
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates

lemma slot_cases (i j : Slot) : j = i ∨ j = i+1 ∨ j = i+2 := by
  fin_cases i <;> fin_cases j <;> decide

lemma next_ne (i : Slot) : i+1 ≠ i := by fin_cases i <;> decide
lemma last_ne (i : Slot) : i+2 ≠ i := by fin_cases i <;> decide
lemma last_next (i : Slot) : i+2 ≠ i+1 := by fin_cases i <;> decide

lemma univ_slot (i : Slot) : (Finset.univ : Finset Slot) = {i,i+1,i+2} := by
  ext j; simpa using (slot_cases i j)

lemma sum_slot {R : Type*} [AddCommMonoid R] (i : Slot) (x : Triple R) :
    ∑ j, x j = x i + (x (i+1) + x (i+2)) := by
  rw [univ_slot i, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simpa only [Finset.mem_singleton] using (last_next i).symm
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨(next_ne i).symm,(last_ne i).symm⟩

lemma prod_slot {R : Type*} [CommMonoid R] (i : Slot) (x : Triple R) :
    ∏ j, x j = x i * (x (i+1) * x (i+2)) :=
  sum_slot i (fun j => Additive.ofMul (x j))

def tri {R : Type} [AddCommGroup R] (f : Triple R → R)
    (add : ∀ m i x y, f (Function.update m i (x+y)) =
      f (Function.update m i x) + f (Function.update m i y)) : Tri R :=
  .mk' f add (by
    intro m i c x
    let u : R →+ R := {
      toFun := fun y => f (Function.update m i y)
      map_zero' := by simpa using add m i 0 0
      map_add' := add m i }
    exact map_zsmul u c x)

variable {R : Type} [CommRing R] [Spectra R]

def Colored (F : Tri R) :=
  ∀ (g : ScaleInk R) (w : Triple ℕ) (x : Triple R),
    (∀ i, g (w i) (x i)) → g (∑ i, w i) (F x)

namespace Knob

variable (k : Knob)

def arm (I : Band) (c : Cue) (i : Slot) : Tri R :=
  tri (fun x => k.kernel I c (x i) (x (i+1)*x (i+2))) (by
    intro m j x y
    rcases slot_cases i j with rfl|rfl|rfl
    · simp [(k.lace I c).add_left]
    · simp [add_mul,(k.lace I c).add_right]
    · simp [mul_add,(k.lace I c).add_right])

lemma arm_eval (I c i) (x : Triple R) :
    k.arm I c i x = k.kernel I c (x i) (x (i+1)*x (i+2)) := rfl

def residual (I : Band) (c : Cue) : Tri R :=
  .mkPiAlgebra ℤ Slot R - ∑ i, k.arm I c i

lemma residual_eval (I c) (x : Triple R) :
    k.residual I c x = (∏ i, x i) - ∑ i, k.kernel I c (x i) (x (i+1)*x (i+2)) := by
  simp [residual,arm_eval]

lemma colored (I c) : Colored (R := R) (k.residual I c) := by
  intro g w x hx
  rw [residual_eval]
  apply Ink.sub
  · rw [prod_slot 0, sum_slot 0]
    exact g.mix _ _ (hx _) (g.mix _ _ (hx _) (hx _))
  · apply Ink.sum
    intro i _
    rw [sum_slot i]
    exact (k.lace _ _).mix (g.mix _ _) (hx _) (g.mix _ _ (hx _) (hx _))
end Knob

/-- Joint witnesses on a chart. -/
structure Witness (L : Set Line) (x : Triple R) (z : Tone) (u : Triple Tone) : Prop where
  live (i) : Live L (x i) (u i)
  r_eq : z.r = ∑ i, (u i).r
  s_eq (l : Line) (hl : l ∈ L) (s : Triple ℝ) (hs : ∀ i, (u i).s l = s i) :
    z.s l = ((∑ i, s i : ℝ) : EReal)

open Spectral
variable [Spectral R]

private lemma witness {L} (x : Triple R) (i) {z a b : Tone}
    (ha : Live L (x i) a) (hb : Live L (x (i+1)*x (i+2)) b) (sum : Sums L z a b) :
    ∃ u, Witness L x z u ∧ u i = a := by
  obtain ⟨v,w,hv,hw,t⟩ := live_mul hb
  let u := fun j => if j = i then a else if j = i+1 then v else w
  have h0 : u i = a := _root_.ite_eq_left rfl
  have h1 : u (i+1) = v := by simp [u]
  have h2 : u (i+2) = w := by simp [u]
  refine ⟨u,⟨?_,?_,?_⟩,h0⟩
  · intro j
    rcases slot_cases i j with e|e|e <;> rw [e]
    · rwa [h0]
    · rwa [h1]
    · rwa [h2]
  · rw [sum_slot i,h0,h1,h2,sum.r_eq,t.r_eq]
  · intro l hl s hs
    rw [sum_slot i]
    exact sum.s_eq l hl _ _ (h0 ▸ hs i)
      (t.s_eq l hl _ _ (h1 ▸ hs (i+1)) (h2 ▸ hs (i+2)))

lemma Knob.residual_live (k : Knob) {L} (hf : Free L {6})
    {I c} {x : Triple R} {z} (v : Live L (k.residual I c x) z) (i : Slot) :
    ∃ u, Witness L x z u ∧
      ((u i).r ≤ (k.mid I).b ∨ ∃ j, j ≠ i ∧ (k.mid I).a ≤ (u j).r) := by
  rw [k.residual_eval, prod_slot i,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← sub_sub] at v
  rcases live_sub v with h|h
  · obtain ⟨a,b,ha,hb,s,p⟩ := k.sub_kernel_live hf h
    obtain ⟨u,w,rfl⟩ := witness x i ha hb s
    exact ⟨_,w,.inl p⟩
  · obtain ⟨j,hj,h⟩ := live_sum h
    obtain ⟨a,b,ha,hb,s,p⟩ := k.kernel_live hf h
    obtain ⟨u,w,rfl⟩ := witness x j ha hb s
    exact ⟨_,w,.inr ⟨j,(Finset.mem_erase.mp hj).1,p⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates
