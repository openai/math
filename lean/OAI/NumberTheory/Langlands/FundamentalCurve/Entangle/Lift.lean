module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.TestCone
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.FormPull

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

variable {ι : Type} [Fintype ι]

/-- A form on tests sees only the symmetric parts. -/
def SeesSym (f : Form (Test ι)) : Prop := ∀ X Y, f (sym X) Y = f X Y

namespace SeesSym

variable {f g : Form (Test ι)}

lemma right (h : SeesSym f) (X Y) : f X (sym Y) = f X Y := by rw [f.sym,h,f.sym]

lemma zero : SeesSym (0 : Form (Test ι)) := fun _ _ => rfl

lemma add (h : SeesSym f) (k : SeesSym g) : SeesSym (f+g) := by simp [SeesSym,h _ _,k _ _]
lemma sub (h : SeesSym f) (k : SeesSym g) : SeesSym (f-g) := by simp [SeesSym,h _ _,k _ _]
lemma smul (h : SeesSym f) (c : ℝ) : SeesSym (c • f) := by simp [SeesSym,h _ _]

lemma pull {j : Type} [Fintype j] (h : SeesSym f) (C : Fin 2 → Matrix ι j ℝ) :
    SeesSym (f.pull (substitute C)) := by
  intro X Y
  simp [substitute_sym,h _ _]

lemma ext (h : SeesSym f) (k : SeesSym g)
    (e : ∀ a b x y, f (probe a x) (probe b y) = g (probe a x) (probe b y)) : f = g := by
  apply Form.ext; intro X Y
  rw [←h,←k,←h.right,←k.right]

  apply test_induction (p := fun Z => f Z (sym Y) = g Z (sym Y)) X
  · intro A B h1 h2; simp [h1,h2]
  intro a x
  apply test_induction (p := fun Z => f (probe a x) Z = g (probe a x) Z) Y
  · intro A B h1 h2; simp [h1,h2]
  · exact fun b y => e ..

end SeesSym

lemma isClosed_seesSym : IsClosed {f : Form (Test ι) | SeesSym f} := by
  unfold SeesSym; simp_rw [ofPred_forall]
  exact isClosed_iInter fun X => isClosed_iInter fun Y => isClosed_eq (Form.cont ..) (Form.cont ..)

section
variable (f : Fin 2 → Form (ι → ℝ))

open Classical in
/-- Form-as-functional on tests. -/
def probeLift : Test ι →ₗ[ℝ] ℝ where
  toFun X := ∑ b, ∑ i, ∑ j, sym X b i j * f b (Pi.single i 1) (Pi.single j 1)
  map_add' X Y := by
    simp only [map_add,Pi.add_apply,Matrix.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [map_smul,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,
      Finset.mul_sum]

@[simp] lemma probeLift_sym (X : Test ι) : probeLift f (sym X) = probeLift f X := by
  simp [probeLift]

@[simp] lemma probeLift_probe (b : Fin 2) (x : ι → ℝ) : probeLift f (probe b x) = f b x x := by
  classical
  have hx : x = ∑ i, x i • Pi.single i (1:ℝ) := by
    ext; simp [Pi.single_apply]
  conv_rhs => rw [hx]
  simp only [probeLift,LinearMap.coe_mk,AddHom.coe_mk,sym_probe,probe_apply]
  rw [Finset.sum_eq_single b]
  · simp only [ite_true,vecMulVec_apply]
    rw [Form.sum1]
    simp only [Form.sum2]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [Form.smul1,Form.smul2,mul_assoc]
  · intro a _ ha; simp [ha]
  · simp

@[simp] lemma probeLift_mix (b : Fin 2) (x y : ι → ℝ) :
    probeLift f (mix b x y) = f b x y := by
  rw [mix_polar]
  simp [Form.sym (f b) y x]; ring
end

/-- Symmetric extension from probes with linear rows. -/
lemma probe_matrix_exists (f : Fin 2 → (ι → ℝ) → Test ι →ₗ[ℝ] ℝ)
    (hs : ∀ a x Y, f a x (sym Y) = f a x Y)
    (hc : ∀ a b x y, f a x (probe b y) = f b y (probe a x)) :
    ∃ g : Form (Test ι), SeesSym g ∧ ∀ a x Y, g (probe a x) Y = f a x Y := by
  have h0 (Y : Test ι) : ∃ l : Test ι →ₗ[ℝ] ℝ, ∀ a x, l (probe a x) = f a x Y := by
    let p (Y : Test ι) := ∃ l : Test ι →ₗ[ℝ] ℝ, ∀ a x, l (probe a x) = f a x Y
    suffices p (sym Y) by simpa [p,hs] using this
    apply test_induction
    · rintro A B ⟨l,hl⟩ ⟨m,hm⟩; exact ⟨l-m,by simp [hl,hm]⟩
    · exact fun b y => ⟨_,fun _ _ => hc ..⟩
  choose l hl using h0
  let g (X Y : Test ι) := l Y (sym X)
  have gc (X Y) : g X Y = g Y X := by
    have hs' (A B : Test ι) (h : sym A = sym B) : g Y A = g Y B := by
      apply test_induction (p:=fun Z => l A Z = l B Z) Y
      · intro _ _ h1 h2; simp [h1,h2]
      · intro a x; rw [hl,hl,←hs _ _ A,←hs _ _ B,h]
    have h1 : g X Y = g (sym X) Y := by simp [g]
    rw [h1,hs' X (sym X) (by simp)]
    apply test_induction (p:=fun Z => g Z Y = g Y Z) X
    · intro A B hA hB
      have h2 : g Y (A-B) = g Y A - g Y B := by
        apply test_induction (p:=fun Z => l (A-B) Z = l A Z - l B Z) Y
        · intro _ _ e1 e2; rw [map_sub,map_sub,map_sub,e1,e2]; ring
        · intro a x; simp [hl]
      rw [h2,←hA,←hB]; simp [g]
    · intro a x
      simp only [g,sym_probe,hl]
      rw [←hs]
      apply test_induction (p:=fun Z => f a x Z = l (probe a x) Z) Y
      · intro _ _ e1 e2; simp [e1,e2]
      · intro b y; rw [hl,hc]
  have ig : IsForm g := ⟨gc,by simp [g],by simp [g]⟩
  refine ⟨⟨g,ig⟩, ?_, ?_⟩
  · intro X Y; change g (sym X) Y = g X Y; simp [g]
  · intro a x Y; change g (probe a x) Y = _; simp [g,hl]

lemma probe_biquadratic_exists (f : Fin 2 → (ι → ℝ) → Fin 2 → Form (ι → ℝ))
    (hc : ∀ a b x y, f a x b y y = f b y a x x) :
    ∃ g : Form (Test ι), SeesSym g ∧
      ∀ a b x y, g (probe a x) (probe b y) = f a x b y y := by
  obtain ⟨g,hs,h⟩ := probe_matrix_exists (fun a x => probeLift (f a x))
    (fun _ _ _ => probeLift_sym ..)
    (by intro a b x y; rw [probeLift_probe,probeLift_probe,hc])
  exact ⟨g,hs,fun _ _ _ _ => (h ..).trans (probeLift_probe ..)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
