module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Two.Twins
public import Mathlib.Algebra.Field.ZMod

/-!
# Elementary subgroup lemmas in characteristics three and five
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Matrix

namespace BSD.Modular.Switch

namespace Two

def NormalPair {K : Type*} [Field K] (x y : M K) : Prop :=
  x*y = -(y*x) ∧ ∀ z : M K, Half z →
    z = x ∨ z = -x ∨ z = y ∨ z = -y ∨ z = x*y ∨ z = -(x*y)

/-- Sufficient structure for detection on ad⁰(1). -/
def Image.Good {K : Type*} [Field K] (G : Image K) : Prop :=
  ∃ x y, G.has x ∧ G.has y ∧ Twins x y ∧
    (NormalPair x y ∨ ∃ a : K, a^2 = -1 ∧ G.has (a • (1 : M K)))

lemma Image.Good.big {K : Type*} [Field K] {G : Image K} (h : G.Good) : G.Big := by
  obtain ⟨x,y,hx,hy,p,_⟩ := h
  exact ⟨_,_,⟨hx,p.left.det⟩,⟨hy,p.right.det⟩,p.big⟩

namespace Three

def u : M (ZMod 3) := !![1,1;1,-1]
def v : M (ZMod 3) := !![1,-1;-1,-1]
def w : M (ZMod 3) := !![0,1;-1,0]

lemma uv : u*v = w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [u,v,w] <;> decide

lemma twins : Twins u v where
  left := ⟨by simp [u,trace_fin_two], by simp [u,det_fin_two]; decide⟩
  right := ⟨by simp [v,trace_fin_two], by simp [v,det_fin_two]; decide⟩
  regular := by rw [uv]; simp [w,trace_fin_two]; decide

lemma forall_M {p : M (ZMod 3) → Prop}
    (h : ∀ a b c d, p !![a,b;c,d]) : ∀ z, p z := by
  intro z
  have : z = !![z 0 0,z 0 1;z 1 0,z 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [this]; apply h

lemma eq_iff (x y : M (ZMod 3)) :
    x = y ↔ x 0 0 = y 0 0 ∧ x 0 1 = y 0 1 ∧ x 1 0 = y 1 0 ∧ x 1 1 = y 1 1 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨_,_,_,_⟩
    ext i j; fin_cases i <;> fin_cases j <;> assumption

set_option synthInstance.maxSize 512 in
lemma normal : NormalPair u v := by
  constructor
  · rw [eq_neg_iff_add_eq_zero, twins.sum, uv]; simp [w,trace_fin_two]
  · suffices ∀ z : M (ZMod 3), z.trace = 0 → z.det = 1 →
        z = u ∨ z = -u ∨ z = v ∨ z = -v ∨ z = w ∨ z = -w by
      rw [uv]
      exact fun z h => this z h.tr h.det
    apply forall_M
    simp only [eq_iff]
    simp [trace_fin_two,det_fin_two,u,v,w]
    decide

lemma dense_shape : ∀ x : M (ZMod 3), x.det = 1 → Dense x →
    x = u ∨ x = -u ∨ x = v ∨ x = -v := by
  apply forall_M
  simp only [eq_iff]
  simp [det_fin_two,Dense,Both,u,v]
  decide

lemma mono_shape : ∀ x : M (ZMod 3), x.det = 1 → Mono x →
    x = 1 ∨ x = -1 ∨ x = w ∨ x = -w := by
  apply forall_M
  simp only [eq_iff]
  simp [det_fin_two,Mono,w]
  decide

variable (G : Image (ZMod 3))

lemma dense_good (x : M (ZMod 3)) (hx : G.D x) (d : Dense x) : G.Good := by
  obtain ⟨y,⟨hy,e⟩,_,hd⟩ := Image.to_H hx d.1
  have sq {z : M (ZMod 3)} (hz : Half z) (h : G.has (-z)) : G.has z := by
    simpa [hz.sq] using G.mul (G.mul h h) h
  have hm : G.has u ∨ G.has v := by
    rcases dense_shape y e (hd d) with rfl|rfl|rfl|rfl
    · exact .inl hy
    · exact .inl (sq twins.left hy)
    · exact .inr hy
    · exact .inr (sq twins.right hy)
  have both : G.has u ∧ G.has v := by
    rcases hm with a|a
    · refine ⟨a,?_⟩
      convert G.mul (G.mul G.sign a) G.sign using 1
      simp [c,u,v]
    · refine ⟨?_,a⟩
      convert G.mul (G.mul G.sign a) G.sign using 1
      simp [c,u,v]
  exact ⟨_,_,both.1,both.2,twins,.inl normal⟩

lemma dichotomy : G.Good ∨ G.Tri ∨ ∀ x, G.D x → Mono x := by
  by_cases h : G.Tri
  · exact .inr (.inl h)
  by_cases hd : ∃ x, G.D x ∧ Dense x
  · obtain ⟨x,hx,d⟩ := hd
    exact .inl (dense_good G x hx d)
  · push Not at hd
    exact .inr (.inr (fun _ hx => Image.mono (by decide) h hd hx))

lemma good_of_big (h : G.Big) : G.Good := by
  rcases dichotomy G with a|a|a
  · exact a
  · exact (h.not_tri a).elim
  · obtain ⟨x,y,hx,hy,e⟩ := h
    apply False.elim
    apply e
    have : x*y = y*x := by
      rcases mono_shape x hx.2 (a _ hx.d) with rfl|rfl|rfl|rfl <;>
        rcases mono_shape y hy.2 (a _ hy.d) with rfl|rfl|rfl|rfl <;> simp
    simp [this]

end Three

namespace Five
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable (G : Image (ZMod 5))


lemma trace_cube (d : M (ZMod 5)) :
    (d*d*d).trace = d.trace ^ 3 - 3*d.det*d.trace := by
  simp [trace_fin_two,det_fin_two,mul_apply,Fin.sum_univ_two]
  ring

def Scalar : Prop := ∃ a : ZMod 5, a^2 = -1 ∧ G.has (a • (1 : M (ZMod 5)))

lemma scalar_of_cube (d : M (ZMod 5)) (h : G.has d) (hd : d.det ^ 2 = -1)
    (ht : d.trace ^ 3 - 3*d.det*d.trace = 0) :
    Scalar G := by
  have hm := G.mul (G.mul h h) h
  have s := G.mul hm hm
  have e : (d*d*d).trace = 0 := by rw [trace_cube, ht]
  have a := cayley (d*d*d)
  rw [e,zero_smul,zero_sub,← neg_smul, det_mul,det_mul, ← pow_two d.det,hd, neg_one_mul,neg_neg] at a
  exact ⟨_,hd,a ▸ s⟩

variable {G}

lemma trace_ex (hs : ¬ Scalar G) (d : M (ZMod 5)) (h : G.has d) (hd : d.det ^ 2 = -1) :
    d.trace ^ 2 = 2*d.det := by
  by_contra he
  apply hs
  apply scalar_of_cube G d h hd
  have : ∀ t a : ZMod 5, a^2 = -1 → t^2 ≠ 2*a → t^3 - 3*a*t = 0 := by decide
  exact this _ _ hd he

lemma cross (hs : ¬ Scalar G) (d : M (ZMod 5)) (h : G.has d) (hd : d.det ^ 2 = -1) :
    d 0 1 * d 1 0 = 0 := by
  have t := trace_ex hs d h hd
  have s := trace_ex hs (c _ * d) (G.mul G.sign h) (by simpa using hd)
  rw [det_mul,det_c] at s
  simp only [det_fin_two, trace_fin_two, mul_apply, Fin.sum_univ_two] at t s
  simp [c] at s
  apply mul_left_cancel₀ (show (4: ZMod 5) ≠ 0 by decide)
  linear_combination t - s

lemma scalar (h : ¬ G.Tri) (d : M (ZMod 5)) (hm : G.has d) (hd : d.det ^ 2 = -1) :
    Scalar G := by
  obtain ⟨z,hz,b⟩ := Image.both h
  obtain ⟨y,⟨hy,e⟩,w,_⟩ := Image.to_H hz b
  by_contra hs
  have hd0 := cross hs d hm hd
  have s := cross hs (d*y) (G.mul hm hy) (by simpa [e] using hd)
  have t := cross hs (d*c _*y) (G.mul (G.mul hm G.sign) hy) (by simpa [e] using hd)
  apply mul_ne_zero (show (2 : ZMod 5) ≠ 0 by decide)
    (mul_ne_zero (G.nz hm) (mul_ne_zero w.1 w.2))
  simp only [mul_apply,Fin.sum_univ_two] at s t
  simp [c,-mul_eq_zero] at t
  rw [det_fin_two]
  linear_combination s - t - 2 * (y 0 1 * y 1 0 + y 0 0 * y 1 1) * hd0

lemma good (h : ¬ G.Tri) (det2 : ∃ d, G.has d ∧ d.det = 2) : G.Good := by
  obtain ⟨d,hm,e⟩ := det2
  obtain ⟨a,ha,u⟩ := scalar h d hm (by rw [e]; decide)
  obtain ⟨x,y,hx,hy,w⟩ := Image.of_scalar (by decide) h a ha u
  exact ⟨_,_,hx,hy,w,.inr ⟨_,ha,u⟩⟩

end Five

theorem Image.good_small {p : ℕ} [Fact p.Prime] (hp : p = 3 ∨ p = 5)
    (G : Image (ZMod p)) (det2 : ∃ d, G.has d ∧ d.det = 2) (h : G.Big) : G.Good := by
  rcases hp with rfl|rfl
  · exact Three.good_of_big G h
  · exact Five.good h.not_tri det2

variable {K Γ : Type*} [Field K] [Group Γ]

def ofRep (r : Γ →* M K) (h : ∃ g, r g = c K) : Image K where
  has x := ∃ g, r g = x
  sign := h
  mul := by
    rintro _ _ ⟨g,rfl⟩ ⟨d,rfl⟩
    exact ⟨g*d,map_mul r _ _⟩
  adj := by
    rintro _ ⟨g,rfl⟩ e
    refine ⟨g⁻¹, ?_⟩
    have := congrArg (· * r (g⁻¹)) (adjugate_mul (r g))
    rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one, e,
      one_smul, one_mul] at this
    exact this.symm
  nz := by
    rintro _ ⟨g,rfl⟩ e
    have := det_mul (r g) (r (g⁻¹))
    rw [← map_mul, mul_inv_cancel,map_one,det_one,e,zero_mul] at this
    exact one_ne_zero this

end Two

end BSD.Modular.Switch

end OAI.NumberTheory.BirchSwinnertonDyer
