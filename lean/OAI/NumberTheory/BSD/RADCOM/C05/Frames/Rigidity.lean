module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Defs

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.BSD.RADCOM.Gauss

universe u v w

/-! ## Quadratics via lines -/

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def IsQuad (f : E → ℝ) : Prop :=
  ∀ x y (t : ℝ), f (x + t • y) =
    f x + t^2 * f y + t * (f (x+y) - f x - f y)

namespace IsQuad

variable {f g : E → ℝ}

theorem add (hf : IsQuad f) (hg : IsQuad g) : IsQuad (fun x => f x + g x) := by
  intro x y t; beta_reduce; rw [hf, hg]; ring

theorem sub (hf : IsQuad f) (hg : IsQuad g) : IsQuad (fun x => f x - g x) := by
  intro x y t; beta_reduce; rw [hf, hg]; ring

theorem mul (hf : IsQuad f) (c : ℝ) : IsQuad (fun x => c * f x) := by
  intro x y t; beta_reduce; rw [hf]; ring

theorem mul' (hf : IsQuad f) (c : ℝ) : IsQuad (fun x => f x * c) := by
  intro x y t; beta_reduce; rw [hf]; ring

theorem comp {F : Type*} [AddCommGroup F] [Module ℝ F]
    (hf : IsQuad f) (l : F →ₗ[ℝ] E) :
    IsQuad (fun x => f (l x)) := by
  intro x y t; beta_reduce; rw [map_add, map_smul, map_add, hf]

theorem zero (hf : IsQuad f) : f 0 = 0 := by
  have h := hf 0 0 2
  simp only [smul_zero, add_zero] at h
  linarith

theorem scale (hf : IsQuad f) (t : ℝ) (x) : f (t • x) = t^2 * f x := by
  simpa [hf.zero] using hf 0 x t

theorem para (hf : IsQuad f) (x y) :
    f (x+y) + f (x-y) = 2 * (f x + f y) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ y, hf]
  ring

theorem translate (hf : IsQuad f) (hn : ∀ x, 0 ≤ f x)
    (x : E) {d} (hd : f d = 0) :
    f (x+d) = f x := by
  by_contra h
  have h0 := sub_ne_zero.mpr h
  have hb := hn (x + ((-1-f x)/(f (x+d)-f x)) • d)
  rw [hf, hd, sub_zero, div_mul_cancel₀ _ h0] at hb
  linarith

theorem of (q : QuadraticMap ℝ E ℝ) : IsQuad (fun x => q x) := by
  intro x y t
  beta_reduce
  rw [QuadraticMap.map_add q, QuadraticMap.map_smul]
  change _ + q.polarBilin x (t • y) = _
  rw [map_smul, smul_eq_mul, smul_eq_mul, ← sq]
  rfl

theorem post {V : Type*} [AddCommGroup V] [Module ℝ V]
    (l : V →ₗ[ℝ] ℝ) (q : QuadraticMap ℝ E V) : IsQuad (fun x => l (q x)) :=
  of (l.compQuadraticMap q)

theorem limit {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → E → ℝ}
    (hq : ∀ i, IsQuad (F i)) (hl : ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x))) :
    IsQuad f := by
  intro x y t
  apply tendsto_nhds_unique (hl _)
  simp_rw [fun i => hq i x y t]
  exact ((hl x).add ((hl y).const_mul _)).add ((((hl _).sub (hl x)).sub (hl y)).const_mul _)

end IsQuad
end

/-! ## The split quadratic J -/

variable {m : ℕ} {s t : Param m}

section

variable (s t z : Param m)

theorem J_symm : J s t = J t s := by simp [J, dotProduct_comm]

theorem J_add : J (s+t) z = J s z + J t z := by
  simp only [J, Prod.fst_add, Prod.snd_add, add_dotProduct]
  ring

theorem J_sub : J (s-t) z = J s z - J t z := by
  simp only [J, Prod.fst_sub, Prod.snd_sub, sub_dotProduct]
  ring

theorem J_smul (a : ℝ) : J (a • s) t = a * J s t := by
  simp [J, smul_dotProduct, mul_sub]

theorem J_add' : J s (t+z) = J s t + J s z := by
  rw [J_symm, J_add, J_symm t, J_symm z]

theorem J_sub' : J s (t-z) = J s t - J s z := by
  rw [J_symm, J_sub, J_symm t, J_symm z]

theorem J_smul' (a : ℝ) : J s (a • t) = a * J s t := by
  rw [J_symm, J_smul, J_symm t]

theorem J_quad : IsQuad (fun x : Param m => J x x) := by
  intro x y c
  simp only [J_add, J_add', J_smul, J_smul']
  ring

theorem J_quad_left : IsQuad (fun x => J x t ^ 2) := by
  intro x y c; simp only [J_add, J_smul]; ring

theorem J_quad_right : IsQuad (fun y => J s y ^ 2) := by
  intro x y c; simp only [J_add', J_smul']; ring

end

def Orth (s t : Param m) := s.1 ⬝ᵥ t.1 = 0 ∧ s.2 ⬝ᵥ t.2 = 0

theorem Orth.symm (h : Orth s t) : Orth t s :=
  ⟨(dotProduct_comm ..).trans h.1, (dotProduct_comm ..).trans h.2⟩

theorem Orth.zero (h : Orth s t) : J s t = 0 := sub_eq_zero.mpr (h.1.trans h.2.symm)

theorem J_span (ht : J t t = 0) (hs : J s t = 0) :
    ∃ c : ℝ, Orth (s - c • t) t := by
  have ht' := sub_eq_zero.mp ht
  have hs' := sub_eq_zero.mp hs
  by_cases h : t.1 ⬝ᵥ t.1 = 0
  · exact ⟨0, by simp [Orth, dotProduct_self_eq_zero.mp h,
      dotProduct_self_eq_zero.mp (ht'.symm.trans h)]⟩
  refine ⟨(s.1 ⬝ᵥ t.1)/(t.1 ⬝ᵥ t.1), ?_⟩
  simp [Orth, sub_dotProduct, smul_dotProduct, ← ht', ← hs', div_mul_cancel₀ _ h]

/-! ## Rigidity -/

structure Rigid (H : Param m → Param m → ℝ) : Prop where
  left (t : Param m) : IsQuad (fun s => H s t)
  right (s : Param m) : IsQuad (H s)
  nn (s : Param m) {t : Param m} : J t t = 0 → 0 ≤ H s t
  diag {t : Param m} : J t t = 0 → H t t = 0
  orth {s t : Param m} : J t t = 0 → Orth s t → H s t = 0

namespace Rigid

variable {H : Param m → Param m → ℝ} (h : Rigid H)
include h

theorem vanishes (ht : J t t = 0) (hs : J s t = 0) : H s t = 0 := by
  obtain ⟨c,hc⟩ := J_span ht hs
  have hscale : H (c • t) t = 0 := by
    simpa [h.diag ht] using (h.left t).scale c t
  simpa [h.orth ht hc] using
    (h.left t).translate (fun x => h.nn x ht) (s - c • t) hscale

theorem invariant (ht : J t t = 0) {s'} (he : J s t = J s' t) :
    H s t = H s' t := by
  simpa using (h.left t).translate (fun x => h.nn x ht) s'
    (h.vanishes (s := s-s') ht (by rw [J_sub, he, sub_self]))

theorem scaled (ht : J t t = 0) {p} {c : ℝ} (he : J s t = c * J p t) :
    H s t = c^2 * H p t := by
  rw [← J_smul] at he
  exact (h.invariant ht he).trans ((h.left t).scale c p)

theorem transfer (ht : J t t = 0) {p r} (hr : J r r = 0) (hpr : J p r = 2)
    (hs : J s r = 0) (htr : J t r = 0) (hp : J p t = 0) :
    H s t = H p r / 4 * J s t ^ 2 := by
  have plus : H s (t+r) = (J s t / 2)^2 * H p (t+r) := by
    apply h.scaled
    · simp [J_add, J_add', hr, ht, htr, J_symm r t]
    · rw [J_add', J_add', hs, hp, hpr]; ring
  have minus : H s (t-r) = (-(J s t / 2))^2 * H p (t-r) := by
    apply h.scaled
    · simp [J_sub, J_sub', hr, ht, htr, J_symm r t]
    · rw [J_sub', J_sub', hs, hp, hpr]; ring
  have he := (h.right s).para t r
  rw [plus, minus, neg_sq, ← mul_add, (h.right p).para, h.vanishes ht hp,
    h.vanishes hr hs] at he
  linear_combination -he/2

end Rigid

structure Spare (p r e : Param m) : Prop where
  null_p : J p p = 0
  null_r : J r r = 0
  cross : J p r = 2
  midpoint : e = (2⁻¹ : ℝ) • (p+r)

namespace Spare

variable {p r e : Param m}

theorem unit (h : Spare p r e) : J e e = 1 := by
  rw [h.midpoint]
  simp only [J_smul, J_smul', J_add, J_add', h.null_p, h.null_r, J_symm r p, h.cross]
  norm_num

theorem split (h : Spare p r e) {f : Param m → ℝ} (hq : IsQuad f)
    (hf : ∀ x, J x x = 0 → f x = 0)
    (hp : J s p = 0) (hr : J s r = 0) :
    f s = f e * J s s := by
  let d := p + (-J s s / 4) • r
  have hd : J d d = -J s s := by
    simp only [d, J_add, J_add', J_smul, J_smul', h.null_p, h.null_r, J_symm r p, h.cross]
    ring
  have hsd : J s d = 0 := by simp [d, J_add', J_smul', hp, hr]
  have hpara := hq.para s d
  rw [hf (s+d) (by simp [J_add, J_add', hd, J_symm d s, hsd]),
      hf (s-d) (by simp [J_sub, J_sub', hd, J_symm d s, hsd])] at hpara
  unfold d at hpara
  rw [hq p r, hf p h.null_p, hf r h.null_r] at hpara
  rw [h.midpoint, hq.scale]
  linear_combination -hpara/2

theorem transfer (h : Spare p r e) {H : Param m → Param m → ℝ} (hH : Rigid H) {c : ℝ}
    (hn : ∀ x y, J x x = 0 ∨ J y y = 0 → H x y = c * J x y ^ 2)
    (hp : J s p = 0) (hr : J s r = 0) (hp' : J t p = 0) (hr' : J t r = 0) :
    H s t = c * J s t ^ 2 + (H e e - c) * J s s * J t t := by
  have ht := h.split ((hH.right s).sub ((J_quad_right s).mul c))
    (fun y hy => sub_eq_zero.mpr (hn s y (.inr hy))) hp' hr'
  have hs := h.split ((hH.left e).sub ((J_quad_left e).mul c))
    (fun x hx => sub_eq_zero.mpr (hn x e (.inl hx))) hp hr
  beta_reduce at hs ht
  rw [hs, h.unit, one_pow, mul_one] at ht
  exact sub_eq_iff_eq_add'.mp ht

end Spare

end OAI.NumberTheory.BSD.RADCOM.Frames
