module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Net

/-!
# Leading coefficient at the tip of a spear
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist
open scoped Topology

open MvPolynomial

variable {μ : Type} {f g : Poly μ} {y : μ}

lemma width_X_here (y : μ) : width (X y) y = 1 := by
  classical
  rw [width_X,ite_eq_left rfl]

lemma degreeOf_cast (f : Poly μ) (y : μ) : (f.degreeOf y : ℝ) = width f y := rfl

lemma width_eq_of_close (h : width (f-g) y < width f y) : width g y = width f y := by
  have lo := width_add_le (f-g) g y
  rw [sub_add_cancel] at lo
  refine le_antisymm ?_ ((le_max_iff.mp lo).resolve_left (not_le.mpr h))
  have hi := width_sub f (f-g) y
  rw [sub_sub_cancel] at hi
  exact hi.trans (sup_le le_rfl h.le)

lemma ne_of_width_pos (h : 0 < width f y) : f ≠ 0 := by
  rintro rfl
  rw [width_zero,Pi.zero_apply] at h
  exact lt_irrefl _ h

structure Crown (y : μ) (f L : Poly μ) : Prop where
  pos : 0 < width f y
  free : width L y = 0
  top : width (f - X y ^ f.degreeOf y * L) y < width f y
  box : width L ≤ width f

lemma Crown.ne {L : Poly μ} (h : Crown y f L) : L ≠ 0 := by
  rintro rfl; simpa using h.top

variable [Fintype μ]

lemma crown (hf : 0 < width f y) : ∃ L, Crown y f L := by
  induction d : f.degreeOf y using Nat.strong_induction_on generalizing f with
  | h n ih =>
    let p := patch 0 {y} f
    have py : width p y = 0 := patch_free _ _ (by simp)
    obtain ⟨g,hg⟩ : X y ∣ f - p := by
      simpa [p,patch_one,bar] using dvd_sub_plug y 0 f
    have wy : width (X y * g) y = width f y :=
      width_eq_of_close (by rwa [← hg,sub_sub_cancel,py])
    have nz := ne_of_width_pos (wy.symm ▸ hf : 0 < width (X y * g) y)
    rw [width_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),width_X_here] at wy
    have deg : f.degreeOf y = 1 + g.degreeOf y := by
      rw [← degreeOf_cast,← degreeOf_cast] at wy
      exact_mod_cast wy.symm
    have box : width g ≤ width f := fun i => by
      refine (width_dvd nz (dvd_mul_left ..) i).trans ?_
      rw [← hg]
      exact (width_sub f p i).trans (sup_le le_rfl (patch_width ..))
    rcases (show 0 ≤ width g y from width_nonneg _ _).eq_or_lt with e | e
    · refine ⟨g,hf,e.symm,?_,box⟩
      have d0 : g.degreeOf y = 0 := by unfold width at e; exact_mod_cast e.symm
      rwa [deg,d0,add_zero,pow_one,← hg,sub_sub_cancel,py]
    obtain ⟨L,hL⟩ := ih _ (show g.degreeOf y < n by omega) e rfl
    refine ⟨L,hf,hL.free,?_,hL.box.trans box⟩
    rw [deg,pow_add,pow_one,show f-X y*X y^g.degreeOf y*L =
      p + X y*(g-X y^g.degreeOf y*L) by rw [mul_sub,← hg]; ring]
    refine (width_add_le _ _ y).trans_lt (max_lt (py.trans_lt hf) ?_)
    refine (width_mul_le _ _ y).trans_lt ?_
    rw [Pi.add_apply,width_X_here,← wy]
    exact add_lt_add_right hL.top _

lemma Crown.patch_width {L : Poly μ} (h : Crown y f L) {x : μ → K} (hx : eval x L ≠ 0) :
    width (patch x (sides y) f) y = width f y := by
  classical
  let p := patch x (sides y)
  let T := X y ^ f.degreeOf y * L
  have nz : p L ≠ 0 := by
    intro e
    exact hx (by rw [← eval_patch x (sides y) L]; change eval x (p L) = 0; rw [e,map_zero])
  have free : width (p L) y = 0 :=
    le_antisymm ((Turn.patch_width ..).trans h.free.le) (width_nonneg _ _)
  have wy : width (p T) y = width f y := by
    have xy : p (X y) = X y := by simp [p,patch_X,sides_mem]
    dsimp [T]
    rw [map_mul,map_pow,xy,width_mul (pow_ne_zero _ (X_ne_zero _)) nz,
      width_pow,width_X_here,degreeOf_cast,mul_one,free,add_zero]
  suffices width (p T-p f) y < width (p T) y from (width_eq_of_close this).trans wy
  rw [wy,← neg_sub (p f),width_neg,← map_sub]
  exact (Turn.patch_width ..).trans_lt h.top

lemma Crown.puncture {L : Poly μ} (h : Crown y f L) {x : μ → K} (hx : eval x L ≠ 0) :
    ∃ z, (∀ i, i ≠ y → z i = x i) ∧ Puncture z y f := by
  classical
  let p := patch x (sides y)
  have pos : 0 < width (p f) y := h.pos.trans_eq (h.patch_width hx).symm
  let u : Poly μ →ₐ[K] Polynomial K :=
    aeval (fun i => if i = y then Polynomial.X else Polynomial.C (x i))
  have pu : (Polynomial.aeval (X y : Poly μ)).comp u = p := by
    ext i : 1
    by_cases hi : i = y <;> simp [u,p,patch_X,sides_mem,hi]
  have deg : (u f).degree ≠ 0 := by
    intro e
    rw [← pu,AlgHom.comp_apply,Polynomial.eq_C_of_degree_le_zero e.le,Polynomial.aeval_C] at pos
    exact (show ¬ 0 < width (C ((u f).coeff 0)) y by simp [width_C]) pos
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_aeval_eq_zero K _ deg
  let z := Function.update x y b
  refine ⟨z,fun i hi => Function.update_of_ne hi _ _,?_,?_⟩
  · have : aeval z = (Polynomial.aeval b).comp u := by
      ext i : 1
      by_cases hi : i = y <;> simp [u,z,hi]
    rw [← aeval_eq_eval,this]
    exact hb
  · have : patch z (sides y) = p := by
      ext i : 1
      by_cases hi : i = y <;> simp [p,patch_X,sides_mem,z,hi]
    rw [this]; exact ne_of_width_pos pos

omit [Fintype μ] in
lemma Crown.cancel {L M : Poly μ} (hf : Crown y f L) (hg : Crown y g M)
    (he : width g y = width f y) : width (M*f-L*g) y < width f y := by
  have d : g.degreeOf y = f.degreeOf y := by unfold width at he; exact_mod_cast he
  rw [show M*f-L*g = M*(f-X y ^ f.degreeOf y*L)-L*(g-X y ^ g.degreeOf y*M) by rw [d]; ring]
  refine (width_sub _ _ y).trans_lt (max_lt ?_ ?_)
  · refine (width_mul_le _ _ y).trans_lt ?_
    rw [Pi.add_apply,hg.free,zero_add]; exact hf.top
  · refine (width_mul_le _ _ y).trans_lt ?_
    rw [Pi.add_apply,hf.free,zero_add]; exact hg.top.trans_eq he

def Remainder (y : μ) (f g r : Poly μ) : Prop :=
  ∃ a b, r = a*f-b*g ∧ a ≠ 0 ∧ width a y = 0

omit [Fintype μ] in
lemma Remainder.trans {r r' : Poly μ} (h : Remainder y f g r) (h' : Remainder y r g r') :
    Remainder y f g r' := by
  obtain ⟨a,b,e,n,w⟩ := h
  obtain ⟨a',b',e',n',w'⟩ := h'
  refine ⟨a'*a,a'*b+b',by rw [e',e]; ring,mul_ne_zero n' n,?_⟩
  rw [width_mul n' n,w,w',add_zero]

lemma pseudo_step (hg : 0 < width g y) (h : width g y ≤ width f y) :
    ∃ r, Remainder y f g r ∧ width r y < width f y ∧
      ∀ i, width r i ≤ width f i + width g i := by
  classical
  let k := f.degreeOf y - g.degreeOf y
  let t := X y ^ k * g
  have wt (i) : width t i = k * width (X y) i + width g i := by
    rw [show t = X y^k*g from rfl,
      width_mul (pow_ne_zero k (X_ne_zero _)) (ne_of_width_pos hg),width_pow]
  have he : width t y = width f y := by
    have hd : g.degreeOf y ≤ f.degreeOf y := by unfold width at h; exact_mod_cast h
    rw [wt,width_X_here,mul_one,show k = f.degreeOf y - g.degreeOf y from rfl,Nat.cast_sub hd,
      degreeOf_cast,degreeOf_cast,sub_add_cancel]
  obtain ⟨L,hL⟩ := crown (hg.trans_le h)
  obtain ⟨M,hM⟩ := crown ((hg.trans_le h).trans_eq he.symm)
  have low := hL.cancel hM he
  refine ⟨M*f-L*t,⟨M,L*X y^k,by dsimp [t]; rw [mul_assoc],hM.ne,hM.free⟩,low,fun i => ?_⟩
  by_cases hi : i = y
  · subst i; exact low.le.trans (le_add_of_nonneg_right hg.le)
  have ti : width t i = width g i := by rw [wt,width_X,ite_eq_right hi,mul_zero,zero_add]
  refine (width_sub _ _ i).trans (sup_le ((width_mul_le _ _ i).trans ?_)
    ((width_mul_le _ _ i).trans (add_le_add (hL.box i) ti.le)))
  rw [Pi.add_apply,add_comm]
  exact add_le_add le_rfl ((hM.box i).trans ti.le)

/-- Pseudo-division in `y`, tracking coordinate degrees of the remainder. -/
lemma pseudo (f : Poly μ) (hg : 0 < width g y) :
    ∃ r, Remainder y f g r ∧ width r y < width g y ∧
      ∀ i, width r i ≤ width f i + width f y * width g i := by
  induction d : f.degreeOf y using Nat.strong_induction_on generalizing f with
  | h n ih =>
    rcases lt_or_ge (width f y) (width g y) with h|h
    · exact ⟨f,⟨1,0,by simp,one_ne_zero,by simp [width_one]⟩,h,
        fun i => le_add_of_nonneg_right (mul_nonneg (width_nonneg _ _) (width_nonneg _ _))⟩
    obtain ⟨r,hr,lt,box⟩ := pseudo_step hg h
    unfold width at lt
    have dlt : r.degreeOf y < f.degreeOf y := by exact_mod_cast lt
    have l : width r y + 1 ≤ width f y := by unfold width; exact_mod_cast dlt
    obtain ⟨r',hr',lt',box'⟩ := ih _ (dlt.trans_eq d) r rfl
    refine ⟨r',hr.trans hr',lt',fun i => (box' i).trans ?_⟩
    linarith [box i, mul_le_mul_of_nonneg_right l (width_nonneg g i)]

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
