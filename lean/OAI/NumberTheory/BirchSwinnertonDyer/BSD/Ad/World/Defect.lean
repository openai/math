module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Rays
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Settling
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad




open CAT Info _root_.Filter Filter Topology Set
namespace World.Sky
variable {S : World} {X Y Z : Type}
  [Finite X] [Finite Y] [Finite Z] [Nonempty X] [Nonempty Y] [Nonempty Z]

theorem dist_shift_sq (x y : S.Sky X) (t : ℝ) :
    dist x (y.shift t) ^ 2 =
      dist x y ^ 2 + 2*t*(y.len-x.len) + t^2*bits X := by
  simpa using x.dist_shift_shift_sq y 0 t

section
variable {A B C : Type}

private theorem velocity (x : S.Sky X) (f : X → A) (g : X → B) (k : X → C) (r : ℝ)
    (e : ∀ t : ℝ, 0 ≤ t →
      let o := S.beacon X 0
      MidFlat o ((S.lamp f).flow o t) ((S.lamp g).flow o t)
        (((S.lamp k).flow o (t/2)).shift (r*t/2))) :
    x.h k + -(r*x.len) ≤ x.h f + x.h g := by
  simp only [h_def]
  apply Direction.bus_triangle _ _ _ _ _ _ (fun t ht => (e t ht).flat)
  intro t ht
  dsimp only
  rw [(e t ht).eq,dist_shift_sq,dist_shift_sq,len_beacon]
  ring


private theorem mf (o : S.Sky X) (f : X → A) {t : ℝ} (ht : 0 ≤ t) :
    MidFlat o o ((S.lamp f).flow o t) ((S.lamp f).flow o (t/2)) := by
  rw [show t/2=(1/2)*t by ring]
  have half : (1/2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  exact .left (((S.lamp f).flow_radial o half ht).eq_mix half).symm

/-- Subadditivity for disjoint readings. -/
theorem h_subadd (x : S.Sky (X × Y)) (f : X → A) (g : Y → B) :
    x.h (Prod.map f g) ≤ x.h (fun z => f z.1) + x.h (fun z => g z.2) := by
  simpa only [zero_mul,neg_zero,add_zero] using
    x.velocity (fun z => f z.1) (fun z => g z.2) (Prod.map f g) 0 (by
      intro t ht
      dsimp only
      rw [← ten_beacon,flow_left,flow_right,flow_prod,zero_mul,zero_div,shift_zero]
      exact (mf _ f ht).symm.tensor (mf _ g ht) isTensor)


private theorem mf_shift (o : S.Sky X) {t : ℝ} (ht : 0 ≤ t) :
    MidFlat o o (o.shift t) (o.shift (t/2)) := by
  simpa only [lamp_id_flow _ ht,lamp_id_flow _ (show 0 ≤ t/2 by positivity)] using mf o id ht

/-- Strong subadditivity if exhausting. -/
theorem h_overlap (x : S.Sky ((X × Y) × Z)) :
    x.h Prod.snd - x.len ≤
      x.h (Prod.map Prod.fst id) + x.h (Prod.map Prod.snd id) := by
  simpa only [one_mul, sub_eq_add_neg] using
    x.velocity (Prod.map Prod.fst id) (Prod.map Prod.snd id) Prod.snd 1 (by
      intro t ht
      dsimp only
      rw [← ten_beacon,← S.ten_beacon X Y,flow_prod,flow_prod,
        flow_fst _ _ ht,flow_snd _ _ ht,flow_snd _ _ (show 0 ≤ t/2 by positivity),
        one_mul,shift_ten,shift_ten, ← shift_add, add_halves,lamp_id_flow _ ht]
      exact ((mf_shift _ ht).symm.tensor (mf_shift _ ht) isTensor).tensor (.diag ..) isTensor)

variable {V : Type} [Finite V] [Nonempty V]
open Function

theorem h_total (v : S.Sky V) (x : V → X) (y : V → Y)
    (e : Bijective fun a => (x a, y a)) :
    - v.len ≤ v.h x + v.h y := by
  have r := h_subadd (Equiv.ofBijective _ e ◂ₛ v) id id
  rw [show Prod.map id id = @id (X × Y) from rfl,h_id,len_perm,h_perm,h_perm] at r
  exact r

theorem h_disjoint (v : S.Sky V) (x : V → X) (y : V → Y) (z : V → Z)
    (e : Bijective fun a => ((x a, y a), z a)) :
    v.h (fun a => (x a, y a)) ≤ v.h x + v.h y := by
  have r := h_subadd ((Equiv.ofBijective _ e).trans (Equiv.prodAssoc ..) ◂ₛ v) id Prod.fst
  rw [h_perm,h_perm,h_perm] at r
  exact r

theorem h_overlap_of (v : S.Sky V) (x : V → X) (y : V → Y) (z : V → Z)
    (e : Bijective fun a => ((x a, y a), z a)) :
    v.h z - v.len ≤ v.h (fun a => (x a, z a)) + v.h (fun a => (y a, z a)) := by
  have r := h_overlap (Equiv.ofBijective _ e ◂ₛ v)
  rw [len_perm,h_perm,h_perm,h_perm] at r
  exact r

end


end World.Sky

theorem World.dist_lamp_control (S : World) {X Y A : Type} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    (f : X → A) (g : A → Equiv.Perm Y) :
    dist (S.lamp (fun z : X × Y => g (f z.1) z.2)) (S.lamp Prod.snd) ≤ 2 * √(shannon f) := by
  let j := fun z : X × Y => f z.1
  let k := fun z : X × Y => g (f z.1) z.2
  have aux (p q : X × Y → Y) (h : Determines (both j p) q) : given q p ≤ shannon f := by
    refine (h.given_le p).trans ((given_both_le ..).trans ?_)
    rw [given_self, add_zero, ← shannon_fst (Y:=Y) f]
    exact given_le ..
  rw [two_mul]
  refine (S.dist_lamp_le k Prod.snd).trans (add_le_add
    (Real.sqrt_le_sqrt (aux _ _ ?_)) (Real.sqrt_le_sqrt (aux _ _ ?_)))
  · intro x y h
    simp only [both,j,k, Prod.mk.injEq] at h
    exact (g (f y.1)).injective ((congrArg (fun a => g a x.2) h.1).symm.trans h.2)
  · intro x y h
    simp only [both,j, Prod.mk.injEq] at h
    simp [k,h]

namespace World.Sky

/-! ## Calculus of defects -/

variable {S : World} {X Y Z : Type}
  [Finite X] [Finite Y] [Finite Z]

section
variable [Nonempty X] [AddCommGroup Y] (x : S.Sky X) (f : X → Y) (y : S.Sky Y)

theorem defect_eq :
    x.defect f y =
      (shear f ◂ₛ (x ⊗ₛ y)).h Prod.snd - (x ⊗ₛ y).h Prod.snd := by
  rw [h_perm,h_snd,sub_neg_eq_add]; rfl

theorem defect_nonneg : 0 ≤ x.defect f y := by
  have r := h_total (x ⊗ₛ y) Prod.fst (fun z => z.2 - f z.1) (shear f).bijective
  rw [len_ten,h_fst] at r
  unfold defect
  linarith

theorem Push.defect {x : S.Sky X} {f : X → Y} {y : S.Sky Y} (h : x.Push f y) :
    x.defect f y = 0 := by
  rw [defect_eq,h,sub_self]

theorem defect_le_disp :
    x.defect f y ≤ √(bits Y) * x.disp f y := by
  rw [defect_eq,disp,dist_comm,← shannon_proj_snd X]
  exact (le_abs_self _).trans (abs_h_sub ..)

theorem defect_translate (a : Y) :
    x.defect (fun z => f z + a) y = x.defect f y := by
  unfold defect
  rw [h_congr (g:=fun z => z.2 - f z.1) _ (by simp [← sub_sub])]

@[simp] theorem defect_const (a : Y) : x.defect (fun _ => a) y = 0 := by
  unfold defect
  rw [h_congr (g:=Prod.snd) _ (by simp),h_snd,neg_add_cancel]


theorem perm_defect [Nonempty Z] (e : Z ≃ X) (z : S.Sky Z) :
    (e ◂ₛ z).defect f y = z.defect (fun a => f (e a)) y := by
  have h : (e ◂ₛ z) ⊗ₛ y = e.prodCongr (Equiv.refl _) ◂ₛ (z ⊗ₛ y) := by
    dance; intros; rfl
  unfold defect
  rw [h,h_perm]
  rfl

theorem defect_perm [AddCommGroup Z] (e : Z ≃+ Y) (z : S.Sky Z) :
    x.defect f (e ◂ₛ z) = x.defect (fun a => e.symm (f a)) z := by
  have h : x ⊗ₛ (e ◂ₛ z) = (Equiv.refl _).prodCongr (e : Z ≃ Y) ◂ₛ (x ⊗ₛ z) := by
    dance; intros; rfl
  unfold defect
  rw [h,h_perm,len_perm]
  congr 1
  apply h_congr
  intro a b
  rw [← e.symm.injective.eq_iff]
  simp

theorem defect_mix (x' : S.Sky X) (y' : S.Sky Y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (mix t x x').defect f (mix t y y') ≤
      (1-t)*x.defect f y + t*x'.defect f y' := by
  unfold defect
  rw [← mix_ten,len_mix _ ht]
  linear_combination (x ⊗ₛ y).h_mix (x' ⊗ₛ y') (fun z => z.2 - f z.1) ht

@[simp] theorem defect_shift (t : ℝ) :
    (x.shift t).defect f (y.shift t) = x.defect f y := by
  rw [defect_eq,defect_eq,← shift_ten,perm_shift,h_shift,h_shift,sub_sub_sub_cancel_right]

theorem abs_defect_sub (x' : S.Sky X) (y' : S.Sky Y) :
    |x.defect f y - x'.defect f y'| ≤ 2 * √(shannon f) * dist (x ⊗ₛ y) (x' ⊗ₛ y') := by
  let k : X × Y → Y := fun z => z.2 - f z.1
  have r : dist (S.lamp k) (S.lamp Prod.snd) ≤ 2 * √(shannon f) := by
    exact S.dist_lamp_control f (fun a => Equiv.subRight a)
  rw [defect_eq,defect_eq,h_perm,h_perm,sub_sub_sub_comm]
  exact (h_diff _ _ k Prod.snd).trans (mul_le_mul_of_nonneg_right r dist_nonneg)

@[fun_prop] theorem continuous_defect {I : Type*} [TopologicalSpace I] {p : I → S.Sky X}
    {q : I → S.Sky Y} (hp : Continuous p) (hq : Continuous q) :
    Continuous (fun i => (p i).defect f (q i)) := by
  unfold defect
  exact ((continuous_h _).comp (continuous_ten hp hq)).add (continuous_len.comp hq)

variable [AddCommGroup Z] (z : S.Sky Z)

theorem defect_prod {V : Type} [Finite V] [Nonempty V] (v : S.Sky V) (g : V → Z) :
    (x ⊗ₛ v).defect (Prod.map f g) (y ⊗ₛ z) = x.defect f y + v.defect g z := by
  unfold defect
  rw [len_ten, add_add_add_comm _ y.len]
  congr 1
  exact h_rewire_prod (Equiv.prodProdProdComm ..) (by dance; intros; rfl)
    (fun a b => by rw [Prod.ext_iff]; rfl)

theorem defect_column (g : X → Z) :
    x.defect (fun a => (f a, g a)) (y ⊗ₛ z) ≤ x.defect f y + x.defect g z := by
  unfold defect
  rw [len_ten, add_add_add_comm _ y.len]
  apply add_le_add_left
  refine le_trans (h_disjoint (x ⊗ₛ (y ⊗ₛ z)) (fun a => a.2.1 - f a.1)
    (fun a => a.2.2 - g a.1) Prod.fst ?_) (add_le_add ?_ ?_)
  · exact ((shear (fun a => (f a, g a))).trans (Equiv.prodComm ..)).bijective
  · exact le_of_eq (h_strip (Equiv.prodAssoc ..).symm z (by dance; intros; rfl) (by intros; rfl))
  · exact le_of_eq (h_strip (((Equiv.refl X).prodCongr (Equiv.prodComm ..)).trans
      (Equiv.prodAssoc ..).symm) y (by dance; intros; rfl) (by intros; rfl))

theorem defect_row {V : Type} [Finite V] [Nonempty V] (v : S.Sky V) (g : V → Y) :
    (x ⊗ₛ v).defect (fun a => f a.1 + g a.2) y ≤ x.defect f y + v.defect g y := by
  let w := x ⊗ₛ v ⊗ₛ y
  let k : (X × V) × Y → Y := fun a => a.2 - (f a.1.1 + g a.1.2)
  have h₁ : w.h (fun a => (a.1.1, k a)) = x.h id + (v ⊗ₛ y).h (fun b => b.2 - g b.1) := by
    refine h_rewire_prod (Equiv.prodAssoc ..) (by unfold w; dance; intros; rfl) ?_
    intro a b
    simp only [Prod.mk.injEq,id_eq,Equiv.prodAssoc_apply,k]
    exact and_congr_right fun he => by rw [he,add_comm (f _),add_comm (f _), ← sub_sub, ← sub_sub]; simp
  have h₂ : w.h (fun a => (a.1.2, k a)) = v.h id + (x ⊗ₛ y).h (fun b => b.2 - f b.1) := by
    refine h_rewire_prod (((Equiv.prodComm ..).prodCongr (Equiv.refl _)).trans
      (Equiv.prodAssoc ..)) (by unfold w; dance; intros; rfl) ?_
    intro a b
    simp [k, ← sub_sub]
    exact fun he => by simp [he]
  have h := h_overlap_of w (fun a => a.1.1) (fun a => a.1.2) k
    (shear (fun a : X × V => f a.1 + g a.2)).bijective
  rw [h₁,h₂,h_id,h_id] at h
  unfold defect
  unfold w k at h
  rw [len_ten,len_ten] at h
  linarith

theorem defect_comp (g : Y →+ Z) :
    x.defect (fun a => g (f a)) z ≤ x.defect f y + y.defect g z := by
  let w := x ⊗ₛ y ⊗ₛ z
  let p : (X × Y) × Z → X := fun a => a.1.1
  let r : (X × Y) × Z → Y := fun a => a.1.2 - f a.1.1
  let s : (X × Y) × Z → Z := fun a => a.2 - g a.1.2
  let k : (X × Y) × Z → Z := fun a => a.2 - g (f a.1.1)
  have perm : Function.Bijective (fun a => ((p a,r a), k a)) :=
    (((shear f).prodCongr (Equiv.refl Z)).trans
      (shear fun a : X × Y => g (f a.1))).bijective
  have perm₂ : Function.Bijective (fun a => ((r a,s a), p a)) :=
    ((((shear (fun a : X × Y => g a.2)).trans ((shear f).prodCongr (Equiv.refl Z))).trans
       (Equiv.prodAssoc ..)).trans (Equiv.prodComm ..)).bijective
  have jk : w.h (fun a => (r a,k a)) = w.h (fun a => (r a,s a)) := by
    have eq a : k a = s a + g (r a) := by simp [k,s,r]
    exact h_congr _ (fun a b => by simp [eq]; intro h; simp [h])
  let e := ((Equiv.prodAssoc X Y Z).trans ((Equiv.refl _).prodCongr
    (Equiv.prodComm ..))).trans (Equiv.prodAssoc ..).symm
  have ew : e ◂ₛ w = x ⊗ₛ z ⊗ₛ y := by unfold w; dance; intros; rfl
  have hp : w.h (fun a => (p a, k a)) = (x ⊗ₛ z).h id := by
    refine h_strip e y ew ?_
    intro a b
    simp [p,k,e]; intro h; simp [h]
  have hk : w.h k = (x ⊗ₛ z).h (fun a => a.2 - g (f a.1)) :=
    h_strip e y ew (by intros; rfl)
  have hr : w.h r = (x ⊗ₛ y).h (fun a => a.2 - f a.1) := h_left (x ⊗ₛ y) z (fun a => a.2 - f a.1)
  have hs : w.h s = (y ⊗ₛ z).h (fun a => a.2 - g a.1) :=
    h_strip ((Equiv.prodAssoc ..).trans (Equiv.prodComm ..)) x
      (by unfold w; dance; intros; rfl) (by intros; rfl)
  have a := h_overlap_of w p r k perm
  have b := h_disjoint w r s p perm₂
  rw [hp,jk,hk,h_id,len_ten x z, show w.len = x.len + y.len + z.len by simp [w]] at a
  rw [hr,hs] at b
  unfold defect
  linear_combination a + b

/-- The sum of two maps; joining the two outputs pays for self-interactions. -/
theorem defect_add (g : X → Y) :
    x.defect (fun a => f a + g a) y ≤
      x.defect f y + x.defect g y + (y.gap y + y.gap y) := by
  let q : X → Y × Y := fun a => (f a,g a)
  let r : Y × Y →+ Y := (AddMonoidHom.fst ..)+(AddMonoidHom.snd ..)
  have h₁ : x.defect q (y ⊗ₛ y) ≤ x.defect f y + x.defect g y :=
    x.defect_column f y y g
  have h₂ : (y ⊗ₛ y).defect r y ≤ y.gap y + y.gap y :=
    y.defect_row id y y id
  change x.defect (fun a => r (q a)) y ≤ _
  exact (x.defect_comp q (y ⊗ₛ y) y r).trans (add_le_add h₁ h₂)

end

/-! ## Like groups -/

variable [AddCommGroup X] (x y z : S.Sky X)

theorem gap_nonneg : 0 ≤ x.gap y := defect_nonneg ..

theorem gap_triangle : x.gap z ≤ x.gap y + y.gap z := by
  rw [add_comm]
  exact defect_comp z id y x (.id X)

theorem h_diff_eq :
    (x ⊗ₛ y).h (fun a => a.1 - a.2) = x.gap y - x.len := by
  rw [gap, defect, add_sub_cancel_right]
  exact h_rewire _ (x.ten_swap y) (by intros; rfl)

theorem gap_sub : x.gap y - y.gap x = x.len - y.len := by
  have h : x.gap y - x.len = y.gap x - y.len := by
    rw [← h_diff_eq, gap,defect,add_sub_cancel_right]
    refine h_congr _ ?_
    intro a b
    rw [← neg_inj]
    simp
  linarith

theorem len_sub_le_gap : x.len - y.len ≤ x.gap y := by
  rw [← gap_sub]
  exact sub_le_self _ (gap_nonneg ..)

@[simp] theorem gap_shift (t : ℝ) : (x.shift t).gap (y.shift t) = x.gap y :=
  defect_shift ..

variable [AddCommGroup Y]

theorem gap_perm (e : X ≃+ Y) : ((e : X ≃ Y) ◂ₛ x).gap (e ◂ₛ y) = x.gap y := by
  rw [gap,gap,defect_perm,perm_defect]
  simp
  rfl

theorem gap_ten (p q : S.Sky Y) :
    (x ⊗ₛ p).gap (y ⊗ₛ q) = x.gap y + p.gap q :=
  defect_prod y id x p q id

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
