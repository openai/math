module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ExtractFrame

/-! Tensor product of realizations. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open CategoryTheory Plate
open scoped TensorProduct

variable {X Y : Land} {A A' B B' : Box X} {x : X.Pt} {p : Nat.Primes}
variable {K : Type} [Field K] [Countable K]

theorem primary_pt (A : Box (spec K)) {y} (h : primary p (A.stalk y).H) :
    Primary p A := by
  intro z
  obtain ⟨s,rfl⟩ := Pin.pt_surj y
  obtain ⟨t,rfl⟩ := Pin.pt_surj z
  exact h.of_surjective ((A.fly (s.jet t 1)).qi_of_bijective (bijective_fly_pin ..)).2

abbrev Slot (p : Nat.Primes) (x : X.Pt) (A B : Box X) :=
  V p x A →ₗ[ℚ_[p]] V p x B →ₗ[ℚ_[p]] V p x (A ⊙[p] B)

def obey (m : Slot p x A B) : Prop :=
  ∀ f : U p X ⟶ A, ∀ z,
    m (enter x f) (vm p x (leftUnitor p B) z) = vm p x (f ▷[p] B) z

namespace GeometricPair

variable [IsAlgClosed K] {y : (spec K).Pt} {A B : Box (spec K)}

private theorem eval (f : U p _ ⟶ A) (g : A ⟶ U p _) (z) :
    vm p y (g ▷[p] B) (vm p y (f ▷[p] B) z) = see y g (enter y f) • z := by
  obtain ⟨r,hr⟩ := ac_scale (f ≫ g)
  rw [← vm_comp_apply,← whiskerRight_comp,see_enter,hr,enter_scale,map_smul,
    vunitEquiv_vunit,smul_eq_mul,mul_one,scale_whiskerRight,vm_scale]

end GeometricPair

theorem whisk_frame {I : Type} [Fintype I] {u : I → (U p X ⟶ A)} {v : I → (A ⟶ U p X)} {n : ℕ}
    (s : ∑ i, v i ≫ u i = p.val ^ n • 𝟙 A) (z) :
    ∑ i, vm p x (u i ▷[p] B) (vm p x (v i ▷[p] B) z) = p.val ^ n • z := by
  simp_rw [← vm_comp_apply,← whiskerRight_comp]
  rw [← LinearMap.sum_apply, ← map_sum, ← map_sum,s,map_nsmul,map_nsmul,
    whiskerRight_id,vm_id]
  rfl

namespace GeometricPair

variable [IsAlgClosed K] {y : (spec K).Pt} {A B : Box (spec K)}

theorem exists_slot (ha : HasFrame p A) (hb : Primary p B) :
    ∃ m : Slot p y A B, obey m := by
  obtain ⟨I,i,u,v,n,s⟩ := ha
  have := isIso_leftUnitor hb
  refine ⟨((p.val ^ n : ℕ) : ℚ_[p])⁻¹ • ∑ i, (see y (v i)).smulRight
    (vm p y (u i ▷[p] B) ∘ₗ vm p y (inv (leftUnitor p B))), ?_⟩
  intro f z
  simp only [LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.smulRight_apply,
    LinearMap.comp_apply,vm_inv_apply]
  rw [inv_smul_eq_iff₀ (denom_frame n),Nat.cast_smul_eq_nsmul,← whisk_frame s]
  exact Finset.sum_congr rfl fun i _ => by rw [eval,map_smul]

open Function

theorem bijective (ha : HasFrame p A) (hb : Primary p B)
    (m : Slot p y A B) (hm : obey m) :
    Bijective (TensorProduct.lift m) := by
  obtain ⟨I,i,u,v,n,s⟩ := id ha
  let g (j) :=
    TensorProduct.mk ℚ_[p] (V p y A) (V p y B) (enter y (u j)) ∘ₗ
      vm p y (leftUnitor p B) ∘ₗ vm p y (v j ▷[p] B)
  let e := ((p.val ^ n : ℕ) : ℚ_[p])⁻¹ • ∑ i, g i
  unfold obey at hm
  have l (z) : TensorProduct.lift m (e z) = z := by
    simp only [e,g,LinearMap.smul_apply,LinearMap.sum_apply, LinearMap.comp_apply,
      TensorProduct.mk_apply, map_smul,map_sum,TensorProduct.lift.tmul,hm,whisk_frame s]
    rw [inv_smul_eq_iff₀ (denom_frame n),Nat.cast_smul_eq_nsmul]
  have r (f : U p _ ⟶ A) (z) :
      e (vm p y (f ▷[p] B) z) = enter y f ⊗ₜ vm p y (leftUnitor p B) z := by
    simp only [e,g,LinearMap.smul_apply,LinearMap.sum_apply, LinearMap.comp_apply,
      TensorProduct.mk_apply,eval,map_smul,TensorProduct.smul_tmul',← TensorProduct.sum_tmul,
      frame_formula _ s]
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p],inv_smul_smul₀ (denom_frame n)]
  have := isIso_leftUnitor hb
  refine bijective_iff_has_inverse.mpr ⟨_,?_,l⟩
  intro z
  induction z using _root_.TensorProduct.inductionOn with
  | add z w hz hw => rw [map_add,map_add,hz,hw]
  | tmul a b =>
    obtain ⟨c,f,rfl⟩ := ha.enter y a
    obtain ⟨z,rfl⟩ := (vm_bijective p y (leftUnitor p B)).2 b
    rw [← TensorProduct.smul_tmul',map_smul,map_smul,TensorProduct.lift.tmul,hm,r]

end GeometricPair

/-- Tensor pairing on the stalk realization. Its defining property
(`vpair_obey`) and isomorphism hold with left stalk cofinite,
right stalk primary. -/
def vpair (p : Nat.Primes) (x : X.Pt) (A B : Box X) : Slot p x A B :=
  Classical.epsilon (obey (p := p) (x := center x.color)
    (A := pull x.asArrow A) (B := pull x.asArrow B))

theorem vpair_pull (p : Nat.Primes) (s : Y ⟶ X) (y : Y.Pt) (A B : Box X) :
    vpair p y (pull s A) (pull s B) = vpair p (s y) A B := rfl

theorem frame_pt (ha : Cofin p (A.stalk x).H) : HasFrame p (pull x.asArrow A) :=
  exists_frame (center x.color) _ ha

theorem primary_point (ha : primary p (A.stalk x).H) : Primary p (pull x.asArrow A) :=
  primary_pt _ (y:=center x.color) ha

theorem vm_here (p : Nat.Primes) (x : X.Pt) (f : A ⟶ B) :
    vm p x f = vm p (center x.color) (pb x.asArrow f) :=
  (vm_pb p x.asArrow (center x.color) f).symm

theorem vm_leftUnitor_bijective (hb : primary p (B.stalk x).H) :
    Function.Bijective (vm p x (leftUnitor p B)) := by
  rw [vm_here,pb_leftUnitor]
  have := isIso_leftUnitor (primary_point hb)
  exact vm_bijective p (center x.color) (leftUnitor p (pull x.asArrow B))

variable (ha : Cofin p (A.stalk x).H) (hb : primary p (B.stalk x).H)
include ha hb

private theorem obey_center :
    obey (vpair p (center x.color) (pull x.asArrow A) (pull x.asArrow B)) :=
  Classical.epsilon_spec (GeometricPair.exists_slot (y:=center x.color) (frame_pt ha) (primary_point hb))

theorem vpair_bijective :
    Function.Bijective (TensorProduct.lift (vpair p x A B)) :=
  GeometricPair.bijective (y := center x.color) (frame_pt ha) (primary_point hb)
    (vpair p (center x.color) (pull x.asArrow A) (pull x.asArrow B)) (obey_center ha hb)

theorem vpair_obey : obey (vpair p x A B) := by
  intro f z
  rw [vm_here,vm_here p x (f ▷[p] B),pb_leftUnitor,pb_whiskerRight]
  exact (enter_pb x.asArrow (center x.color) f) ▸ obey_center ha hb (pb x.asArrow f) z

theorem vpair_enter (f : U p X ⟶ A) (g : U p X ⟶ B) :
    vpair p x A B (enter x f) (enter x g) =
      enter x (inv (leftUnitor p _) ≫ tensorHom p f g) := by
  rw [tensorHom,← Category.assoc,enter_comp,← vpair_obey ha hb,←enter_comp,
    Category.assoc,leftUnitor_natural,IsIso.inv_hom_id_assoc]

private theorem deg_aux (e : HasFrame p A) {i j a b}
    (da : (V p x A).Deg i a) (db : (V p x B).Deg j b) :
    (V p x (A ⊙[p] B)).Deg (i+j) (vpair p x A B a b) := by
  obtain ⟨c,f,df,rfl⟩ := e.enter_deg x da
  have h := vm_leftUnitor_bijective hb
  obtain ⟨z,rfl⟩ := h.2 b
  have dz : DG.Deg _ j z := h.1 (((deg_leftUnitor.vm_graded p x).part j z).symm.trans db)
  rw [map_smul,LinearMap.smul_apply,vpair_obey ha hb,add_comm]
  exact ((df.whiskerRight p B).vm p x dz).smul _

private theorem left_aux (ha' : Cofin p (A'.stalk x).H)
    (e : HasFrame p A) (g : A ⟶ A') (a b) :
    vm p x (g ▷[p] B) (vpair p x A B a b) = vpair p x A' B (vm p x g a) b := by
  obtain ⟨c,f,rfl⟩ := e.enter x a
  obtain ⟨z,rfl⟩ := (vm_leftUnitor_bijective hb).2 b
  simp only [map_smul,LinearMap.smul_apply]
  rw [vpair_obey ha hb, ← vm_comp_apply, ← whiskerRight_comp,← vpair_obey ha' hb,enter_comp]

omit ha hb in
theorem enter_par (f : U p X ⟶ A) (i) :
    enter x (par i f) = (V p x A).par i (enter x f) := by
  induction f using hom_induction with
  | add => simp [*]
  | deg _ _ df => rw [df.par,map_tw,(df.enter x).par]

private theorem right_aux (hb' : primary p (B'.stalk x).H)
    (e : HasFrame p A) {g : B ⟶ B'} {i} (dg : Deg i g) (a b) :
    vm p x (A ◁[p] g) (vpair p x A B a b) =
      vpair p x A B' ((V p x A).par i a) (vm p x g b) := by
  obtain ⟨c,f,rfl⟩ := e.enter x a
  obtain ⟨z,rfl⟩ := (vm_leftUnitor_bijective hb).2 b
  simp only [map_smul, LinearMap.smul_apply,DG.par_smul]
  rw [vpair_obey ha hb, ← vm_comp_apply,exchange_par_right _ dg,
    vm_comp_apply, ← vpair_obey ha hb',← vm_comp_apply,leftUnitor_natural,vm_comp_apply,enter_par]

theorem vpair_deg {i j a b}
    (da : (V p x A).Deg i a) (db : (V p x B).Deg j b) :
    (V p x (A ⊙[p] B)).Deg (i+j) (vpair p x A B a b) :=
  deg_aux (x := center x.color) (B := pull x.asArrow B) ha hb (frame_pt ha) da db

theorem vpair_left (ha' : Cofin p (A'.stalk x).H) (f : A ⟶ A') (a b) :
    vm p x (f ▷[p] B) (vpair p x A B a b) = vpair p x A' B (vm p x f a) b := by
  rw [vm_here,pb_whiskerRight,vm_here p x f]
  exact left_aux (x := center x.color) (B := pull x.asArrow B) ha hb ha' (frame_pt ha)
    (pb x.asArrow f) a b

theorem vpair_right (hb' : primary p (B'.stalk x).H) {g : B ⟶ B'} {i} (dg : Deg i g) (a b) :
    vm p x (A ◁[p] g) (vpair p x A B a b) =
      vpair p x A B' ((V p x A).par i a) (vm p x g b) := by
  rw [vm_here,pb_whiskerLeft,vm_here p x g]
  exact right_aux (x := center x.color) ha hb hb' (frame_pt ha) (dg.pb x.asArrow) a b

theorem vpair_tensorHom (ha' : Cofin p (A'.stalk x).H) (hb' : primary p (B'.stalk x).H)
    (f : A ⟶ A') {g : B ⟶ B'} (dg : Deg 0 g) (a b) :
    vm p x (tensorHom p f g) (vpair p x A B a b) =
      vpair p x A' B' (vm p x f a) (vm p x g b) := by
  rw [tensorHom,vm_comp_apply,vpair_right ha hb hb' dg,vpair_left ha hb' ha',DG.par_zero]

private theorem fly_aux (e : HasFrame p A) {y} (t : Jet x y)
    (ha' : Cofin p (A.stalk y).H) (hb' : primary p (B.stalk y).H) (a b) :
    vfly p t (A ⊙[p] B) (vpair p x A B a b) =
      vpair p y A B (vfly p t A a) (vfly p t B b) := by
  obtain ⟨c,f,rfl⟩ := e.enter x a
  obtain ⟨z,rfl⟩ := (vm_leftUnitor_bijective hb).2 b
  simp only [map_smul,LinearMap.smul_apply]
  rw [vpair_obey ha hb,vfly_vm,vfly_enter,vfly_vm,vpair_obey ha' hb']

omit ha hb in
theorem vpair_ofField [IsAlgClosed K] (p : Nat.Primes) (A B : Box X) (x y : X.Pt) (s l r hl hr) :
    let t := Jet.ofField (x := x) (y := y) K s l r hl hr
    Cofin p (A.stalk x).H → primary p (B.stalk x).H →
    Cofin p (A.stalk y).H → primary p (B.stalk y).H →
    ∀ a b, vfly p t (A ⊙[p] B) (vpair p x A B a b) =
      vpair p y A B (vfly p t A a) (vfly p t B b) := by
  let P (x y : X.Pt) (t : Jet x y) :=
    Cofin p (A.stalk x).H → primary p (B.stalk x).H →
    Cofin p (A.stalk y).H → primary p (B.stalk y).H →
    ∀ a b, vfly p t (A ⊙[p] B) (vpair p x A B a b) =
      vpair p y A B (vfly p t A a) (vfly p t B b)
  refine reduce_field_jet P ?_ x y s l r hl hr
  intro f x y t a b a' b' i j
  rw [vfly_map,vfly_map,vfly_map]
  exact fly_aux (A:=pull f A) (B:=pull f B) a b (exists_frame x _ a) t a' b' i j

omit ha hb in
theorem vgal_vpair (s : Pin K) (σ : Gabs K) {A B : Box (spec K)}
    (a : Cofin p (A.stalk s.pt).H) (b : primary p (B.stalk s.pt).H) (i j) :
    vgal p s (A ⊙[p] B) σ (vpair p s.pt A B i j) =
      vpair p s.pt A B (vgal p s A σ i) (vgal p s B σ j) := by
  let t := s.jet s σ
  have : Countable (AlgebraicClosure K) := s.root.injective.countable
  exact vpair_ofField (K:=AlgebraicClosure K) p A B s.pt s.pt
    t.scm t.left t.right t.left_eq t.right_eq a b a b i j

omit ha in
theorem vpair_unit (b) :
    vm p x (leftUnitor p B) (vpair p x (U p X) B (vunit p x) b) = b := by
  obtain ⟨z,rfl⟩ := (vm_leftUnitor_bijective hb).2 b
  rw [← enter_id,vpair_obey (unit_cofin p x) hb,whiskerRight_id,vm_id]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
