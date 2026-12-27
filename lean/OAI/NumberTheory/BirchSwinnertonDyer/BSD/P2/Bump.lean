module
public import Mathlib.Order.Filter.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CartSq
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ChartFaces
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut.CutDirected

/-!
# Limit over a bumped chart diagram

When we have pullbacks for opposite rays we can recover F(d) from
F at chartwise bumps of d, by a finite limit. No abelian structure
needed here.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
variable {I : Type*} [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C : Type*} [Category* C]

namespace CartSq

private def part (w : I → Bool → Cut T) (i : I) (p : Patch) : T :=
  ∑ b ∈ p.toFinset, (w i b).val

variable (w : I → Bool → Cut T) (i : I)

private lemma pL {I : Type*} [Finite I] {T : Type*} [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] (w : I → Bool → Cut T) (i : I) :
    part w i Patch.left = (w i false).val := by
  rw [part,show Patch.left.toFinset = {false} by ext; simp [Patch.left]]
  simp

private lemma pR {I : Type*} [Finite I] {T : Type*} [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] (w : I → Bool → Cut T) (i : I) :
    part w i Patch.right = (w i true).val := by
  rw [part,show Patch.right.toFinset = {true} by ext; simp [Patch.right]]
  simp

private lemma pB {I : Type*} [Finite I] {T : Type*} [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] (w : I → Bool → Cut T) (i : I) :
    part w i Patch.both = (w i false).val + (w i true).val := by
  have h : Patch.both.toFinset = {false,true} := by ext b; cases b <;> simp [Patch.both]
  simp [part,h]

private lemma pN {I : Type*} [Finite I] {T : Type*} [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] (w : I → Bool → Cut T) (i : I) (p : Patch) :
    0 ≤ part w i p :=
  Finset.sum_nonneg (fun _ _ => (w _ _).2)

private lemma pM {I : Type*} [Finite I] {T : Type*} [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] (w : I → Bool → Cut T) (i : I) :
    Monotone (part w i) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (Patch.toFinset_mono h)
    (fun _ _ _ => (w _ _).2)


open Patch
variable {w} {F : T ⥤ C}

private lemma patch (h : CartSq F (w i false) (w i true))
    (x : T) (t : Patch → T) (ht : ∀ p, t p = x + part w i p)
    {M : C} (a : ∀ p, M ⟶ F.obj (t p))
    (ha : ∀ p (f : t p ⟶ t both), a p ≫ F.map f = a both) :
    ∃! m : M ⟶ F.obj x, ∀ p (f : x ⟶ t p), m ≫ F.map f = a p := by
  let u (p) : x ⟶ t p := homOfLE (by rw [ht]; exact le_add_of_nonneg_right (pN ..))
  let v (p) : t p ⟶ t both := homOfLE (by
    rw [ht,ht]; exact add_le_add_right (pM w i (le_both p)) _)
  have pb := h.at' (by rw [ht,pL]) (by rw [ht,pR]) (by rw [ht,ht,pL,pB,add_assoc])
    (u left) (u right) (v left) (v right)
  have hw : a left ≫ F.map (v left) = a right ≫ F.map (v right) := by rw [ha,ha]
  refine ⟨pb.lift _ _ hw, fun p f => ?_,fun m hm => pb.hom_ext ?_ ?_⟩
  · rcases Patch.cases p with rfl|rfl|rfl
    · exact pb.lift_fst ..
    · exact pb.lift_snd ..
    rw [show f = u left ≫ v left from Subsingleton.elim .., F.map_comp, pb.lift_fst_assoc,ha]
  · rw [hm,pb.lift_fst]
  · rw [hm,pb.lift_snd]

private lemma put_mono {I : Type*} [Finite I] (i : I) {c d : Chart I}
    {p q : Patch} (h : c ≤ d) (hp : p ≤ q) :
    c.put i p ≤ d.put i q := by
  intro j
  by_cases hj : j = i
  · simpa [hj]
  · simpa [hj] using h j

private lemma gluing (h : ∀ i, CartSq F (w i false) (w i true))
    {M : C} (s : Finset I) (x : T) (z : Chart I → T)
    (hz : ∀ c, z c = x + ∑ i ∈ s, part w i (c i)) (hz' : Monotone z)
    (a : ∀ c, M ⟶ F.obj (z c))
    (ha : ∀ ⦃c d⦄, c ≤ d → ∀ (f : z c ⟶ z d), a c ≫ F.map f = a d) :
    ∃! m : M ⟶ F.obj x, ∀ c (f : x ⟶ z c), m ≫ F.map f = a c := by
  classical
  induction s using Finset.induction_on generalizing x z with
  | empty =>
    have hz0 : z = fun _ => x := funext (fun c => by simpa using hz c)
    subst z
    let d : Chart I := ⟨fun _ => both⟩
    have hd (c) : a c = a d := by
      simpa using ha (show c ≤ d from fun _ => le_both _) (𝟙 _)
    refine ⟨a d,fun c f => ?_, fun m hm => ?_⟩
    · rw [show f = 𝟙 x from Subsingleton.elim .., F.map_id, Category.comp_id]
      exact (hd c).symm
    simpa using hm d (𝟙 _)
  | @insert i s hi ih =>
    let t (p) := x + part w i p
    let c (p) (e : Chart I) := e.put i p
    have eq (p e) : z (c p e) = t p + ∑ j ∈ s, part w j (e j) := by
      unfold t c
      rw [hz,Finset.sum_insert hi,e.put_same,add_assoc]
      refine congrArg (fun b => x + (_ + b)) (Finset.sum_congr rfl (fun j hj => ?_))
      rw [Chart.put_ne (show j ≠ i from by rintro rfl; contradiction)]
    let u (p) : x ⟶ t p := homOfLE (le_add_of_nonneg_right (pN ..))
    let v (p e) : t p ⟶ z (c p e) :=
      homOfLE (by rw [eq]; exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => pN ..)))
    choose b hb huniq using fun p =>
      show ∃ m : M ⟶ F.obj (t p), (∀ e (f : t p ⟶ z (c p e)), m ≫ F.map f = a (c p e)) ∧ _
        from ih (t p) (fun e => z (c p e)) (eq p)
          (fun _ _ he => hz' (put_mono i he le_rfl)) (fun e => a (c p e))
          (fun _ _ he => ha (put_mono i he le_rfl))
    have hw (p) (f : t p ⟶ t both) : b p ≫ F.map f = b both := by
      apply huniq
      intro e g
      have hle : c p e ≤ c both e := put_mono _ le_rfl (le_both p)
      rw [Category.assoc, ← F.map_comp, show f ≫ g = v p e ≫ homOfLE (hz' hle)
        from Subsingleton.elim .., F.map_comp, ← Category.assoc,hb,ha hle]
    obtain ⟨m,hm,hu⟩ := patch i (h i) x t (fun _ => rfl) b hw
    refine ⟨m,fun d => ?_,fun m' hm' => hu _ ?_⟩
    · have hd : c (d i) d = d := by
        apply Chart.ext'
        intro j
        by_cases hj : j = i <;> simp [c,hj]
      rw [← hd]
      intro f
      rw [show f = u (d i) ≫ v _ _ from Subsingleton.elim ..,F.map_comp,
        ← Category.assoc,hm,hb]
    · intro p f
      apply huniq
      intro e g
      rw [Category.assoc,← F.map_comp,hm']

noncomputable def isLimit_chart [Fintype I]
    (h : ∀ i, CartSq F (w i false) (w i true))
    {Z : Chart I ⥤ T} (s : Cone Z)
    (hz : ∀ c, Z.obj c = s.pt + ∑ i, ∑ b ∈ (c i).toFinset, (w i b).val) :
    IsLimit (F.mapCone s) := by
  have m (t : Cone (Z ⋙ F)) := gluing h Finset.univ s.pt Z.obj hz
    (fun _ _ e => (Z.map (homOfLE e)).le) t.π.app
    (fun _ _ e f => by
      rw [show f = Z.map (homOfLE e) from Subsingleton.elim ..]
      exact t.w (homOfLE e))
  refine { lift := fun t => (m t).choose
           fac := fun t c => (m t).choose_spec.1 c (s.π.app c)
           uniq := fun t _ hu => (m t).choose_spec.2 _ (fun c f => by
             rw [show f = s.π.app c from Subsingleton.elim ..]
             exact hu c) }

end CartSq

namespace RayData

variable (r : RayData I W T) (F : T ⥤ C)

@[expose] def bumpDia (d : T) (w : Cut W) : Chart I ⥤ T :=
  r.paths.obj d ⋙ (evaluation _ _).obj w

@[simp] lemma bumpDia_obj (d w c) : (r.bumpDia d w).obj c = d + r.bump c w.val := rfl

@[expose] def bumpLeg (d : T) (w : Cut W) (c : Chart I) : d ⟶ d + r.bump c w.val :=
  homOfLE (le_add_of_nonneg_right (map_nonneg _ w.2))

@[expose] def bumpCone (d : T) (w : Cut W) : Cone (r.bumpDia d w ⋙ F) :=
  F.mapCone { pt := d
              π := { app := r.bumpLeg d w } }

@[simp] lemma bumpCone_pt (d w) : (r.bumpCone F d w).pt = F.obj d := rfl

lemma bumpCone_π (d w c) : (r.bumpCone F d w).π.app c = F.map (r.bumpLeg d w c) := rfl

namespace Pullbacks

variable {r F} (h : r.Pullbacks F)
include h

noncomputable def isLimit_bump (d : T) (w : Cut W) : IsLimit (r.bumpCone F d w) := by
  letI := Fintype.ofFinite I
  refine CartSq.isLimit_chart (w := fun i b => r.rayCut i b w)
    (fun i => h.cartSq i w w) _ (fun c => ?_)
  rw [bumpDia_obj,bump_eq]
  rfl
lemma bump_ext {M : C} {d : T} {f g : M ⟶ F.obj d} (w : Cut W)
    (e : ∀ c, f ≫ F.map (r.bumpLeg d w c) = g ≫ F.map (r.bumpLeg d w c)) :
    f = g :=
  (h.isLimit_bump d w).hom_ext e

lemma mono_bump {α : Type*} [Finite α] [Preadditive C] [HasFiniteBiproducts C]
    (d : T) (w : Cut W) {u : α → Chart I} (hu : Function.Surjective u) :
    Mono (biproduct.lift (fun a => F.map (r.bumpLeg d w (u a)))) := by
  constructor
  intro M f g e
  refine h.bump_ext w (fun c => ?_)
  obtain ⟨a,rfl⟩ := hu c
  simpa using e =≫ biproduct.π _ a

end Pullbacks

open scoped Cut
variable [IsDirectedOrder W]

lemma bump_eventually [IsOrderedAddMonoid W] {p : T → Prop}
    (hp : ∀ᶠ d in r.high, p d) (d : T) :
    ∀ᶠ w : Cut W in atTop, ∀ c, p (d + r.bump c w.val) := by
  refine eventually_all.mpr (fun c => ?_)
  obtain ⟨x,hx⟩ := eventually_atTop.mp (r.eventually_high.mp hp d c)
  obtain ⟨t,h0,ht⟩ := exists_ge_ge (0 : W) x
  exact (eventually_ge_atTop (⟨t,h0⟩ : Cut W)).mono (fun _ hw => hx _ (ht.trans hw))

variable [IsOrderedAddMonoid W]
variable {r F}

namespace Pullbacks

lemma high_ext (h : r.Pullbacks F) {M : C} {d : T} {f g : M ⟶ F.obj d}
    (e : ∀ᶠ d' in r.high, ∀ k : d ⟶ d', f ≫ F.map k = g ≫ F.map k) :
    f = g :=
  let ⟨w,hw⟩ := (r.bump_eventually e d).exists
  h.bump_ext w (fun _ => hw _ _)

lemma exists_mono (h : r.Pullbacks F) [Preadditive C] [HasFiniteBiproducts C]
    {p : T → Prop} (hp : ∀ᶠ d in r.high, p d) (d : T) :
    ∃ (α : Type) (_ : Finite α) (b : α → T) (g : ∀ i, d ⟶ b i),
      (∀ i, p (b i)) ∧ Mono (biproduct.lift (fun i => F.map (g i))) := by
  obtain ⟨w,hw⟩ := (r.bump_eventually hp d).exists
  exact ⟨_,inferInstance,_,_,fun _ => hw _,h.mono_bump d w (Finite.equivFin _).symm.surjective⟩

variable {G : T ⥤ C}

lemma nat_ext (h : r.Pullbacks F) {f g : G ⟶ F}
    (e : ∀ᶠ d in r.high, f.app d = g.app d) :
    f = g := by
  ext d
  apply h.high_ext
  exact e.mono (fun _ hd k => by rw [← f.naturality,← g.naturality,hd])

lemma mono_app (h : r.Pullbacks F) {f : F ⟶ G}
    (hm : ∀ᶠ d in r.high, Mono (f.app d)) (d : T) :
    Mono (f.app d) := by
  constructor
  intro M a b e
  apply h.high_ext
  filter_upwards [hm] with d' hd' k
  rw [← cancel_mono (f.app d'),Category.assoc,Category.assoc,f.naturality,
    ← Category.assoc,e,Category.assoc]

lemma isZero [HasZeroMorphisms C] (h : r.Pullbacks F)
    (hz : ∀ᶠ d in r.high, IsZero (F.obj d)) (d : T) :
    IsZero (F.obj d) := by
  rw [IsZero.iff_id_eq_zero]
  exact h.high_ext (hz.mono (fun _ hd _ => hd.eq_of_tgt _ _))

end Pullbacks
end RayData
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
