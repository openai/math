module
public import OAI.NumberTheory.RankCircuits.HX.DimPi
public import OAI.NumberTheory.RankCircuits.HX.Leak
public import OAI.NumberTheory.RankCircuits.NSA.IPredSum

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ} {V U : C.Obj}
variable {I : NSA.Obj.{0}} [G.Small I]

namespace Obj.Sub

def meetOn (Y : I → V.Sub) (s : IPred I) : V.Sub :=
  ⋀ₕ i, (if i ∈ s then Y i else ⊤)

@[legal] lemma legal_meetOn : Legal (@meetOn G κ C) := by unfold meetOn; legal

lemma meetOn_le (Y : I → V.Sub) {s : IPred I} {i} (hi : i ∈ s) :
    meetOn Y s ≤ Y i := by
  unfold meetOn
  exact (meet_le _ i).trans (by simp [hi])

lemma le_meetOn {Y : I → V.Sub} {s : IPred I} {X : V.Sub}
    (h : ∀ i ∈ s, X ≤ Y i) (ly : Legal Y := by legal) : X ≤ meetOn Y s :=
  le_meet fun i => by split; exact h i ‹_›; exact le_top


lemma meetOn_plus (Y : I → V.Sub) (i : I) (s : IPred I) (ly : Legal Y := by legal) :
    meetOn Y (IPred.plus i s) = Y i ⊓ meetOn Y s := by
  apply le_antisymm
  · exact le_inf (meetOn_le Y (by simp))
      (le_meetOn fun j hj => meetOn_le Y (by simp [hj]))
  · refine le_meetOn fun j hj => ?_
    rcases IPred.mem_plus.mp hj with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (meetOn_le Y h)

lemma meetOn_mem {Y : I → V.Sub} {s : IPred I} {x : V.El ⊤}
    (h : ∀ i ∈ s, x ∈ₕ Y i) (ly : Legal Y := by legal) :
    x ∈ₕ meetOn Y s := by
  rw [meetOn, mem_meet]
  intro i
  split
  · exact h i ‹_›
  · simp

@[simp] lemma meetOn_full (Y : I → V.Sub) : meetOn Y IPred.fullP = meet Y := by
  simp [meetOn]

@[simp] lemma meetOn_empty (Y : I → V.Sub) : meetOn Y IPred.emptyP = ⊤ := by
  simp [meetOn]

end Obj.Sub

namespace Pencil


variable [Nonempty I]

/-- Abstract insertion bound. -/
lemma insert (X : U.Sub) (Y : I → U.Sub) (r : G.R)
    (h : ∀ (s : IPred I) (i : I), i ∉ s → (∃ j, j ∈ s) →
      r + (Y i ⊓ Sub.meetOn Y s).leak X ≤ (Y i).leak X + (Sub.meetOn Y s).leak X)
    (ly : Legal Y := by legal) :
    (G.res (hcard I)-1) * r + (Sub.meet Y).leak X ≤ Scale.sum (fun i => (Y i).leak X) := by
  let pot (s : IPred I) := if ∃ j, j ∈ s then (Sub.meetOn Y s).leak X else r
  have z (s : IPred I) (i : I) (hi : i ∉ s) :
      pot (IPred.plus i s) ≤ pot s + ((Y i).leak X - r) := by
    unfold pot; rw [ite_eq_left ⟨i,by simp⟩, Sub.meetOn_plus Y]
    split
    · linarith only [h s i hi ‹_›]
    · rw [add_sub_cancel]
      exact Sub.leak_mono_left inf_le_left X
  have t := ipred_le_sum pot (fun i => (Y i).leak X - r) z
  rw [Scale.sum_sub, Scale.sum_const] at t
  · simp only [pot,IPred.mem_fullP,IPred.mem_emptyP,Sub.meetOn_full,
      exists_const,ite_true,ite_false] at t
    linarith only [t]
  all_goals legal


variable (S : V.Sub) (X : U.Sub)

omit [Nonempty I] in
private lemma sup_leak (Y : U.Sub) : (Y ⊔ X).leak X = Y.leak X := by
  rw [Sub.sup_leak, sup_idem, Sub.leak_self, add_zero]

/-- Test pencils by a budget witness on each prefix. No legality of witnesses needed.
`T` is the target; `P` is the family of samples. -/
lemma prefixBound (T : V ⟶ₕ U) (P : I → (V ⟶ₕ U)) (n : G.R)
    (h : ∀ (s : IPred I) (i : I), i ∉ s → (∃ j, j ∈ s) →
      let W := Sub.meetOn (fun j => (P j).image S ⊔ X) s
      ∃ Z : U.Sub, Z.leak W ≤ n ∧
        ∀ x : V.El ⊤, x ∈ₕ S → P i x ∈ₕ W → T x ∈ₕ Z)
    (lp : Legal P := by legal) :
    (G.res (hcard I)-1) * ((T.image S).leak X - n) +
      (⋀ₕ i, ((P i).image S ⊔ X)).leak X ≤
    Scale.sum (fun i => ((P i).image S).leak X) := by
  let Y (i : I) := (P i).image S ⊔ X
  suffices (G.res (hcard I)-1) * ((T.image S).leak X - n) +
      (Sub.meet Y).leak X ≤ Scale.sum (fun i => (Y i).leak X) by
    simpa only [Y, sup_leak] using this

  refine insert X Y _ ?_
  intro s i hi hs
  let W := Sub.meetOn Y s
  obtain ⟨Z, nz, win⟩ := h s i hi hs
  change Z.leak W ≤ n at nz
  have b : (T.image S).leak Z ≤ (Y i).leak W :=
    Sub.leak_le S T (P i) le_rfl le_sup_left win
  have a := (Y i).leak_inf W X
  have xw : X ≤ W := Sub.le_meetOn fun _ _ => le_sup_right
  rw [inf_eq_right.mpr xw] at a
  linarith only [nz, b, a, (T.image S).leak_triangle Z X, Z.leak_triangle W X]


omit [Nonempty I] in
/-- If differences control a direction, it lands in every prefix. -/
lemma direction (B : V ⟶ₕ U) (P : I → (V ⟶ₕ U))
    (diff : ∀ i j, i ≠ j → ∃ z : U ⟶ₕ U,
      P i - P j = z.comp B ∧
      z.preimage ((P j).image S ⊔ X) ≤ (P j).image S ⊔ X)
    (s : IPred I) (i : I) (hi : i ∉ s)
    (x : V.El ⊤) (hx : x ∈ₕ S)
    (hp : P i x ∈ₕ Sub.meetOn (fun j => (P j).image S ⊔ X) s)
    (lp : Legal P := by legal) :
    B x ∈ₕ Sub.meetOn (fun j => (P j).image S ⊔ X) s := by
  refine Sub.meetOn_mem fun j hj => ?_
  obtain ⟨z,e,c⟩ := diff i j (by rintro rfl; contradiction)
  apply c
  rw [Hom.mem_preimage, ← Hom.comp_apply, ← e, Hom.sub_apply]
  exact Sub.sub_mem _ (Sub.meetOn_le _ hj hp)
    ((show (P j).image S ≤ (P j).image S ⊔ X from le_sup_left) (Hom.mem_image.mpr ⟨x,hx,rfl⟩))


lemma leading (B : V ⟶ₕ U) (P : I → (V ⟶ₕ U))
    (diff : ∀ i j, i ≠ j → ∃ z : U ⟶ₕ U,
      P i - P j = z.comp B ∧
      z.preimage ((P j).image S ⊔ X) ≤ (P j).image S ⊔ X)
    (lp : Legal P := by legal) :
    (G.res (hcard I)-1) * (B.image S).leak X ≤
    Scale.sum (fun i => ((P i).image S).leak X) := by
  have h := prefixBound S X B P 0
    (fun s i hi _ => ⟨_, (Sub.leak_self _).le, fun x hx hp =>
      direction S X B P diff s i hi x hx hp⟩)
  rw [sub_zero] at h
  exact le_trans (le_add_of_nonneg_right (Sub.leak_nonneg _ _)) h


omit [G.Small I] [Nonempty I] in
lemma diff_affine (A B : V ⟶ₕ U) (t : I → (U ⟶ₕ U))
    (P : I → (V ⟶ₕ U)) (eq : ∀ i, P i = A + (t i).comp B)
    (stable : ∀ i W, (t i).image W ≤ W)
    (inj : ∀ i j, i ≠ j → (t i - t j).Injective) :
    ∀ i j, i ≠ j → ∃ z : U ⟶ₕ U,
      P i - P j = z.comp B ∧
      z.preimage ((P j).image S ⊔ X) ≤ (P j).image S ⊔ X := by
  intro i j d
  refine ⟨t i - t j, ?_, ?_⟩
  · rw [eq, eq, add_sub_add_left_eq_sub]
    ext; simp
  · generalize ((P j).image S ⊔ X) = W
    have m (k) := Hom.image_le.mp (stable k W)
    have e : (t i - t j).image W = W := by
      apply Sub.eq_of_le_of_dim_ge _ ((inj i j d).dim_image W).ge
      rw [Hom.image_le]
      intro s x hx
      rw [Hom.mem_preimage, Hom.sub_apply]
      exact W.sub_mem (Hom.mem_preimage.mp (m i hx)) (Hom.mem_preimage.mp (m j hx))
    exact le_of_eq (calc
      _ = (t i - t j).preimage ((t i - t j).image W) := by rw [e]
      _ = _ := (inj i j d).preimage_image W)


lemma eval (A B : V ⟶ₕ U) (t : I → (U ⟶ₕ U))
    (stable : ∀ i W, (t i).image W ≤ W)
    (inj : ∀ i j, i ≠ j → (t i - t j).Injective)
    (P : I → (V ⟶ₕ U)) (eq : ∀ i, P i = A + (t i).comp B)
    (z : U ⟶ₕ U) (n : G.R)
    (noise : ∀ s : IPred I, (∃ j, j ∈ s) →
      let W := Sub.meetOn (fun j => (P j).image S ⊔ X) s
      (z.image W).leak W ≤ n)
    (lp : Legal P := by legal) :
    (G.res (hcard I)-1) * (((A + z.comp B).image S).leak X - n) ≤
    Scale.sum (fun i => ((P i).image S).leak X) := by
  refine le_trans (le_add_of_nonneg_right (Sub.leak_nonneg _ _))
    (prefixBound S X _ P n ?_)
  intro s i hi hs W
  refine ⟨z.image W ⊔ W, (sup_leak W _).le.trans (noise s hs), ?_⟩
  intro x hx hp
  have b : B x ∈ₕ W := direction S X B P
    (diff_affine S X A B t P eq stable inj) s i hi x hx hp
  have tb := stable i W (Hom.mem_image.mpr ⟨_,b,rfl⟩)
  rw [eq,Hom.add_apply,Hom.comp_apply] at hp
  rw [Hom.add_apply, Hom.comp_apply, add_comm, Sub.mem_sup]
  exact ⟨_, Hom.mem_image.mpr ⟨_,b,rfl⟩,_,by simpa using W.sub_mem hp tb,rfl⟩


omit [Nonempty I] in
/-- A simple (not sharp) way of paying for noise in `eval`. -/
lemma roughNoise (P : I → (V ⟶ₕ U)) (z : U ⟶ₕ U) (w : V ⟶ₕ V)
    (comm : ∀ i, z.comp (P i) = (P i).comp w)
    (s : IPred I) (lp : Legal P := by legal) :
    let W := Sub.meetOn (fun j => (P j).image S ⊔ X) s
    (z.image W).leak W ≤ G.res (hcard I) * ((w.image S).leak S + (z.image X).leak X) := by
  intro W
  rw [← Scale.sum_const]
  unfold W Sub.meetOn
  refine (Sub.leak_meet _ _).trans ?_
  refine Scale.sum_mono (by legal) (by legal) fun i => ?_
  split
  · rename_i hi
    refine (Sub.leak_mono_left (z.image_mono
      (show W ≤ (P i).image S ⊔ X from Sub.meetOn_le _ hi)) _).trans ?_
    rw [Hom.image_sup, ← Hom.image_comp, comm, Hom.image_comp]
    exact (Sub.leak_sup_le ..).trans (add_le_add_left ((P i).leak_image_le ..) _)
  · rw [Sub.leak_top]
    exact add_nonneg (Sub.leak_nonneg _ _) (Sub.leak_nonneg _ _)

end Pencil

end OAI.NumberTheory.RankCircuits.HX
