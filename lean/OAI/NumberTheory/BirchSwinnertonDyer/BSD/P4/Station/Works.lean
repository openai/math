module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Replace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpsAvail

/-!
# Single-gate lifting calculus
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log

variable {α I : Type}
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable [Finite I] [LinearOrder I] {D : Dial b I T}


namespace Station

variable {S : Station R B D} {k : Gate b I} {ps qs : List (Cut T)} {d d' e : T}
variable {x y z u v : α → Wrd I}
variable {f f' : ∀ i, WOp (x i) (y i)} {g : ∀ i, WOp (y i) (z i)} {j : ∀ i, WOp (u i) (v i)}


open scoped Kronecker

variable (S) [S.Standard]

lemma weave (hx : S.Valid x) (hy : S.Valid y) (w : ∀ i, WW.Weave (x i) (y i)) :
    S.Works .glob 0 (fun i => .weave (w i)) where
  wf := trivial
  single := by simp [WOp.Single]
  avail i := WOp.weave_avail _
  has := Standard.weave hx hy w
  has_right {u} hu := by
    have h := Standard.weave (S.valid_mul hx hu) (S.valid_mul hy hu)
      (fun i => (w i).prod (.refl _))
    refine h.replace (k := .glob) (by simp [WOp.Single]) trivial (by simp [WOp.Single])
      (fun i => (WOp.weave_avail _).right _) (by simp) ?_
    intros
    rw [WOp.mat_right, WOp.mat_weave, WOp.mat_weave, WW.Weave.mat_prod,
      Matrix.castInt_kronecker, WW.Weave.mat_refl, Matrix.castInt_one]


variable {S}

lemma Has.reweave (hf : S.Has (k.cuts D) d f) (hs : ∀ i, (f i).Single (k.key i))
    (hk : k.WF)
    (hu : S.Valid u) (hv : S.Valid v)
    (w : ∀ i, WW.Weave (u i) (x i))
    (r : ∀ i, WW.Weave (v i) (y i))
    (hj : ∀ i, (j i).Single (k.key i))
    (ha : ∀ i, (j i).Avail)
    (hc : ∀ i, (j i).cost ≤ D.eval i d)
    (he : ∀ i p l, (k.key i).Labels l →
      ((f i).mat p l).submatrix (r i).e (w i).e = (j i).mat p l) :
    S.Has (k.cuts D) d j := by
  have w := (S.weave hu hf.src.valid w).of_glob hk
  have r := (S.weave hf.tgt.valid hv (fun i => (r i).symm)).of_glob hk
  have h := (w.has.comp hf).comp r.has
  rw [zero_add, add_zero] at h
  refine h.replace (fun i => ((w.single i).comp (hs i)).comp (r.single i)) hk hj ha hc ?_
  intro i p l hl
  rw [WOp.mat_comp, WOp.mat_comp, WOp.mat_weave, WOp.mat_weave,
    WW.Weave.cast_mat_mul, WW.Weave.mul_cast_mat]
  exact he _ _ _ hl


lemma Works.reweave (hf : S.Works k d f)
    (hu : S.Valid u) (hv : S.Valid v)
    (w : ∀ i, WW.Weave (u i) (x i))
    (r : ∀ i, WW.Weave (v i) (y i))
    (hj : ∀ i, (j i).Single (k.key i))
    (ha : ∀ i, (j i).Avail)
    (hc : ∀ i, (j i).cost ≤ D.eval i d)
    (he : ∀ i p l, (k.key i).Labels l →
      ((f i).mat p l).submatrix (r i).e (w i).e = (j i).mat p l) :
    S.Works k d j := by
  have w := (S.weave hu hf.src w).of_glob hf.wf
  have r := (S.weave hf.tgt hv (fun i => (r i).symm)).of_glob hf.wf
  have h := (w.comp hf).comp r
  rw [zero_add, add_zero] at h
  refine h.replace hj ha hc ?_
  intro i p l hl
  rw [WOp.mat_comp, WOp.mat_comp, WOp.mat_weave, WOp.mat_weave,
    WW.Weave.cast_mat_mul, WW.Weave.mul_cast_mat]
  exact he _ _ _ hl


lemma Works.mk' (hk : k.WF) (hx : S.Valid x) (hy : S.Valid y)
    (hs : ∀ i, (f i).Single (k.key i)) (ha : ∀ i, (f i).Avail)
    (hr : ∀ u, S.Valid u → S.Has (k.cuts D) d (fun i => (f i).right (u i))) :
    S.Works k d f := by
  refine ⟨hk, hs, ha, ?_, hr _⟩
  have h := hr _ (S.valid_one hx)
  refine h.reweave (fun i => (hs i).right _) hk hx hy
    (fun i => (.symm (.rUnit _))) (fun i => (.symm (.rUnit _))) hs ha
    (fun i => by simpa using h.cost i) ?_
  intro i p l _
  rw [WOp.mat_right]
  ext
  simp [Matrix.one_apply]
  rw [ite_eq_left (by rfl)]; rfl


namespace Works
variable (hf : S.Works k d f)
include hf

lemma right (hu : S.Valid u) :
    S.Works k d (fun i => (f i).right (u i)) where
  wf := hf.wf
  single i := (hf.single i).right _
  avail i := (hf.avail i).right _
  has := hf.has_right hu
  has_right {v} hv := by
    refine (hf.has_right (S.valid_mul hu hv)).reweave
      (fun i => (hf.single i).right _) hf.wf
      (S.valid_mul (S.valid_mul hf.src hu) hv)
      (S.valid_mul (S.valid_mul hf.tgt hu) hv)
      (fun _ => .assoc ..) (fun _ => .assoc ..)
      (fun i => ((hf.single i).right _).right _)
      (fun i => ((hf.avail i).right _).right _)
      (fun i => by simpa using hf.cost i) ?_
    intro i p l _
    rw [WOp.mat_right, WOp.mat_right, WOp.mat_right]
    have eq : (1 : Matrix (u i * v i).ι (u i * v i).ι ℤ_[p]) =
        (1 : Matrix (u i).ι _ _) ⊗ₖ (1 : Matrix (v i).ι _ _) :=
      Matrix.one_kronecker_one.symm
    rw [eq, ← Matrix.kronecker_assoc]; rfl

lemma left (hu : S.Valid u) :
    S.Works k d (fun i => (f i).left (u i)) := by
  refine (hf.right hu).reweave (S.valid_mul hu hf.src) (S.valid_mul hu hf.tgt)
    (fun _ => .swap ..) (fun _ => .swap ..)
    (fun i => (hf.single i).left _) (fun i => (hf.avail i).left _)
    (fun i => by simpa using hf.cost i) ?_
  intro i p l _
  rw [WOp.mat_right, WOp.mat_left]
  ext
  exact mul_comm _ _

lemma tensor (hj : S.Works k e j) :
    S.Works k (d + e) (fun i => (f i).tensor (j i)) :=
  (hf.right hj.src).comp (hj.left hf.tgt)


end Works

section
omit [S.Standard]

lemma Works.of_box_eq (hf : S.Works k d f) (h : ∀ i, (j i).box = (f i).box) :
    S.Works k d j :=
  (congrArg (fun J => S.Works k d (fun i => (J i).op)) (funext h)).mpr hf

lemma Has.of_box_eq (hf : S.Has ps d f) (h : ∀ i, (j i).box = (f i).box) :
    S.Has ps d j :=
  (congrArg (fun J => S.Has ps d (fun i => (J i).op)) (funext h)).mpr hf

variable (S)

abbrev eval0 (ps : List (Cut T)) {x y} (f : ∀ i, WOp (x i) (y i)) :
    S.slot x ps ⟶ S.slot y ps :=
  (S.eval ps 0 f).nat

abbrev evalX0 {x y} (f : ∀ i, WOp (x i) (y i)) : S.X x ⟶ S.X y :=
  S.eval0 [] f

variable {S}

lemma Slot.eval0_id (hx : S.Slot ps x) :
    S.eval0 ps (fun i => .id (x i)) = 𝟙 _ := by
  ext d : 2
  simp [eval0,hx.eval_id]

lemma Has.comp0 (hf : S.Has ps 0 f) (hg : S.Has ps 0 g) :
    S.Has ps 0 (fun i => (f i).comp (g i)) := by simpa using hf.comp hg

lemma Has.eval0_comp (hf : S.Has ps 0 f) (hg : S.Has ps 0 g) :
    S.eval0 ps (fun i => (f i).comp (g i)) = S.eval0 ps f ≫ S.eval0 ps g := by
  unfold eval0
  rw [hf.eval_comp' hg (by simp)]
  ext d : 2
  exact Sat.nat_comp_app (y := d) _ _ (by simp) (by simp)


lemma Works.comp0 (hf : S.Works k 0 f) (hg : S.Works k 0 g) :
    S.Works k 0 (fun i => (f i).comp (g i)) := by simpa using hf.comp hg

lemma Works.eval0_eq (hf : S.Works k 0 f) (hg : S.Works k 0 f')
    (he : ∀ i p l, (k.key i).Labels l → (f i).mat p l = (f' i).mat p l) :
    S.eval0 (k.cuts D) f = S.eval0 (k.cuts D) f' :=
  congrArg Sat.nat (hf.eval_eq hg he)

lemma Works.eval0_inv (hf : S.Works k 0 f) {g : ∀ i, WOp (y i) (x i)}
    (hg : S.Works k 0 g)
    (he : ∀ i p l, (k.key i).Labels l → (g i).mat p l * (f i).mat p l = 1) :
    S.eval0 (k.cuts D) f ≫ S.eval0 (k.cuts D) g = 𝟙 _ := by
  rw [← hf.has.eval0_comp hg.has, ← hf.has.src.eval0_id]
  exact congrArg Sat.nat ((hf.has.comp0 hg.has).eval_eq
    (fun i => (hf.single i).comp (hg.single i)) hf.wf hf.has.src.id (by simp) (by simpa))

end


variable (S)

abbrev weaveMap (w : ∀ i, WW.Weave (x i) (y i)) : S.X x ⟶ S.X y :=
  S.evalX0 (fun i => .weave (w i))

lemma weaveMap_refl (hx : S.Valid x) :
    S.weaveMap (fun i => .refl (x i)) = 𝟙 _ :=
  ((S.weave hx hx _).eval0_eq (S.id Gate.wf_glob hx) (by simp)).trans
    (S.slotNil hx).eval0_id

lemma weaveMap_trans (hx : S.Valid x) (hy : S.Valid y) (hz : S.Valid z)
    (w : ∀ i, WW.Weave (x i) (y i)) (r : ∀ i, WW.Weave (y i) (z i)) :
    S.weaveMap (fun i => (w i).trans (r i)) = S.weaveMap w ≫ S.weaveMap r :=
  ((S.weave hx hz _).eval0_eq ((S.weave hx hy w).comp0 (S.weave hy hz r))
    (by simp [WW.Weave.mat_trans])).trans
    ((S.weave hx hy w).has.eval0_comp (S.weave hy hz r).has)

def weaveIso (hx : S.Valid x) (hy : S.Valid y) (w : ∀ i, WW.Weave (x i) (y i)) :
    S.X x ≅ S.X y where
  hom := S.weaveMap w
  inv := S.weaveMap (fun i => (w i).symm)
  hom_inv_id := by rw [← S.weaveMap_trans hx hy hx]; simp [S.weaveMap_refl hx]
  inv_hom_id := by rw [← S.weaveMap_trans hy hx hy]; simp [S.weaveMap_refl hy]

end Station
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
