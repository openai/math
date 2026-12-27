module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Slant.Floor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Visit

/-!
# Detecting by the first visible cell
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Slant

open Plate Dia CategoryTheory

open scoped Classical

open Common Function

variable (k : ℕ) {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth) (x : R →+* Qbar)
variable {D E : Dia (VI R)} {d n t : ℤ}

abbrev high (n : ℤ) (D : Dia (VI R)) := (vista k a ha x D).slice n
abbrev release (n : ℤ) (D : Dia (VI R)) (d : ℤ) :
    high k a ha x n (tail D d) →ₗ[ℚ] high k a ha x n D :=
  (visit k a ha x (exit D d)).sliceQ _

/-- An "eye" per possible leading cell: on classes from the tail, reading there
recovers restriction of a tail representative; elsewhere can be arbitrary. -/
structure Detector (n : ℤ) (D : Dia (VI R)) where
  eye (i : D.I) : high k a ha x n D →ₗ[ℚ] vista k a ha x (of (D.X i))
  deg i z : (vista k a ha x (of (D.X i))).Deg (n + -(D.deg i)) (eye i z)
  leading (i) {d} (h : D.deg i = d) (z) :
    eye i (release k a ha x n D d z) = visit k a ha x (hit i h) z.val

lemma detectors (h : ∀ i, (vista k a ha x (Strict D (D.deg i)).low).Vanishes (n-1)) :
    Nonempty (Detector k a ha x n D) := by
  have v (i) : Injective (release k a ha x n D (D.deg i)) := by
    obtain ⟨_,s⟩ := visit_ses k a ha x (Strict D (D.deg i)).ses
    exact DG.injective_sliceMap_of_exact s.left (h i) n (add_zero _)
  choose r hr using fun i =>
    LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr (v i))
  let f := fun i => visit k a ha x (hit (D := D) i rfl)
  exact ⟨{
    eye i := AddMonoidHom.toRatLinearMap ((f i).toAddMonoidHom.comp
      (AddSubgroup.subtype _)) ∘ₗ r i
    deg i z := (f i).deg (r i z).2
    leading i d h z := by
      subst d
      exact congrArg (fun u => f i u.val) (DFunLike.congr_fun (hr i) z) }⟩

lemma visit_neg (f : D.Hom E t) (z) :
    visit k a ha x (-f) z = -visit k a ha x f z :=
  map_neg (visitAt ..) f

lemma visit_empty (h : ∀ _ : D.I, False) (z : vista k a ha x D) : z = 0 := by
  rw [← visit_id k a ha x D z,
    show D.id = 0 from Hom.ext (funext (fun i => (h i).elim)),visit_zero]

variable {k a ha x}

private lemma released (z : high k a ha x n D)
    (h : visit k a ha x (Strict D d).ι z.val = 0) :
    ∃ y, release k a ha x n D d y = z := by
  obtain ⟨_,s⟩ := visit_ses k a ha x (Strict D d).ses
  exact ((DG.exact_iff_slice.mp s.middle n) z).mp (Subtype.ext h)

private lemma full (lo : Floor D d) (z : high k a ha x n D) :
    ∃ y, release k a ha x n D d y = z :=
  released z (visit_empty (D := (Strict D d).low) _ _ _ _ (fun i => not_lt_of_ge (lo i.val) i.property) _)

/-- The eyes jointly detect. For an invisible class we lift to the tail
starting at t by induction on t. -/
lemma Detector.detect (r : Detector k a ha x n D)
    (z) (h : ∀ i, r.eye i z = 0) : z = 0 := by
  obtain ⟨m,lo⟩ := Finite.exists_ge D.deg
  have lift (t) (le : m ≤ t) : ∃ y, release k a ha x n D t y = z := by
    induction t,le using Int.leInduction with
    | base => exact full lo z
    | succ t _ ih =>
      obtain ⟨y,rfl⟩ := ih
      apply released
      change visit _ _ _ _ _ (visit _ _ _ _ _ y.val) = 0
      rw [← visit_post]
      refine floor_induction (baseTail D t) (d:=t) (fun i => ?_) (by omega)
        (fun g => visit k a ha x g y.val = 0) (fun j e f => ?_)
        (visit_zero ..) (fun _ _ a b => by rw [visit_add,a,b,add_zero])
        (fun _ a => by rw [visit_neg,a,neg_zero]) _
      · exact Int.le_of_lt_add_one i.property
      · have v : visit k a ha x (peg (baseTail D t) j e) y.val = 0 :=
          (r.leading j.val e y).symm.trans (h j.val)
        rw [visit_rez,visit_seq,v,map_zero]
  obtain ⟨u,hi⟩ := Finite.exists_le D.deg
  obtain ⟨y,rfl⟩ := lift (max m (u+1)) (le_max_left ..)
  have hz : y = 0 := Subtype.ext (visit_empty (D := tail D (max m (u+1))) _ _ _ _ (fun i =>
    i.property (((hi i.val).trans_lt (lt_add_one _)).trans_le (le_max_right ..))) _)
  rw [hz,map_zero]

lemma Detector.eye_min (r : Detector k a ha x n D)
    (lo : Floor D d) (i) (e : D.deg i = d) (z) :
    r.eye i z = visit k a ha x (peg lo i e) z.val := by
  obtain ⟨y,rfl⟩ := full lo z
  rw [r.leading _ e]
  change _ = visit _ _ _ _ _ (visit _ _ _ _ _ y.val)
  rw [← visit_post]
  have m : peg lo i e ≫ᵈ exit D d = hit i e := by
    apply Hom.ext; funext j
    have u := (hitCell i e).property
    rw [Hom.mat_post,DMat.seq_apply,peg_mat,Word.single_bind,peg_mat,
      Stable.mat_π,DMat.subOut_pos _ u,Word.map_single,Category.id_comp]
    rfl
  rw [m]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Slant
