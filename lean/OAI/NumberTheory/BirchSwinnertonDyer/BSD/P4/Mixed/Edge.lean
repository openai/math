module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Rod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Bench
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.On
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SheetSize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectSensors


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed
open P2 Log _root_.CategoryTheory CategoryTheory Category Limits Preadditive
open _root_.CategoryTheory.Subobject CategoryTheory.Subobject

variable {R : Realization} [R.World]
  {α : Type} {r : Reel α} {a b c : UW} {s : Rod a b c}

private lemma Test.In.detect {u : Test R} {z : ℝ} {X} {x : X ⟶ u.reel c.ι}
    (h : u.In c x)
    (l : (u.r.w c).margin Letter.hi () ≤ z) (k : z ≤ u.r.t)
    (e : x ≫ u.eye.map (u.r.crop R c.ι z) = 0) :
    x = 0 := by
  let v : Test R := { u with r.t := z }
  have shrink : u.slide c ≫ u.eye.map (u.r.crop R c.ι z) = v.slide c := by
    rw [Test.slide,Seed.peek,u.atPane.eq,Test.slide,Seed.peek,v.atPane.eq]
    unfold Test.eye Band.crop
    erw [R.eye_crop_move _ _ _ _ le_rfl]
    refine u.room.roll_shrink (u.r.w c) (D := u.r.D) (s := u.r.s) ?_ k
    rw [← u.dover]; exact P3.Odd.Backdrop.loads _ _
  rw [← image_eq_bot_iff,← le_bot_iff]
  refine (le_inf h (image_le_kernel_iff.mpr e)).trans ?_
  erw [u.plate, ← push_pull, ← kernel_comp, shrink,
    kernel_eq_bot_iff.mpr (v.mono_slide l),push_bot]

private lemma vanish (s : Rod a b c) (y : Tape R r b) (j : α)
    (l : ((r.band j).w c).margin Letter.hi () ≤ r.z₁ j)
    (k : r.z₁ j ≤ r.z j) :
    r.mat R s.i.matrix j ≫ y.f j ≫ r.mat R s.p.matrix j = 0 := by
  let i : Matrix b.ι a.ι ℤ := s.i.matrix
  let p : Matrix c.ι b.ι ℤ := s.p.matrix
  change r.mat R i j ≫ y.f j ≫ r.mat R p j = 0
  have e : p * i = 0 := s.split.some.zero
  refine R.joint_eye ⟨2,Nat.prime_two⟩ _ _ fun n => ?_
  let u := r.test R j ⟨2,Nat.prime_two⟩ n
  rw [Functor.map_zero]
  apply Test.In.detect (u := u) _ l k
  · change _ ≫ (R.eye _ _).map (r.short R c.ι j) = 0
    rw [← Functor.map_comp,assoc,assoc,r.mat_short,← assoc (y.f _),y.keep,
      ← r.mat_short,r.mat_comp_assoc,e,r.mat_zero,zero_comp,Functor.map_zero]
  · rw [Functor.map_comp,Functor.map_comp]
    exact ((y.on ..).map _ s.p).pre _

private lemma tape (a : UW) (y : Tape R r b)
    (i : Matrix b.ι a.ι ℤ) (f : Matrix a.ι b.ι ℤ) (e : f * i = 1)
    (test : ∀ j p n, let u := r.test R j p n
                     let w := (u.mat i ≫ y.see j p n) ≫ u.mat f
                     u.In a w ∧ u.Holds a w) :
    ∃ x : Tape R r a, x.f = fun j => (r.mat R i j ≫ y.f j) ≫ r.mat R f j := by
  refine Tape.make _ _ (((r.mat_tidy ..).comp y.tidy).comp (r.mat_tidy ..))
    (fun j => ?_) (fun j => ?_) (fun j p n => ?_)
  · rw [assoc,assoc,r.mat_short,← assoc (y.f _),y.keep,
      ← r.mat_short,r.mat_comp_assoc,e,r.mat_one,id_comp]
  · rw [assoc _ (y.f j),r.trunc_mat_assoc,← assoc _ (y.f _),y.tail]
  · rw [Functor.map_comp,Functor.map_comp]; exact test j p n

private lemma descend (fit : s.Fit R α r) (y : Tape R r b)
    (zero : ∀ j, r.mat R s.i.matrix j ≫ y.f j ≫ r.mat R s.p.matrix j = 0) :
    ∃ (x : Tape R r a) (z : Tape R r c),
      x.Plays y s.i.matrix ∧ y.Plays z s.p.matrix := by
  let i : Matrix b.ι a.ι ℤ := s.i.matrix
  let p : Matrix c.ι b.ι ℤ := s.p.matrix
  change ∀ j, r.mat R i j ≫ y.f j ≫ r.mat R p j = 0 at zero
  obtain ⟨d⟩ : Nonempty (Matrix.Splitting i p) := s.split
  have unit (j) :
      r.mat R d.r j ≫ r.mat R i j + r.mat R p j ≫ r.mat R d.s j = 𝟙 _ := by
    rw [r.mat_comp,r.mat_comp,← r.mat_add,d.id,r.mat_one]
  have left (j) : ((r.mat R i j ≫ y.f j) ≫ r.mat R d.r j) ≫ r.mat R i j =
      r.mat R i j ≫ y.f j := by
    conv_rhs =>
      rw [← comp_id (r.mat _ _ _ ≫ _), ← unit j, comp_add,
        ← assoc,← assoc _ (r.mat R p j),assoc _ (y.f j) (r.mat R p j),zero,zero_comp,add_zero]
  have right (j) : y.f j ≫ r.mat R p j =
      r.mat R p j ≫ (r.mat R d.s j ≫ y.f j) ≫ r.mat R p j := by
    conv_lhs =>
      rw [← id_comp (y.f j ≫ _), ← unit j, add_comp,assoc,zero,comp_zero,zero_add,assoc,
        ← assoc _ (y.f j)]
  have A : ∃ x : Tape R r a, x.f = fun j => (r.mat R i j ≫ y.f j) ≫ r.mat R d.r j := by
    refine tape a y i d.r d.ri ?_
    intro j ℓ n u w
    constructor
    · refine ((fit j ℓ n).returnLeft d ((y.on ..).pre _) ?_).1
      simpa only [Functor.map_comp,Functor.map_zero,assoc] using
        congrArg u.eye.map (zero j)
    · intro X x h
      dsimp only [w]
      rw [← assoc,← assoc,y.holds _ _ _ _ (h.map _ s.i),assoc,u.mat_comp,d.ri,u.mat_one,comp_id]
  have C : ∃ z : Tape R r c, z.f = fun j => (r.mat R d.s j ≫ y.f j) ≫ r.mat R p j := by
    refine tape c y d.s p d.ps ?_
    intro j ℓ n u w
    constructor
    · exact ((y.on ..).pre _).map _ s.p
    · have e : y.see j ℓ n ≫ u.mat p = u.mat p ≫ w := by
        simpa only [Functor.map_comp] using congrArg u.eye.map (right j)
      have surj : imageSubobject (y.see j ℓ n ≫ u.mat p) = u.V c := by
        rw [image_comp,Tape.see,y.range]; exact (fit ..).surj
      rw [Test.holds_iff,← surj,image_le_kernel_iff,comp_sub,comp_id,
        assoc, ← e, ← assoc,y.holds _ _ _ _ (y.on ..),sub_self]

  obtain ⟨x,h⟩ := A
  obtain ⟨z,k⟩ := C
  exact ⟨x,z,fun j => by rw [h]; exact left j,
    fun j => by rw [k]; exact right j⟩

/-- Restrict and descend *this* tape. -/
private lemma edge {A B C : Primary}
    (s : Rod (.plus A) (.plus B) (.plus C))
    (weight : C.obj.DRWeights 0 0)
    (fit : s.Fit R α r)
    (l : ∀ j, 0 ≤ r.z₁ j) (k : ∀ j, r.z₁ j ≤ r.z j)
    (y : Tape R r (.plus B)) :
    ∃ (x : Tape R r (.plus A)) (z : Tape R r (.plus C)),
      x.Plays y s.i.matrix ∧ y.Plays z s.p.matrix := by
  have l' (j) : ((r.band j).w (.plus C)).margin Letter.hi () ≤ r.z₁ j := by
    simpa [Band.w,UW.plus,twig,Primary.hi,weight] using l j
  exact descend fit y (fun j => vanish s y j (l' j) (k j))

public lemma Seeded.depth {M : ModelPlan} {lo hi : ℝ} {A B C : Primary}
    (h : Seeded M lo hi (Solo R (.plus B)))
    (s : Rod (.plus A) (.plus B) (.plus C))
    (weight : C.obj.DRWeights 0 0) (nn : 0 ≤ lo) :
    Seeded M lo hi (s.Suite R) := by
  have good : s.Good := ⟨_,_,B.height_spec,.inl weight⟩
  refine ⟨h.1,(h.2.and (good.sensor R).wide).mono (fun t ⟨ht,fit⟩ v => ?_)⟩
  obtain ⟨y⟩ := ht v
  let r := Bench.reel M v
  have n (j) : r.z₁ j = lo * Real.exp (r.c j) := v.near ..
  have f : r.Center t := v.center ..
  have l (j) : 0 ≤ r.z₁ j := by rw [n]; positivity
  have k (j) : r.z₁ j ≤ r.z j := by
    rw [n,f.far]
    exact mul_le_mul_of_nonneg_right (v.pair.trans v.high) (Real.exp_pos _).le
  obtain ⟨x,z,i,p⟩ := edge s weight (fit r f) l k y
  exact ⟨x,y,z,i,p⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed
