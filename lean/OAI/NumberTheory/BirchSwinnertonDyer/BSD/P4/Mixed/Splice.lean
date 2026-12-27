module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.On
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectSensors


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
namespace BSD.P4.Mixed
open P2 Log

public theorem splice {R : Realization} [R.World] {a b c : UW} {s : Rod a b c}
    {α : Type} {r : Reel α}
    (fit : s.Fit R α r) (lift : s.Lift R α r)
    (xa : Solo R a α r) (yc : Solo R c α r) :
    s.Suite R α r := by
  let i₀ : Matrix b.ι a.ι ℤ := s.i.matrix
  let p₀ : Matrix c.ι b.ι ℤ := s.p.matrix
  obtain ⟨d⟩ : Nonempty (Matrix.Splitting i₀ p₀) := s.split
  obtain ⟨x⟩ := xa
  obtain ⟨y⟩ := yc
  obtain ⟨h,th,oh⟩ := lift
  let g : r.path R b.ι b.ι :=
    fun j => r.mat R p₀ j ≫ y.f j ≫ h j
  let f : r.path R b.ι b.ι :=
    fun j => g j + (𝟙 _ - g j) ≫ r.mat R d.r j ≫ x.f j ≫ r.mat R i₀ j
  have push (j) :
      g j ≫ r.mat R p₀ j = r.mat R p₀ j ≫ y.f j := by
    refine R.joint_eye ⟨2,Nat.prime_two⟩ _ _ fun k => ?_
    simp only [g,Functor.map_comp,assoc]
    rw [← assoc _ _ ((R.eye _ _).map (r.mat R p₀ j))]
    exact congrArg (_ ≫ ·) (oh j _ k _ (y.on ..)).2

  suffices ∃ z : Tape R r b, z.f = f by
    obtain ⟨z,hz⟩ := this
    change ∃ (x : Tape R r a) (z : Tape R r b) (y : Tape R r c), x.Plays z i₀ ∧ z.Plays y p₀
    refine ⟨x,z,y,fun j => ?_,fun j => ?_⟩
    · have e : r.mat R i₀ j ≫ g j = 0 := by
        unfold g
        rw [r.mat_comp_assoc,d.zero,r.mat_zero,zero_comp]
      rw [hz]; unfold f
      rw [comp_add,e,zero_add,← assoc,comp_sub,comp_id,e,sub_zero,r.mat_comp_assoc,d.ri,
        r.mat_one,id_comp]
    · rw [hz]; unfold f
      simp only [add_comp,push,assoc,r.mat_comp,d.zero,r.mat_zero,comp_zero,add_zero]
  apply Tape.make
  · have tg : r.Tidy g := (r.mat_tidy R _).comp (y.tidy.comp th)
    exact tg.add (((r.clean R _).sub tg).comp ((r.mat_tidy R _).comp
      (x.tidy.comp (r.mat_tidy R _))))
  · intro j
    have e : ((𝟙 _ - g j) ≫ r.mat R p₀ j) ≫
        r.mat R d.s j ≫ r.short R b.ι j = 0 := by
      rw [sub_comp,id_comp,push,r.mat_short,sub_comp,assoc,
        ← assoc (y.f _),y.keep,sub_self]
    unfold f
    simp only [add_comp,assoc]
    rw [r.mat_short,← assoc (x.f _),x.keep,← r.mat_short]
    rw [← add_zero ((𝟙 _ - _) ≫ _), ← e,
      assoc (𝟙 _ - g j), ← comp_add, r.mat_comp_assoc,r.mat_comp_assoc,
      ← add_comp, ← r.mat_add, d.id,r.mat_one,id_comp,sub_comp,id_comp,add_sub_cancel]

  · intro j
    have tail : r.trunc R b.ι j ≫ g j = g j := by
      unfold g
      rw [r.trunc_mat_assoc,← assoc _ (y.f _),y.tail]
    unfold f
    rw [comp_add,tail,← assoc,comp_sub,comp_id,tail,sub_comp,sub_comp,id_comp,
      r.trunc_mat_assoc,← assoc _ (x.f _),x.tail]
  · intro j p k
    let u := r.test R j p k
    let v := u.eye.map (g j)
    have land : u.In b v := by
      simp only [v,g,Functor.map_comp]
      exact (oh j p k _ (y.on ..)).1.pre _
    simp only [f,Functor.map_add,Functor.map_comp,Functor.map_sub,(R.eye p k).map_id]
    constructor
    · exact land.add ((((x.on j p k).map b s.i).pre _).pre _)
    · intro _ t ht
      have e : v ≫ u.mat p₀ = u.mat p₀ ≫ y.see j p k := by
        simpa only [Functor.map_comp] using congrArg u.eye.map (push j)
      have w : u.In b (t ≫ (𝟙 _ - v)) := by
        rw [comp_sub,comp_id]
        exact ht.sub (land.pre _)
      have k0 : (t ≫ (𝟙 _ - v)) ≫ u.mat p₀ = 0 := by
        rw [comp_sub,comp_id,sub_comp,assoc,e,← assoc,
          y.holds _ _ _ _ (ht.map _ s.p),sub_self]
      obtain ⟨q,m⟩ := (fit j p k).returnLeft d w k0
      rw [comp_add,← assoc,← assoc,← assoc,x.holds _ _ _ _ q,m,
        comp_sub,comp_id,add_sub_cancel]

end BSD.P4.Mixed

end OAI.NumberTheory.BirchSwinnertonDyer
