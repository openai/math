module

public import OAI.NumberTheory.Langlands.AG.Wing.Fire
public import OAI.NumberTheory.Langlands.PerfectionPullback
public import OAI.NumberTheory.Langlands.AG.Limits

/-! # Special-fiber footprints of the wings -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Wing

open Langlands
open QC

variable {k : Type} [CommRing k] {X Z T : Space k} {ι : Type}
open QIdeal Space perfection

variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]


lemma mono_perfect (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    [IsPerfect p X] [IsPerfect p T] (f : X ⟶ T)
    (h : ∀ ⦃W : Space k⦄ [IsPerfect p W] (a b : W ⟶ X), a ≫ f = b ≫ f → a = b) :
    Mono f := by
  let e := pb.isPullback f f
  have := e.isPerfect p
  constructor
  intro _ a b hab
  exact (e.lift_fst a b hab).symm.trans <|
    (congrArg (e.lift a b hab ≫ ·) (h _ _ e.w)).trans (e.lift_snd _ _ _)

namespace Fire

variable {u : Stem X ι} {F : Fire p u T}

/-- Special footprint: special atlas is the perfected scalar locus. -/
structure Foot (F : Fire p u T) : Prop where
  total : IsPerfect p T
  mono : Mono F.sp
  lift : ∀ ⦃Z : Space k⦄ [IsPerfect p Z] (f : Z ⟶ T), F.δ.pull f = 0 → ∃ g, g ≫ F.sp = f

namespace Foot

variable (h : F.Foot)
include h

lemma mono_rs : Mono F.rs := by
  have := h.mono
  refine mono_perfect p _ ?_
  intro W _ a b e
  apply perfection.hom_ext p
  apply u.extS
  · have : a ≫ u.s.perfection p = b ≫ u.s.perfection p :=
      (cancel_mono F.sp).mp (congrArg (· ≫ F.π) e)
    exact congrArg (· ≫ proj p _) this
  · exact ((F.rs_v_pull a).symm.trans (e ▸ F.rs_v_pull b)).of_pad

lemma mono_ctr : Mono (u.c.perfection p ≫ F.sp) := by
  have := h.mono
  have := h.total
  refine mono_perfect p _ ?_
  intro W _ a b e
  rw [← Category.assoc, ← Category.assoc, cancel_mono] at e
  apply perfection.hom_ext p
  exact (cancel_mono u.c).mp (congrArg (· ≫ proj p _) e)

lemma mono_rq : Mono F.rq := by
  have := h.mono_ctr
  refine mono_perfect p _ ?_
  intro W _ a b e
  apply perfection.hom_ext p
  apply Coords.ext
  · have : a ≫ u.q.perfection p = b ≫ u.q.perfection p :=
      (cancel_mono (u.c.perfection p ≫ F.sp)).mp (congrArg (· ≫ F.π) e)
    exact congrArg (· ≫ proj p _) this
  · change (F.v.pull (a ≫ F.rq)).Same (F.v.pull (b ≫ F.rq))
    rw [e]

variable [IsPerfect p Z]

lemma factors_rs (f : Z ⟶ F.Y) :
    (∃ g, g ≫ F.rs = f) ↔ F.b.pull f = 0 := by
  constructor
  · rintro ⟨g,rfl⟩
    exact congrArg (Sec.pull g) F.rs_b
  intro hb
  obtain ⟨z,hz⟩ := h.lift (f ≫ F.π) (by
    change (F.δ.pull F.π).pull f = 0
    rw [← F.eb]
    change Sec.map ((QC.pull f).map F.e) (F.b.pull f) = 0
    rw [hb, Sec.map_zero_sec])
  let a := (F.v.pull f).drop hb
  let d : a.L.sheaf ⟶ unit Z := (QC.pull f).map F.e
  have hf (i) : Sec.map d (a.v i) = (u.x i).pull (z ≫ proj p X) := by
    rw [← F.some_pull, hz]
    exact congrArg (Sec.pull f) (F.fac (some i))
  let g := homLift p (u.liftS _ a d hf)
  have hpg : g ≫ u.s.perfection p = z := perfection.hom_ext p rfl
  refine ⟨g,F.ext ?_ ?_⟩
  · rw [Category.assoc, F.rs_π, ← Category.assoc, hpg, hz]
  · exact (F.rs_v_pull g).trans <| (u.liftS_v _ _ _ hf).pad.trans ((F.v.pull f).drop_pad hb)

lemma factors_ctr (f : Z ⟶ T) :
    (∃ g, g ≫ u.c.perfection p ≫ F.sp = f) ↔ ∀ i, (F.w.x i).pull f = 0 := by
  constructor
  · rintro ⟨g,rfl⟩ i
    exact congrArg (Sec.pull (g ≫ F.csp)) (F.w.x_c i)
  intro hz
  obtain ⟨z,rfl⟩ := h.lift f (hz none)
  let g := homLift p (u.liftC (z ≫ proj p X) fun i => by rw [← F.some_pull, hz]; rfl)
  have : g ≫ u.c.perfection p = z := perfection.hom_ext p rfl
  exact ⟨g,by rw [← Category.assoc, this]⟩

lemma rq_isPullback :
    IsPullback F.rq (u.q.perfection p) F.π (u.c.perfection p ≫ F.sp) := by
  let pb := pb.isPullback F.π (u.c.perfection p ≫ F.sp)
  have := h.total
  have := pb.isPerfect p
  have := h.mono_rq
  let f := Space.pb.fst F.π (u.c.perfection p ≫ F.sp)
  let b := Space.pb.snd F.π (u.c.perfection p ≫ F.sp)
  let g := homLift p ((F.v.pull f).map (b ≫ proj p _))
  have gb : g ≫ u.q.perfection p = b := perfection.hom_ext p rfl
  have gf : g ≫ F.rq = f := by
    refine F.ext ?_ ?_
    swap
    · change ((F.v.pull F.rq).pull g).Same _
      rw [F.rq_v]
      exact (F.v.pull f).univ_map (b ≫ proj p _)
    rw [Category.assoc, F.rq_π, ← Category.assoc, gb]
    exact pb.w.symm
  refine .mk' F.rq_π (fun _ _ _ h _ => (cancel_mono F.rq).mp h) ?_

  intro W l r e
  exact ⟨pb.lift l r e ≫ g,
    by rw [Category.assoc, gf]; exact pb.lift_fst ..,
    by rw [Category.assoc, gb]; exact pb.lift_snd ..⟩

lemma diamond_isPullback :
    IsPullback (u.ds.perfection p) (u.dq.perfection p) F.rs F.rq := by
  refine .of_bot ?_ F.diamond h.rq_isPullback
  rw [← Hom.perfection_comp, u.dq_q, F.rs_π]
  have := h.mono
  let d := u.ds_isPullback.perfection p
  refine .mk' ?_ (fun _ _ _ => d.hom_ext) ?_
  · rw [← Category.assoc, ← Category.assoc, d.w]
  · intro W a b e
    rw [← Category.assoc, ← Category.assoc, cancel_mono] at e
    exact ⟨d.lift a b e,d.lift_fst ..,d.lift_snd ..⟩

end Foot

lemma ideal_stamp (F : Fire p u T) : F.stamp.ideal = F.w.ideal.pull F.π :=
  congrArg (QIdeal.pull · (proj p _)) F.w.ideal_stamp

end Fire
end OAI.NumberTheory.Langlands.AG.Wing
