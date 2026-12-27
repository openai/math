module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Sewn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shuttle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components

/-!
# Ordinary descent for every wide wire

Mono descent for reading, then epi descent for fan, then mono descent
for padding.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
open P2 Log SharedCat Short _root_.CategoryTheory CategoryTheory Limits ShelfSpot
open scoped NNReal

universe u v w h

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞}
    {α β I : Type} {b : Budget α} [Finite I] [LinearOrder I]
    {S : Drapery.{u,v,w,h} R}
    (X : Dawn S.toHorizon) (C : Catalog R M n) {j : Job R M n b I S}
    {D E : OTb b I} {s t : Span b.u}

omit [Finite I] [LinearOrder I] in
private lemma scrub_split (H : Horizon.{u,v} R) (B : α → AxBlock ℝ I) (e : Fringe b)
    {x} {y : Seen R b B} {f : x ⟶ (Seen.reindex e.drop).obj y}
    (h : IsSplitEpi ((Seen.adj e.fiber).desc f)) :
    IsSplitEpi ((SensorPi.adj e.fiber).desc (Y := (H.scrub b B).obj y)
      (without_expected_type (H.scrub ..).map f)) := by
  let a := Seen.adj (R := R) (B := B) (b := b) e.fiber
  obtain ⟨g,l⟩ : ∃ g, a.sum (g ≫ f) = 𝟙 _ :=
    ⟨(Seen.reindex e.drop).map (section_ (a.desc f)) ≫ a.proj _,
      by rw [Category.assoc, ← a.sum_pre,a.sum_proj,IsSplitEpi.id]⟩
  have t := H.scrub_sum (g ≫ f)
  rw [l, CategoryTheory.Functor.map_id] at t
  erw [Functor.map_comp] at t
  exact IsSplitEpi.mk' ⟨(SensorPi.adj e.fiber).lift (without_expected_type (H.scrub ..).map g),
    by rw [BatchAdj.lift_desc]; exact t.symm⟩

namespace Job

variable (j)

abbrev badge (d : j.Wide D) (s) :
    Rig (X.sense b j.B) (j.web (mark j.x D s)) :=
  X.tint _ (d.pm_repr C s)

open Dawn in
lemma chime_badge (d : j.Wide D) (s) :
    (chime (badge X C j d s)).Same (j.pmark X C d s) :=
  X.echo_tint ..

lemma web_split {e : Fringe b} {A : OTb b I} {N : OTb e.top I} {y}
    (f : e.Fan y A N D) (a : j.Wide A) :
    IsSplitEpi ((SensorPi.adj e.fiber).desc (Y := j.web (wire D))
      (without_expected_type (j.pull e.drop).web.hop (wi f.ND))) := by
  have := a.split_inc f.AD
  exact without_expected_type scrub_split S.toHorizon j.B e
    ((j.p_tiling a f).split (fun s => inferInstanceAs (IsSplitMono ((Pi.eval _ s).map (j.p.hop (wi f.AD))))))

variable {j}

lemma Wide.web_detect (d : j.Wide D) (h : j.Detect D s) :
    IsSplitMono (j.web.hop (rd j.x D s)) := by
  have := d.p_split h
  exact inferInstanceAs (IsSplitMono ((S.scrub ..).map (j.p.hop (rd j.x D s))))

lemma Wide.web_inc (d : j.Wide D) (l : D ≤ E) :
    IsSplitMono (j.web.hop (wi l)) := by
  have := d.split_inc l
  exact inferInstanceAs (IsSplitMono ((S.scrub ..).map (j.p.hop (wi l))))

end Job

namespace Kit
open Dawn
variable {X C} (z : Kit X C j)

private lemma ground_detect (d : j.Wide D) (h : j.Detect D j.eye) :
    ∃ u : Rig (X.sense b j.B) (j.web (wire D)),
      (chime u).Same (z.near.tie d) :=
  (X.down b j.B).lesser (v := j.badge X C d j.eye) (d.web_detect h)
    ((z.read_lsm d z.long h).replace (Rig.lIso_refl _) (j.chime_badge X C d _).symm)

variable {e : Fringe b} {A : OTb b I} {N : OTb e.top I} {y}
    (f : e.Fan y A N D) (a : j.Wide A)
    {w : Rig (X.sense e.top (j.pull e.drop).B) ((j.pull e.drop).web (wire N))}

lemma fan_cover (hw : (chime w).Same ((z.pull e.drop).near.tie (f.wideN a))) :
    Rig.Cover (S.adj e.expBatch) (x := (S.size.echo b).obj (j.web (wire D)))
      (chime w)
      ((z.near.tie (D := D) (f.wideD a)).push (X.mate b j.B e.drop))
      (without_expected_type (S.size.echo e.top).map ((j.pull e.drop).web.hop (wi f.ND))) :=
  (z.cover f a).replace hw.symm (Rig.lIso_refl _)

private lemma ground_null (d : j.Wide D) (n : D.Null) :
    ∃ u : Rig (X.sense b j.B) (j.web (wire D)),
      (chime u).Same (z.near.tie d) := by
  obtain ⟨e, _, _, f, a, h⟩ := Job.Wide.fan d n
  obtain ⟨w,l⟩ := (z.pull e.drop).ground_detect (f.wideN a) h
  exact descend_weft e.expBatch (w := w) (z.fan_cover f a l) (j.web_split f a)

lemma ground (d : j.Wide D) :
    ∃ u : Rig (X.sense b j.B) (j.web (wire D)),
      (chime u).Same (z.near.tie d) :=
  let ⟨_,l,n,e⟩ := D.exists_null_ge_wideWith j.margin
  let ⟨u,h⟩ := z.ground_null e n
  (X.down b j.B).lesser (v := u) (d.web_inc l)
    ((z.near.rise d e l).replace (Rig.lIso_refl _) h.symm)

def patch : X.Patch j where
  tie d := (z.ground d).choose
  rise d e l :=
    have := X.echo_faithful b j.B
    (X.down b j.B).lsm (X.reflects b j.B)
      ((z.near.rise d e l).replace (z.ground d).choose_spec.symm (z.ground e).choose_spec.symm)

lemma chime_patch (z' : Kit X C j) (d : j.Wide D) :
    (chime (z.patch.tie d)).Same (z'.near.tie d) :=
  (z.ground d).choose_spec.same_trans (z.sewn z' d)

lemma patch_samples (p : j.Course C) (h : Slate j.c s.val) :
    z.patch.Samples C s := by
  have := X.echo_faithful b j.B
  refine ⟨fun d => d.pm_repr C _, ?_⟩
  intro D d
  obtain ⟨l,m,g⟩ := z.pixel_slate p d h
  have u := (z.chime_patch z d).symm
  have v := (j.chime_badge X C d s).symm
  exact ⟨(X.down b j.B).desc (l.replace u v),
    fun t => (X.down b j.B).lsm (X.reflects b j.B) ((m t).replace u v),
    fun t => (X.down b j.B).lse (X.reflects b j.B) ((g t).replace u v)⟩

lemma patch_matches (q : β → α) (z' : Kit X C (j.pull q)) :
    z.patch.Matches q z'.patch :=
  fun d => (X.down ..).same <|
    (((chime_pull (z.patch.tie d) q).symm.same_trans
      ((z.chime_patch z d).push_same (X.mate b j.B q))).same_trans
      (z.pull_near q d)).same_trans (z'.chime_patch (z.pull q) _).symm

include z in
lemma patch_splays (e : Fringe b) (z' : Kit X C (j.pull e.drop)) : X.Splays e z'.patch := by
  intro y A N D f a
  have d : j.Wide D := f.wideD a
  exact (cover_of_chime e.expBatch
      (z.fan_cover f a (z'.chime_patch (z.pull e.drop) _))
      (z.chime_patch z d)).replace
    (Rig.lIso_refl _) (z.patch_matches e.drop z' d)

end Kit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
