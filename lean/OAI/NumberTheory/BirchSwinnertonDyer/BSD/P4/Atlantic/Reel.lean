module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.AtlanticSplit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.BandEquiv


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Atlantic


open Depth Depth.RCat Filter Topology
open Wide Laurent

variable {V : Type} {o : V} {h : V → ℝ}
  {C : Type*} [Category* C] [Preadditive C] [RankCat C] {T : TameSys C}
  [T.Law] [T.RankComplete] [T.AllObj] [T.AllMap] {P : Pack C} [T.Packs P]
variable {A B D : Atlantic o h T P} {R : C}

variable [Nontrivial V]

/-- A strict epic. -/
structure Reel (A B : Atlantic o h T P) where
  r : A.wide ⟶ B.wide
  epic : Epic r
  tame : MapTame T h (fun _ : Unit => 0) (fun _ => r)
  split : Epic.Tame T h (fun _ : Unit => 0) (fun _ => epic)

namespace Reel

open G
variable (q : Reel A B)

omit [T.AllObj] [T.AllMap] [Nontrivial V] in
-- Keep the hypotheses for uniformity in this API (including `trim` and its split arrows).
lemma lifts [T.AllObj] [T.AllMap] {P : Pack C} [T.Packs P] {A B : Atlantic o h T P}
    [Nontrivial V] (q : Reel A B) : Lifts A B q.r := .of_one q.tame q.epic.fits

abbrev trim : A ⟶ B := ofSmooth A B q.r q.lifts

def reel (v : V) : SplitEpi (q.trim.localMap v) :=
  ofSmooth_local_split q.split q.tame v

def reelΓ (s : Finset V) (a : Pole V) (hs : o ∈ s) : SplitEpi (q.trim.actΓ s a a hs) :=
  ofSmooth_actΓ_split q.split q.tame s a hs

def reelY (s : Finset V) (a : Pole V) (hs : o ∈ s) : SplitEpi (q.trim.actY s a a hs) :=
  ofSmooth_actY_split q.split q.tame s a hs

lemma strict (v : V) : (q.trim.localMap v).mat.Drop 0 :=
  (q.epic.fits v).laurent_drop ..

lemma reel_drop (v : V) : (q.reel v).section_.mat.Drop 0 :=
  q.epic.laurent_drop ..

/-- Kernel containment on global points. -/
def Grips (f : A ⟶ D) : Prop :=
  ∀ {R : C} (x : A.G R), act q.trim x = 0 → act f x = 0

lemma off (s : Finset V) (a : Pole V) : q.trim.AllowsOff s a a :=
  fun v _ _ => (q.epic.fits v).refl _

section

variable (v : V) (k : ℤ) (x : (RCat.core T .L).obj R ⟶ A.LA v)
  (hx : Point.rate k (Point.of x) = 0) (kill : x ≫ q.trim.localMap v = 0)
include hx kill

private lemma kernel_prefix (l : ℤ) :
    ∃ y : A.G R, act q.trim y = 0 ∧ Point.rate l (localAt v y - Point.of x) = 0 := by
  let t := LiftBump.build q.epic.ceil v k l
  have ha := q.epic.x.trans t.hb
  have hb := q.epic.y.trans t.hb
  let u := A.interpolate v l ha t.kl.le (t.split A.frame q.epic.x).right x
  let w := u ≫ q.r.onE ha hb (q.epic.fits.refl _)
  let y := plant A ha u
  have same : Point.rate l (localAt v y - Point.of x) = 0 := A.rate_interpolate _ _ _ _ _ _ hx
  have more : act q.trim y = plant B hb w := act_plant ..
  have low : w ≫ t.read B.wide q.epic.y = 0 := by
    have e := Point.rate_post (localAt v y - Point.of x)
      ((q.strict v).allows (k:=l) (l:=l) (by simp))
    rw [same,map_sub, Point.post_of, kill,map_zero, sub_zero, ← localAt_act,more,
      B.rate_plant _ t.kl.le] at e
    exact (RankCat.rk_eq_zero _).mp (le_antisymm e (RankCat.rk_nonneg _))
  let z := w ≫ (t.split B.frame q.epic.y).r
  have ze : z ≫ B.wide.inc (q.epic.y.trans t.ha) t.step.le = w := by
    rw [Category.assoc]
    exact (t.split ..).factor_i _ low
  let z' := z ≫ (q.epic.split t.ha).section_
  refine ⟨y - plant A (q.epic.x.trans t.ha) z', ?_, ?_⟩
  · rw [map_sub,more,trim,act_plant q.lifts _ (q.epic.y.trans t.ha) (q.epic.fits.refl _),
      Category.assoc,(q.epic.split ..).id, Category.comp_id, ← ze,plant_inc,sub_self]
  · rw [Point.rate_sub_zero_iff] at same ⊢
    rw [map_sub,map_sub,same,(Point.rate_zero_iff ..).mp (A.zero_plant _ _ t.l_le _),sub_zero]

lemma kill_local {f : A ⟶ D} (g : q.Grips f) :
    x ≫ f.localMap v = 0 := by
  choose y z e using q.kernel_prefix v k x hx kill
  have t : Tendsto (fun l => localAt v (y l)) atTop (𝓝 (Point.of x)) := by
    rw [← tendsto_sub_nhds_zero_iff,Point.tendsto_zero]
    intro i
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop i] with l h
    exact (Point.rate_nonneg ..).antisymm ((Point.rate_mono _ h).trans (e l).le)
  apply Point.of_injective
  rw [map_zero, ← Point.post_of]
  exact (isClosed_eq (Point.continuous_post _) continuous_const).mem_of_tendsto t
    (.of_forall fun l => by simp only [_root_.Set.mem_ofPred_eq, ← localAt_act, g _ (z l),map_zero])

end

lemma reel_local {f : A ⟶ D} (g : q.Grips f) (v : V) :
    q.trim.localMap v ≫ (q.reel v).section_ ≫ f.localMap v = f.localMap v := by
  apply ιCore_ext
  intro (k : ℤ)
  rw [← Category.assoc _ _ (f.localMap v), ← Category.assoc _ _ (f.localMap v),
    ← sub_eq_zero, ← Preadditive.sub_comp]
  refine q.kill_local v k _ ?_ ?_ g
  · let x := Point.of ((A.LA v).ιCore k)
    have z : Point.rate k x = 0 := by
      rw [Point.rate_zero_iff,Point.post_of, (A.LA v).ιCore_mask_zero ((A.LA v).lt k) (lt_irrefl _),map_zero]
    have e : Point.rate k (Point.post (q.reel v).section_ (Point.post (q.trim.localMap v) x)) = 0 :=
      le_antisymm
        ((Point.rate_post _ ((q.reel_drop v).allows (k:=k) (by simp))).trans
          ((Point.rate_post _ ((q.strict v).allows (k:=k) (by simp))).trans z.le))
        (Point.rate_nonneg ..)
    rw [Point.rate_zero_iff] at z e
    rw [map_sub,Point.rate_sub_zero_iff,← Point.post_of, Point.post_comp,e,z]
  · rw [Preadditive.sub_comp,Category.assoc, Category.assoc, (q.reel v).id,Category.comp_id,sub_self]

lemma lift {f : A ⟶ D} (g : q.Grips f) : ∃ t : B ⟶ D, q.trim ≫ t = f := by
  let lm v := (q.reel v).section_ ≫ f.localMap v
  have fin (v : V) (hv : v ≠ o) : ∃ m : B.band v ⟶ D.band v,
      (lm v).mat = (m.laurent (B.coords.band v) (D.coords.band v)).mat := by
    obtain ⟨r,e⟩ := Band.Hom.laurent_surjective (B.coords.band v) (A.coords.band v)
      (q.epic.laurent A.frame B.frame A.coords B.coords v).section_
    refine ⟨r ≫ f.finiteMap v hv, ?_⟩
    dsimp only at e
    unfold lm
    rw [MatSystem.mat_comp,f.match_local v hv, ← Band.Hom.laurent_comp _ _ (A.coords.band v),e]
    rfl
  choose r m using fin
  have all v : q.trim.localMap v ≫ lm v = f.localMap v := q.reel_local g v
  refine ⟨⟨lm,r,m,?_,?_⟩,hom_ext all⟩
  · filter_upwards [f.almost] with v p
    intro hv
    have h : (f.localMap v).mat.Allows 0 0 := (f.finite_allows hv).mp (by simpa using p hv)
    have b : (lm v).mat.Allows 0 0 := ((q.reel_drop v).allows (by simp)).comp h
    rw [m v hv] at b
    simpa using (Band.Hom.laurent_allows ..).mp b
  · filter_upwards [f.large] with s p
    intro hs
    have : Epi (q.trim.actΓ s 0 0 hs) := (q.reelΓ s 0 hs).epi
    rw [Preserves, ← cancel_epi (q.trim.actΓ s 0 0 hs), Hom.actΓ_incl_assoc hs (q.off ..),
      Limits.comp_zero, Hom.locals, localSum_comp_assoc,funext all]
    exact p hs

lemma epi : Epi q.trim := by
  refine ⟨fun f g e => hom_ext fun v => ?_⟩
  have : Epi (q.trim.localMap v) := (q.reel v).epi
  rw [← cancel_epi (q.trim.localMap v), ← Hom.localMap_comp, e, Hom.localMap_comp]

variable {f : A ⟶ D} {t : B ⟶ D} (e : q.trim ≫ t = f)
include e

lemma lift_allows {v : V} (hv : v ≠ o) {k l} :
    (t.finiteMap v hv).Allows k l ↔ (f.finiteMap v hv).Allows k l := by
  rw [← e, Hom.finiteMap_comp]
  refine ⟨fun h => ((q.epic.fits v).refl _).comp h,fun h => ?_⟩
  obtain ⟨i,a⟩ := (t.finiteMap v hv).low k
  obtain ⟨j,b⟩ := (t.finiteMap v hv).high l
  let r := (q.trim.finiteMap v hv).app ((q.epic.fits v).refl k) ((q.epic.fits v).refl j)
  have : Epi r := (q.epic.band B.frame v k j).epi
  rw [← Band.Hom.app_eq_zero _ a b, ← cancel_epi r, Band.Hom.app_app,
    Limits.comp_zero,Band.Hom.app_eq_zero]
  exact h

lemma lift_local (v : V) :
    t.localMap v = (q.reel v).section_ ≫ f.localMap v := by
  rw [← e,Hom.localMap_comp,(q.reel v).id_assoc]

lemma lift_Γ (s : Finset V) (a b : Pole V) (hs : o ∈ s) :
    t.actΓ s a b hs = (q.reelΓ s a hs).section_ ≫ f.actΓ s a b hs := by
  rw [← e, ← Hom.actΓ_comp _ hs (q.off s a), (q.reelΓ ..).id_assoc]

lemma lift_Y (s : Finset V) (a b : Pole V) (hs : o ∈ s) (u : f.AllowsOff s a b) :
    t.actY s a b hs = (q.reelY s a hs).section_ ≫ f.actY s a b hs := by
  have ut : t.AllowsOff s a b := fun _ hv h => (q.lift_allows e h).mpr (u hv h)
  rw [← e, ← Hom.actY_comp a hs ut, (q.reelY ..).id_assoc]

end Reel
end BSD.P4.Atlantic

end OAI.NumberTheory.BirchSwinnertonDyer
