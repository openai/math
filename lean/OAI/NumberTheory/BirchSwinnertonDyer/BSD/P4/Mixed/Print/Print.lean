module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Tape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Direct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Develop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Supplies.Supply
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.X
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectSensors

/-!
# Printing tapes

The germ certificate supplies the modeled projector.
Compare with the band slot via `Germ.viewer`. This gives
the integral projector with the desired test behavior.
It applies also to a certificate from the direct model of a word;
the short Betti restriction is split by upper inertia,
the middle detects by lower inertia.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Mixed.Print
open P2 P3 Log Germ SharedCat Short ShelfSpot

variable {R : Realization} [R.World]
variable {α : Type} {b : Budget α} {B : α → AxBlock ℝ Unit} {w : α → Wrd Unit}

/-! ## Projector of a certificate -/

section
variable {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n} {p : Boot C b B w} {d : Baton w}
    {x : OTb b Unit} {s m l : Cut (Ctrl b.u ℝ)}
    (c : Cert p d x s m l)

def lap : Pin R B w x l ⟶ Wire R B w x :=
  snip R B w x c.ml ≫ c.r

def flashback : Pin R B w x l ⟶ Pin R B w x l :=
  lap c ≫ read R B w x l

@[reassoc]
lemma lap_ret : read R B w x l ≫ lap c = 𝟙 _ := by
  rw [lap,read_snip_assoc,c.ret]

lemma flashback_idem : flashback c ≫ flashback c = flashback c := by
  rw [flashback,Category.assoc,lap_ret_assoc]

lemma flashback_short :
    flashback c ≫ snip R B w x (c.sm.trans c.ml) = snip R B w x (c.sm.trans c.ml) := by
  rw [flashback,Category.assoc,read_snip,lap,Category.assoc,c.short,snip_snip]

lemma flashback_lift : (p.rig x l).Lift (p.rig x l) (flashback c) :=
  ((p.lse_snip x c.ml).lift.comp c.lift_r).comp c.lift_long

end

variable {s m l : Cut (Ctrl b.u ℝ)}
variable {P : Ctrl b.u Pole} {u v v₁ v₂ : Ctrl b.u ℝ}

lemma play_inj {f g : filmRaw R B w u v ⟶ filmRaw R B w u v₁} (e : play f = play g) : f = g :=
  funext fun i => R.joint_eye ⟨2,Nat.prime_two⟩ _ _ (fun n => congrFun e (i, _, n))

lemma snap_unpack {X Y : House R b B} {f}
    (h : (snap X).Lift (snap Y) f) :
    ∃ g : X ⟶ Y, (House.observations R b B).map g = f := by
  obtain ⟨g,rfl⟩ := h
  refine ⟨(reps _).preimage g,?_⟩
  rw [← snap_ap,Functor.map_preimage]

public lemma record {z : α → Wrd Unit} (hw : Fixed w) (hz : Fixed z)
    {f : film R B w u v ⟶ film R B z u v}
    (h : (filmRig R B u v hw).Lift (filmRig R B u v hz) f) :
    ∃ g : filmRaw R B w u v ⟶ filmRaw R B z u v,
      R.plot.Tidy b (fun i => R.live (B i).s) g ∧ play g = f := by
  obtain ⟨⟨g,s,t⟩,rfl⟩ := snap_unpack h
  exact ⟨g,⟨(VP.good_iff_concrete (glass_concrete R B hw u v)
    (glass_concrete R B hz u v) _).mp t,s⟩,rfl⟩

omit [R.World] in
lemma seen_range {X Y : Ent R α} {f : X ⟶ Y} {g : Y ⟶ Y}
    (h : f ≫ g = f) {u : Y ⟶ X} (k : u ≫ f = g) (i) :
    imageSubobject (g i) = imageSubobject (f i) :=
  le_antisymm
    (by rw [← k]; exact imageSubobject_comp_le _ _)
    (by rw [← h]; exact imageSubobject_comp_le _ _)

lemma back_trim (le : v₂ ≤ v) :
    play (trimFilm R B w u v₂ u v) ≫ play (trimFilm R B w u v u v₂) = 𝟙 _ := by
  have t : trimFilm R B w u v₂ u v ≫ trimFilm R B w u v u v₂ = 𝟙 _ := by
    funext i
    exact (R.cropL_comp (fun _ h => ⟨h.1.1,h.1.2.trans_le (le i)⟩)).trans R.cropL_id
  rw [play_comp,t]
  exact (project R).map_id _

lemma projector {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n} {p : Boot C b B w}
    (hw : Fixed w) {d : Baton w}
    (h : Aligned P u v l) (hs : Aligned P u v₁ s) (hm : Aligned P u v₂ m)
    (le : v₂ ≤ v) (c : Cert p d (poleTw P) s m l) :
    ∃ f : filmRaw R B w u v ⟶ filmRaw R B w u v,
      R.plot.Tidy b (fun i => R.live (B i).s) f ∧
      f ≫ trimFilm R B w u v u v₁ = trimFilm R B w u v u v₁ ∧
      (trimFilm R B w u v u v₂ ≫ trimFilm R B w u v₂ u v) ≫ f = f ∧
      f ≫ f = f ∧
      ∀ i q n, imageSubobject ((R.eye q n).map (f i)) =
        R.plate ((B i).k ()) (w i) (P i) (u i) (v i) q n := by
  have eye := p.lIso_viewer hw h
  obtain ⟨f, tidy, eq⟩ := record hw hw <|
    eye.inv.comp (((flashback_lift c).after _).comp eye.hom)
  refine ⟨f, tidy, play_inj ?_, play_inj ?_, play_inj ?_, ?_⟩
  · rw [← play_comp, eq, Category.assoc, Category.assoc,
      viewer_trim _ _ _ _ hs (c.sm.trans c.ml), ← Functor.map_comp_assoc, flashback_short,
      ← viewer_trim _ _ _ h, Iso.inv_hom_id_assoc]
  · rw [← play_comp, ← play_comp, eq, flashback, lap,
      Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc]
    have pull : (viewer R B w h).inv ≫ (scrub R b B).map (snip R B w _ c.ml) =
        play (trimFilm R B w u v u v₂) ≫ (viewer R B w hm).inv := by
      rw [← cancel_mono (viewer R B w hm).hom, Category.assoc, Category.assoc,
        ← viewer_trim _ _ _ h, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [reassoc_of% pull, reassoc_of% back_trim le]
  · rw [← play_comp, eq, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      ← Functor.map_comp_assoc, flashback_idem]
  · intro i q n
    let w₀ := showWire R B w h
    have fix : w₀ ≫ play f = w₀ := by
      unfold w₀
      rw [eq, showWire, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc,
        flashback, lap_ret_assoc]
    have via : ((viewer R B w h).inv ≫ (scrub R b B).map (lap c)) ≫ w₀ = play f := by
      unfold w₀
      rw [eq, showWire, Category.assoc, ← Functor.map_comp_assoc, flashback]
    exact (seen_range fix via (i,q,n)).trans (image_showWire R B w h _)

/-! ## Using a direct model -/

@[expose] public section

abbrev word (r : Reel α) (a : UW) := fun i => a.focus () (r.c i)
abbrev fee (M : Model R) (a : UW) := (a.focus () 0).margin M.cost ()
abbrev height (r : Reel α) := iheft () r.h

structure Ready (M : Model R) (r : Reel α) (a : UW) : Prop where
  accepts : M.Accepts a
  ok : r.OK M.Allows (fee M a)

variable {M : Model R} {r : Reel α} {a : UW}

lemma fixed : Fixed (word r a) := ⟨a.ι, fun _ => rfl⟩

lemma bleach : ∀ j, (word r a j).All (WW.Bleaching () (r.c j)) := by
  simp [word, WW.Bleaching]; exact fun _ _ _ _ => trivial

namespace Ready

variable (q : Ready M r a)
include q

lemma direct : Direct M.catalog r.b r.B (word r a) :=
  ⟨ModelPlan.Valid.focus q.ok.light q.ok.blocks q.accepts (fun _ => ()) q.ok.lin⟩

lemma boot : Boot M.catalog r.b r.B (word r a) :=
  fixed.boot _ _ q.ok.blocks

lemma cost : q.direct.cost ≤ q.ok.lin.mult (fee M a) :=
  fun i => (margin_focus a M.cost (r.c i)).le

end Ready
end

variable {M : Model R} {r : Reel α} {a : UW}

lemma of_cert {p : Boot M.catalog r.b r.B (word r a)}
    (h : Nonempty (Cert p 0 (height r) r.s r.m r.l)) :
    Nonempty (Tape R r a) := by
  obtain ⟨c⟩ := h
  obtain ⟨f, tidy, keep, tail, idem, range⟩ :=
    projector fixed (aligned_heft _ _) (aligned_heft _ _) (aligned_heft _ _)
      (add_le_add le_rfl (show r.m.val ≤ r.l.val from c.ml)) c
  exact ⟨⟨f, tidy, congrFun keep, congrFun tail, congrFun idem, range⟩⟩

public lemma solo_model (M : Model R) (a : UW) (ha : M.Accepts a) {r : Reel α}
    (ok : r.OK M.Allows ((a.focus () 0).margin M.cost ())) :
    Nonempty (Tape R r a) := by
  have q : Ready M r a := ⟨ha,ok⟩
  exact of_cert (q.direct.cert_of_range q.boot (M.bleachHas _ _) ok.lin bleach q.cost ok.bound)

public lemma solo_germ (M : Model R) (a : Letter) {g : ℝ} {U : Scope} (h : Germ.Offers R U a 0 g)
    (le : ∀ B, U B → M.Allows B) {r : Reel α} (ok : r.OK U g) :
    Nonempty (Tape R r (twig a)) := by
  have f : Fixed (word r (twig a)) := fixed
  have boot := f.boot M.catalog r.b (fun i => le _ (ok.blocks i))
  exact of_cert (p := boot) (Supplies.iff_zero.mp h
    ok.light ok.blocks ok.lin ok.bound f M.catalog boot)

end BSD.P4.Mixed.Print

end OAI.NumberTheory.BirchSwinnertonDyer
