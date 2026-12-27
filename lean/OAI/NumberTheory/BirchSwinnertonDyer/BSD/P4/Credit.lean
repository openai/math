module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Paid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Print.Print
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Splice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Iso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.MacroGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Has


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-! ## Reading via lifted split mono -/

namespace BSD.P4.Germ
open P3 P2 Log SharedCat Short ShelfSpot

variable {R : Realization} [R.World]
variable {α : Type} {b : Budget α} {B : α → AxBlock ℝ Unit} {w : α → Wrd Unit}
variable {P : Ctrl b.u Pole} {u v : Ctrl b.u ℝ} {z : Cut (Ctrl b.u ℝ)}

variable {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}

lemma Direct.lsm_show (d : Direct C b B w)
    (hw : Fixed w)
    (hb : (C.station b B).BleachHas)
    (h : Aligned P u v z)
    {c} (hc : Bound.Lin b.u c) (ha : ∀ j, (w j).All (WW.Bleaching () (c j))) (hs : Slate c z.val)
    (lo : d.cost ≤ (poleTw P).width ())
    (hi : (poleTw P).width () + d.cost ≤ z.val) :
    (faded (d.wire (poleTw P))).LSM (filmRig R B u v hw) (showWire R B w h) := by
  let p := hw.boot C b d.ok.allows
  have r := (d.lsm lo hi).replace (Rig.lIso_refl _) (d.same p hb hc ha hs (poleTw P))
  exact (r.after _).comp (p.lIso_viewer hw h).lsm

variable (w)

lemma show_slide (h : Aligned P u v z) (k : Sonde R b B) :
    showWire R B w h k =
      k.sense.slide (w k.i) (u k.i) (v k.i) (P k.i) (sensorCut k z) := by
  let j := (step R B (rd () (poleTw P) z)).on k (w k.i)
  change k.sense.apply.map j.arrow ≫ _ = _
  unfold QSlot.Step.arrow
  erw [QSlot.Step.hom_eq_cut]
  rfl

section
variable {C : Type*} [Category* C] [Abelian C] {X Y D : C} {i : Y ⟶ D} {r : D ⟶ Y}

lemma im_split_iff (f : X ⟶ D) (e : i ≫ r = 𝟙 _) :
    imageSubobject f ≤ imageSubobject i ↔ f ≫ r ≫ i = f := by
  have : IsSplitMono i := .mk' ⟨r,e⟩
  constructor
  · intro h
    rw [Subobject.image_le_iff, imageSubobject_mono, Subobject.mk_factors_iff] at h
    obtain ⟨g,h⟩ : ∃ g, g ≫ i = f := h
    rw [← h, Category.assoc, reassoc_of% e]
  · intro h
    rw [← h, ← Category.assoc, Subobject.image_comp]
    exact Subobject.push_le_image ..
end

end BSD.P4.Germ

/-! ## Lift and fit -/

namespace BSD.P4.Mixed.Print
open P2 P3 Log Germ SharedCat Short ShelfSpot
open Category

variable {α : Type} {R : Realization} [R.World]

section
variable (R) (r : Reel α) (a : UW)

/-- Sensed wires. -/
private abbrev line : Ent R α :=
  (scrub R r.b r.B).obj (Wire R r.B (word r a) (height r))

private abbrev roll :=
  film R r.B (word r a) (-r.h) (-r.h + r.l.val)

private abbrev beam : line R r a ⟶ roll R r a :=
  showWire R r.B (word r a) (aligned_heft r.h r.l)

private abbrev slotRig :
    Rig (listenE R r.b r.B) (roll R r a) :=
  filmRig _ _ _ _ fixed

private lemma image (j p n) :
    imageSubobject (beam R r a (j,p,n)) = (r.test R j p n).V a :=
  image_showWire ..

end

section
variable (M : Model R) (r : Reel α) (a : UW)

private abbrev bundle := M.X r.b r.B (word r a)
private abbrev yy := (Γ (bundle M r a)).obj (height r)

private abbrev instr (b : UW) (f : a.coeff ⟶ b.coeff) :=
  fun j => arrow () (r.c j) a b f

private abbrev pay (b : UW) (f : a.coeff ⟶ b.coeff) :
    bundle M r a ⟶ bundle M r b :=
  ((M.station r.b r.B).evalX 0 (instr r a b f)).nat

private abbrev run (b : UW) (f : a.coeff ⟶ b.coeff) :
    yy M r a ⟶ yy M r b :=
  (Γmap (pay M r a b f)).app (height r)

end

variable {M : Model R} {r : Reel α} {a b c : UW}

namespace Ready

variable (q : Ready M r a)

/-- Rig of sensed wires. -/
private abbrev rig : Rig (listenE R r.b r.B) (line R r a) :=
  faded (q.direct.wire (height r))

private lemma lo : q.direct.cost ≤ (height r).width () := by
  rw [height,width_iheft]
  exact q.cost.trans fun i => q.ok.bound.lower_symm i

private lemma split :
    q.rig.LSM (slotRig R r a) (beam R r a) :=
  q.direct.lsm_show fixed (M.bleachHas ..) (aligned_heft ..) q.ok.lin bleach
    q.ok.bound.bound q.lo (by
      erw [width_iheft]
      exact ((add_le_add le_rfl q.cost).trans (show _ ≤ r.m.val from
        fun i => q.ok.bound.detect i)).trans q.ok.bound.ml)

private abbrev echo (k : Ready M r b) (f : a.coeff ⟶ b.coeff) :=
  q.rig.ap k.rig (run M r a b f)

private lemma square (k : Ready M r b) (f : a.coeff ⟶ b.coeff) (j p n) :
    beam R r a (j,p,n) ≫ (r.test R j p n).mat f.matrix =
      q.echo k f (j,p,n) ≫ beam R r b (j,p,n) := by
  have h : (M.station r.b r.B).Has [] 0 (instr r a b f) :=
    ((M.shortWorks _ _).hom a b f () q.ok.lin q.direct.ok k.direct.ok).has
  have ap : (q.direct.wire (height r)).ap (k.direct.wire (height r)) (run M r a b f) =
      h.arrow.app (height r) (height r) (add_zero _).le :=
    h.ap_app _ _ (add_zero _).le
  let t : Sonde R r.b r.B := (j,p,n)
  rw [beam,show_slide,beam,show_slide,echo]
  unfold rig faded
  erw [Rig.ap_after,ap]
  refine t.sense.slide_chord_k (w := word r a j) (x := word r b j)
    f.matrix ?_ ((WOp.geo_avail a b () _ f.geo).ready _)
    ((aligned_heft r.h r.l).filed t)
  intro p g hg
  erw [WW.coeff_act_focus,WW.coeff_act_focus]
  exact f.act p g

end Ready

section
variable (s : Rod a b c)
  (x : Ready M r a) (y : Ready M r b) (z : Ready M r c)
  (paid : IsSES (pay M r a b s.i) (pay M r b c s.p))
include x paid

private lemma ses :
    IsSES (run M r a b s.i) (run M r b c s.p) :=
  paid.ses_Γ (x.direct.hot x.lo).conc

private lemma sensed :
    IsSES (x.echo y s.i) (y.echo z s.p) :=
  ((ses s x paid).map (listenE R r.b r.B)).of_iso
    x.rig.iso y.rig.iso z.rig.iso (x.rig.iso_ap ..) (y.rig.iso_ap ..)

private lemma lse : y.rig.LSE z.rig (y.echo z s.p) := by
  have repr : (reps _).essImage (yy M r c) := z.direct.wire_repr z.lo
  have := (ses s x paid).epi
  have : IsSplitEpi (run M r b c s.p) :=
    Obj.splitEpi repr _
  exact @Rig.lse_ap _ _ _ _ _ _ _ _ _ _ this

include y z

private lemma fit : s.Fit R α r := by
  obtain ⟨h,_,e⟩ := z.split.exists_ret
  intro j p n
  have : IsSplitMono (beam R r c (j,p,n)) := .mk' ⟨_,congrFun e _⟩
  exact Test.fits_of _ ((sensed s x y z paid).map (Pi.eval _ (j,p,n)))
    (image ..).symm (image ..).symm (image ..).symm
    (x.square y ..) (y.square z ..) (inferInstanceAs (Mono (beam R r c (j,p,n))))

omit x y z paid in
private lemma opens (u : Test R)
    {Y Z} {f : Y ⟶ u.reel b.ι} {g : Z ⟶ u.reel c.ι}
    {p : Y ⟶ Z} {h : u.reel c.ι ⟶ Z} {k : Z ⟶ Y}
    (mf : imageSubobject f = u.V b) (mg : imageSubobject g = u.V c)
    (eh : g ≫ h = 𝟙 _) (ek : k ≫ p = 𝟙 _)
    (sq : f ≫ u.mat s.p.matrix = p ≫ g) :
    u.Opens s (h ≫ k ≫ f) := by
  intro X j m
  constructor
  · rw [Test.In,← mf,← assoc,← assoc]
    exact imageSubobject_comp_le ..
  · erw [assoc,assoc,assoc,sq,← assoc _ p,ek,id_comp]
    exact (im_split_iff j eh).mp (m.trans mg.ge)

private lemma lift : s.Lift R α r := by
  obtain ⟨h,hh,eh⟩ := z.split.exists_ret
  obtain ⟨k,hk,ek⟩ := (lse s x y z paid).exists_sec
  obtain ⟨g,t,e⟩ := record fixed fixed (hh.comp (hk.comp y.split.lift))
  refine ⟨g,t,fun j p n => ?_⟩
  change (r.test R j p n).Opens s (play g (j,p,n))
  rw [e]
  let i := (j,p,n)
  intro X a ha
  exact opens s (r.test R j p n) (image ..) (image ..)
    (p := y.echo z s.p i) (h := h i) (k := k i)
    (congrFun eh i) (congrFun ek i) (y.square z s.p j p n) a ha

private lemma use_paid : s.Suite R α r ∧ s.Lift R α r :=
  let l := lift s x y z paid
  ⟨splice (fit s x y z paid) l
    (solo_model M _ x.accepts x.ok) (solo_model M _ z.accepts z.ok),l⟩

end

section
variable {s : Rod a b c} (paid : s.Paid M)

private lemma tensor_instr (r : Reel α) (a b d : UW) (f : a.coeff ⟶ b.coeff) :
    instr r (a*d) (b*d) (f.tensor (𝟙 d.coeff)) =
      path () r.c (word r d) a b f := by
  funext i
  exact congrArg WAtom.op
    (WAtom.right_coeff (word r a i) (word r b i) (word r d i) f.matrix).symm

include paid

public lemma tensor_paid (d : UW) (k : M.Accepts d)
    (x : r.OK M.Allows (((a*d).focus () 0).margin M.cost ()))
    (y : r.OK M.Allows (((b*d).focus () 0).margin M.cost ()))
    (z : r.OK M.Allows (((c*d).focus () 0).margin M.cost ())) :
    (s.times d).Suite R α r ∧ (s.times d).Lift R α r := by
  have A : Ready M r (a*d) := ⟨by simp [paid.left,k],x⟩
  have B : Ready M r (b*d) := ⟨by simp [paid.middle,k],y⟩
  have C : Ready M r (c*d) := ⟨by simp [paid.right,k],z⟩
  apply use_paid _ A B C
  simp only [pay,Rod.times,tensor_instr]
  exact paid.exact () r.c (word r d) A.direct.ok B.direct.ok C.direct.ok

end
end BSD.P4.Mixed.Print

end OAI.NumberTheory.BirchSwinnertonDyer
