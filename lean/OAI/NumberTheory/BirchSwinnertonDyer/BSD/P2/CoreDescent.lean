module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Additive

/-!
# Scalar descent: the raw diagram
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2
open CategoryTheory Log

variable {A P S R : Type*} [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [Ring R] {r : P}
variable {G H : Layout A P S r} {L : Plot R} {M : Support A R}
variable {ι : Type} {b : Budget ι} {Ω : ι → Set A}
variable {D E U V Z : Twist A P S} {s t z : Set A} {h : G ≤ H}
variable {W : ScalarCore G L M}

structure CoreJob (W : ScalarCore G L M) (h : G ≤ H) where
  bounds : G.HasBounds
  plan : W.Plan h

namespace CoreJob

variable (J : CoreJob W h)

structure Seed (d : H.Good D) where
  cap : Twist A P S
  fits : G.On (D.live r) cap
  le : D ≤ cap
  X : Raw R
  over : X.over (M (D.live r))
  incl : X ⟶ W.raw fits.good
  proj : W.raw fits.good ⟶ X
  incl_over : incl.over (M (D.live r))
  proj_over : proj.over (M (D.live r))
  pair : incl ≫ proj = 𝟙 _
  valid : J.plan.Valid d fits.good le (proj ≫ incl)

lemma exists_seed (d : H.Good D) : Nonempty (J.Seed d) := by
  obtain ⟨cap, fits, le, p, hp⟩ := J.plan.exists_valid_on (H.on_self d)
  have idem : p ≫ p = p := Proj.Hom.raw_ext (J.plan.idem hp)
  obtain ⟨X, i, e, h, rfl⟩ := IsIdempotentComplete.idempotents_split _ p idem
  exact ⟨cap, fits, le, X.raw, X.raw_over, i.raw, e.raw, i.raw_over, e.raw_over,
    congrArg Proj.Hom.raw h, hp⟩

def seed (d : H.Good D) : J.Seed d := (J.exists_seed d).some

abbrev raw (d : H.Good D) := (J.seed d).X

section

variable (d : H.Good D)

lemma seed_range (z : G.Good Z) (j : (J.seed d).cap ≤ Z) :
    SameRange
      ((J.seed d).incl ≫ W.rawMap (J.seed d).fits.good z j)
      (((J.seed d).proj ≫ (J.seed d).incl) ≫ W.rawMap (J.seed d).fits.good z j) :=
  (SameRange.of_retract (J.seed d).pair).comp _

lemma exists_inj (u : G.Good U) (i : D ≤ U) :
    ∃ f : J.raw d ⟶ W.raw u, ∀ {Z} (z : G.Good Z) (j : (J.seed d).cap ≤ Z) (k : U ≤ Z),
      f ≫ W.rawMap u z k = (J.seed d).incl ≫ W.rawMap (J.seed d).fits.good z j := by
  obtain ⟨V, v, j, k⟩ := Layout.HasBounds.point J.bounds (J.seed d).fits.good u
  have l := (J.seed_range d v j).1.trans
    (J.plan.nest (J.seed d).valid (J.plan.id u) i v j k)
  rw [Category.id_comp] at l
  obtain ⟨f, hf⟩ := l
  refine ⟨f, ?_⟩
  intro Z z _ _
  obtain ⟨_, r, m, n⟩ := Layout.HasBounds.point J.bounds v z
  rw [← cancel_mono (W.rawMap z r n)]
  simpa using congrArg (· ≫ W.rawMap v r m) hf

def inj (u : G.Good U) (i : D ≤ U) : J.raw d ⟶ W.raw u :=
  (J.exists_inj d u i).choose

lemma inj_seed (u : G.Good U) (i : D ≤ U)
    (z : G.Good Z) (j : (J.seed d).cap ≤ Z) (k : U ≤ Z) :
    J.inj d u i ≫ W.rawMap u z k =
      (J.seed d).incl ≫ W.rawMap (J.seed d).fits.good z j :=
  (J.exists_inj d u i).choose_spec z j k

@[reassoc]
lemma inj_out (u : G.Good U) (v : G.Good V) (i : D ≤ U) (j : U ≤ V) :
    J.inj d u i ≫ W.rawMap u v j = J.inj d v (i.trans j) := by
  obtain ⟨_, z, m, n⟩ := Layout.HasBounds.point J.bounds (J.seed d).fits.good v
  rw [← cancel_mono (W.rawMap v z n), Category.assoc, ScalarCore.rawMap_comp,
    J.inj_seed d _ _ z m, J.inj_seed d _ _ z m]

lemma range (u : G.Good U) (i : D ≤ U) {p}
    (hp : J.plan.Valid d u i p) : SameRange (J.inj d u i) p := by
  obtain ⟨_, z, m, n⟩ := Layout.HasBounds.point J.bounds (J.seed d).fits.good u
  apply SameRange.cancel (W.rawMap u z n)
  rw [J.inj_seed d _ _ z m]
  exact (J.seed_range d z m).trans
    ⟨J.plan.nest (J.seed d).valid hp le_rfl z m n, J.plan.nest hp (J.seed d).valid le_rfl z n m⟩

instance (u : G.Good U) (i : D ≤ U) : IsSplitMono (J.inj d u i) := by
  obtain ⟨_, z, m, n⟩ := Layout.HasBounds.point J.bounds (J.seed d).fits.good u
  have : IsSplitMono (J.seed d).incl := ⟨⟨⟨_, (J.seed d).pair⟩⟩⟩
  apply split_left (W.rawMap u z n)
  rw [J.inj_seed d _ _ z m]
  infer_instance

instance (u : G.Good U) : IsIso (J.inj (h.good u) u le_rfl) :=
  (J.range _ u le_rfl (J.plan.id u)).isIso (Category.comp_id _)

end

private lemma supported_ret (u : G.On s U) (v : G.On s V) (j : U ≤ V) :
    ∃ q : W.raw v.good ⟶ W.raw u.good,
      W.rawMap u.good v.good j ≫ q = 𝟙 _ ∧ q.over (M s) :=
  ⟨_, congrArg Proj.Hom.raw (IsSplitMono.id (W.hereMap u v j)),
    (retraction (W.hereMap u v j)).raw_over⟩

lemma inj_over (d : H.On s D) (u : G.On s U) (i : D ≤ U) :
    (J.inj d.good u.good i).over (M s) := by
  have v := (J.seed d.good).fits.enlarge d.span
  obtain ⟨_, z, m, n⟩ := Layout.HasBounds.on J.bounds v u
  obtain ⟨q, hq, o⟩ := supported_ret (W := W) u z n
  rw [← Category.comp_id (J.inj d.good u.good i), ← hq, ← Category.assoc,
    J.inj_seed d.good _ _ z.good m n]
  exact ((Proj.Hom.overMono (M.mono d.span) (J.seed d.good).incl_over).comp
    (W.rawMap_over _ _ _ v.span z.span)).comp o

lemma inj_ret (d : H.On s D) (u : G.On s U) (i : D ≤ U) :
    ∃ q, J.inj d.good u.good i ≫ q = 𝟙 _ ∧ q.over (M s) := by
  have v := (J.seed d.good).fits.enlarge d.span
  obtain ⟨_, z, m, n⟩ := Layout.HasBounds.on J.bounds v u
  obtain ⟨q, hq, o⟩ := supported_ret (W := W) v z m
  refine ⟨W.rawMap u.good z.good n ≫ q ≫ (J.seed d.good).proj, ?_, ?_⟩
  · rw [← Category.assoc, J.inj_seed d.good _ _ z.good m n,
      Category.assoc, ← Category.assoc _ q, hq, Category.id_comp, (J.seed d.good).pair]
  · exact (W.rawMap_over _ _ _ u.span z.span).comp
      (o.comp (Proj.Hom.overMono (M.mono d.span) (J.seed d.good).proj_over))

lemma inj_ret_valid (d : H.On s D) (u : G.On s U) (i : D ≤ U) {p}
    (hp : J.plan.Valid d.good u.good i p) (o : p.over (M s)) :
    ∃ q, J.inj d.good u.good i ≫ q = 𝟙 _ ∧ q.over (M s) ∧
      q ≫ J.inj d.good u.good i = p := by
  obtain ⟨q, hq, oq⟩ := J.inj_ret d u i
  have h := J.range d.good u.good i hp
  refine ⟨p ≫ q, ?_, o.comp oq, ?_⟩
  · rw [← Category.assoc, h.1.idem (J.plan.idem hp), hq]
  · rw [Category.assoc, h.2.via hq]

variable (d : H.Good D) (e : H.Good E)

lemma exists_map (j : D ≤ E) :
    ∃ f : J.raw d ⟶ J.raw e,
      ∀ {U} (u : G.Good U) (i : E ≤ U),
        f ≫ J.inj e u i = J.inj d u (j.trans i) := by
  obtain ⟨V, v, a, b⟩ := Layout.HasBounds.point J.bounds
    (J.seed d).fits.good (J.seed e).fits.good
  have nest : RangeLE (J.inj d v ((J.seed d).le.trans a))
      (J.inj e v ((J.seed e).le.trans b)) := by
    rw [← J.inj_out d (J.seed d).fits.good v (J.seed d).le a,
      ← J.inj_out e (J.seed e).fits.good v (J.seed e).le b,
      J.inj_seed d _ _ v a, J.inj_seed e _ _ v b]
    exact (J.seed_range d v a).1.trans
      ((J.plan.nest (J.seed d).valid (J.seed e).valid j v a b).trans (J.seed_range e v b).2)
  obtain ⟨f, hf⟩ := nest
  refine ⟨f, ?_⟩
  intro U u i
  obtain ⟨_, z, m, n⟩ := Layout.HasBounds.point J.bounds v u
  rw [← cancel_mono (W.rawMap u z n), Category.assoc, inj_out, inj_out]
  simpa only [Category.assoc, inj_out] using congrArg (· ≫ W.rawMap v z m) hf

def mapRaw (j : D ≤ E) : J.raw d ⟶ J.raw e := (J.exists_map d e j).choose

@[reassoc]
lemma inj_in (u : G.Good U) (j : D ≤ E) (i : E ≤ U) :
    J.mapRaw d e j ≫ J.inj e u i = J.inj d u (j.trans i) :=
  (J.exists_map d e j).choose_spec u i

lemma mapRaw_id : J.mapRaw d d le_rfl = 𝟙 _ := by
  rw [← cancel_mono (J.inj d (J.seed d).fits.good (J.seed d).le), Category.id_comp, inj_in]

lemma mapRaw_comp {F} (f : H.Good F) (j : D ≤ E) (k : E ≤ F) :
    J.mapRaw d e j ≫ J.mapRaw e f k = J.mapRaw d f (j.trans k) := by
  rw [← cancel_mono (J.inj f (J.seed f).fits.good (J.seed f).le), Category.assoc,
    inj_in, inj_in, inj_in]

end CoreJob
end BSD.P2

/-! ## Scalar descent: licenses -/

namespace BSD.P2
open CategoryTheory Log

variable {A P S R : Type*} [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [Ring R] {r : P}
variable {G H : Layout A P S r} {L : Plot R} {M : Support A R}
variable {ι : Type} {b : Budget ι} {Ω : ι → Set A}
variable {D E U V : ι → Twist A P S} {h : G ≤ H} {W : ScalarCore G L M}

namespace CoreJob

variable (J : CoreJob W h)

structure Plaque (d : H.Fits b Ω D) where
  top : ι → Twist A P S
  fit : G.Fits b Ω top
  le : D ≤ top
  P : W.obj fit ⟶ W.obj fit
  ret : ∀ i, W.raw (fit.good i) ⟶ J.raw (d.good i)
  pair : ∀ i, J.inj (d.good i) (fit.good i) (le i) ≫ ret i = 𝟙 _
  over : ∀ i, (ret i).over (M (Ω i))
  proj : ∀ i, ret i ≫ J.inj (d.good i) (fit.good i) (le i) = P.raw i
  chart : ∀ i, Presentation (W.raw (fit.good i))
  licensed : W.Rep fit.fam chart

lemma exists_plaque (d : H.Fits b Ω D) : Nonempty (J.Plaque d) := by
  obtain ⟨U, u, j, p, valid⟩ := J.plan.exists_valid d
  have ret (i : ι) := J.inj_ret_valid (d.on i) (u.on i) (j i) (valid i) (p.over i)
  choose q pair over proj using ret
  obtain ⟨chart, licensed⟩ := W.has u.fam
  exact ⟨U,u,j,p,q,pair,over,proj,chart,licensed⟩

namespace Plaque
variable {J} {d : H.Fits b Ω D} (p : J.Plaque d)

def reindex {κ : Type} (f : κ → ι) {c} (hf : (b.comp f).Le c) :
    J.Plaque (d.reindex f hf) where
  top k := p.top (f k)
  fit := p.fit.reindex f hf
  le k := p.le (f k)
  P := (VP.reparam f hf).map p.P
  ret k := p.ret (f k)
  pair k := p.pair (f k)
  over k := p.over (f k)
  proj k := p.proj (f k)
  chart k := p.chart (f k)
  licensed := W.rep_pull p.licensed f hf

def enlarge {Ω'} (e : Ω ≤ Ω') : J.Plaque (d.enlarge e) where
  top := p.top
  fit := p.fit.enlarge e
  le := p.le
  P := (VP.enlarge (fun i => M.mono (e i))).map p.P
  ret := p.ret
  pair := p.pair
  over i := Proj.Hom.overMono (M.mono (e i)) (p.over i)
  proj := p.proj
  chart := p.chart
  licensed := p.licensed

@[instance_reducible]
def frame (i : ι) : Presentation (J.raw (d.good i)) where
  n := (p.chart i).n
  i := J.inj (d.good i) (p.fit.good i) (p.le i) ≫ (p.chart i).i
  p := (p.chart i).p ≫ p.ret i
  ip := by rw [Category.assoc, Presentation.ip_assoc, pair]

lemma frame_over (i : ι) : (p.frame i).over (M (Ω i)) := by
  have t := (W.obj p.fit).supported (h := .rfl) (p := p.chart) p.licensed i
  exact ⟨(J.inj_over (d.on i) (p.fit.on i) (p.le i)).comp t.1, t.2.comp (p.over i)⟩

lemma ret_inj_lifts (u : G.Fits b Ω U) (j : D ≤ U) :
    VP.Lifts (W.obj p.fit) (W.obj u)
      (fun i => p.ret i ≫ J.inj (d.good i) (u.good i) (j i)) := by
  obtain ⟨_, z, m, n⟩ := J.bounds p.fit u
  apply VP.lifts_of_comp (W.map u z n) (p.P ≫ W.map p.fit z m)
  intro i
  rw [VP.Hom.raw_comp, ScalarCore.raw_map, ScalarCore.raw_map,
    ← p.proj, Category.assoc, Category.assoc, inj_out, inj_out]

lemma frame_compare (q : J.Plaque d) : L.Good b (present p.frame q.frame (fun _ => 𝟙 _)) := by
  have g := (VP.lifts_iff.mp (p.ret_inj_lifts q.fit q.le)).2 p.licensed q.licensed
  apply g.congr
  intro i
  simp only [present, Presentation.encode, frame, Category.assoc, Category.id_comp]

end Plaque

@[instance_reducible]
def bundle : VPBundle H.toScope (Twist.live r) L M where
  raw := J.raw
  over d := (J.seed d).over
  Rep hD a := ∃ p : J.Plaque (Scope.fits_self hD), a = p.frame
  has hD := ⟨_, (J.exists_plaque _).some, rfl⟩
  supported := by
    rintro _ _ _ _ _ ⟨p,rfl⟩
    exact p.frame_over
  compare := by
    rintro _ _ _ _ _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
    exact p.frame_compare q
  rep_pull := by
    rintro _ _ _ _ _ _ ⟨p,rfl⟩ f _ hf
    exact ⟨p.reindex f hf, rfl⟩

lemma licensed_plaque (d : H.Fits b Ω D) :
    ∃ p : J.Plaque d, (J.bundle.obj d).Licensed p.frame := by
  obtain ⟨p⟩ := J.exists_plaque (Scope.fits_self d.fam)
  exact ⟨p.enlarge d.span, p, rfl⟩

lemma inj_lifts (d : H.Fits b Ω D) (u : G.Fits b Ω U) (j : D ≤ U) :
    VP.Lifts (J.bundle.obj d) (W.obj u)
      (fun i => J.inj (d.good i) (u.good i) (j i)) := by
  refine VP.lifts_iff.mpr ⟨fun i => J.inj_over (d.on i) (u.on i) (j i), ?_⟩
  obtain ⟨p,hp⟩ := J.licensed_plaque d
  obtain ⟨q,hq⟩ := (W.obj u).has
  apply VP.Good.test hp hq
  have g := (VP.lifts_iff.mp (p.ret_inj_lifts u j)).2 p.licensed hq
  apply g.congr
  intro i
  simp only [present, Presentation.encode, Plaque.frame, Category.assoc]

lemma ret_lifts (d : H.Fits b Ω D) (p : J.Plaque d)
    (hp : (J.bundle.obj d).Licensed p.frame) :
    VP.Lifts (W.obj p.fit) (J.bundle.obj d) p.ret := by
  refine VP.lifts_iff.mpr ⟨p.over, ?_⟩
  have hq : (W.obj p.fit).Licensed p.chart := p.licensed
  apply VP.Good.test hq hp
  apply (p.P.good hq hq).congr
  intro i
  simp only [present, Presentation.encode, Plaque.frame, ← p.proj, Category.assoc]

def incl (d : H.Fits b Ω D) (u : G.Fits b Ω U) (j : D ≤ U) :
    J.bundle.obj d ⟶ W.obj u :=
  (J.inj_lifts d u j).hom

lemma raw_incl (d : H.Fits b Ω D) (u : G.Fits b Ω U) (j : D ≤ U) (i) :
    (J.incl d u j).raw i = J.inj (d.good i) (u.good i) (j i) := rfl

lemma incl_out (d : H.Fits b Ω D) (u : G.Fits b Ω U) (v : G.Fits b Ω V)
    (j : D ≤ U) (k : U ≤ V) :
    J.incl d u j ≫ W.map u v k = J.incl d v (j.trans k) := by
  apply VP.Hom.ext
  intro i
  rw [VP.Hom.raw_comp, raw_incl, ScalarCore.raw_map, raw_incl]
  exact J.inj_out ..

instance (d : H.Fits b Ω D) (u : G.Fits b Ω U) (j : D ≤ U) : IsSplitMono (J.incl d u j) := by
  obtain ⟨p,hp⟩ := J.licensed_plaque d
  have : IsSplitMono (J.incl d p.fit p.le) :=
    ⟨⟨⟨(J.ret_lifts d p hp).hom, VP.Hom.ext p.pair⟩⟩⟩
  obtain ⟨_, z, m, n⟩ := J.bounds u p.fit
  apply split_left (W.map u z m)
  rw [incl_out, ← J.incl_out d p.fit z p.le n]
  infer_instance

lemma mapRaw_lifts (d : H.Fits b Ω D) (e : H.Fits b Ω E) (j : D ≤ E) :
    VP.LiftWith (J.bundle.obj d) (J.bundle.obj e)
      (fun i => J.mapRaw (d.good i) (e.good i) (j i)) IsSplitMono := by
  obtain ⟨_, u, k⟩ := J.plan.cofinal e
  apply VP.lifts_split_of_comp (J.incl e u k) (J.incl d u (j.trans k)) inferInstance
  intro i
  rw [raw_incl, raw_incl]
  exact J.inj_in ..

@[instance_reducible]
def core : ScalarCore H L M where
  toVPBundle := J.bundle
  rawMap := J.mapRaw
  rawMap_id := J.mapRaw_id
  rawMap_comp d e f := J.mapRaw_comp d e f
  lift_map := J.mapRaw_lifts

def eqv : (J.core.restrict h).Eqv W where
  rawApp u := J.inj (h.good u) u le_rfl
  naturality u v j :=
    (J.inj_in _ _ v j le_rfl).trans (J.inj_out _ u v le_rfl j).symm
  lift_app u :=
    ⟨J.incl (h.fits u) u le_rfl, fun _ => rfl, by
      apply VP.iso_of_split_and_raw _ inferInstance
      intro i
      rw [raw_incl]
      infer_instance⟩

lemma realizes : J.plan.Realizes J.eqv := by
  intro D U d u i p hp
  change SameRange (J.mapRaw d (h.good u) i ≫ J.inj (h.good u) u le_rfl) p
  rw [inj_in]
  exact J.range d u i hp

end CoreJob

lemma ScalarCore.Plan.exists_extension (a : G.HasBounds) (T : W.Plan h) :
    ∃ X : ScalarCore H L M, ∃ g : (X.restrict h).Eqv W, T.Realizes g :=
  let J : CoreJob W h := ⟨a,T⟩
  ⟨J.core, J.eqv, J.realizes⟩

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
