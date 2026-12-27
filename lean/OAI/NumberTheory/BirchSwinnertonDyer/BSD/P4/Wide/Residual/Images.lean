module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Residual.Total
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.SectionMap

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
namespace BSD.P4.Wide.Residual
open Category Limits Preadditive

universe w u
variable {C : Type u} [Category.{w} C] [Preadditive C]
variable {V I : Type} [Nontrivial V]

/-!
# Section and band quotients of a row

Split off projector images and obtain band/section data.
-/

variable {P : Pack C} {X : Wide V C} {r : Residual X}

/-- Input, with a phantom parameter for idempotent images. -/
structure Kit (P : Pack C) (r : Residual X) where
  R : Row r
  F : X.Frame

namespace Kit

variable (k : Kit P r) {a b : Pole V}

/-- Projector on sections (dummy outside the high range). -/
def e (a) : X.E a ⟶ X.E a :=
  if h : X.ceil ≤ deg a then (k.R.tokenE h).P else 0

lemma e_idem (a) : k.e a ≫ k.e a = k.e a := by
  unfold e
  split
  · exact Roll.Token.idem _
  · simp

abbrev E (a) := P.im (k.e a) (k.e_idem a)
def π (a) : X.E a ⟶ k.E a := P.proj _ _

instance (a) : Epi (k.π a) := by unfold π; infer_instance

def aug (ha : X.High a) : (k.R.E ha).Aug (k.π a) :=
  (k.R.tokenE ha).aug (k.π a) (P.incl _ _)
    ((P.proj_incl ..).trans (_root_.dite_eq_left ha)) (P.incl_proj ..)

def inc (ha : X.High a) (ab : a ≤ b) : k.E a ⟶ k.E b :=
  (k.aug ha).desc (k.aug (ha.mono ab)) (k.R.Y.inc (k.R.high ha) ab)

@[reassoc]
lemma π_inc (ha : X.High a) (ab : a ≤ b) :
    k.π a ≫ k.inc ha ab = X.inc ha ab ≫ k.π b :=
  Roll.Aug.proj_desc _ _ (k.R.square_inc ha ab)

section
variable (v : V)

def token (l m) : (k.R.B v l m).Token :=
  k.R.tokenB (r.exists_ne v).choose_spec _ _

abbrev B (l m) := P.im (k.token v l m).P (k.token v l m).idem

def p (l m) : (X.localData v).B l m ⟶ k.B v l m := P.proj _ _

instance (l m) : Epi (k.p v l m) := by unfold p; infer_instance

def band (l m) : (k.R.B v l m).Aug (k.p v l m) :=
  (k.token v l m).aug _ (P.incl _ _) (P.proj_incl ..) (P.incl_proj ..)

def tr {l m l' m'} (hl : l' ≤ l) (hm : m' ≤ m) :
    k.B v l m ⟶ k.B v l' m' :=
  (k.band v l m).desc (k.band v l' m') ((k.R.Y.localData v).tr hl hm)

@[reassoc]
lemma p_tr {l m l' m'} (hl : l' ≤ l) (hm : m' ≤ m) :
    k.p v l m ≫ k.tr v hl hm = (X.localData v).tr hl hm ≫ k.p v l' m' :=
  Roll.Aug.proj_desc _ _ (k.R.square_tr ..)

def read {l} (m) (ha : X.High a) (hl : l ≤ -a v) :
    k.E a ⟶ k.B v l m :=
  (k.aug ha).desc (k.band v l m) (k.R.Y.read v m (k.R.high ha) hl)

@[reassoc]
lemma π_read {l} (m) (ha : X.High a) (hl : l ≤ -a v) :
    k.π a ≫ k.read v m ha hl = X.read v m ha hl ≫ k.p v l m :=
  Roll.Aug.proj_desc _ _ (k.R.square_read ..)

abbrev bands : BandData C where
  B := k.B v
  tr := k.tr v
  empty {l m} h := by
    rw [IsZero.iff_id_eq_zero, ← cancel_epi (k.p v l m)]
    exact ((X.localData v).empty h).eq_of_src ..
  tr_refl l m := by
    rw [← cancel_epi (k.p v l m), p_tr, BandData.tr_refl, id_comp, comp_id]
  tr_tr {l m _ _ _ _} _ _ _ _ := by
    rw [← cancel_epi (k.p v l m), p_tr_assoc, p_tr, p_tr, BandData.tr_tr_assoc]

end

abbrev data : Data V C where
  ceil := X.ceil
  floor := X.floor - r.s false
  localData := k.bands
  E := k.E
  inc := k.inc
  read v _ m _ := k.read v m
  inc_refl {a} _ := by
    rw [← cancel_epi (k.π a), π_inc, Data.inc_refl, id_comp, comp_id]
  inc_inc {a _ _} _ _ _ := by
    rw [← cancel_epi (k.π a), π_inc_assoc, π_inc, π_inc, Data.inc_inc_assoc]
  inc_read {a _} _ _ _ _ _ _ := by
    rw [← cancel_epi (k.π a), π_inc_assoc, π_read, π_read, Data.inc_read_assoc]
  read_tr _ _ _ _ _ a _ _ _ _ := by
    dsimp only [bands]
    rw [← cancel_epi (k.π a), π_read_assoc, p_tr, π_read, Data.read_tr_assoc]

/-- Band concatenations from exactness on homology. -/
def localBasis (v : V) : (k.bands v).Basis where
  split hl hm := Roll.Aug.split _ _ (k.band v _ _)
    (k.R.square_tr ..) ((k.R.frame.band v).split hl hm) (k.R.square_tr ..).d

/-- One-place increases by the same argument. -/
def split (ha : X.High a) {v} (d : Bump v a b) :
    Splitting (k.inc ha d.le) (k.read v (-a v) (ha.mono d.le) le_rfl) :=
  Roll.Aug.split (k.aug ha) (k.aug (ha.mono d.le)) (k.band v _ _)
    (k.R.square_read ..) (k.R.frame.bump (k.R.high ha) d) (k.R.d_inc ..)

end Kit

/-! Family estimates -/

namespace Kit
open TameSys
variable (T : TameSys C) (h : V → ℝ) (u : I → ℝ)
  {X : I → Wide V C} {r : ∀ i, Residual (X i)}

structure Tame (k : ∀ i, Kit P (r i)) : Prop where
  row : Row.Tame T h u (fun i => (k i).R)
  frame : Frame.Tame T h u (fun i => (k i).F)

namespace Tame

variable {T h u} {k : ∀ i, Kit P (r i)} (t : Tame T h u k)
include t

lemma reindex {K : Type} {w} (f : K → I) (m : Poly w (u ∘ f)) :
    Tame T h w (fun i => k (f i)) :=
  ⟨(t.row.reindex f).mono m, (t.frame.reindex f).mono m⟩

variable [T.Law] {a b : I → Pole V} {v : I → V} {l m : I → ℝ}

lemma e (ma : SmallPole h u a) (ha : ∀ i, (X i).High (a i)) :
    T.GoodMap u (fun i => (k i).e (a i)) :=
  (t.row.tokenE ma ha).P.congr fun i => by symm; exact _root_.dite_eq_left (ha i)

lemma token (mv : Moderate u (h ∘ v)) (ml : Moderate u l) (mm : Moderate u m) :
    Roll.Token.Tame T u (fun i => (k i).token (v i) (l i) (m i)) :=
  t.row.tokenB mv ml mm _

variable [T.Packs P]

lemma E (ma : SmallPole h u a) (ha : ∀ i, (X i).High (a i)) :
    T.GoodObj u (fun i => (k i).E (a i)) :=
  Packs.im _ (t.frame.obj.here.E ma ha) (t.e ma ha)

lemma aug (ma : SmallPole h u a) (ha : ∀ i, (X i).High (a i)) :
    Roll.Aug.Tame T u (fun i => (k i).aug (ha i)) :=
  let x := t.frame.obj.here.E ma ha
  ⟨t.row.E ma ha, Packs.proj _ x (t.e ma ha),
    Packs.incl _ x (t.e ma ha), (t.row.tokenE ma ha).h⟩

lemma B (mv : Moderate u (h ∘ v)) (ml : Moderate u l) (mm : Moderate u m) :
    T.GoodObj u (fun i => (k i).B (v i) (l i) (m i)) :=
  Packs.im _ ((t.frame.obj.here.band mv).B ml mm) (t.token mv ml mm).P

lemma band (mv : Moderate u (h ∘ v)) (ml : Moderate u l) (mm : Moderate u m) :
    Roll.Aug.Tame T u (fun i => (k i).band (v i) (l i) (m i)) :=
  let x := (t.frame.obj.here.band mv).B ml mm
  let z := t.token mv ml mm
  ⟨t.row.B mv ml mm, Packs.proj _ x z.P, Packs.incl _ x z.P, z.h⟩

lemma localBasis (mv : Moderate u (h ∘ v)) :
    Band.Frame.Test T u (fun i => ((k i).localBasis (v i)).frame) :=
  let y := t.row.frame.here.band mv
  ⟨⟨t.B mv,
    fun ml mm ml' mm' il im =>
      (t.band mv ml mm).desc (t.band mv ml' mm') (y.obj.tr ml mm ml' mm' il im)⟩,
   fun ml mm mn il im =>
     (t.band mv mm mn).split (t.band mv ml mn) (t.band mv ml mm)
       (y.split ml mm mn il im) (y.obj.tr ml mn ml mm _ im) _
       (fun i => ((k i).R.square_tr ..).d)⟩

lemma split (mv : Moderate u (h ∘ v)) (ma : SmallPole h u a) (mb : SmallPole h u b)
    (ha : ∀ i, (X i).High (a i)) (d : ∀ i, Bump (v i) (a i) (b i)) :
    Splitting.Tame T u (fun i => (k i).split (ha i) (d i)) :=
  let y := t.row.frame.here
  let ml := (mb.eval v).neg
  let mm := (ma.eval v).neg
  (t.aug ma ha).split (t.aug mb (fun i => (ha i).mono (d i).le)) (t.band mv ml mm)
    (y.bump mv ma mb _ d) (y.obj.read mv mb ml mm _ _) _ _

end Tame
end Kit


namespace Kit

variable {P : Pack C} {X : Wide V C} {r : Residual X}
  (k : Kit P r) {a b : Pole V} {j : Bool}

@[reassoc]
lemma act_π (ha : X.High a) (w : r.Pays j a b) :
    act ha w ≫ k.π b = X.inc ha w.le ≫ k.π b := by
  let A := k.R.E ha
  let B := k.R.E (w.high ha)
  simpa [A, B, comp_add, add_comp, Roll.xd_assoc,
    (k.aug (w.high ha)).zero, Roll.xy_assoc, k.R.inc_y_assoc ha] using
    (A.x ≫= k.R.resolveE ha w =≫ B.y ≫ k.π b)

def lift (ha : X.High a) (w : r.Pays j a b) : k.E a ⟶ X.E b :=
  (k.aug ha).s ≫ act ha w

@[reassoc] lemma π_lift (ha : X.High a) (w : r.Pays j a b) :
    k.π a ≫ k.lift ha w = act ha w :=
  (k.aug ha).lift (k.R.killedE ha w)

@[reassoc] lemma lift_π (ha : X.High a) (w : r.Pays j a b) :
    k.lift ha w ≫ k.π b = k.inc ha w.le := by
  rw [← cancel_epi (k.π a), π_lift_assoc, act_π, π_inc]

section
variable (j) (v : V) (a b : Pole V)

def shift :
    (X.localData v).B (-b v) (-a v) ⟶
      (X.localData v).B (-(b + r.pole j) v) (-(a + r.pole j) v) :=
  ((r.J j).localMap v).app ((r.pays j b).allows v) ((r.pays j a).allows v)

lemma killedB :
    (k.R.B v (-b v) (-a v)).d ≫ (k.R.B v (-b v) (-a v)).y ≫
      shift (r := r) j v a b = 0 := by
  dsimp only [Row.B, here, shift]
  rw [Band.Hom.app_app, Band.Hom.app_app]
  have e : k.R.D.d.localMap v ≫ k.R.D.y.localMap v ≫ (r.J j).localMap v = 0 := by
    rw [← Hom.localMap_comp, ← Hom.localMap_comp, k.R.killed, Hom.localMap_zero]
  rw [Band.Hom.congr_app e, Band.Hom.app_zero]

def liftB :
    k.B v (-b v) (-a v) ⟶
      (X.localData v).B (-(b + r.pole j) v) (-(a + r.pole j) v) :=
  (k.band v _ _).s ≫ shift j v a b

lemma p_liftB :
    k.p v _ _ ≫ k.liftB j v a b = shift j v a b :=
  (k.band v _ _).lift (k.killedB j v a b)

@[reassoc]
lemma read_liftB (hb : X.High b) :
    k.read v (-a v) hb le_rfl ≫ k.liftB j v a b =
      k.lift hb (r.pays j b) ≫
        X.read v _ ((r.pays j b).high hb) le_rfl := by
  rw [← cancel_epi (k.π b), π_read_assoc, p_liftB, π_lift_assoc]
  exact (r.J j).read_app' _ _ (r.pays j b).allows ..

end

lemma low_up (ha : k.data.Low a) : X.Low (a + r.pole false) := by
  rw [Data.Low, deg_add, pole, deg_single]
  exact le_sub_iff_add_le.mp ha

def detect {v : V} (ha : k.data.Low a) (hb : X.High b) (d : Bump v a b) :
    SplitMono (k.read v (-a v) hb le_rfl) where
  retraction :=
    k.liftB false v a b ≫
      (k.F.detect (k.low_up ha) ((r.pays false b).high hb) (bump_add d _)).retraction ≫
      k.π _ ≫ (k.split hb (r.bump false b)).r
  id := by rw [read_liftB_assoc, SplitMono.id_assoc, lift_π_assoc, Splitting.i_r]

def basis : k.data.Basis := ⟨k.localBasis, fun h => k.split h, k.detect⟩
abbrev wide := k.basis.toWide

end Kit

namespace Kit.Tame
variable {P : Pack C} {T : TameSys C} [T.Law] [T.Packs P]
  {h : V → ℝ} {u : I → ℝ} {X : I → Wide V C} {r : ∀ i, Residual (X i)}
  {k : ∀ i, Kit P (r i)} (t : Tame T h u k)
  {a b : I → Pole V} {v : I → V}
include t

lemma lift {j} (ma : SmallPole h u a) (mb : SmallPole h u b)
    (ha : ∀ i, (X i).High (a i)) (w : ∀ i, (r i).Pays j (a i) (b i)) :
    T.GoodMap u (fun i => (k i).lift (ha i) (w i)) :=
  (t.aug ma ha).s.comp ((t.row.residual.J _).here.onE ma mb _ _ _)

lemma liftB (j) (mv : Moderate u (h ∘ v)) (ma : SmallPole h u a) (mb : SmallPole h u b) :
    T.GoodMap u (fun i => (k i).liftB j (v i) (a i) (b i)) :=
  let l := (mb.eval v).neg
  let m := (ma.eval v).neg
  let p := t.row.residual.pole j
  (t.band mv l m).s.comp (((t.row.residual.J j).here.localMap mv).app
    l m ((mb.add p).eval v).neg ((ma.add p).eval v).neg _ _)

lemma wide : Test T h u (fun i => (k i).wide) where
  ceil := t.frame.here.obj.ceil
  floor := t.frame.here.obj.floor.sub (t.row.residual.s false)
  E := t.E
  band mv := (t.localBasis mv).obj
  inc ma mb ha ab :=
    (t.aug ma ha).desc (t.aug mb (fun i => Data.High.mono (ha i) (ab i)))
      (t.row.frame.obj.here.inc ma mb _ ab)
  read mv ma ml mm ha il :=
    (t.aug ma ha).desc (t.band mv ml mm)
      (t.row.frame.obj.here.read mv ma ml mm _ il)

lemma basis : Frame.Test T h u (fun i => (k i).basis.frame) where
  obj := t.wide
  band := t.localBasis
  bump := t.split
  detect mv ma mb _ hb _ :=
    let p := t.row.residual.pole false
    let π := (t.aug (mb.add p) (fun i => ((r i).pays false _).high (hb i))).proj
    let s := t.split (t.row.residual.p false) mb (mb.add p) hb (fun i => (r i).bump ..)
    (t.liftB false mv ma mb).comp
      ((t.frame.here.detect mv (ma.add p) (mb.add p) _ _ _).comp (π.comp s.r))

lemma wideFrame : Frame.Tame T h u (fun i => (k i).basis.frame) :=
  fun _ _ e m => (t.reindex e m).basis

end Kit.Tame
end BSD.P4.Wide.Residual

end OAI.NumberTheory.BirchSwinnertonDyer
