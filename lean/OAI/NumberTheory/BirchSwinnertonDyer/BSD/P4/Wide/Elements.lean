module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Global
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Bounds
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Realization of local and global elements

In an instance where the formal colimits can be realized (an abelian category
with AB5 etc.), `Band.Local` and `Wide.Global` are the *bounded*
generalized elements of `Band.L` and `Wide.total`.
-/

public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
namespace BSD.P4.Wide

variable {C : Type u} [Category.{v} C] [Abelian C] {U U' : C}
variable [HasLimitsOfSize.{0,0} C]

namespace Band.Local

variable {X Y : Band C} (x y : X.Local U)
variable {k j : ℝ}

def toJet (hx : x.Depth k) : U ⟶ X.J k :=
  X.jetLift (x.app hx) (fun h => x.app_tr hx le_rfl h)

@[reassoc (attr := simp)] lemma toJet_π (hx : x.Depth k) (l : ℝ) :
    x.toJet hx ≫ X.jetπ k l = x.app hx l :=
  X.jetLift_π ..

@[reassoc] lemma congr_toJet {x y : X.Local U} (e : x = y) (hx : x.Depth k) :
    x.toJet hx = y.toJet (e ▸ hx) := by cases e; rfl

@[reassoc (attr := simp)] lemma toJet_inc (hx : x.Depth k) (h : j ≤ k) :
    x.toJet hx ≫ X.jetInc h = x.toJet (hx.mono h) := by apply X.jet_ext; simp

def ofJet (f : U ⟶ X.J k) : X.Local U :=
  of (fun l => f ≫ X.jetπ k l) (by intro _ _ h; simp)

lemma ofJet_depth (f : U ⟶ X.J k) : (ofJet f).Depth k :=
  of_depth ..

@[reassoc (attr := simp)] lemma ofJet_app (f : U ⟶ X.J k) (l : ℝ) :
    (ofJet f).app (ofJet_depth f) l = f ≫ X.jetπ k l := of_app ..

@[reassoc (attr := simp)] lemma ofJet_toJet (f : U ⟶ X.J k) :
    (ofJet f).toJet (ofJet_depth f) = f := by apply X.jet_ext; simp

@[simp] lemma toJet_ofJet (hx : x.Depth k) : ofJet (x.toJet hx) = x :=
  ext_at (ofJet_depth _) hx (fun _ => by simp)

section
variable {x y}

@[simp] lemma zero_toJet (k : ℝ) :
    (0 : X.Local U).toJet (Depth.zero (k := k)) = 0 := by apply X.jet_ext; simp

@[reassoc] lemma add_toJet (hx : x.Depth k) (hy : y.Depth k) :
    (x+y).toJet (hx.add hy) = x.toJet hx + y.toJet hy := by
  apply X.jet_ext; simp [Preadditive.add_comp, add_app hx hy]

@[reassoc] lemma pre_toJet (hx : x.Depth k) (f : U' ⟶ U) :
    (x.pre f).toJet (hx.pre f) = f ≫ x.toJet hx := by
  apply X.jet_ext; simp [pre_app hx]

@[reassoc] lemma map_toJet (hx : x.Depth k) {m : X ⟶ Y} (h : m.Allows k j) :
    (x.map m).toJet (hx.map h) = x.toJet hx ≫ m.mapJ h := by
  apply Y.jet_ext
  intro l
  obtain ⟨_,hl⟩ := m.high l
  rw [toJet_π, map_app hx h hl, Category.assoc, m.mapJ_π h hl, toJet_π_assoc]
end

variable [HasColimitsOfSize.{0,0} C]

def toLaurent : U ⟶ X.L :=
  x.toJet x.exists_depth.choose_spec ≫ X.jetι _

@[reassoc (attr := simp)] lemma toJet_ι (hx : x.Depth k) :
    x.toJet hx ≫ X.jetι k = x.toLaurent := by
  unfold toLaurent
  rcases le_total k x.exists_depth.choose with h|h
  · rw [← X.jetInc_ι h, toJet_inc_assoc]
  · rw [← X.jetInc_ι h, toJet_inc_assoc]

@[reassoc (attr := simp)] lemma ofJet_toLaurent (f : U ⟶ X.J k) :
    (ofJet f).toLaurent = f ≫ X.jetι k := by
  rw [← toJet_ι _ (ofJet_depth f), ofJet_toJet]

@[reassoc (attr := simp)] lemma pre_toLaurent (f : U' ⟶ U) :
    (x.pre f).toLaurent = f ≫ x.toLaurent := by
  obtain ⟨_,h⟩ := x.exists_depth
  rw [← toJet_ι _ (h.pre f), pre_toJet h, Category.assoc, toJet_ι]

@[reassoc (attr := simp)] lemma map_toLaurent (m : X ⟶ Y) :
    (x.map m).toLaurent = x.toLaurent ≫ m.mapL := by
  obtain ⟨k,h⟩ := x.exists_depth
  obtain ⟨_,hm⟩ := m.low k
  rw [← toJet_ι _ (h.map hm), map_toJet h hm, ← toJet_ι _ h, Category.assoc,
    Category.assoc, m.jetι_mapL hm]

@[simp] lemma zero_toLaurent : (0 : X.Local U).toLaurent = 0 := by
  rw [← toJet_ι _ (Depth.zero (k := 0)), zero_toJet, zero_comp]

@[simp] lemma add_toLaurent : (x+y).toLaurent = x.toLaurent + y.toLaurent := by
  obtain ⟨_,a,b⟩ := x.both y
  rw [← toJet_ι _ (a.add b), add_toJet a b, Preadditive.add_comp, toJet_ι, toJet_ι]

@[simp] lemma neg_toLaurent : (-x).toLaurent = -x.toLaurent :=
  neg_eq_of_add_eq_zero_right (by rw [← add_toLaurent]; simp) |>.symm

@[simp] lemma sub_toLaurent : (x-y).toLaurent = x.toLaurent - y.toLaurent := by
  simp [sub_eq_add_neg]

@[simp] lemma sum_toLaurent {I : Type*} (s : Finset I) (f : I → X.Local U) :
    (∑ i ∈ s, f i).toLaurent = ∑ i ∈ s, (f i).toLaurent := by
  classical
  induction s using Finset.induction_on <;> simp_all

variable [AB5OfSize.{0,0} C]

lemma toLaurent_injective : Function.Injective (fun x : X.Local U => x.toLaurent) := by
  intro x y h
  obtain ⟨k,a,b⟩ := x.both y
  have e : x.toJet a = y.toJet b :=
    (cancel_mono (X.jetι k)).mp (by rw [toJet_ι, toJet_ι]; exact h)
  rw [← toJet_ofJet x a, e, toJet_ofJet]

lemma depth_iff (k : ℝ) : x.Depth k ↔ (X.depth k).Factors x.toLaurent := by
  constructor
  · intro h
    rw [← toJet_ι x h]
    exact imageSubobject_factors_comp_self ..
  · intro h
    rw [depth_eq_image, imageSubobject_mono] at h
    change ∃ f, f ≫ X.jetι k = x.toLaurent at h
    obtain ⟨f,h⟩ := h
    have e : ofJet f = x := toLaurent_injective ((ofJet_toLaurent _).trans h)
    exact e ▸ ofJet_depth f

lemma exists_local (f : U ⟶ X.L) (hf : ∃ d, (X.depth d).Factors f) :
    ∃ x : X.Local U, x.toLaurent = f := by
  obtain ⟨k,h⟩ := hf
  rw [depth_eq_image, imageSubobject_mono] at h
  change ∃ g, g ≫ X.jetι k = f at h
  obtain ⟨g,rfl⟩ := h
  exact ⟨ofJet g, ofJet_toLaurent g⟩

def ofLaurent (f : U ⟶ X.L) (hf : ∃ d, (X.depth d).Factors f) : X.Local U :=
  (exists_local f hf).choose

@[reassoc (attr := simp)] lemma ofLaurent_toLaurent (f : U ⟶ X.L)
    (hf : ∃ d, (X.depth d).Factors f) : (ofLaurent f hf).toLaurent = f :=
  (exists_local f hf).choose_spec

lemma factors_toLaurent : ∃ d, (X.depth d).Factors x.toLaurent :=
  let ⟨_,h⟩ := x.exists_depth
  ⟨_,(x.depth_iff _).mp h⟩

@[simp] lemma toLaurent_ofLaurent : ofLaurent x.toLaurent x.factors_toLaurent = x :=
  toLaurent_injective (ofLaurent_toLaurent ..)

end Band.Local

variable {V : Type} {X Y : Wide V C} {a : Pole V}

@[reassoc] lemma atBand_toJet (ha : X.High a) (f : U ⟶ X.E a) (v : V)
    {k} (hk : k ≤ -a v) :
    (atBand ha f v).toJet ((atBand_depth ..).mono hk) = f ≫ X.jetRead v ha hk := by
  apply Band.jet_ext; intro
  rw [Band.Local.toJet_π, atBand_app' _ _ _ hk, Category.assoc, jetRead_π]

variable [HasColimitsOfSize.{0,0} C]

@[reassoc] lemma atBand_toLaurent (ha : X.High a) (f : U ⟶ X.E a) (v : V) :
    (atBand ha f v).toLaurent = f ≫ X.intoTotal ha ≫ X.expand v := by
  rw [← Band.Local.toJet_ι _ (atBand_depth ha f v), atBand_toJet _ _ _ le_rfl,
    Category.assoc, intoTotal_expand _ _ _ le_rfl]

namespace Global

variable (x y : X.Global U)

private lemma total_exists : ∃ f : U ⟶ X.total, ∀ v,
    f ≫ X.expand v = (x.view v).toLaurent := by
  obtain ⟨_,ha,f,rfl⟩ := x.exists_of
  exact ⟨f ≫ X.intoTotal ha, fun v => by rw [Category.assoc, of_view, atBand_toLaurent]⟩

def toTotal : U ⟶ X.total := x.total_exists.choose

@[reassoc (attr := simp)] lemma toTotal_expand (v : V) :
    x.toTotal ≫ X.expand v = (x.view v).toLaurent :=
  x.total_exists.choose_spec v

variable [AB5OfSize.{0,0} C]

lemma toTotal_injective : Function.Injective (fun x : X.Global U => x.toTotal) := by
  intro x y h
  change x.toTotal = y.toTotal at h
  refine ext fun v => Band.Local.toLaurent_injective ?_
  change (x.view v).toLaurent = (y.view v).toLaurent
  rw [← toTotal_expand, ← toTotal_expand, h]

section

variable [Nonempty V]

@[reassoc] lemma of_toTotal (ha : X.High a) (f : U ⟶ X.E a) :
    (of ha f).toTotal = f ≫ X.intoTotal ha := by
  rw [← cancel_mono (X.expand (Classical.arbitrary V)), toTotal_expand, of_view,
    atBand_toLaurent, Category.assoc]

@[reassoc (attr := simp)] lemma app_intoTotal (ha : X.High a) (hx : x.Bound a) :
    x.app ha hx ≫ X.intoTotal ha = x.toTotal := by
  rw [← of_toTotal, app_of]

@[reassoc (attr := simp)] lemma pre_toTotal (f : U' ⟶ U) :
    (x.pre f).toTotal = f ≫ x.toTotal := by
  rw [← cancel_mono (X.expand (Classical.arbitrary V))]
  simp

@[reassoc (attr := simp)] lemma map_toTotal (m : X ⟶ Y) :
    (x.map m).toTotal = x.toTotal ≫ m.mapTotal := by
  rw [← cancel_mono (Y.expand (Classical.arbitrary V))]
  simp

@[simp] lemma zero_toTotal : (0 : X.Global U).toTotal = 0 := by
  rw [← cancel_mono (X.expand (Classical.arbitrary V))]
  simp

@[simp] lemma add_toTotal : (x+y).toTotal = x.toTotal + y.toTotal := by
  rw [← cancel_mono (X.expand (Classical.arbitrary V))]
  simp [Preadditive.add_comp]

@[simp] lemma neg_toTotal : (-x).toTotal = -x.toTotal :=
  neg_eq_of_add_eq_zero_right (by rw [← add_toTotal]; simp) |>.symm

@[simp] lemma sub_toTotal : (x-y).toTotal = x.toTotal - y.toTotal := by
  simp [sub_eq_add_neg]

@[simp] lemma sum_toTotal {I : Type*} (s : Finset I) (f : I → X.Global U) :
    (∑ i ∈ s, f i).toTotal = ∑ i ∈ s, (f i).toTotal := by
  classical
  induction s using Finset.induction_on <;> simp_all

end

variable [SubobjectComplete C]

lemma bound_iff (a : Pole V) : x.Bound a ↔ (X.cap a).Factors x.toTotal := by
  rw [Bound, ← Subobject.image_le_iff, cap, le_iInf_iff]
  apply forall_congr'; intro v
  rw [← Subobject.push_le_iff_le_pull, ← Subobject.image_comp, toTotal_expand,
    Subobject.image_le_iff, Band.Local.depth_iff]

lemma factors_mero_iff (S : Set V) :
    (X.mero S).Factors x.toTotal ↔ ∀ v ∉ S, (x.view v).Depth 0 := by
  rw [← Subobject.image_le_iff, mero, le_iInf_iff]
  apply forall_congr'; intro v
  rw [le_iInf_iff]
  apply forall_congr'; intro
  rw [← Subobject.push_le_iff_le_pull, ← Subobject.image_comp, toTotal_expand,
    Subobject.image_le_iff, Band.Local.depth_iff]

lemma factors_toTotal : ∃ a, (X.cap a).Factors x.toTotal :=
  let ⟨_,_,h⟩ := x.exists_bound
  ⟨_,(x.bound_iff _).mp h⟩

variable [Nonempty V]

lemma exists_global (f : U ⟶ X.total) (hf : ∃ a, (X.cap a).Factors f) :
    ∃ x : X.Global U, x.toTotal = f := by
  obtain ⟨a,h⟩ := hf
  obtain ⟨b,hb,ab⟩ := X.exists_high_ge a
  have g := Subobject.factors_of_le _ (X.cap_mono ab) h
  rw [X.cap_high hb, imageSubobject_mono] at g
  change ∃ g, g ≫ X.intoTotal hb = f at g
  obtain ⟨g,rfl⟩ := g
  exact ⟨of hb g, of_toTotal ..⟩

def ofTotal (f : U ⟶ X.total) (hf : ∃ a, (X.cap a).Factors f) : X.Global U :=
  (exists_global f hf).choose

@[reassoc (attr := simp)] lemma ofTotal_toTotal (f : U ⟶ X.total)
    (hf : ∃ a, (X.cap a).Factors f) : (ofTotal f hf).toTotal = f :=
  (exists_global f hf).choose_spec

@[simp] lemma toTotal_ofTotal : ofTotal x.toTotal x.factors_toTotal = x :=
  toTotal_injective (ofTotal_toTotal ..)

end Global

end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
