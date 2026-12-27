module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZeroCart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Prolong
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CalcCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Basic
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Colimits
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.HighTest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor

@[expose] public section
noncomputable section

/-!
# Vanish: Vanishing calculus
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

attribute [local instance] Abelian.hasFiniteBiproducts
open scoped List

variable {C T : Type*} [Category* C] [Abelian C]
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

namespace Widen
open _root_.HomologicalComplex HomologicalComplex

def Dies (X : ChDiagram T C) (d : T) (n : ℤ) : Prop :=
  IsZero ((cohom X n).obj d)

def Blank (X : ChDiagram T C) (d : T) : Prop :=
  ∀ n, Dies X d n

def Thin (X : ChDiagram T C) (d : T) : Prop :=
  ∀ n, n ≠ 0 → Dies X d n

variable {X Y : ChDiagram T C} {d : T} {n : ℤ}

namespace Dies

lemma iff {C T : Type*} [Category* C] [Abelian C]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {X : ChDiagram T C}
    {d : T} {n : ℤ} : Dies X d n ↔ (X.obj d).ExactAt n :=
  (exactAt_iff_isZero_homology _ _).symm

lemma iso (e : X ≅ Y) : Dies X d n ↔ Dies Y d n :=
  iff.trans ((exactAt_iff_of_quasiIsoAt (e.app d).hom n).trans iff.symm)

lemma lower : (∀ i < n, Dies X d i) ↔ (X.obj d).IsGE n := by
  simp [CochainComplex.isGE_iff, iff]

lemma upper : (∀ i > n, Dies X d i) ↔ (X.obj d).IsLE n := by
  simp [CochainComplex.isLE_iff, iff]

variable {ps qs : List (Cut T)}

lemma nil : Dies (KSlot X []) d n ↔ Dies X d n :=
  iso (KSlot.nil X)

lemma append : Dies (KSlot X (ps++qs)) d n ↔ Dies (KSlot (KSlot X qs) ps) d n :=
  iso (KSlot.append ..)

lemma perm (e : ps ~ qs) : Dies (KSlot X ps) d n ↔ Dies (KSlot X qs) d n :=
  iso (KSlot.perm _ e)

end Dies

lemma Blank.iff : Blank X d ↔ (X.obj d).Acyclic :=
  forall_congr' (fun _ => Dies.iff)

lemma Thin.iff : Thin X d ↔ InZero (X.obj d) := by
  rw [InZero, ← Dies.lower, ← Dies.upper]
  refine ⟨fun h => ⟨fun n hn => h n hn.ne,fun n hn => h n hn.ne'⟩,
    fun h n hn => (lt_or_gt_of_ne hn).elim (h.1 n) (h.2 n)⟩

lemma Thin.blank {C T : Type*} [Category* C] [Abelian C]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {X : ChDiagram T C}
    {d : T} (h : Thin X d) (h0 : IsZero ((H0 X).obj d)) : Blank X d := by
  intro n
  by_cases hn : n = 0
  · subst n; exact h0
  · exact h _ hn

lemma Thin.iso {C T : Type*} [Category* C] [Abelian C]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {X : ChDiagram T C} {d e : T} (hd : Thin X d) (he : Thin X e)
    (f : d ⟶ e) (h : IsIso ((H0 X).map f)) (n : ℤ) :
    IsIso ((cohom X n).map f) := by
  by_cases hn : n = 0
  · subst n; exact h
  · exact ⟨0,(hd n hn).eq_of_src _ _,(he n hn).eq_of_src _ _⟩

end Widen

namespace HCuts

open Widen
variable {p : Cut T} {X Y : ChDiagram T C} (h : HCuts X Y p)
variable {d e : T} {n : ℤ}
include h

variable (a : d + p.val = e)
include a

lemma start (u : Dies X e n) (v : Dies Y e (n-1)) :
    Dies X d n := by
  rw [eq_sub_of_add_eq a]
  exact (h.les e).isZero₁ n v u

lemma mid (u : Dies X d n) (v : Dies Y e n) :
    Dies X e n := by
  rw [eq_sub_of_add_eq a] at u
  exact (h.les e).isZero₂ n u v

lemma tail (u : Dies X d (n+1)) (v : Dies X e n) :
    Dies Y e n := by
  rw [eq_sub_of_add_eq a] at u
  exact (h.les e).isZero₃ n v u

lemma test (f : d ⟶ e) :
    Dies Y e n ↔ Epi ((cohom X n).map f) ∧ Mono ((cohom X (n+1)).map f) := by
  have := eq_sub_of_add_eq a
  subst d
  exact (h.les e).isZero₃_iff _

lemma blank_iff (f : d ⟶ e) :
    Blank Y e ↔ ∀ i, IsIso ((cohom X i).map f) := by
  have := eq_sub_of_add_eq a
  subst d
  refine ⟨fun k i => (h.les e).isIso_f i (k _) (k _),fun k i => ?_⟩
  exact (h.test a f).mpr ⟨inferInstance, inferInstance⟩

lemma thru (b : Blank Y e) (n : ℤ) :
    Dies X d n ↔ Dies X e n :=
  ⟨fun k => h.mid a k (b _), fun k => h.start a k (b _)⟩

lemma thin (u : Thin X d) (v : Thin X e) (f : d ⟶ e)
    (m : Mono ((H0 X).map f)) : Thin Y e := by
  intro n hn
  rw [h.test a f]
  refine ⟨(v n hn).epi _,?_⟩
  by_cases g : n+1 = 0
  · rw [g]; exact m
  · exact (u _ g).mono _

lemma ses (u : Thin X d) (f : d ⟶ e) (m : Mono ((H0 X).map f)) :
    IsSES ((H0 X).map f) ((h.π 0).app e) := by
  have := eq_sub_of_add_eq a
  subst d
  exact ⟨(h.les e).exact₂ 0,m,(h.les e).epi_g _ (u _ (by decide))⟩

end HCuts

namespace Widen

variable {X : ChDiagram T C} {d e : T} {n : ℤ}
variable {p q : Cut T} {ps : List (Cut T)}

/-- Choose a long exact sequence for a cut. -/
def oneLES (X : ChDiagram T C) (p : Cut T) :=
  (HCuts.single X p).some

/-- Choose a long exact sequence on a slot. -/
def slotLES (X : ChDiagram T C) (ps : List (Cut T)) (p : Cut T) :=
  (HCuts.cons X p ps).some

namespace Dies

lemma shrink (h : ∀ d, Dies (KSlot X (p::ps)) d n)
    (l : q ≤ p) (d : T) : Dies (KSlot X (q::ps)) d n := by
  let Y := KSlot X ps
  rw [(slotLES X ps q).test (sub_add_cancel ..) (backStep d q)]
  constructor
  · let f := homOfLE (sub_le_sub_left (show q.val ≤ p.val from l) d)
    let z := ((slotLES X ps p).test (sub_add_cancel ..) (f ≫ backStep d q)).mp (h d)
    have := z.1
    exact epi_of_epi_fac (h := (cohom Y n).map (f ≫ backStep d q)) ((cohom Y n).map_comp ..).symm
  · let f : d ⟶ d - q.val + p.val := homOfLE (by
      rw [sub_add_eq_add_sub,le_sub_iff_add_le,add_le_add_iff_left]
      exact l)
    let z := ((slotLES X ps p).test rfl (backStep d q ≫ f)).mp (h _)
    have := z.2
    exact mono_of_mono_fac (h := (cohom Y (n+1)).map (backStep d q ≫ f))
      ((cohom Y (n+1)).map_comp ..).symm

lemma recover (h : SlotAcyclic X [p,q]) (u : Dies X (d+p.val) n)
    (v : Dies X (d+q.val) n) (w : Dies X (d+p.val+q.val) (n-1)) :
    Dies X d n := by
  have t := isPullback_cohom (p := p) (q := q) rfl rfl rfl
    (stepR d p) (stepR d q) (stepR _ q) (stepL d p q) n
    ((h _ _).isZero_homology) ((h _ _).isZero_homology) w
  exact (IsZero.iff_id_eq_zero _).mpr (t.hom_ext (u.eq_of_tgt _ _) (v.eq_of_tgt _ _))

lemma pair (b : Dies X (d - q.val) (n+1))
    (c : Dies X (d - p.val) (n+1)) (hd : Dies X d n)
    (a : Dies X (d - p.val - q.val) (n+1+1)) :
    Dies (KSlot X [p,q]) d n :=
  (slotLES X [q] p).tail (sub_add_cancel ..)
    ((oneLES X q).tail (sub_add_cancel ..) a c)
    ((oneLES X q).tail (sub_add_cancel ..) b hd)

end Dies

lemma slot_acyclic (h : SlotAcyclic X [p,q]) (ps : List (Cut T)) :
    SlotAcyclic (KSlot X ps) [p,q] :=
  fun _ => Blank.iff.mp (fun _ => Dies.append.mp (Blank.iff.mpr
    (h.subperm (List.sublist_append_left _ _).subperm _) _))

lemma iso_quo {A B D E U V : C} {f : A ⟶ B} {g : A ⟶ D}
    {u : B ⟶ E} {v : D ⟶ E} (h : IsPushout f g u v)
    {a : B ⟶ U} {b : E ⟶ V} (s : IsSES f a) (t : IsSES v b)
    (m : U ⟶ V) (e : u ≫ b = a ≫ m) :
    IsIso m := by
  have := s.epi
  have := t.epi
  refine ⟨t.desc (h.desc a 0 (by rw [s.zero, comp_zero])) (by rw [h.inr_desc]), ?_, ?_⟩
  · rw [← cancel_epi a, ← assoc, ← e, assoc, t.g_desc,h.inl_desc, comp_id]
  · rw [← cancel_epi b,t.g_desc_assoc, comp_id]
    exact h.hom_ext (by rw [h.inl_desc_assoc, e]) (by rw [h.inr_desc_assoc,t.zero,zero_comp])

lemma pair_blank {a b c : T} (ab : a + p.val = b) (ac : a + q.val = c)
    (bd : b + q.val = d)
    (ta : Thin X a) (tb : Thin X b) (tc : Thin X c) (td : Thin X d)
    (f : a ⟶ b) (g : a ⟶ c) (u : b ⟶ d) (v : c ⟶ d)
    (mf : Mono ((H0 X).map f)) (mv : Mono ((H0 X).map v))
    (h : IsPushout ((H0 X).map f) ((H0 X).map g)
      ((H0 X).map u) ((H0 X).map v)) :
    Blank (KSlot X [p,q]) d := by
  have cd : c + p.val = d := by rw [← ac,add_right_comm,ab,bd]
  let cp := oneLES X p
  suffices k : Blank (KSlot X [q,p]) d from
    fun i => (Dies.perm (.swap ..)).mp (k i)
  apply ((slotLES X [p] q).blank_iff bd u).mpr
  exact (cp.thin ab ta tb f mf).iso (cp.thin cd tc td v mv) _
    (iso_quo h (cp.ses ab ta _ mf) (cp.ses cd tc _ mv) _ ((cp.π 0).naturality u))

end Widen
end BSD.P2

/-!
# Incidence: Incidence at high twists
-/

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

namespace Widen

open Filter
attribute [local instance] Abelian.hasFiniteBiproducts

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C : Type*} [Category* C] [Abelian C]
variable {I : Type*} [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
  [IsOrderedAddMonoid W] [IsDirectedOrder W]

variable {ρ : RayData I W T}
variable {X Y : ChDiagram T C}
variable {a b g : Cut T}

/-- Restriction to pair. -/
def project (X : ChDiagram T C) (a b) :
    H0 X ⟶ H0 (KSlot X [a,b]) :=
  (oneLES X b).π 0 ≫ (slotLES X [b] a).π 0

lemma project_a (d : T) :
    (H0 X).map (backStep d a) ≫ (project X a b).app d = 0 := by
  unfold project
  let p := (oneLES X b).π 0
  erw [NatTrans.comp_app,p.naturality_assoc,
    (((slotLES X [b] a).les d).exact₂ 0).zero,comp_zero]

lemma project_b (d : T) :
    (H0 X).map (backStep d b) ≫ (project X a b).app d = 0 := by
  erw [project,NatTrans.comp_app, ← assoc, (((oneLES X b).les d).exact₂ 0).zero,
    zero_comp]

structure CoversBoth (X : ChDiagram T C) (a b : Cut T) (d : T) : Prop where
  epi : Epi ((project X a b).app d)
  factor {Z : C} (f : (H0 X).obj d ⟶ Z)
    (ha : (H0 X).map (backStep d a) ≫ f = 0)
    (hb : (H0 X).map (backStep d b) ≫ f = 0) :
    ∃ g, (project X a b).app d ≫ g = f

lemma high_plus {W : Type} [AddCommGroup W] [PartialOrder W]
    [IsOrderedAddMonoid W] [IsDirectedOrder W] (ρ : RayData I W T) (x) : Tendsto (· + x) ρ.high ρ.high := ρ.high_shift x

lemma high_sub (ρ : RayData I W T) (x) : Tendsto (· - x) ρ.high ρ.high := by
  simp only [sub_eq_add_neg]; exact high_plus ρ _

private lemma high_thin {W : Type} [AddCommGroup W] [PartialOrder W]
    [IsOrderedAddMonoid W] [IsDirectedOrder W]
    {ρ : RayData I W T} {X : ChDiagram T C} (h : ρ.Sound X) : ∀ᶠ d in ρ.high, Thin X d :=
  h.high.mono fun _ => Thin.iff.mpr

lemma high_cover (h : ρ.Sound X) (a b : Cut T) :
    ∀ᶠ d in ρ.high, CoversBoth X a b d := by
  let p := oneLES X b
  let q := slotLES X [b] a
  have t := (high_sub ρ b.val).eventually (high_thin h)
  filter_upwards [t,(high_sub ρ a.val).eventually (high_thin h),
    (high_sub ρ a.val).eventually t] with d b1 a1 ab
  have := (p.les d).epi_g 0 (b1 1 (by decide))
  have := (p.les (d - a.val)).epi_g 0 (ab 1 (by decide))
  have := (q.les d).epi_g 0
    (p.tail (sub_add_cancel ..) (ab _ (by decide)) (a1 1 (by decide)))
  constructor
  · exact inferInstanceAs (Epi ((p.π 0).app d ≫ (q.π 0).app d))
  intro Z f ha hb
  unfold H0 at *
  let g := ((p.les d).exact₂ 0).desc f hb
  have t : (cohom _ 0).map (backStep d a) ≫ g = 0 := by
    rw [← cancel_epi ((p.π 0).app (d-a.val)), ← (p.π 0).naturality_assoc,
      ((p.les d).exact₂ 0).g_desc,ha,comp_zero]
  refine ⟨((q.les d).exact₂ 0).desc g t,?_⟩
  change ((p.π 0).app d ≫ (q.π 0).app d) ≫ _ = _
  rw [assoc,ExactPair.g_desc, ((p.les d).exact₂ 0).g_desc]

def Hit (H : T ⥤ C) (a b g : Cut T) (d : T) : Prop :=
  incImage H d g ≤ incImage H d a ⊔ incImage H d b

lemma guard_of_project (h : ρ.Sound X) (nn : SlotNonneg X [a,b])
    (z : ∀ᶠ d in ρ.high,
      (project X a b).app d ≫ (H0 (KSlot X [a,b])).map (stepR d g) = 0) :
    IsGuard X [a,b] g := by
  apply h.guard nn
  filter_upwards [high_cover h a b,z] with d p e
  have := p.epi
  exact (cancel_epi ((project X a b).app d)).mp (e.trans (comp_zero ..).symm)

lemma Hit.block {H : T ⥤ C} {d : T} (k : Hit H a b g d)
    {Z : C} (f : H.obj d ⟶ Z)
    (ha : H.map (backStep d a) ≫ f = 0)
    (hb : H.map (backStep d b) ≫ f = 0) :
    H.map (backStep d g) ≫ f = 0 := by
  simp only [Hit,incImage_eq] at k
  exact Subobject.image_le_kernel_iff.mp (k.trans (sup_le
    (Subobject.image_le_kernel_iff.mpr ha) (Subobject.image_le_kernel_iff.mpr hb)))

lemma guard_of_hit (h : ρ.Sound X) (nn : SlotNonneg X [a,b])
    (k : ∀ᶠ d in ρ.high, Hit (H0 X) a b g d) :
    IsGuard X [a,b] g := by
  apply guard_of_project h nn
  filter_upwards [(high_plus ρ g.val).eventually k] with d t
  rw [← (project X a b).naturality,
    show stepR d g = eqToHom (add_sub_cancel_right ..).symm ≫ backStep (d + g.val) g
      from Subsingleton.elim _ _,Functor.map_comp,assoc,
      t.block _ (project_a _) (project_b _),comp_zero]

lemma hit_of_guard (h : ρ.Sound X) (z : IsGuard X [a,b] g) :
    ∀ᶠ d in ρ.high, Hit (H0 X) a b g d := by
  filter_upwards [(high_sub ρ a.val).eventually
    ((high_sub ρ b.val).eventually (high_thin h))] with d t
  exact z.incidence d 0 (t 1 (by decide))

lemma guard_iff (h : ρ.Sound X) (nn : SlotNonneg X [a,b]) :
    IsGuard X [a,b] g ↔ ∀ d, incImage (H0 (KSlot X [b])) d g ≤
      incImage (H0 (KSlot X [b])) d a := by
  refine ⟨fun z d => z.image_cons d 0, fun t => guard_of_hit h nn ?_⟩
  filter_upwards [(high_sub ρ a.val).eventually
    ((high_sub ρ b.val).eventually (high_thin h))] with d k
  exact (oneLES X b).second (t d) (k 1 (by decide))

open Subobject

lemma push_inc (H : T ⥤ C) {d e : T} (l : d + b.val = e) (f : d ⟶ e) (a : Cut T) :
    (incImage H d a).push (H.map f) = incImage H e (a+b) := by
  rw [incImage, ← push_comp, ← H.map_comp]
  have i : e - (a+b).val = d - a.val := by
    rw [← l,show (a+b).val = a.val+b.val from rfl]
    abel
  rw [incImage,show backStep e (a+b) = eqToHom i ≫ (backStep d a ≫ f)
    from Subsingleton.elim _ _, H.map_comp (eqToHom i), push_comp, push_top (H.map (eqToHom i)),
    Subobject.image_eq_top_iff.mpr inferInstance]

lemma shrink_nn {ps : List (Cut T)} (h : SlotNonneg X (a::ps)) (l : g ≤ a) :
    SlotNonneg X (g::ps) :=
  fun _ => Dies.lower.mp (fun _ hi => Dies.shrink (fun _ => Dies.lower.mpr (h _) _ hi) l _)

lemma trim {u : Cut T} (h : ρ.Sound X) (nn : SlotNonneg X [a+u,b]) :
    IsGuard X [a+u,b] (g+u) ↔ IsGuard X [a,b] g := by
  have l : a ≤ a + u := show a.val ≤ _ from le_add_of_nonneg_right u.prop
  have m : u ≤ a + u := show u.val ≤ _ from le_add_of_nonneg_left a.prop
  rw [guard_iff h nn,guard_iff h (shrink_nn nn l)]
  constructor
  · intro z d
    have := (shrink_nn nn m).cutMono_cons.at' rfl (stepR d u)
    rw [← push_le_push_iff ((H0 (KSlot X [b])).map (stepR d u)),
      push_inc _ rfl, push_inc _ rfl]
    exact z _
  · intro z d
    rw [← push_inc _ (sub_add_cancel ..) (backStep d u),
      ← push_inc _ (sub_add_cancel ..) (backStep d u)]
    exact push_mono _ (z _)

lemma trim_both {u v : Cut T} (h : ρ.Sound X) (nn : SlotNonneg X [a+u,b+v]) :
    IsGuard X [a+u,b+v] (g+(u+v)) ↔ IsGuard X [a,b] g := by
  have l : a ≤ a + u := show a.val ≤ _ from le_add_of_nonneg_right u.prop
  rw [add_comm u v, ← add_assoc, trim h nn]
  have E := trim (g := g) h ((shrink_nn nn l).perm (.swap ..))
  exact ⟨fun z => (E.mp (z.perm (.swap ..))).perm (.swap ..),
    fun z => (E.mpr (z.perm (.swap ..))).perm (.swap ..)⟩

end Widen
end BSD.P2

/-!
# Hits: Incidence in a finite test
-/

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

namespace Widen
open Filter Subobject

section
variable {C B : Type*} [Category* C] [Abelian C] [Category* B] [Abelian B]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {p : T → Prop} {V : Subtype p ⥤ C} {X : ChDiagram T B} {a b g : Cut T}

variable (V) in
def part {d : T} (hd : p d) (a : Cut T) (ha : p (d - a.val)) : Subobject (V.obj ⟨d,hd⟩) :=
  imageSubobject (V.map (homOfLE (show (⟨_,ha⟩ : Subtype p) ≤ ⟨d,hd⟩ from (backStep d a).le)))

variable (V) in
def Hits (a b g : Cut T) (d : T) : Prop :=
  ∀ hd ha hb hg, part V (d := d) hd g hg ≤ part V hd a ha ⊔ part V hd b hb

variable (F : C ⥤ B) [F.Additive] [PreservesFiniteColimits F] [F.Faithful]

lemma hit_iff_part (h : Outputs (V ⋙ F) X)
    {d : T} (hd : p d) (ha : p (d-a.val)) (hb : p (d-b.val)) (hg : p (d-g.val)) :
    Hit (H0 X) a b g d ↔
      part V hd g hg ≤ part V hd a ha ⊔ part V hd b hb := by
  let e := h.iso.some
  let z : (H0 X).obj d ≅ F.obj (V.obj ⟨d,hd⟩) := e.app ⟨d,hd⟩
  have m (s : Cut T) (k : p (d-s.val)) :
      push z.hom (incImage (H0 X) d s) = fmap F (part V hd s k) := by
    rw [incImage_eq,← image_comp,part,fmap_image]
    let u : (H0 X).obj (d-s.val) ≅ F.obj (V.obj ⟨_,k⟩) := e.app ⟨_,k⟩
    symm
    rw [← image_comp_epi u.hom]
    exact congrArg (fun f => imageSubobject f) (e.hom.naturality (homOfLE (show (⟨_,k⟩ : Subtype p) ≤ ⟨d,hd⟩ from (backStep d s).le))).symm
  rw [Hit, ← push_le_push_iff z.hom, push_sup,m a ha,m b hb,m g hg,← fmap_sup,fmap_le_fmap_iff]

variable {I : Type*} [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
  [IsOrderedAddMonoid W] [IsDirectedOrder W] {r : RayData I W T}

lemma guard_iff_hits (h : Outputs (V ⋙ F) X) (s : r.Sound X)
    (nn : SlotNonneg X [a,b]) (hp : ∀ᶠ d in r.high, p d) :
    IsGuard X [a,b] g ↔ ∀ᶠ d in r.high, Hits V a b g d := by
  constructor
  · intro t
    filter_upwards [hit_of_guard s t] with d j hd ha hb hg
    exact (hit_iff_part F h hd ha hb hg).mp j
  · intro t
    apply guard_of_hit s nn
    have k (a : Cut T) := (high_sub r a.val).eventually hp
    filter_upwards [t,hp,k a,k b,k g] with d j hd ha hb hg
    exact (hit_iff_part F h hd ha hb hg).mpr (j hd ha hb hg)

end

section
universe v u
variable (C : Type u) [Category.{v} C] [Abelian C]

/-- View the finite sensor through an exact faithful embedding into Ab. -/
def FMAb := FM.embedding C ⋙ forget₂ _ AddCommGrpCat

instance : (FMAb C).Faithful := by unfold FMAb; infer_instance
instance : (FMAb C).Additive := by unfold FMAb; infer_instance

instance : PreservesFiniteLimits (FMAb C) := by
  have := preservesLimitsOfSize_shrink.{0,max v u,0,max v u}
    (forget₂ (ModuleCat.{max v u} (FM.R C)) AddCommGrpCat)
  unfold FMAb
  exact ⟨fun _ => inferInstance⟩

instance : PreservesFiniteColimits (FMAb C) := by
  have := preservesColimitsOfSize_shrink.{0,max v u,0,max v u}
    (forget₂ (ModuleCat.{max v u} (FM.R C)) AddCommGrpCat)
  unfold FMAb
  exact ⟨fun _ => inferInstance⟩

end

open Log

-- uniform hypotheses on widening fields

universe u
open Twist Port Filter
open scoped List
attribute [local instance] Abelian.hasFiniteBiproducts

variable {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
  [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
variable {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {r : P} {hr : 0 ≤ mass r}
variable {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
  [∀ j, Abelian (C j)] [∀ j, Length (C j)]
variable {I ι : Type} [Finite I]
variable {S : Seed L M hr C}

namespace Port
variable (w : Port S I ι)

abbrev scan (x : ι) (j : J) := w.sense x j ⋙ FMAb (C j)

lemma scan_zero {X Y : w.Cat} {f : X ⟶ Y}
    (h : ∀ x j, (w.scan x j).map f = 0) : f = 0 :=
  w.sense_zero (fun x j => (FMAb (C j)).map_injective ((h x j).trans (by rw [Functor.map_zero])))

end Port
end Widen
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
