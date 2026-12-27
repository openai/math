module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SlotExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CartSq
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LES
import OAI.NumberTheory.BirchSwinnertonDyer.Limits
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components

/-! # Cartesian and guard images at degree zero

Consequences of slot nonnegativity and of the guard axiom, for sections in a frame
or more generally any diagram of complexes. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2

open _root_.CategoryTheory CategoryTheory Limits SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C T : Type*} [Category* C]
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

abbrev backStep (d : T) (p : Cut T) : d - p.val ⟶ d :=
  homOfLE (sub_le_self _ p.2)

/-- Increases by p are monic. -/
def CutMono (F : T ⥤ C) (p : Cut T) : Prop :=
  ∀ d, Mono (F.map (backStep d p))

variable {p q g : Cut T}

namespace CutMono

variable {F : T ⥤ C}

lemma at' (h : CutMono F p) {d e} (he : d + p.val = e) (f : d ⟶ e) : Mono (F.map f) := by
  have hd : d = e - p.val := eq_sub_of_add_eq he
  subst d
  exact h e

lemma zero (F : T ⥤ C) : CutMono F 0 := by
  intro d
  have : IsIso (backStep d 0) := (eqToIso (sub_zero d)).isIso_hom
  infer_instance

lemma add (h : CutMono F p) (k : CutMono F q) : CutMono F (p+q) := by
  intro d
  have hd : d - (p+q).val + q.val = d - p.val := by
    rw [show (p+q).val = p.val + q.val from rfl, ← sub_sub, sub_add_cancel]
  let f := homOfLE (le_of_eq_of_le (eq_sub_of_add_eq hd) (sub_le_self _ q.2))
  rw [show backStep d (p+q) = f ≫ backStep d p from Subsingleton.elim .., F.map_comp]
  have := k.at' hd f
  have := h d
  infer_instance

lemma of_le (h : CutMono F p) (le : q ≤ p) : CutMono F q := by
  intro d
  let f : d ⟶ d - q.val + p.val := homOfLE (by
    calc d = d - q.val + q.val := (sub_add_cancel _ _).symm
      _ ≤ _ := add_le_add_right (show q.val ≤ p.val from le) _)
  have : Mono (F.map (backStep d q) ≫ F.map f) := by
    rw [← F.map_comp]; exact h.at' rfl _
  exact mono_of_mono _ (F.map f)

end CutMono

variable [Abelian C] {R : ChDiagram T C} {ps : List (Cut T)}

/-- A cut long exact sequence. -/
structure HCuts (R S : ChDiagram T C) (p : Cut T) where
  π (i) : cohom R i ⟶ cohom S i
  les (d) : LES (fun i => (cohom R i).map (backStep d p)) (fun i => (π i).app d)
  ladder {c d} (u : c - p.val ⟶ d - p.val) (v : c ⟶ d) :
    (les c).Ladder (les d)
      (fun i => (cohom R i).map u) (fun i => (cohom R i).map v)
      (fun i => (cohom S i).map v)

namespace HCuts

lemma single (R : ChDiagram T C) (p : Cut T) :
    Nonempty (HCuts R (KSlot R [p]) p) := by
  exact ⟨⟨fun i => Functor.whiskerRight (Slot.res [p] R)
    (HomologicalComplex.homologyFunctor _ _ i), Slot.les p R,
    fun _ v => Slot.map_ladder p R v⟩⟩

/-- Transport in target. -/
def trans {S S' : ChDiagram T C} (h : HCuts R S p) (e : ∀ i, cohom S i ≅ cohom S' i) :
    HCuts R S' p where
  π i := h.π i ≫ (e i).hom
  les d := (h.les d).ofIso (fun _ => Iso.refl _) (fun _ => Iso.refl _) (fun i => (e i).app d)
    (by simp) (by simp)
  ladder {a b} u v := by
    let k := h.ladder u v
    refine ⟨k.comm₁,fun i => ?_,fun i j hij => ?_⟩
    · exact ((h.π i ≫ (e i).hom).naturality v)
    simp only [LES.ofIso,Iso.refl_hom,Category.comp_id,Iso.app_inv,
      (e i).inv.naturality_assoc,k.comm₃',Category.assoc]

lemma cons (R : ChDiagram T C) (p : Cut T) (ps) :
    Nonempty (HCuts (KSlot R ps) (KSlot R (p :: ps)) p) := by
  obtain ⟨h⟩ := single (KSlot R ps) p
  exact ⟨h.trans (fun _ => Functor.isoWhiskerRight (KSlot.append R [p] ps).symm _)⟩

variable {S : ChDiagram T C} {i : ℤ}

lemma cutMono (h : HCuts R S p) (hS : ∀ d, (S.obj d).IsGE i) :
    CutMono (cohom R i) p := by
  intro d
  have := hS d
  exact (h.les d).mono_f _ (CochainComplex.isZero_of_isGE _ i _)

lemma exact' (h : HCuts R S p) {d e} (he : d + p.val = e) (f : d ⟶ e) :
    ExactPair ((cohom R i).map f) ((h.π i).app e) := by
  have hd : d = e - p.val := eq_sub_of_add_eq he
  subst d
  exact (h.les _).exact₂ i

open FM in
lemma cart (h : HCuts R S p) (hS : ∀ d, (S.obj d).IsGE i)
    (hq : CutMono (cohom S i) q) : CartSq (cohom R i) p q := by
  intro d
  let F := cohom R i
  have w : F.map (stepR d p) ≫ F.map (stepR _ q) =
      F.map (stepR d q) ≫ F.map (stepL d p q) := by rw [← F.map_comp,← F.map_comp];rfl
  have hp := h.cutMono hS
  have comm := add_right_comm d q.val p.val
  have := hp.at' rfl (stepR d p)
  have := hp.at' comm (stepL d p q)
  have := hq.at' rfl (stepR (d+p.val) q)
  rw [FM.isPullback_iff]
  refine ⟨w, fun _ _ e => injective_ap _ e.1, fun x y e => ?_⟩
  have hx : ap ((h.π i).app _) x = 0 := by
    apply injective_ap ((cohom S i).map (stepR _ q))
    rw [map_zero,← ap_comp, ← (h.π i).naturality,ap_comp,e,
      ← ap_comp, (h.exact' comm _).zero]
    simp
  obtain ⟨z,rfl⟩ := (FM.exact_mk_iff ..).mp (h.exact' rfl (stepR d p)).exact x hx
  exact ⟨z,rfl,injective_ap ((cohom R i).map (stepL d p q))
    (by rw [← ap_comp, ← w, ap_comp,e])⟩

end HCuts

lemma SlotNonneg.cutMono (h : SlotNonneg R [p]) : CutMono (H0 R) p :=
  (HCuts.single R p).some.cutMono h

lemma SlotNonneg.cutMono_cons (h : SlotNonneg R (p :: ps)) :
    CutMono (H0 (KSlot R ps)) p :=
  (HCuts.cons R p ps).some.cutMono h

lemma SlotNonneg.cartSq_clean (hp : SlotNonneg R [p]) (hpq : SlotNonneg R [p,q]) :
    CartSq (H0 R) p q :=
  (HCuts.single R p).some.cart hp (hpq.perm (.swap ..)).cutMono_cons

lemma SlotNonneg.cartSq_cons_clean (hp : SlotNonneg R (p::ps)) (hpq : SlotNonneg R (p::q::ps)) :
    CartSq (H0 (KSlot R ps)) p q :=
  (HCuts.cons R p ps).some.cart hp (hpq.perm (.swap ..)).cutMono_cons

namespace IsFrame

variable {I P S : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
variable {lo hi : I → W} {G : Rules (Twist I P S)}
variable {V : ChDiagram (Twist I P S) C} (h : IsFrame lo hi G V)
variable {a b : Cut (Twist I P S)}
include h

lemma cutMono_H0 [Finite I] (a) : CutMono (H0 V) a :=
  Twist.cut_induction _ (.zero _) (fun _ _ => CutMono.add)
    (fun _ _ => SlotNonneg.cutMono (h.single (.unary ..)).ge)
    (fun _ _ ij _ => SlotNonneg.cutMono (h.single (.seam ij _)).ge) a

lemma mono_H0 [Finite I] {d e} (f : d ⟶ e) : Mono ((H0 V).map f) :=
  (h.cutMono_H0 (Cut.ofLE f.le)).at' (by simp) _

lemma cartSq_H0 (hc : Contact a b) : CartSq (H0 V) a b := by
  have ha : OneCut a := by cases hc <;> constructor <;> assumption
  exact SlotNonneg.cartSq_clean (h.single ha).ge (h.contact hc).ge

lemma cartSq_H0_cr (i) {p q} (ha : apart p.val q.val) :
    CartSq (H0 V) (unaryCut i p) (unaryCut i q) :=
  SlotNonneg.cartSq_clean (h.single (.unary ..)).ge (SlotAcyclic.nonneg (h.cr i ha))

end IsFrame

/-! ## Guard incidence -/

open Subobject

/-- Image of increase. -/
def incImage (F : T ⥤ C) (d : T) (p : Cut T) : Subobject (F.obj d) :=
  push (F.map (backStep d p)) ⊤

lemma incImage_eq (F : T ⥤ C) (d) (p) :
    incImage F d p = imageSubobject (F.map (backStep d p)) :=
  push_top _

lemma incImage_anti (F : T ⥤ C) (d) (h : p ≤ q) :
    incImage F d q ≤ incImage F d p := by
  rw [incImage, show backStep d q =
    homOfLE (sub_le_sub_left (show p.val ≤ q.val from h) d) ≫ backStep d p from
    Subsingleton.elim .., F.map_comp, push_comp, incImage]
  exact push_mono _ le_top

lemma incImage_push {F G : T ⥤ C} (α : F ⟶ G) (d) (p) :
    (incImage F d p).push (α.app d) ≤ incImage G d p := by
  rw [incImage,incImage,← push_comp,α.naturality,push_comp]
  exact push_mono _ le_top

lemma incImage_push_eq {F G : T ⥤ C} (α : F ⟶ G) (d) (p) [Epi (α.app (d-p.val))] :
    (incImage F d p).push (α.app d) = incImage G d p := by
  rw [incImage,incImage,← push_comp,α.naturality,push_comp,push_top,
    image_eq_top_iff.mpr inferInstance]

lemma IsGuard.incImage_eq_bot (h : IsGuard R ps g) (d) (i) :
    incImage (cohom (KSlot R ps) i) d g = ⊥ := by
  obtain ⟨x,rfl⟩ : ∃ x, d = x + g.val := ⟨_,(sub_add_cancel ..).symm⟩
  rw [incImage,show backStep (x + g.val) g =
    eqToHom (add_sub_cancel_right ..) ≫ _ from Subsingleton.elim ..,
    (cohom _ i).map_comp,h x i, comp_zero,push_zero]

namespace HCuts

variable {S : ChDiagram T C} {i : ℤ}

open FM in
lemma img (h : HCuts R S p) (i : ℤ) (d) :
    kernelSubobject ((h.π i).app d) = incImage (cohom R i) d p := by
  rw [incImage_eq,FM.ext_iff]
  intro
  rw [mem_kernelSubobject,mem_imageSubobject]
  refine ⟨(FM.exact_mk_iff ..).mp ((h.les d).exact₂ i).exact _, ?_⟩
  rintro ⟨x,rfl⟩
  rw [← ap_comp,((h.les d).exact₂ i).zero]
  simp

lemma first (h : HCuts R S p) {d} (hg : incImage (cohom S i) d g = ⊥) :
    incImage (cohom R i) d g ≤ incImage (cohom R i) d p := by
  rw [← h.img,← pull_bot,← push_le_iff_le_pull,← hg]
  exact incImage_push ..

lemma second (h : HCuts R S q) {d}
    (hg : incImage (cohom S i) d g ≤ incImage (cohom S i) d p)
    (hz : IsZero ((R.obj (d-p.val-q.val)).homology (i+1))) :
    incImage (cohom R i) d g ≤ incImage (cohom R i) d p ⊔ incImage (cohom R i) d q := by
  have := (h.les _).epi_g _ hz
  rw [sup_comm,← h.img,← pull_push,← push_le_iff_le_pull,incImage_push_eq _ _ p]
  exact (incImage_push ..).trans hg

end HCuts

namespace IsGuard

lemma image (h : IsGuard R [p] g) (d) (i) :
    incImage (cohom R i) d g ≤ incImage (cohom R i) d p :=
  (HCuts.single ..).some.first (h.incImage_eq_bot d i)

lemma image_cons (h : IsGuard R (p :: ps) g) (d) (i) :
    incImage (cohom (KSlot R ps) i) d g ≤ incImage (cohom (KSlot R ps) i) d p :=
  (HCuts.cons ..).some.first (h.incImage_eq_bot d i)

lemma incidence (h : IsGuard R [p,q] g) (d) (i)
    (hz : IsZero ((R.obj (d-p.val-q.val)).homology (i+1))) :
    incImage (cohom R i) d g ≤ incImage (cohom R i) d p ⊔ incImage (cohom R i) d q :=
  (HCuts.single ..).some.second (h.image_cons d i) hz

lemma incidence_cons (h : IsGuard R (p :: q :: ps) g) (d) (i)
    (hz : IsZero (((KSlot R ps).obj (d-p.val-q.val)).homology (i+1))) :
    incImage (cohom (KSlot R ps) i) d g ≤
      incImage (cohom (KSlot R ps) i) d p ⊔ incImage (cohom (KSlot R ps) i) d q :=
  (HCuts.cons ..).some.second (h.image_cons d i) hz

end IsGuard

end BSD.P2

/-! ## Full Cartesian squares without individual-slot assumptions -/

namespace BSD.SharedCat.LES.Ladder

open _root_.CategoryTheory CategoryTheory Limits FM

variable {D : Type*} [Category* D] [Abelian D]
  {A B C A' B' C' : ℤ → D}
  {f : ∀ i, A i ⟶ B i} {g : ∀ i, B i ⟶ C i} {s : LES f g}
  {f' : ∀ i, A' i ⟶ B' i} {g' : ∀ i, B' i ⟶ C' i} {t : LES f' g'}
  {a : ∀ i, A i ⟶ A' i} {b : ∀ i, B i ⟶ B' i} {c : ∀ i, C i ⟶ C' i}
  (h : s.Ladder t a b c)

include h

private lemma pair_lift (i) (he : Epi (c (i-1))) (hm : Mono (c i))
    (x : El (B i)) (y : El (A' i)) (e : ap (b i) x = ap (f' i) y) :
    ∃ z, ap (f i) z = x ∧ ap (a i) z = y := by
  have hx : ap (g i) x = 0 := by
    apply injective_ap (c i)
    rw [map_zero, ← ap_comp, ← h.comm₂,ap_comp,e,
      ← ap_comp, (t.exact₂ i).zero]
    simp
  obtain ⟨z,rfl⟩ := (FM.exact_mk_iff ..).mp (s.exact₂ i).exact x hx
  have hy : ap (f' i) (y - ap (a i) z) = 0 := by
    rw [map_sub,← ap_comp,h.comm₁,ap_comp,e,sub_self]
  have hi := sub_add_cancel i (1:ℤ)
  obtain ⟨w,hw⟩ := (FM.exact_mk_iff ..).mp (t.exact₁' _ _ hi).exact _ hy
  obtain ⟨v,rfl⟩ := surjective_ap (c (i-1)) w
  refine ⟨z + ap (s.δ' _ _ hi) v, ?_, ?_⟩
  · rw [map_add, ← ap_comp,(s.exact₁' ..).zero]
    simp
  · rw [map_add, ← ap_comp, ← h.comm₃',ap_comp,hw,add_sub_cancel]

lemma isPullback (i) (he : IsIso (c (i-1))) (hm : Mono (c i)) (hz : IsZero (B' (i-1))) :
    IsPullback (f i) (a i) (b i) (f' i) := by
  rw [FM.isPullback_iff]
  refine ⟨(h.comm₁ i).symm,?_,h.pair_lift i inferInstance hm⟩
  rintro x y ⟨e,k⟩
  have hi := sub_add_cancel i (1:ℤ)
  obtain ⟨z,hz'⟩ := (FM.exact_mk_iff ..).mp (s.exact₁' _ _ hi).exact (x-y)
    (by rw [map_sub,e,sub_self])
  have : Mono (t.δ' _ _ hi) := (t.exact₃' ..).mono_iff.mpr (hz.eq_of_src ..)
  have h0 : z = 0 := by
    apply injective_ap (c _)
    apply injective_ap (t.δ' _ _ hi)
    rw [map_zero,map_zero, ← ap_comp,h.comm₃',ap_comp,hz',map_sub,k,sub_self]
  exact sub_eq_zero.mp (by rw [← hz',h0,map_zero])

lemma isPushout (i) (he : Epi (c (i-1))) (hm : IsIso (c i)) (hz : IsZero (A (i+1))) :
    IsPushout (f i) (a i) (b i) (f' i) := by
  have w := (h.comm₁ i).symm
  have : Epi (biprod.desc (b i) (f' i)) := by
    have := s.epi_g _ hz
    rw [FM.epi_iff_surjective]
    intro z
    obtain ⟨u,hu⟩ := surjective_ap (c i) (ap (g' i) z)
    obtain ⟨x,rfl⟩ := surjective_ap (g i) u
    obtain ⟨y,hy⟩ := (FM.exact_mk_iff ..).mp (t.exact₂ i).exact (z - ap (b i) x)
      (by rw [map_sub, ← ap_comp,h.comm₂,ap_comp,hu,sub_self])
    exact ⟨biPair x y,by simp [hy]⟩
  have ex : ExactPair (biprod.lift (f i) (-a i)) (biprod.desc (b i) (f' i)) := by
    refine ⟨by simp [w], ?_⟩
    rw [FM.exact_mk_iff]
    intro x hx
    obtain ⟨x,y,rfl⟩ := biPair_surjective x
    obtain ⟨z,hz₁,hz₂⟩ := h.pair_lift i he inferInstance x (-y)
      (by simpa [← eq_neg_iff_add_eq_zero] using hx)
    exact ⟨z,by simp [hz₁,hz₂]⟩
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk w
    (fun r => ex.desc (biprod.desc r.inl r.inr) (by simp [r.condition])) ?_ ?_ ?_)
  · intro r; rw [← biprod.inl_desc_assoc (b i) (f' i), ex.g_desc,biprod.inl_desc]
  · intro r; rw [← biprod.inr_desc_assoc (b i) (f' i), ex.g_desc,biprod.inr_desc]
  · intro r m h1 h2
    rw [← cancel_epi (biprod.desc (b i) (f' i)),ex.g_desc]
    ext <;> simp [h1,h2]

end BSD.SharedCat.LES.Ladder

namespace BSD.P2

open _root_.CategoryTheory CategoryTheory Limits SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C T : Type*} [Category* C] [Abelian C]
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {p q : Cut T} {R : ChDiagram T C}

section

variable {a b c d : T} (ab : a + p.val = b) (ac : a + q.val = c) (bd : b + q.val = d)
  (f : a ⟶ b) (g : a ⟶ c) (r : b ⟶ d) (s : c ⟶ d)
include ab ac bd

lemma isPullback_cohom (i : ℤ)
    (h₂ : IsZero (((KSlot R [p,q]).obj d).homology (i-1-1)))
    (h₁ : IsZero (((KSlot R [p,q]).obj d).homology (i-1)))
    (hd : IsZero ((R.obj d).homology (i-1))) :
    IsPullback ((cohom R i).map f) ((cohom R i).map g)
      ((cohom R i).map r) ((cohom R i).map s) := by
  have ec : c = d - p.val := by rw [← bd, ← ab, ← ac, add_right_comm,add_sub_cancel_right]
  have ea := eq_sub_of_add_eq ac
  have eb := eq_sub_of_add_eq bd
  clear ab ac bd
  subst a b c
  obtain ⟨H⟩ := HCuts.single R q
  obtain ⟨K⟩ := HCuts.cons R p [q]
  exact ((H.ladder f s).isPullback i ((K.les d).isIso_f _ h₂ h₁) ((K.les d).mono_f i h₁) hd).flip

lemma isPushout_cohom (i : ℤ)
    (h₁ : IsZero (((KSlot R [p,q]).obj d).homology (i-1)))
    (h₀ : IsZero (((KSlot R [p,q]).obj d).homology i))
    (ha : IsZero ((R.obj a).homology (i+1))) :
    IsPushout ((cohom R i).map f) ((cohom R i).map g)
      ((cohom R i).map r) ((cohom R i).map s) := by
  have ec : c = d - p.val := by rw [← bd, ← ab, ← ac, add_right_comm,add_sub_cancel_right]
  have ea := eq_sub_of_add_eq ac
  have eb := eq_sub_of_add_eq bd
  clear ab ac bd
  subst a b c
  obtain ⟨H⟩ := HCuts.single R q
  obtain ⟨K⟩ := HCuts.cons R p [q]
  exact ((H.ladder f s).isPushout i ((K.les d).epi_f _ h₁) ((K.les d).isIso_f i h₁ h₀) ha).flip

lemma SlotAcyclic.isPushout_H0 (h : SlotAcyclic R [p,q])
    (ha : IsZero ((R.obj a).homology 1)) :
    IsPushout ((H0 R).map f) ((H0 R).map g)
      ((H0 R).map r) ((H0 R).map s) :=
  isPushout_cohom ab ac bd _ _ _ _ _
    (h d _).isZero_homology (h d _).isZero_homology ha

end

lemma SlotNonneg.cartSq (h : SlotNonneg R [p,q]) (hR : ∀ d, (R.obj d).IsGE 0) :
    CartSq (H0 R) p q := by
  intro d
  have := h (d + p.val + q.val)
  apply isPullback_cohom (p:=p) (q:=q) rfl rfl rfl
  all_goals exact CochainComplex.isZero_of_isGE _ 0 _

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
