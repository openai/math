module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Germ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Extend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Sheaf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.FlexibleQI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Cohomology

/-!
# Sheaves for germs and supports

For a closed embedding f : Y → X (metrizable), we work on Y with:

* S, the inverse image of the cochain sheaf.
  Sections: germs along Y.
* L, the subsheaf of germs supported along Y.
  Sections: cochains supported in Y.

Both are flabby. S acts on L (with appropriate coefficients). There is a natural map from S
to ordinary cochain sheaf on Y.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.LocalSupport

open Function Set Topology Filter TopologicalSpace

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (f : CMap Y X) (M : Type) [AddCommGroup M]

/-! ## S and germ cochains -/

abbrev S := (CoSheaf X M).pull f

abbrev germ (y : Y) : (Co X M).Hom ((S f M).stalk y) := CoSheaf.germ X M (f y)

def toS : (CoGerm (range f) M).Hom (S f M).Γ :=
  (KSub _ _).liftQ (((CoSheaf X M).toPull f).Γ.comp (CoSheaf.toΓ X M))
    (fun _ ha => Sheaf.Γ.ext fun y =>
      CoSheaf.germ_eq_zero.mpr (eventually_principal.mp (mem_KSub.mp ha) _ (mem_range_self y)))

variable {M} {N P : Type} [AddCommGroup N] [AddCommGroup P]

lemma toS_mk (a : Co X M) (y : Y) :
    toS f M (gMk (range f) M a) y = germ f M y a := by
  rw [toS,DG.Sub.liftQ_mkQ]
  rfl

lemma toS_pull (a : CoGerm (range f) M) :
    (CoSheaf.pull f M).adjoint.Γ (toS f M a) =
      CoSheaf.toΓ Y M (gRestr f.continuous subset_rfl M a) := by
  obtain ⟨a,rfl⟩ := gMk_surjective _ _ a
  rw [gRestr_gMk,toS,DG.Sub.liftQ_mkQ]
  exact CoSheaf.pull_toΓ f a

section
variable [MetrizableSpace X] (hf : IsInducing f)
include hf

lemma liftS (v : Set Y) (s : (S f M).ΓOn v) :
    ∃ a : Co X M, ∀ y : v, germ f M y.val a = s y := by
  obtain ⟨s,rfl⟩ := ((CoSheaf X M).toPull_ΓOn_bijective f hf
    (mapsTo_image f v) (surjOn_image f v)).surjective s
  obtain ⟨a,rfl⟩ := CoSheaf.toΓOn_surjective _ M s
  exact ⟨a, fun _ => rfl⟩

lemma toS_bijective : Bijective (toS f M) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr (fun a => ?_),fun s => ?_⟩
  · obtain ⟨a,rfl⟩ := gMk_surjective _ _ a
    intro e
    rw [gMk_eq_zero]
    rintro _ ⟨y,rfl⟩
    apply CoSheaf.germ_eq_zero.mp
    exact (toS_mk f a y).symm.trans (DFunLike.congr_fun e y)
  · obtain ⟨a,ha⟩ := liftS f hf _ ((S f M).res univ s)
    exact ⟨_, Sheaf.Γ.ext fun y => (toS_mk f a y).trans (ha ⟨y,trivial⟩)⟩

lemma S_flabby : (S f M).Flabby := by
  intro v _ s
  obtain ⟨a,ha⟩ := liftS f hf _ s
  exact ⟨toS f M (gMk _ _ a), Sheaf.Γ.ext fun y => (toS_mk f a y.val).trans (ha y)⟩

end

lemma gRestr_qi_of_sheaf [MetrizableSpace X] [MetrizableSpace Y] (hf : IsInducing f)
    (hq : (CoSheaf.pull f M).adjoint.Γ.QI) :
    (gRestr f.continuous subset_rfl M).QI := by
  apply (DG.Hom.qi_of_bijective _ (CoSheaf.toΓ_bijective Y M)).comp_left_iff.mp
  have e : (CoSheaf.pull f M).adjoint.Γ.comp (toS f M) =
      (CoSheaf.toΓ Y M).comp (gRestr f.continuous subset_rfl M) :=
    DFunLike.ext _ _ (toS_pull f)
  rw [← e]
  exact hq.comp (DG.Hom.qi_of_bijective _ (toS_bijective f hf))

lemma gRestr_qi [MetrizableSpace X]
    [StronglyLocallyContractibleSpace X] [StronglyLocallyContractibleSpace Y]
    (hf : IsEmbedding f) {t} (h : range f = t) (M : Type) [AddCommGroup M] :
    (gRestr f.continuous h.subset M).QI := by
  have := hf.metrizableSpace
  subst t
  apply gRestr_qi_of_sheaf f hf.isInducing
  have hs : (CoSheaf.pull f M).adjoint.QI := fun y => CoSheaf.pull_qi f M y
  exact hs.Γ_flabby (S_flabby f hf.isInducing) (fun _ _ => CoSheaf.res_surjective _ _)

lemma good_germ (y : Y) (a : Co X M) :
    (S f M).Good y (fun z => germ f M z a) :=
  (CoSheaf.good_germ (f y) a).pull f

/-! ## L and supported cochains -/

variable (M)

def localSub : (S f M).Sub where
  at_ y := ((germ f M y).comp (kι (outside (range f)) M)).range
  stable' {y s} hs h := by
    obtain ⟨a,ha⟩ := h
    exact ((good_germ f y a.val).eq hs ha).mono fun _ e => ⟨a,e⟩

abbrev L := (localSub f M).sheaf

def lip (y) : (CoIn (range f) M).Hom ((L f M).stalk y) :=
  ((germ f M y).comp (kι _ M)).codRestrict _ fun _ => ⟨_,rfl⟩

def toL : (CoIn (range f) M).Hom (L f M).Γ :=
  Sheaf.Γ.lift (lip f M) (fun a y => good_germ f y a.val)

lemma lip_surjective (y) : Surjective (lip f M y) :=
  fun s => let ⟨a,h⟩ := s.2; ⟨a,Subtype.ext h⟩

variable {M} {s : Set X}

lemma toL_apply (a : CoIn (range f) M) (y) : toL f M a y = lip f M y a := rfl

lemma lip_eq_zero {a : CoIn (range f) M} {y : Y} :
    lip f M y a = 0 ↔ zeroNear (f y) a.val :=
  Subtype.ext_iff.trans CoSheaf.germ_eq_zero

lemma zero_outside (a : CoIn s M) {x} (hx : x ∉ s) : zeroNear x a.val :=
  supp_subset_iff.mp (supp_in a) x hx

lemma toL_injective : Injective (toL f M) := by
  rw [injective_iff_map_eq_zero]
  intro a h
  refine Subtype.ext (forall_zeroNear.mp fun x => ?_)
  by_cases hx : x ∈ range f
  · obtain ⟨y,rfl⟩ := hx
    exact (lip_eq_zero f).mp (DFunLike.congr_fun h y)
  · exact zero_outside a hx

lemma zeroNear_germ_mem {y} {a : Co X M}
    (h : germ f M y a ∈ localSub f M y) :
    ∀ᶠ x in 𝓝 (f y), x ∉ range f → zeroNear x a := by
  obtain ⟨b,h⟩ := h
  have t := (CoSheaf.good_germ (f y) a).eq (CoSheaf.good_germ _ b.val) h.symm
  exact t.mono fun _ e hx => CoSheaf.germ_eq_zero.mp
    (e.trans (CoSheaf.germ_eq_zero.mpr (zero_outside b hx)))

section
variable [MetrizableSpace X] (hf : IsClosedEmbedding f)
include hf

lemma liftL (v : Set Y) (s : (L f M).ΓOn v) :
    ∃ a, ∀ y : v, lip f M y.val a = s y := by
  obtain ⟨b,hb⟩ := liftS f hf.isInducing v (((localSub f M).ι.on v) s)
  change ∀ y : v, germ f M y.val b = (s y).val at hb
  let U := interior {x | x ∉ range f → zeroNear x b}
  have hy (y : v) : f y.val ∈ U := mem_interior_iff_mem_nhds.mpr
    (zeroNear_germ_mem f (by rw [hb y]; exact (s y).2))
  have hj : IsOpenEmbedding (Subtype.val : U → X) :=
    isOpen_interior.isOpenEmbedding_subtypeVal
  have hv : supp (pull hj.continuous M b) ⊆ Subtype.val ⁻¹' range f :=
    supp_subset_iff.mpr fun x hx => (interior_subset x.2 hx).pull hj.continuous
  obtain ⟨a,e⟩ := kPullIn_surjective hj hf.isClosed_range rfl M
    ⟨_,mem_KSub_in.mpr hv⟩
  have ez := (pull_eq_zero hj (a := a.val - b)).mp
    (by rw [map_sub,sub_eq_zero]; exact congrArg Subtype.val e)
  exact ⟨a,fun y => Subtype.ext ((CoSheaf.germ_eq.mpr (ez ⟨_,hy y⟩)).trans (hb y))⟩

lemma toL_bijective : Bijective (toL f M) := by
  refine ⟨toL_injective f, fun s => ?_⟩
  obtain ⟨a,h⟩ := liftL f hf _ ((L f M).res univ s)
  exact ⟨a, Sheaf.Γ.ext fun y => h ⟨y,trivial⟩⟩

lemma L_flabby : (L f M).Flabby := by
  intro v _ s
  obtain ⟨a,h⟩ := liftL f hf v s
  exact ⟨toL f M a, Sheaf.Γ.ext h⟩

end

/-! ## Action -/

def action (p : M →+ N →+ P) : (S f M).Pair (L f N) (L f P) :=
  (((CoSheaf.cupWith X p).pull f).comp (S f M).id (localSub f N).ι).codRestrict _ (by
    intro y a b
    obtain ⟨a,rfl⟩ := CoSheaf.germ_surjective X M (f y) a
    obtain ⟨b,hb⟩ := lip_surjective f N y b
    rw [← hb]
    exact ⟨kLeftWith _ p a b,(CoSheaf.cupWith_germ p (f y) a b.val).symm⟩)

lemma action_lip (p : M →+ N →+ P) (y) (a : Co X M) (b : CoIn (range f) N) :
    action f p y (germ f M y a) (lip f N y b) = lip f P y (kLeftWith _ p a b) :=
  Subtype.ext (CoSheaf.cupWith_germ p (f y) a b.val)

lemma action_Γ (p : M →+ N →+ P)
    (a : CoGerm (range f) M) (b : CoIn (range f) N) :
    (action f p).Γ (toS f M a) (toL f N b) =
      toL f P (gActWith (range f) p a b) := by
  obtain ⟨a,rfl⟩ := gMk_surjective _ _ a
  rw [gActWith_gMk]
  refine Sheaf.Γ.ext fun y => ?_
  change action f p y (toS _ _ _ _) _ = _
  rw [toS_mk]
  exact action_lip f p y a b

lemma action_Γ_H (p : M →+ N →+ P)
    (a : (CoGerm (range f) M).H) (b : BettiIn (range f) N) :
    (action f p).Γ.H ((toS f M).H a) ((toL f N).H b) =
      (toL f P).H ((gActWith (range f) p).H a b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp [action_Γ]

/-! ## Scanning the stalk -/

variable {Z : Type} [TopologicalSpace Z] {q : Z → X} {z : Z} {y : Y}
  (hq : Continuous q) (hr : q ⁻¹' range f ⊆ {z}) (hy : q z = f y)

include hy in
lemma scan_well (a : CoIn (range f) M) (ha : lip f M y a = 0) :
    kPullIn hq hr M a = 0 := by
  refine Subtype.ext (forall_zeroNear.mp fun t => ?_)
  by_cases ht : t ∈ ({z} : Set Z)
  · obtain rfl : t = z := ht
    have H := (lip_eq_zero f).mp ha
    rw [← hy] at H
    exact H.pull hq
  · exact zero_outside _ ht

/-- A probe through y scans a supported germ into cochains supported at z. -/
def scan (M : Type) [AddCommGroup M] :
    ((L f M).stalk y).Hom (CoIn {z} M) :=
  (lip f M y).desc (kPullIn hq hr M) (lip_surjective f M y) (scan_well f hq hr hy)

lemma scan_lip (a : CoIn (range f) M) :
    scan f hq hr hy M (lip f M y a) = kPullIn hq hr M a :=
  DG.Hom.desc_apply ..

lemma scan_lip_H (a : BettiIn (range f) M) :
    (scan f hq hr hy M).H ((lip f M y).H a) = (kPullIn hq hr M).H a := by
  induction a using DG.H_induction; simp [scan_lip]

lemma scan_action_cnst (p : M →+ N →+ P) (m : M) (b) :
    scan f hq hr hy P (action f p y (germ f M y (cnst X M m)) b) =
      kCoeff _ (p m) (scan f hq hr hy N b) := by
  obtain ⟨b,rfl⟩ := lip_surjective f N y b
  rw [action_lip,scan_lip,scan_lip]
  apply Subtype.ext
  exact (congrArg (pull hq P) (cupWith_cnst_left p m b.val)).trans (pull_coeff ..)

lemma scan_action_bCnst (p : M →+ N →+ P) (m : M) (b) :
    (scan f hq hr hy P).H ((action f p y).H ((germ f M y).H (bCnst X M m)) b) =
      (kCoeff _ (p m)).H ((scan f hq hr hy N).H b) := by
  rw [← cl_cnst]
  induction b using DG.H_induction
  simp only [DG.Hom.H_cl, DG.Pair.H_cl]
  exact DG.cl_congr (scan_action_cnst ..)

lemma germ_bCnst_bijective [StronglyLocallyContractibleSpace X] (y : Y) :
    Bijective (fun m => (germ f M y).H (bCnst X M m)) := by
  let x := f y
  let D := (Sheaf.constant X M).stalk x
  have h : ∀ m, D.Cycle m := fun _ => rfl
  have e : (fun m => (germ f M y).H (bCnst X M m)) =
      (CoSheaf.cnst X M x).H ∘ D.classIso h := by
    funext m
    rw [← cl_cnst,DG.Hom.H_cl,comp_apply,DG.classIso_apply,DG.Hom.H_cl]
    exact DG.cl_congr (CoSheaf.cnst_apply x m).symm
  rw [e]
  exact (CoSheaf.cnst_qi M x).bijective.comp (D.bijective_classIso h)

variable {W : Type} [TopologicalSpace W]

lemma kPull_scan_H {i : W → Z} {w : W} (hi : Continuous i) (hs : i ⁻¹' {z} ⊆ {w})
    (hs' : (q ∘ i) ⁻¹' range f ⊆ {w}) (hy' : (q ∘ i) w = f y) (a) :
    (kPullIn hi hs M).H ((scan f hq hr hy M).H a) =
      (scan f (hq.comp hi) hs' hy' M).H a := by
  rw [← DG.Hom.comp_apply, ← DG.Hom.H_comp]
  congr 2
  apply DFunLike.ext; intro b
  obtain ⟨b,rfl⟩ := lip_surjective f M y b
  rw [DG.Hom.comp_apply, scan_lip,scan_lip]
  exact kPull_kPull ..

/-! ## From a local tile to the stalk -/

variable [MetrizableSpace X] (hf : IsClosedEmbedding f)
  {j : W → X} {t : Set W}
  (hj : IsOpenEmbedding j) (ht : j ⁻¹' range f = t)

open Classical in
/-- From cochains on an open to the stalk; zero if outside. -/
def place (y : Y) (M : Type) [AddCommGroup M] :
    (CoIn t M).Hom ((L f M).stalk y) :=
  if h : f y ∈ range j then
    (kPullIn hj.continuous ht.subset M).desc (lip f M y)
      (kPullIn_surjective hj hf.isClosed_range ht M)
      (by
        intro a e
        obtain ⟨w,hw⟩ := h
        rw [lip_eq_zero,← hw]
        exact (pull_eq_zero hj).mp (congrArg Subtype.val e) w)
  else 0

lemma place_lip (h : f y ∈ range j) (a : CoIn (range f) M) :
    place f hf hj ht y M (kPullIn hj.continuous ht.subset M a) = lip f M y a := by
  rw [place,_root_.dite_eq_left h]; exact DG.Hom.desc_apply ..

lemma place_good (h : f y ∈ range j) (a : CoIn t M) :
    (L f M).Good y (fun v => place f hf hj ht v M a) := by
  obtain ⟨a,rfl⟩ := kPullIn_surjective hj hf.isClosed_range ht M a
  refine ((toL f M a).good y).congr ?_
  filter_upwards [f.tendsto y (hj.isOpen_range.mem_nhds h)] with v hv
  exact (place_lip f hf hj ht hv a).symm

lemma place_good_H (h : f y ∈ range j) (a : BettiIn t M) :
    (L f M).H.Good y (fun v => (place f hf hj ht v M).H a) := by
  obtain ⟨a,ha,rfl⟩ := (CoIn t M).exists_cl a
  simp only [DG.Hom.H_cl]
  exact (place_good f hf hj ht h a).cl _

lemma scan_place_H {g : Z → W} (hg : Continuous g) (hs : g ⁻¹' t ⊆ {z})
    (e : q = j ∘ g) (a : BettiIn t M) :
    (scan f hq hr hy M).H ((place f hf hj ht y M).H a) = (kPullIn hg hs M).H a := by
  rw [← DG.Hom.comp_apply, ← DG.Hom.H_comp]
  subst q
  congr 2
  apply DFunLike.ext; intro b
  obtain ⟨b,rfl⟩ := kPullIn_surjective hj hf.isClosed_range ht M b
  rw [DG.Hom.comp_apply, place_lip f hf hj ht ⟨_,hy⟩, scan_lip]
  symm
  exact kPull_kPull ..

lemma place_cover (a : ((L f M).stalk y).H) :
    ∃ D ∈ 𝓝 (f y), ∀ {W : Type} [TopologicalSpace W] {j : W → X} {t : Set W}
      (hj : IsOpenEmbedding j) (ht : j ⁻¹' range f = t),
      f y ∈ range j → range j ⊆ D →
      ∃ b, (place f hf hj ht y M).H b = a := by
  obtain ⟨a,ha,rfl⟩ := DG.exists_cl _ a
  obtain ⟨a,rfl⟩ := lip_surjective f M y a
  have hd : lip f M y ((CoIn _ M).d a) = 0 := ((lip f M y).d_apply₀ a).symm.trans ha
  refine ⟨_,((lip_eq_zero f).mp hd).eventually, ?_⟩
  intro W _ j t hj ht h hD
  have hb : (CoIn t M).Cycle (kPullIn hj.continuous ht.subset M a) := by
    rw [DG.Cycle,DG.Hom.d_apply₀]
    exact Subtype.ext ((pull_eq_zero hj).mpr (fun w => hD (mem_range_self w)))
  exact ⟨(CoIn t M).cl _ hb, by rw [DG.Hom.H_cl]; exact DG.cl_congr (place_lip f hf hj ht h a)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.LocalSupport
