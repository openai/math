module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Bounds
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Product

/-!
# Approximation for wide systems

Given finite T in S and depth bounds there, if some high pole supported on S
has exactly these bounds (automatic when T is finite and strictly smaller than S),
then simultaneous approximation in Laurent objects to those depths by meromorphic
sections is an epimorphism.

Consequences: presentations for the principal parts quotient via tails; excision
for meromorphic systems.
-/

public section
noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
namespace BSD.P4.Wide

variable {V : Type} {C : Type u} [Category.{v} C] [Abelian C]
    [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]

open FM Subobject

variable [SubobjectComplete C] (X : Wide V C) {S T : Set V}

abbrev cuts (T : Set V) (d : T → ℝ) (v : T) :=
  ((X.band v.val).depth (d v)).quot

def cutParts (S T : Set V) (d : T → ℝ) : X.M S ⟶ ∏ᶜ X.cuts T d :=
  Pi.lift fun v => X.loc S v.val ≫ ((X.band v.val).depth (d v)).proj

@[reassoc (attr := simp)] lemma cutParts_π (S T : Set V) (d : T → ℝ) (v : T) :
    X.cutParts S T d ≫ Pi.π _ v =
      X.loc S v.val ≫ ((X.band v.val).depth (d v)).proj :=
  Pi.lift_comp_π ..

lemma kernel_cutParts (S T : Set V) (d : T → ℝ) :
    kernelSubobject (X.cutParts S T d) = X.window S T d := by
  have h (v : T) :
      ((X.band v.val).depth (d v)).pull (X.loc S v.val) =
        kernelSubobject (X.cutParts S T d ≫ Pi.π _ v) := by
    rw [cutParts_π, kernel_comp, ← pull_bot, pull_proj_bot]
  apply le_antisymm
  · apply le_iInf
    intro v
    rw [h, kernel_comp]
    exact kernel_le_pull ..
  · rw [le_kernel_iff]
    apply Pi.hom_ext
    intro v
    rw [Category.assoc, zero_comp, ← le_kernel_iff, ← h]
    exact X.window_le ..

lemma cutParts_exact (S T : Set V) (d : T → ℝ) :
    ∃ w, (ShortComplex.mk (X.window S T d).arrow (X.cutParts S T d) w).Exact := by
  refine ⟨le_kernel_iff.mp (X.kernel_cutParts S T d).ge, ?_⟩
  rw [exact_mk_iff]
  intro x hx
  change x ∈ X.window S T d
  rwa [← kernel_cutParts, mem_kernelSubobject]

private lemma ap_cutParts_π (d : T → ℝ) (x : El (X.M S)) (v : T) :
    ap (Pi.π _ v) (ap (X.cutParts S T d) x) =
      ap ((X.band v.val).depth (d v)).proj (ap (X.loc S v.val) x) := by
  rw [← ap_comp, cutParts_π, ap_comp]

section Approx

variable [AB5OfSize.{0,0} C] [Finite T] [DecidableEq T]

private lemma hit_jet (h : T ⊆ S) (a : X.OpenPole S) (v : T)
    (l : ℝ) (y : El ((X.band v.val).J l)) :
    ap (Pi.ι (X.cuts T (depths T a.val)) v)
      (ap ((X.band v.val).depth (-a.val v.val)).proj
        (ap ((X.band v.val).jetι l) y)) ∈
          imageSubobject (X.cutParts S T (depths T a.val)) := by
  let b := a.val.update v.val (max (a.val v.val) (-l))
  have hab : Bump v.val a.val b := Bump.update (le_max_left ..)
  have hb := a.property.1.mono hab.le
  have hs : Allowed S b := (a.property.2.bump (h v.property) hab).allowed
  have hl : -b v.val ≤ l := by
    rw [neg_le, show b v.val = max _ _ from update_self_apply ..]
    exact le_max_right ..
  let y' := ap ((X.band v.val).jetInc hl) y
  have hy : ap ((X.band v.val).jetι _) y' = ap ((X.band v.val).jetι _) y := by
    dsimp only [y']
    rw [← ap_comp, Band.jetInc_ι]
  have := (X.exact.bump a.property.1 hab).epi
  obtain ⟨x,hx⟩ := surjective_ap (X.read v.val (-a.val v.val) hb le_rfl)
    (ap ((X.band v.val).jetπ _ _) y')
  rw [mem_imageSubobject]
  refine ⟨ap (X.ofE S hb hs) x, ?_⟩
  apply pi_ext
  intro w
  rw [ap_cutParts_π, ← ap_comp (X.ofE _ _ _) _, X.ofE_loc S hb hs w.val le_rfl, ap_comp]
  by_cases hw : v = w
  · subst w
    rw [ap_pi_π_ι, ← hy, ← sub_eq_zero, ← map_sub,
      ap_proj_eq_zero, ← map_sub, ← mem_pull, Band.pull_depth, mem_kernelSubobject,
      map_sub, ← ap_comp, jetRead_π, hx, sub_self]
  · rw [ap_pi_π_ι_ne hw, ap_proj_eq_zero]
    have he : depths T a.val w = -b w.val :=
      congrArg Neg.neg (hab.away (fun h => hw (Subtype.ext h.symm)))
    rw [he, Band.depth, mem_imageSubobject]
    exact ⟨_, rfl⟩

private lemma hit_axis (h : T ⊆ S) (a : X.OpenPole S) (v : T)
    (y : El (X.cuts T (depths T a.val) v)) :
    ap (Pi.ι (X.cuts T (depths T a.val)) v) y ∈
      imageSubobject (X.cutParts S T (depths T a.val)) := by
  let q := ((X.band v.val).depth (-a.val v.val)).proj
  let f := q ≫ Pi.ι (X.cuts T (depths T a.val)) v
  have hu : (⊤ : Subobject (X.band v.val).L) ≤
      pull f (imageSubobject (X.cutParts S T (depths T a.val))) := by
    rw [← (X.band v.val).iSup_depth]
    apply iSup_le
    intro l
    rw [le_iff]
    intro z hz
    rw [Band.depth, mem_imageSubobject] at hz
    obtain ⟨z, rfl⟩ := hz
    rw [mem_pull]
    dsimp only [f]
    rw [ap_comp]
    exact X.hit_jet h a v l z
  obtain ⟨z,rfl⟩ := surjective_ap q y
  rw [← ap_comp, ← mem_pull]
  exact mem_of_le hu (mem_top z)

end Approx

section
variable [AB5OfSize.{0,0} C]

lemma epi_cutParts [Finite T] (h : T ⊆ S) (a : X.OpenPole S) :
    Epi (X.cutParts S T (depths T a.val)) := by
  classical
  let := Fintype.ofFinite T
  rw [← image_eq_top_iff, ← top_le_iff, le_iff]
  intro y _
  rw [← sum_pi_eta _ y]
  exact Subobject.sum_mem _ fun v _ => X.hit_axis h a v _

lemma epi_cutParts_of_ssubset [Finite T] (h : T ⊂ S) (d : T → ℝ) :
    Epi (X.cutParts S T d) := by
  obtain ⟨a,rfl⟩ := X.exists_anchor h d
  exact X.epi_cutParts h.subset a

end

/-! ### Presentations of Y -/

section
omit [SubobjectComplete C]

def reduction (S : Set V) (d : S → ℝ) : X.adeles S ⟶ ∏ᶜ X.cuts S d :=
  Limits.Pi.map fun v => ((X.band v.val).depth (d v)).proj

@[reassoc (attr := simp)] lemma reduction_π (S : Set V) (d : S → ℝ) (v : S) :
    X.reduction S d ≫ Pi.π _ v =
      Pi.π (fun w : S => (X.band w.val).L) v ≫ ((X.band v.val).depth (d v)).proj :=
  Pi.map_π ..

@[reassoc (attr := simp)] lemma tailsIn_reduction (S : Set V) (d : S → ℝ) :
    X.tailsIn S d ≫ X.reduction S d = 0 := by
  apply Pi.hom_ext
  intro v
  rw [Category.assoc, reduction_π, tailsIn_π_assoc, zero_comp]
  have h : (X.band v.val).jetι (d v) ≫ ((X.band v.val).depth (d v)).proj = 0 := by
    rw [← image_le_kernel_iff, ← pull_bot, pull_proj_bot]
    exact le_rfl
  rw [h, comp_zero]

variable [AB5OfSize.{0,0} C]

instance (S : Set V) (d : S → ℝ) : Mono (X.tailsIn S d) where
  right_cancellation f g h := by
    apply Pi.hom_ext
    intro v
    rw [← cancel_mono ((X.band v.val).jetι (d v)), Category.assoc,
      Category.assoc, ← X.tailsIn_π S d v, ← Category.assoc, ← Category.assoc g, h]

lemma tails_reduction_shortExact (S : Set V) [Finite S] (d : S → ℝ) :
    (ShortComplex.mk _ _ (X.tailsIn_reduction S d)).ShortExact := by
  rw [shortExact_mk_iff]
  refine ⟨injective_ap _, ?_, ?_⟩
  · intro y hy
    have h (v : S) : ∃ z, ap ((X.band v.val).jetι (d v)) z =
        ap (Pi.π (fun w : S => (X.band w.val).L) v) y := by
      rw [← mem_imageSubobject, ← Band.depth_eq_image, ← ap_proj_eq_zero,
        ← ap_comp, ← reduction_π, ap_comp, hy, map_zero]
    choose z hz using h
    refine ⟨piTuple _ z, ?_⟩
    apply pi_ext
    intro v
    rw [← ap_comp, tailsIn_π, ap_comp, ap_piTuple, hz]
  · intro y
    choose z hz using fun v => surjective_ap ((X.band v.val).depth (d v)).proj
      (ap (Pi.π (X.cuts S d) v) y)
    refine ⟨piTuple _ z, ?_⟩
    apply pi_ext
    intro v
    rw [← ap_comp, reduction_π, ap_comp, ap_piTuple, hz]

end

@[reassoc (attr := simp)] lemma diag_reduction (S : Set V) (d : S → ℝ) :
    X.diag S ≫ X.reduction S d = X.cutParts S S d := by
  apply Pi.hom_ext; simp

private lemma tailsY_ker (d : S → ℝ) (x : El (X.tails S d))
    (hx : ap (X.tailsY S d) x = 0) :
    ∃ y ∈ X.window S S d, ap (X.diag S) y = ap (X.tailsIn S d) x := by
  rw [tailsY, ap_comp, cokernel_iff] at hx
  obtain ⟨y, hy⟩ := hx
  refine ⟨y, ?_, hy⟩
  rw [← kernel_cutParts, mem_kernelSubobject, ← diag_reduction, ap_comp, hy,
    ← ap_comp, tailsIn_reduction, ap_zero]

variable [AB5OfSize.{0,0} C]

lemma tails_low [Nonempty V] {a : Pole V} (ha : X.Low a) (hs : Supported S a) :
    Mono (X.tailsY S (depths S a)) := by
  rw [← kernel_eq_bot_iff, ← le_bot_iff, le_iff]
  intro x hx
  rw [mem_kernelSubobject] at hx
  obtain ⟨y, hy, hyx⟩ := X.tailsY_ker _ _ hx
  rw [X.window_low ha hs, mem_bot] at hy
  rw [mem_bot]
  apply injective_ap (X.tailsIn S (depths S a))
  rw [← hyx, hy, map_zero, map_zero]

lemma tails_high [Finite S] [Nonempty S] {a : Pole V}
    (ha : X.High a) (hs : Supported S a) :
    (ShortComplex.mk _ _ (X.tailsRead_Y S ha hs.allowed)).ShortExact := by
  have : Nonempty V := ⟨(Classical.arbitrary S).val⟩
  rw [shortExact_mk_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [← FM.mono_iff_injective]
    have : Mono (X.tailsRead S ha ≫ X.tailsIn S (depths S a)) := by
      rw [X.tailsRead_in S ha hs.allowed]; infer_instance
    exact mono_of_mono _ (X.tailsIn S (depths S a))
  · intro x hx
    obtain ⟨y,hy,hyx⟩ := X.tailsY_ker _ _ hx
    rw [X.window_high ha hs, mem_imageSubobject] at hy
    obtain ⟨z,rfl⟩ := hy
    refine ⟨z, injective_ap (X.tailsIn S (depths S a)) ?_⟩
    rw [← ap_comp, X.tailsRead_in S ha hs.allowed, ap_comp, hyx]
  · intro y
    obtain ⟨z, rfl⟩ := surjective_ap (cokernel.π (X.diag S)) y
    have : Epi (X.cutParts S S (depths S a)) :=
      X.epi_cutParts rfl.subset ⟨a,ha,hs⟩
    obtain ⟨m, hm⟩ := surjective_ap (X.cutParts S S (depths S a))
      (ap (X.reduction S (depths S a)) z)
    have hm' : ap (X.reduction S (depths S a)) (z - ap (X.diag S) m) = 0 := by
      rw [map_sub, ← ap_comp, diag_reduction, hm, sub_self]
    obtain ⟨x, hx⟩ := (exact_mk_iff ..).mp (X.tails_reduction_shortExact _ _).exact _ hm'
    refine ⟨x, ?_⟩
    rw [tailsY, ap_comp, hx, map_sub, ap_cokernel_π, sub_zero]

/-! ### Single-place excision -/

section

variable {v : V} (h : S ⊆ T) (hv : v ∉ S)

lemma excision_zero :
    biprod.lift (X.enlarge h) (X.locJet hv) ≫
      biprod.desc (X.loc T v) (-(X.band v).jetι 0) = 0 := by
  simp

omit [AB5OfSize.{0,0} C] in
lemma enlarge_image (hout : ∀ w ∈ T, w ∉ S → w = v)
    (hv : v ∉ S) :
    imageSubobject (X.enlarge h) = ((X.band v).depth 0).pull (X.loc T v) := by
  apply push_injective (X.mero T).arrow
  rw [← image_comp, X.enlarge_arrow, imageSubobject_mono, mk_arrow,
    loc, pull_comp, push_pull, imageSubobject_mono, mk_arrow]
  apply le_antisymm (le_inf (X.mero_mono h) (X.mero_le hv))
  apply le_iInf
  intro w
  apply le_iInf
  intro hw
  by_cases hw' : w ∈ T
  · rw [hout w hw' hw]
    exact _root_.inf_le_right
  · exact _root_.inf_le_left.trans (X.mero_le hw')

lemma excision [Nonempty S] (hvT : v ∈ T)
    (hout : ∀ w ∈ T, w ∉ S → w = v) :
    (ShortComplex.mk _ _ (X.excision_zero h hv)).ShortExact := by
  rw [shortExact_mk_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    exact injective_ap (X.enlarge h) (by simpa using congrArg (ap biprod.fst) hxy)
  · intro z hz
    obtain ⟨x,y,rfl⟩ := biPair_surjective z
    have hy : ap (X.loc T v) x = ap ((X.band v).jetι 0) y := by
      simpa [← sub_eq_add_neg, sub_eq_zero] using hz
    have hx : x ∈ imageSubobject (X.enlarge h) := by
      rw [X.enlarge_image h hout hv, mem_pull, hy, Band.depth, mem_imageSubobject]
      exact ⟨y,rfl⟩
    obtain ⟨m,rfl⟩ := (mem_imageSubobject ..).mp hx
    have hm : ap (X.locJet hv) m = y := by
      apply injective_ap ((X.band v).jetι 0)
      rw [← hy, ← ap_comp, locJet_ι, ← ap_comp, enlarge_loc]
    exact ⟨m, by rw [ap_biprod_lift, hm]⟩
  · intro z
    have hvT' : {v} ⊂ T := by
      refine ⟨Set.singleton_subset_iff.mpr hvT, fun hw => ?_⟩
      let w := Classical.arbitrary S
      have : w.val = v := hw (h w.property)
      exact hv (this ▸ w.property)
    let j : ({v} : Set V) := ⟨v, rfl⟩
    have := X.epi_cutParts_of_ssubset hvT' 0
    have hemi : Epi (X.loc T v ≫ ((X.band v).depth 0).proj) := by
      change Epi (X.loc T j.val ≫ ((X.band j.val).depth ((0 : ({v} : Set V) → ℝ) j)).proj)
      rw [← X.cutParts_π T {v} 0 j]
      infer_instance
    obtain ⟨x,hx⟩ := surjective_ap (X.loc T v ≫ ((X.band v).depth 0).proj)
      (ap ((X.band v).depth 0).proj z)
    have hm : ap (X.loc T v) x - z ∈ (X.band v).depth 0 := by
      rw [← ap_proj_eq_zero, map_sub, ← ap_comp, hx, sub_self]
    rw [Band.depth, mem_imageSubobject] at hm
    obtain ⟨y,hy⟩ := hm
    refine ⟨biPair x y, ?_⟩
    simp [hy]

end

end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
