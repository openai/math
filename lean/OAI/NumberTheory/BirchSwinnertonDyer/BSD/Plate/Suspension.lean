module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Calibration
public import Mathlib.Topology.Homotopy.Contractible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.SES
import Mathlib.Analysis.Convex.Contractible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Pair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BettiPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy

@[expose] public noncomputable section

/-!
# Suspension with supports

Pullback along `ℝ × X → X` identifies cohomology supported in closed S
with that supported in `ℝ × S`. A step 0-cochain on ℝ allows us to
split this latter complex through two acyclic complexes, supported in
half-lines times S. This gives `suspension_bijective` in support `[a,b] × S`
for a ≤ 0 ≤ b: promote a class x to dh × x where h is the step cochain.
Iterate for the package `Template`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Sing

open Function Set Topology Filter
open scoped unitInterval

/-! ### Homotopy -/

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {M : Type} [AddCommGroup M]
  {s : Set X} {t : Set Y}

theorem kPullIn_homotopy {f g : X → Y}
    (hs : IsClosed s)
    (hf : Continuous f) (hfs : f ⁻¹' t ⊆ s)
    (hg : Continuous g) (hgs : g ⁻¹' t ⊆ s)
    (H : I × X → Y) (hc : Continuous H)
    (h : ∀ τ x, H (τ,x) ∈ t → x ∈ s)
    (h₀ : ∀ x, H (0,x) = f x)
    (h₁ : ∀ x, H (1,x) = g x)
    (a : BettiIn t M) :
    (kPullIn hf hfs M).H a = (kPullIn hg hgs M).H a := by
  let U : Set X := sᶜ
  let V : Set Y := tᶜ
  let i : U → V := fun x => ⟨f x, fun h => x.2 (hfs h)⟩
  let j : U → V := fun x => ⟨g x, fun h => x.2 (hgs h)⟩
  let K : I × U → V := fun p => ⟨H (p.1,p.2), fun h' => p.2.2 (h _ _ h')⟩
  have hi : Continuous i := by unfold i; fun_prop
  have hj : Continuous j := by unfold j; fun_prop
  have hk : Continuous K := by unfold K; fun_prop
  have d := continuous_subtype_val (p := fun x => x ∈ U)
  have b := continuous_subtype_val (p := fun y => y ∈ V)
  have k : 𝓟 (range (Subtype.val : V → Y)) ≤ outside t := by rw [Subtype.range_val]; exact le_rfl
  apply (kRel_qi_open hs.isOpen_compl.isOpenEmbedding_subtypeVal (Subtype.range_val) M).injective
  erw [← bRelPull_kRel d _ b k hi hf (fun _ => rfl),
      ← bRelPull_kRel d _ b k hj hg (fun _ => rfl)]
  rw [bRelPull_homotopy d b hi hf _ hj hg (fun _ => rfl) K H hk hc
    (fun _ _ => rfl) (fun _ => Subtype.ext (h₀ _)) h₀ (fun _ => Subtype.ext (h₁ _)) h₁]

theorem kPullIn_eq_id {g : X → X}
    (hs : IsClosed s) (hg : Continuous g) (hgs : g ⁻¹' s ⊆ s)
    (H : I × X → X) (hc : Continuous H)
    (h : ∀ τ x, H (τ,x) ∈ s → x ∈ s)
    (h₀ : ∀ x, H (0,x) = x)
    (h₁ : ∀ x, H (1,x) = g x)
    (a : BettiIn s M) :
    (kPullIn hg hgs M).H a = a := by
  rw [← kPullIn_homotopy hs continuous_id subset_rfl _ _ H hc h h₀ h₁]; simp [kPullIn]

theorem kPullIn_snd_qi (X : Type) [TopologicalSpace X] [ContractibleSpace X]
    (ht : IsClosed t) (M : Type) [AddCommGroup M] :
    (kPullIn (f := Prod.snd (α := X)) continuous_snd (t := t) subset_rfl M).QI := by
  obtain ⟨x,⟨h⟩⟩ := id_nullhomotopic X
  let g := Prod.mk x (β := Y)
  have hg : Continuous g := by unfold g; fun_prop
  have hgt : g ⁻¹' Prod.snd ⁻¹' t ⊆ t := subset_rfl
  refine bijective_iff_has_inverse.mpr ⟨(kPullIn hg hgt M).H, fun a => ?_, fun a => ?_⟩
  · rw [kPull_kPull_H]
    exact show (kPull continuous_id tendsto_id M).H a = a from by simp
  · rw [kPull_kPull_H]
    exact kPullIn_eq_id (ht.preimage continuous_snd) (hg.comp continuous_snd) subset_rfl
      (fun z => (h (z.1,z.2.1),z.2.2)) (by fun_prop) (fun _ _ => id)
      (fun z => Prod.ext (h.apply_zero _) rfl)
      (fun z => Prod.ext (h.apply_one _) rfl) _

namespace Ray

variable (s M)

/-! ### Suspension -/

/-- Supports in a half-line times s give acyclic cohomology. -/
theorem strip (hs : IsClosed s) {u : Set ℝ}
    (hu : IsClosed u) (hv : Convex ℝ uᶜ) (hne : uᶜ.Nonempty) :
    (CoIn (u ×ˢ s) M).Acyclic := by
  obtain ⟨z,hz⟩ := hne
  let g (p : ℝ × X) := (z,p.2)
  have hg : Continuous g := by unfold g; fun_prop
  have hempty : ∀ p, g p ∉ u ×ˢ s := fun _ h => hz h.1
  have hgs : g ⁻¹' (u ×ˢ s) ⊆ u ×ˢ s := fun _ h => (hempty _ h).elim
  have he : kPullIn hg hgs M = 0 := DG.Hom.ext fun a => Subtype.ext
    (pull_zero_of_support hg fun _ h => hempty _ (supp_in a h))
  let H (p : I × (ℝ × X)) := ((1-(p.1:ℝ)) • p.2.1 + (p.1:ℝ) • z,p.2.2)
  have hc : Continuous H := by unfold H; fun_prop
  refine DG.acyclic_iff.mpr fun a => ?_
  rw [← kPullIn_eq_id (hu.prod hs) hg hgs H hc _ (by simp [H]) (by simp [H,g]) a, he]
  · simp
  · intro τ x h
    refine ⟨?_, h.2⟩
    by_contra hn
    exact hv hn hz (sub_nonneg.mpr τ.2.2) τ.2.1 (sub_add_cancel ..) h.1

variable (a b : ℝ)

def both : (CoIn (Icc a b ×ˢ s) M).Hom
    ((CoIn (Ici a ×ˢ s) M).prod (CoIn (Iic b ×ˢ s) M)) :=
  (kSubset (prod_mono Icc_subset_Ici_self subset_rfl) M).prod
    (-kSubset (prod_mono Icc_subset_Iic_self subset_rfl) M)

def combine :
    ((CoIn (Ici a ×ˢ s) M).prod (CoIn (Iic b ×ˢ s) M)).Hom
      (CoIn ((Prod.snd (α := ℝ)) ⁻¹' s) M) :=
  (kSubset (fun _ h => h.2) M).coprod (kSubset (fun _ h => h.2) M)

theorem coe_combine (p) : (combine M s a b p).1 = p.1.1 + p.2.1 := rfl

variable {a b}

theorem split (ha : a ≤ 0) (hb : 0 ≤ b)
    (x : CoIn ((Prod.snd (α := ℝ)) ⁻¹' s) M) :
    ∃ z, combine M s a b z = x ∧ z.1.1 = cut (Prod.fst ⁻¹' Ici (0:ℝ)) x.1 := by
  let U : Set (ℝ × X) := Prod.fst ⁻¹' Ici (0:ℝ)
  have l : closure U ⊆ Prod.fst ⁻¹' Ici a :=
    closure_minimal (fun _ h => le_trans ha h) (isClosed_Ici.preimage continuous_fst)
  have r : closure Uᶜ ⊆ Prod.fst ⁻¹' Iic b :=
    closure_minimal (fun x h => le_trans (lt_of_not_ge (show ¬0 ≤ x.1 from h)).le hb)
      (isClosed_Iic.preimage continuous_fst)
  exact ⟨(⟨_,mem_KSub_in.mpr ((supp_cut U _).trans (inter_subset_inter l (supp_in x)))⟩,
          ⟨_,mem_KSub_in.mpr ((supp_cut Uᶜ _).trans (inter_subset_inter r (supp_in x)))⟩),
    Subtype.ext (cut_add_compl ..), rfl⟩

theorem ses (ha : a ≤ 0) (hb : 0 ≤ b) :
    DG.SES (both M s a b) (combine M s a b) := by
  constructor
  · intro x y h
    exact Subtype.ext (without_expected_type congrArg Subtype.val (congrArg Prod.fst h))
  · rintro ⟨x,y⟩
    constructor
    · intro h
      have e : x.1 = -y.1 := eq_neg_of_add_eq_zero_left (congrArg Subtype.val h)
      refine ⟨⟨x.1,mem_KSub_in.mpr ?_⟩,Prod.ext rfl (Subtype.ext (neg_eq_iff_eq_neg.mpr e))⟩
      have ht : supp x.1 ⊆ Iic b ×ˢ s := by rw [e,supp_neg]; exact supp_in y
      exact fun _ h => ⟨⟨(supp_in x h).1,(ht h).1⟩,(ht h).2⟩
    · rintro ⟨z,h⟩
      rw [← h]; exact Subtype.ext (without_expected_type add_neg_cancel z.1)
  · intro x
    obtain ⟨z,h,_⟩ := split M s ha hb x
    exact ⟨z,h⟩

omit [TopologicalSpace X] in
theorem outside_strip (ha : a ≤ 0) (hb : 0 ≤ b) :
    outside (Icc a b ×ˢ s) ≤ (outside ({0} : Set ℝ)).coprod (outside s) := by
  rw [outside_prod]
  exact coprod_mono (outside_le_outside.mpr (singleton_subset_iff.mpr ⟨ha,hb⟩)) le_rfl

theorem suspend (ha : a ≤ 0) (hb : 0 ≤ b) (x : BettiIn s M) :
    (ses M s ha hb).δ ((kPullIn continuous_snd subset_rfl M).H x) =
      (kOuterWith (outside_strip s ha hb) .smul).H spark x := by
  let p := kPullIn (f := Prod.snd (α := ℝ)) continuous_snd (t := s) subset_rfl M
  have S := ses M s ha hb
  obtain ⟨v,hv,rfl⟩ := DG.exists_cl _ x
  obtain ⟨z,hz,h⟩ := split M s ha hb (p v)
  obtain ⟨w,_,dw⟩ := S.exists_lift_d (y := z) (by rw [hz]; exact p.cycle hv)
  rw [DG.Hom.H_cl, S.δ_eq _ z hz dw,spark,DG.Pair.H_cl]
  refine DG.cl_congr (Subtype.ext ?_)
  have e : w.1 = (Co _ M).d z.1.1 :=
    without_expected_type congrArg Subtype.val (congrArg Prod.fst dw)
  have v0 := (DG.Sub.dg_cycle.mp hv).eq
  rw [e,h,coe_kOuterWith,cut]
  change (Co _ M).d (cupWith _ _ _ (pull continuous_snd M v.1)) = _
  rw [← pull_selector continuous_fst, ← outerWith_eq,DG.Pair.d_apply,v0,map_zero,add_zero]
  rfl

theorem suspension_bijective (ha : a ≤ 0) (hb : 0 ≤ b) (hs : IsClosed s) :
    Bijective (fun x : BettiIn s M => (kOuterWith (outside_strip s ha hb) .smul).H spark x) := by
  have hδ := (ses M s ha hb).triangle.δ_bijective_iff_acyclic.mpr
    (DG.acyclic_prod.mpr
      ⟨strip M s hs isClosed_Ici (by rw [compl_Ici]; exact convex_Iio _)
          (by rw [compl_Ici]; exact nonempty_Iio),
       strip M s hs isClosed_Iic (by rw [compl_Iic]; exact convex_Ioi _)
          (by rw [compl_Iic]; exact nonempty_Ioi)⟩)
  simp_rw [← suspend M s ha hb]
  exact hδ.comp (kPullIn_snd_qi ℝ hs M)

theorem suspension_zero [T1Space X] (x : X) :
    Bijective (fun v : BettiIn {x} M => (kOuterWith (outside_pair 0 x) .smul).H spark v) := by
  suffices ∀ t : Set (ℝ × X), t = Icc 0 0 ×ˢ {x} →
      ∀ h : outside t ≤ (outside {0}).coprod (outside {x}),
      Bijective (fun v : BettiIn {x} M => (kOuterWith h .smul).H spark v) from
    this _ (by simp) _
  rintro _ rfl _
  exact suspension_bijective M _ le_rfl le_rfl isClosed_singleton

end Ray

/-! ### Cofinality with compact supports -/

/-- Through arbitrarily large compact sets, supported cohomology stays concentrated
near x. -/
def Packable (x : X) : Prop :=
  ∀ K : Set X, IsCompact K → ∃ L : Set X, ∃ h : {x} ⊆ L,
    K ⊆ L ∧ IsCompact L ∧ ∀ M : Type, [AddCommGroup M] → (kSubset h M).QI

theorem Packable.pack_bijective {x : X} (hx : Packable x)
    (M : Type) [AddCommGroup M] : Bijective (pack x M) := by
  apply (liftTest _).mpr
  intro a b ha e
  obtain ⟨L,h,hb,hL,q⟩ := hx _ (supp_compact b)
  obtain ⟨u,v,du,dv⟩ := (liftTest _).mp (q M) a
    ⟨b.1,mem_KSub_in.mpr hb⟩ ha
    (Subtype.ext (without_expected_type congrArg Subtype.val e))
  exact ⟨u,kCompact hL M v,du,Subtype.ext (without_expected_type congrArg Subtype.val dv)⟩

theorem packable_seed [Subsingleton X] (x : X) : Packable x :=
  fun _ _ => ⟨_,subset_rfl,fun _ _ => Subsingleton.elim _ _,isCompact_singleton,
    fun _ _ => kIncl_QI _ le_rfl _⟩

theorem Packable.suspend [T2Space X] {x : X} (hx : Packable x) :
    Packable ((0:ℝ),x) := by
  intro K hK
  obtain ⟨L,h,hL,hc,q⟩ := hx _ (hK.image continuous_snd)
  have hf := (hK.image continuous_fst).insert 0
  obtain ⟨a,ha⟩ := hf.bddBelow
  obtain ⟨b,hb⟩ := hf.bddAbove
  have ea : a ≤ 0 := ha (mem_insert _ _)
  have eb : 0 ≤ b := hb (mem_insert _ _)
  refine ⟨Icc a b ×ˢ L, singleton_subset_iff.mpr ⟨⟨ea,eb⟩,h rfl⟩, ?_,
    isCompact_Icc.prod hc, fun M _ => ?_⟩
  · exact fun p e => ⟨⟨ha (.inr ⟨p,e,rfl⟩),hb (.inr ⟨p,e,rfl⟩)⟩,hL ⟨p,e,rfl⟩⟩
  · apply (Bijective.of_comp_iff _ (Ray.suspension_zero M x)).mp
    convert (Ray.suspension_bijective M L ea eb hc.isClosed).comp (q M) using 1
    funext v
    simp only [Function.comp_apply]
    rw [kIncl_kOuterWith_H _ (Ray.outside_strip _ ea eb) le_rfl (outside_le_outside.mpr h)]
    simp

end Sing

namespace Stage.Orientation

open Function Sing

theorem Plumb.suspend {X : Type} [TopologicalSpace X] [T1Space X] {A : Stage X}
    {o : A.Orientation} {x : X} {z : BettiIn {x} ℤ} (h : Plumb o x z) :
    Plumb (Axis.line.room.prod o) (0,x)
      ((kOuter (outside_pair 0 x) ℤ).H Ray.spark z) := by
  constructor
  · have ed := (kOuter (outside_pair 0 x) ℤ).H.deg Ray.deg_spark h.deg
    simpa [Stage.dim_prod,Stage.dim_room] using ed
  · intro M _
    convert (Ray.suspension_zero M x).comp (h.bijective M) using 1
    funext m
    symm
    simpa using kOuter_infuse (outside_pair 0 x) .smul Ray.spark z (1:ℤ) m
  · intro C
    rw [pack_outerWith,C.outer,C.line,h.norm,one_mul]

/-- The required Euclidean template in every dimension. -/
theorem template_impl (n : ℕ) : Template n := by
  suffices
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
        (_ : FiniteDimensional ℝ E) (a : Axis E) (z : BettiIn {(0:E)} ℤ),
        Module.finrank ℝ E = n ∧ Plumb a.room 0 z ∧ Packable (0:E) by
    obtain ⟨E,_,_,_,a,z,d,p,v⟩ := this
    exact ⟨E,_,_,_,a,z,d,p,v.pack_bijective⟩
  induction n with
  | zero =>
    let x : Fin 0 → ℝ := 0
    refine ⟨_,_,_,_,Axis.tuple 0,
      (kFull (outside_singleton x) ℤ).H (bOne _ ℤ),
      by simp, ?_, packable_seed x⟩
    constructor
    · simpa [Stage.dim_room] using (kFull (outside_singleton x) ℤ).H.deg₀ (deg_bOne ..)
    · intro M _
      convert (Bijective.comp (kFull_QI (outside_singleton x) M) (bCnst_bijective ..)) using 1
      funext m; exact infuse_seed x m
    · intro C
      rw [pack_seed,C.seed _ x]
  | succ n ih =>
    obtain ⟨E,_,_,_,a,z,d,p,v⟩ := ih
    exact ⟨ℝ × E,_,_,_,Axis.line.prod a,_,
      by simp [Module.finrank_prod,d,Nat.add_comm],
      p.suspend,v.suspend⟩

end Stage.Orientation
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
