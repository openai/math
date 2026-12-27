module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Comparison
public import Mathlib.Algebra.Module.Injective
import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-! Gluing homogeneous classes over directed covers.

If the coefficient group admits additive summation methods (along filters,
agreeing on eventually constant families), compatible classes over a
directed open cover extend uniquely. In particular applies with finite,
compact, injective, or field coefficients.
-/

open Topology Filter

/-- Existence of additive limits. This is a convenient form of
algebraic compactness, sufficient here. -/
def AddLimits (M : Type) [AddCommGroup M] : Prop :=
  ∀ (ι : Type) (l : Filter ι), l.NeBot →
    ∃ s : (ι → M) →+ M, ∀ (u : ι → M) m, (∀ᶠ i in l, u i = m) → s u = m

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M : Type} [AddCommGroup M] {ι : Type}

namespace AddLimits

theorem of_injective (R : Type) [CommRing R] [Module R M] [Module.Injective R M] :
    AddLimits M := by
  intro ι l hl
  let S : Submodule R ((ι → M) × M) := {
    carrier := {p | ∀ᶠ i in l, p.1 i = p.2}
    zero_mem' := Eventually.of_forall (fun _ => rfl)
    add_mem' := fun hu hv => Eventually.mp (Eventually.and hu hv)
      (Eventually.of_forall fun _ ⟨e,f⟩ => congrArg₂ (· + ·) e f)
    smul_mem' := fun r _ hu => Eventually.mono hu fun _ e => congrArg (r • ·) e
  }
  let f := (LinearMap.fst R (ι → M) M).comp S.subtype
  let g := (LinearMap.snd R (ι → M) M).comp S.subtype
  have inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro p ep
    obtain ⟨i,h⟩ := Eventually.exists p.property
    exact Subtype.ext (Prod.ext ep (h.symm.trans (congrFun ep i)))
  obtain ⟨s,h⟩ := Module.Injective.out f inj g
  exact ⟨s.toAddMonoidHom, fun u m e => h ⟨(u,m),e⟩⟩

theorem of_field (K : Type) [Field K] [Module K M] : AddLimits M := by
  have : Module.Injective K M := by
    constructor
    intro X Y _ _ _ _ f hi g
    obtain ⟨h,e⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
    exact ⟨g.comp h, fun x => congrArg g (DFunLike.congr_fun e x)⟩
  exact of_injective K

theorem of_compact [TopologicalSpace M] [ContinuousAdd M] [T2Space M] [CompactSpace M] :
    AddLimits M := by
  intro ι l hl
  let F := Ultrafilter.of l
  let v (u : ι → M) := (F.map u).lim
  have t u : Tendsto u F (𝓝 (v u)) := Ultrafilter.le_nhds_lim _
  refine ⟨⟨⟨v, tendsto_nhds_unique (t 0) tendsto_const_nhds⟩,
    fun a b => tendsto_nhds_unique (t _) ((t a).add (t b))⟩, fun u m e => ?_⟩
  exact tendsto_nhds_unique (t u) (tendsto_const_nhds.congr'
    (EventuallyEq.symm (e.filter_mono (Ultrafilter.of_le l))))

theorem of_finite [Finite M] : AddLimits M := by
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  exact of_compact

end AddLimits

/-- Every chain comes from a compact set. -/
theorem exists_compact_ch (z : Ch X) :
    ∃ K : Set X, IsCompact K ∧ ∀ v : Set X, K ⊆ v →
      ∃ x : Ch v, push continuous_subtype_val x = z := by
  induction z using ch_induction with
  | zero => exact ⟨∅,isCompact_empty, fun _ _ => ⟨0,map_zero _⟩⟩
  | cube n c hc =>
    refine ⟨_,isCompact_range hc, fun v hv => ?_⟩
    have h := hc.subtype_mk (p := (· ∈ v)) fun x => hv ⟨_,rfl⟩
    exact ⟨cube h,push_cube _ h⟩
  | neg z h =>
    obtain ⟨K,hK,hh⟩ := h
    refine ⟨K,hK,fun v hv => ?_⟩
    obtain ⟨x,rfl⟩ := hh v hv
    exact ⟨-x,map_neg ..⟩
  | add z w h k =>
    obtain ⟨K,hK,hh⟩ := h
    obtain ⟨L,hL,hl⟩ := k
    refine ⟨_,hK.union hL, fun v hv => ?_⟩
    obtain ⟨x,rfl⟩ := hh v (Set.subset_union_left.trans hv)
    obtain ⟨y,rfl⟩ := hl v (Set.subset_union_right.trans hv)
    exact ⟨x+y,map_add ..⟩

namespace AddLimits

variable (hM : AddLimits M)
variable (U : ι → Set X)
variable (dir : Directed (· ⊆ ·) U)
variable (cover : ∀ K : Set X, IsCompact K → ∃ i, K ⊆ U i)

include dir cover in
private theorem exists_filter :
    ∃ l : Filter ι, l.NeBot ∧
      (∀ j, ∀ᶠ i in l, U j ⊆ U i) ∧
      ∀ z : Ch X, ∀ᶠ i in l, ∃ x : Ch (U i), push continuous_subtype_val x = z := by
  have : Nonempty ι := ⟨(cover ∅ isCompact_empty).choose⟩
  let l := ⨅ j, 𝓟 {i | U j ⊆ U i}
  have h j : ∀ᶠ i in l, U j ⊆ U i :=
    mem_iInf_of_mem j (mem_principal.mpr Set.Subset.rfl)
  refine ⟨l, ?_, h, ?_⟩
  · refine iInf_neBot_of_directed ?_ (fun j => principal_neBot_iff.mpr ⟨j,Set.Subset.rfl⟩)
    intro i j
    obtain ⟨k,hi,hj⟩ := dir i j
    exact ⟨k,principal_mono.mpr fun _ e => hi.trans e,principal_mono.mpr fun _ e => hj.trans e⟩
  · intro z
    obtain ⟨K,hK,h'⟩ := exists_compact_ch z
    obtain ⟨j,hj⟩ := cover K hK
    exact (h j).mono fun i hi => h' _ (hj.trans hi)

variable {n : ℤ}

private theorem cut (s : (ι → M) →+ M) (a : ι → Raw X M) (k : ℤ) :
    ∃ b : Raw X M, (Raw X M).Deg k b ∧
      ∀ z, b z = s (fun i => a i ((Ch X).part (-k) z)) := by
  let f : Ch X →+ (ι → M) := {
    toFun := fun z i => a i z
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp
  }
  exact ⟨DG.dual.cut k (s.comp f),DG.dual.cut_deg ..,fun _ => rfl⟩

private theorem boundary (s : (ι → M) →+ M)
    (b : Raw X M) (db : (Raw X M).Deg n b)
    (a : ι → Raw X M) (h : ∀ z, s (fun i => a i ((Ch X).d z)) = b z) :
    (Raw X M).Boundary b := by
  obtain ⟨c,_,hc⟩ := cut s a (n-1)
  refine ⟨c, DG.dualOver.ext fun z => ?_⟩
  rw [DG.dualOver.d_apply,hc]
  have e : (Ch X).part (-(n-1)) ((Ch X).d z) = (Ch X).d ((Ch X).part (-n) z) := by
    rw [DG.part_d,show -(n - 1) - 1 = -n by omega]
  simp_rw [e,h,db.dual_part]

private abbrev r (v : Set X) : (Raw X M).Hom (Raw v M) :=
  Shape.rPull (space_map continuous_subtype_val) M

private theorem r_app (v : Set X) (a : Raw X M) (z) :
    r v a z = a (push continuous_subtype_val z) := rfl

private theorem r_surj (v : Set X) : Function.Surjective (r (M := M) v) :=
  Shape.rPull_surjective _ _ Subtype.val_injective

private theorem bRes_bQ_cl (v : Set X) (a : Raw X M) (ha) :
    bRes v M (bQ X M ((Raw X M).cl a ha)) =
      bQ v M ((Raw v M).cl _ ((r v).cycle ha)) := by
  rw [bPull_bQ,DG.Hom.H_cl]

include hM dir cover in
theorem bRes_ext_compact (x y : Betti X M)
    (h : ∀ i, bRes (U i) M x = bRes (U i) M y) :
    x = y := by
  obtain ⟨l,hl,_,cov⟩ := exists_filter U dir cover
  obtain ⟨s,hs⟩ := hM ι l hl
  rw [← sub_eq_zero]
  refine DG.part_ext fun n => ?_
  obtain ⟨b,hb,db,e⟩ := exists_bQ_cl_deg ((Betti X M).deg_part n (x-y))
  have localBd (i : ι) : (Raw (U i) M).Boundary (r (U i) b) := by
    rw [← DG.cl_eq_zero ((r (U i)).cycle hb)]
    apply (bQ_bijective ..).injective
    rw [← bRes_bQ_cl _ b hb,e,← DG.Hom.part_apply₀,map_sub,h,sub_self,map_zero,map_zero]
  have ex (i : ι) : ∃ a, r (U i) ((Raw X M).d a) = r (U i) b := by
    obtain ⟨c,hc⟩ := localBd i
    obtain ⟨a,rfl⟩ := r_surj _ c
    exact ⟨a,by rw [← DG.Hom.d_apply₀,hc]⟩
  choose a ha using ex
  have bd : (Raw X M).Boundary b := by
    refine boundary s b db a fun z => hs _ _ ?_
    filter_upwards [cov z] with i hi
    obtain ⟨w,rfl⟩ := hi
    exact DFunLike.congr_fun (ha i) w
  rw [← e, (DG.cl_eq_zero hb).mpr bd,map_zero,map_zero]

include hM dir cover in
theorem exists_bRes_compact
    (x : ∀ i, Betti (U i) M) (hx : ∀ i, (Betti (U i) M).Deg n (x i))
    (compat : ∀ i j (h : U i ⊆ U j), bPull (continuous_inclusion h) M (x j) = x i) :
    ∃ y : Betti X M, (Betti X M).Deg n y ∧ ∀ i, bRes (U i) M y = x i := by
  choose c hc dc ec using fun i => exists_bQ_cl_deg (hx i)
  obtain ⟨l,hl,hu,cov⟩ := exists_filter U dir cover
  obtain ⟨s,hs⟩ := hM ι l hl
  have ex (i : ι) : ∃ a, (Raw X M).Deg n a ∧ r (U i) a = c i := by
    obtain ⟨a,ea⟩ := r_surj _ (c i)
    exact ⟨_,DG.deg_part .., by rw [← DG.Hom.part_apply₀,ea,(dc i).eq]⟩
  choose a da ea using ex
  obtain ⟨b,db,eb'⟩ := cut s a n
  have eb z : b z = s (fun i => a i z) := by
    rw [eb']; exact congrArg s (funext fun i => (da i).dual_part z)
  have hb : (Raw X M).Cycle b := by
    refine DG.dualOver.ext fun z => ?_
    rw [DG.dualOver.d_apply,eb]
    refine hs _ _ ?_
    filter_upwards [cov z] with i hi
    obtain ⟨w,rfl⟩ := hi
    change a i _ = 0
    rw [DG.Hom.d_apply₀,← r_app,ea]
    exact DFunLike.congr_fun (hc i) w
  refine ⟨_,(bQ X M).deg₀ (db.cl hb), fun i => ?_⟩
  rw [bRes_bQ_cl, ← ec i]
  apply congrArg (bQ (U i) M)
  rw [DG.cl_eq]
  have ex' (j : ι) : ∃ d, U i ⊆ U j →
      (Raw (U i) M).d d = r (U i) (a j) - c i := by
    by_cases h : U i ⊆ U j
    · have e := compat i j h
      rw [← ec, ← ec, bPull_bQ, DG.Hom.H_cl] at e
      obtain ⟨d,hd⟩ := (DG.cl_eq ..).mp ((bQ_bijective ..).injective e)
      refine ⟨d, fun _ => ?_⟩
      rw [hd, ← ea j, Shape.rPull_rPull]
    · exact ⟨0, fun k => (h k).elim⟩
  choose d hd using ex'
  refine boundary s _ (((r (U i)).deg₀ db).sub (dc i)) d fun z => ?_
  rw [DG.dualOver.sub_apply,r_app,eb,eq_sub_iff_add_eq,
    ← eq_sub_iff_add_eq',← map_sub]
  symm
  apply hs
  filter_upwards [hu i] with j hj
  simp only [Pi.sub_apply]
  rw [← DG.dualOver.d_apply,hd j hj,DG.dualOver.sub_apply,r_app,sub_sub_cancel]

variable [Nonempty ι] (op : ∀ i, IsOpen (U i)) (cov : ⋃ i, U i = Set.univ)

include op cov dir hM

/-- Restriction along a directed open cover detects Betti classes for
algebraically compact coefficients. -/
theorem bRes_ext (x y : Betti X M)
    (h : ∀ i, bRes (U i) M x = bRes (U i) M y) :
    x = y :=
  hM.bRes_ext_compact U dir
    (fun _ hK => hK.elim_directed_cover U op (by simp [cov]) dir) x y h

/-- Compatible classes on a directed open cover have a common extension. -/
theorem exists_bRes
    (x : ∀ i, Betti (U i) M) (hx : ∀ i, (Betti (U i) M).Deg n (x i))
    (compat : ∀ i j (h : U i ⊆ U j), bPull (continuous_inclusion h) M (x j) = x i) :
    ∃ y : Betti X M, (Betti X M).Deg n y ∧ ∀ i, bRes (U i) M y = x i :=
  hM.exists_bRes_compact U dir
    (fun _ hK => hK.elim_directed_cover U op (by simp [cov]) dir) x hx compat

end AddLimits

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
