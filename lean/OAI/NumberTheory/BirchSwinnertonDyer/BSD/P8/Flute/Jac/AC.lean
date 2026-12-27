module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Jac.Profile
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Profiles.Tools
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Profiles.Represent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ValLift

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Jac

open Common CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] Sch.proper_curve Sch.integral_curve Sch.smooth_dim_curve

@[expose] public section WidePart

open Sch VII.Profiles

variable {K : Type} [Field K] [IsAlgClosed K] {X : Sch K} [X.IsCurve] (o : X.pts K)

def Broad (n : ℕ) (s : Spark K) (z : (prof o).pt s) : Prop :=
  Wide (X := X.bc s.ι) (X.map s.ι rfl o) n z

lemma locus (n : ℕ) : ∃ U : (X.powTuple n).OpenSub, ∀ (s : Spark K)
    (p : (X.powTuple n).pt s.ι), U.contains p ↔ Broad o n s ((label o n).app s p) := by
  cases n with
  | zero =>
    exact ⟨⊤, fun _ _ => iff_of_true (by simp) (fun m e => by omega)⟩
  | succ m =>
    let n := m+1
    let c : ClosedCondition (matchPair o m n) := closed o m n
    let q := c.ι ≫ prodSnd (X.powTuple m) (X.powTuple n)
    have : IsProper q.scheme.left := by
      have : IsProper (prodSnd (X.powTuple m) (X.powTuple n)).scheme.left :=
        prodSnd_prop _ inferInstance
      unfold q
      rw [scheme_comp, Over.comp_left]
      infer_instance
    refine ⟨.ofOpens ⟨_, q.scheme.left.isClosedMap.isClosed_range.isOpen_compl⟩, fun s p => ?_⟩
    rw [OpenSub.contains_local, OpenSub.opens_ofOpens]
    change ¬ _ ∈ Set.range _ ↔ _
    rw [← range_app_ac]
    constructor
    · intro h k ek
      obtain rfl : m = k := by omega
      intro t e
      exact h ⟨⟨(t,p),(matchPair_label o s _ _).mpr e⟩, rfl⟩
    · rintro h ⟨⟨⟨t,p⟩,he⟩,rfl⟩
      exact h m rfl t ((matchPair_label o s _ _).mp he)

lemma locus_ne : ∃ U : (X.powTuple X.genus).OpenSub, Nonempty (U.obj.pts K) ∧
    ∀ (s : Spark K) (p : U.obj.pt s.ι), Broad o X.genus s ((label o X.genus).app s (U.ι.app _ p)) := by
  obtain ⟨U,h⟩ := locus o X.genus
  refine ⟨U, ?_, fun s p => (h s _).mp p.property⟩
  let s : Spark K := ⟨K,.id K⟩
  obtain ⟨z,hz⟩ : ∃ z, Broad o X.genus s z := exists_wide _ rfl
  obtain ⟨p,rfl⟩ := tuples o (b := s.ι) z
  exact ⟨⟨p,(h s p).mpr hz⟩⟩

end WidePart

@[expose] public section SlicePart

open Sch VII.Profiles

variable {K : Type} [Field K] [IsAlgClosed K] {X : Sch K} [X.IsCurve] (o : X.pts K)

structure Slice where
  V : Sch K
  Y : Sch K
  i : V ⟶ X.powTuple X.genus
  q : V ⟶ Y
  ne : Nonempty V.scheme.left
  openImm : IsOpenImmersion i.scheme.left
  flat : Flat q.scheme.left
  surjective : Surjective q.scheme.left
  lft : LocallyOfFiniteType q.scheme.left
  target : LocallyOfFiniteType Y.scheme.hom
  broad (s : Spark K) (v : V.pt s.ι) : Broad o X.genus s ((label o _).app s (i.app _ v))
  eq_iff (s : Spark K) (v w : V.pt s.ι) :
    (label o _).app s (i.app _ v) = (label o _).app s (i.app _ w) ↔
    q.app _ v = q.app _ w

theorem slice_exists : Nonempty (Slice o) := by
  obtain ⟨U,⟨u⟩,hb⟩ := locus_ne o
  obtain ⟨c,hc⟩ := U.obj.exists_affChart (U.obj.support u)
  have : Nonempty U.obj.scheme.left := ⟨U.obj.support u⟩
  have := isIntegral_of_isOpenImmersion U.ι.scheme.left
  have : LocallyOfFiniteType U.obj.scheme.hom := by
    rw [← Over.w U.ι.scheme]; infer_instance
  have := c.nontrivial hc
  let := c.a.toAlgebra
  have : Algebra.FiniteType K c.S := c.finiteType
  obtain ⟨V,Y,i,q,hV,hi,hq,hs,hl,ht,h⟩ :=
    (equivalence o U.ι).hasChart c.pt c.openImmersion
  refine ⟨V,Y,i ≫ U.ι,q,hV, ?_, hq, hs, inferInstance, ht, fun s v => hb s (i.app _ v),
    fun s v w => (matchPair_label o s _ _).symm.trans (h v w)⟩
  rw [scheme_comp, Over.comp_left]
  infer_instance

namespace Slice
attribute [instance] ne openImm flat surjective lft target

variable {o} (c : Slice o)

instance : AlgebraicGeometry.IsIntegral c.V.scheme.left :=
  isIntegral_of_isOpenImmersion c.i.scheme.left

instance : LocallyOfFiniteType c.V.scheme.hom := by
  rw [← Over.w c.q.scheme]; infer_instance

instance : AlgebraicGeometry.IsIntegral c.Y.scheme.left := by
  let f := c.q.scheme.left
  have : AlgebraicGeometry.IsReduced c.Y.scheme.left := by
    refine @isReduced_of_isReduced_stalk _ ?_
    intro y
    obtain ⟨x,rfl⟩ := f.surjective y
    -- Faithful flatness as in Flat.epi_of_flat_of_surjective.
    let := (f.stalkMap x).hom.toAlgebra
    have : (f.stalkMap x).hom.FaithfullyFlat :=
      @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _ (Flat.stalkMap f x)
        (f.toLRSHom.prop x)
    exact isReduced_of_injective _ this.injective
  have : IrreducibleSpace c.Y.scheme.left := f.surjective.irreducibleSpace f.continuous
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end Slice

omit [IsAlgClosed K] in
def perm {n : ℕ} (e : Equiv.Perm (Fin n)) : X.powTuple n ⟶ X.powTuple n :=
  ⟨fun _ p => p ∘ e, fun _ _ _ => rfl⟩

lemma label_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (s : Spark K)
    (p : (X.powTuple n).pt s.ι) :
    (label o n).app s ((perm e).app _ p) = (label o n).app s p :=
  Equiv.sum_comp e (fun i => (mark o).app s (p i))

namespace Slice

variable {o} (c : Slice o)

lemma permutes (s : Spark K) (v : c.V.pt s.ι) (p : (X.powTuple X.genus).pt s.ι)
    (h : (label o _).app s (c.i.app _ v) = (label o _).app s p) :
    ∃ e : Equiv.Perm (Fin X.genus), (perm e).app _ p = c.i.app _ v :=
  wide_perm (X := X.bc s.ι) _ h (c.broad s v)

instance : LocallyQuasiFinite c.q.scheme.left := by
  apply LocallyQuasiFinite.of_finite_preimage_singleton
  intro y
  obtain ⟨w,rfl⟩ := c.q.scheme.left.surjective y
  refine Set.Finite.of_finite_image ?_ c.i.scheme.left.isOpenEmbedding.injective.injOn
  refine (Set.finite_range fun e : Equiv.Perm (Fin X.genus) =>
    (perm e).scheme.left (c.i.scheme.left w)).subset ?_
  rintro _ ⟨v,h,rfl⟩
  obtain ⟨p,rfl,rfl⟩ := Scheme.exists_preimage_of_isPullback (fiberSquare c.q c.q).scheme v w h
  obtain ⟨L,_,_,j,t,rfl⟩ := exists_support_ac p
  let s : Spark K := ⟨L,j⟩
  obtain ⟨e,he⟩ := c.permutes s ((fiberFst ..).app _ t) _
    ((c.eq_iff s _ ((fiberSnd ..).app _ t)).mpr t.property)
  exact ⟨e, by simpa only [support_app] using congrArg (Sch.support _) he⟩

lemma patch : ∃ (W : Sch K) (u : W ⟶ c.Y), IsOpenImmersion u.scheme.left ∧
    Nonempty W.scheme.left ∧ W.Aff ∧ Smooth W.scheme.hom := by
  obtain ⟨y,hy⟩ := c.Y.scheme.hom.dense_smoothLocus_of_perfectField.nonempty
  obtain ⟨d,hd,hle⟩ := exists_affChart_le hy
  obtain ⟨x,-⟩ : y ∈ Set.range d.hom.scheme.left := d.range_hom ▸ hd
  refine ⟨_, d.hom, inferInstance, ⟨x⟩, inferInstance, ?_⟩
  rw [← Over.w d.hom.scheme, ← Scheme.Hom.smoothLocus_eq_top_iff,
    ← Scheme.Hom.preimage_smoothLocus_eq]
  exact top_unique fun z _ => hle ((Set.ext_iff.mp d.range_hom _).mp ⟨z,rfl⟩)

end Slice

end SlicePart

@[expose] public section ChartPart

open Sch VII.Profiles

namespace Slice

variable {K : Type} [Field K] [IsAlgClosed K] {X : Sch K} [X.IsCurve] {o : X.pts K}
variable (c : Slice o)

def pair (s : Spark K) (y : c.Y.pt s.ι) : (prof o).pt s :=
  (label o _).app s (c.i.app _ (surjective_app_ac c.q _ y).choose)

lemma pair_q (s : Spark K) (v : c.V.pt s.ι) :
    c.pair s (c.q.app _ v) = (label o _).app s (c.i.app _ v) :=
  (c.eq_iff s _ _).mpr (surjective_app_ac c.q _ (c.q.app _ v)).choose_spec

lemma pair_inj (s : Spark K) : Function.Injective (c.pair s) := by
  intro y z h
  obtain ⟨v,rfl⟩ := surjective_app_ac c.q _ y
  obtain ⟨w,rfl⟩ := surjective_app_ac c.q _ z
  rwa [pair_q, pair_q, c.eq_iff] at h

def read : Mark (prof o) c.Y where
  app := c.pair
  natural i h y := by
    obtain ⟨v,rfl⟩ := surjective_app_ac c.q _ y
    rw [← c.q.naturality, pair_q, pair_q, c.i.naturality, Mark.natural]
  specialize pl y := by
    obtain ⟨v,rfl⟩ := c.q.val_lift_of_mem pl.gen.K y (c.q.scheme.left.surjective _)
    rw [← c.q.naturality, pair_q, c.i.naturality, Mark.specialize,
      ← c.q.naturality, pair_q, c.i.naturality]

variable {W : Sch K} (u : W ⟶ c.Y) [IsOpenImmersion u.scheme.left]

lemma around
    {S : Type} [CommRing S] [IsDomain S] [ValuationRing S] {a : K →+* S}
    (r : Spark K) [Algebra S r.K] [IsFractionRing S r.K]
    (hr : (algebraMap S r.K).comp a = r.ι)
    (s : Spark K) (j : S →+* s.K) [IsLocalHom j] (h : j.comp a = s.ι)
    (p : (X.powTuple X.genus).pt a) (w : W.pt s.ι)
    (hw : c.pair s (u.app _ w) = (label o _).app s ((X.powTuple _).map j h p)) :
    ∃ z : W.pt a, c.pair r (u.app _ (W.map _ hr z)) =
      (label o _).app r ((X.powTuple _).map _ hr p) := by
  obtain ⟨v,hv⟩ := surjective_app_ac c.q _ (u.app _ w)
  rw [← hv, pair_q] at hw
  obtain ⟨e,he⟩ := c.permutes s _ _ hw
  rw [NatHom.naturality] at he
  obtain ⟨x,hx,hv'⟩ := c.i.val_lift r.K j h _ _ he
  obtain ⟨z,hz,-⟩ := u.val_lift r.K j h (c.q.app _ x) w (by rw [← c.q.naturality,hv',hv])
  refine ⟨z,?_⟩
  rw [u.naturality, hz, ← c.q.naturality, pair_q, c.i.naturality, hx, ← NatHom.naturality,
    label_perm]

def chart [W.Aff] [Smooth W.scheme.hom] : Chart (prof o) where
  X := W
  aff := inferInstance
  smooth := inferInstance
  mark := c.read.pull u
  injective s := (c.pair_inj s).comp
    ((mono_iff_app u).mp ((mono_scheme_iff u).mp inferInstance) _)
  reflect {s t} j h z := by
    obtain ⟨p,rfl⟩ : ∃ p, (label o X.genus).app s p = z := tuples o z
    rw [← Mark.natural]
    rintro ⟨w,hw⟩
    obtain ⟨v,hv⟩ := c.around u s rfl t j h p w hw
    erw [W.map_id v, (X.powTuple _).map_id p] at hv
    exact ⟨v,hv⟩
  lift pl z := by
    obtain ⟨p,rfl⟩ : ∃ p, (label o X.genus).app pl.gen p = z := tuples o z
    obtain ⟨p,rfl⟩ := valSurj _ pl p
    rw [Mark.specialize]
    rintro ⟨w,hw⟩
    exact c.around u pl.gen pl.generic pl.special _ pl.residue p w hw

end Slice

end ChartPart

section ACPart

open Sch VII.Profiles

variable {K : Type} [Field K] [IsAlgClosed K] {X : Sch K} [X.IsCurve] (o : X.pts K)

lemma dominant {S T : Scheme} (f : S ⟶ T) [IsOpenImmersion f] [Nonempty S]
    [IrreducibleSpace T] : IsDominant f :=
  ⟨f.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩

lemma patch_g : ∃ c : Chart (prof o), AlgebraicGeometry.IsIntegral c.X.scheme.left ∧
    c.X.dim = X.genus := by
  obtain ⟨s⟩ := slice_exists o
  obtain ⟨W,u,_,_,_,_⟩ := s.patch
  have := isIntegral_of_isOpenImmersion u.scheme.left
  refine ⟨s.chart u, this, ?_⟩
  calc
    W.dim = s.Y.dim := u.dim_eq_iff_dom.mpr (dominant _)
    _ = s.V.dim := (s.q.dim_eq_iff_dom.mpr inferInstance).symm
    _ = (X.powTuple X.genus).dim := s.i.dim_eq_iff_dom.mpr (dominant _)
    _ = X.genus := dim_eq _ _

lemma charts [CharZero K] : HasCharts (prof o) := by
  obtain ⟨c,_,-⟩ := patch_g o
  let Z := X.powTuple X.genus
  let m : Mark (prof o) Z := label o _
  let I := Z.pts K
  let d (p : I) := c.shift (m.sec p)
  let U (p : I) := m.locus (d p)
  have := QuasiCompact.compactSpace_of_compactSpace Z.scheme.hom
  have cover : (Set.univ : Set Z.scheme.left) ⊆ ⋃ p, ((U p).opens : Set _) := by
    intro x _
    let s : Spark K := ⟨K,.id K⟩
    obtain ⟨a,ha⟩ := specializes_support_ac x
    obtain ⟨y,-⟩ := specializes_support_ac (Classical.arbitrary c.X.scheme.left)
    obtain ⟨p,hp⟩ : ∃ p : I, m.app s p = c.mark.app s y - m.app s a := tuples o _
    apply Set.mem_iUnion.mpr
    refine ⟨p, ha.mem_open (U p).opens.isOpen ?_⟩
    apply ((U p).contains_local a).mp
    apply (m.locus_iff (d p) s a).mpr
    refine ⟨y, ?_⟩
    change c.mark.app s y - m.app s (Z.map (.id K) rfl p) = _
    rw [map_id, hp, sub_sub_cancel]
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover _ (fun p => (U p).opens.isOpen) cover
  refine ⟨t, inferInstance, fun p => d p.val, fun s z => ?_⟩
  obtain ⟨a,rfl⟩ : ∃ a, m.app s a = z := tuples o z
  obtain ⟨p,hp,ha⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (Z.support a)))
  exact ⟨⟨p,hp⟩, (m.locus_iff _ s a).mp ((OpenSub.contains_local ..).mpr ha)⟩

/-- Correct dimension, Pic identification on points. -/
@[expose] public def Witness (A : AV K) (j : X ⟶ A.space) : Prop :=
  A.dim = X.genus ∧ ∃ e : A.pts K ≃+ pic0 X, ∀ x, e (j.app _ x) = jac o x

public theorem ac [CharZero K] :
    ∃ (A : AV K) (j : X ⟶ A.space), Witness o A j := by
  obtain ⟨M⟩ := exists_model (charts o)
  have := SmoothOfRelativeDimension.smooth 1 X.scheme.hom
  obtain ⟨j,hj⟩ := M.represents (mark o)
  have : M.G.IsSmooth := ⟨M.G.model,M.smooth⟩
  have : M.G.GeomConnected := by
    apply geomConnected j (fun s => inferInstance)
    intro s B _ q h z
    have zero : j.app s.ι (X.map s.ι rfl o) = (0 : M.G.pt s.ι) :=
      (M.iso s).injective (by rw [map_zero]; exact (hj s _).trans (send_o o))
    obtain ⟨p,hp⟩ := tuples o (M.iso s z)
    have e : ∑ i, (show M.G.pt s.ι from j.app _ (p i)) = z := by
      apply (M.iso s).injective
      rw [map_sum]
      exact (Finset.sum_congr rfl (fun i _ => hj s (p i))).trans hp
    rw [← e, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [h _ (X.map s.ι rfl o), zero, map_zero]
  have := M.G.integral_of_smooth_conn
  obtain ⟨c,_,hc⟩ := patch_g o
  obtain ⟨u,-,_⟩ := M.charts c
  let s : Spark K := ⟨K,.id K⟩
  refine ⟨⟨M.G, M.G.isAV_of_proper⟩, j,
    (u.dim_eq_iff_dom.mpr (dominant _)).symm.trans hc, M.iso s, fun x => ?_⟩
  refine (hj s x).trans ?_
  change jac (X := X) (X.map (.id K) rfl o) x = _
  rw [map_id]

end ACPart

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Jac
