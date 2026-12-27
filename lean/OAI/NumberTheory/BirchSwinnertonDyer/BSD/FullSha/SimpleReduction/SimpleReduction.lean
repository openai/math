module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesLevel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GeoCharts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primary

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PolarizationIsogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Duality
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PanelLink
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Ample
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadGroup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.DimensionKernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ElementaryTorsion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.WeilSha
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilTrace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SelmerExact

/-!
# Reduction for the primary-finiteness seed

* Reduction to absolutely simple AVs by rational idempotents.
* Extension of the ground field via restriction of scalars.
* Finiteness from ruling out a single order.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.SimpleReduction
open CategoryTheory Filter P2 Common

section Polarization

open AlgebraicGeometry

variable {K : Type} [Field K] {A B : AV K}


open GS.Var in
lemma restrict {f : A.Hom A.dual} (hf : AV.IsPolarization f)
    (i : B.Hom A) [IsClosedImmersion i.scheme.left] :
    AV.IsPolarization (A := B) (i ≫ f ≫ AV.dualHom i) := by
  have h := AV.dualHom_isAdjoint (A := B) (B := A) i
  refine ⟨?_,(hf.ample.pull i.space (by infer_instance)).of_cl_eq ?_⟩
  · simpa only [Category.assoc] using h.trans (hf.symmetric.trans h.flip)
  · exact (h.pair_eq (gen B.toGS) (push (i ≫ f) (gen B.toGS))).symm

lemma retraction (i : B.Hom A) [IsClosedImmersion i.scheme.left] :
    ∃ (n : ℕ), 0 < n ∧ ∃ p : A.Hom B, i ≫ p = n • 𝟙 _ := by
  obtain ⟨f,hf⟩ := A.exists_isPolarization
  obtain ⟨n,hn,j,h,-⟩ := (restrict hf i).isIsogeny
  exact ⟨n,hn,(f ≫ AV.dualHom i) ≫ j, (Category.assoc ..).symm.trans h⟩

def Split (A : AV K) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ u : A.Hom A,
    u ≠ 0 ∧ u ≠ n • 𝟙 _ ∧ u ≫ u = n • u

open Limits

lemma split_of_sub [CharZero K] (i : B.Hom A) [IsClosedImmersion i.scheme.left]
    (hb : 0 < B.dim) (hi : ¬ Surjective i.scheme.left) : Split A := by
  obtain ⟨n,hn,p,hp⟩ := retraction i
  refine ⟨n,hn,p ≫ i,?_,?_,?_⟩
  · have : Mono i := (GS.mono_scheme_iff _).mp inferInstance
    have : Epi (n • 𝟙 B.toGS) := (B.nsmul_finiteIsogeny (by exact_mod_cast hn.ne')).exact.epi
    intro hz
    have hp0 : p = 0 := (cancel_mono i).mp (by rw [hz,zero_comp])
    exact hb.ne' (B.dim_zero_iff.mpr (GS.finiteFree_iff_isZero.mpr
      ((IsZero.iff_id_eq_zero _).mpr ((cancel_epi (n • 𝟙 B.toGS)).mp
        (by rw [← hp,hp0]; simp)))))
  · intro h
    have hsur := (A.nsmul_finiteIsogeny (n := n) (by exact_mod_cast hn.ne')).surjective
    rw [← h, GS.scheme_comp, Over.comp_left] at hsur
    apply hi
    constructor
    intro x
    obtain ⟨y,hy⟩ := hsur.1 x
    exact ⟨_,hy⟩
  · rw [Category.assoc, ← Category.assoc i p i,hp,
      Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul]


lemma dense [IsAlgClosed K] [CharZero K] (h : ¬ Split A)
    (P : AddSubgroup (A.pts K)) (hp : Infinite P) :
    Dense (A.space.support '' (P : Set (A.pts K))) := by
  obtain ⟨X,i,hsm,hgc,hft,hcl,hr,hd,-⟩ := GS.exists_connected_closure P
  have : IsProper X.scheme.hom := by rw [← Over.w i.scheme]; infer_instance
  have hs : Surjective i.scheme.left :=
    by_contra fun hi => h (split_of_sub (B := ⟨X,X.isAV_of_proper⟩) i (hd hp) hi)
  exact fun x => hr (hs.1 x)

/-- Factor through a smaller AV. -/
lemma factors {u v : A.Hom A} (h : u ≫ v = 0) (hv : v ≠ 0) :
    ∃ B : AV K, B.dim < A.dim ∧ ∃ (q : A.Hom B) (i : B.Hom A), u = q ≫ i := by
  obtain ⟨X,q,i,hx⟩ := GS.exists_image u
  refine ⟨⟨X,hx.isAV⟩,?_,q,i,hx.fac.symm⟩
  change X.dim < A.dim
  by_contra! hd
  have : Surjective u.scheme.left := u.surjective_iff_dim.mpr (by
    have he := hx.dim; omega)
  have : Epi u := (GS.fpqcExact_of_dom u).epi
  exact hv ((cancel_epi u).mp (by rw [h,comp_zero]))

end Polarization

section Spread

def net : RingNet Level Qbar where
  obj K := K
  map h := (Level.incl h).toRingHom
  ι K := algebraMap K Qbar
  map_refl _ := rfl
  map_trans _ _ := rfl
  ι_map _ := rfl
  surj x := by obtain ⟨K,h⟩ := Level.exists_mem x; exact ⟨K,⟨x,h⟩,rfl⟩
  inj h := ⟨_,le_rfl,Subtype.ext h⟩

variable {K : Level}

lemma descend {A : AV K} (hs : Split (A.bc (algebraMap K Qbar))) :
    ∃ (L : Level) (h : K ≤ L), Split (A.bc (Level.incl h).toRingHom) := by
  obtain ⟨n,hn,u,h0,h1,h2⟩ := hs
  obtain ⟨⟨L,h⟩,v,hv⟩ := (net.tailBase K).exists_group_hom (G := A.toGS)
    (H := A.toGS) u
  change A.toGS.bc (Level.incl h).toRingHom ⟶ A.toGS.bc (Level.incl h).toRingHom at v
  let a := algebraMap L Qbar
  have e : v.bc a = u := hv
  rw [← e] at h0 h1 h2
  refine ⟨L,h,n,hn,v,fun hz => h0 ?_,fun hz => h1 ?_,?_⟩
  · rw [hz]; rfl
  · rw [hz]; rfl
  · exact GS.bc_injective_ff (ff_field a) h2

end Spread

section Arithmetic

variable {K : Type} [Field K] [NumberField K] [Places K]

@[expose] public def Wide (G : GS K) [G.LocallyFiniteType] : Prop :=
  ∀ᶠ p in cofinite, Finite (G.ShaPrimary p)

variable {G H : GS K} [G.LocallyFiniteType] [H.LocallyFiniteType]

def Tiny (u : G ⟶ G) : Prop :=
  ∀ᶠ p : Nat.Primes in cofinite,
    (Set.range (fun x : G.ShaPrimary p => u.onSha x.val)).Finite

lemma Tiny.factor (q : G ⟶ H) (i : H ⟶ G) (h : Wide H) : Tiny (q ≫ i) := by
  filter_upwards [h] with p hp
  apply (Set.finite_range (fun y : H.ShaPrimary p => i.onSha y.val)).subset
  rintro _ ⟨x,rfl⟩
  exact ⟨PPrimary.map p q.onSha x, by rw [GS.onSha_comp]; rfl⟩

lemma Tiny.add {u v : G ⟶ G} (h : Tiny u) (k : Tiny v) : Tiny (u+v) := by
  filter_upwards [h,k] with p hp kp
  apply ((hp.prod kp).image (fun z => z.1 + z.2)).subset
  rintro _ ⟨x,rfl⟩
  exact ⟨(_, _), ⟨⟨x,rfl⟩,⟨x,rfl⟩⟩, by rw [GS.onSha_add]; rfl⟩

lemma onSha_smul (n : ℕ) (x : G.Sha) : ((n • 𝟙 G : G ⟶ G).onSha x) = n • x := by
  induction n with
  | zero => simp
  | succ n ih => simp [add_smul, GS.onSha_add, ih]

lemma wide_nsmul (n : ℕ) (hn : 0 < n) (h : Tiny (n • 𝟙 G)) : Wide G := by
  have ht : ∀ᶠ p : Nat.Primes in cofinite, n < p.val :=
    Subtype.val_injective.tendsto_cofinite.eventually
      (by simpa [Nat.cofinite_eq_atTop] using eventually_gt_atTop n)
  filter_upwards [ht,h] with p hp hh
  let f (x : G.ShaPrimary p) := ((n • 𝟙 G : G ⟶ G).onSha x.val)
  have : Finite (Set.range f) := hh
  refine Finite.of_injective (Set.rangeFactorization f) (fun x y he => ?_)
  have he' : n • x = n • y := by
    refine Subtype.ext ?_
    change n • x.val = n • y.val
    rw [← onSha_smul, ← onSha_smul]
    exact congrArg Subtype.val he
  exact sub_eq_zero.mp (PPrimary.eq_zero_of_coprime _ p (x-y) n
    (fun hd => hp.not_ge (Nat.le_of_dvd hn hd)) (by rw [smul_sub,he',sub_self]))

variable {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]

public lemma wide_bc (A : AV K) (h : Wide (A.bc (algebraMap K L)).toGS) : Wide A.toGS := by
  let X := (A.bc (algebraMap K L)).toGS
  have hw : Wide (X.res K) := by
    filter_upwards [h] with p hp
    exact Finite.of_equiv _ (PPrimary.congr p (X.resSha K)).symm.toEquiv
  apply wide_nsmul (Module.finrank K L) Module.finrank_pos
  rw [← GS.resUnit_resTrace]
  exact Tiny.factor _ _ hw

public lemma wide_of_missing (A : AV K)
    (h : ∀ᶠ p : Nat.Primes in cofinite, ∃ n : ℕ, ¬ ∃ x : A.Sha, addOrderOf x = p.val^n) :
    Wide A.toGS := by
  filter_upwards [h] with p hp
  obtain ⟨n,hn⟩ := hp
  exact GS.finite_part_of_missing _ _ _ (A.finite_sha_ntors p) hn

lemma wide_zero (A : AV K) (hd : A.dim = 0) : Wide A.toGS := by
  have hz := GS.finiteFree_iff_isZero.mp (A.dim_zero_iff.mp hd)
  apply wide_nsmul 1 (by decide)
  rw [one_smul,hz.eq_of_src (𝟙 _) 0]
  exact Eventually.of_forall (fun _ => by
    rw [GS.onSha_zero]; exact Set.finite_range_const ..)

lemma wide_split (A : AV K) (hs : Split A)
    (h : ∀ B : AV K, B.dim < A.dim → Wide B.toGS) : Wide A.toGS := by
  obtain ⟨n,hn,u,h0,h1,h2⟩ := hs
  let v := n • 𝟙 A.toGS - u
  have h' (s t : A.Hom A) (e : s ≫ t = 0) (ht : t ≠ 0) : Tiny s := by
    obtain ⟨B,hB,q,i,rfl⟩ := factors e ht
    exact Tiny.factor q i (h B hB)
  apply wide_nsmul n hn
  rw [← sub_add_cancel (n • 𝟙 _) u]
  exact Tiny.add (h' v u (by simp [v,h2]) h0)
    (h' u v (by simp [v,h2]) (sub_ne_zero.mpr (Ne.symm h1)))

end Arithmetic

section

variable (hs : ∀ (K : Level) (A : AV K), 0 < A.dim →
  (∀ P : AddSubgroup ((A.bc (algebraMap K Qbar)).pts Qbar),
    Infinite P → Dense ((A.bc (algebraMap K Qbar)).space.support '' (P : Set ((A.bc (algebraMap K Qbar)).pts Qbar)))) →
  Wide A.toGS)

include hs

lemma induction_step (d : ℕ) (K : Level) (A : AV K) (hd : A.dim = d) : Wide A.toGS := by
  induction d using Nat.strong_induction_on generalizing K with
  | h d ih =>
    rcases Nat.eq_zero_or_pos A.dim with h0 | h0
    · exact wide_zero A h0
    by_cases h : Split (A.bc (algebraMap K Qbar))
    · obtain ⟨L,hKL,hL⟩ := descend h
      let : Algebra K L := (Level.incl hKL).toAlgebra
      refine wide_bc A (wide_split (A.bc (algebraMap K L)) hL (fun B hB => ?_))
      exact ih B.dim (lt_of_lt_of_eq hB ((A.bc_dim _).trans hd)) L B rfl
    · exact hs K A h0 (dense h)

end

public theorem wide_rat
    (hs : ∀ (K : Level) (A : AV K), 0 < A.dim →
      (∀ P : AddSubgroup ((A.bc (algebraMap K Qbar)).pts Qbar),
        Infinite P → Dense ((A.bc (algebraMap K Qbar)).space.support '' (P : Set ((A.bc (algebraMap K Qbar)).pts Qbar)))) →
      Wide A.toGS)
    (A : AV ℚ) : Wide A.toGS :=
  let K : Level := Classical.ofNonempty
  wide_bc A (induction_step hs _ K (A.bc (algebraMap ℚ K)) rfl)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.SimpleReduction
