module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Expansion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.All.Covers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Slice

/-!
# Splitting on binary principal covers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic

open Sch Sch.All

namespace Sheaf
variable {R : Type} [CommRing R] {X : Sch R}
variable {A B : Sheaf X.All} {U V : Set X.All}

/-- Every section on a binary principal intersection splits as a sum from the two opens. -/
def AffineSplit (A : Sheaf X.All) : Prop :=
  ∀ ⦃U V⦄, PrincipalCover U V → ∀ s : A.ΓOn (U ∩ V),
    ∃ a b, s = A.resOn (V := U ∩ V) Set.inter_subset_left a +
        A.resOn (V := U ∩ V) Set.inter_subset_right b

namespace AffineSplit

lemma deg (h : A.AffineSplit) (c : PrincipalCover U V) {n : ℤ} {s}
    (hd : (A.ΓOn (U ∩ V)).Deg n s) :
    ∃ a b, (A.ΓOn U).Deg n a ∧ (A.ΓOn V).Deg n b ∧
      s = A.resOn (V := U ∩ V) Set.inter_subset_left a +
        A.resOn (V := U ∩ V) Set.inter_subset_right b := by
  obtain ⟨a,b,e⟩ := h c s
  refine ⟨_,_, DG.deg_part _ n a, DG.deg_part _ n b, hd.eq.symm.trans ?_⟩
  rw [e, map_add, DG.Hom.part_apply₀, DG.Hom.part_apply₀]

lemma retract {i : ℤ} (h : A.AffineSplit) (f : A.Hom B i)
    (surj : ∀ U, AffineRegion U → Function.Surjective (f.on U)) :
    B.AffineSplit := by
  intro U V c s
  obtain ⟨s,rfl⟩ := surj _ c.affine.2.2.1 s
  obtain ⟨a,b,rfl⟩ := h c s
  exact ⟨f.on _ a, f.on _ b, map_add (f.on _) _ _⟩

lemma asGraded (h : A.AffineSplit) : A.asGraded.AffineSplit := by
  intro U V c s
  obtain ⟨s,rfl⟩ : ∃ s', A.ΓOnGraded _ s' = s :=
    (A.restrict _).ΓGraded_bijective.surjective s
  obtain ⟨a,b,e⟩ := h c s
  refine ⟨A.ΓOnGraded U a, A.ΓOnGraded V b, (congrArg (A.ΓOnGraded _) e).trans ?_⟩
  exact rfl

lemma slice (h : A.AffineSplit) (i) : (A.slice i).AffineSplit := by
  apply h.asGraded.retract (A.sliceProj i)
  intro U _ t
  exact ⟨(A.sliceIn i).on _ t, Γ.ext fun x => Subtype.ext (t x).property⟩

lemma tail (h : A.AffineSplit) (i) : (A.tail i).sheaf.AffineSplit := by
  let f := (A.tail i).ι
  have range W : (f.on W).range = (A.ΓOn W).tail i :=
    ((A.tail i).ΓOn_eq_range W).symm.trans (A.ΓOn_tail _ _)
  intro U V c s
  have inj : Function.Injective (f.on (U ∩ V)) := fun _ _ e =>
    Γ.ext fun x => Subtype.ext (DFunLike.congr_fun e x)
  induction s using DG.induction with
  | deg n s hd =>
    have d := (f.on _).deg₀ hd
    rcases lt_or_ge n i with l|l
    · have hz := d.eq_zero_of_tail (by rw [← range]; exact ⟨s,rfl⟩) l
      exact ⟨0,0, by rw [map_zero, map_zero, add_zero]; exact inj (hz.trans (map_zero _).symm)⟩
    obtain ⟨a,b,da,db,e⟩ := h.deg c d
    obtain ⟨a,rfl⟩ : a ∈ (f.on U).range := (range U).symm ▸ da.mem_tail l
    obtain ⟨b,rfl⟩ : b ∈ (f.on V).range := (range V).symm ▸ db.mem_tail l
    refine ⟨a,b, inj ?_⟩
    rw [map_add]
    exact e
  | add _ _ ha hb =>
    obtain ⟨a,b,rfl⟩ := ha
    obtain ⟨c,d,rfl⟩ := hb
    exact ⟨a+c,b+d, by rw [map_add,map_add]; abel⟩

end AffineSplit
end Sheaf

namespace Boundary

variable {R : Type} [CommRing R] {X : QP R}
variable (D : Boundary X)

def algebraicFields :
    FieldSections X.space (fun x => Blade (X.space.Tangent x.pt)) where
  inner := D.Inner
  valid x α := D.Valid .alg α x
  eventually := Valid.eventually
  congr h e := h.congr (QP.Match.symm ((D.eventually_punct .alg).mpr e))
  zero _ := .zero
  add := Valid.add
  smul := Valid.smul

variable [GoodBase R]

variable {D} in
/-- Logarithmic expansion over any affine subchart of a plaque. -/
lemma Plaque.mono_on_affine (p : D.Plaque)
    (c : X.space.AffChart) (hc : c.region ⊆ p.c.region)
    (α : X.Raw) (ha : ∀ x ∈ c.region, D.Valid .alg α x) :
    ∃ f : Finset p.ι → c.S, ∀ x ∈ c.region, x ∈ D.Inner →
      α x = ∑ i, c.value (f i) x • p.mono i x := by
  obtain ⟨a,h,e⟩ := p.exists_mono_on (v := .alg) c.isOpen_region (fun _ h => hc h)
    (fun x hx => p.expands (hc hx) (ha x hx))
  choose f hf using fun i => c.exists_value (a i) (fun x hx => h x hx i)
  exact ⟨f, fun x hx hin => (e x hx hin).trans <| Finset.sum_congr rfl fun i _ =>
    congrArg (· • p.mono i x) (hf i hx)⟩

lemma localExpansion : D.algebraicFields.LocalExpansion := by
  intro c s α ha x hx
  obtain ⟨p,hp⟩ := D.exists_plaque x
  obtain ⟨t,ht,hsub⟩ := c.exists_away_region hx (p.c.region_mem hp.mem)
  let d := c.away t
  have k : d ≤ c := c.away_le t
  refine ⟨d, k, ht, ?_⟩
  obtain ⟨f,hf⟩ := p.mono_on_affine (d.away (AffChart.res k s))
    (by rw [region_res]; exact fun y hy => hsub y hy.2) α
    (by rw [region_res]; exact fun y hy => ha y hy.1)
  exact ⟨_, inferInstance, f, p.mono, p.valid_mono (v := .alg) hp.mem, hf⟩

/-- Extension from a principal open after multiplying by a large enough power. -/
lemma extend_valid (c : X.space.AffChart) (s : c.S)
    (α : X.Raw) (ha : ∀ x ∈ (c.away s).region, D.Valid .alg α x) :
    ∃ n : ℕ, ∀ x ∈ c.region, D.Valid .alg (c.value (s ^ n) • α) x :=
  D.algebraicFields.extend_away D.localExpansion α ha

lemma affineSplit : Sheaf.AffineSplit (X := X.space) (D.forms .alg) := by
  intro U V c s
  obtain ⟨α,h,rfl⟩ := D.exists_secOn .alg c.affine.2.2.1.isOpen s
  obtain ⟨a,b,rfl,ha,hb⟩ := D.algebraicFields.split D.localExpansion c α h
  refine ⟨D.secOn .alg U a ha, D.secOn .alg V b hb, ?_⟩
  erw [D.resOn_secOn, D.resOn_secOn, D.secOn_add]

end Boundary

namespace Sheaf.AffineSplit

variable {R : Type} [CommRing R] {X : Sch R}
  {A : Sheaf X.All} {U V : Set X.All}

private lemma glue (hu : IsOpen U) (hv : IsOpen V)
    {a : A.ΓOn U} {b : A.ΓOn V}
    (e : A.resOn (V := U ∩ V) Set.inter_subset_left a =
      A.resOn Set.inter_subset_right b) :
    ∃ c : A.ΓOn (U ∪ V),
      A.resOn Set.subset_union_left c = a ∧ A.resOn Set.subset_union_right c = b := by
  classical
  let t x := if x ∈ U then a.pad x else b.pad x
  have ta x (hx : x ∈ U) : t x = a.pad x := _root_.ite_eq_left hx
  have tb x (hx : x ∈ V) : t x = b.pad x := by
    by_cases h : x ∈ U
    · rw [ta x h, a.pad_of_mem h, b.pad_of_mem hx]
      have := DFunLike.congr_fun e ⟨x,h,hx⟩
      exact this
    · exact _root_.ite_eq_right h
  have ht x (hx : x ∈ U ∪ V) : A.Good x t :=
    hx.elim
      (fun h => (a.pad_good hu h).congr
        (mem_of_superset (hu.mem_nhds h) fun y hy => (ta y hy).symm))
      (fun h => (b.pad_good hv h).congr
        (mem_of_superset (hv.mem_nhds h) fun y hy => (tb y hy).symm))
  refine ⟨A.ofGoodOn _ t ht ?_,
    Γ.ext fun x => (ta x x.property).trans (a.pad_coe x),
    Γ.ext fun x => (tb x x.property).trans (b.pad_coe x)⟩
  obtain ⟨s,h⟩ := DG.joint_iff.mp a.pad_joint
  obtain ⟨s',h'⟩ := DG.joint_iff.mp b.pad_joint
  refine DG.joint_iff.mpr ⟨s ∪ s', fun k hk x => ?_⟩
  rw [Finset.mem_union, not_or] at hk
  unfold t
  split
  · exact h k hk.1 x
  · exact h' k hk.2 x

private lemma union_ext {c d : A.ΓOn (U ∪ V)}
    (hu : A.resOn Set.subset_union_left c = A.resOn Set.subset_union_left d)
    (hv : A.resOn Set.subset_union_right c = A.resOn Set.subset_union_right d) :
    c = d := by
  apply Γ.ext
  rintro ⟨x,hx|hx⟩
  · have := DFunLike.congr_fun hu ⟨x,hx⟩
    exact this
  · have := DFunLike.congr_fun hv ⟨x,hx⟩
    exact this

private lemma local_exact (ac : A.Acyclic) (hu : IsOpen U) {s : A.ΓOn U}
    (hs : (A.ΓOn U).Cycle s) (x) (hx : x ∈ U) :
    ∃ V ∈ 𝓝 x, ∃ k : V ⊆ U, (A.ΓOn V).Boundary (A.resOn k s) := by
  obtain ⟨a,ea⟩ := ac x ((Γ.cycle_iff s).mp hs ⟨x,hx⟩)
  obtain ⟨W,hw,h,b,rfl⟩ := A.realize_open a
  obtain ⟨V,hv,q,k,l,e⟩ := eq_local_open (s := (A.ΓOn W).d b) (t := s)
    (hw.mem_nhds h) (hu.mem_nhds hx) ea
  exact ⟨V,hv.mem_nhds q, l, A.resOn k b, e⟩

private def Vanishes (A : Sheaf X.All) (i : ℤ) : Prop :=
  ∀ U, AffineRegion U → ∀ s, (A.ΓOn U).Deg i s →
    (A.ΓOn U).Cycle s → (A.ΓOn U).Boundary s

private lemma union (h : A.AffineSplit) {i : ℤ} (ih : Vanishes A (i-1))
    (c : PrincipalCover U V) {s} (d : (A.ΓOn (U ∪ V)).Deg i s)
    (ha : (A.ΓOn U).Boundary (A.resOn Set.subset_union_left s))
    (hb : (A.ΓOn V).Boundary (A.resOn Set.subset_union_right s)) :
    (A.ΓOn (U ∪ V)).Boundary s := by
  obtain ⟨a,da,ea⟩ := ha.lift_deg ((A.resOn _).deg₀ d)
  obtain ⟨b,db,eb⟩ := hb.lift_deg ((A.resOn _).deg₀ d)
  have e := ih (U ∩ V) c.affine.2.2.1 _
    (((A.resOn Set.inter_subset_left).deg₀ da).sub
      ((A.resOn Set.inter_subset_right).deg₀ db)) (by
        rw [DG.cycle_iff, map_sub, DG.Hom.d_apply₀, DG.Hom.d_apply₀,
          ea, eb, resOn_resOn, resOn_resOn, sub_self])
  obtain ⟨w,ew⟩ := e
  obtain ⟨x,y,rfl⟩ := h c w
  obtain ⟨p,pa,pb⟩ := glue (a := a - (A.ΓOn U).d x) (b := b + (A.ΓOn V).d y)
    c.affine.1.isOpen c.affine.2.1.isOpen (by
      rw [map_add, DG.Hom.d_apply₀, DG.Hom.d_apply₀] at ew
      rw [map_sub, map_add, sub_eq_iff_eq_add, add_assoc, add_comm (A.resOn _ ((A.ΓOn V).d _)),
        ew, add_sub_cancel])
  refine ⟨p, union_ext ?_ ?_⟩
  · rw [← DG.Hom.d_apply₀, pa, map_sub, DG.d_d, sub_zero, ea]
  · rw [← DG.Hom.d_apply₀, pb, map_add, DG.d_d, add_zero, eb]

variable [GoodBase R] [Smooth X.scheme.hom]

private lemma step (h : A.AffineSplit) (ac : A.Acyclic)
    (i : ℤ) (ih : Vanishes A (i-1)) : Vanishes A i := by
  intro W hw s d hs
  suffices hw' : ∀ k : W ⊆ W, (A.ΓOn W).Boundary (A.resOn k s) from hw' le_rfl
  apply hw.induction (fun V => ∀ k : V ⊆ W, (A.ΓOn V).Boundary (A.resOn k s))
  · exact fun _ => ⟨0,Γ.ext (fun x => x.property.elim)⟩
  · intro x hx
    obtain ⟨U,hu,l,e⟩ := local_exact ac hw.isOpen hs x hx
    exact ⟨U,hu,fun _ _ _ lt _ => (A.resOn lt).boundary e⟩
  · intro U V c _ a b _ k
    exact union h ih c ((A.resOn k).deg₀ d)
      (a (Set.subset_union_left.trans k)) (b (Set.subset_union_right.trans k))

/-- For sheaves splitting on principal covers,
acyclicity implies acyclicity on sections over affine opens. -/
lemma acyclic (h : A.AffineSplit) (ac : A.Acyclic)
    (hu : AffineRegion U) : (A.ΓOn U).Acyclic := by
  suffices v : ∀ i, Vanishes A i by
    exact fun s hs => DG.of_parts (A.ΓOn U).Boundary (DG.boundary_zero _)
      (fun _ _ => DG.Boundary.add) (fun i => v i U hu _ (DG.deg_part ..) (hs.part i))
  obtain ⟨n,b⟩ : ∃ n, A.GE n := A.bdd
  suffices z : ∀ k : ℕ, ∀ i < n + (k : ℤ), Vanishes A i from
    fun i => z (i-n+1).toNat i (by omega)
  intro k
  induction k with
  | zero =>
    intro i hi W _ s d _
    rw [(b.pull (.subtype W)).Γ (show i < n by omega) d]
    exact DG.boundary_zero _
  | succ k ih => exact fun i hi => step h ac i (ih (i-1) (by omega))

end Sheaf.AffineSplit

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
