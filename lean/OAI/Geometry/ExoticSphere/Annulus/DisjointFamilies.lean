import OAI.Geometry.ExoticSphere.Annulus.DisjointPlacements
import OAI.Geometry.ExoticSphere.SlotActions.VertexActions
import OAI.Geometry.Manifold.Collars.SeparatingBicollars
import OAI.Geometry.Skein.DiskDensity.DiskFamilies

/-!
We prove composition and induction laws for disjoint families of chamber embeddings.
-/

namespace OAI.Geometry

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Function Set Filter _root_.Topology
open ExoticSphere.Decomposition Skein.PhasedTangle Skein.Cylinder
  OAI.CategoryTheory.BigradedDG.Morita.SequentialFiltration Skein.EnhancedSewing
open ExoticSphere.Annulus.BandDuality

variable {n k : ℕ}

section Wide
open Skein.FramedFamily
variable {P : OpenManifold k} {s : Set P.X} {A B C : Manifold.Collars.OrientedManifold n}

/-- Recover smoothness inside a moving place. -/
lemma Skein.Cylinder.PlacementFamily.of_then {f : P.X → Manifold.Collars.OrientedEmbedding A B}
    {g : P.X → Manifold.Collars.OrientedEmbedding B C}
    (h : PlacementFamily P s (fun x => (f x).comp (g x)))
    (hg : PlacementFamily P s g) : PlacementFamily P s f := by
  intro z hz
  let v (z : P.X × A.X) := (g z.1).f ((f z.1).f z.2)
  obtain ⟨r, hr, -, he⟩ := (hg.fiber (z := (z.1, (f z.1).f z.2)) hz).inverse
  refine (SmoothGermWithin.comp (f := «over» v) (A := P.prod A.toOpenManifold) (B := P.prod C.toOpenManifold)
    hr.smoothGermWithin (smoothAt_fst.smoothGermWithin.pair (h z hz)) hz self_mem_nhdsWithin).congr ?_
  filter_upwards [(h.fiber hz).tendsto_fiberNhds.eventually he] with w e using (g w.1).inj
    (congrArg Prod.snd e)

/-- Detect smoothness by an open cover of places. -/
lemma Skein.Cylinder.PlacementFamily.check {I : Type} {D : I → Manifold.Collars.OrientedManifold n}
    {g : P.X → Manifold.Collars.OrientedEmbedding B C}
    (f : ∀ i, P.X → Manifold.Collars.OrientedEmbedding (D i) B) (hf : ∀ i,
        PlacementFamily P s (f i))
    (cover : ∀ p ∈ s, ∀ x, ∃ i y, (f i p).f y = x)
    (h : ∀ i, PlacementFamily P s (fun p => (f i p).comp (g p))) : PlacementFamily P s g := by
  rintro ⟨p, x⟩ hp
  obtain ⟨i, y, rfl⟩ := cover p hp x
  obtain ⟨r, hr, -, he⟩ := ((hf i).fiber (z := (p, y)) hp).inverse
  refine (SmoothGermWithin.comp (f := «over» r) (A := P.prod B.toOpenManifold) (B := P.prod (D i).toOpenManifold)
    (h i _ hp) (smoothAt_fst.smoothGermWithin.pair hr.smoothGermWithin) hp self_mem_nhdsWithin).congr ?_
  filter_upwards [he] with w e using congrArg (g w.1).f (congrArg Prod.snd e)

lemma Skein.DiskDensity.Total.desc_wide {I : Type} {D : I → Manifold.Collars.OrientedManifold n}
    {a : Skein.Cylinder.DisjointPlacements D B} (ha : Skein.DiskDensity.Total a)
      {b : P.X → Skein.Cylinder.DisjointPlacements D C} (hb : DisjointPlacementsFamily P s b) :
    PlacementFamily P s (fun x => ha.desc (b x)) := by
  apply PlacementFamily.check (fun i _ => a.e i) (fun i => .const _) (fun _ _ => ha)
  intro i
  rw [show (fun p => (a.e i).comp (ha.desc (b p))) = fun p => (b p).e i from
    funext fun p => Manifold.Collars.OrientedEmbedding.ext_fun (funext (ha.desc_on _ _))]
  exact hb i

lemma Skein.Cylinder.PlacementFamily.follows {f : ℝ → Manifold.Collars.OrientedEmbedding A B}
    (h : PlacementFamily R unitInterval f)
    (r : ℝ → unitInterval) (hr : Retracts r) :
    PlacementFamily R unitInterval (fun p => f (r p)) :=
  h.reparam hr.change

end Wide

section
open Skein.FramedFamily
variable {A B : Manifold.Collars.OrientedManifold n}

/-- Smooth place isotopy (criterion via real parameter). Only [0,1] matters. -/
def ExoticSphere.Annulus.BandDuality.Isotopic (i j : Manifold.Collars.OrientedEmbedding A B) :
    Prop :=
  ∃ f : ℝ → Manifold.Collars.OrientedEmbedding A B, f 0 = i ∧ f 1 = j ∧
    PlacementFamily R unitInterval f

lemma ExoticSphere.Annulus.BandDuality.Isotopic.refl (i : Manifold.Collars.OrientedEmbedding A B) :
    Isotopic i i :=
  ⟨_, rfl, rfl, .const i⟩

end

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

variable {I : Type} {F : Skein.TangleOperad}

namespace Skein.TangleOperad

abbrev into (F : TangleOperad) (h : PhaseMode) (X Y : Manifold.Collars.CollaredPiece 2)
    (i : Manifold.Collars.OrientedEmbedding X.inside Y.inside) : F.nil h X → F.nil h Y :=
  F.one (Color.empty _ X) (Color.empty _ Y)
    ((ExoticSphere.Annulus.BandDuality.DisjointPlacements.single i).op h)

namespace OperadLaws

variable (P : F.OperadLaws) (h : PhaseMode)

abbrev into (X Y : Manifold.Collars.CollaredPiece 2)
    (i : Manifold.Collars.OrientedEmbedding X.inside Y.inside) : F.nil h X ⥤ₕ F.nil h Y :=
  P.one (Color.empty _ X) (Color.empty _ Y)
    ((ExoticSphere.Annulus.BandDuality.DisjointPlacements.single i).op h)

def into_self (X : Manifold.Collars.CollaredPiece 2) :
    Morita.BundledCategory.CohomologyNatIso (P.into h X X (.refl _)) (F.nil h X).identity := by
  unfold OperadLaws.into
  rw [DisjointPlacements.op_unit () _ rfl]
  exact P.unit_one _

def into_seq (X Y Z : Manifold.Collars.CollaredPiece 2)
    (i : Manifold.Collars.OrientedEmbedding X.inside Y.inside)
    (j : Manifold.Collars.OrientedEmbedding Y.inside Z.inside) :
    Morita.BundledCategory.CohomologyNatIso (P.into h X Z (i.comp j))
      ((P.into h Y Z j).after (P.into h X Y i)) := by
  have split : InputPartition (fun _ : Unit => fun t : Unit => t) :=
    ⟨by rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩ _; rfl, fun _ => ⟨⟨(), ()⟩, rfl⟩⟩
  unfold OperadLaws.into
  rw [← (ExoticSphere.Annulus.BandDuality.DisjointPlacements.single j (A := Y) (N := Z)).subst_eq
      split
    (fun _ => ExoticSphere.Annulus.BandDuality.DisjointPlacements.single i) (ExoticSphere.Annulus.BandDuality.DisjointPlacements.single (i.comp j) (A := X)) (fun _ _ => rfl),
    DisjointPlacements.op_subst]
  exact P.insertFamily_unary (Color.empty h X) (Color.empty h Y) (Color.empty h Z)
    ((ExoticSphere.Annulus.BandDuality.DisjointPlacements.single j).op h)
    ((ExoticSphere.Annulus.BandDuality.DisjointPlacements.single i).op h)

def into_path (X Y : Manifold.Collars.CollaredPiece 2)
    (f : ℝ → Manifold.Collars.OrientedEmbedding X.inside Y.inside)
    (wf : PlacementFamily FramedFamily.R unitInterval f) :
    Morita.BundledCategory.CohomologyNatIso (P.into h X Y (f 0)) (P.into h X Y (f 1)) :=
  P.path_one (Color.empty h X) (Color.empty h Y)
    (fun t => (ExoticSphere.Annulus.BandDuality.DisjointPlacements.single (f t)).op h)
    (fun r hr => DisjointPlacements.wide (fun _ => wf.follows r hr))

def into_flows (X Y : Manifold.Collars.CollaredPiece 2)
    {i j : Manifold.Collars.OrientedEmbedding X.inside Y.inside} (e : Isotopic i j) :
    Morita.BundledCategory.CohomologyNatIso (P.into h X Y i) (P.into h X Y j) :=
  Classical.choice (by
    obtain ⟨f, rfl, rfl, wf⟩ := e
    exact ⟨P.into_path _ _ _ f wf⟩)

/-- Homotopy inverse criterion. -/
lemma into_equiv (X Y : Manifold.Collars.CollaredPiece 2)
    (i : Manifold.Collars.OrientedEmbedding X.inside Y.inside)
    (e : ∃ j, Isotopic (.refl _) (i.comp j) ∧ Isotopic (.refl _) (j.comp i)) :
    (P.into h X Y i).underlying.FullyFaithful ∧
    ∀ y, ∃ x, (F.nil h Y).Isomorphic (F.into h X Y i x) y :=
  let ⟨j, v, w⟩ := e
  let a := (P.into_seq h X Y X i j).symm.trans
    ((P.into_flows _ _ _ v).symm.trans (P.into_self ..))
  let b := (P.into_seq h Y X Y j i).symm.trans
    ((P.into_flows _ _ _ w).symm.trans (P.into_self ..))
  ⟨Morita.BundledCategory.CohomologyNatIso.equiv_fullyFaithful _ _ a b,
      fun y => ⟨_, b.isomorphic y⟩⟩

end OperadLaws
end Skein.TangleOperad

open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Multimap

namespace ExoticSphere.Annulus.BandDuality.DisjointPlacements
variable {M : I → Manifold.Collars.CollaredPiece 2} {N : Manifold.Collars.CollaredPiece 2}
  (v : BandDuality.DisjointPlacements M N)

def post (X : Manifold.Collars.CollaredPiece 2) (j : Manifold.Collars.OrientedEmbedding N.inside
      X.inside) :
    BandDuality.DisjointPlacements M X :=
  ⟨fun i => (v.e i).comp j, fun _ _ he => disjoint_left.mpr (by
    rintro _ ⟨x, rfl⟩ ⟨y, h⟩
    exact disjoint_left.mp (v.apart he) (mem_range_self x) ⟨y, j.inj h⟩)⟩

def pre (X : I → Manifold.Collars.CollaredPiece 2) (j : ∀ i, Manifold.Collars.OrientedEmbedding
      (X i).inside (M i).inside) :
    BandDuality.DisjointPlacements X N :=
  ⟨fun i => (j i).comp (v.e i), fun i l h => (v.apart h).mono
    (range_comp_subset_range (j i).f _) (range_comp_subset_range (j l).f _)⟩

variable [Finite I] (P : F.OperadLaws) (h : PhaseMode)

def iteratedSubstitution {J : Type} [Finite J] {K : I → Type} [∀ i, Finite (K i)]
    {L : J → Manifold.Collars.CollaredPiece 2} {r : ∀ i, K i → J} (hr : InputPartition r)
    (w : ∀ i, BandDuality.DisjointPlacements (fun t => L (r i t)) (M i)) :
    PartialNatIso ((v.subst hr w).perfectMap P h).toMultimap ((v.perfectMap P h).subst
      (T := fun j => F.nil h (L j)) r (fun i => ((w i).perfectMap P h).toMultimap)) := by
  unfold perfectMap
  rw [op_subst]
  exact P.subst (fun _ => .empty _ _) (.empty _ _) (v.op h) (fun j => .empty _ (L j))
    hr (fun i => (w i).op h)

def then_into (X : Manifold.Collars.CollaredPiece 2)
    (j : Manifold.Collars.OrientedEmbedding N.inside X.inside) :
    PartialNatIso ((v.post X j).perfectMap P h).toMultimap
      ((v.perfectMap P h).post (P.into h N X j)) := by
  let w : BandDuality.DisjointPlacements (fun _ : Unit => N) X := single j
  have s : InputPartition (fun _ : Unit => fun i : I => i) :=
    ⟨by rintro ⟨⟨⟩, _⟩ ⟨⟨⟩, _⟩ rfl; rfl, fun i => ⟨⟨(), i⟩, rfl⟩⟩
  rw [← w.subst_eq s (fun _ => v) (v.post X j) (fun _ _ => rfl)]
  let m := w.iteratedSubstitution P h s (fun _ => v)
  refine ⟨m.app, fun a g => ?_⟩
  change Morita.CohomologyIso.Square _ _ _ ((w.perfectMap P h).unary.mapCohomology
      ((v.perfectMap P h).map a))
  rw [Morita.BundledCategory.GradedMultimap.unary_h]
  exact m.square a g

def from_into (X : I → Manifold.Collars.CollaredPiece 2)
    (j : ∀ i, Manifold.Collars.OrientedEmbedding (X i).inside (M i).inside) :
    PartialNatIso ((v.pre X j).perfectMap P h).toMultimap
      ((v.perfectMap P h).pre (fun i => P.into h (X i) (M i) (j i))) := by
  have s : InputPartition (fun i : I => fun _ : Unit => i) :=
    ⟨by rintro ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ rfl; rfl, fun i => ⟨⟨i, ()⟩, rfl⟩⟩
  let w (i : I) : BandDuality.DisjointPlacements (fun _ : Unit => X i) (M i) := single (j i)
  rw [← v.subst_eq s w (v.pre X j) (fun _ _ => rfl)]
  let m := v.iteratedSubstitution P h s w
  refine ⟨m.app, fun a g => ?_⟩
  change Morita.CohomologyIso.Square _ _ _ ((v.perfectMap P h).map
      (fun i => ((w i).perfectMap P h).unary.mapCohomology (a i)))
  erw [funext (fun i => ((w i).perfectMap P h).unary_h (a i))]
  exact m.square a g

abbrev Full := Skein.DiskDensity.Total v.embeddings

omit [Finite I] in
lemma Full.empty [IsEmpty I] {v : BandDuality.DisjointPlacements M N} (hv : Full v) :
    IsEmpty N.inside.X :=
  ⟨fun x => isEmptyElim (hv x).choose⟩

abbrev disjointUnionInteriors (M : I → Manifold.Collars.CollaredPiece 2) :=
  (Skein.DiskDensity.disjointUnion fun i => (M i).inside).withoutBoundary

def disjointUnionSlots (M : I → Manifold.Collars.CollaredPiece 2) :
    BandDuality.DisjointPlacements M (disjointUnionInteriors M) :=
  Skein.DiskDensity.summandInclusions _

lemma disjointUnion_slots (M : I → Manifold.Collars.CollaredPiece 2) :
    Full (disjointUnionSlots M) :=
  Skein.DiskDensity.disjointUnionTotal _

omit [Finite I] in

lemma partition {J : Type} [Finite J] {K : J → Type} [∀ j, Finite (K j)]
    {L : J → Manifold.Collars.CollaredPiece 2} {r : ∀ j, K j → I} (hr : InputPartition r)
    (w : ∀ j, BandDuality.DisjointPlacements (fun t => M (r j t)) (L j)) (hw : ∀ j, Full (w j)) :
    ∃ a : BandDuality.DisjointPlacements L N, v = a.subst hr w := by
  have ne (j) : Injective (r j) := fun _ _ h => sigma_mk_injective (hr.1 h)
  let b (j) := v.reindex (r j) (ne j)
  let e (j) := (hw j).desc (b j).embeddings
  have eq (j t x) : (e j).f (((w j).e t).f x) = (v.e (r j t)).f x := (hw j).desc_on ..
  have apart : Pairwise (fun i j => Disjoint (range (e i).f) (range (e j).f)) := by
    intro i j h
    apply disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ ⟨y, p⟩
    obtain ⟨s, x, rfl⟩ := hw i x
    obtain ⟨t, y, rfl⟩ := hw j y
    exact h (congrArg Sigma.fst (@hr.1 ⟨i, s⟩ ⟨j, t⟩ (Skein.DiskDensity.mux_tag v.embeddings
      ((eq i s x).symm.trans (p.symm.trans (eq j t y))))))
  let a : BandDuality.DisjointPlacements L N := ⟨e, apart⟩
  exact ⟨a, (a.subst_eq hr w v (fun _ _ => funext (eq _ _))).symm⟩

lemma full_subst {J : Type} [Finite J] {K : I → Type} [∀ i, Finite (K i)]
    {L : J → Manifold.Collars.CollaredPiece 2} {r : ∀ i, K i → J} (hr : InputPartition r)
    (w : ∀ i, BandDuality.DisjointPlacements (fun t => L (r i t)) (M i)) (hw : ∀ i, Full (w i)) :
    (v.subst hr w).Full ↔ v.Full := by
  constructor
  · intro h y
    obtain ⟨j, x, rfl⟩ := h y
    obtain ⟨i, t, rfl⟩ := hr.cover j
    change ∃ _ _, _ = ((v.subst hr w).e (r i t)).f x
    rw [e_subst]
    exact ⟨i, _, rfl⟩
  · intro h y
    obtain ⟨i, x, rfl⟩ := h y
    obtain ⟨t, x, rfl⟩ := hw i x
    exact ⟨r i t, x, congrArg (fun p => p.f x) (v.e_subst hr w i t)⟩

lemma full_induction
    (G : ∀ {I : Type} [Finite I] {M : I → Manifold.Collars.CollaredPiece 2}
        {N : Manifold.Collars.CollaredPiece 2}, BandDuality.DisjointPlacements M N → Prop)
    (empty : ∀ {I : Type} [Finite I] [IsEmpty I] {M : I → Manifold.Collars.CollaredPiece 2}
        {N : Manifold.Collars.CollaredPiece 2}
      (v : BandDuality.DisjointPlacements M N), IsEmpty N.inside.X → G v)
    (single : ∀ X, G (single (A := X) (N := X) (.refl _)))
    (step : ∀ {I : Type} [Finite I] {K : Bool → Type} [∀ b, Finite (K b)]
      {M : I → Manifold.Collars.CollaredPiece 2} {L : Bool → Manifold.Collars.CollaredPiece 2}
        {N : Manifold.Collars.CollaredPiece 2} (v : BandDuality.DisjointPlacements L N), v.Full →
      ∀ {r : ∀ b, K b → I} (hr : InputPartition r)
      (w : ∀ b, BandDuality.DisjointPlacements (fun t => M (r b t)) (L b)),
      (∀ b, Full (w b)) → (∀ b, G (w b)) → G (v.subst hr w)) :
    ∀ {I : Type} [Finite I] {M : I → Manifold.Collars.CollaredPiece 2}
      {N : Manifold.Collars.CollaredPiece 2} (v : BandDuality.DisjointPlacements M N),
      v.Full → G v := by
  classical
  intro I i M N v hv
  induction h : Nat.card I using Nat.strong_induction_on generalizing I N with
  | h c ih =>
    cases isEmpty_or_nonempty I with
    | inl => exact empty v hv.empty
    | inr p =>
      obtain ⟨x⟩ := p
      let R := {j // j ≠ x}
      let K : Bool → Type := both Unit R
      have kw (b) : Finite (K b) := by cases b <;> simp only [K,both] <;> infer_instance
      let r : ∀ b, K b → I := both (fun _ => x) (fun j : R => j.val)
      have hr : InputPartition r := by
        constructor
        · rintro ⟨(_|_),j⟩ ⟨(_|_),l⟩ e
          · rfl
          · exact (l.property e.symm).elim
          · exact (j.property e).elim
          · rw [show j = l from Subtype.ext e]
        · intro j
          by_cases e : j = x
          · exact ⟨⟨false, ()⟩, e.symm⟩
          · exact ⟨⟨true, ⟨_, e⟩⟩, rfl⟩
      let L : Bool → Manifold.Collars.CollaredPiece 2 :=
        both (M x) (disjointUnionInteriors (fun j : R => M j))
      let w : ∀ b, BandDuality.DisjointPlacements (fun t => M (r b t)) (L b) :=
        both (BandDuality.DisjointPlacements.single (A := M x) (N := M x) (.refl _)) (disjointUnionSlots (fun j : R => M j))
      have hw (b) : (w b).Full := by
        cases b
        · exact fun x => ⟨(), x, rfl⟩
        · exact disjointUnion_slots _
      obtain ⟨a, rfl⟩ := @partition I M N v Bool _ K kw L r hr w hw
      apply @step I i K kw M L N a ((@full_subst Bool L N a _ I _ K kw M r hr w hw).mp hv) r hr w hw
      rintro (_|_)
      · exact single _
      · have lt : Nat.card R < c := by
          rw [← h]
          let := Fintype.ofFinite I
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_lt_of_injective_not_surjective
            (fun j : R => j.val) Subtype.val_injective (fun s => by
              obtain ⟨j, t⟩ := s x; exact j.property t)
        exact ih _ lt _ (hw true) rfl

variable {D : Bool → Manifold.Collars.CollaredPiece 2}

abbrev bi (w : BandDuality.DisjointPlacements D N) (P : F.OperadLaws) (h : PhaseMode) :
    Morita.BundledCategory.Bifunctor (F.nil h (D false)) (F.nil h (D true)) (F.nil h N) :=
  P.two (fun _ => .empty _ _) (.empty _ _) (w.op h)

lemma ap_bi (w : BandDuality.DisjointPlacements D N) (x : ∀ i, F.nil h (D i)) :
    (w.bi P h).obj₂ (x false) (x true) = w.on F h x :=
  congrArg (w.on F h) (funext (both rfl rfl))

end ExoticSphere.Annulus.BandDuality.DisjointPlacements

end

end OAI.Geometry
