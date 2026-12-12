import OAI.Geometry.Skein.PhasedTangle.Insertion

/-!
Equivalences of collared pieces transport boundary data and families of operations in both
directions.
-/

/-! Pullback of signatures and strict unary isomorphisms along `CollarEquiv`. -/

namespace OAI.Geometry.Manifold.Collars.CollarEquiv

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily Skein.PhasedTangle

variable {k l m n : ℕ} {h : PhaseMode}
variable {P : OpenManifold k} {s : Set P.X} {N : CollaredPiece 2}

variable {M : CollaredPiece 2} (e : CollarEquiv M N)

lemma localDiffeoAt_interior (x) : LocalDiffeoAt (Inner M) (Inner N) e.inside x :=
  e.interiorOrientation.regular x

lemma hereR (x) : LocalDiffeoAt M.bd N.bd e.boundaryEquiv x := e.boundaryOrientation.regular x

def boundaryHomeo : M.bd.X ≃ₜ N.bd.X where
  toEquiv := e.boundaryEquiv
  continuous_toFun := e.boundaryOrientation.regular.contMDiff.continuous
  continuous_invFun := e.symm.boundaryOrientation.regular.contMDiff.continuous

lemma boundary_tendsto_cocompact : Tendsto e.boundaryEquiv (cocompact M.bd.X) (cocompact N.bd.X) :=
  le_of_eq e.boundaryHomeo.map_cocompact

lemma farT : Tendsto e.inside (atInfinity M) (atInfinity N) :=
  le_of_eq e.preservesCocompact

lemma edgeT : Tendsto (Prod.map e.boundaryEquiv id) (nearBoundary M) (nearBoundary N) :=
  fun _ ⟨_, d⟩ => ⟨_, fun _ h => d _ h⟩

structure IsPullback (a : Background h M) (b : Background h N) : Prop where
  pullback_frame : a.boundary.field = gaugePull M.bd e.boundaryEquiv 1 b.boundary.field
  boundary_pullback : a.boundary.phases = b.boundary.phases ∘ e.boundaryEquiv
  L : a.phases = b.phases ∘ e.inside

lemma exists_pullback (b : Background h N) : ∃ a, e.IsPullback a b := by
  have c := e.interiorOrientation.regular.contMDiff.continuous
  have r := e.boundaryOrientation.regular.contMDiff.continuous
  have s : ∀ᶠ x in cocompact M.bd.X, (b.boundary.phases ∘ e.boundaryEquiv) x = 1 ∧
      gaugePull M.bd e.boundaryEquiv 1 b.boundary.field x = 0 :=
    (e.boundary_tendsto_cocompact.eventually b.boundary.trivialAtInfinity).mono
      fun _ h => ⟨h.1, gaugePull_one_zero h.2⟩
  obtain ⟨d, k, p⟩ := Boundary.exists_of_field
    (b.boundary.regularBackground.comp r.continuousOn (mapsTo_univ ..))
    (b.boundary.compatible.pull e.hereR) s
  have j : ∀ᶠ x in nearBoundary M,
      b.phases (e.inside (M.body.innerCollar x)) = d.phases x.1 := by
    filter_upwards [e.edgeT.eventually b.collar] with ⟨x, t⟩ h
    rw [e.map_innerCollar, k]
    exact h
  exact ⟨⟨d, _, b.regularBackground.comp c.continuousOn (mapsTo_univ ..),
        e.farT.eventually b.trivialAtInfinity, j⟩,
    p, k, rfl⟩

def pull (b : Background h N) : Background h M := (e.exists_pullback b).choose

lemma isPullback (b : Background h N) : e.IsPullback (e.pull b) b :=
  (e.exists_pullback b).choose_spec

variable {e}

namespace IsPullback

variable {a : Background h M} {b : Background h N} (r : e.IsPullback a b)
include r

lemma symm : e.symm.IsPullback b a where
  pullback_frame := by
    funext y
    rw [r.pullback_frame, gaugePull_one_comp (e.symm.hereR y).smoothAt (e.hereR _).smoothAt,
      show e.boundaryEquiv ∘ e.symm.boundaryEquiv = id from e.boundaryEquiv.self_comp_symm, gaugePull_id]
  boundary_pullback := by rw [r.boundary_pullback,Function.comp_assoc,show e.boundaryEquiv ∘ e.symm.boundaryEquiv = id from e.boundaryEquiv.self_comp_symm,comp_id]
  L := by rw [r.L,Function.comp_assoc,show e.inside ∘ e.symm.inside = id from e.inside.self_comp_symm,comp_id]

lemma forget : e.IsPullback a.forget b.forget where
  pullback_frame := let j := congrArg Field.frame r.pullback_frame; Field.ext j (div_one (fun _ => (1 : Circle))).symm
  boundary_pullback := rfl
  L := rfl

lemma collar {p : Field (Inner N)} {x : M.bd.X × OpenUnit}
    (c : MatchesBoundary N b.boundary.field p (Prod.map e.boundaryEquiv id x)) :
    MatchesBoundary M a.boundary.field (gaugePull (Inner M) e.inside 1 p) x := by
  have l : SmoothAt (CollarDomain M) (CollarDomain N) (Prod.map e.boundaryEquiv id) x :=
    ((e.hereR x.1).prod localDiffeoAt_id).smoothAt
  have m : SmoothAt (CollarDomain M) (Inner M) M.body.innerCollar x :=
    LocalDiffeoAt.smoothAt (M.body.innerCollar_local _)
  have n : SmoothAt (CollarDomain N) (Inner N) N.body.innerCollar (Prod.map e.boundaryEquiv id x) :=
    LocalDiffeoAt.smoothAt (N.body.innerCollar_local _)
  have j : e.inside ∘ M.body.innerCollar = N.body.innerCollar ∘ Prod.map e.boundaryEquiv id :=
    funext fun x => e.map_innerCollar x.1 x.2
  unfold MatchesBoundary
  rw [r.pullback_frame, gaugePull_one_comp m (e.localDiffeoAt_interior _).smoothAt,
      gaugePull_one_comp smoothAt_fst (e.hereR _).smoothAt,
      j, ← gaugePull_one_comp l n]
  exact (gaugePull_mono c).trans (gaugePull_one_comp l smoothAt_fst _)

def act (y : DecoratedTangle b) : DecoratedTangle a :=
  .ofField (gaugePull (Inner M) e.inside 1 y.field)
    (by rw [r.L]; exact y.compatible.pull e.localDiffeoAt_interior)
    ((e.farT.eventually y.trivialAtInfinity).mono fun _ h => gaugePull_one_zero h)
    ((e.edgeT.eventually y.collar).mono fun _ => r.collar)

lemma read (y : DecoratedTangle b) :
    gaugePull (Inner N) e.symm.inside 1 (r.act y).field = y.field := by
  change gaugePull _ _ _ (gaugePull (Inner M) e.inside 1 y.field) = _
  funext z
  rw [gaugePull_one_comp (e.symm.localDiffeoAt_interior _).smoothAt
      (e.localDiffeoAt_interior _).smoothAt,
      show e.inside ∘ e.symm.inside = id from e.inside.self_comp_symm, gaugePull_id]

variable {ι : Type} [Subsingleton ι]

def op (i : ι) : Insertion (fun _ : ι => b) a where
  placements _ := ⟨_, e.symm.interiorOrientation, e.symm.inside.injective⟩
  disjoint_ranges := fun _ _ h => (h (Subsingleton.elim ..)).elim
  insertRaw x := (r.forget.act (unphasedDecoratedTangle b.forget (x i))).tangle
  pull_insertRaw x j := by
    cases Subsingleton.elim j i
    exact (congrArg Field.frame (r.forget.read (unphasedDecoratedTangle b.forget (x i))) : _)
  insertRaw_eq_off _ _ _ h := (h (mem_iUnion.mpr ⟨i, e.symm.inside.surjective _⟩)).elim
  gauges _ := 1
  gaugeOn _ := by rw [← r.symm.L]; exact .refl
  insert x := r.act (x i)
  underlying_insert _ := tangle_ext rfl
  pull_insert x j := by cases Subsingleton.elim i j; exact r.read _
  insert_eq_off _ _ _ h := (h (mem_iUnion.mpr ⟨i, e.symm.inside.surjective _⟩)).elim

end IsPullback

section
variable {a : P.X → Background h M} {b : P.X → Background h N}
variable (r : ∀ t, e.IsPullback (a t) (b t))
include r

lemma wide (k : BackgroundFamilyOn P s b) : BackgroundFamilyOn P s a where
  boundary := by
    constructor
    · simp only [fun i => (r i).boundary_pullback]
      exact k.boundary.regularBackground.comp
        (continuous_fst.prodMk (e.boundaryHomeo.continuous.comp continuous_snd)).continuousOn
        (fun _ => id)
    · simp only [fun i => (r i).boundary_pullback, fun i => (r i).pullback_frame]
      exact k.boundary.compatible.pull e.hereR
    · simp only [fun i => (r i).boundary_pullback]
      exact (e.boundary_tendsto_cocompact.eventually k.boundary.trivialAtInfinity).mono fun _ h t
        ht =>
        ⟨(h t ht).1, (congrFun (r t).pullback_frame _).trans (gaugePull_one_zero (h t ht).2)⟩
  regularBackground := by
    simp only [fun i => (r i).L]
    exact k.regularBackground.comp
      (continuous_fst.prodMk (e.interiorOrientation.regular.contMDiff.continuous.comp continuous_snd)).continuousOn
      (fun _ => id)
  trivialAtInfinity := by
    simp only [fun i => (r i).L]
    exact e.farT.eventually k.trivialAtInfinity
  collar := by
    filter_upwards [e.edgeT.eventually k.collar] with ⟨x, t⟩ h p hp
    rw [(r p).L, (r p).boundary_pullback, comp_apply, e.map_innerCollar]
    exact h p hp

lemma wide_act {x : ∀ t, DecoratedTangle (b t)} (k : DecoratedTangleFamilyOn P s x) :
    DecoratedTangleFamilyOn P s (fun t => (r t).act (x t)) where
  background := wide r k.background
  compatible := by
    simp only [fun i => (r i).L]
    exact k.compatible.pull e.localDiffeoAt_interior
  trivialAtInfinity := (e.farT.eventually k.trivialAtInfinity).mono fun _ h t ht => gaugePull_one_zero (h t ht)
  collar := (e.edgeT.eventually k.collar).mono fun _ h t ht => (r t).collar (h t ht)

variable {ι : Type} [Subsingleton ι]

lemma wide_op (k : BackgroundFamilyOn P s b) (i : ι) :
    InsertionFamilyOn P s (fun t => (r t).op i) where
  dom _ := k
  cod := wide r k
  smooth _ z _ := ((e.symm.localDiffeoAt_interior z.2).smoothAt.comp smoothAt_snd).smoothGermWithin
  gauge _ := by
    simp only [fun i => (r i).symm.L]
    exact GaugeOn.refl
  insertRaw_familyOn _ _ x hx :=
    (wide_act (x := fun q => unphasedDecoratedTangle _ (x q i))
      (fun _ => (r _).forget) (.of_unphased (hx i))).undecorated
  insert_familyOn _ _ _ hx := wide_act (fun _ => r _) (hx i)

end

variable (e) {ι : Type} [Subsingleton ι]

def pushOp (b : Background h N) (i : ι) : Insertion (fun _ : ι => e.pull b) b :=
  (e.isPullback b).symm.op i

def pullOp (b : Background h N) (i : ι) : Insertion (fun _ : ι => b) (e.pull b) :=
  (e.isPullback b).op i

variable {b : s → Background h N}

lemma pull_family (k : BackgroundFamily P b) : BackgroundFamily P (fun x => e.pull (b x)) :=
  fun ρ hρ => wide (fun _ => e.isPullback _) (k ρ hρ)

lemma pushOp_family (k : BackgroundFamily P b) (i : ι) :
    InsertionFamily P (fun x => e.pushOp (b x) i) :=
  fun ρ hρ => wide_op (fun _ => (e.isPullback _).symm) (e.pull_family k ρ hρ) i

lemma pullOp_family (k : BackgroundFamily P b) (i : ι) :
    InsertionFamily P (fun x => e.pullOp (b x) i) :=
  fun ρ hρ => wide_op (fun _ => e.isPullback _) (k ρ hρ) i

end

end OAI.Geometry.Manifold.Collars.CollarEquiv
