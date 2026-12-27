module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.TraceSeed

public noncomputable section

/-!
# Trace

Canonical trace on compact cohomology for pure oriented stages.
It is characterized by degree and evaluation on point classes.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation

open Function Sing _root_.Topology Topology Filter

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Stage X} {B : Stage Y}
  {M N : Type} [AddCommGroup M] [AddCommGroup N] {R : Type} [CommRing R]

variable (o : A.Orientation) (p : B.Orientation) {n : ℕ}

include o in
theorem compact_le (h : ∀ x, A.dim x = n)
    (M : Type) [AddCommGroup M] :
    (CompactBetti X M).LE n :=
  (o.fundamental h M).1

/-- Induct on a class of top degree, reducing to point classes. -/
theorem top_induction (h : ∀ x, A.dim x = n)
    {P : CompactBetti X M → Prop}
    (zero : P 0) (pt : ∀ x m, P (o.pointC x m))
    (add : ∀ a b, P a → P b → P (a+b))
    {a} (ha : (CompactBetti X M).Deg n a) : P a :=
  (o.fundamental h M).2.1 P zero pt add _ ha

/-- More flexible induction, combined with the grading. -/
theorem compact_induction (h : ∀ x, A.dim x = n)
    {P : CompactBetti X M → Prop} (a)
    (low : ∀ i, i < (n:ℤ) → ∀ a, (CompactBetti X M).Deg i a → P a)
    (pt : ∀ x m, P (o.pointC x m))
    (add : ∀ a b, P a → P b → P (a+b)) : P a := by
  have zero : P 0 := low (-1) (by omega) 0 (DG.deg_zero ..)
  refine DG.induction a ?_ add
  intro i x hx
  rcases lt_trichotomy i (n:ℤ) with e|rfl|e
  · exact low _ e _ hx
  · exact o.top_induction h zero pt add hx
  · exact (o.compact_le h M e hx).symm ▸ zero

private structure Traces (tr : CompactBetti X M →+ M) : Prop where
  part {n : ℕ} (h : ∀ x, A.dim x = n) (a) :
    tr ((CompactBetti X M).part n a) = tr a
  pt {n : ℕ} (h : ∀ x, A.dim x = n) (x m) :
    tr (o.pointC x m) = m
  junk (h : ¬ ∃ n, ∀ x, A.dim x = n) : tr = 0

private theorem exists_tr (M : Type) [AddCommGroup M] :
    ∃ tr : CompactBetti X M →+ M, Traces o tr := by
  rcases isEmpty_or_nonempty X with he|⟨⟨x⟩⟩
  · exact ⟨0, fun _ _ => rfl, fun _ x => isEmptyElim x, fun _ => rfl⟩
  by_cases h : ∃ n, ∀ x, A.dim x = n
  · obtain ⟨n,hn⟩ := h
    obtain ⟨tr, hp, ht⟩ := (o.fundamental hn M).2.2
    refine ⟨tr, ?_, fun _ => ht, fun he => (he ⟨_,hn⟩).elim⟩
    intro i hi
    rwa [(hi x).symm.trans (hn x)]
  · exact ⟨0, fun _ _ => rfl, fun hi => (h ⟨_,hi⟩).elim, fun _ => rfl⟩

/-- Trace on compactly supported cohomology: normalized by point classes,
concentrated at the top degree for pure stages. Zero if not pure. -/
def trace (M : Type) [AddCommGroup M] : CompactBetti X M →+ M :=
  (exists_tr o M).choose

theorem trace_part (h : ∀ x, A.dim x = n) (a : CompactBetti X M) :
    o.trace M ((CompactBetti X M).part n a) = o.trace M a :=
  (exists_tr o M).choose_spec.part h a

theorem trace_pointC (h : ∀ x, A.dim x = n) (x : X) (m : M) :
    o.trace M (o.pointC x m) = m :=
  (exists_tr o M).choose_spec.pt h x m

theorem trace_junk (h : ¬ ∃ n, ∀ x, A.dim x = n)
    (M : Type) [AddCommGroup M] :
    o.trace M = 0 :=
  (exists_tr o M).choose_spec.junk h

@[expose] section

theorem trace_zero (h : ∀ x, A.dim x = n)
    {i : ℤ} {a : CompactBetti X M}
    (ha : (CompactBetti X M).Deg i a) (hi : i ≠ n) :
    o.trace M a = 0 := by
  rw [← o.trace_part h, ha.eq_zero hi.symm, map_zero]

theorem pointC_trace [PreconnectedSpace X] (h : ∀ x, A.dim x = n)
    (x : X) (a : CompactBetti X M) :
    o.pointC x (o.trace M a) = (CompactBetti X M).part n a := by
  induction a using o.compact_induction h with
  | low i hi a ha => rw [o.trace_zero h ha hi.ne, map_zero, ha.eq_zero hi.ne']
  | pt y m => rw [o.trace_pointC h, ← h y, (o.deg_pointC y m).eq, o.pointC_const x y m]
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]

theorem trace_top_bijective [ConnectedSpace X] (h : ∀ x, A.dim x = n)
    (M : Type) [AddCommGroup M] :
    Bijective (fun a : (CompactBetti X M).slice n => o.trace M a) := by
  let x : X := Classical.arbitrary X
  constructor
  · intro a b e
    dsimp only at e
    exact Subtype.ext <| a.2.eq.symm.trans (by
      rw [← o.pointC_trace h x, e, o.pointC_trace h x, b.2.eq])
  · intro m
    exact ⟨⟨_, h x ▸ o.deg_pointC x m⟩, o.trace_pointC h x m⟩

theorem trace_kCoeff (u : M →+ N) (a : CompactBetti X M) :
    o.trace N ((kCoeff _ u).H a) = u (o.trace M a) := by
  by_cases h : ∃ n, ∀ x, A.dim x = n
  · obtain ⟨_,h⟩ := h
    induction a using o.compact_induction h with
    | low i hi a ha =>
      rw [o.trace_zero h ((kCoeff _ u).H.deg₀ ha) hi.ne, o.trace_zero h ha hi.ne, map_zero]
    | pt => rw [kCoeff_pointC, o.trace_pointC h, o.trace_pointC h]
    | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, map_add]
  · simp [o.trace_junk h]

theorem trace_smul [Module R M] (r : R) (a : CompactBetti X M) :
    o.trace M (r • a) = r • o.trace M a := by
  rw [← kCoeff_scale_H, trace_kCoeff]
  rfl

def traceL (R : Type) [CommRing R] : CompactBetti X R →ₗ[R] R :=
  { o.trace R with map_smul' := o.trace_smul }

theorem traceL_apply (a : CompactBetti X R) :
    o.traceL R a = o.trace R a := rfl

theorem trace_push_signed (h : ∀ y, B.dim y = n)
    {f : X → Y} (hf : IsOpenEmbedding f)
    (s : ℤ) (hs : ∀ x, o.SignedAt p f x s)
    (a : CompactBetti X M) :
    p.trace M (bCompactPush hf M a) = s • o.trace M a := by
  have hx : ∀ x, A.dim x = n := fun x => (hs x).dim_eq.trans (h _)
  induction a using o.compact_induction hx with
  | low i hi a ha =>
    rw [p.trace_zero h ((bCompactPush hf M).deg₀ ha) hi.ne, o.trace_zero hx ha hi.ne, smul_zero]
  | pt x m =>
    rw [o.bCompactPush_pointC_signed p hf x s (hs x), map_zsmul,
      p.trace_pointC h, o.trace_pointC hx]
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, smul_add]

theorem trace_push (h : ∀ y, B.dim y = n)
    {f : X → Y} (hf : IsOpenEmbedding f)
    (hs : o.Preserves p f)
    (a : CompactBetti X M) :
    p.trace M (bCompactPush hf M a) = o.trace M a := by
  rw [o.trace_push_signed p h hf 1 (by simp only [Int.cast_one]; exact hs), one_smul]

theorem trace_outer {n' : ℕ}
    (h : ∀ x, A.dim x = n) (h' : ∀ y, B.dim y = n')
    {L : Type} [AddCommGroup L] (u : M →+ N →+ L)
    (a : CompactBetti X M) (b : CompactBetti Y N) :
    (o.prod p).trace L ((compactOuterWith X Y u).H a b) =
      u (o.trace M a) (p.trace N b) := by
  have hh : ∀ z, (A.prod B).dim z = n+n' := fun z => by rw [dim_prod, h, h']
  induction a using o.compact_induction h with
  | add _ _ e e' => simp [e,e']
  | low i hi a ha =>
    rw [o.trace_zero h ha hi.ne]
    simp only [map_zero, AddMonoidHom.zero_apply]
    induction b using DG.induction with
    | add _ _ e e' => simp [e,e']
    | deg j b hb =>
      rcases lt_or_ge (n':ℤ) j with hj|hj
      · simp [p.compact_le h' N hj hb]
      exact (o.prod p).trace_zero hh ((compactOuterWith X Y u).H.deg ha hb) (by omega)
  | pt x m =>
    induction b using p.compact_induction h' with
    | add _ _ e e' => simp [e,e']
    | low i hi b hb =>
      rw [p.trace_zero h' hb hi.ne, map_zero]
      exact (o.prod p).trace_zero hh ((compactOuterWith X Y u).H.deg (o.deg_pointC x m) hb)
        (by rw [h]; omega)
    | pt =>
      rw [compactOuter_pointC, (o.prod p).trace_pointC hh, o.trace_pointC h, p.trace_pointC h']

/-! ### On compact manifolds -/

variable [CompactSpace X]

/-- Trace in ordinary cohomology of a compact stage. -/
def classic (M : Type) [AddCommGroup M] : Betti X M →+ M :=
  (o.trace M).comp (compactFull X M).H.toAddMonoidHom

theorem classic_eq (a : Betti X M) :
    o.classic M a = o.trace M ((compactFull X M).H a) := rfl

theorem classic_kι (a : CompactBetti X M) :
    o.classic M ((kι _ M).H a) = o.trace M a := by
  rw [classic_eq, kFull_kι_H]

theorem classic_part (h : ∀ x, A.dim x = n) (a : Betti X M) :
    o.classic M ((Betti X M).part n a) = o.classic M a := by
  rw [classic_eq, ← DG.Hom.part_apply₀, o.trace_part h, classic_eq]

theorem classic_point (h : ∀ x, A.dim x = n) (x : X) (m : M) :
    o.classic M ((kι _ M).H (o.point x m)) = m := by
  simpa only [pointC_eq, ← classic_kι, kι_kIncl_H] using o.trace_pointC h x m

theorem classic_bCoeff (u : M →+ N) (a : Betti X M) :
    o.classic N (bCoeff X u a) = u (o.classic M a) := by
  rw [classic_eq, kFull_bCoeff_H, trace_kCoeff, classic_eq]

theorem classic_smul [Module R M] (r : R) (a : Betti X M) :
    o.classic M (r • a) = r • o.classic M a := by
  rw [classic_eq, (kFull_linear cocompact_eq_bot M R).H, trace_smul, classic_eq]
  rfl

def classicL (R : Type) [CommRing R] : Betti X R →ₗ[R] R :=
  { o.classic R with map_smul' := o.classic_smul }

theorem classicL_apply (a : Betti X R) :
    o.classicL R a = o.classic R a := rfl

include o in
theorem betti_le_of_compact (h : ∀ x, A.dim x = n)
    (M : Type) [AddCommGroup M] :
    (Betti X M).LE n := by
  intro i hi a ha
  apply (kFull_QI cocompact_eq_bot M).injective
  rw [map_zero]
  exact o.compact_le h M hi ((compactFull X M).H.deg₀ ha)

theorem point_classic [PreconnectedSpace X] (h : ∀ x, A.dim x = n)
    (x : X) (a : Betti X M) :
    (kι _ M).H (o.point x (o.classic M a)) = (Betti X M).part n a := by
  have eq := congrArg (kι _ M).H (o.pointC_trace h x ((compactFull X M).H a))
  rwa [pointC_eq, kι_kIncl_H, ← DG.Hom.part_apply₀, kι_kFull_H] at eq

theorem classic_top_bijective [ConnectedSpace X] (h : ∀ x, A.dim x = n)
    (M : Type) [AddCommGroup M] :
    Bijective (fun a : (Betti X M).slice n => o.classic M a) := by
  let x := Classical.arbitrary X
  constructor
  · intro a b e
    dsimp only at e
    exact Subtype.ext <| a.2.eq.symm.trans (by
      rw [← o.point_classic h x, e, o.point_classic h x, b.2.eq])
  · intro m
    have hx := (kι _ M).H.deg₀ (o.deg_point x m)
    rw [h] at hx
    exact ⟨⟨_, hx⟩, o.classic_point h x m⟩

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation
