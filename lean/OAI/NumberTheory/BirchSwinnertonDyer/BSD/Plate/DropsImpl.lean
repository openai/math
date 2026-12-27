module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds.Adjunction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Positive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Runoff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Duality
import OAI.NumberTheory.BirchSwinnertonDyer.Top
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy

/-!
# Traces on finite covers and regular patches

Compatibility of transfer on compact supports with integration;
trace formula for pull along proper with topological degree witness.
Push compatibilities by adjunction.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.Stage.Orientation
open Sing _root_.Topology Topology Filter

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Stage X} {B : Stage Y}
variable {o : A.Orientation} {p : B.Orientation} {f : X → Y} {n : ℕ}
variable {M : Type} [AddCommGroup M]
variable {R : Type} [CommRing R]

/-- Transfer commutes with trace. Check on a generator coming
from an open patch small enough to map injectively. -/
theorem trace_compactTransfer (dy : ∀ y, B.dim y = n)
    (hf : IsFiniteCover f) (hf' : o.Preserves p f) (a : CompactBetti X M) :
    p.trace M ((hf.compactTransfer M).H a) = o.trace M a := by
  have := A.metrizableSpace
  have := B.metrizableSpace
  have dx := hf'.pure_dim dy
  induction a using o.compact_induction dx with
  | low i hi a da => rw [trace_zero _ dy (((hf.compactTransfer M).H).deg₀ da) hi.ne,
      trace_zero _ dx da hi.ne]
  | add => simp_all only [map_add]
  | pt x m =>
    obtain ⟨_,_,_,_,t,_,u,rfl,hk,oi,oj⟩ := hf'.patch x
    rw [← bCompactPush_pointC t o oi u (hk u), hf.compactTransfer_sheet_H oi oj,
      trace_push t p dy oj (hk.trans hf'), trace_push t o dx oi hk]

theorem pdOver_bTransfer [Module R M] (dy : ∀ y, B.dim y = n)
    (hf : IsFiniteCover f) (hf' : o.Preserves p f) (proper : IsProperMap f)
    (a : CompactBetti Y R) (b : Betti X M) :
    p.pdOver R M a (hf.bTransfer M b) =
      o.pdOver R M ((kProper proper R).H a) b := by
  rw [pdOver_eq, pdOver_eq,
    ← hf.compactTransfer_kRightWith_H proper, trace_compactTransfer dy hf hf']

private theorem trace_kProper_cover (dy : ∀ y, B.dim y = n)
    (proper : IsProperMap f) (hf' : o.Preserves p f)
    [PreconnectedSpace Y] {y : Y} {d : ℕ} (hd : (f ⁻¹' {y}).ncard = d)
    (a : CompactBetti Y M) :
    o.trace M ((kProper proper M).H a) = d • p.trace M a := by
  have := A.t2
  have hf := IsFiniteCover.of_proper proper hf'.isLocalHomeomorph
  rw [← trace_compactTransfer dy hf hf',
    hf.compactTransfer_kProper_H _ (fun z => (hf.ncard_fiber_eq z y).trans hd), map_nsmul]

private theorem trace_kProper_point (dx : ∀ x, A.dim x = n) (dy : ∀ y, B.dim y = n)
    (hf : IsProperMap f) {y : Y}
    (reg : ∀ x, f x = y → o.PreservesAt p f x)
    {d : ℕ} (hd : (f ⁻¹' {y}).ncard = d) (m : M) :
    o.trace M ((kProper hf M).H (p.pointC y m)) = d • p.trace M (p.pointC y m) := by
  have := A.metrizableSpace
  have := B.metrizableSpace
  obtain ⟨L, hy, op, _, good⟩ := regular_patch hf reg
  have sq := TopPB.restrictPreimage hf.continuous L
  have oj := op.isOpenEmbedding_subtypeVal
  have oi := sq.isOpenEmbedding_fst oj
  obtain ⟨_, _, s,t,si,tj,st⟩ := square_open sq oj (fun v => good v v.prop)
  let z : L := ⟨y,hy⟩
  have card := (sq.bijOn z).ncard_eq.trans hd
  change o.trace M ((kProper hf M).H (p.pointC z.val m)) = d • p.trace M (p.pointC z.val m)
  rw [← bCompactPush_pointC t p oj z (tj z),
    kProper_push oi oj hf (hf.restrictPreimage L) sq.w sq.range_fst.ge,
    trace_push s o dx oi si, trace_push t p dy oj tj,
    trace_kProper_cover (tj.pure_dim dy) _ st card]

end BSD.Plate.Stage.Orientation

namespace BSD.Plate.Scene.DropsImpl
open Sing _root_.Topology Topology Filter
open Stage.Orientation

variable {X Y E : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
variable {A : Scene X} {B : Scene E} {t : ℕ} {e : E} {f : X → E}
variable {C : Scene Y}
variable {M : Type} [AddCommGroup M]
variable {R : Type} [CommRing R]

section Degree
variable {p : Y → X}

theorem trace_degree {d : ℕ} (deg : C.DegreeWitness A p d)
    (hp : IsProperMap p) (hol : C.Hol A p)
    (dimX : ∀ x, A.cdim x = t) (dimY : ∀ y, C.cdim y = t)
    (a : CompactBetti X M) :
    C.orientation.trace M ((kProper hp M).H a) =
      d • A.orientation.trace M a := by
  have dx := dim_of_cdim_const dimX
  have dy := dim_of_cdim_const dimY
  induction a using A.orientation.compact_induction dx with
  | low i hi a da =>
    rw [trace_zero _ dy ((kProper hp M).H.deg₀ da) hi.ne, trace_zero _ dx da hi.ne,
      smul_zero]
  | add => simp_all only [map_add, smul_add]
  | pt x m =>
    obtain ⟨x', hx, -, card, bij⟩ := deg x
    rw [(A.orientation.pointC_locally_constant M).apply_eq_of_isPreconnected
      isPreconnected_connectedComponent mem_connectedComponent hx]
    exact trace_kProper_point dy dx hp
      (fun y h => (hol y).preservesAt (bij y h)) card m

theorem pdOver_degree [Module R M] {d : ℕ} (deg : C.DegreeWitness A p d)
    (hp : IsProperMap p) (hol : C.Hol A p)
    (dimX : ∀ x, A.cdim x = t) (dimY : ∀ y, C.cdim y = t)
    (a : CompactBetti X R) (b : Betti X M) :
    C.orientation.pdOver R M ((kProper hp R).H a) (bPull hp.continuous M b) =
      d • A.orientation.pdOver R M a b := by
  rw [pdOver_eq, pdOver_eq, kProper, ← kPull_kRightWith_H]
  exact trace_degree deg hp hol dimX dimY _

theorem degree_injective
    {d : ℕ} (deg : C.DegreeWitness A p d)
    (hp : IsProperMap p) (hol : C.Hol A p)
    (dimX : ∀ x, A.cdim x = t) (dimY : ∀ y, C.cdim y = t)
    {K : Type} [Field K] (hd : (d:K) ≠ 0) :
    Function.Injective (bPull hp.continuous K) := by
  intro b b' h
  apply (A.orientation.duality (dim_of_cdim_const dimX) K).injective
  ext a
  change A.orientation.pdOver K K a b = A.orientation.pdOver K K a b'
  apply mul_left_cancel₀ hd
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← pdOver_degree deg hp hol dimX dimY,
    ← pdOver_degree deg hp hol dimX dimY, h]

theorem pour_bPull (h : A.Feeds B t e f)
    {f' : Y → E} (h' : C.Feeds B t e f')
    (hp : IsProperMap p) (hol : C.Hol A p)
    {d : ℕ} (deg : C.DegreeWitness A p d)
    (w : ∀ y, f (p y) = f' y) (a : Betti X M) :
    h'.pour M (bPull hp.continuous M a) = d • h.pour M a := by
  obtain rfl : f ∘ p = f' := funext w
  have := B.openLC
  refine B.orientation.pdOver_one_ext (R := ℤ) h.dim_tgt (h'.deg_pour _)
    (by unfold DG.Deg; rw [map_nsmul,(h.deg_pour a).eq]) ?_
  intro y _
  rw [map_nsmul, h'.pdOver_pour, h.pdOver_pour,
    ← kPull_sip h.continuous h.tends _ (proper_tends hp)]
  exact pdOver_degree deg hp hol h.source h'.source ..

end Degree

theorem pour_bTransfer (h : A.Feeds B t e f)
    {p : Y → X} {f' : Y → E} (h' : C.Feeds B t e f')
    (hp : IsFiniteCover p) (hol : C.Hol A p)
    (bij : ∀ y, Function.Bijective (C.D A p y))
    (w : ∀ y, f (p y) = f' y) (a : Betti Y M) :
    h.pour M (hp.bTransfer M a) = h'.pour M a := by
  obtain rfl : f ∘ p = f' := funext w
  have := B.openLC
  refine B.orientation.pdOver_one_ext (R := ℤ) h.dim_tgt
    (h.deg_pour _) (h'.deg_pour _) ?_
  intro y _
  rw [h.pdOver_pour,h'.pdOver_pour,
    ← kPull_sip h.continuous h.tends _ (proper_tends hp.proper)]
  exact pdOver_bTransfer h.dim_src hp (fun y => (hol y).preservesAt (bij y)) hp.proper ..

section Restrict
variable {L : Type} [TopologicalSpace L]
    {j : L → E} {i : Y → X} {p : Y → L}

private theorem pdOver_push
    {S : Stage L} {s : S.Orientation} {n : ℕ}
    (dim : ∀ z, B.dim z = n)
    (oj : IsOpenEmbedding j) (sj : s.Preserves B.orientation j)
    (y : CompactBetti L ℤ) (a : Betti E M) :
    B.orientation.pdOver ℤ M (bCompactPush oj ℤ y) a =
      s.pdOver ℤ M y (bPull oj.continuous M a) :=
  pdWith_push s B.orientation dim oj sj (.smul : ℤ →+ M →+ M) y a

private theorem restrict
    (dx : ∀ x, A.dim x = 2) (de : ∀ z, B.dim z = 2)
    (sq : TopPB i p f j) (oj : IsOpenEmbedding j)
    (hp : IsFiniteCover p)
    (hf : ∀ y, A.orientation.PreservesAt B.orientation f (i y))
    {a : Betti X M} (ha : (Betti X M).Deg 1 a)
    {b : Betti E M} (hb : (Betti E M).Deg 1 b)
    (w : ∀ y, (CompactBetti L ℤ).Deg 1 y →
      B.orientation.pdOver ℤ M (bCompactPush oj ℤ y) b =
        A.orientation.pdOver ℤ M
          (bCompactPush (sq.isOpenEmbedding_fst oj) ℤ ((kProper hp.proper ℤ).H y)) a) :
    bPull sq.continuous_bottom M b =
      hp.bTransfer M (bPull sq.continuous_fst M a) := by
  obtain ⟨_, _, s,t,si,tj,st⟩ := square_open sq oj hf
  have dt := tj.pure_dim de
  refine t.pdOver_one_ext (R := ℤ) dt ((bPull _ M).deg₀ hb)
    ((hp.bTransfer _).deg₀ ((bPull _ M).deg₀ ha)) ?_
  intro y dy
  rw [← pdOver_push de oj tj, w y dy,
    pdOver_push dx (sq.isOpenEmbedding_fst oj) si, pdOver_bTransfer dt hp st hp.proper]

theorem bPull_pour (h : A.Feeds B 0 e f)
    (sq : TopPB i p f j)
    (oj : IsOpenEmbedding j) (miss : e ∉ Set.range j)
    (hp : IsFiniteCover p)
    (hol : ∀ y, A.HolAt B f (i y))
    (bij : ∀ y, Function.Bijective (A.D B f (i y)))
    {a : Betti X M} (ha : (Betti X M).Deg 1 a) :
    bPull sq.continuous_bottom M (h.pour M a) =
    hp.bTransfer M (bPull sq.continuous_fst M a) := by
  refine restrict h.dim_src h.dim_tgt sq oj hp
    (fun y => (hol y).preservesAt (bij y)) ha (h.deg_pour _) ?_
  have := B.openLC
  have := B.metrizableSpace
  have := A.metrizableSpace
  intro y dy
  rw [h.pdOver_pour, sip_push sq oj miss h.tends hp.proper dy]

private theorem compact_contractible (dim : ∀ z, B.dim z = 2)
    [ContractibleSpace E]
    {y : CompactBetti E ℤ} (dy : (CompactBetti E ℤ).Deg 1 y) :
    y = 0 := by
  obtain ⟨a,da,eq⟩ := B.orientation.pd_int_one_lift dim ((CompactBetti E ℤ).part 1)
    (fun _ => (DG.deg_part ..).eq)
  have : a = 0 := (Betti_single_contractible E _).vanishes (by decide) da
  rw [← dy.eq, ← eq, this, map_zero]

theorem bTransfer_bPull_zero (dim : ∀ x, A.cdim x = 1)
    (dimE : ∀ z, B.cdim z = 1) (contr : ContractibleSpace E)
    (hf : IsProperMap f)
    (sq : TopPB i p f j)
    (oj : IsOpenEmbedding j)
    (hp : IsFiniteCover p)
    (hol : ∀ y, A.HolAt B f (i y))
    (bij : ∀ y, Function.Bijective (A.D B f (i y)))
    {a : Betti X M} (ha : (Betti X M).Deg 1 a) :
    hp.bTransfer M (bPull sq.continuous_fst M a) = 0 := by
  have dx := dim_of_cdim_const dim
  have de := dim_of_cdim_const dimE
  symm
  rw [← map_zero (bPull sq.continuous_bottom M)]
  refine restrict dx de sq oj hp
    (fun y => (hol y).preservesAt (bij y)) ha (DG.deg_zero ..) ?_
  have := B.metrizableSpace
  have := A.metrizableSpace
  intro y dy
  rw [← kProper_push (sq.isOpenEmbedding_fst oj) oj hf hp.proper sq.w sq.range_fst.ge,
    compact_contractible de ((bCompactPush oj ℤ).deg₀ dy)]
  simp

end Restrict

end BSD.Plate.Scene.DropsImpl

end OAI.NumberTheory.BirchSwinnertonDyer
