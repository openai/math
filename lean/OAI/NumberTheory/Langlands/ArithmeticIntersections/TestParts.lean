module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Readings
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Export
import OAI.NumberTheory.Langlands.Jensen.Integrate
import OAI.NumberTheory.Langlands.Jensen.TameGaussian
import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.NumberTheory.Langlands.JensenReg
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.LMS.Disintegration.Rank
import OAI.NumberTheory.Langlands.LMS.Disintegration.Geometry
import OAI.Geometry.Langlands.RelativeDisplacement
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Sound

/-! # The joint tests on sectors -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TestParts

open Geometry.Langlands
open Filter Rack Jensen BLine Arith ProbabilityTheory
open scoped _root_.Topology

section

variable {C : Ac} [Tensor C] [Rows C]
    {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    {V : Set (BLine K)} {S T : LMS C}

def send (f : S.Embedding T) (g : Gens S K) : Gens T K :=
  fun A => (fun x : K → S A => fun z => f (x z)) '' g A

variable {f : S.Embedding T} {g : Gens S K}
  (surj : ∀ A, Function.Surjective (f.toFun (A := A)))

include surj

omit [NontriviallyNormedField K] [IsUltrametricDist K] in
private lemma sends_word {H} {A x} (hx : Word H T (send f g) (A := A) x) :
    ∃ y : K → S A, Word H S g y ∧ x = fun z => f (y z) := by
  induction hx with
  | var h =>
    obtain ⟨_, hx, rfl⟩ := h
    exact ⟨_,.var hx,rfl⟩
  | const z =>
    obtain ⟨x,rfl⟩ := surj _ z
    exact ⟨_,.const x,rfl⟩
  | shift hh _ i =>
    obtain ⟨y,hy,rfl⟩ := i
    exact ⟨_, .shift hh hy, funext fun _ => (f.map_shift ..).symm⟩
  | act e _ i =>
    obtain ⟨y,hy,rfl⟩ := i
    exact ⟨_,.act e hy, funext fun _ => (f.map_act ..).symm⟩
  | sum h _ _ i j =>
    obtain ⟨y,hy,rfl⟩ := i
    obtain ⟨x,hx,rfl⟩ := j
    exact ⟨_, .sum h hy hx, funext fun _ => (f.map_sum ..).symm⟩
  | mul _ _ i j =>
    obtain ⟨y,hy,rfl⟩ := i
    obtain ⟨x,hx,rfl⟩ := j
    exact ⟨_, .mul hy hx, funext fun _ => (f.map_mul ..).symm⟩

private lemma send_on (h : On S V g) : On T V (send f g) where
  reg hx := by
    obtain ⟨x,hx,rfl⟩ := hx
    exact (h.reg hx).map (f.isometry _).lipschitzWith
  rank hx := by
    obtain ⟨x,hx,rfl⟩ := hx
    simpa only [f.rk_map] using h.rank hx
  test hp _ _ hx y := by
    obtain ⟨x,hx',rfl⟩ := sends_word surj hx
    obtain ⟨y,rfl⟩ := surj _ y
    simpa only [f.gap_map] using h.test hp hx' y

omit surj in
private lemma disp {A} (x y : S A) :
    displacement (f x) (f y) = displacement x y := by
  rw [displacement, displacement]
  simp only [← f.map_shift, f.gap_map]

end

variable [HaveSys] {p : Nat.Primes}
variable {R : Arith} {u v : R.Place}

/-- A test roster lives on an open set; `Joint` expresses
joint evaluated tests. `Listed` gives primitives listed with that
roster (possibly with different variances on different sectors). -/
abbrev Roster (u : R.Place) (p : Nat.Primes) :=
  ∀ e : u.Eval, Gens e.system (Tilt p (Cp p))

def Joint (g : Roster u p) (V : Set (BLine (Tilt p (Cp p)))) : Prop :=
  IsOpen V ∧ ∀ e, On e.system V (g e)

structure Listed (g : Roster u p) (V : Set (BLine (Tilt p (Cp p)))) {A : Row R.B}
    (x : (Tilt p (Cp p)) → u.system A) : Prop where
  good z : u.sections.Good (x z)
  mem e : (fun z => u.sections.rep (x z) e) ∈ g e A
  gaussian z e :
    displacement 0 (u.sections.rep (x z) e) =
      gaussianReal 0 (dist (u.sections.rep (x z) e) 0 ^ 2).toNNReal
  bounded : ∃ C, ∀ z, pt z ∈ V → ∀ e, dist (u.sections.rep (x z) e) 0 ≤ C
  still z : pt z ∈ V → ∀ᶠ y in 𝓝 z, x y = x z

variable {V : Set (BLine (Tilt p (Cp p)))} {g : Roster u p}
  {A : Row R.B} {x : (Tilt p (Cp p)) → u.system A}

private lemma Listed.tame (h : Listed g V x) (hV : IsOpen V) :
    UniformTameOn V (fun e z => u.sections.rep (x z) e) := by
  obtain ⟨C,hC⟩ := h.bounded
  apply UniformTameOn.of_gaussian
  · intro z hz δ hδ
    filter_upwards [h.still z hz] with y hy
    simpa only [hy, dist_self] using fun _ => hδ
  · intro s hs
    have ev : ∀ᶠ z in s.cn, pt z ∈ V := tendsto_comap (hV.mem_nhds hs)
    exact ⟨C, ev.mono fun z hz e => ⟨hC z hz e, h.gaussian z e⟩⟩

lemma Joint.integrated [IsAlgClosed (Tilt p (Cp p))] (h : Joint g V) :
    On u.system V (fun _ => {x | Listed g V x}) :=
  On.of_evaluated h.1 u.sections.toDisintegration h.2
    (fun {_ _} (hx : Listed _ _ _) =>
      ⟨hx.tame h.1, fun e => (h.2 e).markOn (hx.mem e)⟩)

section

variable [SystemGrouping R]

def localize (s : v.SectorOf u) (g : Roster u p) : Roster v p :=
  fun e => send (s.port e) (g (e.expand u))

lemma Joint.sector (h : Joint g V) (s : v.SectorOf u) :
    Joint (localize s g) V :=
  ⟨h.1, fun e => send_on (s.system.eval.choose_spec.2.1 e) (h.2 _)⟩

lemma Listed.sector (h : Listed g V x) (s : v.SectorOf u) :
    Listed (localize s g) V (fun z => u.res v (x z)) where
  good z := s.good_res (h.good z)
  mem e := ⟨_, h.mem _, funext fun z => s.port_rep (h.good z) e⟩
  gaussian z e := by
    rw [← s.port_rep (h.good z), ← (s.port e).map_zero,
      (s.port e).dist_map, disp]
    exact h.gaussian z _
  bounded := by
    obtain ⟨C,hC⟩ := h.bounded
    exact ⟨C, fun z hz e => by
      rw [← s.port_rep (h.good z), (s.port e).dist_zero]
      exact hC z hz _⟩
  still z hz := (h.still z hz).mono fun _ => congrArg _

end

/-- If an integrated family is representable by other listed families
on a finite partition, it's listed. -/
lemma Listed.parts {ι : Type} [Finite ι]
    {f : ι → Tilt p (Cp p) → u.system A} (h : ∀ i, Listed g V (f i))
    (good : ∀ z, u.sections.Good (x z))
    (agree : ∀ e, ∃ i, ∀ z, u.sections.rep (x z) e = u.sections.rep (f i z) e) :
    Listed g V x where
  good := good
  mem e := by
    obtain ⟨i,hi⟩ := agree e
    simpa only [hi] using (h i).mem e
  gaussian z e := by
    obtain ⟨i,hi⟩ := agree e
    rw [hi]
    exact (h i).gaussian z e
  bounded := by
    choose C hC using fun i => (h i).bounded
    obtain ⟨M,hM⟩ := (Set.finite_range C).bddAbove
    refine ⟨M, fun z hz e => ?_⟩
    obtain ⟨i,hi⟩ := agree e
    rw [hi]
    exact (hC i z hz e).trans (hM (Set.mem_range_self i))
  still z hz := by
    filter_upwards [eventually_all.mpr fun i => (h i).still z hz] with y hy
    have same e : u.sections.rep (x y) e = u.sections.rep (x z) e := by
      obtain ⟨i,hi⟩ := agree e
      rw [hi, hi, hy]
    simpa [same] using (u.sections.avg_dist_sq (x y) (x z)).integral_eq.symm

lemma Listed.rank_at (h : Listed g V x) (z e) : rk (u.sections.rep (x z) e) = 0 := by
  have a := integral_displacement 0 (u.sections.rep (x z) e)
  rw [h.gaussian, integral_id_gaussianReal, LMS.rk_zero, sub_zero] at a
  exact a.symm

lemma Listed.rank (h : Listed g V x) (z) : rk (x z) = 0 := by
  rw [← (u.sections.avg_rk (x z)).integral_eq]
  simp [h.rank_at]

variable {B : Base} {m : Marking B} {S : Study (Tilt p (Cp p))}

def root (m : Marking B) (S : Study (Tilt p (Cp p))) (V : Set (BLine (Tilt p (Cp p)))) :
    Roster (B.prime p) p :=
  fun e => m p e S V

lemma root_joint (h : m.JointAt p) (hV : S.Domain V) :
    Joint (root m S V) V :=
  ⟨hV.isOpen, fun e => h e hV⟩

variable {A : Row B.R.B} {y : Tilt p (Cp p) → (B.prime p).system A}

lemma root_listed (h : m.Registers S V y)
    (hs : ∀ z, pt z ∈ V → ∀ᶠ w in 𝓝 z, y w = y z) :
    Listed (root m S V) V y where
  good := h.good
  mem := h.mem
  gaussian z e := by rw [h.disp,h.norm_at]
  bounded := by
    obtain ⟨C,hC⟩ := h.bounded
    exact ⟨C, fun z hz e => by rw [h.norm_at]; exact hC z hz⟩
  still := hs

lemma root_ordinary (h : Listed (root m S V) V y) (hV : IsOpen V) :
    y ∈ m.ordinary p S V A :=
  ⟨h.tame hV,fun e => Or.inl (h.mem e)⟩

/-- Dummy indexing to apply the marking theorems even to a sector.
    Only the arithmetic, not any properties of the indexing data. -/
abbrev subbase (B : Base) (w : B.R.Place) : Base :=
  { B with place := fun _ _ => w }

lemma subjury [SystemGrouping B.R] {w : B.R.Place}
    (s : w.SectorOf (B.prime p)) (j : m.JointAt p) (k : m.SoundAt p) :
    ∃ n : Marking (subbase B w), n.JointAt p ∧ n.SoundAt p ∧
      ∀ S U, root n (p := p) S U = localize s (root m S U) := by
  let n : Marking (subbase B w) :=
    Function.update ⊥ p (fun e S U => localize s (root m S U) e)
  have r : n p = fun e S U => localize s (root m S U) e := Function.update_self ..
  refine ⟨n, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro e S U u
    rw [r]
    exact ((root_joint j u).sector s).2 e
  · intro e S U u
    rw [r]
    rintro _ _ ⟨z,hz,rfl⟩
    have t := k.tame _ u hz
    constructor
    · intro q hq
      simp only [← (s.port e).map_zero, disp]
      exact t.tail q hq
    · intro z hz
      simp only [disp]
      exact t.small z hz
  · intro e S U V u v sub
    rw [r]
    rintro _ _ ⟨z,hz,rfl⟩
    exact ⟨_,k.anti _ u v sub _ hz,rfl⟩
  · intro S U
    unfold root
    rw [r]
    rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TestParts
