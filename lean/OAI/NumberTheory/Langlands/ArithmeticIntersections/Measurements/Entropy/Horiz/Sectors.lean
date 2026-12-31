module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Sectors
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Horiz.Arithmetic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts.Regular

/-!
# Uniform requirements for lanes

Companion result.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Horiz

open Filter _root_.NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L]

/-- The gaps tend uniformly to zero on A. -/
def UniformFree {p} (A : Set (V.B.sample p)) (s t : Raster V L) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ σ in through, ∀ i : V.cross.sample p, i.2.1 ∈ A →
    (t σ p i).val ≤ (s σ p i).val.shift ε

variable {s t : Raster V L}

lemma uniformFree (h : ∀ w : View V, w.Free s t) {p} (A : Set (V.B.sample p)) :
    UniformFree A s t := by
  intro ε he
  filter_upwards [View.uniform_gap p (fun _ => h _) ε he] with _ k i _
  simpa only [zero_add] using k i

lemma UniformFree.free (w : View V) {A} (k : UniformFree (p := w.p) A s t)
    (h : ∀ᶠ σ in through, (w.i σ).2.1 ∈ A) :
    w.Free s t := by
  refine ⟨le_rfl, ENNReal.le_of_forall_pos_le_add fun ε he _ => ?_⟩
  rw [ENNReal.ofReal_zero, zero_add, ← ENNReal.ofReal_coe_nnreal]
  refine le_of_tendsto (w.tends_gap ..) ?_
  filter_upwards [h,k ε he] with _ i g
  exact Probe.gap_le_ofReal (g _ i)

variable [Nonempty L]


structure Sector (r : Leaf) (s : Raster V L) (y : L → 𝓞 r.P.F)
    {p} (A : Set (V.B.sample p)) : Prop where
  type : ∀ d (z : ℝ), 0 ≤ z →
    UniformFree A s (Desk.dot (V.ap.site (z • (r.C.edge d).vec r.o)) (info y))
  tag : ∀ v, r.a ≤ v → 0 < v → ∀ d, UniformFree A s
    (still (chisel r.P r.m (Set.rangeFactorization y) Subtype.val (tile r.o v r.b d) 0))

variable [SaveAPI]

lemma writes_iff {r : Leaf} {y}
    (regions : ∀ p, Set (Set (V.B.sample p)))
    (cover : ∀ w : View V, ∃ A ∈ regions w.p, ∀ᶠ σ in through, (w.i σ).2.1 ∈ A) :
    r.Writes s y ↔ r.P.Box y r.N ∧ ∀ p A, A ∈ regions p → Sector r s y A := by
  constructor
  · exact fun h => ⟨h.box, fun _ _ _ =>
      ⟨fun d z hz => uniformFree (fun w => h.typed w d z hz) _,
       fun _ ha hp d => uniformFree (fun w => (h.tag w).build ha hp d) _⟩⟩
  · rintro ⟨box,k⟩
    have ty (w : View V) : w.Typed s r.o r.C (info y) := by
      obtain ⟨A,hA,c⟩ := cover w
      exact fun d z hz => ((k _ _ hA).type d z hz).free w c
    refine ⟨box,ty,fun w => View.tag_build (ty w).home ?_⟩
    obtain ⟨A,hA,c⟩ := cover w
    exact fun v ha hp d => ((k _ _ hA).tag v ha hp d).free w c


lemma writes_uniform_iff {r : Leaf} {y} :
    r.Writes s y ↔ r.P.Box y r.N ∧ ∀ p, Sector r s y (p := p) Set.univ := by
  simp [writes_iff (fun _ => {Set.univ}) (fun _ => ⟨_,rfl,.of_forall fun _ => trivial⟩)]

open PF Arith _root_.MeasureTheory
open scoped PrimeCentral

variable
  {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
  {N : Type} [Nontrivial N] {X : Roster B N}
  {S : Station X} {M : PF.Market S.samples} [M.Law] {a : Apt N}
  {tripod : Nonempty (Fin 3 ↪ N)}
  {fields : Set GField} {u : Raster (venue S M a tripod fields) L}

def fiberLaw {p} {A : Type} (f : X.world p → A) :=
  {s | IsClopen s ∧ 0 < (X.world p).law s ∧ ∃ x, s = {i | f i = x}}


theorem writes_sector_iff {r : Leaf} {y} {A : Nat.Primes → Type}
    (f : ∀ p, X.world p → A p) (lc : ∀ p, IsLocallyConstant (f p)) :
    r.Writes u y ↔ r.P.Box y r.N ∧ ∀ p D, D ∈ fiberLaw (f p) → Sector r u y D := by
  apply writes_iff
  intro w
  let U : Ultrafilter (X.world w.p) := Scale.lex.map fun σ => (w.i σ).2.1
  have g := (lc _).isClopen_fiber (f _ U.lim)
  exact ⟨_, ⟨g, g.isOpen.measure_pos _ ⟨_,rfl⟩, _, rfl⟩,
    U.le_nhds_lim (g.isOpen.mem_nhds rfl)⟩

omit [SaveAPI] in
theorem index_lc [B.Regular] [B.R.Grouping] [B.R.GroupingEval] (F : GField) (p) :
    IsLocallyConstant (fun i : X.world p => index F (venue S M a tripod fields) p i) := by
  let f : X.world p → _ := index F (venue S M a tripod fields) p
  rw [IsLocallyConstant.iff_eventually_eq]
  intro i
  have : Finite (F →+* QpBar p) :=
    Finite.of_injective RingHom.toRatAlgHom (fun _ _ h => congrArg AlgHom.toRingHom h)
  have k : ∀ᶠ j in 𝓝 i, ∀ g, f j = g → f i = g := by
    rw [eventually_all]
    intro g
    by_cases e : f i = g
    · exact .of_forall fun _ _ => e
    obtain ⟨x,hx⟩ : ∃ x, f i x ≠ g x := by
      by_contra! h; exact e (RingHom.ext h)
    filter_upwards [Charts.locally_constant S (F.emb x) i] with j eq hj
    exact (hx (eq.symm.trans (DFunLike.congr_fun hj x))).elim
  exact k.mono fun _ e => (e _ rfl).symm

end Horiz
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

