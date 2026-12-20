module
public import OAI.NumberTheory.BSD.C06.Orient.Recovery
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Changes of coordinates for the quaternion realization

For splitting the cocycle it suffices to use one orthogonal group:
changes of coordinates on quaternion values of arrows E → M.

At a live copy take the four arrows X, I X, B X, (I B) X.
In its normalized coordinates these become 1, i, β, i β,
a basis where β itself is continuously determined by their Gram entries.
The change between live copies is characterized by cross pairings of their
basis arrows. Thus the change too is continuous, and natural on restricting
to sublists.

The three scores (X-pairing, B-pairing and phased B-pairing) are continuous
functions of β, β' and the change g. Indeed B' in the first coordinates equals
g(β') conj(g(1)), using the arrows B' X' and X'.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C06.Orient

open scoped Quaternion RealInnerProductSpace
open TraceActs

universe u

/-- Orthogonal group of quaternion space. -/
def Rot : Type := unitary (ℍ →L[ℝ] ℍ)

instance : MetricSpace Rot := inferInstanceAs (MetricSpace (unitary (ℍ →L[ℝ] ℍ)))
instance : Group Rot := inferInstanceAs (Group (unitary (ℍ →L[ℝ] ℍ)))

private lemma unitary_top (R : Type) [NormedRing R] [StarRing R] [CStarRing R] :
    IsTopologicalGroup (unitary R) :=
  inferInstance

instance : IsTopologicalGroup Rot := unitary_top (ℍ →L[ℝ] ℍ)

private lemma unitary_compact (R : Type) [NormedRing R] [StarRing R] [CStarRing R]
    [Nontrivial R] [ProperSpace R] : CompactSpace (unitary R) := by
  change CompactSpace (unitary R : Set R)
  rw [← isCompact_iff_compactSpace]
  refine (isCompact_sphere (0 : R) 1).of_isClosed_subset isClosed_unitary ?_
  intro x hx
  simpa using CStarRing.norm_of_mem_unitary hx

instance : CompactSpace Rot :=
  @unitary_compact (ℍ →L[ℝ] ℍ) _ _ _ _ (FiniteDimensional.proper ℝ (ℍ →L[ℝ] ℍ))

def Rot.act (g : Rot) : ℍ →L[ℝ] ℍ := g.1

@[fun_prop]
lemma Rot.continuous_act : Continuous Rot.act :=
  continuous_subtype_val

lemma Rot.one_act (q : ℍ) : Rot.act 1 q = q := rfl

lemma Rot.mul_act (g h : Rot) (q : ℍ) : (g * h).act q = g.act (h.act q) := rfl

private lemma Rot.ext {g h : Rot} (eq : ∀ q, g.act q = h.act q) : g = h :=
  Subtype.ext (ContinuousLinearMap.ext eq)

/-- The four normalization vectors. -/
def quad (b : ℍ) : Fin 4 → ℍ := ![1, qi, b, qi * b]

@[fun_prop]
lemma continuous_quad (p : Fin 4) : Continuous fun b => quad b p := by
  fin_cases p <;> simp [quad] <;> fun_prop

def Good (b : ℍ) : Prop := 0 < b.imJ ∧ b.imK = 0

private lemma quad_ind {b : ℍ} (hb : Good b) {P : ℍ → Prop}
    (base : ∀ p, P (quad b p))
    (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (r : ℝ) x, P x → P (r • x)) (x : ℍ) : P x := by
  let j := x.imJ / b.imJ
  let k := x.imK / b.imJ
  have h : x = (x.re - j * b.re + k * b.imI) • (1 : ℍ) +
      (x.imI - j * b.imI - k * b.re) • qi + j • b + k • (qi * b) := by
    ext <;> simp [qi, hb.2, j, k, hb.1.ne'] <;> ring
  rw [h]
  exact add _ _ (add _ _ (add _ _ (smul _ _ (base 0)) (smul _ _ (base 1)))
    (smul _ _ (base 2))) (smul _ _ (base 3))

private lemma quad_ext {b : ℍ} (hb : Good b) {x y : ℍ}
    (h : ∀ p, ⟪quad b p,x⟫ = ⟪quad b p,y⟫) : x = y := by
  refine ext_inner_left ℝ (quad_ind hb h ?_ ?_)
  · intros; simp [inner_add_left, *]
  · intros; simp [real_inner_smul_left, *]

/-- Table of pairings between two frames indexed by four points each. -/
abbrev Cross := Fin 4 → Fin 4 → ℝ

def qj : ℍ := ⟨0,0,1,0⟩

/-- Normalized β from self-Gram matrix. -/
def beta (m : Cross) : ℍ :=
  m 0 2 • (1 : ℍ) + m 1 2 • qi +
    Real.sqrt (m 2 2 - m 0 2 ^ 2 - m 1 2 ^ 2) • qj

@[fun_prop]
lemma continuous_beta : Continuous beta := by unfold beta; fun_prop

/-- The change from second to first has cross Gram description. -/
def IsShift (a b : ℍ) (m : Cross) (g : Rot) : Prop :=
  ∀ p q, ⟪quad a p, g.act (quad b q)⟫ = m p q

structure Admissible (a b : ℍ) (m : Cross) : Prop where
  left : Good a
  right : Good b
  exists_shift : ∃ g, IsShift a b m g

open Classical in
def shift (a b : ℍ) (m : Cross) : Rot :=
  if h : Admissible a b m then h.exists_shift.choose else 1

lemma Admissible.shift_eq {a b : ℍ} {m : Cross} (h : Admissible a b m) {g : Rot} :
    shift a b m = g ↔ IsShift a b m g := by
  rw [shift, dite_eq_left h]
  refine ⟨fun he => he ▸ h.exists_shift.choose_spec, fun hg => ?_⟩
  refine Rot.ext (quad_ind h.right ?_ ?_ ?_)
  · exact fun q => quad_ext h.left fun p =>
      (h.exists_shift.choose_spec p q).trans (hg p q).symm
  · intros; simp [*]
  · intros; simp [*]

lemma continuous_shift {Z : Type*} [TopologicalSpace Z]
    {a b : Z → ℍ} {m : Z → Cross} (ha : Continuous a) (hb : Continuous b)
    (hm : Continuous m) (ok : ∀ z, Admissible (a z) (b z) (m z)) :
    Continuous fun z => shift (a z) (b z) (m z) := by
  let G := {p : Z × Rot | IsShift (a p.1) (b p.1) (m p.1) p.2}
  have hG : IsClosed G := by
    simp only [G, IsShift, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (by fun_prop) (by fun_prop)
  rw [continuous_iff_isClosed]
  intro s hs
  have h := isClosedMap_fst_of_compactSpace _ (hG.inter (hs.preimage continuous_snd))
  convert h using 1
  ext z
  constructor
  · intro hz
    exact ⟨(z,_), ⟨(ok z).shift_eq.mp rfl, hz⟩, rfl⟩
  · rintro ⟨⟨z,g⟩, ⟨hg,hs⟩, rfl⟩
    obtain rfl := (ok z).shift_eq.mpr hg
    exact hs

/-- Scores in live quaternion coordinates. -/
def moved (b : ℍ) (g : Rot) : ℍ := g.act b * star (g.act 1)

def scoreX (g : Rot) : ℝ := ⟪1, g.act 1⟫

def scoreB (a b : ℍ) (g : Rot) : ℝ := ⟪a, moved b g⟫

def scoreP (a b : ℍ) (g : Rot) : ℝ := ⟪qi * a * star qi, moved b g⟫

variable {Tag : Type} (T : TraceActs.{u} Tag) (E M : Tag)

/-- Three distinguished arrows. -/
structure Probe where
  X : T.Arr E M
  B : T.Arr M M
  I : T.Arr M M

namespace Probe

variable {T E M}

def basis (s : Probe T E M) : Fin 4 → T.Arr E M :=
  ![s.X, T.comp s.I s.X, T.comp s.B s.X, T.comp (T.comp s.I s.B) s.X]

def gram (s t : Probe T E M) : Cross :=
  fun p q => T.ip (s.basis p) (t.basis q)

def β (s : Probe T E M) : ℍ := beta (s.gram s)

def rot (s t : Probe T E M) : Rot := shift s.β t.β (s.gram t)

structure Valid (s : Probe T E M) : Prop where
  live : T.Live s.X s.B s.I
  realizes : ∃ r : T.Rep, r.Normal s.X s.B s.I

lemma valid (hne : E ≠ M) (hall : ∀ i, i = E ∨ i = M)
    {s : Probe T E M} (h : T.Live s.X s.B s.I) : Valid s :=
  ⟨h, recovery Tag T E M hne hall s.X s.B s.I h⟩

private lemma beta_of_quad {b : ℍ} (hb : Good b) {m : Cross}
    (hm : ∀ p q, m p q = ⟪quad b p, quad b q⟫) :
    beta m = b := by
  have h₀ : m 0 2 = b.re := by simp [hm, quad, Quaternion.inner_def]
  have h₁ : m 1 2 = b.imI := by simp [hm, quad, Quaternion.inner_def, qi]
  have h₂ : m 2 2 - b.re^2 - b.imI^2 = b.imJ^2 := by
    rw [hm, Quaternion.inner_def, Quaternion.re_mul]
    simp [quad, hb.2]
    ring
  rw [beta, h₀, h₁, h₂, Real.sqrt_sq hb.1.le]
  ext <;> simp [qi, qj, hb.2]

variable {s t u : Probe T E M}

private lemma basis_raw (s : Probe T E M) {r : T.Rep} (h : r.Normal s.X s.B s.I) (p : Fin 4) :
    r.val (s.basis p) = quad (r.val s.B) p := by
  fin_cases p <;> simp [basis, quad, r.map_comp, h.valX, h.valI]

private lemma bEq (s : Probe T E M) {r : T.Rep} (h : r.Normal s.X s.B s.I) :
    r.val s.B = s.β := by
  symm
  exact beta_of_quad ⟨h.pos, h.zero⟩ fun p q => by
    rw [← s.basis_raw h, ← s.basis_raw h, r.inner_val]; rfl

private lemma any_basis (s : Probe T E M) (hall : ∀ i, i = E ∨ i = M) (i j : Tag) (p : Fin 4) :
    ∃ a : T.Arr i j, ∀ {r : T.Rep}, r.Normal s.X s.B s.I → r.val a = quad s.β p := by
  have unit (i j : Tag) : ∃ a : T.Arr i j, ∀ {r : T.Rep}, r.Normal s.X s.B s.I → r.val a = 1 := by
    rcases hall i with hi|hi <;> rcases hall j with hj|hj <;> rw [hi,hj]
    · exact ⟨T.one _, fun {r} _ => r.map_one _⟩
    · exact ⟨s.X, fun h => h.valX⟩
    · exact ⟨T.rev s.X, fun {r} h => by rw [r.map_rev, h.valX, star_one]⟩
    · exact ⟨T.one _, fun {r} _ => r.map_one _⟩
  obtain ⟨l,hl⟩ := unit M j
  obtain ⟨k,hk⟩ := unit i E
  exact ⟨T.comp l (T.comp (s.basis p) k), fun {r} h => by
    rw [r.map_comp, r.map_comp, hl h, hk h, s.basis_raw h, s.bEq h, one_mul, mul_one]⟩

namespace Valid

private def rep (h : Valid s) := h.realizes.choose

private lemma normal (h : Valid s) : h.rep.Normal s.X s.B s.I :=
  h.realizes.choose_spec

private lemma valB (h : Valid s) : h.rep.val s.B = s.β := by
  exact s.bEq h.normal

lemma good (h : Valid s) : Good s.β := h.valB ▸ ⟨h.normal.pos, h.normal.zero⟩

private lemma val_basis (h : Valid s) (p : Fin 4) :
    h.rep.val (s.basis p) = quad s.β p := by rw [s.basis_raw h.normal, h.valB]

private lemma span_ind (h : Valid s) {P : ℍ → Prop}
    (base : ∀ a : T.Arr E M, P (h.rep.val a))
    (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (r : ℝ) x, P x → P (r • x)) (x : ℍ) : P x :=
  quad_ind h.good (fun p => h.val_basis p ▸ base _) add smul x

private lemma span_ext (h : Valid s) {x y : ℍ}
    (eq : ∀ a : T.Arr E M, ⟪h.rep.val a,x⟫ = ⟪h.rep.val a,y⟫) : x = y :=
  quad_ext h.good fun p => by rw [← h.val_basis]; exact eq _

private lemma exists_rot (h : Valid s) (k : Valid t) :
    ∃ g : Rot, ∀ a : T.Arr E M, g.act (k.rep.val a) = h.rep.val a := by
  have aux : ∀ x : ℍ, ∃ y : ℍ, ∀ a : T.Arr E M,
      ⟪h.rep.val a, y⟫ = ⟪k.rep.val a, x⟫ := by
    refine k.span_ind (fun a => ⟨h.rep.val a, by simp [Rep.inner_val]⟩) ?_ ?_
    · rintro _ _ ⟨x, hx⟩ ⟨y, hy⟩
      exact ⟨x+y, by simp [inner_add_right, hx, hy]⟩
    · rintro r _ ⟨x, hx⟩
      exact ⟨r • x, by simp [real_inner_smul_right, hx]⟩
  choose f hf using aux
  let L : ℍ →ₗ[ℝ] ℍ :=
    { toFun := f
      map_add' := fun _ _ => h.span_ext (by simp [inner_add_right, hf])
      map_smul' := fun _ _ => h.span_ext (by simp [real_inner_smul_right, hf]) }
  have map (a : T.Arr E M) : L (k.rep.val a) = h.rep.val a :=
    h.span_ext (by simp [L, hf, Rep.inner_val])
  have inner (x y : ℍ) : ⟪L x, L y⟫ = ⟪x,y⟫ := by
    revert x
    refine k.span_ind (fun a => ?_) ?_ ?_
    · rw [map]
      exact hf _ _
    · intros; simp [inner_add_left, *]
    · intros; simp [real_inner_smul_left, *]
  let l := L.isometryOfInner inner
  let e := LinearIsometryEquiv.ofSurjective l
    (LinearMap.injective_iff_surjective.mp (show Function.Injective L from l.injective))
  exact ⟨Unitary.linearIsometryEquiv.symm e, map⟩

private lemma isShift (h : Valid s) (k : Valid t) {g : Rot}
    (hg : ∀ a : T.Arr E M, g.act (k.rep.val a) = h.rep.val a) :
    IsShift s.β t.β (s.gram t) g := by
  intro p q
  rw [← h.val_basis, ← k.val_basis, hg, h.rep.inner_val]
  rfl

lemma admissible (h : Valid s) (k : Valid t) : Admissible s.β t.β (s.gram t) := by
  obtain ⟨g, hg⟩ := h.exists_rot k
  exact ⟨h.good, k.good, g, h.isShift k hg⟩

private lemma rot_act (h : Valid s) (k : Valid t) (a : T.Arr E M) :
    (s.rot t).act (k.rep.val a) = h.rep.val a := by
  obtain ⟨g,hg⟩ := h.exists_rot k
  rw [rot, (h.admissible k).shift_eq.mpr (h.isShift k hg), hg]

lemma triangle (h : Valid s) (k : Valid t) (l : Valid u) :
    s.rot t * t.rot u = s.rot u :=
  ((h.admissible l).shift_eq.mpr (h.isShift l fun _ => by
    rw [Rot.mul_act, k.rot_act l, h.rot_act k])).symm

lemma rot_self (h : Valid s) : s.rot s = 1 :=
  (h.admissible h).shift_eq.mpr (h.isShift h fun _ => rfl)

private lemma imageX (h : Valid s) (k : Valid t) :
    h.rep.val t.X = (s.rot t).act 1 := by rw [← h.rot_act k, k.normal.valX]

private lemma imageB (h : Valid s) (k : Valid t) :
    h.rep.val t.B = moved t.β (s.rot t) := by
  have e := h.rot_act k (T.comp t.B t.X)
  rw [k.rep.map_comp, k.valB, k.normal.valX, mul_one, h.rep.map_comp] at e
  rw [moved, e, ← h.imageX k, mul_assoc, Quaternion.self_mul_star,
    ← Quaternion.inner_self, h.rep.inner_val, k.live.ipX]
  simp

lemma ipX (h : Valid s) (k : Valid t) :
    T.ip s.X t.X = scoreX (s.rot t) := by
  rw [← h.rep.inner_val, h.normal.valX, h.imageX k, scoreX]

lemma ipB (h : Valid s) (k : Valid t) :
    T.ip s.B t.B = scoreB s.β t.β (s.rot t) := by
  rw [← h.rep.inner_val, h.valB, h.imageB k, scoreB]

lemma ipP (h : Valid s) (k : Valid t) :
    T.ip (T.comp (T.comp s.I s.B) (T.rev s.I)) t.B = scoreP s.β t.β (s.rot t) := by
  rw [← h.rep.inner_val, h.rep.map_comp, h.rep.map_comp, h.rep.map_rev, h.normal.valI,
    h.valB, h.imageB k, scoreP]

end Valid

end Probe

open Filter Topology

lemma score_nhds (b : ℍ) (hb : scoreB b b 1 = 1) (r : ℝ) (hp : scoreP b b 1 < r)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ U ∈ 𝓝 b, ∃ V ∈ 𝓝 (1 : Rot),
      ∀ a ∈ U, ∀ b ∈ U, ∀ g ∈ V, 1 - ε ≤ scoreX g ∧
        1 - ε ≤ scoreB a b g ∧ scoreP a b g ≤ r := by
  let X (p : ℍ × ℍ × Rot) := scoreX p.2.2
  let B (p : ℍ × ℍ × Rot) := scoreB p.1 p.2.1 p.2.2
  let P (p : ℍ × ℍ × Rot) := scoreP p.1 p.2.1 p.2.2
  have hX : Continuous X := by unfold X scoreX; fun_prop
  have hB : Continuous B := by unfold B scoreB moved; fun_prop
  have hP : Continuous P := by unfold P scoreP moved; fun_prop
  have x1 : scoreX 1 = 1 := by simp [scoreX, Rot.one_act]
  have hXlt : 1-ε < X (b,b,1) := by change 1-ε < scoreX 1; rw [x1]; linarith only [hε]
  have hBlt : 1-ε < B (b,b,1) := by change 1-ε < scoreB b b 1; rw [hb]; linarith only [hε]
  have hPlt : P (b,b,1) < r := hp
  have ev : ∀ᶠ p in 𝓝 (b, b, (1 : Rot)),
      1-ε ≤ X p ∧ 1-ε ≤ B p ∧ P p ≤ r :=
    (hX.continuousAt.eventually (le_mem_nhds hXlt)).and
      ((hB.continuousAt.eventually (le_mem_nhds hBlt)).and
        (hP.continuousAt.eventually (ge_mem_nhds hPlt)))
  rw [nhds_prod_eq, nhds_prod_eq, Filter.eventually_iff, mem_prod_iff] at ev
  obtain ⟨U, hU, _, h, hsub⟩ := ev
  obtain ⟨U', hU', V, hV, hsub'⟩ := mem_prod_iff.mp h
  exact ⟨_, inter_mem hU hU', V, hV, fun a ha c hc g hg =>
    @hsub (a,c,g) ⟨ha.1, hsub' ⟨hc.2,hg⟩⟩⟩

end OAI.NumberTheory.BSD.C06.Orient

namespace OAI.NumberTheory.BSD.C06.TraceActs.Rep.Normal

open scoped Quaternion RealInnerProductSpace
open BSD.C06.Orient

variable {Tag : Type} {T : TraceActs Tag} {E M : Tag}
variable {X : T.Arr E M} {B I : T.Arr M M} {r : T.Rep}

lemma detect (h : r.Normal X B I) (hall : ∀ i, i = E ∨ i = M)
    {i j : Tag} {x y : ℍ} (eq : ∀ a : T.Arr i j, ⟪r.val a,x⟫ = ⟪r.val a,y⟫) : x = y := by
  let s : Probe T E M := ⟨X,B,I⟩
  have g : Good s.β := by rw [← s.bEq h]; exact ⟨h.pos,h.zero⟩
  refine quad_ext g fun p => ?_
  obtain ⟨a,ha⟩ := s.any_basis hall i j p
  rw [← ha h, eq]

lemma unique (h : r.Normal X B I) {r' : T.Rep} (h' : r'.Normal X B I)
    (hall : ∀ i, i = E ∨ i = M) {i j : Tag} (a : T.Arr i j) :
    r.val a = r'.val a := by
  let s : Probe T E M := ⟨X,B,I⟩
  have g : Good s.β := by rw [← s.bEq h]; exact ⟨h.pos,h.zero⟩
  refine quad_ext g fun p => ?_
  obtain ⟨b,hb⟩ := s.any_basis hall i j p
  rw [← hb h, r.inner_val, hb h, ← hb h', r'.inner_val]

end OAI.NumberTheory.BSD.C06.TraceActs.Rep.Normal
