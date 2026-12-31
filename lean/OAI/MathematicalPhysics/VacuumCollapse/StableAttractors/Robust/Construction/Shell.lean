module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Construction.Uniform
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Seed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCK
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinderDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomains
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionCoeff

/-!
# Extending robust contrasts

Domain estimates often go through the ambient (spatial torus) problem;
cf. V L2, L7.1. We extend *pairs* of equations on a periodic spacetime
domain D, preserving regularity, periodicity and the structure of
singular perturbations. Main result: `jacket`.

Setup:

* L is a fixed reference. a, the perturbed equation, has polynomial
  bounds on D through a given derivative order.
* `Contrast` on D compares equations, asking for power-small difference
  of coefficients (including one derivative on the principal part),
  allowing the spine loss on derivative and lower-order terms; see
  `Singular.lean` for precise monad hypotheses. Additionally in monads
  at boundary points we want *no* spine loss (`Quiet`).
* The comparison can ignore potential. We encode the choice by a
  `Mask`. E.g., `(Mask.wave ι).useOn a L` is definitionally
  `replacePot a L`: use perturbed coefficients but take potential from
  reference. In this case we only ask for contrast after this replacement.
* Seeking extensions B of L and A of a. B is fixed, A polynomially
  bounded; globally, masked A has contrast with B. Quiet comparison
  outside D in the cube.

Roadmap:

* Main extension tool: CK extension + spatial periodization (`send`).
  Preserve regularity, time-periodicity and homogeneous linear relations
  on values (use for symmetry). Cost in terms of radius/aperture ρ.
* For B, extend L and smoothly clamp (`Article.extend`).
* For A, extend a − B with ρ inverse-logarithmic, then add B. As ρ
  shrinks, exterior readings stay in boundary monads (on a slightly
  oversized cube, at limited points); losses are smaller than any
  power growth. This gives the quiet exterior comparison:
  `Mask.quiet` to express quiet by word-derivative estimates;
  `send_pw` to transfer them by extension, `soft_send` accounting for
  masking; `quiet_all` for unlimited times by periodicity.
* Thus get contrast on that cube (`contrast_extend`, keeping spine
  estimates on D itself), hence globally by spatial periodicity
  (`contrast_tiled`). With symmetry this gives a good wave principal
  part everywhere, using `global_safe`. `send_mod` for polynomial bounds.

Applications:

* Static cylinders (`Extend.lean`): use `Mask.all`.
* `Aug.Stage`: use `Mask.wave`; see `seed_jacket`. `Contour.lean`
  extracts an envelope; `Bloom.lean` uses this construction and
  *additionally* extends nearby perturbations from stage slabs using
  `frame_stage` (uniform cones), `send_tiny` (preserves negligibility)
  and `Sending.plate` (periodize the difference over a background).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Construction

set_option autoImplicit false

@[expose] public section
noncomputable section

open Extensions
open scoped Dominance

open Wave Torus Aug Set _root_.Filter Topology
open scoped Accelerate Real

variable {K : Scale} {k : ℕ}

/-- Cone condition and space for periodizing inside the cube. -/
structure Frame (D : Set (X 4)) (r : ℝ) : Prop where
  closed : IsClosed D
  ck : CKCones D univ r r
  small : ∀ x ∈ D, ‖x.tail‖ + 3 * r ≤ π

/-! ## The extension operator -/

/-- Oversized open spatial cube; covers by period translates. -/
def cloud (r : ℝ) := {x : X 4 | ‖x.tail‖ < π + r}

def hop (n : Z 3) : X 4 := X.cons 0 (step n)

theorem hop_tail (x : X 4) (n : Z 3) :
    (x + hop n).tail = x.tail + step n := by
  change x.tail + (X.cons _ _).tail = _
  rw [X.tail_cons]

theorem hop_time (x : X 4) (n : Z 3) : (x + hop n) 0 = x 0 := add_zero _

theorem cloud_open (r : ℝ) : IsOpen (cloud r) :=
  isOpen_lt X.continuous_tail.norm continuous_const

theorem reach {r : ℝ} (hr : 0 < r) (x : X 4) :
    ∃ n, x + hop n ∈ cloud r := by
  obtain ⟨n, hn⟩ := (existsUnique_cube x.tail).exists
  exact ⟨n, lt_of_le_of_lt (by rw [hop_tail]; exact norm_le_of_mem_cube hn) (lt_add_of_pos_right _ hr)⟩

theorem tiled {T : Type} (f : X 4 → T) :
    (∀ t, Per (slice f t)) ↔ (∀ n, Function.Periodic f (hop n)) := by
  constructor
  · intro h n x
    rw [← X.cons_tail x, hop, ← X.cons_add, add_zero]
    exact h _ _ _
  intro h t x n
  have hp := h n (X.cons t x)
  rw [hop, ← X.cons_add, add_zero] at hp
  exact hp

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : X 4 → E} {z : X 4}

theorem tiled_reg {r : ℝ} (hr : 0 < r) (hp : ∀ t, Per (slice f t))
    (hf : COn k f (cloud r)) :
    COn k f univ := by
  intro x _
  obtain ⟨n, hn⟩ := reach hr x
  have hh : CAt k (fun y => f (y + hop n)) x :=
    (hf _ hn).comp x (f := fun y => y + hop n) (contDiffAt_id.add contDiffAt_const)
  rwa [funext ((tiled f).mp hp n)] at hh

variable [CompleteSpace E]

/-- CK extension periodized in space. -/
def send (D : Set (X 4)) (ρ : ℝ) (f : X 4 → E) (x : X 4) : E :=
  ∑' n, ckExtend D univ ρ ρ f (x + hop n)

theorem send_tiled (D : Set (X 4)) (ρ : ℝ) (f : X 4 → E) :
    ∀ t, Per (slice (send D ρ f) t) := by
  refine (tiled _).mpr fun n x => ?_
  rw [send, send]
  conv_rhs => rw [← (Equiv.addLeft n).tsum_eq]
  apply tsum_congr
  intro m
  rw [Equiv.coe_addLeft, hop, hop, hop, step_add, add_assoc, ← X.cons_add, add_zero]

/-- Margin parameter r and possibly smaller extension radius ρ. -/
structure Sending (D : Set (X 4)) (r ρ : ℝ) extends Frame D r where
  scale : ρ ∈ Ioc 0 r

namespace Sending

variable {D : Set (X 4)} {r ρ : ℝ} (h : Sending D r ρ)
include h

lemma cones : CKCones D univ ρ ρ :=
  h.ck.mono Subset.rfl h.scale h.scale

lemma positive : 0 < r := h.ck.rpos

lemma in_cloud : D ⊆ cloud r := by
  intro x hx
  show _ < π + r
  linarith only [h.small _ hx, h.positive]

lemma send_cloud (f : X 4 → E) :
    EqOn (send D ρ f) (ckExtend D univ ρ ρ f) (cloud r) := by
  intro x hx
  rw [send, tsum_eq_single 0]
  · rw [hop, step_zero]
    simp
  intro n hn
  apply h.cones.ckExtend_vanish
  intro y hy
  rw [dist_comm, dist_eq_norm]
  apply lt_of_lt_of_le _ (X.norm_tail_le _)
  change ρ < ‖(x + hop n).tail - y.tail‖
  rw [hop_tail]
  have ht := norm_le_insert' (step n) (x.tail + step n - y.tail)
  rw [sub_sub_eq_add_sub, add_comm _ y.tail, add_sub_add_right_eq_sub] at ht
  change ‖x.tail‖ < _ at hx
  linarith only [norm_step_ge hn, ht, norm_sub_le y.tail x.tail, h.small _ hy,
    hx, h.positive, h.scale.2]

lemma send_eq (f : X 4 → E) : EqOn (send D ρ f) f D :=
  fun _ hx => (h.send_cloud f (h.in_cloud hx)).trans (h.cones.ckExtend_eqOn f (subset_closure hx))

lemma periodic (hp : Function.Periodic (fun x => x ∈ D) z)
    (hf : Function.Periodic f z) :
    Function.Periodic (send D ρ f) z := by
  intro x
  rw [send, send]
  refine tsum_congr fun n => ?_
  rw [add_right_comm, h.cones.ckExtend_period (fun y => (hp y).to_iff), funext hf]

omit h in
lemma reads (x : X 4) : ckReads D univ ρ x ⊆ D := fun _ hy => interior_subset hy.1

lemma germ {x : X 4} (hx : x ∈ cloud r) (f : X 4 → E) :
    send D ρ f =ᶠ[𝓝 x] ckExtend D univ ρ ρ f :=
  (h.send_cloud f).eventuallyEq_of_mem ((cloud_open _).mem_nhds hx)

omit [CompleteSpace E] in
lemma ckAt (hf : COn k f D) {x} (hx : x ∈ closure D) : CKAt k f D x :=
  (hf x (h.closed.closure_eq ▸ hx)).ckAt _

lemma reg (hf : COn k f D) : COn k (send D ρ f) univ := by
  apply tiled_reg h.positive (send_tiled D ρ f)
  intro x hx
  exact (h.cones.ckExtend_cAt (h.ckAt hf) (hf.continuousOn.mono (reads x))).congr
    (h.germ hx f)

lemma map {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (hf : ContinuousOn f D) (L : E →L[ℝ] G) :
    send D ρ (L ∘ f) = L ∘ send D ρ f := by
  funext x
  obtain ⟨n, hn⟩ := reach h.positive x
  rw [Function.comp_apply, ← (tiled _).mp (send_tiled _ _ _) n x,
    ← (tiled _).mp (send_tiled D ρ f) n x, h.send_cloud _ hn, h.send_cloud _ hn]
  exact h.cones.ckExtend_clm (hf.mono (reads _)) L

lemma zero (hf : EqOn f 0 D) : send D ρ f = 0 := by
  have hall (x) : ckExtend D univ ρ ρ f x = 0 := by
    by_cases hx : x ∈ closure D
    · exact (h.cones.ckExtend_eqOn f hx).trans (hf (h.closed.closure_eq ▸ hx))
    rw [h.cones.ckExtend_congr hx (hf.mono (reads _)), h.cones.ckExtend_zero, Pi.zero_apply]
  funext x
  simp [send, hall]

lemma cost (hf : COn k f D) {x} (hx : x ∈ cloud r)
    {B} (hb : Ticket k f (ckReads D univ ρ x) B)
    (w : List (Fin 4)) (hw : w.length ≤ k) :
    ‖pds w (send D ρ f) x‖ ≤ ckC 4 k * ρ⁻¹ ^ (k + 4) * B * ρ⁻¹ ^ w.length := by
  rw [pds_congr w (h.germ hx f)]
  have hi : 1 ≤ ρ⁻¹ := (one_le_inv₀ h.scale.1).mpr h.cones.rle
  refine h.cones.ckExtend_bound (h.ckAt hf) (fun y hy => hf y (reads _ hy)) le_rfl hb.1
    (fun w hw y hy => (hb.2 y hy w hw).trans
      (le_mul_of_one_le_right hb.1 (one_le_pow₀ hi))) w hw

lemma cost_all (hf : COn k f D) {B} (hb : Ticket k f D B)
    (x) (w : List (Fin 4)) (hw : w.length ≤ k) :
    ‖pds w (send D ρ f) x‖ ≤ ckC 4 k * ρ⁻¹ ^ (k + 4) * B * ρ⁻¹ ^ w.length := by
  obtain ⟨n, hn⟩ := reach h.positive x
  rw [← ((tiled _).mp (send_tiled D ρ f) n).pds w x]
  exact h.cost hf hn ⟨hb.1, fun y hy => hb.2 y (reads _ hy)⟩ w hw

end Sending

variable {U : ℋ (Set (X 4))} {r ρ : ℋ ℝ} {g : ℋ (X 4 → E)}

lemma send_mod (h : Ev (Sending U r ρ)) (hr : K.Modt ρ⁻¹) (hg : Ev (COn k g U))
    (hm : ∀ x : ℋ (X 4), Ev (x ∈ U) → CMod K k g x)
    (x : ℋ (X 4)) :
    CMod K k (send U ρ g) x := by
  obtain ⟨B, hb, ht⟩ := ticket_modt fun y hy => (hm y hy).bound
  refine ⟨?_, fun w hw => ?_⟩
  · evt [h, hg]
    exact h.reg hg _ trivial
  have hc : Ev (‖pds w (send U ρ g) x‖ ≤ ckC 4 k * ρ⁻¹ ^ (k + 4) * B * ρ⁻¹ ^ w.length) := by
    evt [h, hg, ht]
    exact h.cost_all hg ht _ w hw
  dominance only [hc, hb, hr]

lemma send_tiny (h : Ev (Sending U r ρ)) (hr : K.Modt ρ⁻¹) (hg : Ev (COn k g U))
    (hm : ∀ x : ℋ (X 4), Ev (x ∈ U) → ∀ w : List (Fin 4), w.length ≤ k → K.Negl (pds w g x))
    (x : ℋ (X 4)) (w : List (Fin 4)) (hw : w.length ≤ k) :
    K.Negl (pds w (send U ρ g) x) := by
  obtain ⟨B, hb, ht⟩ := ticket_negl hm
  have hc : Ev (‖pds w (send U ρ g) x‖ ≤ ckC 4 k * ρ⁻¹ ^ (k + 4) * B * ρ⁻¹ ^ w.length) := by
    evt [h, hg, ht]
    exact h.cost_all hg ht _ w hw
  dominance only [hc, hb, hr]

/-- Exterior estimate. Assume power gain near the boundary only;
with slowly shrinking ρ still get power gain outside the domain in the
oversized cube (at limited points). -/
lemma send_pw {D : Set (X 4)} (h : Ev (Sending D r ρ)) (hr : K.Bd 0 ρ⁻¹) (hρ : Cv ρ 0)
    (hg : Ev (COn k g D))
    (hb : ∀ p ∈ frontier D, ∀ y : ℋ (X 4), Ev (y ∈ D) → Cv y p →
      ∀ w : List (Fin 4), w.length ≤ k → Pw K (pds w g y))
    {p : X 4} {x : ℋ (X 4)} (hc : Cv x p) (hx : Ev (x ∈ cloud r \ D))
    (w : List (Fin 4)) (hw : w.length ≤ k) :
    Pw K (pds w (send D ρ g) x) := by
  have hb' (y : ℋ (X 4)) (hy : Ev (y ∈ ckReads D univ ρ x)) :
      ∀ w : List (Fin 4), w.length ≤ k → Pw K (pds w g y) := by
    have hy' := hy.mono fun hy => Sending.reads _ hy
    have hd : Cv (dist y x) 0 :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' cv_const hρ (Ev.all dist_nonneg)
        (hy.mono fun hy => hy.2.1)
    have hc' : Cv y p := (tendsto_iff_of_dist hd).mpr hc
    refine hb p ⟨?_, ?_⟩ y hy' hc'
    · exact hc'.mem_closed isClosed_closure (hy'.mono fun hy => subset_closure hy)
    · exact hc.mem_closed isOpen_interior.isClosed_compl
        (hx.mono fun hx ht => hx.2 (interior_subset ht))
  obtain ⟨B, hb, ht⟩ := ticket_pw hb'
  have hi : Ev (‖pds w (send D ρ g) x‖ ≤ ckC 4 k * ρ⁻¹ ^ (k + 4) * B * ρ⁻¹ ^ w.length) := by
    evt [h, hg, ht, hx]
    exact h.cost hg hx.1 ht w hw
  dominance only [hi, hb, hr]

end

/-! ## Symmetry -/

variable {ι : Type} [Fintype ι]
variable {r ρ : ℝ} {D : Set (X 4)}

lemma Sym.sub {p q : WP} (hp : Sym p) (hq : Sym q) : Sym (p - q) :=
  fun i j => congrArg₂ (· - ·) (hp i j) (hq i j)

lemma Sym.add {p q : WP} (hp : Sym p) (hq : Sym q) : Sym (p + q) :=
  fun i j => congrArg₂ (· + ·) (hp i j) (hq i j)

theorem Sending.symm (h : Sending D r ρ) {f : LinearEq ι}
    (hf : ContinuousOn f D) (hs : ∀ x ∈ D, Sym (f x).p)
    (x : X 4) :
    Sym (send D ρ f x).p := by
  intro i j
  let L : Fin 3 → Fin 3 → Coeff ι →L[ℝ] ℝ := fun i j => LinearMap.toContinuousLinearMap
    { toFun := fun p => p.p.c i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let J := L i j - L j i
  apply sub_eq_zero.mp
  change (J ∘ send D ρ f) x = 0
  rw [← h.map hf]
  rw [h.zero, Pi.zero_apply]
  exact fun y hy => sub_eq_zero.mpr (hs y hy i j)

/-- The cheap part of extending an equation over a background:
periodicity, regularity, agreement and symmetry (no guarantees yet on
positive-definiteness). -/
structure Plate (D : Set (X 4)) (k : ℕ) (a A : LinearEq ι) : Prop where
  tiles : ∀ t, Per (slice A t)
  reg : COn k A univ
  agrees : EqOn A a D
  sym : ∀ x, Sym (A x).p

lemma Sending.plate (h : Sending D r ρ) {a b : LinearEq ι}
    (hb : Reference k b) (hr : COn k (a-b) D) (hg : ∀ x ∈ D, (a x).p.Good) :
    Plate D k a (send D ρ (a-b) + b) where
  tiles t := (send_tiled _ _ _ t).add (hb.per t)
  reg x hx := (h.reg hr x hx).add (hb.smooth x hx)
  agrees x hx := by rw [Pi.add_apply, h.send_eq _ hx, Pi.sub_apply, sub_add_cancel]
  sym x := by
    have hs (y) (hy : y ∈ D) : Sym (((a-b) y).p) := Sym.sub (hg y hy).1 (hb.good y).1
    exact (h.symm hr.continuousOn hs x).add (hb.good x).1

/-! ## Periodicity -/

/-- Domain assumptions for extending periodic equations. -/
structure Posture (D : Set (X 4)) (P : ℝ) : Prop where
  frame : ∃ r, Frame D r
  pos : 0 < P
  per : Function.Periodic (fun x => x ∈ D) (X.cons P 0)

lemma Frame.sending (hf : Frame D r) : Sending D r r := ⟨hf, hf.ck.rpos, le_rfl⟩

variable {P : ℝ}

lemma roll_time (hP : 0 < P) (x : X 4) :
    ∃ n : ℤ, (x + n • X.cons P 0 : X 4) 0 ∈ Icc 0 P := by
  obtain ⟨n, hn⟩ := existsUnique_add_zsmul_mem_Ico hP (x 0) 0
  refine ⟨n, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, X.cons_zero]
  simpa only [zero_add] using Ico_subset_Icc_self hn.1

lemma periodic_tail (P : ℝ) : Function.Periodic X.tail (X.cons P (0 : X 3)) := by
  intro x
  change x.tail + (X.cons P 0).tail = x.tail
  rw [X.tail_cons, add_zero]

lemma cloud_tick {x} (hx : x ∈ cloud r) (P : ℝ) (n : ℤ) :
    x + n • X.cons P 0 ∈ cloud r := by
  show ‖_‖ < _
  rwa [(periodic_tail P).zsmul]

lemma cloud_slab (r s t : ℝ) : ∃ C, IsCompact C ∧ cloud r ∩ slab (Icc s t) ⊆ C := by
  have hc := ((isCompact_Icc (a := s) (b := t)).prod (isCompact_closedBall (0 : X 3) (π+r))).image
    X.continuous_cons
  refine ⟨_, hc, fun x hx => ⟨(x 0, x.tail), ⟨hx.2, ?_⟩, X.cons_tail x⟩⟩
  change dist x.tail 0 ≤ _
  rw [dist_zero_right]
  exact le_of_lt hx.1

lemma standardize {r : ℝ} {x : ℋ (X 4)} (hp : 0 < P) (hx : Ev (x ∈ cloud r)) :
    ∃ (n : ℋ ℤ) (p : X 4), Cv (x + n • X.cons P 0) p := by
  obtain ⟨n, hn⟩ := Ev.exists_iff.mp (Ev.all (roll_time hp x))
  obtain ⟨C, hc, hs⟩ := cloud_slab r 0 P
  have hm : Ev (x + n • X.cons P 0 ∈ C) := by
    evt [hx, hn]
    exact hs ⟨cloud_tick hx P n, hn⟩
  obtain ⟨p, -, he⟩ := exists_cv_mem hc hm
  exact ⟨n, p, he⟩

lemma Posture.closed (h : Posture D P) : IsClosed D :=
  let ⟨_, hf⟩ := h.frame
  hf.closed

lemma Posture.thick (h : Posture D P) : D ⊆ closure (interior D) := by
  obtain ⟨_, hf⟩ := h.frame
  rw [hf.ck.lipDomain.closure_interior]
  exact subset_closure

lemma Posture.unique (h : Posture D P) : UniqueDiffOn ℝ D :=
  let ⟨_, hf⟩ := h.frame
  hf.ck.lipDomain.uniqueDiffOn

lemma Posture.compact (h : Posture D P) (s t : ℝ) :
    IsCompact (D ∩ slab (Icc s t)) := by
  obtain ⟨r, hr⟩ := h.frame
  obtain ⟨_, hc, hs⟩ := cloud_slab r s t
  exact hc.of_isClosed_subset (h.closed.inter (isClosed_Icc.preimage (continuous_apply 0)))
    ((inter_subset_inter_left _ hr.sending.in_cloud).trans hs)

lemma standardize_both (hp : 0 < P) (x : ℋ (X 4)) :
    ∃ (m : ℋ (Z 3)) (n : ℋ ℤ) (p : X 4), Cv (x + hop m + n • X.cons P 0) p := by
  obtain ⟨m, hm⟩ := Ev.exists_iff.mp (Ev.all (reach one_pos x))
  exact ⟨m, standardize hp hm⟩

/-- Time periodicity (as usual a global identity), regularity and
hyperbolicity on D. -/
structure Article (D : Set (X 4)) (P : ℝ) (k : ℕ) (a : LinearEq ι) : Prop where
  smooth : COn k a D
  periodic : Function.Periodic a (X.cons P 0)
  good : ∀ x ∈ D, (a x).p.Good

/-- Likewise for global equations, also spatially periodic. -/
structure Global (P : ℝ) (k : ℕ) (B : LinearEq ι) extends Reference k B where
  periodic : Function.Periodic B (X.cons P 0)

variable {B L : LinearEq ι}

lemma Global.modt (hb : Global P k B) (hp : 0 < P) (x : ℋ (X 4)) :
    CMod K k B x := by
  obtain ⟨m, n, p, hc⟩ := standardize_both hp x
  have hg := CMod.fixed (K := K) hc (hb.smooth p trivial)
  refine ⟨Ev.all (hb.smooth x trivial), fun w hw => (hg.bound w hw).congr ?_⟩
  evt []
  rw [(hb.periodic.zsmul n).pds, ((tiled _).mp hb.per m).pds]

/-- Extend a single equation. -/
theorem Article.extend (h : Article D P k L) (hd : Posture D P) :
    ∃ B, Global P k B ∧ EqOn B L D := by
  let S := D ∩ slab (Icc 0 P)
  have hs : IsCompact (L '' S) :=
    (hd.compact 0 P).image_of_continuousOn (h.smooth.continuousOn.mono inter_subset_left)
  obtain ⟨f, hc, hg, he⟩ := WP.exists_clip_on hs.isClosed contDiff_fst
    (by rintro _ ⟨x, hx, rfl⟩; exact h.good x hx.1)
  let g (c : Coeff ι) : Coeff ι := (f c, c.2)
  have hc' (c) : CAt k g c := CAt.lower ((hc.prodMk contDiff_snd).contDiffAt) le_top
  obtain ⟨r, hr⟩ := hd.frame
  refine ⟨g ∘ send D r L, ⟨⟨fun x _ =>
      (hc' _).comp x (hr.sending.reg h.smooth x trivial),
      fun t => (send_tiled D r L t).comp g, fun _ => hg _⟩,
      fun x => congrArg g (hr.sending.periodic hd.per h.periodic x)⟩, ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := roll_time hd.pos x
  have hm : L x ∈ L '' S := ⟨_, ⟨(hd.per.zsmul n x).mpr hx, hn⟩, h.periodic.zsmul n x⟩
  rw [Function.comp_apply, hr.sending.send_eq L hx]
  exact Prod.ext ((he _ hm).self_of_nhds (h.good x hx).1) rfl

/-! ## Contrast bookkeeping -/

/-- The data seen by contrast. -/
abbrev Sight (ι : Type) := Coeff ι × (X 4 →L[ℝ] WP)

def see (a : LinearEq ι) (x : X 4) : Sight ι :=
  (a x, fderiv ℝ a.wp x)

/-- Power-small difference, no spine loss here. -/
def Quiet (K : Scale) (a b : ℋ (LinearEq ι)) (x : ℋ (X 4)) : Prop :=
  Pw K (see a x - see b x)

/-- Power small with the indicated loss allowance (except no loss
on principal coefficients themselves). -/
structure Glimpse (K : Scale) (w : ℋ ℝ) (v : ℋ (Sight ι)) : Prop where
  fst : Pw K v.1.1
  snd : Pw K (w • (v.2, v.1.2))

variable {w w' : ℋ ℝ} {v v' : ℋ (Sight ι)}

lemma Glimpse.of_pw (h : Pw K v) (hw : ordinary.Dom w 1) :
    Glimpse K w v :=
  ⟨h.fst.fst, (h.snd.prodMk h.fst.snd).smul (by dominance)⟩

lemma Glimpse.congr (h : Glimpse K w v) (e : Ev (w = w' ∧ v = v')) :
    Glimpse K w' v' :=
  ⟨h.fst.congr (e.mono fun e => by rw [e.2]), h.snd.congr (e.mono fun e => by rw [e.1, e.2])⟩

lemma Glimpse.add (h : Glimpse K w v) (h' : Glimpse K w v') :
    Glimpse K w (v + v') :=
  ⟨h.fst.add h'.fst, (h.snd.add h'.snd).congr (Ev.all (smul_add ..).symm)⟩

variable {U : ℋ (Set (X 4))} {a b : ℋ (LinearEq ι)}

theorem contrast_iff :
    Contrast K U a L ↔
      ∀ p, ∃ z : ℋ (ℝ → X 3), Spine p (-(L p).p.d) z ∧
        ∀ x : ℋ (X 4), Ev (x ∈ U) → Cv x p →
          Glimpse K (wrad K.val z x) (see a x - see L x) := by
  constructor
  · intro h p
    obtain ⟨z, hz, hn⟩ := h.node p
    exact ⟨z, hz, fun x hx hc => ⟨h.wp p x hx hc, hn x hx hc⟩⟩
  intro h
  choose z hz hg using h
  exact ⟨fun p x hx hc => (hg p x hx hc).fst,
    fun p => ⟨z p, hz p, fun x hx hc => (hg p x hx hc).snd⟩⟩

theorem contrast_mono (h : Contrast K U a L) {V : ℋ (Set (X 4))} (hs : Ev (V ⊆ U)) :
    Contrast K V a L := by
  refine contrast_iff.mpr fun p => ?_
  obtain ⟨z, hz, hg⟩ := contrast_iff.mp h p
  exact ⟨z, hz, fun x hx => hg x (by evt [hs, hx]; exact hs hx)⟩

theorem contrast_change (h : Contrast K U a L)
    (hq : ∀ x : ℋ (X 4), Ev (x ∈ U) → Quiet K b a x) :
    Contrast K U b L := by
  refine contrast_iff.mpr fun p => ?_
  obtain ⟨z, hz, hg⟩ := contrast_iff.mp h p
  refine ⟨z, hz, fun x hx hc => ?_⟩
  exact ((Glimpse.of_pw (hq x hx) (hz.bounded hc K)).add (hg x hx hc)).congr
    (Ev.all ⟨rfl, sub_add_sub_cancel ..⟩)

theorem contrast_quiet (hq : ∀ x : ℋ (X 4), Ev (x ∈ U) → Quiet K a L x) :
    Contrast K U a L := by
  refine contrast_iff.mpr fun p => ?_
  obtain ⟨z, hz⟩ := exists_spine p (-(L p).p.d)
  exact ⟨z, hz, fun x hx hc => Glimpse.of_pw (hq x hx) (hz.bounded hc K)⟩

/-- Contrast preserved for extensions comparing quietly outside. -/
theorem contrast_extend (h : Contrast K D a L) (hd : IsClosed D)
    (ha : Ev (EqOn (see a) (see b) D)) (he : EqOn (see L) (see B) D)
    (hq : ∀ x : ℋ (X 4), Ev (x ∈ U \ D) → Quiet K b B x) :
    Contrast K U b B := by
  refine contrast_iff.mpr fun p => ?_
  by_cases hp : p ∈ D
  · obtain ⟨z, hz, hg⟩ := contrast_iff.mp h p
    have ep : (B p).p = (L p).p := congrArg (fun v : Sight ι => v.1.1) (he hp).symm
    refine ⟨z, ep ▸ hz, fun x hx hc => ?_⟩
    by_cases hm : Ev (x ∈ D)
    · refine (hg x hm hc).congr ?_
      evt [hm, ha]
      exact ⟨rfl, by rw [ha hm, he hm]⟩
    · exact Glimpse.of_pw (hq x (Ev.and_iff.mpr ⟨hx, Ev.not_iff.mpr hm⟩)) (hz.bounded hc K)
  · obtain ⟨z, hz⟩ := exists_spine p (-(B p).p.d)
    exact ⟨z, hz, fun x hx hc => Glimpse.of_pw
      (hq x (Ev.and_iff.mpr ⟨hx, hc.ev (hd.isOpen_compl.mem_nhds hp)⟩)) (hz.bounded hc K)⟩

omit [Fintype ι] in
lemma periodic_see {z} (h : Function.Periodic L z) :
    Function.Periodic (see L) z := by
  intro x
  have hp : Function.Periodic L.wp z := fun y => congrArg Prod.fst (h y)
  rw [see, see, h, hp.fderiv_real]

lemma spine_shift {p : X 4} {v} {n : Z 3} {z : ℋ (ℝ → X 3)}
    (h : Spine (p + hop n) v z) :
    Spine p v (fun t => z t - step n) := by
  have hder : ∀ [Cur], deriv (fun t => z t - step n) = deriv z :=
    funext fun _ => deriv_sub_const _
  rcases h with ⟨hc, hv, hr, ha⟩
  rw [hop_time] at hc hv hr ha
  rw [hop_tail] at hc
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · simpa only [add_sub_cancel_right] using (hc t ht).sub (cv_const : Cv (step n) (step n))
  · simpa only [hder] using hv t ht
  · exact (hr t ht).mono fun h => h.sub contDiffAt_const
  · simpa only [hder] using ha t ht

theorem contrast_tiled (hr : 0 < r) (h : Contrast K (cloud r) a L)
    (hp : Ev (∀ t, Per (slice a t))) (hl : ∀ t, Per (slice L t)) :
    Contrast K univ a L := by
  refine contrast_iff.mpr fun p => ?_
  obtain ⟨n, hn⟩ := reach hr p
  obtain ⟨z, hz, hg⟩ := contrast_iff.mp h (p + hop n)
  have hlt := (tiled L).mp hl n
  rw [hlt] at hz
  refine ⟨_, spine_shift hz, fun x _ hc => ?_⟩
  have hc' : Cv (x + hop n) (p + hop n) := hc.add cv_const
  refine (hg _ (hc'.ev ((cloud_open _).mem_nhds hn)) hc').congr ?_
  evt [hp]
  rw [periodic_see ((tiled _).mp hp n), periodic_see hlt]
  exact ⟨by rw [wrad, wrad, hop_time, hop_tail, sub_sub_eq_add_sub], rfl⟩

/-! ## Masks -/

/-- Operator for blending equations, keeping the principal part of the
first input and acting linearly on pointwise coefficients. We'll need
identity and potential replacement. -/
structure Mask (ι : Type) [Fintype ι] where
  low : Coeff ι × Coeff ι →L[ℝ] (Option (Fin 4) → ι → ι → ℝ)
  diag : ∀ p, low (p, p) = p.low

namespace Mask

open ContinuousLinearMap

def all (ι : Type) [Fintype ι] : Mask ι :=
  ⟨(snd ..).comp (fst ..), fun _ => rfl⟩

def wave (ι : Type) [Fintype ι] : Mask ι :=
  ⟨(snd ..).comp replaceMap, fun p =>
    congrArg Prod.snd (congrFun (replacePot_self (fun _ => p)) 0)⟩

variable (M : Mask ι)

def blend : Coeff ι × Coeff ι →L[ℝ] Coeff ι :=
  ((fst ..).comp (fst ..)).prod M.low

def useOn (a b : LinearEq ι) : LinearEq ι := fun x => M.blend (a x, b x)

/-- What we keep of *differences*. -/
def grab : Coeff ι →L[ℝ] Coeff ι := M.blend.comp (inl ..)

lemma blend_sub (x y z : Coeff ι) :
    M.blend (x, z) - M.blend (y, z) = M.grab (x-y) := by
  rw [← map_sub]
  exact congrArg M.blend (Prod.ext rfl (sub_self z))

lemma sub (x y : Coeff ι) : M.blend (x, y) - y = M.grab (x-y) := by
  rw [← M.blend_sub x y y, show M.blend (y, y) = y from Prod.ext rfl (M.diag y)]

theorem periodic {v} (ha : Function.Periodic L v) (hb : Function.Periodic B v) :
    Function.Periodic (M.useOn L B) v := by
  intro x
  rw [useOn, useOn, ha, hb]

lemma see_congr {C C' : LinearEq ι} {x} (h : see L x = see B x) (g : see C x = see C' x) :
    see (M.useOn L C) x = see (M.useOn B C') x :=
  congrArg₂ (fun p q : Sight ι => (M.blend (p.1, q.1), p.2)) h g

end Mask

variable {x : ℋ (X 4)}

/-- Word-version of quiet for an equation difference; suited for
transfer by `send_pw`. -/
def Soft (K : Scale) (M : Mask ι) (f : ℋ (LinearEq ι)) (x : ℋ (X 4)) : Prop :=
  Pw K (M.grab (f x)) ∧ ∀ w : List (Fin 4), w.length ≤ 1 → Pw K (pds w f.wp x)

private lemma quiet_iff_words {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (f : ℋ (X 4 → E × F))
    {v : ℋ ((E × F) × (X 4 →L[ℝ] E))}
    (hv : Ev (v = (f x, fderiv ℝ (Prod.fst ∘ f) x))) :
    Pw K v ↔ Pw K (f x) ∧ ∀ w : List (Fin 4), w.length ≤ 1 → Pw K (pds w (Prod.fst ∘ f) x) := by
  let e : (X 4 →L[ℝ] E) ≃L[ℝ] (Fin 4 → E) := ContinuousLinearEquiv.piRing _
  let d : ℋ (X 4 →L[ℝ] E) := fderiv ℝ (Prod.fst ∘ f) x
  constructor
  · intro h
    have h' := h.congr hv
    refine ⟨h'.fst, ?_⟩
    rintro (_ | ⟨i, _ | ⟨j, w⟩⟩) hw
    · exact h'.fst.fst
    · exact (h'.snd.map e.toContinuousLinearMap).eval i
    · simp at hw
  · intro h
    have hp : Pw K (e d) := Pw.pi (fun i => h.2 [i] (by simp))
    have hd : Pw K d := (hp.map e.symm.toContinuousLinearMap).congr
      (Ev.all (e.symm_apply_apply d))
    exact (h.1.prodMk hd).congr (hv.mono Eq.symm)

lemma Mask.quiet (M : Mask ι)
    (ha : Ev (CAt 1 a x)) (hb : Ev (CAt 1 b x)) :
    Quiet K (M.useOn a b) b x ↔ Soft K M (a-b) x := by
  refine quiet_iff_words (x := x) (M.grab ∘ (a-b)) ?_
  evt [ha, hb]
  exact Prod.ext (M.sub _ _) (fderiv_sub
    (f := a.wp) (g := b.wp) ((ha.diff le_rfl).fst) ((hb.diff le_rfl).fst)).symm

lemma soft_send {ρ : ℋ ℝ} (M : Mask ι)
    (h : Ev (Sending D r ρ)) (hr : K.Bd 0 ρ⁻¹) (hρ : Cv ρ 0)
    (ha : Ev (COn 1 a D))
    (hb : ∀ p ∈ frontier D, ∀ y : ℋ (X 4), Ev (y ∈ D) → Cv y p → Soft K M a y)
    {p : X 4} (hc : Cv x p) (hx : Ev (x ∈ cloud r \ D)) :
    Soft K M (send D ρ a) x := by
  have hm : Ev (COn 0 (M.grab ∘ a) D) :=
    ha.mono fun ha y hy => ((ha y hy).lower (by decide)).clm M.grab
  have hw : Ev (COn 1 a.wp D) := ha.mono fun ha y hy => (ha y hy).fst
  constructor
  · refine (send_pw h hr hρ (k := 0) hm ?_ hc hx [] le_rfl).congr ?_
    · intro z hz y hy hc w hw
      obtain rfl : w = [] := by simpa using hw
      exact (hb z hz y hy hc).1
    · evt [h, ha]
      exact congrFun (h.map ha.continuousOn M.grab) x
  · intro w hw'
    refine (send_pw h hr hρ (k := 1) hw
      (fun z hz y hy hc => (hb z hz y hy hc).2) hc hx w hw').congr ?_
    evt [h, ha]
    have e : send D ρ a.wp = LinearEq.wp (send D ρ a) :=
      h.map ha.continuousOn (ContinuousLinearMap.fst ..)
    rw [e]

theorem match_on (hd : UniqueDiffOn ℝ D) (hl : COn 1 L D) (hb : COn 1 B D)
    (he : EqOn L B D) : EqOn (see L) (see B) D := by
  intro x hx
  have e : EqOn L.wp B.wp D := fun _ h => congrArg Prod.fst (he h)
  have dl : DifferentiableAt ℝ L.wp x := ((hl x hx).diff le_rfl).fst
  have db : DifferentiableAt ℝ B.wp x := ((hb x hx).diff le_rfl).fst
  exact Prod.ext (he hx) <| (hd x hx).eq dl.hasFDerivAt.hasFDerivWithinAt
    (db.hasFDerivAt.hasFDerivWithinAt.congr e (e hx))

variable {M : Mask ι} {m : ℕ}

/-! ## Dressing the pair -/

/-- The extended pair and its properties. -/
structure Jacket (K : Scale) (M : Mask ι) (D : Set (X 4)) (P : ℝ)
    (m k : ℕ) (L : LinearEq ι) (a : ℋ (LinearEq ι)) (B : LinearEq ι) (A : ℋ (LinearEq ι)) :
    Prop where
  ref : Global P m B
  equal : EqOn B L D
  globalA : Ev (Global P k A)
  agrees : Ev (EqOn A a D)
  modt : ∀ x : ℋ (X 4), CMod K k A x
  contrast : Contrast K univ (M.useOn A B) B
  outside : ∀ x : ℋ (X 4), Ev (x.tail ∈ cube 3 ∧ x ∉ D) → Quiet K (M.useOn A B) B x

theorem global_safe (hp : 0 < P) (hb : Global P m B)
    (h : Contrast K univ a B)
    (ht : Ev (∀ t, Per (slice a t))) (ha : Ev (Function.Periodic a (X.cons P 0))) :
    Safe univ a := by
  intro x _
  obtain ⟨m, n, p, hc⟩ := standardize_both hp x
  let y : ℋ (X 4) := x + hop m + n • X.cons P 0
  have hcv : Cv ((a y).p) (B p).p :=
    Pw.cv (h.wp p y (Ev.all trivial) hc) (hc.post (hb.smooth p trivial).continuousAt.fst)
  refine ⟨_, hb.good p, hcv.congr_ev ?_⟩
  evt [ht, ha]
  exact congrArg Prod.fst ((ha.zsmul n _).trans ((tiled a).mp ht m _))

lemma quiet_all (hd : Posture D P)
    (ha : Ev (Function.Periodic a (X.cons P 0))) (hb : Function.Periodic B (X.cons P 0))
    (hq : ∀ y : ℋ (X 4), Ev (y ∈ cloud r \ D) → ∀ p, Cv y p → Quiet K a B y)
    (x : ℋ (X 4)) (hx : Ev (x ∈ cloud r \ D)) :
    Quiet K a B x := by
  obtain ⟨n, p, hc⟩ := standardize hd.pos (hx.mono fun h => h.1)
  let y : ℋ (X 4) := x + n • X.cons P 0
  have hy : Ev (y ∈ cloud r \ D) := hx.mono fun hx =>
    ⟨cloud_tick hx.1 P n, fun h => hx.2 ((hd.per.zsmul n x).mp h)⟩
  refine Pw.congr (hq y hy p hc) ?_
  evt [ha]
  exact congrArg₂ (· - ·) (periodic_see (ha.zsmul n) x) (periodic_see (hb.zsmul n) x)

/-- The main extension theorem (see file roadmap). -/
theorem jacket
    (hd : Posture D P) (hk : 1 ≤ k) (hm : k ≤ m)
    (hl : Article D P m L) (ha : Ev (Article D P k a))
    (hv : ∀ y : ℋ (X 4), Ev (y ∈ D) → CMod K k a y)
    (hc : Contrast K D (M.useOn a L) L)
    (hq : ∀ p ∈ frontier D, ∀ y : ℋ (X 4), Ev (y ∈ D) → Cv y p → Quiet K (M.useOn a L) L y) :
    ∃ B A, Jacket K M D P m k L a B A := by
  obtain ⟨B, hb, he⟩ := hl.extend hd
  obtain ⟨r, hf⟩ := hd.frame
  let ρ : ℋ ℝ := (Real.log K.val)⁻¹
  have hi : Cv ρ 0 := tendsto_inv_atTop_zero.comp K.log_tendsto
  have hr : K.Bd 0 ρ⁻¹ := by simpa only [ρ, inv_inv] using K.log_mag.bd
  have hs : Ev (Sending D r ρ) :=
    (hi.ev (ge_mem_nhds hf.ck.rpos)).mono fun h => ⟨hf, inv_pos.mpr (Real.log_pos K.one_lt), h⟩

  let A : ℋ (LinearEq ι) := send D ρ (a-B) + B
  have hm' : (k : ℕ∞) ≤ m := by exact_mod_cast hm
  have hk' : (1 : ℕ∞) ≤ k := by exact_mod_cast hk
  have cb := hb.smooth.lower hm'
  have ca : Ev (COn k (a - B) D) := ha.mono fun h x hx =>
    (h.smooth x hx).sub (cb x trivial)
  have plate : Ev (Plate D k a A) := by
    evt [hs, ca, ha]
    exact hs.plate ⟨cb, hb.per, hb.good⟩ ca ha.good
  have hp : Ev (Function.Periodic A (X.cons P 0)) := by
    evt [hs, ha]
    exact (hs.periodic hd.per (ha.periodic.sub hb.periodic)).add hb.periodic
  have pm := hp.mono (fun h => M.periodic h hb.periodic)

  -- Match interior jets.
  have mr := match_on hd.unique (hl.smooth.lower (hk'.trans hm'))
    (fun x _ => (cb.lower hk' x trivial)) he.symm
  have mg : Ev (EqOn (see (M.useOn a L)) (see (M.useOn A B)) D) := by
    evt [ha, plate]
    have mx := match_on hd.unique (ha.smooth.lower hk')
      (fun x _ => plate.reg.lower hk' x trivial) plate.agrees.symm
    exact fun x hx => M.see_congr (mx hx) (mr hx)

  -- Exterior power gain from readings in boundary monads.
  have in_soft (p : X 4) (fp : p ∈ frontier D)
      (y : ℋ (X 4)) (hy : Ev (y ∈ D)) (cy : Cv y p) : Soft K M (a-B) y := by
    have dif : Ev (CAt 1 a y) := by
      evt [ha, hy]
      exact ha.smooth.lower hk' _ hy
    refine (M.quiet dif (Ev.all (cb.lower hk' y trivial))).mp ?_
    refine Pw.congr (hq p fp y hy cy) ?_
    evt [hy]
    rw [M.see_congr (Eq.refl (see a y)) (mr hy), mr hy]
  have out (y : ℋ (X 4)) (hy : Ev (y ∈ cloud r \ D)) : Quiet K (M.useOn A B) B y := by
    refine quiet_all hd pm hb.periodic ?_ y hy
    intro x hx p cp
    refine (M.quiet (plate.mono (fun h => h.reg.lower hk' x trivial))
      (Ev.all (cb.lower hk' x trivial))).mpr ?_
    simpa only [A, add_sub_cancel_right] using
      soft_send M hs hr hi (ca.mono fun h => h.lower hk') in_soft cp hx
  have tm : Ev (∀ t, Per (slice (M.useOn A B) t)) := by
    evt [plate]
    exact (tiled _).mpr fun n =>
      M.periodic ((tiled _).mp plate.tiles n) ((tiled _).mp hb.per n)
  have cglo := contrast_tiled hf.ck.rpos
    (contrast_extend hc hd.closed mg mr out) tm hb.per
  have good : Safe univ A := global_safe (a := M.useOn A B) hd.pos hb cglo tm pm

  refine ⟨B, A, hb, he, ?_, plate.mono (fun h => h.agrees), fun x => ?_, cglo, fun x hx => out x ?_⟩
  · evt [plate, hp, good.guarantee K (Ev.all le_rfl)] with plate hp hg
    exact ⟨⟨plate.reg, plate.tiles, fun x => (hg x trivial (plate.sym x)).1⟩, hp⟩
  · have mb (y : ℋ (X 4)) : CMod K k B y := (hb.modt hd.pos y).lower hm
    refine (send_mod hs hr.modt ca ?_ x).add (mb x)
    intro y hy
    exact CMod.mk_sym fun _ hg => ((hv y hy).sym hg).sub ((mb y).sym hg)
  · exact hx.mono fun h =>
      ⟨(norm_le_of_mem_cube h.1).trans_lt (lt_add_of_pos_right _ hf.ck.rpos), h.2⟩

/-! ## Domains -/

lemma posture_cyl {U : Set (X 3)} (h : CylDomain U) (hp : 0 < P) :
    Posture {x | x.tail ∈ U} P := by
  let S : Set (X 4) := {x | x.tail ∈ U}
  have hc : IsClosed S := h.compact.isClosed.preimage X.continuous_tail
  obtain ⟨a, ha, hu⟩ := h.lip.commonCones h.compact.isBounded
  have hb : HCones S a := by
    intro x
    obtain ⟨v, hv, e⟩ := hu x
    specialize e U rfl
    have cmp {t : ℝ} {y : X 4} {x : X 3} (h : dist y (X.cons t x) ≤ a) :
        dist y.tail x ≤ a := by
      rw [dist_eq_norm] at h ⊢
      have h' : ‖y.tail - (X.cons t x).tail‖ ≤ a := (X.norm_tail_le (y - X.cons t x)).trans h
      rwa [X.tail_cons] at h'
    refine ⟨v, hv, fun t y hy dy w dw u du =>
      preimage_interior_subset_interior_preimage X.continuous_tail ?_⟩
    exact e y.tail (subset_closure (hc.closure_subset hy)) (cmp dy) w.tail (cmp dw) u du
  have hs (x) (hx : x ∈ U) : ‖x‖ < π := by
    have hx' := h.cube hx
    rwa [interior_cube, Metric.mem_ball, dist_zero_right] at hx'
  obtain ⟨d, hd, dm⟩ := h.compact.exists_forall_le' (a := (0 : ℝ))
    (continuous_const.sub continuous_norm).continuousOn (fun x hx => sub_pos.mpr (hs x hx))
  let r := min a (min 1 (d / 3))
  have hr : 0 < r := by unfold r; positivity
  refine ⟨⟨r, hc, (hb.mono (min_le_left ..)).common.ckCones hr
    (min_le_of_right_le (min_le_left ..)), fun x hx => ?_⟩, hp, ?_⟩
  · have hr' : r ≤ d / 3 := min_le_of_right_le (min_le_right ..)
    have ht : d ≤ π - ‖x.tail‖ := dm x.tail hx
    linarith only [hr', ht]
  · exact (periodic_tail P).comp (· ∈ U)

variable {s : Stage}

lemma stage_small (h : s.Valid) (hr : r ≤ 1 / 4) (x) (hx : x ∈ s.D) :
    ‖x.tail‖ + 3 * r ≤ π := by
  have hn : ‖x.tail‖ ≤ 1 := (norm_le_len _).trans (h.small hx)
  linarith only [hr, hn, Real.two_le_pi]

lemma posture_stage (h : s.Valid) : Posture s.D s.L := by
  obtain ⟨a, ha, hb⟩ := h.cones
  let r := min a (1 / 4)
  have hr : r ≤ 1 / 4 := min_le_right ..
  refine ⟨⟨r, h.closed, (hb.mono (min_le_left ..)).common.ckCones
    (lt_min ha (by norm_num)) (hr.trans (by norm_num)), stage_small h hr⟩,
    h.pos, h.periodic_D⟩

lemma frame_stage (h : s.Valid) :
    ∃ r, 0 < r ∧ ∀ t, Frame (s.slab (Icc t (t+s.L))) r := by
  obtain ⟨d, hd, hD⟩ := h.cones
  let a := min d 1
  have ha : 0 < a := lt_min hd one_pos
  have ha' : a ≤ 1 := min_le_right ..
  let r := min (a / 4) (s.L / 8)
  have hr : 0 < r := lt_min (by positivity) (div_pos h.pos (by norm_num))
  have hr' : r ≤ a / 4 := min_le_left ..
  refine ⟨r, hr, fun t =>
    ⟨h.closed.inter (isClosed_Icc.preimage (continuous_apply 0)), ?_,
      fun x hx => stage_small h (by linarith only [hr', ha']) x hx.1⟩⟩
  have ht : t < t + s.L := lt_add_of_pos_right _ h.pos
  have hc := (hD.mono (min_le_left ..)).ck_slab ha ha' ordConnected_Icc
    (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
  rw [add_sub_cancel_left] at hc
  exact hc.mono Subset.rfl ⟨hr, le_min (by linarith only [hr', ha]) (min_le_right ..)⟩ ⟨hr, hr'⟩

theorem seed_jacket (h : Seed K s L a) :
    ∃ B A, Jacket K (Mask.wave ι) s.D s.L 110 6 L a B A :=
  jacket (posture_stage h.valid) (by decide) (by decide)
    ⟨h.ref.reg, h.ref.periodic, h.ref.good⟩
    (h.ready.mono fun a => ⟨a.reg, a.periodic, a.good⟩) h.moderate h.contrast h.boundary

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Construction
