module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRClassicalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Boundary
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyOutflow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCK -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKEval -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomains -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobRCover -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Fold -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOfLineJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPaste -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCutoff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import Mathlib.Topology.Order.AtTopBotIxx -- internal
import Mathlib.Analysis.Calculus.TangentCone.Prod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

-- internal

/-!
# Slice-wise cylindrical extension

A bounded operator on spatial CK spaces, slice by slice,
respects spacetime CK. Curry the data as a CK-valued curve (using
CK postcomposition theory), so extending commutes with the time
derivative through k-1 spatial derivatives. Use line-jet recognition.

In the support case we do **not** apply this extension, but just
zero-extend in space, paying attention to ambient smoothness at
slab endpoints.

Package both as an abstract operator with comparison on every pair
of slices. This gives zero preservation, bounds, seam matching,
and convergence.

The resulting extension device has several uses:

* Chain slabs in time preserving seams/conditions
  (`CylDomain.glue`, including one-sided variants).
* Transfer cylinder data to periodic space with bounds
  (`CylDomain.extend`).
* Extend periodic linear equations (`LinearEq.torify`) and
  LF blocks (`CylValid.conv_ext`); smooth clamping after
  extension keeps hyperbolicity.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

open Extensions
open _root_.Filter Set Torus
open scoped Topology Accelerate FastAdditive

variable {D : Set (X 3)} {t u : ℝ} {bc : Boundary}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Cylinder preliminaries -/

-- begin internal

def uncons : X 4 ≃ₜ ℝ × X 3 := (X.consEquiv 3).symm.toHomeomorph
lemma cyl_eq : cyl D t u = uncons ⁻¹' (Icc t u ×ˢ D) := rfl

lemma CylDomain.regular (hd : CylDomain D) : closure (interior D) = D :=
  hd.lip.closure_interior.trans hd.compact.isClosed.closure_eq

lemma unique (hd : UniqueDiffOn ℝ D) (hlt : t < u) :
    UniqueDiffOn ℝ (cyl D t u) :=
  (X.consEquiv 3).symm.toContinuousLinearEquiv.uniqueDiffOn_preimage_iff.mpr
    ((uniqueDiffOn_Icc hlt).prod hd)

theorem pds_equal {k : ℕ∞} {s : Set (X 4)} (hs : UniqueDiffOn ℝ s)
    {f g : X 4 → E} (hf : COn k f s) (hg : COn k g s) (he : EqOn f g s)
    {w : List (Fin 4)} (hw : w.length ≤ k) :
    EqOn (pds w f) (pds w g) s := by
  induction w with
  | nil => exact he
  | cons i w ih =>
    intro x hx
    have le : 1 + w.length ≤ k := by rwa [add_comm, ← Nat.cast_add_one]
    have eq := ih (le_add_self.trans le)
    have df := ((hf x hx).pds w le).diff1.hasFDerivAt
    have dg := ((hg x hx).pds w le).diff1.hasFDerivAt
    rw [pds_cons, pds_cons, pd, pd, (hs x hx).eq df.hasFDerivWithinAt
      (dg.hasFDerivWithinAt.congr eq (eq hx))]

-- end internal

public theorem interior_cyl (D : Set (X 3)) (t u : ℝ) :
    interior (cyl D t u) =
      {x | x 0 ∈ Ioo t u ∧ x.tail ∈ interior D} := /-impl-/ by
  rw [cyl_eq, ← uncons.preimage_interior, interior_prod_eq, interior_Icc]
  rfl

public theorem CylDomain.compact_cyl (hd : CylDomain D) (t u : ℝ) :
    IsCompact (cyl D t u) := /-impl-/
  uncons.isCompact_preimage.mpr (isCompact_Icc.prod hd.compact)

public theorem CylDomain.regular_cyl (hd : CylDomain D) (hlt : t < u) :
    closure (interior (cyl D t u)) = cyl D t u := /-impl-/ by
  rw [cyl_eq, ← uncons.preimage_interior, interior_prod_eq, interior_Icc,
    ← uncons.preimage_closure, closure_prod_eq, closure_Ioo hlt.ne, hd.regular]

public theorem CylDomain.uniqueDiffOn_cyl (hd : CylDomain D) (hlt : t < u) :
    UniqueDiffOn ℝ (cyl D t u) := /-impl-/
  unique hd.lip.uniqueDiffOn hlt

section
variable {k : ℕ∞} {f g : X 4 → E}

public theorem CylDomain.pds_cyl (hd : CylDomain D) (hlt : t < u)
    (hf : COn k f (cyl D t u)) (hg : COn k g (cyl D t u))
    (he : EqOn f g (cyl D t u)) {w : List (Fin 4)} (hw : w.length ≤ k) :
    EqOn (pds w f) (pds w g) (cyl D t u) := /-impl-/ pds_equal (hd.uniqueDiffOn_cyl hlt) hf hg he hw

end

-- begin internal

namespace Ext

/-! ## Spatial extension

On the open locus of times t where f is CK at `{t} × D`, carry its
slices in CK space; extend via the CK extension CLM. One time
derivative at level k-1 via currying and probing in the interior.
The extension is consistent across k by universality. Hence
compatibility of spatial and time derivatives gives joint regularity
with the explicit `jet`.
-/

namespace Spatial
variable {f : X 4 → E} {k : ℕ} {x : X 3} (hd : CylDomain D)

def Reg (D : Set (X 3)) (k : ℕ) (f : X 4 → E) (t : ℝ) :=
  ∀ x ∈ D, CAt k f (X.cons t x)

def carry (D : Set (X 3)) (k : ℕ) (f : X 4 → E) (t : ℝ) :=
  ckRep k (slice f t) D

namespace Reg

section
variable (h : Reg D k f t)
include h

lemma lower {j} (le : j ≤ k) : Reg D j f t :=
  fun x hx => (h x hx).lower (Nat.cast_le.mpr le)

lemma derivs {j} (w : List (Fin 4)) (le : j + w.length ≤ k) :
    Reg D j (pds w f) t :=
  fun x hx => (h x hx).pds w (by exact_mod_cast le)

include hd

lemma near : ∀ᶠ s in 𝓝 t, Reg D k f s :=
  hd.compact.eventually_forall_of_forall_eventually fun x hx =>
    (X.continuous_cons.tendsto _).eventually (h x hx).ev_nat

lemma ck : CKOn k (slice f t) D := by
  apply CKOn.of_cOn <;> rw [hd.regular]
  · exact hd.compact
  · exact fun x hx => cAt_slice (h x hx)

lemma carries (w : List (Fin 3)) (hw : w.length ≤ k) (hx : x ∈ interior D) :
    (carry D k f t).jet w x = pds (w.map Fin.succ) f (X.cons t x) :=
  ((h.ck hd).jet_eq w hw hx).trans (pds_slice w (h.lower hw x (interior_subset hx)))

lemma curry [CompleteSpace E] {j : ℕ} {m : ℕ∞} (le : j + m ≤ k) :
    CAt m (carry D j f) t := by
  apply CKSpace.cAt_ckRep <;> rw [hd.regular]
  · exact hd.compact
  · exact fun x hx => ((h x hx).lower le).comp (f := fun z => X.cons z.1 z.2) (t, x)
      (contDiffAt_fst.xcons contDiffAt_snd)

end

include hd in
lemma dt [CompleteSpace E] (h : Reg D (k+1) f t) :
    HasDerivAt (carry D k f) (carry D k (pd 0 f) t) t := by
  have hp : Reg D k (pd 0 f) t := h.derivs [0] le_rfl
  have dh := (h.curry hd (j := k) (by rw [Nat.cast_add_one])).diff1.hasDerivAt
  suffices carry D k (pd 0 f) t = deriv (carry D k f) t by rw [this]; exact dh
  apply CKSpace.ext
  intro x hx
  let L : CKSpace k D E →L[ℝ] E := CKSpace.eval [] x
  have de := L.hasFDerivAt.comp_hasDerivAt t dh
  have dd := hasDerivAt_slice ((h x (interior_subset hx)).diff (by simp))
  refine (hp.carries hd [] (Nat.zero_le _) hx).trans (dd.unique ?_)
  exact de.congr_of_eventuallyEq (((h.lower (Nat.le_succ k)).near hd).mono fun _ hs =>
    (hs.carries hd [] (Nat.zero_le _) hx).symm)

end Reg

variable [CompleteSpace E] {r : ℝ} (S : CKCones D univ r r)

def draw (k : ℕ) (f : X 4 → E) (t : ℝ) :=
  S.ckCLM k E (carry D k f t)

include hd

lemma value (h : Reg D k f t) :
    (draw S k f t).val = ckExtend D univ r r (slice f t) := by
  have e := (h.ck hd).rep
  rw [hd.regular] at e
  rw [draw, S.ckCLM_val]
  funext y
  by_cases hy : y ∈ closure D
  · rw [S.ckExtend_eqOn _ hy, S.ckExtend_eqOn _ hy]
    exact e (hd.compact.isClosed.closure_subset hy)
  · exact S.ckExtend_congr hy (fun _ hy => e (interior_subset hy.1))

lemma cont (h : Reg D k f t) (w : List (Fin 3)) :
    ContinuousAt (fun z : X 4 => (draw S k f (z 0)).jet w z.tail) (X.cons t x) := by
  have c : ContinuousAt (draw S k f) t :=
    (S.ckCLM k E).continuous.continuousAt.comp (h.curry hd (m := 0) (by simp)).continuousAt
  have p : Continuous fun z : CKSpace k (univ : Set (X 3)) E × X 3 => z.1.jet w z.2 :=
    continuous_prod_of_continuous_lipschitzWith _ 1
      (fun u => by simpa using u.good.continuousOn w)
      (fun x => LipschitzWith.of_dist_le_mul fun u v => by simpa using u.dist_jet_le v w x)
  have a : ContinuousAt (fun z : X 4 => draw S k f (z 0)) (X.cons t x) :=
    c.comp (f := fun z : X 4 => z 0) (x := X.cons t x) (continuous_apply 0).continuousAt
  exact p.continuousAt.comp (a.prodMk X.continuous_tail.continuousAt)

lemma dt (h : Reg D (k+1) f t) (w : List (Fin 3)) (x) :
    HasDerivAt (fun s => (draw S k f s).jet w x)
      ((draw S k (pd 0 f) t).jet w x) t :=
  ((CKSpace.eval w x).comp (S.ckCLM k E)).hasFDerivAt.comp_hasDerivAt t (h.dt hd)

lemma dx (w : List (Fin 3)) (h : Reg D (w.length+1) f t) (i) (x) :
    HasLineDerivAt ℝ ((draw S w.length f t).jet w)
      ((draw S (w.length+1) f t).jet (i :: w) x) x (axis _ i) := by
  have e : (draw S w.length f t).jet w = (draw S (w.length+1) f t).jet w := by
    have m (x : X 3) : x ∈ interior univ := by simp
    funext x
    rw [CKSpace.jet_eq_pds _ _ le_rfl (m x), CKSpace.jet_eq_pds _ _ (Nat.le_succ _) (m x),
      value hd S h, value hd S (h.lower (Nat.le_succ _))]
  rw [e]
  exact CKSpace.good _ |>.deriv i w (Nat.lt_succ_self _) x (by simp)

def space : List (Fin 4) → List (Fin 3)
  | [] => []
  | i :: w => Fin.cases (space w) (fun j => j :: space w) i

def time : List (Fin 4) → List (Fin 4)
  | [] => []
  | i :: w => Fin.cases (0 :: time w) (fun _ => time w) i

omit hd in
lemma length (w) : (space w).length + (time w).length = w.length := by
  induction w with
  | nil => rfl
  | cons i w ih => cases i using Fin.cases <;> simp [time, space] <;> omega

/-- First differentiate in time, then extend, then differentiate in space. -/
def jet (f : X 4 → E) (w) (x : X 4) :=
  (draw S (space w).length (pds (time w) f) (x 0)).jet (space w) x.tail

lemma line {w : List (Fin 4)} (h : Reg D (w.length+1) f t) (x : X 3) (i) :
    HasLineDerivAt ℝ (jet S f w) (jet S f (i :: w) (X.cons t x))
      (X.cons t x) (axis (X 4) i) := by
  have reg := h.derivs (j := (space w).length+1) (time w) (by have := length w; omega)
  unfold HasLineDerivAt jet
  cases i using Fin.cases with
  | zero =>
    simp only [axis_zero, ← X.cons_smul, ← X.cons_add, smul_zero, mul_one,
      add_zero, X.cons_zero, X.tail_cons, space, time, Fin.cases_zero, pds_cons]
    have dt' := dt hd S reg (space w) x
    have add := (hasDerivAt_id' (0 : ℝ)).const_add t
    simpa only [one_smul, Function.comp_def] using dt'.scomp_of_eq 0 add (add_zero _).symm
  | succ i =>
    simp only [axis_succ, ← X.cons_smul, ← X.cons_add, mul_zero, add_zero, X.cons_zero,
      X.tail_cons, space, time, Fin.cases_succ, List.length_cons]
    exact dx hd S (space w) reg i x

lemma joint (h : Reg D k f t) (x : X 3) :
    CAt k (jet S f []) (X.cons t x) ∧ ∀ w : List (Fin 4), w.length ≤ k →
      pds w (jet S f []) (X.cons t x) = jet S f w (X.cons t x) := by
  let U := (fun z : X 4 => z 0) ⁻¹' {s | Reg D k f s}
  have hu : IsOpen U := by
    apply IsOpen.preimage (continuous_apply _)
    exact isOpen_iff_mem_nhds.mpr fun _ hx => Reg.near hd hx
  have hx : X.cons t x ∈ U := by simpa [U]
  refine (of_line_jet (k := k) hu (jet S f) ?cont ?line).imp
    (fun h => h _ hx) (fun h w hw => h w (by exact_mod_cast hw) hx)
  case cont =>
    intro w hw y hy
    change Reg _ _ _ _ at hy
    rw [← X.cons_tail y]
    exact (cont hd S (hy.derivs _ (by rw [length]; exact_mod_cast hw)) _).continuousWithinAt
  · intro i w hw y hy
    change Reg _ _ _ _ at hy
    rw [← X.cons_tail y]
    exact line hd S (hy.lower (by exact_mod_cast hw)) _ _

end Spatial

variable {K : Set (X 3)}

/-! ## Abstracting comparison -/

/-- Supports cutting near the cylinder in the support case.
The two concrete alternatives cover ordinary data and actuators. -/
structure Input (bc : Boundary) (D : Set (X 3)) (t u : ℝ) (k : ℕ) (f : X 4 → E) :
    Prop where
  reg : COn k f (cyl D t u)
  supp : bc = .supp →
    (∀ x ∈ cyl Dᶜ t u, f x = 0) ∨
    closure ({x | f x ≠ 0} ∩ cyl D t u) ⊆ interior (cyl D t u)

def Close (D : Set (X 3)) (f g : X 4 → E) (r s : ℝ) (j : ℕ∞) (B : ℝ) : Prop :=
  ∀ w : List (Fin 4), w.length ≤ j →
    ∀ y ∈ D, ‖pds w f (X.cons r y) - pds w g (X.cons s y)‖ ≤ B

/-- An extension procedure preserving pairwise closeness of jets on slices.
No linearity required. -/
structure Device (bc : Boundary) (D : Set (X 3)) (t u : ℝ) (k : ℕ)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  ext : (X 4 → E) → X 4 → E
  cost : ℝ
  pos : 0 < cost
  reg {f} : Input bc D t u k f → COn k (ext f) (slab (Icc t u))
  eq {f} : Input bc D t u k f → EqOn (ext f) f (cyl D t u)
  zero : ext 0 = 0
  compare {f g} : Input bc D t u k f → Input bc D t u k g →
    ∀ {r s}, r ∈ Icc t u → s ∈ Icc t u → ∀ {j}, j ≤ (k : ℕ∞) →
    ∀ {B}, 0 ≤ B → Close D f g r s j B → Close univ (ext f) (ext g) r s j (cost*B)

variable {k : ℕ}

def Support (d : Device bc D t u k E) (A : Set (X 3)) : Prop :=
  bc = .supp → ∀ ⦃f⦄, Input bc D t u k f →
    ∀ x ∈ slab (Icc t u), x.tail ∉ A → d.ext f x = 0

variable {f g : X 4 → E} {r s : ℝ}

lemma input_cyl (h : CylReg k bc D t u f) : Input bc D t u k f :=
  ⟨h.smooth, fun e => Or.inl (h.supported e)⟩

lemma input_zero : Input bc D t u k (0 : X 4 → E) :=
  ⟨fun _ _ => contDiffAt_const, fun _ => Or.inl (fun _ _ => rfl)⟩

lemma cons_cyl (hr : r ∈ Icc t u) {x} (hx : x ∈ D) : X.cons r x ∈ cyl D t u := by
  simp only [cyl, mem_ofPred_eq, X.cons_zero, X.tail_cons]; exact ⟨hr, hx⟩

lemma cons_slab (hr : r ∈ Icc t u) (x : X 3) : X.cons r x ∈ slab (Icc t u) :=
  hr

namespace Device
variable (d : Device bc D t u k E)

lemma match_slice (hf : Input bc D t u k f) (hg : Input bc D t u k g)
    (hr : r ∈ Icc t u) (hs : s ∈ Icc t u) {j} (hj : j ≤ (k : ℕ∞))
    (he : ∀ w : List (Fin 4), w.length ≤ j → ∀ x ∈ D,
      pds w f (X.cons r x) = pds w g (X.cons s x)) :
    ∀ w : List (Fin 4), w.length ≤ j → ∀ x,
      pds w (d.ext f) (X.cons r x) = pds w (d.ext g) (X.cons s x) := by
  have h : Close D f g r s j 0 := by intro w hw x hx; rw [he w hw x hx]; simp
  intro w hw x
  simpa [sub_eq_zero] using d.compare hf hg hr hs hj le_rfl h w hw x trivial

lemma seam (hlt : t < u) (hf : Input bc D t u k f)
    {j} (hj : j ≤ (k : ℕ∞)) (hs : JetsSeam j D t u f) :
    JetsSeam j univ t u (d.ext f) :=
  fun w hw x _ => d.match_slice hf hf (left_mem_Icc.mpr hlt.le)
    (right_mem_Icc.mpr hlt.le) hj hs w hw x

lemma vanish (hf : Input bc D t u k f) (hr : r ∈ Icc t u)
    (he : ∀ x ∈ D, f (X.cons r x) = 0) (x) : d.ext f (X.cons r x) = 0 := by
  have e := d.match_slice hf input_zero hr hr (j := 0) bot_le ?_ [] le_rfl x
  · rw [d.zero] at e; exact e
  · intro w hw x hx
    obtain rfl : w = [] := by simpa using hw
    exact he x hx

lemma compare_slab (hf : Input bc D t u k f) (hg : Input bc D t u k g)
    {B} (hB : 0 ≤ B)
    (hb : ∀ w : List (Fin 4), w.length ≤ (k : ℕ∞) →
      ∀ x ∈ cyl D t u, ‖pds w f x - pds w g x‖ ≤ B)
    (w : List (Fin 4)) (hw : w.length ≤ (k : ℕ∞)) (x) (hx : x ∈ slab (Icc t u)) :
    ‖pds w (d.ext f) x - pds w (d.ext g) x‖ ≤ d.cost * B := by
  rw [← X.cons_tail x]
  exact d.compare hf hg hx hx le_rfl hB (fun v hv _ hy => hb v hv _ (cons_cyl hx hy))
    w hw _ trivial

lemma bound (hf : Input bc D t u k f) {B} (hB : 0 ≤ B) (hb : JetsBd k f (cyl D t u) B) :
    JetsBd k (d.ext f) (slab (Icc t u)) (d.cost * B) := by
  refine ⟨d.reg hf, fun w hw x hx => ?_⟩
  have e := d.compare_slab hf input_zero hB ?_ w hw x hx
  · rwa [d.zero, Pi.zero_def, pds_zero, sub_zero] at e
  · intro v hv y hy
    rw [Pi.zero_def, pds_zero, sub_zero]
    exact hb.bound v hv y hy

lemma conv (hd : CylDomain D)
    {f : ℋ (X 4 → E)} (hf : Ev (Input bc D t u k f)) (hg : Input bc D t u k g)
    (c : JetsCv k (cyl D t u) f g) :
    JetsCv k (slab (Icc t u)) (d.ext f) (d.ext g) := by
  intro x hx y hy cy
  have hx' := Ev.and_iff.mpr ⟨hf, hx⟩
  have reg := d.reg hg y hy
  refine ⟨UCAt.of_ev (hx'.mono fun ⟨hf, hx⟩ => d.reg hf _ hx), reg, fun w hw => ?_⟩
  have cp := cy.post (reg.pds w (l := 0) (by rwa [zero_add])).continuousAt
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ := div_pos (half_pos hε) d.pos
  have b : Ev (∀ v : List (Fin 4), v.length ≤ k → ∀ z ∈ cyl D t u,
      ‖pds v f z - pds v g z‖ ≤ ε/2 / d.cost) := by
    refine Ev.forall_words fun v hv => Ev.forall_imp.mpr fun z hz => ?_
    obtain ⟨p, hp, cz⟩ := exists_cv_mem (hd.compact_cyl t u) hz
    have cv := (c z hz p hp cz).cv v (Nat.cast_le.mpr hv)
    have cg := cz.post ((hg.reg _ hp).pds v (l := 0) (by simpa)).continuousAt
    exact (cv.sub cg).norm.eventually (ge_mem_nhds (by simpa))
  evt [hx', b, Metric.tendsto_nhds.mp cp _ (half_pos hε)] with h b hb
  have bd := d.compare_slab h.1 hg hδ.le (fun v hv => b v (Nat.cast_le.mp hv)) w hw _ h.2
  rw [mul_div_cancel₀ _ d.pos.ne', ← dist_eq_norm] at bd
  exact (dist_triangle ..).trans_lt ((add_lt_add_of_le_of_lt bd hb).trans_eq (add_halves _))

end Device

def Confined (d : Device bc D t u k E) (K : Set (X 3)) : Prop :=
  ∀ f, Input bc D t u k f → ∀ x, x.tail ∉ K → d.ext f x = 0

/-! ## Restriction case -/

open Spatial in
lemma out [CompleteSpace E] (hd : CylDomain D) (hk : D ⊆ interior K) :
    ∃ d : Device .out D t u k E, Confined d K := by
  obtain ⟨R, S⟩ := hd.lip.ckCones hd.compact.isBounded
  obtain ⟨ε, hε, near⟩ := hd.compact.exists_cthickening_subset_open isOpen_interior hk
  have radius : min ε R ∈ Ioc 0 R := ⟨lt_min hε S.apos, min_le_right ..⟩
  replace S := S.mono Subset.rfl radius radius
  obtain ⟨C, hC⟩ := ((finite_Iic k).image fun i => ‖S.ckCLM i E‖).bddAbove
  have cost (n) (hn : n ≤ k) : ‖S.ckCLM n E‖ ≤ max C 1 :=
    (hC (mem_image_of_mem _ hn)).trans (le_max_left ..)
  have reg {f : X 4 → E} (hf : Input .out D t u k f) {s} (hs : s ∈ Icc t u) :
      Reg D k f s := fun _ hx => hf.reg _ (cons_cyl hs hx)
  refine ⟨{
    ext := fun f => Spatial.jet S f []
    cost := max C 1
    pos := lt_max_of_lt_right zero_lt_one
    reg := ?_
    eq := ?_
    zero := ?_
    compare := ?_
  }, ?_⟩
  · intro f hf x hx
    rw [← X.cons_tail x]
    exact (joint hd S (reg hf hx) _).1
  · intro f hf x hx
    change (draw S 0 f _).val _ = _
    rw [value hd S ((reg hf hx.1).lower (Nat.zero_le _)), S.ckExtend_eqOn _ (subset_closure hx.2)]
    exact congrArg f (X.cons_tail x)
  · funext x
    change (draw S 0 0 _).val _ = 0
    rw [value hd S (f := 0) (fun _ _ => contDiffAt_const),
      show slice (0 : X 4 → E) (x 0) = 0 from rfl, S.ckExtend_zero]
    rfl
  · intro f g hf hg r s hr hs j hj B hB close w hw y _
    -- Slice comparison: CK operator norm applied to the difference of the two
    -- carried slices (of a time partial). CK norm computed on interior.
    have hw' : w.length ≤ k := by exact_mod_cast hw.trans hj
    rw [(joint hd S (reg hf hr) _).2 w hw',
      (joint hd S (reg hg hs) _).2 w hw']
    simp only [Spatial.jet, X.cons_zero, X.tail_cons]
    have len : (space w).length + (time w).length ≤ k := by rwa [length]
    have rf := (reg hf hr).derivs _ len
    have rg := (reg hg hs).derivs _ len
    rw [← dist_eq_norm]
    refine (CKSpace.dist_jet_le ..).trans ?_
    rw [draw, draw, dist_eq_norm, ← map_sub]
    refine ((S.ckCLM _ E).le_opNorm _).trans (mul_le_mul (cost _ (le_self_add.trans len))
      ?_ (norm_nonneg _) (by positivity))
    apply CKSpace.norm_le_of_interior _ hB
    intro v hv x hx
    rw [CKSpace.jet_sub, Pi.sub_apply, Pi.sub_apply, rf.carries hd v hv hx, rg.carries hd v hv hx,
      ← pds_append, ← pds_append]
    refine close _ (le_trans ?_ hw) _ (interior_subset hx)
    rw [List.length_append, List.length_map]
    exact_mod_cast (Nat.add_le_add_right hv _).trans (length w).le
  · intro f _ x hx
    change (draw S 0 f _).val _ = 0
    rw [draw, S.ckCLM_val]
    apply S.ckExtend_vanish
    intro y hy
    rw [dist_comm]
    exact lt_of_not_ge fun h => hx (interior_subset (near
      (Metric.mem_cthickening_of_dist_le _ _ _ _ hy (h.trans (min_le_left ..)))))

/-! ## Support case -/

lemma single (hd : CylDomain D) (hk : D ⊆ interior K) (f : X 4 → E)
    (hf : Input .supp D t u k f) :
    ∃ g : X 4 → E, (f = 0 → g = 0) ∧
      COn k g (slab (Icc t u)) ∧ EqOn g f (cyl D t u) ∧
      EqOn g 0 (cyl Dᶜ t u) ∧ ∀ x, x.tail ∉ K → g x = 0 := by
  -- Smooth spatial zero extension via a spacetime cutoff, valid for both
  -- alternatives in Input.supp.
  let A := closure ({x | f x ≠ 0} ∩ cyl D t u)
  have sub : A ⊆ cyl D t u := closure_minimal inter_subset_right (hd.compact_cyl t u).isClosed
  obtain ⟨V, hv, hvA, hz⟩ : ∃ V, IsOpen V ∧ A ⊆ V ∧ EqOn f 0 (V ∩ cyl Dᶜ t u) := by
    rcases hf.supp rfl with h | h
    · exact ⟨univ, isOpen_univ, subset_univ _, fun _ hx => h _ hx.2⟩
    · exact ⟨_, isOpen_interior, h, fun _ hx => (hx.2.2 (interior_subset hx.1).2).elim⟩
  have ho : IsOpen {x | CAt k f x} :=
    isOpen_iff_mem_nhds.mpr fun _ hx => CAt.ev_nat hx
  obtain ⟨w, c, b, e, _⟩ := cutoff_closed (K := A) isClosed_closure
    ((hv.inter ho).inter (isOpen_interior.preimage X.continuous_tail))
    (fun _ hx => ⟨⟨hvA hx, hf.reg _ (sub hx)⟩, hk (sub hx).2⟩)
  refine ⟨fun x => w x • f x, fun h => funext fun x => by simp [h],
    fun x _ => ?_, ?_, ?_, ?_⟩
  · by_cases h : x ∈ tsupport w
    · have cw : CAt ⊤ w x := c.contDiffAt
      exact (cw.lower le_top).smul (b h).1.2
    · exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.mp h).mono fun y hy => by simp [hy])
  · intro x hx
    by_cases h : f x = 0
    · simp [h]
    · simp [(e _ (subset_closure ⟨h, hx⟩)).self_of_nhds]
  · intro x hx
    by_cases h : w x = 0
    · simp [h]
    · simp [hz ⟨(b (subset_closure h)).1.1, hx⟩]
  · intro x hx
    by_cases h : w x = 0
    · simp [h]
    · exact (hx (interior_subset (b (subset_closure h)).2)).elim

lemma create [CompleteSpace E] (hd : CylDomain D) (hlt : t < u)
    (bc : Boundary) (k : ℕ) (hk : D ⊆ interior K) :
    ∃ d : Device bc D t u k E, Confined d K ∧ Support d D := by
  cases bc with
  | out =>
    obtain ⟨d, h⟩ := out (t := t) (u := u) (k := k) (E := E) hd hk
    exact ⟨d, h, fun e => by cases e⟩
  | supp =>
    choose! L h0 h using single (t := t) (u := u) (k := k) (E := E) hd hk
    refine ⟨{
      ext := L
      cost := 1
      pos := zero_lt_one
      reg := fun hf => (h _ hf).1
      eq := fun hf => (h _ hf).2.1
      zero := h0 _ input_zero rfl
      compare := ?_
    }, fun f hf => (h f hf).2.2.2, fun _ _ hf x hx hn => (h _ hf).2.2.1 ⟨hx, hn⟩⟩
    intro f g hf hg r s hr hs j hj B hB close w hw y _
    rw [one_mul]
    by_cases hy : y ∈ D
    · have e {f} (hf : Input .supp D t u k f) :=
        pds_equal (hd.uniqueDiffOn_cyl hlt) (fun x hx => (h _ hf).1 x hx.1)
          hf.reg (h _ hf).2.1 (hw.trans hj)
      rw [e hf (cons_cyl hr hy), e hg (cons_cyl hs hy)]
      exact close w hw _ hy
    · have e {f} (hf : Input .supp D t u k f) :=
        pds_equal (g := fun _ => 0) (unique hd.compact.isClosed.isOpen_compl.uniqueDiffOn hlt)
          (fun x hx => (h _ hf).1 x hx.1) (fun _ _ => contDiffAt_const)
          (h _ hf).2.2.1 (hw.trans hj)
      rw [e hf (cons_cyl hr hy), e hg (cons_cyl hs hy), pds_zero, pds_zero]
      simpa

/-! ## Periodization -/

def Rolls (d : Device bc D t u k E) :=
  ∀ f r, Per (slice (d.ext f) r)

open scoped Real in
open Torus.Fold in
lemma tor_device [CompleteSpace E] (hd : CylDomain D) (hlt : t < u)
    (bc : Boundary) (k : ℕ) :
    ∃ d : Device bc D t u k E, Rolls d ∧ Support d (orbit D) := by
  have ev : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ x ∈ D, ‖x‖ < π - δ := by
    refine hd.compact.eventually_forall_of_forall_eventually fun x hx =>
      (isOpen_lt continuous_snd.norm (continuous_const.sub continuous_fst)).mem_nhds ?_
    simpa [interior_cube] using hd.cube hx
  obtain ⟨δ, hdδ, hδ⟩ := ((ev.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    (eventually_mem_nhdsWithin)).exists
  obtain ⟨d, conf, supp⟩ := create (E := E) hd hlt bc k (K := {x | ‖x‖ < π - δ})
    (by rw [(isOpen_lt continuous_norm continuous_const).interior_eq]; exact hdδ)
  have he {f} (hf : Input bc D t u k f) :=
    comp_space_near hδ (fun x hx => conf f hf x (not_lt.mpr hx.1))
  refine ⟨{
    ext := fun f => d.ext f ∘ space
    cost := d.cost
    pos := d.pos
    reg := ?_
    eq := ?_
    zero := by rw [d.zero]; rfl
    compare := ?_
  }, ?_, ?_⟩
  · intro f hf x hx
    have a := d.reg hf (space x) (by simpa [slab, space_head])
    exact (a.comp (f := (· + X.cons 0 (step (wind x.tail)))) x
      (contDiffAt_id.add contDiffAt_const)).congr_of_eventuallyEq (he hf x)
  · intro f hf x hx
    rw [Function.comp_apply, space_of_mem (interior_subset (hd.cube hx.2))]
    exact d.eq hf hx
  · intro f g hf hg r s hr hs j hj B hB close w hw y _
    have e {f} (hf : Input bc D t u k f) (r) :
        pds w (d.ext f ∘ space) (X.cons r y) = pds w (d.ext f) (X.cons r (rep y)) := by
      rw [pds_congr _ (he hf _), pds_comp_add_right, ← space_cons]
      rfl
    rw [e hf, e hg]
    exact d.compare hf hg hr hs hj hB close w hw _ trivial
  · intro f r x n
    change d.ext f (space _) = d.ext f (space _)
    rw [space_cons, space_cons, per_rep x n]
  · intro e f hf x hx hn
    change d.ext f (space x) = 0
    apply supp e hf _ (by simpa [slab, space_head])
    rw [space_tail]
    exact fun h => hn ⟨_, h⟩

end Ext

-- end internal

open Ext -- internal

section
variable [CompleteSpace E]

/-- Spatially periodic extension, with jets controlled uniformly. -/
public theorem CylDomain.extend (hd : CylDomain D) (hlt : t < u) (bc : Boundary) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : X 4 → E, CylReg k bc D t u f →
    ∃ g : X 4 → E,
      COn k g (slab (Icc t u)) ∧
      EqOn g f (cyl D t u) ∧
      (∀ t, Per (slice g t)) ∧
      (bc = .supp → ∀ x ∈ slab (Icc t u), x.tail ∉ orbit D → g x = 0) ∧
      (∀ B ≥ 0, JetsBd k f (cyl D t u) B →
        JetsBd k g (slab (Icc t u)) (C*B)) ∧
      (∀ j : ℕ∞, j ≤ k → JetsSeam j D t u f → JetsSeam j univ t u g) := /-impl-/ by
  obtain ⟨d, p, s⟩ := tor_device (E := E) hd hlt bc k
  refine ⟨_, d.pos, fun f h => ?_⟩
  have i := input_cyl h
  exact ⟨d.ext f, d.reg i, d.eq i, p f, fun e => s e i, fun _ => d.bound i,
    fun _ => d.seam hlt i⟩

end

/-! ## Chaining slabs

To paste cylinder solutions, first use the device to get whole-space
matching. Work simultaneously for bi-infinite chains, positive
chains and negative chains. Patch using a locally finite cover by
translated tiles; continue the terminal piece off the end of a
one-sided chain.
-/

-- begin internal

namespace Ext

lemma patch {J : Type} (S : J → Set (X 4)) (f : J → X 4 → E) (k : ℕ∞)
    (cover : ∀ x, ∃ j, x ∈ S j)
    (fin : LocallyFinite S) (cl : ∀ j, IsClosed (S j))
    (eq : ∀ x i j, x ∈ S i → x ∈ S j → ∀ w : List (Fin 4), w.length ≤ k →
      pds w (f i) x = pds w (f j) x) :
    ∃ g : X 4 → E, (∀ j, EqOn g (f j) (S j)) ∧
      ∀ x, (∀ j, x ∈ S j → CAt k (f j) x) → CAt k g x := by
  choose a ha using cover
  let g x := f (a x) x
  have e (j) : EqOn g (f j) (S j) :=
    fun x hx => eq x _ j (ha x) hx [] bot_le
  refine ⟨g, e, fun x hx => CAt.of_nat fun n hn => ?_⟩
  have shr := fin.eventually_subset cl
  have r : ∀ᶠ y in 𝓝 x, ∀ j, x ∈ S j → CAt n (f j) y :=
    (eventually_all_finite (fin.point_finite x)).mpr fun j hj => ((hx j hj).lower hn).ev_nat
  obtain ⟨U, hU, ho, m⟩ := mem_nhds_iff.mp ((shr x).and r)
  exact (paste_jets (P := fun y j => y ∈ S j) ho (fun y _ => ⟨_, ha y⟩)
    (fun y _ => (shr y).mono fun _ h _ hj => h hj)
    (fun _ hy _ h => (hU hy).2 _ ((hU hy).1 h))
    (fun _ _ _ hj => e _ hj)
    (fun _ _ _ _ hi hj w hw => eq _ _ _ hi hj w ((Nat.cast_le.mpr hw).trans hn))
    (fun _ _ => fin.point_finite _)).1 x m

def shift (t u : ℝ) (i : ℤ) : X 4 :=
  X.cons (i*(u-t)) 0

def start (t u : ℝ) (i : ℤ) := t + i*(u-t)

def tile (t u : ℝ) (i : ℤ) :=
  slab (Icc (start t u i) (start t u (i+1)))

variable {i j : ℤ} {x : X 4}

lemma shift_add (i j) : shift t u (i+j) = shift t u i + shift t u j := by
  simp [shift, ← X.cons_add, add_mul]

lemma tail_sub (x i) : (x - shift t u i).tail = x.tail := by
  simp [shift]

lemma next (i) : start t u (i+1) = u + i*(u-t) := by
  unfold start; push_cast; ring

lemma sub_iff : x - shift t u i ∈ slab (Icc t u) ↔ x ∈ tile t u i := by
  unfold tile
  rw [next]
  exact and_congr le_sub_iff_add_le sub_le_iff_le_add

section
variable (hlt : t < u)
include hlt

lemma cover (x) : ∃ i, x ∈ tile t u i := by
  obtain ⟨i, hi, _⟩ := existsUnique_sub_zsmul_mem_Ico (sub_pos.mpr hlt) (x 0) t
  rw [add_sub_cancel, zsmul_eq_mul] at hi
  exact ⟨i, sub_iff.mp ⟨hi.1, hi.2.le⟩⟩

lemma localTiles : LocallyFinite (tile t u) := by
  unfold tile; simp only [next]
  apply LocallyFinite.preimage_continuous _ (continuous_apply 0)
  apply locallyFinite_Icc_of_tendsto
  · exact tendsto_atTop_add_const_left _ t
      (tendsto_intCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hlt))
  · exact tendsto_atBot_add_const_left _ u
      (Tendsto.atBot_mul_const (sub_pos.mpr hlt) (tendsto_atBot.mpr fun b =>
        (eventually_le_atBot ⌊b⌋).mono fun i h =>
        (Int.cast_le.mpr h).trans (Int.floor_le b)))

lemma mono : StrictMono (start t u) := fun _ _ h =>
  add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast h) (sub_pos.mpr hlt)) _

lemma touch (h : i < j) (hi : x ∈ tile t u i) (hj : x ∈ tile t u j) :
    j = i+1 ∧ x 0 = start t u (i+1) := by
  have lo : i+1 ≤ j := by omega
  obtain rfl := le_antisymm ((mono hlt).le_iff_le.mp (hj.1.trans hi.2)) lo
  exact ⟨rfl, le_antisymm hi.2 hj.1⟩

lemma right (hx : t ≤ x 0) : ∃ i ∈ Ici (0 : ℤ), x ∈ tile t u i := by
  rcases hx.eq_or_lt with eq | lt
  · exact ⟨0, le_refl (0 : ℤ), by simpa [tile, next, start, slab, ← eq] using hlt.le⟩
  obtain ⟨i, hi⟩ := cover hlt x
  have : 0 < i+1 := (mono hlt).lt_iff_lt.mp (by simpa [start] using lt.trans_le hi.2)
  exact ⟨i, (show 0 ≤ i by omega), hi⟩

lemma left (hx : x 0 ≤ u) : ∃ i ∈ Iic (0 : ℤ), x ∈ tile t u i := by
  rcases hx.eq_or_lt with eq | lt
  · exact ⟨0, le_refl (0 : ℤ), by simpa [tile, next, start, slab, eq] using hlt.le⟩
  obtain ⟨i, hi⟩ := cover hlt x
  have : i < 0+1 := (mono hlt).lt_iff_lt.mp (by rw [next]; simpa using hi.1.trans_lt lt)
  exact ⟨i, (show i ≤ 0 by omega), hi⟩

lemma touch_shift (h : i < j) (hi : x ∈ tile t u i) (hj : x ∈ tile t u j) :
    j = i+1 ∧ x - shift t u i = X.cons u x.tail ∧
      x - shift t u j = X.cons t x.tail := by
  obtain ⟨rfl, e⟩ := touch hlt h hi hj
  have eq (n : ℤ) : x - shift t u n =
      X.cons (start t u (i+1) - n*(u-t)) x.tail := by
    simpa [← e, shift] using (X.cons_sub (x 0) (n*(u-t)) x.tail 0).symm
  exact ⟨rfl, by rw [eq, next, add_sub_cancel_right], by rw [eq, start, add_sub_cancel_right]⟩

theorem paste {J : Set ℤ}
    (end₀ : ∀ i ∈ J, ∀ j ∉ J, (i+1 = j ∨ j+1 = i) → i = 0)
    {k : ℕ∞} {f : ℤ → X 4 → E}
    (reg : ∀ i ∈ J, COn k (f i) (slab (Icc t u)))
    (seam : ∀ i ∈ J, i+1 ∈ J → ∀ w : List (Fin 4), w.length ≤ k →
      ∀ y, pds w (f i) (X.cons u y) = pds w (f (i+1)) (X.cons t y)) :
    ∃ g : X 4 → E,
      (∀ i ∈ J, ∀ x ∈ tile t u i, CAt k g x ∧ g x = f i (x - shift t u i)) ∧
      (J = univ → ∀ n, Function.Periodic f n → Function.Periodic g (shift t u n)) := by
  classical
  let F i x := f i (x - shift t u i)
  let H i := if i ∈ J then F i else F 0
  have on {i} (hi : i ∈ J) : H i = F i := ite_eq_left hi
  have edge {x i j} (xi : x ∈ tile t u i) (xj : x ∈ tile t u j) (hj : j ∉ J) :
      H i = H j := by
    simp only [H, ite_eq_right hj]
    split_ifs with hi
    · rw [end₀ i hi j hj]
      rcases (ne_of_mem_of_not_mem hi hj).lt_or_gt with h | h
      · exact Or.inl (touch hlt h xi xj).1.symm
      · exact Or.inr (touch hlt h xj xi).1.symm
    · rfl
  have proper {x i} (xi : x ∈ tile t u i) (hi : i ∈ J) : CAt k (H i) x := by
    rw [on hi]
    exact (reg i hi _ (sub_iff.mpr xi)).comp (f := (· - shift t u i)) x
      (contDiffAt_id.sub contDiffAt_const)
  have ordered {x i j} (xi : x ∈ tile t u i) (xj : x ∈ tile t u j)
      {w : List (Fin 4)} (hw : w.length ≤ k) (h : i ≤ j) :
      pds w (H i) x = pds w (H j) x := by
    by_cases hi : i ∈ J
    swap; · rw [edge xj xi hi]
    by_cases hj : j ∈ J
    swap; · rw [edge xi xj hj]
    rcases h.eq_or_lt with rfl | lt
    · rfl
    have e (i) : pds w (F i) x = pds w (f i) (x - shift t u i) := by
      unfold F
      simp only [sub_eq_add_neg, pds_comp_add_right]
    obtain ⟨rfl, l, r⟩ := touch_shift hlt lt xi xj
    rw [on hi, on hj, e, e, l, r]
    exact seam i hi hj w hw _
  obtain ⟨g, eq, smooth⟩ := patch (tile t u) H k (cover hlt) (localTiles hlt)
    (fun _ => isClosed_Icc.preimage (continuous_apply 0))
    (fun _ i j xi xj _ hw =>
      (le_total i j).elim (ordered xi xj hw) (fun h => (ordered xj xi hw h).symm))
  have copy {x i} (hi : i ∈ J) (xi : x ∈ tile t u i) : g x = f i (x - shift t u i) := by
    rw [eq i xi, on hi]
  refine ⟨g, fun i hi x xi => ⟨smooth x ?_, copy hi xi⟩, ?_⟩
  · intro j xj
    by_cases hj : j ∈ J
    · exact proper xj hj
    · rw [← edge xi xj hj]; exact proper xi hi
  · rintro rfl n hp x
    obtain ⟨i, xi⟩ := cover hlt x
    have m : x + shift t u n ∈ tile t u (i+n) := by
      rwa [← sub_iff, shift_add, add_sub_add_right_eq_sub, sub_iff]
    rw [copy trivial m, copy trivial xi, hp i, shift_add, add_sub_add_right_eq_sub]

theorem chain [CompleteSpace E] {J : Set ℤ} {I : Set ℝ}
    (end₀ : ∀ i ∈ J, ∀ j ∉ J, (i+1 = j ∨ j+1 = i) → i = 0)
    (cov : ∀ x ∈ slab I, ∃ i ∈ J, x ∈ tile t u i)
    (hd : CylDomain D) {k : ℕ} {h : ℤ → X 4 → E}
    (hr : ∀ i ∈ J, CylReg k bc D t u (h i))
    (hs : ∀ i ∈ J, i+1 ∈ J → ∀ w : List (Fin 4), w.length ≤ k → ∀ x ∈ D,
      pds w (h i) (X.cons u x) = pds w (h (i+1)) (X.cons t x)) :
    ∃ g : X 4 → E,
      COn k g (slab I) ∧
      (∀ i ∈ J, ∀ z ∈ cyl D t u, g (z + shift t u i) = h i z) ∧
      (bc = .supp → ∀ z ∈ slab I, z.tail ∉ D → g z = 0) ∧
      (J = univ → ∀ n, Function.Periodic h n → Function.Periodic g (shift t u n)) := by
  obtain ⟨d, _, supp⟩ := create (E := E) hd hlt bc k (K := univ) (by simp)
  have hh {i} (hi : i ∈ J) := input_cyl (hr i hi)
  obtain ⟨g, piece, per⟩ := paste hlt end₀ (fun _ hi => d.reg (hh hi))
    (fun i hi hj => d.match_slice (hh hi) (hh hj) (right_mem_Icc.mpr hlt.le)
      (left_mem_Icc.mpr hlt.le) le_rfl (fun w hw => hs i hi hj w (by exact_mod_cast hw)))
  refine ⟨g, ?_, ?_, ?_, fun e n hp => per e n (fun i => congrArg d.ext (hp i))⟩
  · intro x hx
    obtain ⟨i, hi, xi⟩ := cov x hx
    exact (piece i hi _ xi).1
  · intro i hi x hx
    rw [(piece i hi _ (sub_iff.mp (by rw [add_sub_cancel_right]; exact hx.1))).2,
      add_sub_cancel_right]
    exact d.eq (hh hi) hx
  · intro e x hx hn
    obtain ⟨i, hi, xi⟩ := cov x hx
    rw [(piece i hi _ xi).2]
    exact supp e (hh hi) _ (sub_iff.mpr xi) (by rwa [tail_sub])

end

lemma shift_zero : shift t u 0 = 0 := by simp [shift]
lemma shift_one : shift t u 1 = X.cons (u-t) 0 := by simp [shift]

end Ext

-- end internal

section
variable {k : ℕ∞} {f : X 4 → E}

/-- Repetition at the seam on a whole slab. -/
public theorem periodic_of_seam (hlt : t < u)
    (hf : COn k f (slab (Icc t u))) (hs : JetsSeam k univ t u f) :
    ∃ g : X 4 → E, ContDiff ℝ k g ∧ EqOn g f (slab (Icc t u)) ∧
      Function.Periodic g (X.cons (u-t) 0) := /-impl-/ by
  obtain ⟨g, e, p⟩ := paste hlt (J := univ) (by simp)
    (f := fun _ => f) (fun _ _ => hf)
    (fun _ _ _ w hw x => (hs w hw x trivial).symm)
  refine ⟨g, contDiff_iff_contDiffAt.mpr (fun x => ?_), fun x hx => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := cover hlt x; exact (e i trivial x hi).1
  · rw [(e 0 trivial x (sub_iff.mp (by rwa [shift_zero, sub_zero]))).2, shift_zero, sub_zero]
  · simpa only [shift_one] using p rfl 1 (fun _ => rfl)

variable [CompleteSpace E]

/-- Cylinder gluing along a chain. -/
public theorem CylDomain.glue (hd : CylDomain D) (hlt : t < u)
    {k : ℕ} {h : ℤ → X 4 → E} (hr : ∀ i, CylReg k bc D t u (h i))
    (hs : ∀ (i : ℤ) (w : List (Fin 4)), w.length ≤ k → ∀ x ∈ D,
      pds w (h i) (X.cons u x) = pds w (h (i+1)) (X.cons t x)) :
    ∃ g : X 4 → E, (∀ a b, CylReg k bc D a b g) ∧
      (∀ i : ℤ, ∀ z ∈ cyl D t u, g (z + X.cons (i*(u-t)) 0) = h i z) ∧
      ∀ n : ℤ, Function.Periodic h n →
        Function.Periodic g (X.cons (n*(u-t)) 0) := /-impl-/ by
  have cov : ∀ x ∈ slab univ, ∃ i ∈ @univ ℤ, x ∈ tile t u i := by simpa using fun x _ => cover hlt x
  obtain ⟨g, r, e, s, p⟩ := chain hlt (J := univ) (by simp) cov hd
    (fun i _ => hr i) (fun i _ _ => hs i)
  exact ⟨g, fun _ _ => ⟨fun x _ => r x trivial, fun b x hx => s b x trivial hx.2⟩,
    fun i => e i trivial, p rfl⟩

/-- Cylinder gluing along a forward chain. -/
public theorem CylDomain.glue_nat (hd : CylDomain D) (hlt : t < u)
    {k : ℕ} {h : ℕ → X 4 → E} (hr : ∀ i, CylReg k bc D t u (h i))
    (hs : ∀ (i : ℕ) (w : List (Fin 4)), w.length ≤ k → ∀ x ∈ D,
      pds w (h i) (X.cons u x) = pds w (h (i+1)) (X.cons t x)) :
    ∃ g : X 4 → E, COn k g (slab (Ici t)) ∧
      (∀ i : ℕ, ∀ z ∈ cyl D t u, g (z + X.cons (i*(u-t)) 0) = h i z) ∧
      (bc = .supp → ∀ z ∈ slab (Ici t), z.tail ∉ D → g z = 0) := /-impl-/ by
  obtain ⟨g, r, e, s, _⟩ := chain hlt (by simp; omega)
    (I := Ici t) (fun _ => right hlt) hd
    (h := fun i => h i.toNat) (fun i _ => hr _) (by
      intro i hi _ w hw x hx
      rw [Int.toNat_add hi (by decide)]
      exact hs _ w hw x hx)
  refine ⟨g, r, fun i z hz => ?_, s⟩
  simpa [shift] using e i (Int.natCast_nonneg _) z hz

/-- Cylinder gluing along a backward chain. -/
public theorem CylDomain.glue_rev (hd : CylDomain D) (hlt : t < u)
    {k : ℕ} {h : ℕ → X 4 → E} (hr : ∀ i, CylReg k bc D t u (h i))
    (hs : ∀ (i : ℕ) (w : List (Fin 4)), w.length ≤ k → ∀ x ∈ D,
      pds w (h (i+1)) (X.cons u x) = pds w (h i) (X.cons t x)) :
    ∃ g : X 4 → E, COn k g (slab (Iic u)) ∧
      (∀ i : ℕ, ∀ z ∈ cyl D t u, g (z + X.cons (i*(t-u)) 0) = h i z) ∧
      (bc = .supp → ∀ z ∈ slab (Iic u), z.tail ∉ D → g z = 0) := /-impl-/ by
  obtain ⟨g, r, e, s, _⟩ := chain hlt (by simp; omega)
    (I := Iic u) (fun _ => left hlt) hd
    (h := fun i => h (-i).toNat) (fun i _ => hr _) (by
      intro i _ hj w hw x hx
      rw [show (-i).toNat = (-(i+1)).toNat+1 by simp at hj; omega]
      exact hs _ w hw x hx)
  refine ⟨g, r, fun i z hz => ?_, s⟩
  simpa [shift, neg_mul, ← mul_neg] using e (-i) (by simp) z hz

/-- Cylinder gluing. -/
public theorem CylReg.periodic {k : ℕ} (h : CylReg k bc D t u f)
    (hd : CylDomain D) (hlt : t < u) (hs : JetsSeam k D t u f) :
    ∃ g : X 4 → E, CylReg k bc D t u g ∧ EqOn g f (cyl D t u) ∧
      Function.Periodic g (X.cons (u-t) 0) := /-impl-/ by
  obtain ⟨g, r, e, p⟩ := hd.glue hlt (fun _ => h)
    (fun _ w hw x hx => (hs w (by exact_mod_cast hw) x hx).symm)
  refine ⟨g, r t u, fun x hx => ?_, ?_⟩
  · simpa using e 0 x hx
  · simpa using p 1 (fun _ => rfl)

end

/-! ## Barrier lifts to periodic copies -/

-- begin internal

namespace Ext

lemma orbit_closure (hd : CylDomain D) : closure (cell D) = orbit D := by
  have b := hd.compact.isBounded.subset interior_subset
  rw [cell, closure_orbit b, hd.regular]

lemma edge (hd : CylDomain D) {x} (hx : x ∈ closure (cell (bc.side D)))
    (hn : x ∉ cell (bc.side D)) : x ∈ orbit D ∧ x ∉ cell D := by
  cases bc with
  | out =>
    rw [Boundary.side, orbit_closure hd] at hx
    exact ⟨hx, hn⟩
  | supp =>
    rw [Boundary.side, cell_outside] at hx hn
    rw [orbit_closure hd, notMem_compl_iff] at hn
    exact ⟨hn, closure_minimal (compl_subset_compl.mpr subset_closure)
      (isOpen_cell _).isClosed_compl hx⟩

lemma near (hd : CylDomain D) {x} (hx : x ∈ cell (bc.side D)) (hcube : x ∈ cube 3) :
    x ∈ if bc = .out then D else Dᶜ := by
  cases bc with
  | out =>
    rw [ite_eq_left rfl]
    exact interior_subset ((cell_inter_cube (hd.cube.trans interior_subset)).subset ⟨hx, hcube⟩)
  | supp =>
    rw [ite_eq_right (by decide)]
    rw [Boundary.side, cell_outside, orbit_closure hd] at hx
    exact fun h => hx (subset_orbit _ h)

end Ext

-- end internal

/-- Outflow via periodic copies of the barrier. -/
public theorem Boundary.Barrier.outflow {p q : X 4 → WP} (h : bc.Barrier p D t u)
    (hd : CylDomain D) (he : EqOn q p (cyl D t u))
    (hp : ∀ r ∈ Icc t u, Per (slice q r)) :
    Outflow q (Icc t u) (fun _ => bc.side D) := /-impl-/ by
  let s := slab (Icc t u)
  let T := tube (fun _ => bc.side D)
  have ho : IsOpen T := (isOpen_cell _).preimage X.continuous_tail
  refine Outflow.of_barrier (fun _ _ hx => mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx)) ?_
  intro x hx hc hn
  obtain ⟨⟨n, m⟩, nm⟩ := edge hd
    (MapsTo.closure (fun _ hy => hy.2) X.continuous_tail hc) hn
  let a := X.cons 0 (step n)
  have tail y : (y+a).tail = y.tail + step n := by simp [a]
  have time y : (y+a) 0 = y 0 := add_zero _
  have mx : x+a ∈ cyl D t u := ⟨by rwa [time], by rwa [tail]⟩
  have fx : x+a ∈ cyl (frontier D) t u :=
    ⟨mx.1, subset_closure mx.2, fun e => nm ⟨n, by rwa [← tail]⟩⟩
  have eq : q x = p (x+a) := by
    rw [← he mx]
    rw [← X.cons_tail x, ← X.cons_add, add_zero]
    exact (hp _ hx x.tail n).symm
  obtain ⟨g, dg, bd, pos⟩ := h _ fx
  refine ⟨fun y => g (y+a), dg.comp x (differentiableAt_id.add_const _), ?_, ?_⟩
  · have c : Tendsto (fun y => y+a) (𝓝[s ∩ T] x) (𝓝 (x+a)) :=
      (continuous_id'.add_const a).continuousAt.mono_left nhdsWithin_le_nhds
    refine (tendsto_nhdsWithin_iff.mpr ⟨c, ?_⟩).eventually bd
    filter_upwards [self_mem_nhdsWithin, c.xtail.eventually
      (mem_interior_iff_mem_nhds.mp (hd.cube mx.2))] with y hy hc
    refine ⟨by rw [time]; exact hy.1, near hd ?_ hc⟩
    rw [tail]
    exact (per_cell _).mem hy.2 n
  · rw [eq, fderiv_comp_add_right]
    exact pos

/-! ## Linear equations and blocks -/

-- begin internal

lemma clamp {ι : Type} [Fintype ι] {W : Set (X 4)} {a : LinearEq ι}
    (hs : IsCompact W) (ha : ContinuousOn a W) (hg : ∀ x ∈ W, (a x).p.Good)
    (k : ℕ) :
    ∃ P : Coeff ι → Coeff ι, (∀ y, CAt k P y) ∧ (∀ y, (P y).p.Good) ∧ EqOn (P ∘ a) a W ∧
      ∀ x ∈ W, ∀ᶠ y in 𝓝 (a x), y.p.Good → P y = y := by
  obtain ⟨f, r, g, n⟩ := WP.exists_clip_on (hs.image_of_continuousOn ha).isClosed
    contDiff_fst (by rintro _ ⟨_, hx, rfl⟩; exact hg _ hx)
  let P (y : Coeff ι) := (f y, y.2)
  have near x (hx : x ∈ W) : ∀ᶠ y in 𝓝 (a x), y.p.Good → P y = y :=
    (n _ ⟨x, hx, rfl⟩).mono fun _ h good => Prod.ext (h good.1) rfl
  exact ⟨P, fun _ => CAt.lower ((r.prodMk contDiff_snd).contDiffAt) le_top, g,
    fun x hx => (near x hx).self_of_nhds (hg _ hx), near⟩

-- end internal

variable {ι : Type} [Fintype ι]

/-- Extend a periodic linear equation from the fixed cylinder. -/
public theorem LinearEq.torify {ℓ : ℝ} {k : ℕ} (a : LinearEq ι)
    (hd : CylDomain D) (hℓ : 0 < ℓ) (hp : Function.Periodic a (X.cons ℓ 0))
    (hc : COn k a {z | z.tail ∈ D})
    (hg : ∀ z : X 4, z.tail ∈ D → (a z).p.Good) :
    ∃ b : LinearEq ι, EqOn b a {z | z.tail ∈ D} ∧ Function.Periodic b (X.cons ℓ 0) ∧
      ContDiff ℝ k b ∧ (∀ t, Per (slice b t)) ∧ ∀ z, (b z).p.Good := /-impl-/ by
  have hs : JetsSeam k D 0 ℓ a := by
    intro w _ x _
    rw [show X.cons ℓ x = X.cons 0 x + X.cons ℓ 0 by rw [← X.cons_add, zero_add, add_zero]]
    rw [hp.pds]
  have hr : CylReg k .out D 0 ℓ a := ⟨fun x hx => hc x hx.2, by intro e; cases e⟩
  obtain ⟨_, _, h⟩ := hd.extend (E := Coeff ι) hℓ .out k
  obtain ⟨g, rg, eq, per, _, _, s⟩ := h a hr
  obtain ⟨b, rb, eb, pb⟩ := periodic_of_seam hℓ rg (s _ le_rfl hs)
  rw [sub_zero] at pb
  obtain ⟨P, r, good, idP, _⟩ := clamp (hd.compact_cyl 0 ℓ) hr.smooth.continuousOn
    (fun _ hx => hg _ hx.2) k
  have cycle {f : LinearEq ι} (hf : Function.Periodic f (X.cons ℓ 0)) :
      Function.Periodic (slice f) ℓ :=
    fun t => funext fun x => by simpa [slice, ← X.cons_add] using hf (X.cons t x)
  have proj (t) : ∃ s ∈ Icc (0 : ℝ) ℓ, slice a t = slice a s ∧ slice b t = slice b s := by
    obtain ⟨i, hi, _⟩ := existsUnique_add_zsmul_mem_Ico hℓ t 0
    rw [zero_add] at hi
    exact ⟨_, Ico_subset_Icc_self hi, ((cycle hp).zsmul i t).symm, ((cycle pb).zsmul i t).symm⟩
  refine ⟨P ∘ b, ?_, fun x => congrArg P (pb x),
    contDiff_iff_contDiffAt.mpr (fun x => (r _).comp _ rb.contDiffAt), ?_, fun _ => good _⟩
  · intro x hx
    obtain ⟨s, hs, ha, hb⟩ := proj (x 0)
    rw [← X.cons_tail x]
    change P (slice b _ _) = slice a _ _
    rw [ha, hb]
    unfold slice
    rw [eb (cons_slab hs _), eq (cons_cyl hs hx)]
    exact idP (cons_cyl hs hx)
  · intro t x n
    obtain ⟨s, hs, _, hb⟩ := proj t
    have e : slice b t = slice g s := hb.trans (funext fun y => eb (cons_slab hs y))
    change P (slice b t _) = P (slice b t _)
    rw [e, per _ x n]

namespace LinearBlock

/-- Cylinder-to-torus extension. -/
public structure CylExt (k : ℕ∞) (bc : Boundary) (D : Set (X 3)) (t u : ℝ)
    (b c : LinearBlock ι) : Prop where
  agree : BlockMatch (cyl D t u) b c
  valid : c.Valid k (slab (Icc t u))
  per_eqn : ∀ t, Per (slice c.eqn t)
  per_act : ∀ f ∈ c.channels, ∀ t, Per (slice f.act t)
  supp_act : bc = .supp → ∀ f ∈ c.channels, ∀ x ∈ slab (Icc t u),
    x.tail ∉ orbit D → f.act x = 0
  outflow : Outflow c.eqn.wp (Icc t u) (fun _ => bc.side D)
  seam_eqn : ∀ j ≤ k, JetsSeam j D t u b.eqn → JetsSeam j univ t u c.eqn
  seam : ∀ j ≤ k, b.Seam j D t u → c.Seam j univ t u

variable {b : LinearBlock ι} {k : ℕ}

-- begin internal

section

lemma eq_input (h : b.CylValid k bc D t u) :
    Input .out D t u k b.eqn := ⟨h.eqnCD, by intro e; cases e⟩

lemma act_input (h : b.CylValid k bc D t u) {f} (hf : f ∈ b.channels) :
    Input bc D t u k f.act := ⟨(h.channels f hf).actCD, fun e => Or.inr (h.internal e f hf)⟩

variable (P : Coeff ι → Coeff ι) (d : Device .out D t u k (Coeff ι))
  (m : Device bc D t u k (ι → ℝ))

def ch (f : LF ι) : LF ι := ⟨f.sensor, m.ext f.act⟩

def make (b : LinearBlock ι) : LinearBlock ι :=
  ⟨P ∘ d.ext b.eqn, b.channels.map (ch m)⟩

lemma ch_valid {f : LF ι} (v : f.Valid k (cyl D t u))
    (i : Input bc D t u k f.act) : (ch m f).Valid k (slab (Icc t u)) := by
  refine ⟨v.sensorCD, v.sensorCompact, v.sensorSupp.trans
    (interior_mono (fun _ hx => hx.1)), m.reg i, fun x hx y hy ne => ?_⟩
  by_contra late
  apply ne
  rw [← X.cons_tail y]
  exact m.vanish i hy (fun _ hz => by
    by_contra nz
    have z := v.delay x hx _ (cons_cyl hy hz) nz
    exact late z) _

lemma sealed (r : ∀ y, CAt k P y) (good : ∀ y, (P y).p.Good)
    (pd : Rolls d) (pm : Rolls m) (supp : Support m (orbit D))
    (h : b.CylValid k bc D t u)
    (idP : EqOn (P ∘ b.eqn) b.eqn (cyl D t u)) :
    CylExt k bc D t u b (make P d m b) := by
  have i := eq_input h
  have e : EqOn (make P d m b).eqn b.eqn (cyl D t u) :=
    fun _ hx => (congrArg P (d.eq i hx)).trans (idP hx)
  have p (s) : Per (slice (make P d m b).eqn s) :=
    fun x n => congrArg P (pd _ _ x n)
  have seam {j} (hj : j ≤ (k : ℕ∞)) (hs : JetsSeam j D t u b.eqn) :
      JetsSeam j univ t u (make P d m b).eqn := by
    intro w hw x _
    -- Matching = CvJet for a constant sequence; compose with the smooth clamp.
    let f := d.ext b.eqn
    have cv : CvJet j f (X.cons t x) f (X.cons u x) := by
      have a := d.seam h.lt i hj hs
      refine ⟨UCAt.of_ev (Ev.all ((d.reg i _ (cons_slab (left_mem_Icc.mpr h.lt.le) x)).lower hj)),
        (d.reg i _ (cons_slab (right_mem_Icc.mpr h.lt.le) x)).lower hj, fun w hw => ?_⟩
      dsimp only [f]
      rw [a w hw x trivial]
      exact cv_const
    exact tendsto_nhds_unique cv_const ((cv.smooth ((r _).lower hj)).cv w hw)
  refine ⟨⟨e.symm, ?_⟩, ⟨fun x hx => (r _).comp _ (d.reg i x hx), fun _ _ => good _, ?_⟩,
    p, ?_, ?_, ?_, fun _ => seam, ?_⟩
  · exact List.forall₂_map_right_iff.mpr (List.forall₂_iff_get.mpr ⟨rfl,
      fun _ _ _ => ⟨rfl, (m.eq (act_input h (List.get_mem ..))).symm⟩⟩)
  · exact List.forall_mem_map.mpr fun _ hf => ch_valid m (h.channels _ hf) (act_input h hf)
  · exact List.forall_mem_map.mpr fun _ _ => pm _
  · exact fun b => List.forall_mem_map.mpr fun _ hf => supp b (act_input h hf)
  · exact h.barrier.outflow h.domain (fun _ hx => congrArg Prod.fst (e hx))
      (fun s _ x n => congrArg Prod.fst (p s x n))
  · intro j hj hs
    exact ⟨seam hj hs.eqn, List.forall_mem_map.mpr fun _ hf =>
      m.seam h.lt (act_input h hf) hj (hs.act _ hf)⟩

lemma converges (r : ∀ y, CAt k P y)
    (h : b.CylValid k bc D t u) {a : ℋ (LinearBlock ι)}
    (ha : Ev (a.CylValid k bc D t u))
    (hc : BlockCv k (cyl D t u) a b) :
    BlockCv k (slab (Icc t u)) (make P d m a) (make P d m b) := by
  have e := d.conv h.domain (ha.mono fun h => eq_input h) (eq_input h) hc.eqn
  refine ⟨fun x hx y hy c => (e x hx y hy c).smooth (r _),
    hc.channels.map_mem (ch m) (ch m) ?_⟩
  intro f g cfg hf hg
  have both := Ev.and_iff.mpr ⟨ha, hf⟩
  refine ⟨?_, m.conv h.domain (both.mono fun ⟨h, hf⟩ => act_input h hf)
    (act_input h hg) cfg.2⟩
  intro x _ y _ c
  change CvJet k f.sensor x g.sensor y
  by_cases hi : Ev (x ∈ interior (cyl D t u))
  · have hx := hi.mono fun hx => interior_subset hx
    exact cfg.1 x hx y (c.mem_closed (h.domain.compact_cyl t u).isClosed hx) c
  · have hx := Ev.not_iff.mpr hi
    have hy := c.mem_closed isOpen_interior.isClosed_compl hx
    exact (CvJet.const (a₀ := 0) cv_const).congr
      ((Ev.and_iff.mpr ⟨both, hx⟩).mono fun ⟨⟨ha, hf⟩, hx⟩ =>
        notMem_tsupport_iff_eventuallyEq.mp (fun hm => hx ((ha.channels f hf).sensorSupp hm)))
      (notMem_tsupport_iff_eventuallyEq.mp (fun hm => hy ((h.channels g hg).sensorSupp hm)))

end

-- end internal

public theorem CylValid.exists_ext (h : b.CylValid k bc D t u) :
    ∃ c, CylExt k bc D t u b c := /-impl-/ by
  obtain ⟨P, r, g, e, _⟩ := clamp (h.domain.compact_cyl t u) h.eqnCD.continuousOn h.good k
  obtain ⟨d, pd, _⟩ := tor_device (E := Coeff ι) h.domain h.lt .out k
  obtain ⟨m, pm, s⟩ := tor_device (E := ι → ℝ) h.domain h.lt bc k
  exact ⟨_, sealed P d m r g pd pm s h e⟩

/-- The extension can be chosen compatibly with smooth convergence of the blocks. -/
public theorem CylValid.conv_ext (h : b.CylValid k bc D t u) {a : ℋ (LinearBlock ι)}
    (ha : Ev (a.CylValid k bc D t u))
    (hc : BlockCv k (cyl D t u) a b) :
    ∃ (a' : ℋ (LinearBlock ι)) (b' : LinearBlock ι),
      Ev (CylExt k bc D t u a a') ∧ CylExt k bc D t u b b' ∧
      BlockCv k (slab (Icc t u)) a' b' := /-impl-/ by
  obtain ⟨P, r, g, e, n⟩ := clamp (h.domain.compact_cyl t u) h.eqnCD.continuousOn h.good k
  obtain ⟨d, pd, _⟩ := tor_device (E := Coeff ι) h.domain h.lt .out k
  obtain ⟨m, pm, s⟩ := tor_device (E := ι → ℝ) h.domain h.lt bc k
  refine ⟨make P d m a, _, ?_, sealed P d m r g pd pm s h e,
    converges P d m r h ha hc⟩
  have eq : Ev (EqOn (P ∘ a.eqn) a.eqn (cyl D t u)) := by
    refine Ev.forall_imp.mpr fun x hx => ?_
    obtain ⟨y, hy, c⟩ := exists_cv_mem (h.domain.compact_cyl t u) hx
    exact Ev.imp_iff.mp ((hc.eqn x hx y hy c).val.ev (n y hy))
      ((Ev.and_iff.mpr ⟨ha, hx⟩).mono fun ⟨h, hx⟩ => h.good x hx)
  exact (Ev.and_iff.mpr ⟨ha, eq⟩).mono fun ⟨h, e⟩ => sealed P d m r g pd pm s h e

end LinearBlock

/-- Extend a single internally supported actuator from the fixed cylinder. -/
public theorem LF.Valid.extend (hd : CylDomain D) (hlt : t < u)
    {k : ℕ} {f : LF ι} (hf : f.Valid k (cyl D t u))
    (hi : closure ({x | f.act x ≠ 0} ∩ cyl D t u) ⊆ interior (cyl D t u)) :
    ∃ g, (LF.mk f.sensor g).Valid k (slab (Icc t u)) ∧ EqOn g f.act (cyl D t u) ∧
      (∀ r, Per (slice g r)) ∧ ∀ x ∈ slab (Icc t u), x.tail ∉ orbit D → g x = 0 := /-impl-/ by
  obtain ⟨m, pm, s⟩ := Ext.tor_device (E := ι → ℝ) hd hlt .supp k
  have i : Input .supp D t u k f.act := ⟨hf.actCD, fun _ => Or.inr hi⟩
  exact ⟨_, LinearBlock.ch_valid m hf i, m.eq i, pm _, s rfl i⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
