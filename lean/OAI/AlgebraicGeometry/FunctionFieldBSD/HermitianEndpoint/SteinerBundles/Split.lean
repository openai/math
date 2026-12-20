module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.SteinerBundles.Triangle
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.SteinerBundles.Chain

/-!
# Traceless endomorphisms

Consider a bundle given as the cokernel of a Steiner presentation
`h : A → B` on a three-chart cover; A is a sum of copies of the inverse
of an ample line L, B is trivial. We give conditions ensuring that traceless
endomorphisms of this bundle have vanishing second Čech cohomology.

* Lift a triple correction (traceless endomorphism on the triple overlap)
  to a chain endomorphism (a, b) of zero supertrace.
* Subtract a null-homotopic pair given by `Chain`. This makes (a, b) zero
  in top cohomology of pairs.
* Write it as a sum of pairs over edges. Maintain zero supertrace.
* The chain defects `bh - ha` form a 1-cocycle. Use `OneVanish` for L to
  undo them.
* Now we have chain maps over edges; descend them to the cokernel.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Matrix

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner

variable {X : Scheme.{0}}

variable {U : Fin 3 → X.Opens} {L : X.Line} {A B Q : Type}

lemma OneVanish.mat (hv : OneVanish U L)
    (z : Fin 3 → Matrix A B X.Raw) (hz : ∀ i, RMat L (edge U i) (z i))
    (hs : ∑ i, z i = 0) :
    ∃ c : Fin 3 → Matrix A B X.Raw,
      (∀ i, RMat L (U i) (c i)) ∧ ∀ i, z i = c i - c (i + 1) := by
  have entry (a : A) (b : B) := hv (fun i ↦ z i a b) (fun i ↦ hz i _ _)
    (by rw [← Matrix.sum_apply, hs]; rfl)
  choose c hc h using entry
  exact ⟨fun i ↦ of fun a b ↦ c a b i, fun _ _ _ ↦ hc _ _ _, fun i ↦
    Matrix.ext fun _ _ ↦ h _ _ _⟩

lemma split_matrix {a : Matrix A B X.Raw} (ha : a ∈ (bound U L).matrix) :
    ∃ c : Fin 3 → Matrix A B X.Raw, (∀ i, RMat L (edge U i) (c i)) ∧ ∑ i, c i = a := by
  have entry (u : A) (v : B) : ∃ z : Fin 3 → X.Raw, (∀ i, L.RegOn (edge U i) (z i)) ∧ a u v = ∑ i, z i :=
    ha u v
  choose z hz h using entry
  refine ⟨fun i ↦ of fun u v ↦ z u v i, fun _ _ _ ↦ hz _ _ _, ?_⟩
  ext u v : 1
  rw [Matrix.sum_apply]
  exact (h u v).symm

variable [Fintype A] [DecidableEq A]

lemma split_trace (i₀ : A) {a : Matrix A A X.Raw} (ha : a ∈ (bound U L).matrix)
    (t : Fin 3 → X.Raw) (ht : ∀ i, L.RegOn (edge U i) (t i))
    (hs : ∑ i, t i = a.trace) :
    ∃ c : Fin 3 → Matrix A A X.Raw,
      (∀ i, RMat L (edge U i) (c i)) ∧ ∑ i, c i = a ∧ ∀ i, (c i).trace = t i := by
  obtain ⟨c, hc, h⟩ := split_matrix ha
  refine ⟨fun i ↦ c i - single i₀ i₀ ((c i).trace - t i),
    fun i ↦ (hc i).sub (.single _ _ ((hc i).trace.sub (ht i))), ?_, ?_⟩
  · rw [Finset.sum_sub_distrib, h, sub_eq_self]
    change ∑ i, singleLinearMap X.Raw i₀ i₀ ((c i).trace - t i) = 0
    rw [← map_sum, Finset.sum_sub_distrib, ← trace_sum, h, hs, sub_self, map_zero]
  · intro i
    rw [trace_sub, trace_single_eq_same, sub_sub_cancel]

variable [Fintype B] [DecidableEq B]

/-- Frames for the cokernel of `h` and splittings `t` of `h` on three charts.
The line L is the twist in which h is regular. -/
structure Split (U : Fin 3 → X.Opens) (L : X.Line) (h : Matrix B A X.Raw)
    (Q : Type) [Fintype Q] [DecidableEq Q] where
  p : Fin 3 → Matrix Q B X.Raw
  s : Fin 3 → Matrix B Q X.Raw
  t : Fin 3 → Matrix A B X.Raw
  rp (i) : RMat 1 (U i) (p i)
  rs (i) : RMat 1 (U i) (s i)
  rt (i) : RMat L⁻¹ (U i) (t i)
  ph (i) : p i * h = 0
  th (i) : t i * h = 1
  ps (i) : p i * s i = 1
  sp (i) : s i * p i = 1 - h * t i

namespace Split

variable [Fintype Q] [DecidableEq Q] {h : Matrix B A X.Raw} (F : Split U L h Q)

/-- Transition matrices give a cocycle. -/
def g (i : Fin 3) : Matrix Q Q X.Raw := F.p i * F.s (i + 1)

lemma g_p (i : Fin 3) : F.g i * F.p (i + 1) = F.p i := by
  rw [g, Matrix.mul_assoc, F.sp, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc, F.ph, Matrix.zero_mul, sub_zero]

lemma cocycle : Cocycle U F.g where
  reg i := ((F.rp i).mono inf_le_left).lmul ((F.rs _).mono inf_le_right)
  mul := by
    change _ * (F.p 2 * F.s 0) = 1
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (F.g 1),
      show (2 : Fin 3) = 1 + 1 from rfl, F.g_p]
    rw [show (1 : Fin 3) = 0 + 1 from rfl, F.g_p, F.ps]

include F
private lemma lift_trace (q : Q) (i : Fin 3)
    {c : Matrix B A X.Raw} (hc : RMat L (U i) c) :
    ∃ b : Matrix B B X.Raw, RMat 1 (U i) b ∧ b * h = c ∧ b.trace = 0 := by
  have hb : RMat 1 (U i) (c * F.t i) := by simpa using hc.mul (F.rt i)
  refine ⟨c * F.t i - F.s i * single q q (c * F.t i).trace * F.p i,
    hb.sub (((F.rs i).lmul (.single _ _ hb.trace)).lmul (F.rp i)), ?_, ?_⟩
  · rw [Matrix.sub_mul, Matrix.mul_assoc, F.th, Matrix.mul_one, Matrix.mul_assoc,
      F.ph, Matrix.mul_zero, sub_zero]
  · rw [trace_sub, trace_mul_cycle (F.s i), F.ps, Matrix.one_mul, trace_single_eq_same, sub_self]

private lemma split_pair (i₀ : A) (q : Q) (rh : RMat L ⊤ h) (hv : OneVanish U L)
    {a : Matrix A A X.Raw} (ha : a ∈ (bound U 1).matrix)
    {b : Matrix B B X.Raw} (hb : b ∈ (bound U 1).matrix)
    (hh : b * h = h * a) (ht : b.trace = a.trace) :
    ∃ u : Fin 3 → Matrix A A X.Raw, ∃ v : Fin 3 → Matrix B B X.Raw,
      (∀ i, RMat 1 (edge U i) (v i)) ∧ ∑ i, v i = b ∧
      (∀ i, v i * h = h * u i) ∧ (∀ i, (v i).trace = (u i).trace) := by
  obtain ⟨v, rv, sv⟩ := split_matrix hb
  obtain ⟨u, ru, su, tr⟩ := split_trace i₀ ha (fun i ↦ (v i).trace)
    (fun i ↦ (rv i).trace) (by rw [← trace_sum, sv, ht])
  obtain ⟨c, rc, hc⟩ := hv.mat (fun i ↦ v i * h - h * u i)
    (fun i ↦ ((rv i).lmul (rh.mono le_top)).sub ((rh.mono le_top).rmul (ru i)))
    (by rw [Finset.sum_sub_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum, sv, su, hh, sub_self])
  choose w rw hw tw using fun i ↦ F.lift_trace q i (rc i)
  refine ⟨u, fun i ↦ v i - (w i - w (i + 1)),
    fun i ↦ (rv i).sub (((rw i).mono inf_le_left).sub ((rw _).mono inf_le_right)),
    ?_, ?_, ?_⟩
  · have sh : ∑ i, w (i + 1) = ∑ i, w i := Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) w
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sv, sh, sub_self, sub_zero]
  · intro i
    rw [Matrix.sub_mul, Matrix.sub_mul, hw, hw, ←hc, sub_sub_cancel]
  · intro i
    rw [trace_sub, trace_sub, tw, tw, sub_self, sub_zero, tr]

private lemma desc (i : Fin 3) {u : Matrix A A X.Raw} {v : Matrix B B X.Raw}
    (hh : v * h = h * u) (ht : v.trace = u.trace) :
    (F.p i * v * F.s i).trace = 0 ∧
     F.p i * v * F.s i * F.p i = F.p i * v := by
  constructor
  · rw [trace_mul_cycle, F.sp, Matrix.sub_mul, Matrix.one_mul, trace_sub,
      trace_mul_cycle, hh, trace_mul_cycle, F.th, Matrix.one_mul, ht, sub_self]
  · rw [Matrix.mul_assoc, F.sp, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ v h, hh, ← Matrix.mul_assoc _ h u, F.ph, Matrix.zero_mul,
      Matrix.zero_mul, sub_zero]

private lemma desc_sum (z : Matrix Q Q X.Raw) (y : Fin 3 → Matrix Q Q X.Raw)
    (v : Fin 3 → Matrix B B X.Raw)
    (hz : z * F.p 0 = F.p 0 * ∑ i, v i)
    (hy : ∀ i, y i * F.p i = F.p i * v i) :
    z = y 0 + F.g 0 * y 1 * F.g 1 * F.g 2 + F.g 0 * F.g 1 * y 2 * F.g 2 := by
  suffices z * F.p 0 =
      (y 0 + F.g 0 * y 1 * F.g 1 * F.g 2 + F.g 0 * F.g 1 * y 2 * F.g 2) * F.p 0 by
    simpa only [Matrix.mul_assoc, F.ps, Matrix.mul_one] using congrArg (· * F.s 0) this
  have gp2 : F.g 2 * F.p 0 = F.p 2 := F.g_p 2
  have gp1 : F.g 1 * F.p 2 = F.p 1 := F.g_p 1
  have gp0 : F.g 0 * F.p 1 = F.p 0 := F.g_p 0
  simp only [hz, Matrix.add_mul, Matrix.mul_assoc, gp2, gp1, hy,
    Fin.sum_univ_three, Matrix.mul_add]
  rw [← Matrix.mul_assoc (F.g 1), gp1,
    ← Matrix.mul_assoc (F.g 0), gp0, ← Matrix.mul_assoc (F.g 0), gp0]

lemma trVanish_of_rel (i₀ : A) (q : Q) (rh : RMat L ⊤ h) (hv : OneVanish U L)
    (rel : ∀ b : Matrix B B X.Raw, RMat 1 (center U) b → b.trace = 0 →
      ∃ w : Matrix A B X.Raw, w * h ∈ (bound U 1).matrix ∧
        b - h * w ∈ (bound U 1).matrix) :
    TrVanish U F.g := by
  intro z rz tz
  obtain ⟨w, ha, hb⟩ := rel (F.s 0 * z * F.p 0)
    ((((F.rs _).mono (center_le U _)).lmul rz).lmul ((F.rp _).mono (center_le U _)))
    (by rw [trace_mul_cycle, F.ps, Matrix.one_mul, tz])
  obtain ⟨u, v, rv, sv, hh, ht⟩ := F.split_pair i₀ q rh hv ((bound U 1).matrix.neg_mem ha) hb
    (by rw [Matrix.sub_mul, Matrix.mul_assoc, F.ph, Matrix.mul_zero, zero_sub,
      Matrix.mul_assoc, Matrix.mul_neg])
    (by rw [trace_sub, trace_mul_cycle, F.ps, Matrix.one_mul, tz, zero_sub,
      trace_neg, trace_mul_comm])
  have desc (i) := F.desc i (hh i) (ht i)
  refine ⟨fun i ↦ F.p i * v i * F.s i,
    fun i ↦ (((F.rp i).mono inf_le_left).lmul (rv i)).lmul ((F.rs i).mono inf_le_left),
    fun i ↦ (desc i).1, F.desc_sum _ _ v ?_ (fun i ↦ (desc i).2)⟩
  rw [sv, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.ps, Matrix.one_mul,
    ← Matrix.mul_assoc _ h, F.ph, Matrix.zero_mul, sub_zero]

end Split

variable {r : ℕ} [NeZero r]

/-- Independent shifts in top cohomology: modulo edge-regular raws the
six monomials can simultaneously obtain arbitrary values (it suffices
that a single prescribed coordinate be hit independently). -/
def Separate (U : Fin 3 → X.Opens) (x : Six → X.Raw) : Prop :=
  ∀ z ∈ triple U 1, ∀ e : Six, ∃ s : X.Raw,
    ∀ f, x f * s - (if f = e then z else 0) ∈ bound U 1

lemma presentation_reg {x : Six → X.Raw} (hx : ∀ e, L.Reg (x e)) :
    RMat L ⊤ (presentation r x) := by
  intro i j
  rw [presentation, of_apply]
  refine LineBundle.regOn_sum fun _ _ ↦ ?_
  split
  · exact fun _ _ ↦ hx _ _
  · exact L.regOn_zero _

lemma Split.trVanish [Fintype Q] [DecidableEq Q] [Nonempty Q] {x : Six → X.Raw}
    (F : Split U L (presentation r x) Q)
    (hx : ∀ e, L.Reg (x e)) (hv : OneVanish U L) (hs : Separate U x) :
    TrVanish U F.g := by
  apply F.trVanish_of_rel 0 (Classical.arbitrary Q) (presentation_reg hx) hv
  intro b rb tb
  obtain ⟨w, _, h⟩ := top_relation x (bound U 1) (triple U 1) ⊤
    (by intro z hz e; obtain ⟨s, h⟩ := hs z hz e; exact ⟨s, trivial, h⟩)
    b rb tb
  exact ⟨w, h⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner
