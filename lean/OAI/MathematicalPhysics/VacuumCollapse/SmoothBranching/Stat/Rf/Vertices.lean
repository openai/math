module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.EnergyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Power.RfDecay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.VertexDefs

/-!
# Vertex estimates and local normal form for Rf

Interface of:

* the elementary analytic properties (equivariance and continuity)
  of the equation, in the smooth Galerkin version and on bounded sets
  of sufficiently smooth inputs.
* estimates for the linear/quadratic/cubic terms with Galerkin cutoffs.
  These include frequency-localized prices (Rf3–5) applying to **any**
  proper orientation of a quadratic vertex. For a cubic vertex we give
  prices efficiently by a factorization.
* the local normal form (Rf5.3), for the quadratic term. This is a
  vertex identity with prices, still at localized linear generators.
  A later step uses the identity for a gain on responses.

See `GalAPI`, `PassAPI`, `RawAPI`, `LocalDivision`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Micro Ultra
open scoped FastInstances

variable {I : Type} {X : Indices}

/-! ## From the equation to Galerkin versions -/

theorem Sys.supported_gal (s : Sys I X) {K : ℝ} (hK : 1 ≤ K) (t u) :
    Supported (fball (3 * K)) (s.gal K t u) := by
  rw [Sys.gal]
  exact supported_lpLow hK _

theorem Sys.capped_src (s : Sys I X) {N : ℝ} (hN : 1 ≤ N) (t) :
    Capped N (s.src N t) := by
  rw [Sys.src]
  exact capped_lpLow hN _

/-- Regularity and reality properties, without quantitative estimates.
Continuity assertions refer to the topology of coordinatewise convergence.
Equivariance assertions hold even on the total arrays.
-/
structure GalData (s : Sys I X) : Prop where
  F (R : ℝ) : ContinuousOn (fun z : ℝ × FSeq 3 I => s.F z.1 z.2)
    {z | Ball (vsob 20) z.2 R}
  gal {K : ℝ} (hK : 1 ≤ K) : Continuous (fun z : ℝ × FSeq 3 I => s.gal K z.1 z.2)
  genBase {N : ℝ} (hN : 1 ≤ N) : GenBase N s
  src (N : ℝ) : Continuous (s.src N)
  flip_F (t u) : vflipConj (s.F t u) = s.F t (vflipConj u)
  flip_src (N t) : vflipConj (s.src N t) = s.src N t
  flip_H (t) : RealOp (s.H t)
  flip_Q (t u v) : vflipConj (s.Q t u v) = s.Q t (vflipConj u) (vflipConj v)
  flip_T (t u v w) : vflipConj (s.T t u v w) =
    s.T t (vflipConj u) (vflipConj v) (vflipConj w)

theorem GalData.flip_gal {s : Sys I X} (h : GalData s) (K t u) :
    vflipConj (s.gal K t u) = s.gal K t (vflipConj u) := by
  rw [Sys.gal, Sys.gal, vflipConj_lpLow, h.flip_F, vflipConj_lpLow]

class GalAPI [Engine] : Prop where
  galData {I : Type} [Fintype I] {X : Indices} {s : Hy (Sys I X)} :
    Good s → Ev (GalData s)

namespace Good

export GalAPI (galData)

end Good

/-! ## Vertex form of the quadratic term

Tensor interaction uses the quadratic term as an operator on a **pair** of indices.
We may filter all three ports. Write `A B C` in that order (inputs, output).
-/

namespace Sys

variable (s : Sys I X) {N : ℝ}

private theorem q_proj (hN : 1 ≤ N) (t : ℝ) (u v) :
    s.q N t (projOp (cap N) u) (projOp (cap N) v) = s.q N t u v := by
  have h : InSupp (cap (I := I) N) (lpLow (N ^ 2)) := inSupp_lpLow (one_le_pow₀ hN)
  rw [q_apply, q_apply, h.proj, h.proj]

theorem box_joint_q (hN : 1 ≤ N) (t : ℝ) :
    Box ((cap N) ×ˢ (cap N)) (cap N) (joint (s.q N t)) := by
  refine ⟨inSupp_joint (s.q_proj hN t), outSupp_joint fun u v => ?_⟩
  rw [q_apply]
  exact capped_lpLow hN _

theorem fire_joint_q [Fintype I] (hN : 1 ≤ N) (t : ℝ) :
    fire (joint (s.q N t)) = s.q N t :=
  fire_joint (s.q_proj hN t) (finite_fball _) (finite_fball _)

/-- Vertex with filters on the three ports. -/
def vertex (N t : ℝ) (A B C : FOp 3 I I) : FVertex I I I :=
  C ∘ₗ joint (s.q N t) ∘ₗ crossOp A B

theorem vertex_outer [Fintype I] (hN : 1 ≤ N) (t) (A B C) (u v) :
    s.vertex N t A B C (outer u v) = C (s.q N t (A u) (B v)) := by
  have h : joint (s.q N t) (outer (A u) (B v)) = s.q N t (A u) (B v) := by
    conv => rhs; rw [← fire_joint_q s hN t, fire_def]
    rfl
  rw [vertex, LinearMap.comp_apply, LinearMap.comp_apply, crossOp_outer, h]

theorem fire_vertex [Fintype I] (hN : 1 ≤ N) (t) (A B C) (u v) :
    fire (s.vertex N t A B C) u v = C (s.q N t (A u) (B v)) := by
  rw [fire_def]
  exact s.vertex_outer hN ..

variable (N) (t : ℝ) {A B C : FOp 3 I I} {u v w : Set (Port I)}

theorem inSupp_vertex (hA : InSupp u A) (hB : InSupp v B) :
    InSupp (u ×ˢ v) (s.vertex N t A B C) := by
  refine InSupp.comp (InSupp.comp (InSupp.of_read (A := crossOp A B) ?_) _) _
  intro x y h
  rw [crossOp_eq, LinearMap.comp_apply, LinearMap.comp_apply]
  funext p
  rw [onFst_apply, onFst_apply]
  exact congrFun (hA.read fun i hi => congrFun (hB.read fun j hj => h (x := (i, j)) ⟨hi, hj⟩) _) _

theorem box_vertex (hA : InSupp u A) (hB : InSupp v B) (hC : OutSupp w C) :
    Box (u ×ˢ v) w (s.vertex N t A B C) :=
  ⟨s.inSupp_vertex N t hA hB, hC.comp _⟩

theorem vertex_id :
    s.vertex N t LinearMap.id LinearMap.id LinearMap.id = joint (s.q N t) := by
  rw [vertex, crossOp_eq, onFst_id, onSnd_id]
  rfl

attribute [irreducible] vertex

end Sys

/-! ## Filters

For convenience allow the algebra generated by LP filters. We don't need
a general cutoff theory here. A `Band` filter in addition has annular
support. In particular we can impose further cutoff(s) at other scales
without losing the `Band` hypothesis.
-/

section Filters
open scoped FilterAll

/-- LP filtering operations. Only external finite combinations. -/
inductive Pass : Hy (FOp 3 I I) → Prop
  | id : Pass LinearMap.id
  | low {p : Hy ℝ} (h : Ev (1 ≤ p)) : Pass (lpLow p)
  | band {p : Hy ℝ} (h : Ev (1 ≤ p)) : Pass (lpBand p)
  | buf {M p : Hy ℝ} (h : Ev (1 ≤ M)) (g : Ev (1 ≤ p)) : Pass (buf M p)
  | sub {A B : Hy (FOp 3 I I)} (h : Pass @A) (g : Pass @B) : Pass (A - B)
  | comp {A B : Hy (FOp 3 I I)} (h : Pass @A) (g : Pass @B) : Pass (A ∘ₗ B)
  | congr {A B : Hy (FOp 3 I I)} (h : Pass @A) (e : Ev (A = B)) : Pass B

/-- An annular pass. -/
structure Band (M p : Hy ℝ) (A : Hy (FOp 3 I I)) : Prop where
  one_le : Ev (1 ≤ p)
  one_le_width : Ev (1 ≤ M)
  width : M ≲[sharp] 1
  pass : Pass A
  box : Ev (Box (ann M p) (ann M p) A)

/-- Allowed final pass for an output price at scale o. Support is only
measured after the global cutoff at N², and an upper bound suffices. -/
structure OutCut [Freq] (o : Hy ℝ) (A : Hy (FOp 3 I I)) : Prop where
  one_le : Ev (1 ≤ o)
  pass : Pass A
  supp : ∃ M : Hy ℝ, Ev (1 ≤ M) ∧ M ≲[sharp] 1 ∧
    Ev (OutSupp (fball (M * o)) (A ∘ₗ lpLow (Freq.N ^ 2)))

variable {M M' p : Hy ℝ} {A B : Hy (FOp 3 I I)}

theorem Pass.diag (h : Pass @A) : Ev (∃ d, A = diagOp d) := by
  induction h with
  | id =>
    refine .of_forall ⟨fun _ => 1, LinearMap.ext fun x => funext fun i => ?_⟩
    exact (one_mul _).symm
  | low | band | buf => exact .of_forall ⟨_, rfl⟩
  | sub _ _ i j =>
    filter_upwards [i, j] with _ ⟨a, ha⟩ ⟨b, hb⟩
    rw [ha, hb, ← map_sub]
    exact ⟨_, rfl⟩
  | comp _ _ i j =>
    filter_upwards [i, j] with _ ⟨a, ha⟩ ⟨b, hb⟩
    rw [ha, hb]
    exact ⟨fun i => a i * b i, LinearMap.ext fun _ => funext fun _ => (mul_assoc ..).symm⟩
  | congr _ e i =>
    filter_upwards [e, i] with _ e' h'
    rw [← e']
    exact h'

theorem Pass.comm (h : Pass A) (g : Pass B) :
    Ev (A ∘ₗ B = B ∘ₗ A) := by
  filter_upwards [h.diag, g.diag] with _ ⟨a, ha⟩ ⟨b, hb⟩
  rw [ha, hb]
  exact LinearMap.ext fun _ => funext fun _ => mul_left_comm ..

theorem Pass.zero : Pass (I := I) 0 :=
  .congr (.sub .id .id) (.of_forall (sub_self _))

theorem Pass.neg (h : Pass A) : Pass (-A) :=
  .congr (.sub .zero h) (.of_forall (zero_sub _))

theorem Pass.add (h : Pass A) (g : Pass B) : Pass (A + B) :=
  .congr (.sub h g.neg) (.of_forall (sub_neg_eq_add ..))

/-- A pass costs only a constant, even entrywise. -/
theorem Pass.coord (h : Pass @A) (b : Budget) (u : Hy (FSeq 3 I)) (k : Hy (Port I)) :
    ‖A u k‖ ≲[b] ‖u k‖ := by
  have aux (a : ℝ) (ha : |a| ≤ 1) (z : ℂ) : ‖(a : ℂ) * z‖ ≤ ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ha
  induction h generalizing u with
  | id => exact .refl _
  | low =>
      simp only [lpLow_apply]
      exact .of_le (.of_forall (norm_nonneg _)) (.of_forall (aux _
        ((abs_of_nonneg (lpLowSym_nonneg ..)).le.trans (lpLowSym_le_one ..)) _))
  | band =>
      simp only [lpBand_apply]
      exact .of_le (.of_forall (norm_nonneg _)) (.of_forall (aux _
        ((abs_of_nonneg (lpBandSym_nonneg ..)).le.trans (lpBandSym_le_one ..)) _))
  | buf =>
      simp only [buf_apply]
      exact .of_le (.of_forall (norm_nonneg _))
        (.of_forall (aux _ (abs_bufSym_le_one ..) _))
  | sub _ _ i j =>
      exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le ..))).trans
        ((i u).add (j u))
  | comp _ _ i j => exact (i _).trans (j u)
  | congr _ e i =>
      exact (Budget.Bound.of_ev_eq (e.mono fun hi => by rw [hi])).trans (i u)

theorem Pass.obd (h : Pass A) (b : Budget) (w : Hy (Wt (Port I))) :
    OBd b w w A 1 :=
  .of_ap_one fun u hu => hu.dom fun k => .mul (.refl _) (h.coord b u k)

class PassAPI : Prop where
  peak {I : Type} [Fintype I] {A : Hy (FOp 3 I I)} (h : Pass A) (b : Budget) :
    PeakBd b A 1

namespace Pass

export PassAPI (peak)

end Pass

namespace Band

theorem pos (h : Band M p A) : Ev (0 < p) := h.one_le.mono (lt_of_lt_of_le zero_lt_one)

theorem congr (h : Band M p A) (e : Ev (A = B)) : Band M p B :=
  ⟨h.one_le, h.one_le_width, h.width, h.pass.congr e,
    filter_all _i => ¡e ▸ ¡(h.box)⟩

theorem mono (h : Band M p A) (he : Ev (M ≤ M')) (g : M' ≲[sharp] 1) : Band M' p A := by
  refine ⟨h.one_le, filter_all _i => (¡(h.one_le_width)).trans ¡he, g, h.pass, ?_⟩
  filter_upwards [h.one_le_width, he, h.pos, h.box] with _ hm he' hp hb
  have hsub := ann_mono (I := I) (zero_lt_one.trans_le hm) he' hp.le
  exact hb.mono hsub hsub

theorem comp (h : Band M p A) (g : Pass B) : Band M p (A ∘ₗ B) := by
  refine ⟨h.one_le, h.one_le_width, h.width, h.pass.comp g, ?_⟩
  filter_upwards [h.pass.comm g, h.box] with _ e hb
  exact ⟨by rw [e]; exact hb.inp.comp _, hb.out.comp _⟩

theorem post (h : Band M p A) (g : Pass B) : Band M p (B ∘ₗ A) :=
  (h.comp g).congr (h.pass.comm g)

theorem add (h : Band M p A) (g : Band M p B) : Band M p (A + B) :=
  ⟨h.one_le, h.one_le_width, h.width, h.pass.add g.pass,
    filter_all _i => (¡(h.box)).add ¡(g.box)⟩

theorem sub (h : Band M p A) (g : Band M p B) : Band M p (A - B) :=
  ⟨h.one_le, h.one_le_width, h.width, h.pass.sub g.pass,
    filter_all _i => (¡(h.box)).sub ¡(g.box)⟩

theorem lp (hp : Ev (1 ≤ p)) : Band (I := I) 3 p (lpBand p) :=
  ⟨hp, .of_forall (by norm_num), .const _, .band hp,
    hp.mono fun hi => ⟨inSupp_lpBand hi, outSupp_lpBand hi⟩⟩

theorem lp16 (hp : Ev (1 ≤ p)) : Band (I := I) 16 p (lpBand p) :=
  (lp hp).mono (.of_forall (by norm_num)) (.const _)

theorem buf (hm : Ev (1 ≤ M)) (gw : M ≲[sharp] 1) (hp : Ev (1 ≤ p)) :
    Band (I := I) (4 * M) p (buf M p) := by
  refine ⟨hp, ?_, ?_, .buf hm hp, ?_⟩
  · exact hm.mono fun hi => one_le_mul_of_one_le_of_one_le (by norm_num) hi
  · exact .mul_left (.const _) gw
  · filter_upwards [hm, hp] with _ hm' hp'
    exact ⟨inSupp_buf hm' hp', outSupp_buf hm' hp'⟩

theorem buf16 (hp : Ev (1 ≤ p)) : Band (I := I) 16 p (Rf.buf 3 p) :=
  (buf (.of_forall (by norm_num)) (.const _) hp).mono (.of_forall (by norm_num)) (.const _)

theorem output [Freq] (h : Band M p A) : OutCut p A :=
  ⟨h.one_le, h.pass, _, h.one_le_width, h.width,
    h.box.mono fun hi => (hi.out.mono (ann_subset_fball ..)).comp _⟩

end Band

namespace OutCut
variable [Freq]

theorem full (h : Pass A) : OutCut (Freq.N ^ 2) A := by
  have hn := Freq.huge.one_lt.mono fun hi => one_le_pow₀ (n := 2) hi.le
  refine ⟨hn, h, 3, .of_forall (by norm_num), .const _, ?_⟩
  filter_upwards [h.comm (.low hn), hn] with _ e hn'
  rw [e]
  exact (outSupp_lpLow hn').comp _

theorem low (hp : Ev (1 ≤ p)) : OutCut (I := I) p (lpLow p) :=
  ⟨hp, .low hp, 3, .of_forall (by norm_num), .const _,
    hp.mono fun hi => (outSupp_lpLow hi).comp _⟩

theorem congr (h : OutCut p A) (e : Ev (A = B)) : OutCut p B := by
  obtain ⟨M, hm, hw, hs⟩ := h.supp
  exact ⟨h.one_le, h.pass.congr e, M, hm, hw, filter_all _i => ¡e ▸ ¡hs⟩

theorem comp (h : OutCut p A) (g : Pass B) : OutCut p (A ∘ₗ B) := by
  obtain ⟨M, hm, hw, hs⟩ := h.supp
  refine ⟨h.one_le, h.pass.comp g, M, hm, hw, ?_⟩
  have hn := Freq.huge.one_lt.mono fun hi => one_le_pow₀ (n := 2) hi.le
  filter_upwards [g.comm (.low hn), hs] with _ e hs'
  rw [LinearMap.comp_assoc, e, ← LinearMap.comp_assoc]
  exact hs'.comp _

theorem post (h : OutCut p A) (g : Pass B) : OutCut p (B ∘ₗ A) :=
  (h.comp g).congr (h.pass.comm g)

end OutCut

end Filters

/-! ## Raw prices

An input scale is measured by the frequency bracket.
Cost conventions:

* Algebraic prices are sharp, including price of **every** proper mask.
* If one or two input prices come from direct pointwise tests instead,
  we can still use raw costs (without any volume penalty) in a product
  L² estimate.
* There is no cost for an additional pass.
-/

/-- Intrinsic cost for the quadratic term, before volume factors. -/
def qCost (p q : ℝ) : ℝ := (max p q)^2 / (p*q)

/-- Intrinsic cost for the cubic term. -/
def cCost (p q r : ℝ) : ℝ := (max (max p q) r)^2 / (p*q*r)

theorem qCost_comm (p q : ℝ) : qCost p q = qCost q p := by
  rw [qCost, qCost, max_comm, mul_comm p]

theorem cCost_swap₁₂ (p q r : ℝ) : cCost p q r = cCost q p r := by
  rw [cCost, cCost, max_comm p, mul_comm p]

theorem cCost_swap₂₃ (p q r : ℝ) : cCost p q r = cCost p r q := by
  rw [cCost, cCost, max_assoc, max_comm q, ← max_assoc, mul_assoc, mul_comm q, ← mul_assoc]

theorem qCost_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 < qCost p q := by
  unfold qCost
  positivity

theorem cCost_pos {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    0 < cCost p q r := by
  unfold cCost
  positivity

/-- A factored estimate for a cubic vertex.

We implement an edge joining two binary vertices: first combine inputs 1 and 2,
then combine with 3. One can pay for arbitrary orientations of the two vertices,
assigning the largest scale to the intermediate edge for pricing. (There need not
be any geometric meaning to the index on that edge.)
-/
def SplitPrice (p q r o : Hy ℝ)
    (f : Hy (FSeq 3 I → FSeq 3 I → FSeq 3 I → FSeq 3 I)) (cost : Hy ℝ) : Prop :=
  let M : Hy ℝ := max (max p q) (max r o)
  ∃ (Y : Type) (α : Hy (Vertex (Port I) (Port I) Y)) (β : Hy (Vertex Y (Port I) (Port I))),
    MaskPrice sharp p q M α 1 ∧ MaskPrice sharp M r o β cost ∧
      Ev (∀ u v w, fire β (fire α u v) w = f u v w)

/-- Frequency triangle allowing sharp distortion, or all scales subpower-small
compared with any fixed power of the render frequency. -/
structure Triangle [Freq] (p q o : Hy ℝ) : Prop where
  fst : 1 ≺ₛ p → p ≲[sharp] max q o
  snd : 1 ≺ₛ q → q ≲[sharp] max p o
  out : 1 ≺ₛ o → o ≲[sharp] max p q

/-- Likewise for four frequencies. -/
structure Quad [Freq] (p q r o : Hy ℝ) : Prop where
  fst : 1 ≺ₛ p → p ≲[sharp] max (max q r) o
  snd : 1 ≺ₛ q → q ≲[sharp] max (max p r) o
  third : 1 ≺ₛ r → r ≲[sharp] max (max p q) o
  out : 1 ≺ₛ o → o ≲[sharp] max (max p q) r

/-- Entries of at most polynomial size. -/
def ModArr [Freq] {Y : Type} (u : Hy (Arr Y)) : Prop :=
  ∀ i : Hy Y, ‖u i‖ ≲[poly] 1

open Freq (N)

/-- Raw estimates on the nonlinear terms. -/
structure RawNonlinear [Freq] (s : Hy (Sys I X)) : Prop where
  mask (t : Hy ℝ)
      {p q o M₁ M₂ : Hy ℝ} {A B C : Hy (FOp 3 I I)} :
    Band M₁ p A → Band M₂ q B → OutCut o C →
    MaskPrice sharp p q o (s.vertex N t A B C) (qCost p q)
  peak (t : Hy ℝ)
      {p q M₁ M₂ : Hy ℝ} {A B C : Hy (FOp 3 I I)} :
    Band M₁ p A → Band M₂ q B → Pass C →
    PeakPrice sharp (s.vertex N t A B C) (qCost p q)
  split (t : Hy ℝ)
      {p q r o M₁ M₂ M₃ : Hy ℝ} {A B C D : Hy (FOp 3 I I)} :
    Band M₁ p A → Band M₂ q B → Band M₃ r C → OutCut o D →
    SplitPrice p q r o (fun u v w => D (s.c N t (A u) (B v) (C w))) (cCost p q r)
  c_peak (t : Hy ℝ)
      {p q r M₁ M₂ M₃ : Hy ℝ} {A B C : Hy (FOp 3 I I)}
      {b : Budget} {U V W : Hy ℝ} {u v w : Hy (FSeq 3 I)} :
    Band M₁ p A → Band M₂ q B → Band M₃ r C → sharp ≤ b →
    Peak b u U → Peak b v V → OBall b 1 w W →
    OBall b 1 (s.c N t (A u) (B v) (C w)) (cCost p q r * U * V * W)

  vertex_tiny (t : Hy ℝ)
      {p q o M₁ M₂ M₃ : Hy ℝ} {A B C : Hy (FOp 3 I I)}
      {T : Hy (Arr (Port I × Port I))} :
    Band M₁ p A → Band M₂ q B → Band M₃ o C → ¬ Triangle p q o → ModArr T →
    s.vertex N t A B C T ≋ 0
  c_tiny (t : Hy ℝ)
      {p q r o M₁ M₂ M₃ M₄ : Hy ℝ} {A B C D : Hy (FOp 3 I I)}
      {u v w : Hy (FSeq 3 I)} :
    Band M₁ p A → Band M₂ q B → Band M₃ r C → Band M₄ o D → ¬ Quad p q r o →
    ModArr u → ModArr v → ModArr w →
    D (s.c N t (A u) (B v) (C w)) ≋ 0

/-- Estimates for a good system at the render frequency. Only ask for
the linear entry decay between separated radial bands.
The last group of fields records stability properties at negligible cost,
including in the time parameter. -/
structure Raw [Freq] (s : Hy (Sys I X)) : Prop extends RawNonlinear s where
  lin_sob (t : Hy ℝ) (j : ℝ) : OBd sharp (vsob (j+1)) (vsob j) (s.lin N t) 1
  lin_decay (t : Hy ℝ) : Power.Decay sharp (s.lin N t)

  lin_peak (t : Hy ℝ) {p M : Hy ℝ} {A : Hy (FOp 3 I I)} :
    Band M p A → PeakBd sharp (s.lin N t ∘ₗ A) p

  lin_tiny (t : Hy ℝ)
      {p q M₁ M₂ : Hy ℝ} {A B : Hy (FOp 3 I I)} {u : Hy (FSeq 3 I)} :
    Band M₁ p A → Band M₂ q B → (1 ≺ₛ p ∨ 1 ≺ₛ q) → ¬ (p ≐[sharp] q) →
    ModArr u → B (s.lin N t (A u)) ≋ 0

  lin_mod (t : Hy ℝ) {u : Hy (FSeq 3 I)} :
    ModArr u → ModArr (s.lin N t u)
  q_mod (t : Hy ℝ) {u v : Hy (FSeq 3 I)} :
    ModArr u → ModArr v → ModArr (s.q N t u v)
  c_mod (t : Hy ℝ) {u v w : Hy (FSeq 3 I)} :
    ModArr u → ModArr v → ModArr w → ModArr (s.c N t u v w)
  lin_fuzz {t t' : Hy ℝ} {u u' : Hy (FSeq 3 I)} :
    Tiny (t - t') → ModArr u → u ≋ u' → s.lin N t u ≋ s.lin N t' u'
  q_fuzz {t t' : Hy ℝ} {u u' v v' : Hy (FSeq 3 I)} :
    Tiny (t - t') → ModArr u → ModArr v → u ≋ u' → v ≋ v' →
    s.q N t u v ≋ s.q N t' u' v'
  c_fuzz {t t' : Hy ℝ} {u u' v v' w w' : Hy (FSeq 3 I)} :
    Tiny (t - t') → ModArr u → ModArr v → ModArr w → u ≋ u' → v ≋ v' → w ≋ w' →
    s.c N t u v w ≋ s.c N t' u' v' w'

section

variable [Freq]

theorem ModArr.outer {Y Z : Type} {u : Hy (Arr Y)} {v : Hy (Arr Z)}
    (hu : ModArr u) (hv : ModArr v) : ModArr (outer u v) := by
  intro i
  simp only [outer_apply, norm_mul]
  exact .mul_left (hu i.1) (hv i.2)

namespace Raw

variable {s : Hy (Sys I X)} (hs : Raw s)
    {p q o M₁ M₂ M₃ : Hy ℝ} {A B C : Hy (FOp 3 I I)}

include hs

theorem fee [Later] (t : Hy ℝ) (hA : Band M₁ p A) (hB : Band M₂ q B) (hC : OutCut o C) :
    Fee sharp p q o (s.vertex N t A B C) (qCost p q) :=
  ⟨hs.mask t hA hB hC, (hs.peak t hA hB hC.pass).mono sharp_le⟩

variable [Fintype I] {u v : Hy (FSeq 3 I)}

theorem q_peak {b : Budget} {U V : Hy ℝ} (t : Hy ℝ)
    (hA : Band M₁ p A) (hB : Band M₂ q B) (hb : sharp ≤ b)
    (hu : Peak b u U) (hv : OBall b 1 v V) :
    OBall b 1 (s.q N t (A u) (B v)) (qCost p q * U * V) :=
  (((hs.peak t hA hB .id).mono hb).left hu hv).congr
    (Freq.huge.one_lt.mono fun hn => s.fire_vertex hn.le ..)

theorem q_tiny (t : Hy ℝ)
    (hA : Band M₁ p A) (hB : Band M₂ q B) (hC : Band M₃ o C)
    (ho : ¬ Triangle p q o) (hu : ModArr u) (hv : ModArr v) :
    C (s.q N t (A u) (B v)) ≋ 0 := by
  intro k h
  refine hs.vertex_tiny t hA hB hC ho (hu.outer hv) k (h.trans (.of_ev_eq ?_))
  exact Freq.huge.one_lt.mono fun hn => by beta_reduce; rw [s.vertex_outer hn.le]

end Raw

end

class RawAPI [Engine] : Prop where
  raw {I : Type} [Fintype I] {X : Indices} [Freq] [Later] {s : Hy (Sys I X)} :
    Good s → Raw s

namespace Good

export RawAPI (raw)

end Good

/-! ## Division

Fix three localized ports for a quadratic vertex at scales p,q,o.
Write h₁,h₂,h₃ for local linear generators on those ports (the linear
generator sandwiched by annular buffers). We divide the filtered
vertex in the form

  V = dₜ n − h₃ n + n (h₁ + h₂) + E + ∑ Bⱼ Rⱼ.

Here on a pair the parenthesis means h₁ on first slot plus h₂ on second.
n and E both get a gain of 1/min(p,q,o); Rⱼ only has raw prices.
All three vertex price statements include both peak-input prices
and sharp prices for **every** mask (proper orientation).

Bⱼ is an operator of size 1 which approximately intertwines the damped
generator Lⱼ with h₃: dₜ Bⱼ − h₃ Bⱼ + Bⱼ Lⱼ also costs only size 1.
An Lⱼ-response gains 1/o on its annulus (exponential decay at least as
fast as some rate sharply comparable with o).

All objects are exactly box-supported at the given scales;
in fact n,Bⱼ,Rⱼ are supported well within the generator buffers,
to allow later comparison with the actual (unbuffered) generators.

Thus the local response to a Q-source involves:
* a correction with gain, from n and the damped responses;
* residual sources with gain, using E and the intertwining defects;
* new Q-typed sources with gain (vertex n), from differentiating
  the inputs relative to their linear flow.
-/

/-- Improved cost. -/
def divCost (p q o : ℝ) : ℝ :=
  qCost p q / min (min p q) o

theorem divCost_pos {p q o : ℝ} (hp : 0 < p) (hq : 0 < q) (ho : 0 < o) :
    0 < divCost p q o :=
  div_pos (qCost_pos hp hq) (lt_min (lt_min hp hq) ho)

abbrev VertexAnn (M p q o : ℝ) (T : FVertex I I I) : Prop :=
  Box (ann M p ×ˢ ann M q) (ann M o) T

abbrev OpAnn (M p : ℝ) (T : FOp 3 I I) : Prop :=
  Box (ann M p) (ann M p) T

namespace Sys

def localGen (s : Sys I X) (N p t : ℝ) : FOp 3 I I :=
  buf 512 p ∘ₗ s.lin N t ∘ₗ buf 512 p

theorem box_localGen (s : Sys I X) (N : ℝ) {p : ℝ} (hp : 1 ≤ p) (t : ℝ) :
    OpAnn 2048 p (s.localGen N p t) := by
  rw [show (2048 : ℝ) = 4 * 512 by norm_num]
  exact ⟨((inSupp_buf (by norm_num) hp).comp _).comp _, (outSupp_buf (by norm_num) hp).comp _⟩

end Sys

/-- Local spectral data for an auxiliary damped output generator, in
diagonal coordinates. Need only a lower bound on an annulus; no symbol
estimates nor any compatibility between the constructions on different
annuli. This permits e.g. finite spectral diagonalization. -/
structure Brake (I : Type) where
  drag : Port I → ℝ
  rate : ℝ

def Brake.gen (a : Brake I) : FOp 3 I I :=
  diagOp fun k => ↑(-a.drag k)

theorem Brake.gen_apply (a : Brake I) (x k) :
    a.gen x k = ↑(-a.drag k) * x k := rfl

def Brake.Applies (a : Hy (Brake I)) (o : Hy ℝ) : Prop :=
  (Ev (0 < a.rate) ∧ a.rate ≐[sharp] 1) ∧
  Ev (∀ k ∈ ann 256 o, a.rate * (o/256) ≤ a.drag k)

/-- Objects appearing in the local division identity; primes denote
time derivatives. -/
structure DivisionData (I : Type) (X : Indices) where
  n : ℝ → FVertex I I I
  n' : ℝ → FVertex I I I
  E : ℝ → FVertex I I I
  B : X.Damp → ℝ → FOp 3 I I
  B' : X.Damp → ℝ → FOp 3 I I
  R : X.Damp → ℝ → FVertex I I I
  brake : X.Damp → Brake I

/-- Defect in the intertwining of generators. -/
def DivisionData.defect (d : DivisionData I X) (s : Sys I X) (N o : ℝ)
    (j : X.Damp) (t : ℝ) : FOp 3 I I :=
  d.B' j t - s.localGen N o t ∘ₗ d.B j t + d.B j t ∘ₗ (d.brake j).gen

/-- The internal identity, with regularity and support. -/
structure LocalIdentity (s : Sys I X) (N p q o : ℝ)
    (v : ℝ → FVertex I I I) (d : DivisionData I X) : Prop where
  eqn (t) : v t =
    d.n' t - s.localGen N o t ∘ₗ d.n t +
      d.n t ∘ₗ (onFst _ (s.localGen N p t) + onSnd _ (s.localGen N q t)) +
      d.E t + ∑ j, d.B j t ∘ₗ d.R j t
  deriv_n : EntryDerivOn Set.univ d.n d.n'
  deriv_B (j) : EntryDerivOn Set.univ (d.B j) (d.B' j)
  cont_n' : EntryContinuousOn Set.univ d.n'
  cont_B' (j) : EntryContinuousOn Set.univ (d.B' j)
  cont_E : EntryContinuousOn Set.univ d.E
  cont_R (j) : EntryContinuousOn Set.univ (d.R j)
  box_n (t) : VertexAnn 256 p q o (d.n t)
  box_n' (t) : VertexAnn 256 p q o (d.n' t)
  box_E (t) : VertexAnn 2048 p q o (d.E t)
  box_R (j t) : VertexAnn 256 p q o (d.R j t)
  box_B (j t) : OpAnn 256 o (d.B j t)
  box_B' (j t) : OpAnn 256 o (d.B' j t)

theorem LocalIdentity.box_defect {s : Sys I X} {N p q o : ℝ} {v : ℝ → FVertex I I I}
    {d : DivisionData I X} (h : LocalIdentity s N p q o v d)
    (ho : 1 ≤ o) (j : X.Damp) (t : ℝ) :
    OpAnn 2048 o (d.defect s N o j t) := by
  have hs : ann (I := I) 256 o ⊆ ann 2048 o :=
    ann_mono (by norm_num) (by norm_num) (zero_le_one.trans ho)
  have hb := (h.box_B j t).mono hs hs
  refine ((h.box_B' j t).mono hs hs).sub ((s.box_localGen N ho t).comp hb) |>.add
    ⟨.of_read (fun x y hxy => ?_), hb.out.comp _⟩
  exact hb.inp.read fun _ hk => by rw [Brake.gen_apply, Brake.gen_apply, hxy hk]

structure Division [Freq] (s : Hy (Sys I X)) (p q o : Hy ℝ)
    (v : Hy (ℝ → FVertex I I I)) (d : Hy (DivisionData I X)) : Prop where
  id : Ev (LocalIdentity s N p q o v d)
  fee_n (t : Hy ℝ) : Fee sharp p q o (d.n t) (divCost p q o)
  fee_E (t : Hy ℝ) : Fee sharp p q o (d.E t) (divCost p q o)
  fee_R (j : X.Damp) (t : Hy ℝ) : Fee sharp p q o (d.R j t) (qCost p q)
  bd_B (j : X.Damp) (t : Hy ℝ) : OBd sharp 1 1 (d.B j t) 1
  bd_defect (j : X.Damp) (t : Hy ℝ) : OBd sharp 1 1 (d.defect s N o j t) 1
  damping (j : X.Damp) : Brake.Applies (d.brake j) o

/-- The region of scales for the local division theorem.
Both inputs high; output need not be high. All three scales well
inside the global cap (we take at most N up to subpowers). -/
structure DivRegion [Freq] (p q o : Hy ℝ) : Prop where
  one_le_p : Ev (1 ≤ p)
  one_le_q : Ev (1 ≤ q)
  one_le_o : Ev (1 ≤ o)
  high_p : 1 ≺ₛ p
  high_q : 1 ≺ₛ q
  up_p : p ≲ₛ N
  up_q : q ≲ₛ N
  up_o : o ≲ₛ N

/-- Rf5.3, local form. -/
class LocalDivision [Engine] : Prop where
  division {I : Type} [Fintype I] {X : Indices} [Freq] [Later] {s : Hy (Sys I X)}
      {p q o : Hy ℝ} {A B C : Hy (FOp 3 I I)} :
    Good s → DivRegion p q o → Band 16 p A → Band 16 q B → Band 16 o C →
    ∃ d : Hy (DivisionData I X), Division s p q o (fun t => s.vertex N t A B C) d

namespace Good

export LocalDivision (division)

end Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
