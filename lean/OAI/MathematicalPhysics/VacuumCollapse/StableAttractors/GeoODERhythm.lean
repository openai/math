module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Box
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

/-!
# Induction lemmas for ODE symbol estimates

A toolbox, supporting e.g. `Sym`. Here:

* a trick for the top chain-rule term: replace the inner map by a lower jet;
* abstract rate/weight induction for parameter-dependent ODEs;
* application to linear systems.

The rhythm: commute spatial derivatives through the equation; advance them
in time using the box Duhamel estimate. Mixed derivatives are recovered
using the equation at the endpoints.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open scoped Accelerate FastAdditive

@[expose] public noncomputable section

set_option autoImplicit false

open Gauge Function Set Filter
open scoped Topology

variable {P E F ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Gauge} {k : ℕ∞}
  {p : ℋ P} {c : ℋ (ι → ℝ)} {m : Mask ι}

/-! ## Some elementary symbol operations -/

theorem Ode.fly (G : Gauge) (k : ℕ∞) (p : ℋ P) (c : ℋ (ι → ℝ)) (m : Mask ι := ⊤) :
    G.Fits k (fun q => q) p c c m := .id

theorem Gauge.Drift.repoint {p' : ℋ P} {f : ℋ (P → E)} {s : ℋ ℝ}
    (h : G.Drift k f p c s m) (he : Ev (p' = p)) :
    G.Drift k f p' c s m := by
  refine ⟨fun n hl => ?_, fun w hn hk hm => (h.bound w hn hk hm).congr
    (he.mono fun h => congrArg _ h.symm)⟩
  evt [h.uc n hl, he] with hu he
  rwa [he]

theorem Gauge.Sym.repoint {p' : ℋ P} {f : ℋ (P → E)} {s : ℋ ℝ}
    (h : G.Sym k f p c s m) (he : Ev (p' = p)) :
    G.Sym k f p' c s m :=
  (h.drift.repoint he).sym (h.val.congr (he.mono fun h => congrArg _ h.symm))

theorem UCAt.joint_one {v : ℋ (ℝ → E → F)} {r : ℋ ℝ} {x : ℋ E}
    (h : UCAt k (uncurry v) (r, x)) (hk : 1 ≤ k) : Ev (Joint 1 v r x) :=
  (h.ev_one hk).mono fun h => joint_of_contDiffAt h

namespace Ode

theorem jacPath_variation [CompleteSpace E] {v : ℋ (ℝ → E → E)} {s t : ℋ ℝ} {x : ℋ E}
    (hf : Ev (Flows v s t x))
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → Ev (Joint 1 v r (flow v s r x))) :
    Ev (Coeff (jacPath v s x) s t) ∧ Ev (fderiv ℝ (flow v s t) x = prop (jacPath v s x) s t) := by
  have h : Ev (∀ r ∈ uIcc s t, Joint 1 v r (flow v s r x)) := Ev.forall_imp.mpr h
  rw [← Ev.and_iff]
  evt [hf, h]
  exact ⟨hf.coeff_fderiv h, hf.fderiv_eq_prop h⟩

/-! ## Cut the top term -/

variable [Fintype ι]

/-- Cut y off at degree n by realizing its tape. -/
def cut (n : ℕ) (y : P → E) (x : P) : P → E :=
  (tape n y x).evalAt x

section Cut

variable {x : P} {y : P → E} {n : ℕ}

theorem cat_cut : CAt k (cut n y x) x := Tape.cAt_evalAt _ _ _

theorem pds_cut (hy : CAt n y x) (u : List ι) (hu : u.length ≤ n) :
    pds u (cut n y x) x = pds u y x :=
  tape_eq_iff.mp (Tape.tape_evalAt (tape_symm hy) x) u hu

theorem cut_value (hy : CAt n y x) : cut n y x x = y x :=
  pds_cut hy [] (Nat.zero_le _)

theorem pds_cut_high (hy : CAt n y x) (u : List ι) (hu : n < u.length) :
    pds u (cut n y x) x = 0 :=
  Tape.pds_evalAt_higher (tape_symm hy) hu x x

/-- Isolate the linearized top-order term, using the chain rule for
differences agreeing up to lower order. The remainder only sees the
lower jet; any frozen linear part L can be discarded here. -/
theorem pds_error {v : P → E → F} (L : E →L[ℝ] F)
    (hy : CAt (↑(n + 1)) y x) (hv : CAt (↑(n + 1)) (uncurry v) (x, y x))
    (w : List ι) (hw : w.length = n + 1) :
    pds w (fun q => v q (y q)) x - fderiv ℝ (v x) (y x) (pds w y x) =
      pds w (fun q => v q (cut n y x q) - L (cut n y x q)) x := by
  have hid {k} : CAt k (fun q => q) x := contDiffAt_id
  have hy' : CAt n y x := hy.lower (Nat.cast_le.mpr (Nat.le_succ _))
  let z := cut n y x
  have ht : tape n (fun q => (q, y q)) x = tape n (fun q => (q, z q)) x := by
    refine tape_eq_iff.mpr fun u hu => ?_
    have hyu := hy'.lower (Nat.cast_le (α := ℕ∞) |>.mpr hu)
    rw [pds_prod _ hid hyu, pds_prod _ hid cat_cut,
      pds_cut hy' u hu]
  have h := pds_comp_sub (φ := uncurry v) (f := fun q => (q, y q)) w hw hv
    (hid.prodMk hy) (hid.prodMk cat_cut) ht
  have hyw : CAt w.length y x := hw.symm ▸ hy
  have hh := pds_cut_high hy' w (by omega)
  rw [pds_prod _ hid hyw, pds_prod _ hid cat_cut, hh,
      Prod.mk_sub_mk, sub_self, sub_zero] at h
  have he := (hv.diff (Nat.cast_le.mpr (Nat.succ_pos _))).hasFDerivAt.comp
    (f := fun t => (x, t)) (y x) ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id _))
  have hz : CAt w.length (fun q => v q (z q)) x := by
    refine ContDiffAt.comp (g := uncurry v) _ ?_ (hid.prodMk cat_cut)
    rwa [cut_value hy', hw]
  rw [pds_sub w hz (cat_cut.clm L), pds_clm _ _ cat_cut, hh, ContinuousLinearMap.map_zero, sub_zero]
  change HasFDerivAt (v x) _ _ at he
  rw [he.fderiv]
  exact sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp h)

end Cut

section
variable {y : ℋ (P → E)} {s : ℋ ℝ} (π : E →L[ℝ] F) {n : ℕ}

omit [Fintype ι] in
theorem dom_pds (hu : UCAt k y p)
    (hy : G.Drift k (fun q => π (y q)) p c s m)
    (w : List ι) (hn : w ≠ []) (hk : w.length ≤ k) (hm : w ∈ m) :
    G.Dom (π (pds w y p)) (s * (w.map c).prod) :=
  (hy.bound w hn hk hm).congr ((hu _ hk).mono fun hu => pds_clm _ _ hu)

theorem drift_cut (hu : UCAt n y p)
    (hy : G.Drift n (fun q => π (y q)) p c s m) :
    G.Drift k (fun q => π (cut n y p q)) p c s m := by
  refine ⟨UCAt.of_ev (Ev.all (cat_cut.clm π)), fun w hn _ hm => ?_⟩
  rcases le_or_gt w.length n with h|h
  · refine (dom_pds π hu hy w hn (Nat.cast_le.mpr h) hm).congr ?_
    evt [hu _ le_rfl] with hu
    rw [pds_clm _ _ cat_cut, pds_cut hu w h]
  · refine Dom.zero.congr ?_
    evt [hu _ le_rfl] with hu
    rw [pds_clm _ _ cat_cut, pds_cut_high hu w h, map_zero]

end

variable {J : Type}

/-- Test-map hypothesis for estimating sources in differentiated equations.
Feed an input at scale W through v; the output respects scale U after
subtracting some frozen linear part of v (choice can even depend on the
input). Here the “coordinates” are measured through π. -/
def Response (G : Gauge) (k : ℕ∞) (v : ℋ (P → E → E))
    (p : ℋ P) (x : ℋ E) (c : ℋ (ι → ℝ)) (m : Mask ι)
    (π : J → E →L[ℝ] F) (W U : ℋ (J → ℝ)) : Prop :=
  ∀ g : ℋ (P → E), Ev (g p = x) →
    (∀ j, G.Drift k (fun q => π j (g q)) p c (W j) m) →
      ∃ L : ℋ (E →L[ℝ] E), ∀ j,
        G.Drift k (fun q => π j (v q (g q) - L (g q))) p c (U j) m

/-- Source estimate of order n+1, given bounds up to order n. -/
theorem Response.dom {v : ℋ (P → E → E)} {y : ℋ (P → E)} {n : ℕ}
    {π : J → E →L[ℝ] F} {W U : ℋ (J → ℝ)}
    (h : Response G k v p (y p) c m π W U)
    (hv : UCAt k (uncurry v) (p, y p)) (hy : UCAt k y p)
    (hn : ↑(n + 1) ≤ k)
    (hd : ∀ j, G.Drift n (fun q => π j (y q)) p c (W j) m)
    (w : List ι) (hw : w.length = n + 1) (hm : w ∈ m) (j) :
    G.Dom (π j (pds w (fun q => v q (y q)) p - fderiv ℝ (v p) (y p) (pds w y p)))
      (U j * (w.map c).prod) := by
  have hn' : (n : ℕ∞) ≤ k := le_trans (Nat.cast_le.mpr (Nat.le_succ _)) hn
  let g : ℋ (P → E) := cut n y p
  have he : Ev (g p = y p) := (hy _ hn').mono fun hy => cut_value hy
  obtain ⟨L, hL⟩ := h g he (fun j => drift_cut _ (hy.lower hn') (hd j))
  have hw' : (w.length : ℕ∞) ≤ k := hw.symm ▸ hn
  refine ((hL j).bound w (by rintro rfl; simp at hw) hw' hm).congr ?_
  evt [hy _ hn, hv _ hn, he] with hy hv he
  have hz : CAt w.length (fun q => v q (g q)) p :=
    ContDiffAt.comp (f := fun q => (q, g q)) (g := uncurry v) _
      (by rwa [hw, he]) (contDiffAt_id.prodMk cat_cut)
  rw [pds_clm _ _ (hz.sub (cat_cut.clm L)), pds_error L hy hv w hw]

/-! ## Mixed time derivatives

Modulo the trace on a fixed time slice, the equation controls all
derivatives. Then we can recover the trace even given data on a moving
slice.
-/

section

omit [Fintype ι] in
private theorem split_word (w : List (ι ⊕ Unit)) :
    (∃ u : List ι, w = u.map Sum.inl) ∨ ∃ u, w.Perm (u ++ [.inr ()]) := by
  induction w with
  | nil => exact .inl ⟨[], rfl⟩
  | cons i w ih =>
    cases i with
    | inl i =>
      rcases ih with ⟨u, rfl⟩ | ⟨u, h⟩
      · exact .inl ⟨i :: u, rfl⟩
      · exact .inr ⟨_ :: u, h.cons _⟩
    | inr => exact .inr ⟨w, (List.perm_append_singleton ..).symm⟩

variable {r τ W : ℋ ℝ} {l : ℕ∞} {f g : ℋ (P × ℝ → E)}

/-- Time derivative g near the point. -/
def Tracks (f g : ℋ (P × ℝ → E)) (p : ℋ P) (r : ℋ ℝ) : Prop :=
  Ev (∀ᶠ q in 𝓝 (p, r), HasDerivAt (fun t => f (q.1, t)) (g q) q.2)

omit [Fintype ι] in
theorem tracks_pd (hk : 1 ≤ k) (hf : UCAt k f (p, r)) :
    Tracks f (pd (Sum.inr ()) f) p r := by
  refine (hf 1 hk).mono fun h => ?_
  filter_upwards [h.ev_nat] with q h
  exact (h.diff le_rfl).hasFDerivAt.comp_hasDerivAt (f := fun t => (q.1, t)) q.2
    (((hasFDerivAt_const ..).prodMk (hasFDerivAt_id q.2)).hasDerivAt)
omit [Fintype ι] in
/-- The equation controls f minus its trace at fixed time. -/
theorem slice {M : Mask (ι ⊕ Unit)} (hkl : k ≤ l + 1)
    (hf : UCAt k f (p, r)) (hd : Tracks f g p r)
    (hg : G.Sym l g (p, r) (Sum.elim c (fun _ => τ)) (τ * W) M) :
    G.Sym k (fun q => f q - f (q.1, r)) (p, r) (Sum.elim c (fun _ => τ)) W M := by
  let z : ℋ (P × ℝ → E) := fun q => f q - f (q.1, r)
  have hz : UCAt k z (p, r) := by
    intro n hn
    evt [hf n hn] with hf
    exact hf.sub (hf.comp (f := fun q => (q.1, r)) (p, r)
      (contDiffAt_fst.prodMk contDiffAt_const))
  refine ⟨hz, fun w hk hm => ?_⟩
  change G.Dom (pds w z (p, r)) _
  rcases split_word w with ⟨u, rfl⟩ | ⟨u, h⟩
  · refine Dom.zero.congr ?_
    evt [hz _ (show u.length ≤ k by simpa using hk)] with hz
    rw [← pds_left _ hz]
    simp [z]
  · have hlen : (u.length : ℕ∞) + 1 ≤ k := by rwa [h.length_eq, List.length_append] at hk
    have hu : (u.length : ℕ∞) ≤ l := by simpa using hlen.trans hkl
    have hu' : u ∈ M := M.sub (List.sublist_append_left ..) (M.perm h hm)
    have he : Ev (pd (Sum.inr ()) z =ᶠ[𝓝 (p, r)] g) := by
      evt [hd, tracks_pd (le_trans le_add_self hlen) hz] with hd hz
      filter_upwards [hd, hz] with q hd hz
      exact hz.unique (hd.sub_const (f (q.1, r)))
    refine ((hg.bound u hu hu').congr ?_).congr_right ?_
    · evt [he, hz _ hk] with he hz
      rw [pds_perm h hz, pds_snoc, pds_congr _ he]
    · evt []
      rw [(h.map _).prod_eq]
      simp [mul_comm, mul_left_comm, mul_assoc]

/-- Mixed estimates given a moving-slice trace and a lower-order
equation bound. Recover the fixed trace by composition. -/
theorem mixed_step {a : ℋ (P → ℝ)} (hkl : k ≤ l + 1)
    (hf : UCAt k f (p, a p)) (hd : Tracks f g p (a p))
    (hg : G.Sym l g (p, a p) (Sum.elim c (fun _ => τ)) (τ * W) m.left)
    (ha : G.Fits k a p c (fun _ => τ) m)
    (hx : G.Drift k (fun q => f (q, a q)) p c W m) :
    G.Drift k f (p, a p) (Sum.elim c (fun _ => τ)) W m.left := by
  have hz := (slice hkl hf hd hg).drift
  have hr : G.Drift k (fun q => f (q, a p)) p c W m := by
    simpa using hx.sub (hz.graph ha)
  simpa using hz.add (hr.extra _ _)

/-- Complementary estimate between fixed slices. -/
theorem sym_progress [CompleteSpace E] {s t : ℋ ℝ}
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      Tracks f g p r ∧ G.Sym k g (p, r) (Sum.elim c (fun _ => τ)) W) :
    G.Sym k (fun q => f (q, t) - f (q, s)) p c ((t - s) * W) := /-impl-/ by
  refine (sym_intervalIntegral (a := s) (b := t) (f := fun q r => g (q, r))
    (fun r hr => (h r hr).2.uc)
    (fun r hr => (h r hr).2.comp (f := fun q => (q, r))
      ((fly G k p c).prodMk (.const r)))).congr ?_
  let Good : ℋ (P × ℝ → Prop) := fun z =>
    HasDerivAt (fun r => f (z.1, r)) (g z) z.2 ∧ ContinuousAt g z
  have he : Ev (∀ r ∈ uIcc s t, ∀ᶠ z in 𝓝 (p, r), Good z) := by
    refine Ev.forall_imp.mpr fun r hr => ?_
    evt [(h r hr).1, (h r hr).2.uc 0 bot_le] with hd hg
    exact hd.and (hg.ev_nat.mono fun _ h => h.continuousAt)
  evt [he]
  have he' : ∀ᶠ q in 𝓝 p, ∀ r ∈ uIcc s t, Good (q, r) :=
    isCompact_uIcc.eventually_forall_of_forall_eventually he
  filter_upwards [he'] with q hq
  refine (ftc_uIcc (f := fun r => f (q, r))
    (fun r hr => (hq r hr).1.hasDerivWithinAt)
    (ContinuousOn.intervalIntegrable ?_)).symm
  exact fun r hr => ((hq r hr).2.comp
    (f := fun u => (q, u)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
end

/-! ## Abstract induction -/

omit [Fintype ι] in
/-- Commute spatial derivatives through a time derivative. -/
theorem rate_pds [CompleteSpace E] {x : P} {r : ℝ} {y f : P × ℝ → E} (w : List ι)
    (hy : CAt w.length y (x, r)) (hf : CAt w.length f (x, r))
    (h : ∀ᶠ z in 𝓝 (x, r), HasDerivAt (fun t => y (z.1, t)) (f z) z.2) :
    HasDerivAt (fun t => pds w (fun q => y (q, t)) x)
      (pds w (fun q => f (q, r)) x) r ∧
      ContinuousAt (fun t => pds w (fun q => f (q, t)) x) r := by
  let Y (t : ℝ) (q : P) := y (q, t)
  let F (t : ℝ) (q : P) := f (q, t)
  have hy' : CAt w.length (uncurry Y) (r, x) :=
    hy.comp (r, x) (f := Prod.swap) (contDiffAt_snd.prodMk contDiffAt_fst)
  have hf' : CAt w.length (uncurry F) (r, x) :=
    hf.comp (r, x) (f := Prod.swap) (contDiffAt_snd.prodMk contDiffAt_fst)
  refine ⟨?_, (hf'.pds_joint (l := 0) w (by simp)).continuousAt.comp
    (f := fun t => (t, x)) (continuousAt_id.prodMk continuousAt_const)⟩
  have hyj := joint_of_contDiffAt hy'
  have hfj := joint_of_contDiffAt hf'
  have h' := (show ContinuousAt Prod.swap (r, x) from continuous_swap.continuousAt).eventually h
  have hd := hasDerivAt_iteratedFDeriv hyj hfj h'
  let L := ContinuousMultilinearMap.apply ℝ _ E (fun i => axis P (w.get i))
  change HasDerivAt (fun t => pds w (Y t) x) (pds w (F r) x) r
  rw [pds_eq_iter w hfj.contDiffAt]
  refine (L.hasFDerivAt.comp_hasDerivAt _ hd).congr_of_eventuallyEq ?_
  filter_upwards [(show ContinuousAt (fun t => (t, x)) r by fun_prop).eventually (hyj _ le_rfl)]
    with t ht
  exact pds_eq_iter w ht.1

section

variable {s t r : ℋ ℝ}

/-- Homogeneous propagation estimate up to every intermediate time. -/
def Carries (G : Gauge) (A : ℋ (ℝ → E →L[ℝ] E)) (s t : ℋ ℝ) (π : J → E →L[ℝ] F)
    (W : ℋ (ℝ → J → ℝ)) : Prop :=
  ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → CarriesTo G A s r π W

variable {b : ℋ (ℝ → ℝ)} {π : J → E →L[ℝ] F} {W : ℋ (ℝ → J → ℝ)}

/-- Hypotheses to propagate symbol bounds (at fixed times) in an ODE.
The state is measured by π, scales W may depend on time.
In particular we ask that
* the linearized evolution respect those scales;
* the velocity respond (modulo a linear part) at L¹ rate b. -/
structure AlongCore (G : Gauge) (k : ℕ∞) (v : ℋ (P → ℝ → E → E)) (y : ℋ (P × ℝ → E))
    (p : ℋ P) (s t : ℋ ℝ) (c : ℋ (ι → ℝ)) (m : Mask ι) (π : J → E →L[ℝ] F)
    (W : ℋ (ℝ → J → ℝ)) (b : ℋ (ℝ → ℝ)) : Prop where
  reg (r : ℋ ℝ) (_ : Ev (r ∈ uIcc s t)) :
    UCAt k y (p, r)
  field (r : ℋ ℝ) (_ : Ev (r ∈ uIcc s t)) :
    UCAt k (fun q : P × ℝ × E => v q.1 q.2.1 q.2.2) (p, r, y (p, r))
  tracks (r : ℋ ℝ) (_ : Ev (r ∈ uIcc s t)) :
    Tracks y (fun q => v q.1 q.2 (y q)) p r
  carries : Carries G (fun r => fderiv ℝ (v p r) (y (p, r))) s t π W
  mass : Mass G b s t
  response (r : ℋ ℝ) (_ : Ev (r ∈ uIcc s t)) :
    Response G k (fun q => v q r) p (y (p, r)) c m π (W r) (fun j => b r * W r j)

/-- Additional hypothesis to capture time regularity at cost τ:
prescribe symbol bounds for the velocity along the solution, conditioned
at any order on having bounds through that order for y itself. -/
structure Along (G : Gauge) (k : ℕ∞) (v : ℋ (P → ℝ → E → E)) (y : ℋ (P × ℝ → E))
    (p : ℋ P) (s t : ℋ ℝ) (c : ℋ (ι → ℝ)) (m : Mask ι) (π : J → E →L[ℝ] F)
    (W : ℋ (ℝ → J → ℝ)) (b τ : ℋ (ℝ → ℝ)) : Prop
    extends AlongCore G k v y p s t c m π W b where
  velocity (r : ℋ ℝ) (_ : Ev (r ∈ uIcc s t)) (l : ℕ∞) (_ : l ≤ k)
    (_ : ∀ j, G.Drift l (fun q => π j (y q)) (p, r) (Sum.elim c (fun _ => τ r)) (W r j) m.left)
    (j : J) :
    G.Sym l (fun q => π j (v q.1 q.2 (y q))) (p, r)
      (Sum.elim c (fun _ => τ r)) (τ r * W r j) m.left

namespace AlongCore

variable {v : ℋ (P → ℝ → E → E)} {y : ℋ (P × ℝ → E)}
  (h : AlongCore G k v y p s t c m π W b)
include h

omit [Fintype ι] in
theorem slice_uc (hr : Ev (r ∈ uIcc s t)) :
    UCAt k (fun q => y (q, r)) p := by
  exact UCAt.comp (f := fun q => (q, r)) (h.reg _ hr)
    (UCAt.of_ev (Ev.all (contDiffAt_id.prodMk contDiffAt_const)))

omit [Fintype ι] in
theorem coeff (hk : 1 ≤ k) :
    Ev (Coeff (fun u => fderiv ℝ (v p u) (y (p, u))) s t) := by
  refine Ev.forall_imp.mpr fun u hu => ?_
  evt [(h.field u hu).ev_one hk, (h.reg u hu).ev_one hk] with hv hy
  refine ContDiffAt.fderiv (n := 1) ?_ ?_ (by simp)
  · exact hv.comp (f := fun z => (p, z)) _ (contDiffAt_const.prodMk contDiffAt_id)
  · exact (hy.lower bot_le).comp (f := fun u => (p, u)) _ (contDiffAt_const.prodMk contDiffAt_id)

variable [CompleteSpace E] [CompleteSpace F]

/-- Carry the drift estimates at fixed times, given them at the start. -/
theorem spatial
    (hs : ∀ j, G.Drift k (fun q => π j (y (q, s))) p c (W s j) m)
    (hr : Ev (r ∈ uIcc s t)) (j) :
    G.Drift k (fun q => π j (y (q, r))) p c (W r j) m := by
  refine Drift.of_fin fun n hn => ?_
  induction n generalizing r j with
  | zero => exact .build0 (((h.slice_uc hr).clm (π j)).lower hn)
  | succ n ih =>
    have hn' : (n : ℕ∞) ≤ k := le_trans (Nat.cast_le.mpr (Nat.le_succ _)) hn
    refine ⟨((h.slice_uc hr).clm (π j)).lower hn, fun w hne hw hm => ?_⟩
    have hwk := hw.trans hn
    rcases lt_or_eq_of_le (Nat.cast_le.mp hw) with hlt | he
    · exact (ih hr j hn').bound w hne (by exact_mod_cast Nat.le_of_lt_succ hlt) hm
    -- The derivative z solves the linearized equation forced by f.
    let A : ℋ (ℝ → E →L[ℝ] E) := fun u => fderiv ℝ (v p u) (y (p, u))
    let V : ℋ (P × ℝ → E) := fun q => v q.1 q.2 (y q)
    let z : ℋ (ℝ → E) := fun u => pds w (fun q => y (q, u)) p
    let f : ℋ (ℝ → E) := fun u => pds w (fun q => V (q, u)) p - A u (z u)
    have hA : Ev (Coeff A s r) := by
      evt [h.coeff (le_trans (Nat.cast_le.mpr (Nat.succ_pos _)) hn), hr] with hA hr
      exact hA.mono left_mem_uIcc hr
    have hs' (i) := dom_pds (π i) (h.slice_uc (Ev.all left_mem_uIcc)) (hs i) w hne hwk hm
    refine ((h.carries _ hr).dom_sol hA (h.mass.mono (Ev.all left_mem_uIcc) hr)
      (y := z) (f := f) ?_ hs' ?_ j).congr
      (((h.slice_uc hr) _ hwk).mono fun hy => (pds_clm _ _ hy).symm)
    · suffices Ev (∀ u ∈ uIcc s r, HasDerivAt z (A u (z u) + f u) u ∧ ContinuousAt f u) from
        this.mono fun hz => ⟨(continuousOn_of_forall_continuousAt
          (fun u hu => (hz u hu).2)).intervalIntegrable,
          fun u hu => (hz u hu).1.hasDerivWithinAt⟩
      refine Ev.forall_imp.mpr fun u hu => ?_
      have hu' := mem_of_prefix hr hu
      evt [(h.reg u hu') _ hwk, (h.field u hu') _ hwk, h.tracks u hu', hA, hu] with hy hv ht hA hu
      have hV : CAt w.length V (p, u) :=
        hv.comp (f := fun q : P × ℝ => (q.1, q.2, y q)) (p, u)
          (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk hy))
      obtain ⟨hd, hc⟩ := rate_pds w hy hV ht
      exact ⟨by simpa [f, z], hc.sub ((hA u hu).continuousAt.clm_apply hd.continuousAt)⟩
    · -- The lower-order estimates suffice to bound the forcing.
      intro u hu
      have hu' := mem_of_prefix hr hu
      refine (h.response _ hu').dom ?_ (h.slice_uc hu') hn
        (fun i => ih hu' i hn') w he hm
      exact UCAt.comp (x := (p, y (p, u))) (k := k)
        (g := fun q : P × ℝ × E => v q.1 q.2.1 q.2.2)
        (f := fun q : P × E => (q.1, u, q.2)) (h.field u hu')
        (UCAt.of_ev (Ev.all (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))))

end AlongCore

namespace Along

variable {v : ℋ (P → ℝ → E → E)} {y : ℋ (P × ℝ → E)} {τ : ℋ (ℝ → ℝ)}

/-- At a fixed event, infer joint drift given drift on one slice. -/
private theorem mixed {a : ℋ (P → ℝ)} (h : Along G k v y p s t c m π W b τ)
    (hr : Ev (a p ∈ uIcc s t))
    (ha : G.Fits k a p c (fun _ => τ (a p)) m)
    (hx : ∀ j, G.Drift k (fun q => π j (y (q, a q))) p c (W (a p) j) m)
    (j) :
    G.Drift k (fun q => π j (y q)) (p, a p) (Sum.elim c (fun _ => τ (a p))) (W (a p) j) m.left := by
  have hu (j) := (h.reg _ hr).clm (π j)
  refine Drift.of_fin fun n hn => ?_
  induction n generalizing j with
  | zero => exact .build0 ((hu j).lower hn)
  | succ n ih =>
    have hn' : (n : ℕ∞) ≤ k := le_trans (Nat.cast_le.mpr (Nat.le_succ _)) hn
    refine mixed_step le_rfl ((hu j).lower hn) ?_
      (h.velocity (a p) hr n hn' (fun i => ih i hn') j)
      (ha.lower hn) ((hx j).lower hn)
    unfold Tracks
    evt [h.tracks _ hr] with ht
    exact ht.mono fun _ hd => (π j).hasFDerivAt.comp_hasDerivAt _ hd

variable [CompleteSpace E] [CompleteSpace F]

/-- Put it together: `mixed` at s, then `spatial`, then `mixed` at t. -/
theorem drift {a : ℋ (P → ℝ)} (h : Along G k v y p (a p) t c m π W b τ)
    (ha : G.Fits k a p c (fun _ => τ (a p)) m)
    (hx : ∀ j, G.Drift k (fun q => π j (y (q, a q))) p c (W (a p) j) m)
    (j) :
    G.Drift k (fun q => π j (y q)) (p, t) (Sum.elim c (fun _ => τ t)) (W t j) m.left := by
  let s : ℋ ℝ := a p
  have ht : Ev (t ∈ uIcc s t) := Ev.all right_mem_uIcc
  refine h.mixed ht (a := fun _ => t) (.const _) (h.spatial ?_ ht) j
  intro i
  exact (h.mixed (.all left_mem_uIcc) ha hx i).onBase

end Along

end

/-! ## Regularity for IVPs -/

variable {s t : ℋ ℝ}

omit [Fintype ι] [Axes P ι] in
/-- Flow regularity, even with variable start time. -/
theorem ivp_reg [CompleteSpace E] [CompleteSpace P] (hk : 1 ≤ k)
    {v : ℋ (P → ℝ → E → E)} {x : ℋ (P → E)} {a : ℋ (P → ℝ)}
    (ha : UCAt k a p) (hx : UCAt k x p)
    (hf : Ev (Flows (v p) (a p) t (x p)))
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc (a p) t) →
      UCAt k (fun q : P × ℝ × E => v q.1 q.2.1 q.2.2)
        (p, r, flow (v p) (a p) r (x p))) :
    UCAt k (fun q : P × ℝ => flow (v q.1) (a q.1) q.2 (x q.1)) (p, t) ∧
      Ev (∀ᶠ q in 𝓝 (p, t), Flows (v q.1) (a q.1) q.2 (x q.1)) := by
  let y : ℋ (P × ℝ → E) := fun q => flow (v q.1) (a q.1) q.2 (x q.1)
  have he (n : ℕ) (hn : (n : ℕ∞) ≤ k) :
      Ev (CAt n y (p, t) ∧ ∀ᶠ q in 𝓝 (p, t), Flows (v q.1) (a q.1) q.2 (x q.1)) := by
    let i := max 1 n
    have hi : (i : ℕ∞) ≤ k := by rw [Nat.mono_cast.map_max]; exact max_le hk hn
    have hv : Ev (∀ r ∈ uIcc (a p) t, CAt i (fun q : P × ℝ × E => v q.1 q.2.1 q.2.2)
        (p, r, flow (v p) (a p) r (x p))) :=
      Ev.forall_imp.mpr fun r hr => h r hr i hi
    evt [ha i hi, hx i hi, hf, hv] with ha hx hf hv
    obtain ⟨hr, hg⟩ := contDiffAt_flow_param (k := i) (v := v) (a := p)
      (by simp [i]) hf hv
    have hc : CAt i (fun q : P × ℝ => (q.1, a q.1, q.2, x q.1)) (p, t) :=
      contDiffAt_fst.prodMk ((ha.comp (f := Prod.fst) _ contDiffAt_fst).prodMk
        (contDiffAt_snd.prodMk (hx.comp (f := Prod.fst) _ contDiffAt_fst)))
    have hh := ContDiffAt.comp (f := fun q : P × ℝ => (q.1, a q.1, q.2, x q.1)) _ hr hc
    exact ⟨CAt.lower hh (by simp [i]), hc.continuousAt.eventually hg⟩
  exact ⟨fun n hn => (he n hn).mono fun h => h.1, (he 1 hk).mono fun h => h.2⟩

/-! ## Linear systems

Given propagator bounds by ratios w(r)/w(u), run the induction directly
in operator space with isotropic weights; this gives spatial and mixed
symbol estimates for the propagator. An extra small factor σ in estimates
for derivatives of A also passes on to those of the propagator. Pay for it
once in each source estimate via the centered A, not via the propagator
(`drop_gain`). For the mixed estimates we also ask that A itself (with
joint derivatives) be small like σ times the time cost. -/

section Linear

variable [CompleteSpace E]
open ContinuousLinearMap

omit [Axes P ι] [Fintype ι] in
private theorem reg_prop {B : P → ℝ → E →L[ℝ] E} {x : P}
    {a : P → ℝ} {t : ℝ} {n : ℕ} (ha : CAt n a x)
    (h : ∀ r ∈ uIcc (a x) t, CAt n (uncurry B) (x, r)) :
    CAt n (fun q : P × ℝ => prop (B q.1) (a q.1) q.2) (x, t) ∧
      Coeff (B x) (a x) t ∧
      ∀ᶠ q in 𝓝 (x, t), HasDerivAt (prop (B q.1) (a q.1))
        ((B q.1 q.2).comp (prop (B q.1) (a q.1) q.2)) q.2 := by
  let F (q : P × ℝ) := (q.1, a q.1, q.2)
  have hF : CAt n F (x, t) := contDiffAt_fst.prodMk
    ((ha.comp (f := Prod.fst) _ contDiffAt_fst).prodMk contDiffAt_snd)
  have h0 := contDiffAt_prop_param (A := B) (k := n) h
  have e := eventually_reg_param (k := n) (p := ()) (a := x) (s := a x) (t := t)
    (A := fun _ => B) (fun r hr => joint_const_param (h r hr))
  exact ⟨(h0.comp (f := F) _ hF :), e.self_of_nhds,
    ((continuousAt_const.prodMk hF.continuousAt).eventually e).mono fun _ h => Coeff.hasDerivAt h⟩

omit [Fintype ι] [CompleteSpace E] in
private theorem drop_gain {w σ : ℋ ℝ} {y : ℋ (P → E)}
    (hy : G.Drift k y p c (σ * w) m)
    (hσ : G.Dom σ 1) (h : G.Dom (y p) w) : G.Sym k y p c w m :=
  (hy.mono ((hσ.mul_right w).congr_right (Ev.all (one_mul _)))).sym h

section
variable {A : ℋ (P → ℝ → E →L[ℝ] E)}
  {w b τ : ℋ (ℝ → ℝ)} {σ : ℋ ℝ} {a : ℋ (P → ℝ)}
  (hb : Mass G b (a p) t)
  (hw : Ev (∀ r ∈ uIcc (a p) t, w r ≠ 0)) (hσ : G.Dom σ 1)
  (hp : ∀ r : ℋ ℝ, Ev (r ∈ uIcc (a p) t) → ∀ u : ℋ ℝ, Ev (u ∈ uIcc (a p) r) →
    G.Dom (prop (A p) u r) (w r / w u))
include hb hw hσ hp

omit [Fintype ι] in
private theorem prop_core
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc (a p) t) →
      UCAt k (uncurry A) (p, r) ∧
      G.Drift k (fun q => A q r) p c (σ * b r) m)
    (ha : UCAt k a p) :
    AlongCore G k (fun q r z => compL ℝ E E E (A q r) z)
      (fun q => prop (A q.1) (a q.1) q.2) p (a p) t c m
      (fun _ : Unit => ContinuousLinearMap.id ℝ _) (fun r _ => σ * (w r / w (a p))) b := by
  let s : ℋ ℝ := a p
  let B := compL ℝ E E E
  let y : ℋ (P × ℝ → E →L[ℝ] E) := fun q => prop (A q.1) (a q.1) q.2
  have hA (n : ℕ) (hn : (n : ℕ∞) ≤ k) :
      Ev (∀ r ∈ uIcc s t, CAt n (uncurry A) (p, r)) :=
    Ev.forall_imp.mpr fun r hr => (h r hr).1 n hn
  let v : ℋ (P → ℝ → (E →L[ℝ] E) → (E →L[ℝ] E)) := fun q r z => B (A q r) z
  have hreg (r : ℋ ℝ) (hr : Ev (r ∈ uIcc s t)) (n : ℕ) (hn : (n : ℕ∞) ≤ k) :
      Ev (CAt n y (p, r)) ∧ Ev (Coeff (A p) s r) ∧
        Tracks y (fun q => v q.1 q.2 (y q)) p r := by
    unfold Tracks
    rw [← Ev.and_iff, ← Ev.and_iff]
    evt [ha _ hn, hA _ hn, hr] with ha hA hr
    exact reg_prop (B := A) ha (fun u hu => hA _ (uIcc_subset_uIcc left_mem_uIcc hr hu))
  change AlongCore _ _ v y p s t _ _ _ _ _
  refine ⟨fun r hr n hn => (hreg r hr n hn).1, ?_,
    fun r hr => (hreg r hr 0 zero_le).2.2, ?_, hb, ?_⟩
  · intro r hr
    have := UCAt.comp (x := (p, r, y (p, r))) (f := fun q => (q.1, q.2.1)) (h r hr).1
      (UCAt.of_ev (Ev.all (contDiffAt_fst.prodMk contDiffAt_snd.fst)))
    exact this.bilinear (UCAt.of_ev (Ev.all contDiffAt_snd.snd)) B
  · -- Homogeneous propagation in the lifted equation is left composition.
    intro r hr u hu ρ z hz _
    simp only [ContinuousLinearMap.id_apply] at hz ⊢
    refine (((hp r hr u hu).bilinear (hz ()) B).congr ?_).congr_right ?_
    · evt [(hreg r hr 0 zero_le).2.1, hu] with hc hu
      simp only [v, ContinuousLinearMap.fderiv]
      exact ((hc.mono hu right_mem_uIcc).prop_compL z).symm
    · evt [hu, hr, hw]
      rw [← mul_assoc, mul_left_comm _ σ, div_mul_div_cancel₀]
      exact hw u (uIcc_subset_uIcc_left hr hu)
  · intro r hr g heg hg
    simp only [ContinuousLinearMap.id_apply] at hg ⊢
    refine ⟨B (A p r), fun _ => ?_⟩
    -- Subtract the frozen coefficient for positive-order derivatives.
    have hy : G.Dom (y (p, r)) (w r / w s) := hp _ hr _ (Ev.all left_mem_uIcc)
    have hg := drop_gain (hg ()) hσ (hy.congr (heg.mono fun h => h.symm))
    have H := ((h r hr).2.center.bilinear hg B).drift
    simpa only [ContinuousLinearMap.map_sub, sub_apply, mul_left_comm, mul_assoc] using! H

/-- Mixed propagator estimate with moving start time. -/
theorem moving_prop
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc (a p) t) →
      G.Sym k (uncurry A) (p, r) (Sum.elim c (fun _ => τ r)) (σ * τ r) m.left ∧
      G.Drift k (fun q => A q r) p c (σ * b r) m)
    (ha : G.Fits k a p c (fun _ => τ (a p)) m) :
    G.Drift k (fun q : P × ℝ => prop (A q.1) (a q.1) q.2) (p, t)
      (Sum.elim c (fun _ => τ t)) (σ * (w t / w (a p))) m.left := by
  let s : ℋ ℝ := a p
  let B := compL ℝ E E E
  let y : ℋ (P × ℝ → E →L[ℝ] E) := fun q => prop (A q.1) (a q.1) q.2
  have hy (r : ℋ ℝ) (hr : Ev (r ∈ uIcc s t)) :
      G.Dom (y (p, r)) (w r / w s) := hp _ hr _ (Ev.all left_mem_uIcc)
  let v : ℋ (P → ℝ → (E →L[ℝ] E) → (E →L[ℝ] E)) := fun q r z => B (A q r) z
  suffices Along G k v y p s t c m (fun _ : Unit => .id ℝ _)
      (fun r _ => σ * (w r / w s)) b τ by
    refine this.drift ha ?_ ()
    intro
    simp only [prop_self, ContinuousLinearMap.id_apply, y]
    exact Drift.const _
  refine ⟨prop_core hb hw hσ hp
    (fun r hr => ⟨(h r hr).1.uc, (h r hr).2⟩) ha.uc, ?_⟩
  · intro r hr l hl hy' _
    simp only [ContinuousLinearMap.id_apply] at hy' ⊢
    have H := ((h r hr).1.lower hl).bilinear (drop_gain (hy' ()) hσ (hy _ hr)) B
    simpa only [mul_left_comm, mul_assoc] using! H

end

/-- Estimate in parameters only, under correspondingly weaker hypotheses. -/
theorem spatial_prop {A : ℋ (P → ℝ → E →L[ℝ] E)}
    {w b : ℋ (ℝ → ℝ)}
    (hb : Mass G b s t)
    (hw : Ev (∀ r ∈ uIcc s t, w r ≠ 0))
    (hp : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∀ u : ℋ ℝ, Ev (u ∈ uIcc s r) →
      G.Dom (prop (A p) u r) (w r / w u))
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      UCAt k (uncurry A) (p, r) ∧ G.Drift k (fun q => A q r) p c (b r) m) :
    G.Sym k (fun q => prop (A q) s t) p c (w t / w s) m := by
  have hc := prop_core (a := fun _ => s) (m := m) (k := k) (c := c) (A := A) (p := p)
    hb hw (σ := 1) Dom.refl hp (by simpa) (UCAt.of_ev (.all contDiffAt_const))
  simp only [one_mul] at hc
  refine (hc.spatial ?_ (Ev.all right_mem_uIcc) ()).sym
    (hp _ (Ev.all right_mem_uIcc) _ (Ev.all left_mem_uIcc))
  intro
  simp only [prop_self, ContinuousLinearMap.id_apply]
  exact Drift.const _

end Linear

end Ode

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
