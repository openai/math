module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler.Basin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler.Steam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.RoofAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.FloorAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactShapeAPI

/-!
# Stabilized leading machine

`SteamAPI`: leading operator with high-order win test. Used in PRS III.I.

* Pay in shape gauges for the local wave and the perturbing
  potential (`wc_est` and uses). `Deck` is just the budget case for
  use at the Desk, given Floquet twist of affordable size, modulus ≥1.
* `refit`: we clear potential, only the first-order local terms
  fixed, then add feedback; `Gate` records the wires (FIR). Check
  that this stabilized machine differs just in order zero from the
  chamber wave (`Deck.defect`). Modularity also in principal:
  replace that, leaving the lower-order part (including wires)
  exactly the same. Budget at high order from an assumed `Fort`,
  via Roof (`Deck.win`; also `Deck.plan` allowing the replacement).
* `Pilot`: feedback at frozen (raw and potential-cleared)
  machine, via Floor. Promotes to Fort after any qualifying
  perturbation. Use for actual machine as well as principal
  substitutions (`Ready.fort`), by the weather estimates — for
  substitution, high-norm negligibility gives also the required less
  stringent but pointwise low-norm proximity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open Cyl EAlg WJ Set Filter House Ultra Storm
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Outward.Exact

/-! ## Shape estimates for local waves -/

section
variable {B : Budget} {P : Hy ℝ} {z : Hy ℂ} {a : Hy ℝ} {s : ℕ}
  {E F : Type}
  [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]
  [NormedSpace ℂ E] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F]
  {u : Hy (Ground E)} {v : Hy (Ground F)}

open ContinuousLinearMap

lemma shape_pair
    (hu : u ≲g[B, shape P z s] a) (hv : v ≲g[B, shape P z s] a) :
    (fun t x => (u t x, v t x)) ≲g[B, shape P z s] a := by
  refine (shape_evValid.add (hu.shape_clm (inl ℂ E F)) (hv.shape_clm (inr ℂ E F))).congr ?_
  refine .of_forall ?_
  intro; funext t x; simp

lemma shape_pi {I : Type} [Fintype I] {v : Hy (Ground (I → E))}
    (h : ∀ i, (fun t x => v t x i) ≲g[B, shape P z s] a) :
    v ≲g[B, shape P z s] a := by
  classical
  let w : Hy (I → Ground (I → E)) := fun i t x => Pi.single i (v t x i)
  have he : Ev (∑ i, w i = v) := by
    refine .of_forall ?_
    intro; funext t x i
    simp [Finset.sum_apply, w, Pi.single_apply]
  exact (shape_evValid.sum (fun i _ => (h i).shape_clm
    (ContinuousLinearMap.single ℂ (fun _ : I => E) i))).congr he

variable [FiniteDimensional ℝ E] [ShapeAPI] {j : ℕ}

lemma shape_first (h : Fund B P z) (hu : u ≲g[B, shape P z s] a)
    (hs : 4 ≤ s) (hj : j+1 ≤ s) :
    u.j1 ≲g[B, shape P z j] a := by
  have hc := (h.shape_cd hu.mem).mono fun hc => hc.of_le (by omega : 1 ≤ _)
  exact shape_pair (hu.shape_lower (by omega))
    (shape_pi (h.cost.deriv (hu.shape_lower hj) hc))

lemma shape_second (h : Fund B P z) (hu : u ≲g[B, shape P z s] a)
    (hs : 5 ≤ s) (hj : j+2 ≤ s) :
    u.j2 ≲g[B, shape P z j] a := by
  refine shape_pair (shape_first h hu (by omega) (by omega)) ?_
  apply shape_pi
  intro i
  apply shape_pi
  intro k
  have hc := (h.shape_cd hu.mem).mono fun hc => hc.of_le (by omega : 1 ≤ _)
  have hk := h.cost.deriv (hu.shape_lower (by omega : s-1+1 ≤ s)) hc k
  have hc' := (h.shape_cd hk.mem).mono fun hc => hc.of_le (by omega : 1 ≤ _)
  have hi := h.cost.deriv (hk.shape_lower (by omega : j+1 ≤ s-1)) hc' i
  simp only [Ground.uncurry_curry] at hi
  exact hi

end

variable {I : Type} [Fintype I]

abbrev Room (I : Type) := Ground (LC I ℝ)
abbrev CxWave (I : Type) := Ground (I → ℂ)

def couple : LC I ℝ →L[ℝ] Jet2 (I → ℂ) →L[ℝ] I → ℂ :=
  (LC.residL I ℂ).comp toComplexL

lemma wc_sub (L L' : Room I) (u : CxWave I) :
    wcC L u - wcC L' u = wcC (L-L') u := by
  funext t x
  exact (congrArg (fun g => g (u.j2 t x)) (map_sub couple (L t x) (L' t x))).symm

section

variable {B : Budget} {R : Hy ℝ → Hy ℝ → Prop} [GRel R B]
  {L : Hy (Room I)} {P : Hy ℝ} {z : Hy ℂ} {r : ℝ} {s j : ℕ}
  {u : Hy (CxWave I)} {a : Hy ℝ}
  [Micro.TorBoxAPI]

lemma wc_est (hl : GBound R (shapeR P s) L 1) (hs : 3 ≤ s) (hj : j ≤ s)
    (hu : Ev (InBall r u))
    {w : Hy (Ground (Jet2 (I → ℂ)))}
    (hw : w ≲g[B, shape P z j] a)
    (he : Ev (∀ t x, (L t x).toComplex.resid (w t x) = wcC L u t x)) :
    GBound R (shaped P z r j) (wcC L u) a := by
  refine GBound.to_shaped ?_ (hu.mono fun h => h.wcC L)
  have h := hl.shape_bilin hw hs hj couple
    (fun _ _ _ => complex_smul_resid ..)
  simp only [one_mul] at h
  exact h.congr (he.mono fun e => funext fun t => funext (e t))

omit [Micro.TorBoxAPI] in
lemma resid_unsee (l : LC I ℝ) (h : l.a = 0) (v : Jet2 (I → ℂ)) :
    l.toComplex.resid (v.1, 0) = l.toComplex.resid v := by
  have ha : l.toComplex.a = 0 := h
  simp [LC.resid, boxJet, ha]

omit [Micro.TorBoxAPI] in
lemma resid_ignore (l : LC I ℝ) (h : l.a = 0) (h' : l.b = 0) (v : Jet2 (I → ℂ)) :
    l.toComplex.resid ((v.1.1, 0), 0) = l.toComplex.resid v := by
  rw [← resid_unsee l h v]
  have hb : l.toComplex.b = 0 := by
    change (fun i => (l.b i).map Complex.ofReal) = 0
    rw [h']
    ext
    simp
  simp [LC.resid, LC.lower, hb]

lemma wc_zero (hl : GBound R (shapeR P s) L 1) (hs : 3 ≤ s) (hj : j ≤ s)
    (hu : u ≲g[B, shaped P z r j] a)
    (h : Ev (∀ t x, (L t x).a = 0 ∧ (L t x).b = 0)) :
    GBound R (shaped P z r j) (wcC L u) a :=
  wc_est hl hs hj hu.shaped_ball
    (shape_pair (shape_pair hu.from_shaped shape_evValid.zero) shape_evValid.zero)
    (h.mono fun h t x => resid_ignore _ (h t x).1 (h t x).2 (u.j2 t x))

variable [ShapeAPI]

lemma wc_first (h : Fund B P z)
    (hl : GBound R (shapeR P s) L 1) (hs : 4 ≤ s)
    (hu : u ≲g[B, shaped P z r s] a)
    (he : Ev (∀ t x, (L t x).a = 0)) :
    GBound R (shaped P z r (s-1)) (wcC L u) a :=
  wc_est hl (by omega) (by omega) hu.shaped_ball
    (shape_pair (shape_first h hu.from_shaped hs (by omega)) shape_evValid.zero)
    (he.mono fun he t x => resid_unsee _ (he t x) (u.j2 t x))

lemma wc_second (h : Fund B P z)
    (hl : GBound R (shapeR P s) L 1) (hs : 5 ≤ s)
    (hu : u ≲g[B, shaped P z r s] a) :
    GBound R (shaped P z r (s-2)) (wcC L u) a :=
  wc_est hl (by omega) (by omega) hu.shaped_ball
    (shape_second h hu.from_shaped hs (by omega))
    (.of_forall fun _ _ => rfl)

end

section

variable {P r : ℝ} {z : ℂ} {s : ℕ}

lemma op_lin (L : Room I) (d) :
    GLin (shaped P z r s) (op L d) where
  add _ _ := map_add _ _ _
  smul _ _ _ := LinearMap.map_smul_of_tower ..

variable [ShapeAPI]

lemma shaped_cd (hp : 0 < P) (hz : z ≠ 0) (hs : 5 ≤ s)
    {u : CxWave I} (hu : (shaped P z r s).mem u) : u.Class 2 univ :=
  ((shape_rules hp hz).cd (shaped_mem.mp hu).2).of_le (by omega)

lemma wc_lin (hp : 0 < P) (hz : z ≠ 0) (hs : 5 ≤ s) (L : Room I) :
    GLin (shaped P z r s) (wcC L) := by
  have he (u : CxWave I) (hu : (shaped P z r s).mem u) :=
    (op_off L (shaped_cd hp hz hs hu)).symm
  constructor
  · intro x y hx hy
    rw [he _ (shaped_valid.add_mem hx hy), he _ hx, he _ hy, map_add]
  · intro a x hx
    rw [he _ (shaped_valid.smul_mem a hx), he _ hx, LinearMap.map_smul_of_tower]

end

/-! ## The polynomial shape budget -/

variable {D : Desk} {z : Hy ℂ} {r : ℝ} {s : ℕ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Pays (D : Desk) (s : ℕ) (u : Hy (Ground E)) : Prop :=
  u ≲g[cost D, shapeR D.P s] 1

lemma Pays.mem {u : Hy (Ground E)} (h : Pays D s u) :
    Ev ((shapeR D.P s).mem u) :=
  GBound.mem h

lemma pays_zero : Pays (E := E) D s 0 :=
  shapeR_evValid.zero

variable [ShapeAPI] [FiniteDimensional ℝ E]

lemma Bill.pays {f : Hy (V 4 → E)} (h : Bill (cost D) D.p f)
    (hp : Purse (cost D) D.P) (s : ℕ) :
    Pays D s (Ground.curry f) :=
  hp.cost.of_iso ((h.iso s).map (.of_forall fun _ h => Ground.Iso_mono h (subset_univ _)))
    ((h.clear s).mono Clear.time) ((h.clear s).mono Clear.per) (h.class' s)

lemma tiny_shape {f : Hy (V 4 → E)} (h : Fraction (cost D) f)
    (hp : Purse (cost D) D.P) (hc : Ev (Clear s D.p f)) :
    Ground.curry f ≺₀g[cost D, shapeR D.P s] 1 :=
  hp.cost.of_iso ((h.iso s).map (.of_forall fun _ h => Ground.Iso_mono h (subset_univ _)))
    (hc.mono Clear.time) (hc.mono Clear.per) (hc.mono Clear.class_curry)

lemma Pays.clear {f : Hy (Ground E)} (h : Pays D s f)
    (hp : Purse (cost D) D.P) (hs : coat ≤ s - 3) :
    Ev (Clear coat D.p f.uncurry) := by
  filter_upwards [hp.pos, h.mem] with _ hp h
  have hr := shapeR_rules (E := E) hp
  have hc := (hr.cd h).of_le hs
  refine ⟨?_, by simpa using hr.per h, by simpa using! hr.turn h⟩
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  simpa using hc (y 0) trivial (sp y)

end

structure Deck (D : Desk) (z : Hy ℂ) : Prop extends Fund (cost D) D.P z where
  std : Std 1 D.P
  period : Ev (1 ≤ D.P)
  high : Ev (1 ≤ ‖z‖)
  sub : Budget.subpow 1 D.K ≤ cost D
  level : Budget.level 1 ≤ cost D

lemma deck (h : D.RawOK) (hz : Ev (1 ≤ ‖z‖)) (hz' : ‖z‖ ≲[cost D] 1) :
    Deck D z := by
  have hs := std_period h
  have hp : Ev (1 ≤ D.P) := h.two_le_p.mono period_ge
  have hl : Budget.subpow 1 D.K ≤ cost D :=
    (h.huge.subpow_anti (by decide)).trans (Budget.subpow_le_poly ..)
  have hg : Budget.level 1 ≤ cost D := by
    apply le_trans _ hl
    rintro x ⟨c, hc, hx⟩
    ugrow [hx, hc.subpow_ok D.K]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, hz', ?_⟩, hs, hp, hz, hl, hg⟩
  · exact hp.mono (lt_of_lt_of_le zero_lt_one)
  · ugrow [hg, hs.level_bound]
  · ugrow [hp]
  · exact hz.mono fun h => norm_pos_iff.mp (one_pos.trans_le h)
  · ugrow [hz]

namespace Deck

variable [ShapeAPI] (h : Deck D z) {L L' : Hy (Room I)}

include h

lemma cd (hs : 5 ≤ s) {u : Hy (CxWave I)} (hu : Ev ((shaped D.P z r s).mem u)) :
    Ev (u.Class 2 univ) :=
  filter_all _ => shaped_cd ¡(h.pos) ¡(h.ne) hs ¡hu

lemma lin (hs : 5 ≤ s) :
    Ev (GLin (shaped D.P z r s) (wcC L)) :=
  filter_all _ => wc_lin ¡(h.pos) ¡(h.ne) hs _

variable [Micro.TorBoxAPI]

lemma sealOp (hl : ∀ s, Pays D s L) :
    Seal D.K D.P z r (wcC L) where
  runs s hs :=
    have hs' : 5 ≤ s := by omega
    ⟨h.lin hs', fun hu => wc_second h.toFund (hl s) hs' hu⟩

lemma sealNear (ht : ∀ s, L - L' ≺₀g[cost D, shapeR D.P s] 1) :
    SealNear D.K D.P z r (wcC L) (wcC L') where
  near hu s :=
    (wc_second h.toFund (ht (s+5)) (by omega) (hu (s+5)) |>.shaped_lower (by omega)).congr
      (.of_forall (wc_sub ..).symm)

end Deck

/-! ## Solver retaining just the first-order part -/

abbrev Panel := Ground (Mat 4 4)

/-- Keep non-divergence first-order coefficient, discard potential, substitute principal part. -/
def refit (L : Room I) (A : Panel) : Room I :=
  fun t x => (A t x, (L t x).b, 0)

variable {L : Hy (Room I)} {A : Hy Panel}

lemma Pays.top (hl : Pays D s L) : Pays D s (topA L) :=
  GBound.shapeR_clm hl (ContinuousLinearMap.fst ..)

open ContinuousLinearMap in
lemma Pays.refit (hl : Pays D s L) (ha : Pays D s A) :
    Pays D s (refit L A) := by
  let i : Mat 4 4 →L[ℝ] LC I ℝ := inl ..
  let c : LC I ℝ →L[ℝ] LC I ℝ :=
    .prod 0 (.prod ((fst ..).comp (snd ..)) 0)
  refine (shapeR_evValid.add (GBound.shapeR_clm ha i) (GBound.shapeR_clm hl c)).congr ?_
  refine .of_forall (funext fun t => funext fun x => ?_)
  change ((A t x, 0, 0) : LC I ℝ) + ((0, (L t x).b, 0) : LC I ℝ) = _
  rw [Boiler.refit, Prod.mk_add_mk, Prod.mk_add_mk, add_zero, zero_add, zero_add]

lemma principal (L : Room I) (A : Panel) (d) {u : CxWave I} (hu : u.Class 2 univ)
    (t x) :
    (pairing (op (refit L A) d u)).re t x = -boxJet (A t x) ((pairing u).re.j2 t x).2 +
      (pairing (op (refit L 0) d u)).re t x := by
  simp only [Cx.re, pairing_op, mach_delay _ d, LinearMap.add_apply, Pi.add_apply,
    mach_off _ (Class_pairing hu 1) trivial]
  have hz : ∀ h, boxJet (refit L 0 t x).a h = (0 : I → ℝ) := by
    intro h; simp [boxJet, refit, LC.a]
  rw [LC.resid, LC.resid, hz, zero_add, neg_add, add_assoc]
  rfl

structure Gate (D : Desk) (r : ℝ) (d : Hy (FIR I)) : Prop where
  std : Std 1 d
  wire : Wire 1 r D.P d d
  nice (j : ℕ) : Ev (d.Nice D.P j)

namespace Deck
variable [RoofAPI] {d : Hy (FIR I)} (h : Deck D z) (g : Gate D r d)
include h g

lemma sends (j : ℕ) : Sends (cost D) D.P d j :=
  RoofAPI.sendStd h.std h.period g.std g.nice h.level j

variable {u : Hy (CxWave I)} {a : Hy ℝ}

lemma smoothing (j : ℕ) (hc : Ev (u.Class 2 univ))
    (hu : u ≲g[cost D, shaped D.P z r 0] a) :
    op L (d.toDelay D.P) u - wcC L u ≲g[cost D, shaped D.P z r j] a := by
  refine (g.wire.act h.std h.period h.level h.high h.zupper g.nice (h.sends g j) hc hu).congr ?_
  filter_upwards [hc] with _ hc
  rw [op_delay, LinearMap.add_apply, op_off _ hc, add_sub_cancel_left]

lemma bulk {j : ℕ} (hc : Ev (u.Class 2 univ))
    (hu : u ≲g[cost D, shaped D.P z r s] a)
    (hw : wcC L u ≲g[cost D, shaped D.P z r j] a) :
    op L (d.toDelay D.P) u ≲g[cost D, shaped D.P z r j] a := by
  simpa using shaped_evValid.add
    (h.smoothing g j hc (hu.shaped_lower (Nat.zero_le _)) (L := L)) hw

variable [Micro.TorBoxAPI]

lemma defect (hs : 5 ≤ s) (hl : Pays D s L)
    (hc : Ev (u.Class 2 univ)) {j : ℕ} (hj : j ≤ s)
    (hu : u ≲g[cost D, shaped D.P z r j] a) :
    op (refit L (topA L)) (d.toDelay D.P) u - wcC L u ≲g[cost D, shaped D.P z r j] a := by
  let L' : Hy (Room I) := refit L (topA L)
  have hd := wc_zero (shapeR_evValid.sub (hl.refit hl.top) hl) (by omega) hj hu
    (.of_forall fun _ _ => ⟨sub_self _, sub_self _⟩)
  simp only [← wc_sub] at hd
  simpa only [L', sub_add_sub_cancel] using shaped_evValid.add
    (h.smoothing g j hc (hu.shaped_lower (Nat.zero_le _)) (L := L')) hd

variable [ShapeAPI]

lemma lower_runs (hs : 5 ≤ s) (hl : Pays D s L) :
    Runs (cost D) (shaped D.P z r s) (shaped D.P z r (s-1))
      (op (refit L 0) (d.toDelay D.P)) :=
  ⟨.of_forall (op_lin ..), fun hu => h.bulk g (h.cd hs hu.mem) hu
    (wc_first h.toFund (hl.refit pays_zero) (by omega) hu (.of_forall fun _ _ => rfl))⟩

lemma runs (hs : 5 ≤ s) (hl : Pays D s L) :
    Runs (cost D) (shaped D.P z r s) (shaped D.P z r (s-2)) (op L (d.toDelay D.P)) :=
  ⟨.of_forall (op_lin ..), fun hu => h.bulk g (h.cd hs hu.mem) hu
    (wc_second h.toFund hl hs hu)⟩

lemma defect_runs (hs : 5 ≤ s) (hl : Pays D s L) :
    Runs (cost D) (shaped D.P z r s) (shaped D.P z r s)
      (⇑(op (refit L (topA L)) (d.toDelay D.P)) - wcC L) where
  bound hu := h.defect g hs hl (h.cd hs hu.mem) le_rfl hu
  linear := by
    filter_upwards [h.lin (L := L) (r := r) hs] with _ hw
    constructor
    · intro _ _ hx hy
      rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, hw.add hx hy, map_add, add_sub_add_comm]
    · intro a _ hx
      rw [Pi.sub_apply, Pi.sub_apply, hw.smul a hx, LinearMap.map_smul_of_tower, smul_sub]

omit [Micro.TorBoxAPI] [ShapeAPI] in
lemma win [DecidableEq I] {L₀ : Hy (Room I)} {W}
    (hf : Fort 1 D.K r D.P L₀ L W d d 0)
    (hs : 100 ≤ s) (hl : Pays D s L) :
    ∃ C : Hy ℝ, C ≲[cost D] 1 ∧ Ev (Win D.P z r s (op L (d.toDelay D.P)) C) := by
  obtain ⟨C, hC, -, hw⟩ := hf.win (by simpa using h.high) h.sub h.zupper hs hl.top
    (GBound.shapeR_lower hl (by omega)) (h.sends g _)
  exact ⟨C, hC, hw⟩

lemma bearing [DecidableEq I] {L₀ : Hy (Room I)} {W}
    (hf : Fort 1 D.K r D.P L₀ (refit L (topA L)) W d d 0)
    (hl : ∀ s, Pays D s L) :
    Bearing D.K D.P z r (wcC L) where
  win s hs := by
    have h5 : 5 ≤ s := by omega
    obtain ⟨C, hC, hw⟩ := h.win g hf (by omega) ((hl s).refit (hl s).top)
    refine ⟨h.lin h5, _, C, hC, .of_forall (op_lin ..), hw, fun j _ hj u a hm hu => ?_⟩
    simpa using shaped_evValid.neg (h.defect g h5 (hl s) (h.cd h5 hm) hj hu)

end Deck

section

variable {L : Hy (Room SymIx)} {d : Hy (FIR SymIx)}

lemma Override.pays (ha : Override D.K D.P L s A) (hl : Pays D s L) : Pays D s A := by
  simpa [Pays] using shapeR_evValid.add ha.near.bound hl.top

lemma Deck.plan [RoofAPI] [ShapeAPI] [Micro.TorBoxAPI]
    (h : Deck D 1) (g : Gate D r d) {L₀ : Hy (Room SymIx)} {W}
    (hl : ∀ s, Pays D s L)
    (hf : ∀ s, 100000000 ≤ s → ∀ A : Hy Panel, Override D.K D.P L s A →
      Fort 1 D.K r D.P L₀ (refit L A) W d d 0) :
    PlanT D.K D.P r L := by
  refine ⟨fun A => op (refit L A) (d.toDelay D.P), op (refit L 0) (d.toDelay D.P), ?_⟩
  intro s hs
  have h5 : 5 ≤ s := by omega
  refine ⟨h.defect_runs g h5 (hl s), h.lower_runs g h5 (hl s), ?_⟩
  intro A ha
  have hp := (hl s).refit (ha.pays (hl s))
  refine ⟨h.runs g h5 hp, ?_, ?_, h.win g (hf s hs A ha) (by omega) hp⟩
  · exact .of_forall ⟨_, pairing_op _ _⟩
  · exact h.pos.mono fun h u hu => principal _ _ _ (shaped_cd h one_ne_zero h5 hu)

end

/-! ## Allowing the principal substitution in the weather tests -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma Clear.uniform {p : ℕ} {f : Ground E} (hp : 0 < shift p)
    (hc : Clear coat p f.uncurry) {C : ℝ}
    (hi : Ground.Iso 1 (Icc 0 (shift p)) f C) (x : V 4) :
    jnorm 1 f.uncurry x ≤ C := by
  have h : Function.Periodic (fun t => jnorm 1 f.uncurry (tx t (sp x))) (shift p) := by
    intro t
    dsimp only
    rw [show tx (t + shift p) (sp x) = tx t (sp x) + tx (shift p) 0 by rw [← tx_add, add_zero],
      ← jnorm_comp_add_right, show (fun z => f.uncurry (z + _)) = f.uncurry from funext hc.clock]
  obtain ⟨t, ht, he⟩ := stamp hp h (x 0)
  rw [tx_sp] at he
  rw [← he]
  exact ((Ground.Iso_jnorm_iff (.Icc hp) (fun _ _ _ =>
    hc.cd.contDiffAt.of_le (by decide))).mp hi).2 _ (by simpa)

lemma tiny_jnorm [ShapeAPI] [FiniteDimensional ℝ E]
    {f : Hy (Ground E)} (hp : Purse (cost D) D.P)
    (hc : Ev (Clear coat D.p f.uncurry))
    (hu : f ≺₀g[cost D, shapeR D.P s] 1) (hs : 4 ≤ s)
    (x : Hy (V 4)) :
    jnorm 1 f.uncurry x ≺[saving D] 1 := by
  obtain ⟨C, hi, hC⟩ := hp.cost.iso hu hs
  have he : Ev (jnorm 1 f.uncurry x ≤ C) :=
    filter_all _ => Clear.uniform ¡(hp.pos) ¡hc ¡hi x
  have hn : Ev (0 ≤ jnorm 1 f.uncurry x) := .of_forall (jnorm_nonneg ..)
  ugrow [hn, show saving D ≤ cost D from Budget.subpow_le_poly .., he, hC]

omit [NormedSpace ℝ E] in
lemma Hush.before {B : Budget} {a b c : Hy E} (h : Hush B b c)
    (ha : ‖a - b‖ ≺[B] 1) : Hush B a c := by
  refine ⟨h.ref, ?_⟩
  have : ‖a - b + (b - c)‖ ≺[B] 1 := by vgrow [ha, h.small]
  simpa using this

lemma Swift.before {B : Budget} {w : Hy ℝ} {x : Hy (V 4)}
    {f g u : Hy (V 4 → E)}
    (h : Swift B w x g u) (hw : w ≲[B] 1)
    (hd : Ev (DifferentiableAt ℝ f x)) (hn : jnorm 1 (f - g) x ≺[B] 1) :
    Swift B w x f u := by
  have hj : ‖j1 f x - j1 g x‖ ≺[B] 1 := by
    have he : Ev (‖j1 f x - j1 g x‖ ≤ jnorm 1 (f - g) x) :=
      filter_all _ => j1_est le_rfl ¡hd (¡(h.diff)).1
    vgrow [he, hn]
  refine ⟨filter_all _ => ⟨¡hd, (¡(h.diff)).2⟩, h.val.before ?_, h.grad.before ?_⟩
  · change ‖(j1 f x - j1 g x).1‖ ≺[B] 1
    vgrow [hj]
  · simp only [← smul_sub]
    change ‖w • (j1 f x - j1 g x).2‖ ≺[B] 1
    vgrow [hj, hw]

end

/-! ## Fitting feedback once at the raw background -/

lemma sea_skim {P : ℝ} {L : Room I} (h : Sea P L) :
    Sea P (refit L (topA L)) where
  period := h.period
  smooth t ht x :=
    let c := h.smooth t ht x
    c.fst.prodMk (c.snd.fst.prodMk contDiffAt_const)
  per t ht x n := congrArg (fun l : LC I ℝ => (l.a, l.b, 0)) (h.per t ht x n)
  time t := funext fun x =>
    congrArg (fun l : LC I ℝ => (l.a, l.b, 0)) (congrFun (h.time t) x)
  high := h.high
  good := h.good

variable [DecidableEq I]

lemma Foundry.skim (h : Foundry D false L) :
    Foundry D false (refit L (topA L)) :=
  h.repot (by ustd [h.std]) (h.sea.mono sea_skim) (.of_forall fun _ => rfl)
    (.of_forall fun _ => rfl)

structure Pilot (D : Desk) (r : ℝ) (L : Hy (Room I)) (d : Hy (FIR I)) : Prop
    extends Gate D r d where
  rim : r ∈ rims
  initial : Foundry D false L
  ice : Ev (freeze false r D.P L d 0)

section
variable [BoltAPI] [Gear.TurnAPI]

lemma Foundry.pilot [FloorAPI] (h : Foundry D false L) (hr : r ∈ rims) :
    ∃ d : Hy (FIR I), Pilot D r L d := by
  have ice := h.solid.ice0 (.of_forall hr)
  have ex : Ev (∃ d : FIR I, d.Firm r D.P ∧ d.Nice D.P ⊤ ∧ freeze false r D.P L d 0) :=
    filter_all _ => FloorAPI.tune ((¡(h.rink)).coast hr) ¡(ice 1) ¡(ice 32) ¡(ice 40)
  obtain ⟨d, hs, he⟩ := (Std.ev_exists (k := 1)
    (by ustd [h.std, std_period h.rawOK])).mp ex
  exact ⟨d, ⟨hs, Wire.refl hs (he.mono And.left),
    fun j => he.mono fun h => h.2.1.of_le le_top⟩,
    hr, h, he.mono fun h => h.2.2⟩

lemma Pilot.fort [Storm.GeometryAPI] {L₀ : Hy (Room I)} {d}
    (h : Pilot D r L₀ d) (hl : Ev (Sea D.P L))
    {W : Hy (V 4 → ℝ)} (hw : Ev (Weight D.P W))
    (ha : Across 1 D.K W L₀ L) :
    Fort 1 D.K r D.P L₀ L W d d 0 :=
  .of (h.initial.harbor hl ha hw (.const _) (.of_forall h.rim)) h.wire (.const _)
    (.of_forall le_rfl) h.ice
    (fun j _ => h.initial.solid.ice0 (.of_forall h.rim) j)
    (fun j _ => (h.initial.propagate hl ha.toRifting).ice0 (.of_forall h.rim) j) h.nice

end

abbrev heart (D : Desk) (b : Bool) (G : Hy Fabric) : Hy (Room SymIx) :=
  Ground.curry (Pof b G D.d)

abbrev seed (D : Desk) (b : Bool) : Hy (Room SymIx) :=
  let L := Ground.curry (Pof b D.raw D.dRaw)
  refit L (topA L)

structure Ready (D : Desk) (R : Bool → Hy (V 4 → ℝ)) (G : Hy Fabric) : Prop
    extends Charge D R G where
  plate : Plate (cost D) D.p G D.d

variable {R : Bool → Hy (V 4 → ℝ)} {G : Hy Fabric}

lemma Forge.ready (h : Forge D) (hr : D.WeightOK R) (hg : D.Gust G R) :
    Ready D R G :=
  ⟨h.charge hr hg, h.pantry.gust hr hg⟩

namespace Ready

variable (h : Ready D R G) {b : Bool}
include h

lemma deck_one : Deck D 1 :=
  deck h.toForge.rawOK (.of_forall (by simp)) (by simp; ugrow [])

lemma symm : Ev (∀ t x, Matrix.IsSymm (topA (heart D b G) t x) ∧
    topA (heart D b G) t x 0 0 = -1) :=
  (h.jacket_p b).mono fun h t x => ⟨(h.good t x).1.isSymm, (h.good t x).2⟩

variable [ShapeAPI]

lemma pays (s : ℕ) : Pays D s (heart D b G) :=
  (h.plate.pde b).pays h.deck_one.toPurse _

lemma tips (hs : coat ≤ s - 3) (ha : Override D.K D.P (heart D b G) s A) :
    Tips D b (R b) A.uncurry := by
  intro x
  let T : Hy Panel := topA (heart D b G)
  have gc : Swift (saving D) (R b x) x T.uncurry (aof b D.base) := by
    change Swift _ _ _ (Ground.curry (aof b G)).uncurry _
    simpa using h.a b x
  have hp := h.deck_one.toPurse
  have ht : Pays D s T := (h.pays s).top
  have hc := (ha.pays (h.pays s)).clear hp hs
  refine gc.before ?_ (hc.mono fun h => h.cd.differentiable (by decide) x)
    (tiny_jnorm hp ?_ ha.near ?_ x)
  · ugrow [h.save, h.weight.bound b x]
  · exact filter_all _ => (¡hc).sub ¡(ht.clear hp hs)
  · have : 1 ≤ coat := by decide
    omega

variable [Storm.GeometryAPI] [BoltAPI] [Gear.TurnAPI] [EAlg.Reduced.ReducedAPI]

lemma fort {d} (hp : Pilot D r (seed D b) d) (s) (hs : 100000000 ≤ s)
    (A : Hy Panel) (ha : Override D.K D.P (heart D b G) s A) :
    Fort 1 D.K r D.P (seed D b) (refit (heart D b G) A) (R b) d d 0 := by
  have he : coat ≤ s - 3 := (show coat ≤ 100000000 - 3 by decide).trans (by omega)
  have ht := h.tips he ha
  have hg := h.good ht (ha.symm.mono fun h _ => h _ _)
  refine hp.fort ?_ (h.weight.weight b) ⟨⟨?_, ?_⟩, ?_⟩
  · have hc := ((h.pays (b := b) s).refit (ha.pays (h.pays s))).clear h.deck_one.toPurse he
    filter_upwards [hc, hg, h.toForge.rawOK.two_le_p] with _ hc hg hp
    simpa using! hc.sea hp hg
  · change Steeply _ _ _ (Ground.curry (aof b D.raw)).uncurry A.uncurry
    simpa using h.steep b ht
  · change Slips _ _ _ (Ground.curry (fun x => (Pof b D.raw D.dRaw x).b)).uncurry
      (Ground.curry (fun x => (Pof b G D.d x).b)).uncurry
    simpa using h.slip_p b
  · change Slips _ _ _ (fun _ => 0) (fun _ => 0)
    refine ⟨fun _ => 0, fun _ => ?_⟩
    simp; constructor <;> ugrow []

variable [FloorAPI] [RoofAPI] [Micro.TorBoxAPI]

lemma plans (b) (hr : r ∈ rims) : PlanT D.K D.P r (heart D b G) := by
  obtain ⟨_, hp⟩ := (h.foundry_p b).skim.pilot hr
  exact h.deck_one.plan hp.toGate h.pays (h.fort hp)

lemma bearing (b) (hr : r ∈ rims) (hz : Deck D z) :
    Bearing D.K D.P z r (wcC (heart D b G)) := by
  obtain ⟨_, hp⟩ := (h.foundry_p b).skim.pilot hr
  refine hz.bearing hp.toGate (h.fort hp _ le_rfl _ ?_) h.pays
  refine ⟨?_, h.symm⟩
  simp only [sub_self]
  exact shapeR_evValid.zero

end Ready

theorem steamProvider [ShapeAPI] [Storm.GeometryAPI] [BoltAPI] [Gear.TurnAPI]
    [EAlg.Reduced.ReducedAPI] [FloorAPI] [RoofAPI] [Micro.TorBoxAPI]
    [WeatherAPI] [PlateAPI] : SteamAPI where
  get h hs hr hg _ b _ hrad _ hz hp :=
    let w := (Forge.make h hs).ready hr hg
    let t := deck h hz hp
    ⟨w.bearing b (in_rims hrad) t, t.sealOp w.pays⟩
  near h hs hr hg _ b _ _ _ hz hp hh hc := by
    let f := Forge.make h hs
    let t := deck h hz hp
    have i := (f.ready hr hg).plate.pde b
    have j := (f.ready hr hh).plate.pde b
    have e := (f.pantry.fit hr hg hh hc).pde b
    exact t.sealNear fun s => tiny_shape e t.toPurse
      (filter_all _ => (¡(i.clear s)).sub ¡(j.clear s))
  plan h hs hr hg _ b _ hrad :=
    ((Forge.make h hs).ready hr hg).plans b (in_rims hrad)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Boiler.steamProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler
