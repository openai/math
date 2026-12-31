module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.RadialSolver.RadialSolver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear.Grid

/-!
# A radial gas-moment system and its solution through a horizon

This is the local (one radial chart) system behind the linear solver
in V.C6. The regular and singular metric blocks will be in a finite
angular space. So too the gas block, but *there* we also need a real
momentum variable.

In signed momentum the statement of the equations doesn't depend on
which branch or on being at a turn. In this file we solve across a
horizon for the two branches, on a slab not containing turns. This is
the case also used for parametric steering; we include prefix bounds.
For the density problem a second solver here includes the region with
turns.

* `Pipe.At`: signed formulation.
* `Crossing.solves`: parameterized solution on a crossing slab, with
  estimates.
* `Inbound.solve`: including turns.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology ContDiff
open scoped FastInstances FastInstances.Normed

/-! Extra shortcuts for CLM and other types. Only open where normed spaces
surely available (can create dependencies in section variables). -/

@[expose] public section

namespace PipeFast

variable (E F : Type*) [NormedAddCommGroup E] [NormedAddCommGroup F]

@[reducible] scoped instance (priority := 1002) : TopologicalSpace E := inferInstance
@[reducible] scoped instance (priority := 1002) : PseudoMetricSpace E := inferInstance
@[reducible] scoped instance (priority := 1002) : Zero E := inferInstance
@[reducible] scoped instance (priority := 1002) : Norm E := inferInstance
@[reducible] scoped instance (priority := 1002) : Add E := inferInstance
@[reducible] scoped instance (priority := 1002) : Sub E := inferInstance
@[reducible] scoped instance (priority := 1002) : Neg E := inferInstance

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

@[reducible] scoped instance (priority := 1003) :
    NormedAddCommGroup (E →L[ℝ] F) := inferInstance

@[reducible] scoped instance (priority := 1003) :
    NormedSpace ℝ (E →L[ℝ] F) := inferInstance

end PipeFast
end
open scoped PipeFast

open Ray RadialSolver

@[expose] public section

/-- Regular block, singular block, gas block. -/
structure Pipe (R S G : Type)
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup G] [NormedSpace ℝ G] where
  q : ℝ → ℝ
  L : ℝ → R × S →L[ℝ] R × S
  K : ℝ × ℝ → G →L[ℝ] R × S
  H : ℝ × ℝ → R × S →L[ℝ] G
  B : ℝ × ℝ → G →L[ℝ] G

end

namespace Pipe

variable {n : ℕ} {p₀ p a b h y : ℝ}

variable {R S G : Type}
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

@[expose] public section

def diag (q : ℝ) : R × S →L[ℝ] R × S :=
  (ContinuousLinearMap.fst ..).prod (q • ContinuousLinearMap.snd ..)

lemma diag_apply (q) (v : R × S) : diag q v = (v.1, q • v.2) := rfl

lemma diag_inv {q} (hq : q ≠ 0) (v : R × S) :
    diag q (diag q⁻¹ v) = v := Prod.ext rfl (smul_inv_smul₀ hq _)

lemma cd_diag [FiniteDimensional ℝ R] [FiniteDimensional ℝ S] {k} :
    ContDiff ℝ k (diag (R := R) (S := S)) :=
  contDiff_iff_contDiffAt.mpr fun _ => cd_clm fun _ =>
    contDiffAt_const.prodMk (contDiffAt_id.smul contDiffAt_const)

/-- Equation at radius y. Gas unknowns use signed momentum z,
and need only be smooth at live momenta. -/
structure At (n : ℕ) (P : Pipe R S G) (T : ℝ → R × S) (F : ℝ × ℝ → G)
    (t : ℝ → R × S) (f : ℝ × ℝ → G) (y : ℝ) : Prop where
  cd_t : ContDiffAt ℝ n t y
  cd_f : ∀ z, Live (P.q y) z → ContDiffAt ℝ n f (y, z)
  metric : diag (P.q y) (deriv t y) =
    P.L y (t y) + moment (P.q y) (fun z => P.K (y, z) (f (y, z))) + T y
  gas : ∀ z, Live (P.q y) z → sweep P.q f y z =
    P.H (y, z) (t y) + P.B (y, z) (f (y, z)) + F (y, z)

/-- Earlier than the left endpoint (either orientation). -/
def Early (a b y : ℝ) : Prop := (b-a)*(y-a) < 0

lemma early_of_lt (hab : a < b) : Early a b y ↔ y < a := by
  simp [Early, mul_neg_iff, hab, hab.not_gt]

lemma early_of_gt (hab : b < a) : Early a b y ↔ a < y := by
  simp [Early, mul_neg_iff, hab, hab.not_gt]

lemma early_open (a b) : IsOpen {y | Early a b y} :=
  isOpen_lt (continuous_const.mul (continuous_id.sub continuous_const)) continuous_const

structure Cd (n : ℕ) (P : ℝ → Pipe R S G) (p y : ℝ) : Prop where
  q : ContDiffAt ℝ n (fun x => (P x.1).q x.2) (p, y)
  L : ContDiffAt ℝ n (fun x => (P x.1).L x.2) (p, y)
  K : ∀ z, ContDiffAt ℝ n (fun x => (P x.1).K x.2) (p, y, z)
  H : ∀ z, ContDiffAt ℝ n (fun x => (P x.1).H x.2) (p, y, z)
  B : ∀ z, ContDiffAt ℝ n (fun x => (P x.1).B x.2) (p, y, z)

/-- Values needed at the horizon. J, D code phase rotation (on
metric singular and gas spaces, respectively). -/
structure Indicial (n : ℕ) (P : Pipe R S G) (h w : ℝ)
    (J : S →L[ℝ] S) (D : G →L[ℝ] G) : Prop where
  κ : |deriv P.q h| < 1 / (1000 * (n + 1 : ℝ))
  J_sq : ∀ v, J (J v) = -v
  J_bound : ∀ v, ‖J v‖ ≤ ‖v‖
  D_sq : ∀ u, D (D u) = -u
  D_bound : ∀ u, ‖D u‖ ≤ ‖u‖
  L : ∀ v, (P.L h (0, v)).2 = (1-deriv P.q h) • v + w • J v
  H : P.H (h, 0) = 0
  B : ∀ u, P.B (h, 0) u = (1-2*deriv P.q h) • u + w • D u

/-- Family hypotheses: regularity locally in p; sign and horizon
conditions only at base p. -/
structure Crossing (n : ℕ) (p a b h : ℝ) (P : ℝ → Pipe R S G) : Prop where
  n_pos : 0 < n
  hor : h ∈ uIoo a b
  cd : ∀ᶠ p' in 𝓝 p, ∀ y ∈ uIcc a b, Cd n P p' y ∧ -1 < (P p').q y
  root : ∀ y ∈ uIcc a b, (P p).q y = 0 ↔ y = h
  pre : ∀ y ∈ uIcc a h, y ≠ h → (b-a) * (P p).q y < 0
  indicial : ∃ w J D, Indicial n (P p) h w J D

structure Feed (n : ℕ) (p a b : ℝ) (T : ℝ → ℝ → R × S) : Prop where
  cd : ∀ y ∈ uIcc a b, ContDiffAt ℝ n (Function.uncurry T) (p, y)
  start : ∀ᶠ x in 𝓝 (p, a), T x.1 x.2 = 0

structure Spray (n : ℕ) (p a b : ℝ) (q : ℝ → ℝ)
    (F : ℝ → ℝ × ℝ → G) : Prop where
  cd : ∀ y ∈ uIcc a b, ∀ e ∈ band, ∀ s,
    ContDiffAt ℝ n (Function.uncurry F) (p, y, atZ s (q y) e)
  start : ∀ z, ∀ᶠ x in 𝓝 (p, a, z), F x.1 x.2 = 0

lemma spray_zero (n p a b q) : Spray (G := G) n p a b q 0 :=
  ⟨fun _ _ _ _ _ => contDiffAt_const, fun _ => Eventually.of_forall fun _ => rfl⟩

/-- Through any endpoint with backward-pointing (or vanishing)
singular speed, and at final endpoint. -/
def Prefix (q : ℝ → ℝ) (a b C : ℝ) (T t : ℝ → R × S) (f : ℝ × ℝ → G) : Prop :=
  ∀ d ∈ uIcc a b, ((b-a) * q d ≤ 0 ∨ d = b) →
    ∀ M, 0 ≤ M → (∀ y ∈ uIcc a d, ‖T y‖ ≤ M) →
    ∀ y ∈ uIcc a d, ‖t y‖ ≤ C*M ∧ ∀ z, Live (q y) z → ‖f (y, z)‖ ≤ C*M

structure Joint (n : ℕ) (q : ℝ → ℝ) (t : ℝ → ℝ → R × S)
    (f : ℝ → ℝ × ℝ → G) (p y : ℝ) : Prop where
  metric : ContDiffAt ℝ n (Function.uncurry t) (p, y)
  gas : ∀ z, Live (q y) z → ContDiffAt ℝ n (Function.uncurry f) (p, y, z)

structure Spans (n : ℕ) (p a b : ℝ) (P : Pipe R S G)
    (T : ℝ → R × S) (F : ℝ × ℝ → G)
    (t : ℝ → ℝ → R × S) (f : ℝ → ℝ × ℝ → G) : Prop where
  seg : ∀ y ∈ uIcc a b, Joint n P.q t f p y ∧ At n P T F (t p) (f p) y
  early : ∀ y, Early a b y → Joint n P.q t f p y ∧ t p y = 0 ∧ ∀ z, f p (y, z) = 0

/-- Parametric solvability. -/
def Solves (n : ℕ) (p₀ a b : ℝ) (P : ℝ → Pipe R S G) : Prop :=
  ∃ C > 0, ∀ T F, Feed n p₀ a b T → Spray n p₀ a b (P p₀).q F →
    ∃ t f, ∀ᶠ p in 𝓝 p₀,
      Spans n p a b (P p) (T p) (F p) t f ∧
      (F p = 0 → Prefix (P p).q a b C (T p) (t p) (f p))

lemma at_zero {P : Pipe R S G}
    {t T : ℝ → R × S} {f F : ℝ × ℝ → G}
    (h : ∀ᶠ x in 𝓝 y, t x = 0 ∧ ∀ z, f (x, z) = 0)
    (hT : T y = 0) (hF : ∀ z, F (y, z) = 0) : At n P T F t f y := by
  have ht : t =ᶠ[𝓝 y] fun _ => 0 := h.mono fun _ hx => hx.1
  have hf (z) : f =ᶠ[𝓝 (y, z)] fun _ => 0 :=
    (continuousAt_fst.eventually h).mono fun _ hx => hx.2 _
  refine ⟨contDiffAt_const.congr_of_eventuallyEq ht,
    fun z _ => contDiffAt_const.congr_of_eventuallyEq (hf z), ?_, ?_⟩
  · simp [ht.deriv_eq, h.self_of_nhds.1, h.self_of_nhds.2, hT, moment, polar]
  · intro z _
    simp [sweep, (hf z).fderiv_eq, h.self_of_nhds.1, h.self_of_nhds.2, hF]

lemma Spans.at_early {P : Pipe R S G} {T F t f}
    (s : Spans n p a b P T F t f)
    (hy : Early a b y) (hT : T y = 0) (hF : ∀ z, F (y, z) = 0) :
    At n P T F (t p) (f p) y :=
  at_zero (mem_of_superset ((early_open _ _).mem_nhds hy) fun x hx =>
    (s.early x hx).2) hT hF

/-- Tube-lemma form for a parameter near a fixed point. -/
lemma tube {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set Y} (hc : IsCompact K) {x : X} {P : X × Y → Prop}
    (h : ∀ y ∈ K, ∀ᶠ z in 𝓝 (x, y), P z) :
    ∀ᶠ x' in 𝓝 x, ∀ y ∈ K, P (x', y) := by
  have hs : {x} ×ˢ K ⊆ interior {z | P z} := by
    rintro ⟨_, y⟩ ⟨rfl, hy⟩
    exact mem_interior_iff_mem_nhds.mpr (h y hy)
  obtain ⟨u, v, hu, _, hx, hK, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hc isOpen_interior hs
  exact mem_of_superset (hu.mem_nhds (hx (mem_singleton x))) fun x' hx' y hy =>
    interior_subset <| huv (a := (x', y)) ⟨hx', hK hy⟩

end

/-! ### Extending a radial slab solution by zero -/

namespace Reduction

section

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {s : Slab} {H : System U V} {f z z' : Dom → U × V} {e : ℝ}

lemma eq_congr (he : e ∈ s.band)
    (hz : Equation s H f z (p, y, e))
    (h : ∀ t ∈ s.band, z' =ᶠ[𝓝 (p, y, t)] z) :
    Equation s H f z' (p, y, e) := by
  have heq : rhs s H f z' (p, y, e) = rhs s H f z (p, y, e) := by
    simp only [rhs]
    rw [(h _ he).eq_of_nhds, (h _ s.mem).eq_of_nhds]
    congr 2
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le s.lr.le]
    intro t ht
    dsimp only
    rw [(h t ht).eq_of_nhds]
  have hd : (fun x => z' (p, x, e)) =ᶠ[𝓝 y] fun x => z (p, x, e) :=
    (continuousAt_const.prodMk_nhds
      (continuousAt_id.prodMk_nhds continuousAt_const)).eventually (h _ he)
  simp only [Equation, heq, hd.deriv_eq]
  rw [(h _ he).eq_of_nhds]
  exact hz

lemma later (hy : y ∈ uIcc a b) (hne : y ≠ a) :
    ∀ᶠ x in 𝓝 y, ¬Early a b x := by
  rcases lt_trichotomy a b with hab|rfl|hab
  · have hay := ((uIcc_of_le hab.le).subset hy).1.lt_of_ne hne.symm
    filter_upwards [lt_mem_nhds hay] with x hx
    exact mt (early_of_lt hab).mp hx.not_gt
  · simp [Early]
  · have hya := ((uIcc_of_ge hab.le).subset hy).2.lt_of_ne hne
    filter_upwards [gt_mem_nhds hya] with x hx
    exact mt (early_of_gt hab).mp hx.not_gt

lemma extend (hs : Solvable n s H) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Dom → U × V, Data n s f →
      ∃ z : Dom → U × V, (∀ (x : Dom), Early s.a s.b x.2.1 → z x = 0) ∧
        ∀ᶠ p in 𝓝 s.p,
          (∀ y ∈ s.seg, ∀ e ∈ s.band,
            ContDiffAt ℝ n z (p, y, e) ∧ Equation s H f z (p, y, e)) ∧
          ∀ t ∈ s.seg, ((s.b-s.a) * H.q (p, t) ≤ 0 ∨ t = s.b) →
            ∀ M, 0 ≤ M → BoundAt s p t M f → BoundAt s p t (C*M) z := by
  classical
  obtain ⟨C, hC, h⟩ := hs
  refine ⟨C, hC, fun f hf => ?_⟩
  obtain ⟨z, d, equ, bound⟩ := h f hf
  let z' (x : Dom) := if Early s.a s.b x.2.1 then 0 else z x
  refine ⟨z', fun x hx => ite_eq_left hx, ?_⟩
  let P (x) := ContDiffAt ℝ n z x ∧ Equation s H f z x ∧ z' =ᶠ[𝓝 x] z
  have he : ∀ᶠ p in 𝓝 s.p, ∀ w ∈ s.seg ×ˢ s.band, P (p, w) := by
    apply tube (isCompact_uIcc.prod isCompact_Icc)
    rintro ⟨y, e⟩ ⟨hy, he⟩
    have hx : (s.p, y, e) ∈ s.core := ⟨rfl, hy, he⟩
    have hz : z' =ᶠ[𝓝 (s.p, y, e)] z := by
      by_cases hya : y = s.a
      · filter_upwards [d.zero _ ⟨rfl, hya, he⟩] with u hu
        simp [z', hu]
      · filter_upwards [continuousAt_snd.fst.eventually (later hy hya)] with u hu
        exact ite_eq_right hu
    exact ((d.reg _ hx).eventually (by simp)).and
      ((equ _ hx).and (eventually_eventually_nhds.mpr hz))
  filter_upwards [he, bound] with p hp hb
  constructor
  · intro y hy e he
    obtain ⟨d', q', zq⟩ := hp (y, e) ⟨hy, he⟩
    exact ⟨d'.congr_of_eventuallyEq zq, eq_congr he q' fun t ht =>
      (hp (y, t) ⟨hy, ht⟩).2.2⟩
  · intro t ht hq M hM hf y hy e he
    have ym : y ∈ s.seg := uIcc_subset_uIcc left_mem_uIcc ht hy
    rw [(hp (y, e) ⟨ym, he⟩).2.2.eq_of_nhds]
    exact hb t ht hq M hM hf y hy e he

end

/-! ### The regular and singular blocks

Rearrange metric and branch components into two blocks, according to speed.
The metric variables are replicated across energy, but we only use them
at one fixed energy.
-/

open Ray.Side
open ContinuousLinearMap (fst snd)

local notation "U" => R × G
local notation "Vb" => S × G
local notation "W" => (R × G) × S × G

def join {r s g : Type} (v : r × s) (u : Side → g) : (r × g) × s × g :=
  ((v.1, u pass), (v.2, u tail))

def proj : W →L[ℝ] R × S :=
  ((fst ..).comp (fst ..)).prod ((fst ..).comp (snd ..))

def arm : Side → (W →L[ℝ] G)
  | pass => (snd ..).comp (fst ..)
  | tail => (snd ..).comp (snd ..)

lemma norm_proj (x : W) : ‖proj x‖ ≤ ‖x‖ :=
  max_le ((norm_fst_le x.1).trans (norm_fst_le x))
    ((norm_fst_le x.2).trans (norm_snd_le x))

lemma norm_arm (s) (x : W) : ‖arm s x‖ ≤ ‖x‖ := by
  cases s
  · exact (norm_snd_le x.1).trans (norm_fst_le x)
  · exact (norm_snd_le x.2).trans (norm_snd_le x)

lemma proj_join (v : R × S) (u : Side → G) : proj (join v u) = v := rfl
lemma arm_join (s) (v : R × S) (u : Side → G) :
    arm s (join v u) = u s := by cases s <;> rfl

lemma proj_diag (q) (x : W) : proj (diag q x) = diag q (proj x) := rfl

lemma arm_diag (s) (q) (x : W) :
    arm s (diag q x) = (if s = pass then (1 : ℝ) else q) • arm s x := by
  cases s
  · rw [ite_eq_left rfl, one_smul]; rfl
  · rfl

def jointL {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (m : X →L[ℝ] R × S) (g : Side → X →L[ℝ] G) : X →L[ℝ] W :=
  (((fst ..).comp m).prod (g pass)).prod (((snd ..).comp m).prod (g tail))

lemma cd_join {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : X → R × S} {g : X → Side → G} {k x}
    (hm : ContDiffAt ℝ k m x) (hg : ∀ s, ContDiffAt ℝ k (fun x => g x s) x) :
    ContDiffAt ℝ k (fun x => join (m x) (g x)) x :=
  (hm.fst.prodMk (hg pass)).prodMk (hm.snd.prodMk (hg tail))

/-! ### Coefficients -/

section

variable (P : ℝ → Pipe R S G)
  (w : ℝ) (J : S →L[ℝ] S) (D : G →L[ℝ] G)

def Q (x : Dom) := (P x.1).q x.2.1
def zc (s : Side) (x : Dom) : Dom := (x.1, x.2.1, atZ s (Q P x) x.2.2)
def invs (s) (x) := (factor s (Q P x) x.2.2)⁻¹

/-- Local part at each energy. -/
def onsite (x : Dom) : W →L[ℝ] W :=
  jointL (((P x.1).L x.2.1).comp proj) fun s =>
    invs P s x • ((P x.1).B (zc P s x).2).comp (arm s)

lemma onsite_apply (x v) :
    onsite P x v = join ((P x.1).L x.2.1 (proj v))
      (fun s => invs P s x • (P x.1).B (zc P s x).2 (arm s v)) := rfl

/-- Forcing the gas from the metric at the fixed energy. -/
def driven (x : Dom) : W →L[ℝ] W :=
  jointL 0 fun s => invs P s x • ((P x.1).H (zc P s x).2).comp proj

lemma driven_apply (x v) :
    driven P x v = join 0
      (fun s => invs P s x • (P x.1).H (zc P s x).2 (proj v)) := rfl

def entry (s : Side) (x : Dom) : W →L[ℝ] R × S :=
  Ray.jac s (Q P x) x.2.2 • ((P x.1).K (zc P s x).2).comp (arm s)

lemma entry_apply (s x v) :
    entry P s x v = Ray.jac s (Q P x) x.2.2 • (P x.1).K (zc P s x).2 (arm s v) := rfl

def weight (x : Dom) : W →L[ℝ] W :=
  jointL (entry P pass x + entry P tail x) fun _ => 0

lemma weight_apply (x v) :
    weight P x v = join (entry P pass x v + entry P tail x v) (fun _ => 0) := rfl

def damp : W →L[ℝ] W :=
  (0 : W →L[ℝ] U).prod (snd .. + w • (J.prodMap D).comp (snd ..))

lemma damp_apply (v : W) :
    damp w J D v = (0, v.2 + w • (J v.2.1, D v.2.2)) := rfl

def sys : System U Vb where
  q x := (P x.1).q x.2
  J := J.prodMap D
  freq := w
  A x := onsite P x - damp w J D
  B := driven P
  K x := weight P (x.1.1, x.1.2.1, x.2)

def forcing (T : ℝ → ℝ → R × S) (F : ℝ → ℝ × ℝ → G) (x : Dom) : W :=
  join (T x.1 x.2.1) (fun s => invs P s x • Function.uncurry F (zc P s x))

end

variable {P : ℝ → Pipe R S G}
  {w : ℝ} {J : S →L[ℝ] S} {D : G →L[ℝ] G}
  {T : ℝ → ℝ → R × S} {F : ℝ → ℝ × ℝ → G}
  {e : ℝ}

structure Spot (n : ℕ) (P : ℝ → Pipe R S G) (p y : ℝ) : Prop extends Cd n P p y where
  range : -1 < (P p).q y

namespace Spot

variable (d : Spot n P p y)
include d

lemma disc (he : e ∈ band) : 0 < e^2 + 2 * (P p).q y := band_disc he d.range

lemma cdQ : ContDiffAt ℝ n (Q P) (p, y, e) :=
  cda (x := (p, y, e)) d.q (contDiffAt_fst.prodMk contDiffAt_snd.fst) rfl

lemma cd_zc (he : e ∈ band) (s) : ContDiffAt ℝ n (zc P s) (p, y, e) :=
  contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
    (cd_atZ s d.cdQ contDiffAt_snd.snd (d.disc he)))

lemma cd_invs (he : e ∈ band) (s) : ContDiffAt ℝ n (invs P s) (p, y, e) :=
  (cd_factor s d.cdQ contDiffAt_snd.snd (band_pos he) (d.disc he)).inv
    (factor_pos s (band_pos he) (d.disc he)).ne'

variable [FiniteDimensional ℝ R] [FiniteDimensional ℝ S] [FiniteDimensional ℝ G]

lemma cd_onsite (he : e ∈ band) : ContDiffAt ℝ n (onsite P) (p, y, e) := by
  refine cd_clm fun v => ?_
  simp_rw [onsite_apply]
  apply cd_join
  · exact (cda (x := (p, y, e)) d.L
      (contDiffAt_fst.prodMk contDiffAt_snd.fst) rfl).clm_apply contDiffAt_const
  · exact fun s => (d.cd_invs he s).smul
      ((cda (d.B _) (d.cd_zc he s) rfl).clm_apply contDiffAt_const)

lemma cd_driven (he : e ∈ band) : ContDiffAt ℝ n (driven P) (p, y, e) := by
  refine cd_clm fun v => ?_
  simp_rw [driven_apply]
  exact cd_join contDiffAt_const fun s => (d.cd_invs he s).smul
    ((cda (d.H _) (d.cd_zc he s) rfl).clm_apply contDiffAt_const)

lemma cd_entry (he : e ∈ band) (s) :
    ContDiffAt ℝ n (entry P s) (p, y, e) := by
  refine cd_clm fun v => ?_
  simp_rw [entry_apply]
  exact (cd_jac s d.cdQ contDiffAt_snd.snd (d.disc he)).smul
    ((cda (d.K _) (d.cd_zc he s) rfl).clm_apply contDiffAt_const)

lemma cd_weight (he : e ∈ band) : ContDiffAt ℝ n (weight P) (p, y, e) := by
  refine cd_clm fun v => ?_
  simp_rw [weight_apply]
  exact cd_join (((d.cd_entry he pass).clm_apply contDiffAt_const).add
    ((d.cd_entry he tail).clm_apply contDiffAt_const)) fun _ => contDiffAt_const

end Spot

/-! ### The singular block at the horizon -/

section

variable (I : Indicial n (P p) h w J D)
  (hq : (P p).q h = 0) (he : e ∈ band)

include hq he

lemma invs_tail : invs P tail (p, h, e) = 1 := by
  change (factor tail ((P p).q h) e)⁻¹ = _
  rw [hq, factor_tail_zero (band_pos he), inv_one]

lemma zc_tail : zc P tail (p, h, e) = (p, h, 0) := by
  simp [zc, Q, hq, atZ, Radial.minus_zero (band_pos he).le]

lemma weight_zero (v : Vb) : weight P (p, h, e) (0, v) = 0 := by
  rw [weight_apply, entry_apply, entry_apply]
  have hp : arm pass ((0 : U), v) = 0 := rfl
  simp only [hp, map_zero, smul_zero, Q, hq, jac_tail_zero (band_pos he), zero_smul, add_zero]
  rfl

include I

lemma driven_zero (v : Vb) : (driven P (p, h, e) (0, v)).2 = 0 := by
  rw [driven_apply]
  simp only [join, zc_tail hq he, I.H, zero_apply, smul_zero]
  rfl

lemma A_sing (v : Vb) :
    ((sys P w J D).A (p, h, e) (0, v)).2 =
      ((-deriv (P p).q h) • v.1, (-(2*deriv (P p).q h)) • v.2) := by
  have hp : proj ((0 : U), v) = (0, v.1) := rfl
  have ht : arm tail ((0 : U), v) = v.2 := rfl
  simp only [sys, sub_apply, onsite_apply, damp_apply, join,
    hp, ht, invs_tail hq he, one_smul, zc_tail hq he, I.B, Prod.snd_sub, I.L]
  apply Prod.ext
  · simp [sub_smul]
  · simp [sub_smul]

lemma A_bound (v : Vb) : ‖((sys P w J D).A (p, h, e) (0, v)).2‖ ≤ ‖v‖ / 100 := by
  have hk : |deriv (P p).q h| ≤ 1 / 1000 :=
    I.κ.le.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  rw [A_sing I hq he, Prod.norm_def, div_eq_inv_mul]
  apply max_le
  · rw [norm_smul, norm_neg, Real.norm_eq_abs]
    exact mul_le_mul (by linarith) (norm_fst_le v) (norm_nonneg _) (by norm_num)
  · rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
    exact mul_le_mul (by linarith) (norm_snd_le v) (norm_nonneg _) (by norm_num)

end

def mark : ℝ := 2
lemma mark_mem : mark ∈ band := ⟨by norm_num [mark], by norm_num [mark]⟩

def slab (p : ℝ) (hor : h ∈ uIoo a b) : Slab :=
  ⟨p, a, b, h, 1.5, 2100, mark, by norm_num, mark_mem, hor⟩

lemma spot (c : Crossing n p a b h P) (hy : y ∈ uIcc a b) : Spot n P p y :=
  ⟨(c.cd.self_of_nhds y hy).1, (c.cd.self_of_nhds y hy).2⟩

lemma good [FiniteDimensional ℝ R] [FiniteDimensional ℝ S] [FiniteDimensional ℝ G]
    (c : Crossing n p a b h P) (I : Indicial n (P p) h w J D) :
    Good n (slab p c.hor) (sys P w J D) := by
  have hq := (c.root h (Ioo_subset_Icc_self c.hor)).mpr rfl
  refine ⟨c.n_pos, fun y hy => (spot c hy).q, c.root, c.pre, I.κ,
    ?_, ?_, ?_, ?_, ?_, fun _ he => A_bound I hq he, ?_, ?_⟩
  · exact fun v => Prod.ext (I.J_sq _) (I.D_sq _)
  · exact fun v => max_le_max (I.J_bound _) (I.D_bound _)
  · rintro ⟨_, y, e⟩ ⟨rfl, hy, he⟩
    exact ((spot c hy).cd_onsite he).sub contDiffAt_const
  · rintro ⟨_, y, e⟩ ⟨rfl, hy, he⟩
    exact (spot c hy).cd_driven he
  · rintro ⟨⟨p', y, e⟩, t⟩ ⟨⟨hp, hy, _⟩, ht⟩
    change p' = p at hp; subst p'
    exact cda (x := ((p, y, e), t)) ((spot c hy).cd_weight ht)
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd)) rfl
  · intro e he v
    change ‖(driven P (p, h, e) (0, v)).2‖ ≤ _
    rw [driven_zero I hq he, norm_zero]
    positivity
  · exact fun _ _ _ ht v => congrArg Prod.snd (weight_zero hq ht v)

lemma data (c : Crossing n p a b h P)
    (hT : Feed n p a b T) (hF : Spray n p a b (P p).q F) :
    Data n (slab p c.hor) (forcing P T F) := by
  constructor
  · rintro ⟨p', y, e⟩ ⟨hp, hy, he⟩
    change p' = p at hp; subst p'
    have d := spot c hy
    exact cd_join (cda (x := (p, y, e)) (hT.cd y hy)
        (contDiffAt_fst.prodMk contDiffAt_snd.fst) rfl) fun s =>
      (d.cd_invs he s).smul (cda (hF.cd y hy e he s) (d.cd_zc he s) rfl)
  · rintro ⟨p', y, e⟩ ⟨hp, hy, he⟩
    change p' = p at hp; subst p'
    change y = a at hy; subst y
    have d := spot c left_mem_uIcc
    have ht := Tendsto.eventually
      ((continuousAt_fst (p := (p, a, e))).prodMk_nhds continuousAt_snd.fst) hT.start
    have hf (s) : ∀ᶠ x in 𝓝 (p, a, e), Function.uncurry F (zc P s x) = 0 :=
      (d.cd_zc he s).continuousAt.eventually (hF.start _)
    filter_upwards [ht, hf pass, hf tail] with x hx hp hn
    change T x.1 x.2.1 = 0 at hx
    simp only [forcing, join, hx, hp, hn, smul_zero]; rfl

/-! ### Unpacking the equations -/

open MeasureTheory

variable {Z : Dom → (R × G) × S × G}

def ave (P : ℝ → Pipe R S G) (Z : Dom → W) (p y : ℝ) :=
  ∫ e in band, weight P (p, y, e) (Z (p, y, e))

structure Rows (n : ℕ) (P : ℝ → Pipe R S G) (Z : Dom → W)
    (T : ℝ → ℝ → R × S) (F : ℝ → ℝ × ℝ → G) (p y : ℝ) : Prop extends Spot n P p y where
  n_pos : 0 < n
  cd : ∀ e ∈ band, ContDiffAt ℝ n Z (p, y, e)
  eq : ∀ e ∈ band, diag ((P p).q y) (deriv (fun x => Z (p, x, e)) y) =
    onsite P (p, y, e) (Z (p, y, e)) + driven P (p, y, e) (Z (p, y, mark)) +
    ave P Z p y + forcing P T F (p, y, e)

lemma rows (d : Spot n P p y) (hn : 0 < n) {hor : h ∈ uIoo a b}
    (hz : ∀ e ∈ band, ContDiffAt ℝ n Z (p, y, e) ∧
      Equation (slab p₀ hor) (sys P w J D) (forcing P T F) Z (p, y, e)) :
    Rows n P Z T F p y := by
  refine ⟨d, hn, fun e he => (hz e he).1, fun e he => ?_⟩
  calc
    _ = damp w J D (Z (p, y, e)) +
        rhs (slab p₀ hor) (sys P w J D) (forcing P T F) Z (p, y, e) := by
      obtain ⟨u, v⟩ := (hz e he).2
      rw [damp_apply]
      apply Prod.ext
      · simp only [Prod.fst_add, zero_add]
        exact u
      · exact v
    _ = _ := by
      simp only [rhs, sys, sub_apply, slab]
      rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
      rw [← add_assoc, ← add_assoc, ← add_assoc, add_sub_cancel]
      rfl

def metric (Z : Dom → W) (p y : ℝ) := proj (Z (p, y, mark))

def gas (P : ℝ → Pipe R S G) (Z : Dom → W) (p : ℝ) (x : ℝ × ℝ) : G :=
  fromBranch ((P p).q x.1) (fun s e => arm s (Z (p, x.1, e))) x.2

namespace Rows

variable (r : Rows n P Z T F p y)
include r

lemma joint : Joint n (P p).q (metric Z) (gas P Z) p y := by
  constructor
  · exact contDiffAt_const.clm_apply (cda (x := (p, y)) (r.cd _ mark_mem)
      (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)) rfl)
  · intro z hz
    apply cd_fromBranch (x := (p, y, z))
      (f := fun s x e => arm s (Z (x.1, x.2.1, e)))
      r.cdQ contDiffAt_snd.snd hz.ne (r.disc hz)
    exact contDiffAt_const.clm_apply
      (cda (x := ((p, y, z), Radial.energy ((P p).q y) z)) (r.cd _ hz)
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd)) rfl)

lemma cd_gas (z) (hz : Live ((P p).q y) z) : ContDiffAt ℝ n (gas P Z p) (y, z) :=
  cda (x := (y, z)) (r.joint.gas z hz) (contDiffAt_const.prodMk contDiffAt_id) rfl

lemma cd_metric : ContDiffAt ℝ n (metric Z p) y :=
  cda (x := y) r.joint.metric (contDiffAt_const.prodMk contDiffAt_id) rfl

lemma n_ne : (n : ℕ∞ω) ≠ 0 := Nat.cast_ne_zero.mpr r.n_pos.ne'

lemma diff (he : e ∈ band) : DifferentiableAt ℝ (fun x => Z (p, x, e)) y :=
  (cda (x := y) (r.cd e he)
    (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const)) rfl).differentiableAt r.n_ne

lemma eval (he : e ∈ band) {s} (hne : atZ s ((P p).q y) e ≠ 0) :
    gas P Z p (y, atZ s ((P p).q y) e) = arm s (Z (p, y, e)) :=
  fromBranch_atZ _ (r.disc he) hne

variable [FiniteDimensional ℝ R] [FiniteDimensional ℝ S] [FiniteDimensional ℝ G]

lemma integrable : IntegrableOn (fun e => weight P (p, y, e) (Z (p, y, e))) band := by
  apply ContinuousOn.integrableOn_compact (show IsCompact band from isCompact_Icc)
  intro e he
  exact (cda (x := e) ((r.cd_weight he).clm_apply (r.cd e he))
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
    rfl).continuousAt.continuousWithinAt

lemma arm_ave (s) : arm s (ave P Z p y) = 0 := by
  rw [ave, ← ContinuousLinearMap.integral_comp_comm _ r.integrable]
  simp only [weight_apply, arm_join, integral_zero]

lemma proj_ave : proj (ave P Z p y) =
    moment ((P p).q y) (fun z => (P p).K (y, z) (gas P Z p (y, z))) := by
  let g (s e) := (P p).K (y, atZ s ((P p).q y) e) (arm s (Z (p, y, e)))
  rw [ave, ← ContinuousLinearMap.integral_comp_comm _ r.integrable,
    moment_band (g := g) r.range]
  · simp only [weight_apply, proj_join, entry_apply]; rfl
  · intro z hz
    exact (cda (x := z) ((r.K z).clm_apply (r.joint.gas z hz))
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
      rfl).continuousAt.continuousWithinAt
  · intro s e he hne
    rw [r.eval he hne]

lemma metric_eq : diag ((P p).q y) (deriv (metric Z p) y) =
    (P p).L y (metric Z p y) +
    moment ((P p).q y) (fun z => (P p).K (y, z) (gas P Z p (y, z))) + T p y := by
  have hd : deriv (metric Z p) y = proj (deriv (fun x => Z (p, x, mark)) y) :=
    (proj.hasFDerivAt.comp_hasDerivAt y (r.diff mark_mem).hasDerivAt).deriv
  rw [hd, ← proj_diag, r.eq _ mark_mem]
  simp only [onsite_apply, driven_apply, forcing, map_add, proj_join, r.proj_ave, add_zero]
  rfl

lemma gas_eq (z) (hz : Live ((P p).q y) z) :
    sweep (P p).q (gas P Z p) y z =
    (P p).H (y, z) (metric Z p y) + (P p).B (y, z) (gas P Z p (y, z)) + F p (y, z) := by
  obtain ⟨s, e, he, rfl⟩ : ∃ s e, e ∈ band ∧ atZ s ((P p).q y) e = z :=
    ⟨_, _, hz, atZ_side _ hz.ne⟩
  have hd := r.disc he
  have hq : DifferentiableAt ℝ (P p).q y :=
    (cda (x := y) r.q (contDiffAt_const.prodMk contDiffAt_id) rfl).differentiableAt r.n_ne
  have ha : deriv (fun x => arm s (Z (p, x, e))) y = arm s (deriv (fun x => Z (p, x, e)) y) :=
    ((arm s).hasFDerivAt.comp_hasDerivAt y (r.diff he).hasDerivAt).deriv
  rw [fromBranch_sweep (g := fun s x e => arm s (Z (p, x, e))) hq hd hz.ne
      ((r.cd_gas _ hz).differentiableAt r.n_ne) EventuallyEq.rfl, ha,
    speed_factor s (band_pos he) hd, mul_smul, ← arm_diag, r.eq _ he, r.eval he hz.ne]
  simp only [onsite_apply, driven_apply, forcing, map_add, arm_join, r.arm_ave, add_zero,
    invs, Q, ← smul_add]
  rw [smul_inv_smul₀ (factor_pos s (band_pos he) hd).ne', add_comm ((P p).H _ _)]
  rfl

lemma at_seg : At n (P p) (T p) (F p) (metric Z p) (gas P Z p) y :=
  ⟨r.cd_metric, r.cd_gas, r.metric_eq, r.gas_eq⟩

end Rows

lemma early_joint (h : ∀ x : Dom, Early a b x.2.1 → Z x = 0)
    (hy : Early a b y) :
    Joint n (P p).q (metric Z) (gas P Z) p y ∧
    metric Z p y = 0 ∧ ∀ z, gas P Z p (y, z) = 0 := by
  have ht : Function.uncurry (metric Z) =ᶠ[𝓝 (p, y)] fun _ => 0 := by
    filter_upwards [continuousAt_snd ((early_open a b).mem_nhds hy)] with x hx
    rw [Function.uncurry, metric, h, map_zero]
    exact hx
  have hf (z) : Function.uncurry (gas P Z) =ᶠ[𝓝 (p, y, z)] fun _ => 0 := by
    filter_upwards [continuousAt_snd.fst ((early_open a b).mem_nhds hy)] with x hx
    rw [Function.uncurry, gas, fromBranch, h, map_zero]
    exact hx
  exact ⟨⟨contDiffAt_const.congr_of_eventuallyEq ht,
    fun z _ => contDiffAt_const.congr_of_eventuallyEq (hf z)⟩, ht.eq_of_nhds,
    fun z => (hf z).eq_of_nhds⟩

lemma bound {C : ℝ} (hor : h ∈ uIoo a b)
    (hF : F p = 0)
    (hb : ∀ t ∈ uIcc a b, ((b-a)*(P p).q t ≤ 0 ∨ t = b) →
      ∀ M, 0 ≤ M → BoundAt (slab p₀ hor) p t M (forcing P T F) →
        BoundAt (slab p₀ hor) p t (C*M) Z) :
    Prefix (P p).q a b C (T p) (metric Z p) (gas P Z p) := by
  intro t ht hq M hM hu y hy
  have hf : BoundAt (slab p₀ hor) p t M (forcing P T F) := by
    intro x hx e _
    simp only [forcing, zc, Function.uncurry, hF, Pi.zero_apply, smul_zero,
      join, Prod.norm_def, norm_zero]
    exact max_le (max_le ((norm_fst_le _).trans (hu x hx)) hM)
      (max_le ((norm_snd_le _).trans (hu x hx)) hM)
  have hz := hb t ht hq M hM hf y hy
  exact ⟨(norm_proj _).trans (hz _ mark_mem), fun _ hl =>
    (norm_arm _ _).trans (hz _ hl)⟩

end Reduction

open Reduction in
/-- Parameterized solution on a crossing slab. The auxiliary spray can be
zero (it is used for splicing). For zero spray the output has prefix
bounds for every nearby parameter. -/
public theorem Crossing.solves [FiniteDimensional ℝ R] [FiniteDimensional ℝ S]
    [FiniteDimensional ℝ G] [RadialSolver.Theory]
    {P : ℝ → Pipe R S G} (c : Crossing n p₀ a b h P) :
    Solves n p₀ a b P := by
  obtain ⟨w, J, D, I⟩ := c.indicial
  obtain ⟨C, hC, solve⟩ := extend (RadialSolver.Theory.solve (good c I))
  refine ⟨C, hC, fun T F hT hF => ?_⟩
  obtain ⟨Z, zero, hz⟩ := solve _ (data c hT hF)
  refine ⟨metric Z, gas P Z, ?_⟩
  filter_upwards [hz, c.cd] with p hp cd
  refine ⟨⟨?_, fun _ => early_joint zero⟩, fun hf =>
    bound (p₀ := p₀) c.hor hf hp.2⟩
  intro y hy
  have d : Spot n P p y := ⟨(cd y hy).1, (cd y hy).2⟩
  have r := rows d c.n_pos (hp.1 y hy)
  exact ⟨r.joint, r.at_seg⟩

/-! ## Ingoing turn region -/

variable {P : Pipe R S G} {T t : ℝ → R × S} {F f : ℝ × ℝ → G} {c : ℝ}

@[expose] public section

structure Regular (n : ℕ) (P : Pipe R S G) (y : ℝ) : Prop where
  q : ContDiffAt ℝ n P.q y
  L : ContDiffAt ℝ n P.L y
  K : ∀ z, ContDiffAt ℝ n P.K (y, z)
  H : ∀ z, ContDiffAt ℝ n P.H (y, z)
  B : ∀ z, ContDiffAt ℝ n P.B (y, z)

lemma Regular.cd (d : Regular n P y) (p) : Cd n (fun _ => P) p y :=
  ⟨d.q.comp (p, y) contDiffAt_snd, d.L.comp (p, y) contDiffAt_snd,
   fun z => (d.K z).comp (p, y, z) contDiffAt_snd,
   fun z => (d.H z).comp (p, y, z) contDiffAt_snd,
   fun z => (d.B z).comp (p, y, z) contDiffAt_snd⟩

lemma Cd.regular {P : ℝ → Pipe R S G} (d : Cd n P p y) : Regular n (P p) y :=
  ⟨d.q.comp y (contDiffAt_const.prodMk contDiffAt_id),
   d.L.comp y (contDiffAt_const.prodMk contDiffAt_id),
   fun z => (d.K z).comp (y, z) (contDiffAt_const.prodMk contDiffAt_id),
   fun z => (d.H z).comp (y, z) (contDiffAt_const.prodMk contDiffAt_id),
   fun z => (d.B z).comp (y, z) (contDiffAt_const.prodMk contDiffAt_id)⟩

/-- Hypotheses in a single ingoing chart out to a margin beyond
the horizon. `dead` is support of the kernel on the earlier side;
this lets us integrate over the entire turn box. -/
structure Inbound (n : ℕ) (P : Pipe R S G) (c b : ℝ) (T : ℝ → R × S) : Prop where
  n_pos : 0 < n
  cb : c < b
  reg : ∀ y, y ≤ b → Regular n P y
  cdT : ∀ y, y ≤ b → ContDiffAt ℝ n T y
  start : ∀ᶠ y in atBot, T y = 0
  rising : Rising (n+1) P.q c
  dead : ∀ y, y < c → ∀ z : ℝ, 0 < z → ¬Live (P.q y) z → P.K (y, z) = 0
  post : ∀ y ∈ Ioc c b, 0 < P.q y
  indicial : ∃ w J D, Indicial n P c w J D

lemma At.cont_K (s : At n P T F t f y) (r : Regular n P y) :
    ContinuousOn (fun z => P.K (y, z) (f (y, z))) {z | Live (P.q y) z} :=
  fun z hz => (cda (x := z) ((r.K z).clm_apply (s.cd_f z hz))
    (contDiffAt_const.prodMk contDiffAt_id) rfl).continuousAt.continuousWithinAt

lemma At.add {T' F' t' f'} (s : At n P T F t f y) (s' : At n P T' F' t' f' y)
    (hn : 0 < n) (r : Regular n P y) :
    At n P (T+T') (F+F') (t+t') (f+f') y := by
  have h : (n : ℕ∞ω) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨s.cd_t.add s'.cd_t, fun z hz => (s.cd_f z hz).add (s'.cd_f z hz), ?_, ?_⟩
  · rw [deriv_add (s.cd_t.differentiableAt h) (s'.cd_t.differentiableAt h)]
    simp only [Pi.add_apply, map_add]
    rw [s.metric, s'.metric, moment_add (s.cont_K r) (s'.cont_K r)]
    abel
  · intro z hz
    rw [show f+f' = fun x => f x + f' x from rfl,
      sweep_add _ ((s.cd_f z hz).differentiableAt h) ((s'.cd_f z hz).differentiableAt h)]
    simp only [Pi.add_apply, map_add, s.gas z hz, s'.gas z hz]
    abel

end

namespace Inbound

open Radial MeasureTheory

variable (u : Inbound n P c b T)
include u

lemma n_ne : (n : ℕ∞ω) ≠ 0 := Nat.cast_ne_zero.mpr u.n_pos.ne'

lemma neg (hy : y < c) : P.q y < 0 :=
  (u.rising.mono hy.le self_mem_Iic hy).trans_eq u.rising.zero

/-! ### Coefficients in turn coordinates

Radial variable q, turn variable d. Turn solver gives parabolic
transport direction (d, 1); use the metric variable at d=0.
-/

def back := u.rising.back

def D (q) := deriv P.q (u.back q)

def speedInv (q : ℝ) : R × S →L[ℝ] R × S := (u.D q)⁻¹ • diag q⁻¹

def zi (x : ℝ × ℝ) := plus (-x.1) x.2

def wind (x) := (u.D x.1 * zi x)⁻¹

def pair (x) := (u.back x.1, zi x)

def shape (x : ℝ × ℝ) := Ray.jac Side.pass (-x.1) x.2

open ContinuousLinearMap (fst snd)

def localG (x : ℝ × ℝ) : ((R × S) × G) →L[ℝ] (R × S) × G :=
  (0 : _ →L[ℝ] R × S).prod (u.wind x • (P.B (u.pair x)).comp (snd ..))

def discrete (x : ℝ × ℝ) : ((R × S) × G) →L[ℝ] (R × S) × G :=
  (((u.speedInv x.1).comp (P.L (u.back x.1))).prod
    (u.wind x • P.H (u.pair x))).comp (fst ..)

def weight (x : ℝ × ℝ) : G →L[ℝ] R × S :=
  (u.speedInv x.1).comp (shape x • P.K (u.pair x))

def source (x : ℝ × ℝ) : (R × S) × G :=
  (u.speedInv x.1 (T (u.back x.1)), 0)

variable {q : ℝ} {x : ℝ × ℝ}

lemma back_le (hq : q < 0) : u.back q ≤ c := u.rising.back_le hq.le

lemma D_pos (hq : q < 0) : 0 < u.D q := u.rising.pos (u.back_le hq)

lemma reg_back (hq : q < 0) : Regular n P (u.back q) :=
  u.reg _ ((u.back_le hq).trans u.cb.le)

lemma cd_back (hq : q < 0) : ContDiffAt ℝ n u.back q :=
  (u.rising.cd_back hq.le).of_le (le_self_add)

lemma cd_D (hq : q < 0) : ContDiffAt ℝ n u.D q :=
  (((u.rising.cd (u.back_le hq)).fderiv_right le_rfl).comp q
    (u.cd_back hq)).clm_apply (contDiffAt_const (c := 1))

omit u in
lemma disc (hx : x.1 < 0) : 0 < x.2 ^ 2 + 2 * (-x.1) := by
  linarith [sq_nonneg x.2]

omit u in
lemma cd_zi {k} (hx : x.1 < 0) : ContDiffAt ℝ k zi x :=
  contDiffAt_plus contDiffAt_fst.neg contDiffAt_snd (disc hx)

omit u in
lemma cd_shape {k} (hx : x.1 < 0) : ContDiffAt ℝ k shape x :=
  cd_jac _ contDiffAt_fst.neg contDiffAt_snd (disc hx)

lemma cd_pair (hx : x.1 < 0) : ContDiffAt ℝ n u.pair x :=
  ((u.cd_back hx).comp x contDiffAt_fst).prodMk (cd_zi hx)

lemma cd_wind (hx : x.1 < 0) : ContDiffAt ℝ n u.wind x :=
  (((u.cd_D hx).comp x contDiffAt_fst).mul (cd_zi hx)).inv
    (mul_pos (u.D_pos hx) (plus_pos_of_pos (neg_pos.mpr hx) _)).ne'

section

variable [FiniteDimensional ℝ R] [FiniteDimensional ℝ S]

lemma cd_speedInv (hq : q < 0) : ContDiffAt ℝ n u.speedInv q :=
  ((u.cd_D hq).inv (u.D_pos hq).ne').smul
    ((cd_diag (R := R) (S := S)).contDiffAt.comp q (contDiffAt_id.inv hq.ne))

lemma cd_weight (hx : x.1 < 0) : ContDiffAt ℝ n u.weight x :=
  ((u.cd_speedInv hx).comp x contDiffAt_fst).clm_comp
    ((cd_shape hx).smul (cda ((u.reg_back hx).K _) (u.cd_pair hx) rfl))

lemma cd_source (hx : x.1 < 0) : ContDiffAt ℝ n u.source x :=
  (((u.cd_speedInv hx).comp x contDiffAt_fst).clm_apply
    (cda (u.cdT _ ((u.back_le hx).trans u.cb.le))
      ((u.cd_back hx).comp x contDiffAt_fst) rfl)).prodMk contDiffAt_const

variable [FiniteDimensional ℝ G]

lemma cd_localG (hx : x.1 < 0) : ContDiffAt ℝ n u.localG x :=
  cd_clm fun v => contDiffAt_const.prodMk ((u.cd_wind hx).smul
    ((cda ((u.reg_back hx).B _) (u.cd_pair hx) rfl).clm_apply (contDiffAt_const (c := v.2))))

lemma cd_discrete (hx : x.1 < 0) : ContDiffAt ℝ n u.discrete x :=
  cd_clm fun v => (((u.cd_speedInv hx).comp x contDiffAt_fst).clm_apply
    ((cda (u.reg_back hx).L ((u.cd_back hx).comp x contDiffAt_fst) rfl).clm_apply
      (contDiffAt_const (c := v.1)))).prodMk ((u.cd_wind hx).smul
      ((cda ((u.reg_back hx).H _) (u.cd_pair hx) rfl).clm_apply (contDiffAt_const (c := v.1))))

end

/-! ### Decoding the turn region -/

variable {Z : ℝ × ℝ → (R × S) × G} {z d : ℝ}

def metric (q : ℝ → ℝ) (Z : ℝ × ℝ → (R × S) × G) (y : ℝ) :=
  (Z (q y, 0)).1

def gas (q : ℝ → ℝ) (Z : ℝ × ℝ → (R × S) × G) (x : ℝ × ℝ) :=
  (Z (turnCoord q x)).2

structure Row (u : Inbound n P c b T) (Z : ℝ × ℝ → (R × S) × G) (y : ℝ) : Prop where
  lt : y < c
  cd : ∀ d ∈ tbox, ContDiffAt ℝ n Z (P.q y, d)
  eq : ∀ d ∈ tbox,
    let x := (P.q y, d)
    ((fderiv ℝ Z x (1, 0)).1, (fderiv ℝ Z x (d, 1)).2) =
    u.localG x (Z x) + u.discrete x (Z (P.q y, 0)) +
      ((∫ d in tbox, u.weight (P.q y, d) (Z (P.q y, d)).2), 0) + u.source x

omit u in
lemma box_zero : (0 : ℝ) ∈ tbox := ⟨by norm_num, by norm_num⟩

lemma live_box (hy : y < c) (hz : Live (P.q y) z) :
    z - energy (P.q y) z ∈ tbox := by
  have hq := u.neg hy
  apply turn_box hq
  rwa [turn_z hq (hz.pos hq.le)]

lemma cd_q (hy : y < c) : ContDiffAt ℝ n P.q y :=
  (u.reg y (hy.trans u.cb).le).q

lemma cd_coord (hy : y < c) (hz : Live (P.q y) z) :
    ContDiffAt ℝ n (turnCoord P.q) (y, z) :=
  ((u.cd_q hy).comp (y, z) contDiffAt_fst).prodMk (contDiffAt_snd.sub
    (contDiffAt_energy ((u.cd_q hy).comp (y, z) contDiffAt_fst) contDiffAt_snd hz.ne))

lemma left (hy : y < c) : u.back (P.q y) = y := u.rising.back_left hy.le

namespace Row

variable {u} (r : Row u Z y)
include r

lemma cds (hd : d ∈ tbox) : DifferentiableAt ℝ Z (P.q y, d) :=
  (r.cd d hd).differentiableAt u.n_ne

lemma dq : DifferentiableAt ℝ P.q y := (u.cd_q r.lt).differentiableAt u.n_ne

lemma cd_metric : ContDiffAt ℝ n (metric P.q Z) y :=
  (cda (r.cd _ box_zero) ((u.cd_q r.lt).prodMk contDiffAt_const) rfl).fst

lemma cd_gas (hz : Live (P.q y) z) : ContDiffAt ℝ n (gas P.q Z) (y, z) :=
  (cda (r.cd _ (u.live_box r.lt hz)) (u.cd_coord r.lt hz) rfl).snd

lemma gas_eq (hz : Live (P.q y) z) :
    sweep P.q (gas P.q Z) y z =
      P.H (y, z) (metric P.q Z y) + P.B (y, z) (gas P.q Z (y, z)) := by
  let d := z - energy (P.q y) z
  let x := (P.q y, d)
  have hd : d ∈ tbox := u.live_box r.lt hz
  have dz : (fderiv ℝ (fun t => (Z t).2) x) (d, 1) = (fderiv ℝ Z x (d, 1)).2 := by
    rw [(r.cds hd).hasFDerivAt.snd.fderiv]; rfl
  have hq := u.neg r.lt
  have hi : zi x = z := turn_z hq (hz.pos hq.le)
  have hp : u.pair x = (y, z) := Prod.ext (u.left r.lt) hi
  have hw : u.wind x = (deriv P.q y * z)⁻¹ := by
    rw [wind, hi, D]; simp only [x, u.left r.lt]
  rw [turn_sweep (g := fun t => (Z t).2) r.dq hz.ne
    ((r.cd_gas hz).differentiableAt u.n_ne) (r.cds hd).snd EventuallyEq.rfl]
  change (_ * z) • (fderiv ℝ _ x) (d, 1) = _
  rw [dz]
  have h : (fderiv ℝ Z x (d, 1)).2 =
      u.wind x • P.B (u.pair x) (Z x).2 +
      u.wind x • P.H (u.pair x) (metric P.q Z y) + 0 + 0 :=
    congrArg Prod.snd (r.eq d hd)
  rw [h, add_zero, add_zero, ← smul_add, hw,
    smul_inv_smul₀ (mul_ne_zero (u.rising.pos r.lt.le).ne' hz.ne), hp, add_comm]
  rfl

lemma deriv_metric :
    deriv (metric P.q Z) y =
      deriv P.q y • (fderiv ℝ Z (P.q y, 0) (1, 0)).1 := by
  have h : deriv (metric P.q Z) y = (fderiv ℝ Z (P.q y, 0) (deriv P.q y, 0)).1 :=
    ((r.cds box_zero).hasFDerivAt.fst.comp_hasDerivAt (f := fun t => (P.q t, (0 : ℝ))) y
      (r.dq.hasDerivAt.prodMk (hasDerivAt_const y 0))).deriv
  rw [h, show (deriv P.q y, (0 : ℝ)) = deriv P.q y • (1, (0 : ℝ)) by ext <;> simp,
    map_smul]; rfl

lemma moment_eq [CompleteSpace R] [CompleteSpace S] :
    (∫ d in tbox, u.weight (P.q y, d) (Z (P.q y, d)).2) =
      u.speedInv (P.q y) (moment (P.q y) (fun z => P.K (y, z) (gas P.q Z (y, z)))) := by
  have hq := u.neg r.lt
  let g (d) := P.K (u.pair (P.q y, d)) (Z (P.q y, d)).2
  have hi : IntegrableOn (fun d => shape (P.q y, d) • g d) tbox := by
    apply ContinuousOn.integrableOn_compact (show IsCompact tbox from isCompact_Icc)
    intro d hd
    have hk := cda ((u.reg_back hq).K _) (u.cd_pair (x := (P.q y, d)) hq) rfl
    exact (cda (x := d) ((cd_shape (x := (P.q y, d)) hq).smul
      (hk.clm_apply (r.cd d hd).snd)) (contDiffAt_const.prodMk contDiffAt_id)
      rfl).continuousAt.continuousWithinAt
  rw [moment_turn (G := g) hq]
  · exact (u.speedInv (P.q y)).integral_comp_comm hi
  · intro d _ _
    simp only [g, gas, turnCoord, turn_d hq, pair, u.left r.lt, zi]
  · intro d _ hd
    simp only [g, pair, u.left r.lt, zi,
      u.dead y r.lt _ (plus_pos_of_pos (neg_pos.mpr hq) d) hd, zero_apply]

lemma at_turn [CompleteSpace R] [CompleteSpace S] :
    At n P T 0 (metric P.q Z) (gas P.q Z) y := by
  refine ⟨r.cd_metric, fun _ => r.cd_gas, ?_, fun z hz => by rw [r.gas_eq hz]; simp⟩
  have h : (fderiv ℝ Z (P.q y, 0) (1, 0)).1 =
      0 + u.speedInv (P.q y) (P.L (u.back (P.q y)) (metric P.q Z y)) +
      (∫ d in tbox, u.weight (P.q y, d) (Z (P.q y, d)).2) +
      u.speedInv (P.q y) (T (u.back (P.q y))) :=
    congrArg Prod.fst (r.eq 0 box_zero)
  rw [r.deriv_metric, h, u.left r.lt, r.moment_eq, zero_add, ← map_add, ← map_add, speedInv, D,
    u.left r.lt]
  rw [smul_apply, smul_inv_smul₀ (u.rising.pos r.lt.le).ne',
    diag_inv (u.neg r.lt).ne]

end Row

/-! ### Solution before the crossing -/

omit u in
lemma at_congr (s : At n P T F t f y) {t' f'}
    (ht : t' =ᶠ[𝓝 y] t)
    (hf : ∀ z, Live (P.q y) z → f' =ᶠ[𝓝 (y, z)] f) :
    At n P T F t' f' y := by
  refine ⟨s.cd_t.congr_of_eventuallyEq ht,
    fun z hz => (s.cd_f z hz).congr_of_eventuallyEq (hf z hz), ?_, ?_⟩
  · rw [ht.deriv_eq, ht.eq_of_nhds, s.metric]
    congr 2
    exact moment_congr fun z hz => congrArg _ (hf z hz).eq_of_nhds.symm
  · intro z hz
    rw [sweep_congr (hf z hz), (hf z hz).eq_of_nhds, ht.eq_of_nhds, s.gas z hz]

variable [FiniteDimensional ℝ R] [FiniteDimensional ℝ S] [FiniteDimensional ℝ G]

lemma pre [RadialSolver.Theory] (ha : a < c) :
    ∃ t f, (∀ y, y ≤ a → At n P T 0 t f y) ∧
      ∀ᶠ y in atBot, t y = 0 ∧ ∀ z, f (y, z) = 0 := by
  obtain ⟨w, hw⟩ := eventually_atBot.mp u.start
  obtain ⟨l, hl⟩ := exists_lt (min a w)
  obtain ⟨hla, hlw⟩ := lt_min_iff.mp hl
  have hlc := hla.trans ha
  have qa := u.neg ha
  have ql := u.neg hlc
  have neg' : ∀ x ∈ Icc (P.q l) (P.q a) ×ˢ tbox, x.1 < 0 :=
    fun _ hx => hx.1.2.trans_lt qa
  have hs (d) : ∀ᶠ x in 𝓝 (P.q l, d), u.source x = 0 := by
    have h : ContinuousAt (fun x => u.back x.1) (P.q l, d) :=
      (cda (x := (P.q l, d)) (u.cd_back ql) contDiffAt_fst rfl).continuousAt
    filter_upwards [h.eventually (gt_mem_nhds
      (show u.back (P.q l) < w by rw [u.left hlc]; exact hlw))] with x hx
    rw [source, hw _ hx.le, map_zero]; rfl
  obtain ⟨Z, cd, zero, eq⟩ := RadialSolver.Theory.turn (T := 2101) u.n_pos
    (u.rising.mono hlc.le ha.le hla) (by norm_num)
    (fun x hx => u.cd_localG (neg' x hx))
    (fun x hx => u.cd_discrete (neg' x hx))
    (fun x hx => u.cd_weight (neg' x hx))
    (fun x hx => u.cd_source (neg' x hx)) (fun d _ => hs d)
  let t y := if y < l then 0 else metric P.q Z y
  let f (x : ℝ × ℝ) := if x.1 < l then 0 else gas P.q Z x
  have early (y) (hy : y < l) : t y = 0 ∧ ∀ z, f (y, z) = 0 :=
    ⟨ite_eq_left hy, fun _ => ite_eq_left hy⟩
  refine ⟨t, f, fun y hy => ?_, (eventually_lt_atBot l).mono early⟩
  rcases lt_or_ge y l with h|h
  · exact at_zero (mem_of_superset (gt_mem_nhds h) early)
      (hw y (h.trans hlw).le) (fun _ => rfl)
  have hyc := hy.trans_lt ha
  have mono := u.rising.mono.monotoneOn
  have qy : P.q y ∈ Icc (P.q l) (P.q a) :=
    ⟨mono hlc.le hyc.le h, mono hyc.le ha.le hy⟩
  have row : Row u Z y :=
    ⟨hyc, fun d hd => cd _ ⟨qy, hd⟩,
      fun d hd => (eq (P.q y, d) ⟨qy, hd⟩).self_of_nhds⟩
  apply at_congr row.at_turn
  · rcases h.lt_or_eq with h|h
    · filter_upwards [lt_mem_nhds h] with x hx
      exact ite_eq_right hx.not_gt
    · subst y
      filter_upwards [((u.cd_q hlc).continuousAt.prodMk_nhds continuousAt_const).eventually
        (zero 0 box_zero)] with x hx
      simp [t, metric, hx]
  · intro z hz
    rcases h.lt_or_eq with h|h
    · filter_upwards [continuousAt_fst.eventually (lt_mem_nhds h)] with x hx
      exact ite_eq_right hx.not_gt
    · subst y
      filter_upwards [(u.cd_coord hlc hz).continuousAt.eventually
        (zero _ (u.live_box hlc hz))] with x hx
      simp [f, gas, hx]

end Inbound

/-! ### Splicing -/

/-- Smooth cutoff across any gap. -/
public lemma gate {a b : ℝ} (hab : a < b) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ y, y ≤ a → χ =ᶠ[𝓝 y] fun _ => 1) ∧
      (∀ y, b ≤ y → χ =ᶠ[𝓝 y] fun _ => 0) := by
  obtain ⟨l, hal, hlb⟩ := exists_between hab
  obtain ⟨r, hlr, hrb⟩ := exists_between hlb
  refine ⟨fun y => Real.smoothTransition ((r-y)/(r-l)),
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _),
    fun y hy => ?_, fun y hy => ?_⟩
  · filter_upwards [gt_mem_nhds (hy.trans_lt hal)] with x hx
    exact Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.mpr hlr)).mpr (sub_le_sub_left hx.le _))
  · filter_upwards [lt_mem_nhds (hrb.trans_le hy)] with x hx
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.le) (sub_nonneg.mpr hlr.le))

namespace Splice

def src (P : Pipe R S G) (χ : ℝ → ℝ) (T t : ℝ → R × S) y :=
  χ y • T y + deriv χ y • diag (P.q y) (t y)

def mist (P : Pipe R S G) (χ : ℝ → ℝ) (f : ℝ × ℝ → G) (x : ℝ × ℝ) :=
  (speed (P.q x.1) x.2 * deriv χ x.1) • f x

variable {χ : ℝ → ℝ}

lemma cut (s : At n P T 0 t f y) (hn : 0 < n) (hc : ContDiffAt ℝ n χ y) :
    At n P (src P χ T t) (mist P χ f) (fun y => χ y • t y)
      (fun x => χ x.1 • f x) y := by
  have h : (n : ℕ∞ω) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hd := hc.differentiableAt h
  have cg (z : ℝ) : ContDiffAt ℝ n (fun x => χ x.1) (y, z) :=
    hc.comp _ contDiffAt_fst
  refine ⟨hc.smul s.cd_t, fun z hz => (cg z).smul (s.cd_f z hz), ?_, ?_⟩
  · rw [deriv_fun_smul hd (s.cd_t.differentiableAt h)]
    simp only [src, map_add, map_smul, moment_smul, s.metric, smul_add]
    abel
  · intro z hz
    rw [sweep_smul _ ((cg z).differentiableAt h) ((s.cd_f z hz).differentiableAt h),
      sweep_fst _ hd, s.gas z hz]
    simp only [mist, map_smul, Pi.zero_apply, add_zero, smul_add, smul_eq_mul]

lemma flat {v : ℝ} (h : χ =ᶠ[𝓝 y] fun _ => v) :
    src P χ T t y = v • T y ∧ ∀ z, mist P χ f (y, z) = 0 := by
  simp [src, mist, h.eq_of_nhds, h.deriv_eq]

structure JointCut (n : ℕ) (P : Pipe R S G) (T t : ℝ → R × S) (f : ℝ × ℝ → G)
    (c b a : ℝ) (χ : ℝ → ℝ) : Prop extends Inbound n P c b T where
  ac : a < c
  either : ∀ y, y ≤ b → (y < c ∧ At n P T 0 t f y) ∨ χ =ᶠ[𝓝 y] (fun _ => 0)
  early : ∀ y, y ≤ a → χ =ᶠ[𝓝 y] fun _ => 1
  cd : ContDiff ℝ ∞ χ
  range : -1 < P.q a

namespace JointCut

variable (s : JointCut n P T t f c b a χ)
include s

lemma ab : a < b := s.ac.trans s.cb

lemma cd_at : ContDiffAt ℝ n χ y :=
  s.cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top (α := ℕ∞)))

lemma cd_deriv : ContDiffAt ℝ n (deriv χ) y :=
  (s.cd.contDiffAt.fderiv_right
    (show (n : ℕ∞ω) + 1 ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).clm_apply
      (contDiffAt_const (c := 1))

lemma global (hy : y ≤ b) :
    At n P (src P χ T t) (mist P χ f) (fun y => χ y • t y)
      (fun x => χ x.1 • f x) y := by
  rcases s.either y hy with ⟨-, h⟩|h
  · exact cut h s.n_pos s.cd_at
  · obtain ⟨h₁, h₂⟩ := flat (P := P) (T := T) (t := t) (f := f) h
    apply at_zero _ (h₁.trans (zero_smul ..)) h₂
    filter_upwards [h] with x hx
    simp [hx]

lemma ub (hy : y ∈ uIcc a b) : y ≤ b :=
  ((uIcc_of_le s.ab.le).subset hy).2

lemma disc_range (hy : y ∈ uIcc a b) : -1 < P.q y := by
  rcases le_or_gt y c with h|h
  · exact s.range.trans_le (s.rising.mono.monotoneOn s.ac.le h
      ((uIcc_of_le s.ab.le).subset hy).1)
  · exact (by norm_num : (-1 : ℝ) < 0).trans (s.post y ⟨h, s.ub hy⟩)

lemma crossing : Crossing n 0 a b c (fun _ => P) := by
  refine ⟨s.n_pos, ?_, Eventually.of_forall fun p y hy =>
    ⟨(s.reg y (s.ub hy)).cd p, s.disc_range hy⟩, ?_, ?_, s.indicial⟩
  · rw [uIoo_of_lt s.ab]; exact ⟨s.ac, s.cb⟩
  · intro y hy
    rcases lt_trichotomy y c with h|rfl|h
    · exact iff_of_false (s.neg h).ne h.ne
    · exact iff_of_true s.rising.zero rfl
    · exact iff_of_false (s.post y ⟨h, s.ub hy⟩).ne' h.ne'
  · rw [uIcc_of_le s.ac.le]
    intro y hy h
    exact mul_neg_of_pos_of_neg (sub_pos.mpr s.ab) (s.neg (hy.2.lt_of_ne h))

lemma left (hy : y ≤ a) : ∀ᶠ x in 𝓝 y,
    (T - src P χ T t) x = 0 ∧ ∀ z, (-mist P χ f) (x, z) = 0 := by
  filter_upwards [eventually_eventually_nhds.mpr (s.early y hy)] with x hx
  obtain ⟨h₁, h₂⟩ := flat (P := P) (T := T) (t := t) (f := f) hx
  simp [h₁, h₂]

lemma feed [FiniteDimensional ℝ R] [FiniteDimensional ℝ S] :
    Feed n 0 a b (fun _ => T - src P χ T t) := by
  refine ⟨?_, (continuousAt_snd.eventually (s.left le_rfl)).mono fun _ hx => hx.1⟩
  intro y hy
  suffices h : ContDiffAt ℝ n (src P χ T t) y from
    ((s.cdT y (s.ub hy)).sub h).comp (0, y) contDiffAt_snd
  rcases s.either y (s.ub hy) with ⟨-, h⟩|h
  · exact (s.cd_at.smul (s.cdT y (s.ub hy))).add (s.cd_deriv.smul
      (((cd_diag (R := R) (S := S)).contDiffAt.comp y
        (s.reg y (s.ub hy)).q).clm_apply h.cd_t))
  apply (contDiffAt_const (c := (0 : R × S))).congr_of_eventuallyEq
  filter_upwards [eventually_eventually_nhds.mpr h] with x hx
  exact (flat (f := f) hx).1.trans (zero_smul ..)

lemma live {e : ℝ} (hy : y ∈ uIcc a b) (h : y < c) (he : e ∈ band) (i) :
    Live (P.q y) (atZ i (P.q y) e) := by
  have hd := band_disc he (s.disc_range hy)
  rw [Live, energy_atZ hd]
  · exact he
  · have hp := Radial.plus_pos (P.q y) (band_pos he)
    cases i
    · exact hp.ne'
    · rw [atZ, Radial.minus_eq (band_pos he) hd.le]
      exact div_ne_zero (mul_ne_zero (by norm_num) (s.neg h).ne) hp.ne'

lemma spray : Spray n 0 a b P.q (fun _ => -mist P χ f) := by
  refine ⟨?_, fun z =>
    (continuousAt_snd.fst.eventually (s.left le_rfl)).mono fun _ hx => hx.2 _⟩
  intro y hy e he i
  let z := atZ i (P.q y) e
  suffices h : ContDiffAt ℝ n (mist P χ f) (y, z) from
    h.neg.comp (0, y, z) contDiffAt_snd
  rcases s.either y (s.ub hy) with ⟨hyc, h⟩|h
  · exact ((((contDiffAt_snd.pow 2).div_const _).add
      ((s.reg y (s.ub hy)).q.comp (y, z) contDiffAt_fst)).mul
        (s.cd_deriv.comp (y, z) contDiffAt_fst)).smul (h.cd_f z (s.live hy hyc he i))
  apply (contDiffAt_const (c := (0 : G))).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (eventually_eventually_nhds.mpr h)] with x hx
  exact (flat (T := T) (t := t) hx).2 x.2

end JointCut
end Splice

open Splice

/-- Solution on an incoming region, including the turns and horizon.
Splice the two solutions by cutting off the first one and solving
for the residual on a crossing slab. -/
public theorem Inbound.solve [FiniteDimensional ℝ R] [FiniteDimensional ℝ S]
    [FiniteDimensional ℝ G] [RadialSolver.Theory] (u : Inbound n P c b T) :
    ∃ t f, (∀ y, y ≤ b → At n P T 0 t f y) ∧
      ∀ᶠ y in atBot, t y = 0 ∧ ∀ z, f (y, z) = 0 := by
  have hn : ∀ᶠ y in 𝓝[<] c, -1 < P.q y :=
    ((u.rising.cd le_rfl).continuousAt.eventually
      (lt_mem_nhds (by rw [u.rising.zero]; norm_num))).filter_mono nhdsWithin_le_nhds
  obtain ⟨a, hq, hac⟩ := (hn.and self_mem_nhdsWithin).exists
  obtain ⟨d, had, hdc⟩ := exists_between (show a < c from hac)
  obtain ⟨t, f, e, h⟩ := u.pre hdc
  obtain ⟨χ, hc, hl, hr⟩ := gate had
  have s : JointCut n P T t f c b a χ := by
    refine ⟨u, hac, fun y _ => ?_, hl, hc, hq⟩
    rcases le_total y d with hy|hy
    · exact .inl ⟨hy.trans_lt hdc, e y hy⟩
    · exact .inr (hr y hy)
  obtain ⟨_, _, sol⟩ := s.crossing.solves
  obtain ⟨t', f', ev⟩ := sol _ _ s.feed s.spray
  have sp := ev.self_of_nhds.1
  refine ⟨t' 0 + (fun y => χ y • t y), f' 0 + (fun x => χ x.1 • f x), ?_, ?_⟩
  · intro y hy
    have hz : At n P (T - src P χ T t) (-mist P χ f) (t' 0) (f' 0) y := by
      rcases lt_or_ge y a with h|h
      · obtain ⟨h₁, h₂⟩ := (s.left h.le).self_of_nhds
        exact sp.at_early ((early_of_lt s.ab).mpr h) h₁ h₂
      · exact (sp.seg y (by rw [uIcc_of_le s.ab.le]; exact ⟨h, hy⟩)).2
    simpa only [sub_add_cancel, neg_add_cancel] using
      hz.add (s.global hy) u.n_pos (u.reg y hy)
  · filter_upwards [h, eventually_lt_atBot a] with y hy hya
    obtain ⟨_, ht, hf⟩ := sp.early y ((early_of_lt s.ab).mpr hya)
    simp [hy.1, hy.2, ht, hf]

end Pipe

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear
