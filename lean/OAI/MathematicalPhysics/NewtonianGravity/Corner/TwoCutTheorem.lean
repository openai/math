module

public import OAI.MathematicalPhysics.NewtonianGravity.Corner.Solver
import OAI.MathematicalPhysics.NewtonianGravity.Corner.Cut.Prepare
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Superpose

noncomputable section

open Filter
open scoped ContDiff Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed
namespace OAI.MathematicalPhysics.NewtonianGravity.Corner

@[expose] public section

variable {P A B S U Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

local notation "X" => S × U × Z
local notation "D" => P × A × B × S × U × Z

/-- Hypotheses for the two-cut construction.
`Ω` is the domain of the step; `V` an open parameter set. -/
structure CutData (F : D → X) (Ω : Set D)
    (Da : A →L[ℝ] A) (Db : B →L[ℝ] B)
    (Ls : S →L[ℝ] S) (Lu : U ≃L[ℝ] U)
    (V : Set P) (r : ℝ) : Prop where
  isOpen : IsOpen Ω
  smooth : ∀ t ∈ Ω, ContDiffAt ℝ ∞ F t
  ha : ‖Da‖ < 1
  hb : ‖Db‖ < 1
  hs : ‖Ls‖ < 1
  hu : ‖Lu.symm.toContinuousLinearMap‖ < 1
  open_V : IsOpen V
  r_pos : 0 < r
  axes : ∀ p ∈ V, ∀ a b, ‖a‖ < r → ‖b‖ < r → (a = 0 ∨ b = 0) →
    ∀ x, (p, a, b, x) ∈ Ω
  affine : ∀ p ∈ V, ∀ a b, ‖a‖ < r → ‖b‖ < r → (a = 0 ∨ b = 0) →
    ∃ L : X →L[ℝ] X, ∀ x, F (p, a, b, x) = F (p, a, b, 0) + L x
  split : ∀ p ∈ V, ∀ x, F (p, 0, 0, x) = (Ls x.1, Lu x.2.1, x.2.2)

structure TwoCut (F : D → X) (Ω : Set D)
    (Da : A →L[ℝ] A) (Db : B →L[ℝ] B) (V : Set P) (r : ℝ) where
  sol : D → C(K, X)
  open_V : IsOpen V
  r_pos : 0 < r
  cd_sol : ∀ {p a b}, p ∈ V → ‖a‖ < r → ‖b‖ < r → ∀ x,
    ContDiffAt ℝ ∞ sol (p, a, b, x)
  init : ∀ {p a b}, p ∈ V → ‖a‖ < r → ‖b‖ < r → ∀ x j,
    (sol (p, a, b, x) (0, j)).1 = x.1
  final : ∀ {p a b}, p ∈ V → ‖a‖ < r → ‖b‖ < r → ∀ x i,
    (sol (p, a, b, x) (i, 0)).2.1 = x.2.1
  corner : ∀ {p a b}, p ∈ V → ‖a‖ < r → ‖b‖ < r → ∀ x,
    sol (p, a, b, x) (⊤, ⊤) = (0, 0, x.2.2)
  bound : ∀ {p a b}, p ∈ V → ‖a‖ < r → ‖b‖ < r → ∀ x k,
    ‖sol (p, a, b, x) k‖ ≤ 3 * (‖x‖ + 1)
  steps : ∀ R : ℝ, ∃ N : ℕ, ∀ {p a b}, p ∈ V → ‖a‖ < r → ‖b‖ < r →
    ∀ x, ‖x‖ ≤ R → ∀ i j : ℕ∞, N ≤ i + j →
      let t := (p, decay Da (j + 1) a, decay Db i b, sol (p, a, b, x) (i, j + 1))
      t ∈ Ω ∧ F t = sol (p, a, b, x) (i + 1, j)
  left_unique : ∀ {p a b}, p ∈ V → ‖a‖ < r → ‖b‖ < r →
    ∀ x : X, ∀ y : ℕ → X,
      (∀ i : ℕ, F (p, 0, (Db ^ i) b, y i) = y (i + 1)) → (y 0).1 = x.1 →
      Tendsto y atTop (𝓝 (0, 0, x.2.2)) → ∀ i : ℕ, sol (p, a, b, x) (i, ⊤) = y i
  right_unique : ∀ {p a b}, p ∈ V → ‖a‖ < r → ‖b‖ < r →
    ∀ x : X, ∀ y : ℕ → X,
      (∀ j : ℕ, F (p, (Da ^ (j + 1)) a, 0, y (j + 1)) = y j) → (y 0).2.1 = x.2.1 →
      Tendsto y atTop (𝓝 (0, 0, x.2.2)) → ∀ j : ℕ, sol (p, a, b, x) (⊤, j) = y j

namespace TwoCut

variable {F : (P × A × B × S × U × Z) → S × U × Z} {Ω : Set (P × A × B × S × U × Z)}
    {Da : A →L[ℝ] A} {Db : B →L[ℝ] B} {V : Set P} {r : ℝ}
variable (d : TwoCut F Ω Da Db V r)
variable {p : P} {a : A} {b : B} (hp : p ∈ V) (ha : ‖a‖ < r) (hb : ‖b‖ < r)

include hp ha hb

theorem left_step (x : X) (i : ℕ) :
    F (p, 0, (Db ^ i) b, d.sol (p, a, b, x) (i, ⊤)) = d.sol (p, a, b, x) ((i + 1 : ℕ), ⊤) := by
  obtain ⟨N, hN⟩ := d.steps ‖x‖
  simpa using (hN hp ha hb x le_rfl i ⊤ (by simp)).2

theorem right_step (x : X) (j : ℕ) :
    F (p, (Da ^ (j + 1)) a, 0, d.sol (p, a, b, x) (⊤, (j + 1 : ℕ))) =
      d.sol (p, a, b, x) (⊤, j) := by
  obtain ⟨N, hN⟩ := d.steps ‖x‖
  simpa [decay_succ, pow_succ'] using (hN hp ha hb x le_rfl ⊤ j (by simp)).2

theorem left_limit (x : X) :
    Tendsto (fun i : ℕ => d.sol (p, a, b, x) (i, ⊤)) atTop (𝓝 (0, 0, x.2.2)) := by
  rw [← d.corner hp ha hb x]
  exact ((d.sol _).continuous.tendsto _).comp
    (ENat.tendsto_natCast_nhds_top.prodMk_nhds tendsto_const_nhds)

theorem right_limit (x : X) :
    Tendsto (fun j : ℕ => d.sol (p, a, b, x) (⊤, j)) atTop (𝓝 (0, 0, x.2.2)) := by
  rw [← d.corner hp ha hb x]
  exact ((d.sol _).continuous.tendsto _).comp
    (tendsto_const_nhds.prodMk_nhds ENat.tendsto_natCast_nhds_top)

theorem cd_eval_sol (x : X) (k : K) :
    ContDiffAt ℝ ∞ (fun t => d.sol t k) (p, a, b, x) :=
  cd_eval (d.cd_sol hp ha hb x) _

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
  [FiniteDimensional ℝ S] [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z]

theorem conv_sol (x : X) {ι : Type*} {c : ι → K} {k : K} {l : Filter ι}
    (hc : Tendsto c l (𝓝 k)) :
    CConv ∞ l (p, a, b, x) (fun i t => d.sol t (c i)) (fun t => d.sol t k) := by
  apply cConv_eval _ hc
  have he : ∀ᶠ t in 𝓝 (p, a, b, x), t.1 ∈ V ∧ ‖t.2.1‖ < r ∧ ‖t.2.2.1‖ < r :=
    (continuousAt_fst.eventually (d.open_V.mem_nhds hp)).and
      ((continuousAt_snd.fst.norm.eventually (gt_mem_nhds ha)).and
       (continuousAt_snd.snd.fst.norm.eventually (gt_mem_nhds hb)))
  exact he.mono fun _ h => d.cd_sol h.1 h.2.1 h.2.2 _

end TwoCut

end

namespace Cut

section
variable (S U : Type*)
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

structure Model where
  q : ℝ
  pos : 0 < q
  lt : q < 1
  Ls : S →L[ℝ] S
  Lu : U ≃L[ℝ] U
  hs : ‖Ls‖ ≤ q
  hu : ‖Lu.symm.toContinuousLinearMap‖ ≤ q

end

variable {S U Z : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

local notation "X" => S × U × Z
local notation "Y" => (S × Z) × U × Z

namespace Model
variable (m : Model S U)

def δ : ℝ := (1 - m.q) / 10

theorem δpos : 0 < m.δ := by unfold δ; est [m.lt]

def split (x : X) : X := (m.Ls x.1, m.Lu x.2.1, x.2.2)

def wt : C(K, Weights) := ⟨_, continuous_weights m.pos m.lt⟩

theorem norm_wt (i j : ℕ∞) : ‖m.wt (i, j)‖ ≤ 1 := norm_weights m.pos m.lt i j

-- The weighted problem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Valid (H : E → X → X × X) (l : C(K, E)) (z : X) : Prop where
  cd : ∀ i j x, ‖x‖ ≤ 3 * (‖z‖ + 1) → ContDiffAt ℝ ∞ (Function.uncurry H) (l (i, j), x)
  lip : ∀ i j x y, (max ‖x‖ ‖y‖ ≤ 3 * (‖z‖ + 1) ∨ i + j = ⊤) →
    ‖H (l (i, j)) x - H (l (i, j)) y‖ ≤ m.δ * ‖x - y‖
  small : ∀ i j, ‖H (l (i, j)) 0‖ < m.δ

def step (H : E → X → X × X) (l : C(K, E)) (i j : ℕ∞) (x : X) : X :=
  m.split x + combine (m.wt (i, j)) (H (l (i, j)) x)

structure Result (H : E → X → X × X) (l : C(K, E)) (z : X) (x : C(K, X)) : Prop where
  bound : ∀ k, ‖x k‖ ≤ 3 * (‖z‖ + 1)
  fst : ∀ j, (x (0, j)).1 = z.1
  snd : ∀ i, (x (i, 0)).2.1 = z.2.1
  center : (x (⊤, ⊤)).2.2 = z.2.2
  step : ∀ i j, m.step H l i j (x (i, j + 1)) = x (i + 1, j)

/-! ### Elementary bounds -/

theorem combine_sub (w : Weights) (a b : Z × Z) :
    combine w a - combine w b = combine w (a - b) := by
  unfold combine
  rw [Prod.fst_sub, Prod.snd_sub, smul_sub, smul_sub, add_sub_add_comm]

theorem norm_combine {r : ℝ} {w : Weights} (hw : ‖w‖ ≤ r) (a : Z × Z) :
    ‖combine w a‖ ≤ 2 * r * ‖a‖ := by
  unfold combine
  est [mk_norm_le.mp hw, norm_fst_le a, norm_snd_le a]

theorem stable {r : ℝ} {x : S} (hx : ‖x‖ ≤ r) (e : S) :
    ‖m.Ls x + e‖ ≤ m.q * r + ‖e‖ :=
  (norm_add_le ..).trans (add_le_add_left (m.Ls.le_of_opNorm_le_of_le m.hs hx) _)

theorem unstable {r : ℝ} {x : U} (hx : ‖x‖ ≤ r) (e : U) :
    ‖m.Lu.symm (x - e)‖ ≤ m.q * r + ‖e‖ := by
  refine (m.Lu.symm.toContinuousLinearMap.le_of_opNorm_le_of_le m.hu (norm_sub_le x e)).trans ?_
  est [hx, m.lt, m.pos]

/-! ### The doubled center

Write the center at (i,j) as

`c + q^j • A + q^i • B`.

To get the correct step increment `q^j • h₁ + q^i • h₂` from (i,j+1) to (i+1,j),
arrange

`A' = q • A + h₁` and `B = q • B' - h₂`.

Thus the pair (stable, A) evolves contractively forwards and (unstable, B)
backwards up to the small forcing; the doubled problem is fully hyperbolic.
-/

def project (c : Z) (w : Weights) (y : Y) : X :=
  (y.1.1, y.2.1, c + combine w (y.1.2, y.2.2))

section
omit [NormedSpace ℝ S] [NormedSpace ℝ U]

theorem norm_project (c : Z) {w : Weights} (hw : ‖w‖ ≤ 1) (y : Y) :
    ‖project c w y‖ ≤ ‖c‖ + 2 * ‖y‖ := by
  obtain ⟨ha, hb⟩ := mk_norm_le.mp (norm_fst_le y)
  obtain ⟨hd, he⟩ := mk_norm_le.mp (norm_snd_le y)
  have h : ‖y‖ ≤ ‖c‖ + 2 * ‖y‖ := by est
  refine mk_norm_le.mpr ⟨ha.trans h, mk_norm_le.mpr ⟨hd.trans h, ?_⟩⟩
  have hi : ‖(y.1.2, y.2.2)‖ ≤ ‖y‖ := mk_norm_le.mpr ⟨hb, he⟩
  est [norm_combine hw (y.1.2, y.2.2), hi]

theorem sub_project (c : Z) {w : Weights} (hw : ‖w‖ ≤ 1) (y y' : Y) :
    ‖project c w y - project c w y'‖ ≤ 2 * ‖y - y'‖ := by
  have e : project c w y - project c w y' = project 0 w (y - y') := by
    unfold project
    rw [Prod.mk_sub_mk, Prod.mk_sub_mk, add_sub_add_left_eq_sub, combine_sub, zero_add]
    rfl
  rw [e]
  exact (norm_project 0 hw (y - y')).trans_eq (by rw [norm_zero, zero_add])

end

-- Given the two candidate states and the pair of forcing terms for one step,
-- return what the outgoing stable pair and incoming unstable pair should be.
def advance (w : Weights) (p : Y × Y) (h : X × X) : Y :=
  let e := combine w h
  ((m.Ls p.1.1.1 + e.1, m.q • p.1.1.2 + h.1.2.2),
   m.Lu.symm (p.2.2.1 - e.2.1), m.q • p.2.2.2 - h.2.2.2)

theorem advance_sub (w : Weights) (p p' : Y × Y) (h h' : X × X) :
    m.advance w p h - m.advance w p' h' = m.advance w (p - p') (h - h') := by
  unfold advance
  rw [← combine_sub]
  simp only [Prod.mk_sub_mk, Prod.fst_sub, Prod.snd_sub, smul_sub]
  rw [m.Ls.map_sub, add_sub_add_comm, add_sub_add_comm (m.q • _),
    ← m.Lu.symm.map_sub, sub_sub_sub_comm, sub_sub_sub_comm (m.q • _)]

omit [NormedSpace ℝ S] [NormedSpace ℝ U] [NormedSpace ℝ Z] in
theorem norm_center (x : X) : ‖x.2.2‖ ≤ ‖x‖ :=
  (norm_snd_le _).trans (norm_snd_le x)

omit [NormedSpace ℝ S] [NormedSpace ℝ U] in
theorem bound_project {z : X} {w : Weights} (hw : ‖w‖ ≤ 1) {y : Y} (hy : ‖y‖ ≤ ‖z‖ + 1) :
    ‖project z.2.2 w y‖ ≤ 3 * (‖z‖ + 1) :=
  (norm_project _ hw y).trans (by est +full -enrich [norm_center z, hy])

theorem norm_advance {w : Weights} (hw : ‖w‖ ≤ 1) (p : Y × Y) (h : X × X) :
    ‖m.advance w p h‖ ≤ m.q * ‖p‖ + 2 * ‖h‖ := by
  obtain ⟨ha, hb⟩ := mk_norm_le.mp ((norm_fst_le _).trans (norm_fst_le p))
  obtain ⟨hc, hd⟩ := mk_norm_le.mp ((norm_snd_le _).trans (norm_snd_le p))
  have he : ‖combine w h‖ ≤ 2 * ‖h‖ := by simpa only [mul_one] using norm_combine hw h
  have hcenter {z v : Z} (hz : ‖z‖ ≤ ‖p‖) (hv : ‖v‖ ≤ ‖h‖) :
      ‖m.q • z‖ + ‖v‖ ≤ m.q * ‖p‖ + 2 * ‖h‖ := by est [hz, hv, m.pos]
  refine mk_norm_le.mpr ⟨mk_norm_le.mpr ⟨?_, ?_⟩, mk_norm_le.mpr ⟨?_, ?_⟩⟩
  · exact (m.stable ha _).trans (add_le_add_right ((norm_fst_le _).trans he) _)
  · exact (norm_add_le ..).trans (hcenter hb ((norm_center _).trans (norm_fst_le h)))
  · exact (m.unstable hc _).trans
      (add_le_add_right ((norm_fst_le _).trans ((norm_snd_le _).trans he)) _)
  · exact (norm_sub_le ..).trans (hcenter hd ((norm_center _).trans (norm_snd_le h)))

def current (w : Weights) : Weights := (w.1 * m.q, w.2)
def next (w : Weights) : Weights := (w.1, w.2 * m.q)

theorem current_wt (i j : ℕ∞) :
    m.current (m.wt (i, j)) = m.wt (i, j + 1) :=
  Prod.ext ((mul_comm ..).trans (decay_succ _ _).symm) rfl

theorem next_wt (i j : ℕ∞) :
    m.next (m.wt (i, j)) = m.wt (i + 1, j) :=
  Prod.ext rfl ((mul_comm ..).trans (decay_succ _ _).symm)

-- Intertwining of the two steps.
theorem project_advance (w : Weights) (c : Z) {y y' : Y} {h : X × X}
    (ha : m.advance w (y, y') h = (y'.1, y.2)) :
    m.split (project c (m.current w) y) + combine w h =
      project c (m.next w) y' := by
  simp only [advance, Prod.ext_iff] at ha
  obtain ⟨⟨hs, ho⟩, hu, hi⟩ := ha
  refine Prod.ext hs (Prod.ext ?_ ?_)
  · change m.Lu y.2.1 + (combine w h).2.1 = y'.2.1
    rw [← hu, m.Lu.apply_symm_apply, sub_add_cancel]
  · dsimp only [current, next, split, project, combine, Prod.snd_add, Prod.smul_snd]
    rw [← hi, ← ho, add_assoc, add_add_add_comm, smul_sub, smul_add, mul_smul, mul_smul,
      sub_add_cancel]

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

theorem cd_project {t : T} {c : T → Z} {w : T → Weights} {y : T → Y}
    (hc : ContDiffAt ℝ ∞ c t) (hw : ContDiffAt ℝ ∞ w t) (hy : ContDiffAt ℝ ∞ y t) :
    ContDiffAt ℝ ∞ (fun t => project (c t) (w t) (y t)) t :=
  hy.fst.fst.prodMk (hy.snd.fst.prodMk
    (hc.add ((hw.fst.smul hy.fst.snd).add (hw.snd.smul hy.snd.snd))))

theorem cd_advance {t : T} {w : T → Weights} {p : T → Y × Y} {h : T → X × X}
    (hw : ContDiffAt ℝ ∞ w t) (hp : ContDiffAt ℝ ∞ p t) (hh : ContDiffAt ℝ ∞ h t) :
    ContDiffAt ℝ ∞ (fun t => m.advance (w t) (p t) (h t)) t := by
  have he := (hw.fst.smul hh.fst).add (hw.snd.smul hh.snd)
  have hs := (m.Ls.contDiff.contDiffAt.comp t hp.fst.fst.fst).add he.fst
  have hu := m.Lu.symm.contDiff.contDiffAt.comp t (hp.snd.snd.fst.sub he.snd.fst)
  exact (hs.prodMk ((contDiffAt_const.smul hp.fst.fst.snd).add hh.fst.snd.snd)).prodMk
    (hu.prodMk ((contDiffAt_const.smul hp.snd.snd.snd).sub hh.snd.snd.snd))

/-! ### The mixed step -/

def predictor (H : E → X → X × X) (t : (Z × Weights) × E) (p : Y × Y) : Y :=
  m.advance t.1.2 p (H t.2 (project t.1.1 (m.current t.1.2) p.1))

theorem cd_predictor {H : E → X → X × X} (c : Z) (w : Weights) (e : E) (p : Y × Y)
    (hh : ContDiffAt ℝ ∞ (Function.uncurry H) (e, project c (m.current w) p.1)) :
    ContDiffAt ℝ ∞ (Function.uncurry (m.predictor H)) (((c, w), e), p) := by
  let t := (((c, w), e), p)
  have hx : ContDiffAt ℝ ∞ (fun t => project t.1.1.1 (m.current t.1.1.2) t.2.1) t :=
    cd_project contDiffAt_fst.fst.fst
      ((contDiffAt_fst.fst.snd.fst.mul contDiffAt_const).prodMk contDiffAt_fst.fst.snd.snd)
      contDiffAt_snd.fst
  exact m.cd_advance contDiffAt_fst.fst.snd contDiffAt_snd
    (hh.comp (f := fun t => (t.1.2, project t.1.1.1 (m.current t.1.1.2) t.2.1)) t
      (contDiffAt_fst.snd.prodMk hx))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem predictor_lip {H : E → X → X × X} (c : Z) {w : Weights} (hw : ‖w‖ ≤ 1)
    (hw' : ‖m.current w‖ ≤ 1) (e : E) (p p' : Y × Y)
    (hh : let x := project c (m.current w) p.1
          let x' := project c (m.current w) p'.1
          ‖H e x - H e x'‖ ≤ m.δ * ‖x - x'‖) :
    ‖m.predictor H ((c, w), e) p - m.predictor H ((c, w), e) p'‖ ≤
      (m.q + 4 * m.δ) * ‖p - p'‖ := by
  have hp : ‖p.1 - p'.1‖ ≤ ‖p - p'‖ := norm_fst_le (p - p')
  unfold predictor
  dsimp only at hh ⊢
  rw [m.advance_sub]
  refine (m.norm_advance hw _ _).trans ?_
  est -enrich [hh, m.δpos, hp, sub_project c hw' p.1 p'.1]

theorem predictor_ok {H : E → X → X × X} {l : C(K, E)} {z : X}
    (hv : m.Valid H l z) (i j : ℕ∞) :
    StepOK ∞ (m.q + 4 * m.δ) (‖z‖ + 1) (m.predictor H) ((z.2.2, m.wt (i, j)), l (i, j)) := by
  let w := m.wt (i, j)
  have hw : ‖w‖ ≤ 1 := m.norm_wt i j
  have hw' : ‖m.current w‖ ≤ 1 := (m.current_wt i j).symm ▸ m.norm_wt i (j + 1)
  let x (p : Y × Y) := project z.2.2 (m.current w) p.1
  have hx {p : Y × Y} (hp : ‖p‖ ≤ ‖z‖ + 1) := bound_project hw' ((norm_fst_le _).trans hp)
  refine ⟨fun p hp => m.cd_predictor _ _ _ _ (hv.cd _ _ _ (hx hp)), ?_, ?_⟩
  · exact fun hp hp' =>
      m.predictor_lip _ hw hw' _ _ _ (hv.lip i j _ _ (.inl (max_le (hx hp) (hx hp'))))
  · have hx' : ‖x 0‖ ≤ ‖z‖ := by
      refine (norm_project z.2.2 hw' 0).trans ?_
      rw [norm_zero, mul_zero, add_zero]
      exact norm_center z
    have hh : ‖H (l (i, j)) (x 0)‖ ≤ m.δ * (‖z‖ + 1) := by
      have h := hv.lip i j (x 0) 0 (.inl (by rw [norm_zero]; est [hx']))
      rw [sub_zero] at h
      refine (norm_le_norm_sub_add _ (H (l (i, j)) 0)).trans ?_
      est -enrich [h, hx', hv.small i j, m.δpos]
    refine (m.norm_advance hw 0 (H _ (x 0))).trans_lt ?_
    rw [norm_zero, mul_zero, zero_add]
    unfold δ at hh ⊢
    est [hh, m.lt]

/-! ### Existence -/

def pack (c : Z) : C(K, Z × Weights) :=
  (ContinuousMap.const K c).prodMk m.wt

theorem cd_pack : ContDiff ℝ ∞ (m.pack (Z := Z)) :=
  contDiff_iff_contDiffAt.mpr fun _ => ContDiffAt.cprodMk (ContDiffAt.cconst contDiffAt_id)
    contDiffAt_const

def liftBoundary (z : X) : Y := ((z.1, 0), z.2.1, 0)

omit [NormedSpace ℝ S] [NormedSpace ℝ U] [NormedSpace ℝ Z] in
theorem norm_boundary (z : X) : ‖liftBoundary z‖ < ‖z‖ + 1 := by
  refine lt_of_le_of_lt ?_ (lt_add_one ‖z‖)
  have hz : ‖(0 : Z)‖ ≤ ‖z‖ := norm_zero.trans_le (norm_nonneg _)
  exact mk_norm_le.mpr ⟨mk_norm_le.mpr ⟨norm_fst_le z, hz⟩,
    mk_norm_le.mpr ⟨(norm_fst_le _).trans (norm_snd_le z), hz⟩⟩

omit [NormedSpace ℝ E] in
theorem lower {H : E → X → X × X} {l : C(K, E)} {z : X}
    {y : C(K, Y)} {x : C(K, X)}
    (hy : Sol (m.predictor H) ((m.pack z.2.2).prodMk l) (‖z‖ + 1) (liftBoundary z) y)
    (hx : ∀ k, x k = project z.2.2 (m.wt k) (y k)) :
    m.Result H l z x where
  bound k := by
    rw [hx]
    exact bound_project (m.norm_wt _ _) ((y.norm_coe_le_norm k).trans hy.norm_lt.le)
  fst j := by rw [hx]; exact (congrArg Prod.fst (hy.boundary.fst j) : _)
  snd i := by rw [hx]; exact (congrArg Prod.fst (hy.boundary.snd i) : _)
  center := by
    rw [hx, show m.wt (⊤, ⊤) = (0, 0) from rfl]
    dsimp only [project, combine]
    rw [zero_smul, zero_smul, add_zero, add_zero]
  step i j := by
    rw [hx, hx, ← m.current_wt, ← m.next_wt]
    exact m.project_advance _ _ (hy.step i j)

theorem solve [CompleteSpace S] [CompleteSpace U] [CompleteSpace Z] [CompleteSpace T]
    {H : E → X → X × X} {l : T → C(K, E)} {z : T → X}
    (hl : ContDiff ℝ ∞ l) (hz : ContDiff ℝ ∞ z)
    {s : Set T} (hs : IsOpen s) (hv : ∀ t ∈ s, m.Valid H (l t) (z t)) :
    ∃ x : T → C(K, X), ∀ t ∈ s, ContDiffAt ℝ ∞ x t ∧ m.Result H (l t) (z t) (x t) := by
  have hq : m.q + 4 * m.δ < 1 := by unfold δ; est [m.lt]
  have hb : ContDiff ℝ ∞ (fun t => liftBoundary (z t)) :=
    (hz.fst.prodMk contDiff_const).prodMk (hz.snd.fst.prodMk contDiff_const)
  let w (t) := m.pack (z t).2.2
  have hw : ContDiff ℝ ∞ w := m.cd_pack.comp hz.snd.snd
  obtain ⟨y, hy⟩ := exists_sol (G := m.predictor H)
    (h := fun t => (w t).prodMk (l t)) (r := fun t => ‖z t‖ + 1)
    (by decide) (by est [m.pos, m.δpos]) hq hs (fun _ _ => ContDiffAt.cprodMk hw.contDiffAt hl.contDiffAt)
    (fun _ _ => hb.contDiffAt)
    (fun _ _ => hz.continuous.continuousAt.norm.add continuousAt_const)
    (fun _ _ => norm_boundary _) (fun t ht a => m.predictor_ok (hv t ht) a.1 a.2)
  let π (t : (Z × Weights) × Y) := project t.1.1 t.1.2 t.2
  have hπ : ContDiff ℝ ∞ π := contDiff_iff_contDiffAt.mpr fun _ =>
    cd_project contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd
  let u (t) := (w t).prodMk (y t)
  refine ⟨fun t => superpose K π (u t), fun t ht => ⟨?_, m.lower (hy t ht).2 ?_⟩⟩
  · exact (Superpose.contDiffAt (fun _ => hπ.contDiffAt)).comp (f := u) t
      (ContDiffAt.cprodMk hw.contDiffAt (hy t ht).1)
  · exact superpose_apply (u := u t) (fun _ => hπ.continuous.continuousAt)

/-! ### Edge uniqueness

For the difference of two edge solutions, we have an exponentially decaying
relative perturbation of the split step. The sup norm bound then self-improves
by a contraction factor `(1+q)/2`: for the center component we sum up the bounds
from infinity.
-/

section
omit [NormedSpace ℝ Z]

def Edge (i : ℕ) (x y : X) : Prop :=
  ‖y - m.split x‖ ≤ 2 * m.q ^ i * (m.δ * ‖x‖)

theorem edge_estimate {i : ℕ} {x y : X} {M : ℝ} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M)
    (he : m.Edge i x y) :
    ‖y.1‖ ≤ (1 + m.q) / 2 * M ∧ ‖x.2.1‖ ≤ (1 + m.q) / 2 * M ∧
      ‖y.2.2 - x.2.2‖ ≤ 2 * m.q ^ i * (m.δ * M) := by
  let e := y - m.split x
  have hp := pow_nonneg m.pos.le i
  have hd : ‖e‖ ≤ 2 * m.q ^ i * (m.δ * M) :=
    he.trans (by est -enrich [hp, m.δpos, hx])
  have hM := (norm_nonneg _).trans hx
  have hh : m.q * M + ‖e‖ ≤ (1 + m.q) / 2 * M := by
    have hb : m.q ^ i ≤ 1 := pow_le_one₀ m.pos.le m.lt.le
    unfold δ at hd
    est -enrich [hb, m.lt, hM, hd]
  refine ⟨?_, ?_, (norm_center e).trans hd⟩
  · have h := m.stable (mk_norm_le.mp hx).1 e.1
    rw [show m.Ls x.1 + e.1 = y.1 from add_sub_cancel ..] at h
    exact h.trans ((add_le_add_right (norm_fst_le e) _).trans hh)
  · have h := m.unstable (mk_norm_le.mp (mk_norm_le.mp hy).2).1 e.2.1
    rw [show y.2.1 - e.2.1 = m.Lu x.2.1 from sub_sub_cancel .., m.Lu.symm_apply_apply] at h
    exact h.trans ((add_le_add_right ((norm_fst_le _).trans (norm_snd_le e)) _).trans hh)

theorem edge_zero (d : ℕ → X) (ht : Tendsto d atTop (𝓝 0))
    (he : ((d 0).1 = 0 ∧ ∀ i, m.Edge i (d i) (d (i + 1))) ∨
          ((d 0).2.1 = 0 ∧ ∀ i, m.Edge i (d (i + 1)) (d i))) (n : ℕ) : d n = 0 := by
  let M := ⨆ i, ‖d i‖
  have h (i) : ‖d i‖ ≤ M := le_ciSup ht.norm.bddAbove_range i
  have hM := (norm_nonneg _).trans (h n)
  have h0 : 0 ≤ (1 + m.q) / 2 * M := by est [hM, m.pos]
  let z (i) := (d i).2.2
  have hb (i) : ‖(d i).1‖ ≤ (1 + m.q) / 2 * M ∧ ‖(d i).2.1‖ ≤ (1 + m.q) / 2 * M ∧
      ‖z i - z (i + 1)‖ ≤ 2 * m.q ^ i * (m.δ * M) := by
    rcases he with ⟨he0, he⟩ | ⟨he0, he⟩
    · rw [norm_sub_rev]
      have he' (i) := m.edge_estimate (h _) (h _) (he i)
      refine ⟨?_, (he' i).2⟩
      cases i with
      | zero => rwa [he0, norm_zero]
      | succ i => exact (he' i).1
    · have he' (i) := m.edge_estimate (h _) (h _) (he i)
      refine ⟨(he' i).1, ?_, (he' i).2.2⟩
      cases i with
      | zero => rwa [he0, norm_zero]
      | succ i => exact (he' i).2.1
  have hm : Monotone (fun i => ‖z i‖ - m.q ^ i * (M / 5)) := by
    refine monotone_nat_of_le_succ fun i => ?_
    rw [pow_succ]
    have he' := (hb i).2.2
    unfold δ at he'
    est [he']
  have hz : Tendsto z atTop (𝓝 0) := (continuous_snd.snd.tendsto _).comp ht
  have hh := hz.norm.sub ((tendsto_pow_atTop_nhds_zero_of_lt_one m.pos.le m.lt).mul_const (M / 5))
  rw [norm_zero, zero_mul, sub_zero] at hh
  have hi : M ≤ (1 + m.q) / 2 * M := by
    refine ciSup_le fun i => mk_norm_le.mpr ⟨(hb i).1, mk_norm_le.mpr ⟨(hb i).2.1, ?_⟩⟩
    refine (sub_nonpos.mp (hm.ge_of_tendsto hh i)).trans ?_
    est [hM, m.pos, show m.q ^ i ≤ 1 from pow_le_one₀ m.pos.le m.lt.le]
  exact norm_le_zero_iff.mp ((h n).trans (by est [hi, m.lt]))

end

variable {m} {H : E → (S × U × Z) → (S × U × Z) × S × U × Z}
  {l : C(K, E)} {z : S × U × Z} {x : C(K, S × U × Z)}

theorem edge_of_step (hv : m.Valid H l z)
    {i j : ℕ∞} (he : i + j = ⊤) {n : ℕ} (hw : ‖m.wt (i, j)‖ ≤ m.q ^ n) (a b : X) :
    m.Edge n (a - b) (m.step H l i j a - m.step H l i j b) := by
  have hs : m.split a - m.split b = m.split (a - b) :=
    Prod.ext (m.Ls.map_sub ..).symm (Prod.ext (m.Lu.map_sub ..).symm rfl)
  unfold Edge step
  rw [add_sub_add_comm, hs, combine_sub, add_sub_cancel_left]
  exact (norm_combine hw _).trans (mul_le_mul_of_nonneg_left
    (hv.lip i j a b (.inr he)) (mul_nonneg zero_le_two (pow_nonneg m.pos.le n)))

theorem fixed_zero {L : Z →L[ℝ] Z} (h : ‖L‖ < 1) {a : Z} (ha : L a = a) : a = 0 := by
  by_contra hn
  have hl := L.le_opNorm a
  rw [ha] at hl
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) h).not_ge hl

omit [NormedSpace ℝ E] in
theorem Result.corner (hx : m.Result H l z x) : x (⊤, ⊤) = (0, 0, z.2.2) := by
  have h := hx.step ⊤ ⊤
  rw [show (⊤ : ℕ∞) + 1 = ⊤ from rfl, Model.step, show m.wt (⊤, ⊤) = (0, 0) from rfl] at h
  dsimp only [combine] at h
  rw [zero_smul, zero_smul, add_zero, add_zero] at h
  simp only [split, Prod.ext_iff] at h
  refine Prod.ext (fixed_zero (m.hs.trans_lt m.lt) h.1) (Prod.ext
    (fixed_zero (m.hu.trans_lt m.lt) ?_) hx.center)
  exact (congrArg m.Lu.symm h.2.1.symm).trans (m.Lu.symm_apply_apply _)

theorem Result.left (hx : m.Result H l z x) (hv : m.Valid H l z) {y : ℕ → X}
    (hy : ∀ i : ℕ, m.step H l i ⊤ (y i) = y (i + 1)) (h0 : (y 0).1 = z.1)
    (ht : Tendsto y atTop (𝓝 (0, 0, z.2.2))) (n : ℕ) : x (n, ⊤) = y n := by
  have ht' := (x.continuous.tendsto (⊤, ⊤)).comp
    (ENat.tendsto_natCast_nhds_top.prodMk_nhds tendsto_const_nhds)
  rw [hx.corner] at ht'
  have ht'' := ht'.sub ht
  rw [sub_self] at ht''
  refine sub_eq_zero.mp (m.edge_zero (fun i => x (i, ⊤) - y i) ht'' (.inl ⟨?_, ?_⟩) n)
  · exact sub_eq_zero.mpr ((hx.fst ⊤).trans h0.symm)
  · intro i
    rw [Nat.cast_succ, ← hx.step, ← hy]
    have hp := pow_nonneg m.pos.le i
    exact edge_of_step hv (by simp) (mk_norm_le.mpr
      ⟨(norm_zero.trans_le hp), (Real.norm_of_nonneg hp).le⟩) _ _

theorem Result.right (hx : m.Result H l z x) (hv : m.Valid H l z) {y : ℕ → X}
    (hy : ∀ j : ℕ, m.step H l ⊤ j (y (j + 1)) = y j) (h0 : (y 0).2.1 = z.2.1)
    (ht : Tendsto y atTop (𝓝 (0, 0, z.2.2))) (n : ℕ) : x (⊤, n) = y n := by
  have ht' := (x.continuous.tendsto (⊤, ⊤)).comp
    (tendsto_const_nhds.prodMk_nhds ENat.tendsto_natCast_nhds_top)
  rw [hx.corner] at ht'
  have ht'' := ht'.sub ht
  rw [sub_self] at ht''
  refine sub_eq_zero.mp (m.edge_zero (fun j => x (⊤, j) - y j) ht'' (.inr ⟨?_, ?_⟩) n)
  · exact sub_eq_zero.mpr ((hx.snd ⊤).trans h0.symm)
  · intro j
    have hstep : m.step H l ⊤ j (x (⊤, j + 1)) = x (⊤, j) := hx.step ⊤ j
    rw [Nat.cast_succ, ← hstep, ← hy j]
    have hp := pow_nonneg m.pos.le j
    exact edge_of_step hv (by simp) (mk_norm_le.mpr
      ⟨(Real.norm_of_nonneg hp).le, (norm_zero.trans_le hp)⟩) _ _

end Model

/-! ### Applying the weighted solution -/

variable {P A B : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

local notation "D" => P × A × B × S × U × Z

variable {F : (P × A × B × S × U × Z) → S × U × Z} {Ω : Set (P × A × B × S × U × Z)}
    {Da : A →L[ℝ] A} {Db : B →L[ℝ] B} {V : Set P} {r : ℝ}
variable (m : Model S U) (u : Inputs F Ω Da Db V r m.q m.δ)

theorem valid {p : P} {a : A} {b : B} (hp : p ∈ V) (ha : ‖a‖ < r) (hb : ‖b‖ < r) (z : X) :
    m.Valid u.H (u.label (p, a, b, z)) z where
  cd i j x hx := (u.good p hp a b ha.le hb.le z i j x (.inl hx)).cd
  small i j := (u.good p hp a b ha.le hb.le z i j 0 (.inl (by rw [norm_zero]; est))).small
  lip i j x y h := lip
    (fun _ hx => u.good p hp a b ha.le hb.le z i j _ (h.imp_left (hx.trans ·)))
    (le_max_left ..) (le_max_right ..)

theorem realize (hs : ∀ p ∈ V, ∀ x, F (p, 0, 0, x) = m.split x)
    (R : ℝ) : ∃ N : ℕ, ∀ {p a b}, p ∈ V → ‖a‖ < r → ‖b‖ < r → ∀ z, ‖z‖ ≤ R →
      ∀ i j : ℕ∞, N ≤ i + j → ∀ x, ‖x‖ ≤ 3 * (‖z‖ + 1) ∨ i + j = ⊤ →
        let t := (p, decay Da (j + 1) a, decay Db i b, x)
        t ∈ Ω ∧ F t = m.step u.H (u.label (p, a, b, z)) i j x := by
  obtain ⟨N, hN⟩ := u.tail R
  refine ⟨N, fun {p a b} hp ha hb z hz i j hij x hx => ?_⟩
  rw [← hN i j hij p a b z hz x]
  have hg := u.good p hp a b ha.le hb.le z i j x hx
  refine ⟨hg.mem, hg.eqn.trans ?_⟩
  rw [u.label_p, u.label_w, hs p hp]
  rfl

include u in
theorem assemble [CompleteSpace P] [CompleteSpace A] [CompleteSpace B]
    [CompleteSpace S] [CompleteSpace U] [CompleteSpace Z]
    (hs : ∀ p ∈ V, ∀ x, F (p, 0, 0, x) = m.split x)
    (hr : 0 < r) {W : Set P} (hW : IsOpen W) (hV : W ⊆ V) :
    Nonempty (TwoCut F Ω Da Db W r) := by
  have ho : IsOpen {t : D | t.1 ∈ W ∧ ‖t.2.1‖ < r ∧ ‖t.2.2.1‖ < r} :=
    (hW.preimage continuous_fst).inter
      ((isOpen_lt continuous_snd.fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.snd.fst.norm continuous_const))
  obtain ⟨x, hx⟩ := m.solve u.cd contDiff_snd.snd.snd ho
    (fun t ht => valid m u (hV ht.1) ht.2.1 ht.2.2 t.2.2.2)
  have hh {p : P} {a : A} {b : B} (hp : p ∈ W) (ha : ‖a‖ < r) (hb : ‖b‖ < r) (z : X) :=
    (hx (p, a, b, z) ⟨hp, ha, hb⟩).2
  refine ⟨{
    sol := x
    open_V := hW
    r_pos := hr
    cd_sol := fun hp ha hb _ => (hx _ ⟨hp, ha, hb⟩).1
    init := fun hp ha hb z => (hh hp ha hb z).fst
    final := fun hp ha hb z => (hh hp ha hb z).snd
    corner := fun hp ha hb z => (hh hp ha hb z).corner
    bound := fun hp ha hb z => (hh hp ha hb z).bound
    steps := ?_
    left_unique := ?_
    right_unique := ?_
  }⟩
  · intro R
    obtain ⟨N, hN⟩ := realize m u hs R
    refine ⟨N, fun hp ha hb z hz i j hij => ?_⟩
    have hz' := hh hp ha hb z
    obtain ⟨ht, he⟩ := hN (hV hp) ha hb z hz i j hij _ (.inl (hz'.bound (i, j + 1)))
    exact ⟨ht, he.trans (hz'.step i j)⟩
  · intro p a b hp ha hb z y hy
    refine (hh hp ha hb z).left (valid m u (hV hp) ha hb z) (fun i => ?_)
    obtain ⟨N, hN⟩ := realize m u hs ‖z‖
    refine (hN (hV hp) ha hb z le_rfl i ⊤ (by simp) _ (.inr (by simp))).2.symm.trans ?_
    exact hy i
  · intro p a b hp ha hb z y hy
    refine (hh hp ha hb z).right (valid m u (hV hp) ha hb z) (fun j => ?_)
    obtain ⟨N, hN⟩ := realize m u hs ‖z‖
    refine (hN (hV hp) ha hb z le_rfl ⊤ j (by simp) _ (.inr (by simp))).2.symm.trans ?_
    rw [← Nat.cast_succ]
    exact hy j

theorem choose_rate {a b s t : ℝ} (ha : a < 1) (hb : b < 1) (hs : s < 1) (ht : t < 1) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ s ≤ q ∧ t ≤ q ∧ a < q ^ (2 : ℕ) ∧ b < q ^ (2 : ℕ) := by
  have he : ∀ᶠ q : ℝ in 𝓝 1, max a b < q ^ (2 : ℕ) :=
    (continuousAt_id.pow 2).eventually (lt_mem_nhds (by simpa using max_lt ha hb))
  apply Eventually.exists (f := 𝓝[<] 1)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one),
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (le_mem_nhds (max_lt hs ht)),
    he.filter_mono nhdsWithin_le_nhds] with q h0 h1 h2 h3
  exact ⟨h0, h1, (max_le_iff.mp h2).1, (max_le_iff.mp h2).2, max_lt_iff.mp h3⟩

end Cut

variable {P A B S U Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
  [FiniteDimensional ℝ S] [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z]

variable {F : (P × A × B × S × U × Z) → S × U × Z} {Ω : Set (P × A × B × S × U × Z)}
    {Da : A →L[ℝ] A} {Db : B →L[ℝ] B} {V : Set P} {r : ℝ}
variable {Ls : S →L[ℝ] S} {Lu : U ≃L[ℝ] U}

/-- The two-cut solution family exists after shrinking the parameter neighborhood
and input radius. See `TwoCut` for its guarantees. -/
public theorem CutData.twoCut (d : CutData F Ω Da Db Ls Lu V r)
    {s : Set P} (hs : IsCompact s) (hV : s ⊆ V) :
    ∃ W, s ⊆ W ∧ W ⊆ V ∧ ∃ r', r' < r ∧ Nonempty (TwoCut F Ω Da Db W r') := by
  obtain ⟨T, hT, hW, hTV⟩ := exists_compact_between hs d.open_V hV
  have h : Cut.StepHyp F Ω T r :=
    ⟨hT, d.isOpen, d.smooth, d.r_pos, fun p hp => d.axes p (hTV hp),
      fun p hp => d.affine p (hTV hp)⟩
  obtain ⟨q, h0, h1, hs', hu', ha, hb⟩ := Cut.choose_rate d.ha d.hb d.hs d.hu
  let m : Cut.Model S U := ⟨q, h0, h1, Ls, Lu, hs', hu'⟩
  obtain ⟨r', hr', hr, ⟨u⟩⟩ := Cut.inputs h m.δpos h0 h1 ha hb
  exact ⟨interior T, hW, fun _ hp => hTV (interior_subset hp), r', hr,
    Cut.assemble m u (fun p hp => d.split p (hTV hp)) hr' isOpen_interior interior_subset⟩

end OAI.MathematicalPhysics.NewtonianGravity.Corner
