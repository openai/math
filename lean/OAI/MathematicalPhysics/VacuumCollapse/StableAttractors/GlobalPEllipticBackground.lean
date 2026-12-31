module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPClosedExterior
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Killing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorConformal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK.PClosedCurve -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusEmb -- internal
import Mathlib.Analysis.Normed.Module.HahnBanach -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Elliptic.Yamabe -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Elliptic.Local -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ClosedPrep.GlobalPClosedCovariance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK.Q1HK -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorDensity -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fredholm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.Closed -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Closed background: divergence solver and constraint linearization

Final theorem `ClosedPrep.background`.

For the closed background construction ([V] P6.1).

First consider the vector operator (`send`), the momentum component with H
fixed: divergence on symmetric contravariant tensors.

* Local potential `zeta` gives a Laplace principal part.
* Density (`dense`): any functional annihilating the smooth range is locally
  represented by a Killing covector (`Ann.rep`), so vanishes by marker
  rigidity and continuation.
* Closed parametrix (`approximate`): flat torus solver localized with chips
  as before. Residual gains a level since we already have flat principal
  part. Finite-rank correction by density makes composition with divergence
  invertible, thus a bounded solver all high levels (`solver`).

Finally take the background with marker constructed earlier and split
the constraint linearization, using divergence solver and then conformal
variation for the remaining scalar error.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

-- begin internal

open Set MeasureTheory Filter
open scoped ContDiff Topology

section
namespace Global.Elliptic.Riem

open Function Atlas ClosedPrep HK
local notation "D" => X 3
local notation "I" => Fin 3
local notation "T" => Mat 3

variable {x : D} {U : Set D} {n : ℕ}

/-! ### Vector operator

The momentum component with fixed H is linear in K: divergence of the
contravariant tensor K (in coordinates here `flux`). For global sections
we define `send` through the momentum component to benefit from the
covariance already proved (`send_coord`).

The flat first-order potential `zeta` makes the divergence into a Laplacian:
twice symmetric gradient minus identity times divergence cancels the mixed
derivative terms.
-/

def col (j : I) : T →L[ℝ] D :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun v i => v i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def low : Arr3 3 →L[ℝ] T →L[ℝ] D :=
  let L := LinearMap.mk₂ ℝ
    (fun (G : Arr3 3) (v : T) i => ∑ j, ∑ a, (G i j a * v a j + G j j a * v i a))
    (by intros; ext; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring)
    (by intros; ext; simp [mul_assoc, ← mul_add, ← Finset.mul_sum])
    (by intros; ext; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring)
    (by intro s _ _; ext; simp [mul_left_comm _ s, ← mul_add, ← Finset.mul_sum])
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp L)

theorem low_apply (G v i) :
    low G v i = ∑ j, ∑ a, (G i j a * v a j + G j j a * v i a) := rfl

def flux (g v : D → T) (x : D) : D :=
  (∑ j, col j (pd j v x)) + low (christ g x) (v x)

theorem flux_phi {g H : D → T} (hg : CAt 1 g x) (hp : (g x).PosDef)
    (h : H =ᶠ[𝓝 x] encH ∘ g) (v : D → T) :
    (phi 0 (H, v) x).2 = flux g v x := by
  rw [phi_congr (v := (H, v)) (w := (encH ∘ g, v)) 0 h (.refl _ _)]
  simp only [phi, L, N, jet, comp_apply, Q_apply (posDef_encH hp).det_pos, rawQ, momQ,
    Prod.snd_add, add_zero, gamma_encode hp.det_pos hg, flux]
  congr 1

section
variable {g v w : D → T}

theorem flux_add (hv : CAt 1 v x) (hw : CAt 1 w x) :
    flux g (fun y => v y + w y) x = flux g v x + flux g w x := by
  simp only [flux, pd_add _ hv.diff1 hw.diff1, map_add, Finset.sum_add_distrib]
  abel

theorem flux_mul {a : D → ℝ} (ha : CAt 1 a x) (hv : CAt 1 v x) :
    flux g (fun y => a y • v y) x = a x • flux g v x + ∑ j, pd j a x • col j (v x) := by
  simp only [flux, pd_smul _ ha.diff1 hv.diff1, map_add, map_smul, Finset.sum_add_distrib,
    smul_add, Finset.smul_sum]
  abel

theorem flux_smul (hv : CAt 1 v x) (a : ℝ) :
    flux g (a • v) x = a • flux g v x := by
  simpa using! flux_mul (g := g) (CAt.const a) hv

theorem flux_congr (h : v =ᶠ[𝓝 x] w) : flux g v x = flux g w x := by
  simp only [flux, h.self_of_nhds, pd_congr _ h]

end

def potential : (I → D) →L[ℝ] T :=
  LinearMap.toContinuousLinearMap {
    toFun u i j := u i j + u j i - if i = j then ∑ k, u k k else 0
    map_add' _ _ := by
      ext i j
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      split <;> ring
    map_smul' _ _ := by
      ext i j
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
      split <;> ring }

theorem potential_apply (u i j) :
    potential u i j = u i j + u j i - if i = j then ∑ k, u k k else 0 := rfl

def zeta (p : D → D) (x : D) : T := potential (fun i => pd i p x)

theorem zeta_symm (p x) : (zeta p x).Symm := by
  intro i j
  simp only [zeta, potential_apply, eq_comm, add_comm]

theorem zeta_flux (g) {p} (hp : CAt 2 p x) :
    flux g (zeta p) x = lap p x + low (christ g x) (zeta p x) := by
  have h (i : I) : DifferentiableAt ℝ (pd i p) x := (hp.pd i (l := 1) le_rfl).diff1
  have d (j : I) : pd j (zeta p) x = potential (fun k => pd j (pd k p) x) := by
    refine (pd_clm j potential (differentiableAt_pi.mpr h)).trans ?_
    rw [pd_pi j h]
  unfold flux
  congr 1
  ext i
  simp only [Finset.sum_apply, d, lap]
  change ∑ j, potential (fun k => pd j (pd k p) x) i j = _
  simp only [potential_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [pd_comm _ i hp]
  abel

variable {M : Atlas 3} {c : Chart 3 M} (G : Riem M)
local notation "K" => M.contra2Bundle
local notation "V" => M.vecBundle

def bg : CData M := encode (G.g, G.g)

theorem pos_bg : Positive G.bg := fun p => posDef_encH (G.pos p)

theorem coord_bg (hc : c ∈ M.charts) (hx : x ∈ c.box) :
    M.density2Bundle.coord c G.bg.1 x = encH (c.metric G.g x) ∧
    (K).coord c G.bg.2 x = encK (c.metric G.g x) (c.metric G.g x) := by
  have hp : Positive (G.g, G.g) := G.pos
  exact ⟨hp.ecoord_encodeH G.closed.toClosed hc hx,
    hp.ecoord_encodeK G.closed.toClosed hc hx⟩

theorem reg_bg1 : M.density2Bundle.IsC ⊤ G.bg.1 := by
  intro c hc x hx
  refine CAt.congr (CAt.chain (smooth_encH (G.pdm hc hx).det_pos.ne') (G.smooth c hc x hx)) ?_
  filter_upwards [G.closed.box hc hx] with y hy using (G.coord_bg hc hy).1

/-- Sections allowed as K in the constraints (for a fixed positive H). -/
structure OK (v : M → T) : Prop where
  reg : (K).IsC 1 v
  sym : ∀ p, (v p).Symm

def send (v : M → T) (p : M) : D := (ePhi M 0 (G.bg.1, v) p).2

variable {v w : M → T}

theorem sound (h : OK v) : Sound M (G.bg.1, v) :=
  { symmH p := (G.pos_bg p).symm
    symmK := h.sym
    reg := fun c hc x hx =>
      ⟨(G.reg_bg1 c hc x hx).lower le_top, h.reg c hc x hx⟩
    pos := G.pos_bg }

theorem send_coord (hv : OK v) (hc : c ∈ M.charts) (hx : x ∈ c.box) :
    (V).coord c (G.send v) x = flux (c.metric G.g) ((K).coord c v) x := by
  refine (congrArg Prod.snd ((G.sound hv).coord G.closed.toClosed 0 hc hx)).trans ?_
  refine flux_phi ((G.smooth c hc x hx).lower le_top) (G.pdm hc hx) ?_ _
  filter_upwards [G.closed.box hc hx] with y hy using (G.coord_bg hc hy).1

theorem ok_zero : OK (0 : M → T) := ⟨(K).isC_zero 1, fun _ _ _ => rfl⟩

theorem OK.add (h : OK v) (k : OK w) : OK (v+w) :=
  ⟨h.reg.add k.reg, fun p => (h.sym p).add (k.sym p)⟩

theorem OK.smul (h : OK v) (a : ℝ) : OK (a • v) :=
  ⟨h.reg.smul a, fun p => (h.sym p).smul a⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : M.Bundle E}

theorem coord_ext (h : B.Good) {f g : M → E}
    (e : ∀ c ∈ M.charts, ∀ x ∈ c.box, B.coord c f x = B.coord c g x) : f = g := by
  funext p
  have hc := h.closed.chart p
  have hp := h.closed.dom p
  rw [← h.paste_coord hc f hp, ← h.paste_coord hc g hp,
    B.paste_of_mem hp, B.paste_of_mem hp, e _ hc _ (h.closed.maps hc hp)]

theorem send_add (h : OK v) (k : OK w) : G.send (v+w) = G.send v + G.send w := by
  apply coord_ext G.closed.vec
  intro c hc x hx
  rw [G.send_coord (h.add k) hc hx, (V).coord_add, Pi.add_apply,
    G.send_coord h hc hx, G.send_coord k hc hx, Bundle.coord_add]
  exact flux_add (h.reg c hc x hx) (k.reg c hc x hx)

theorem send_smul (h : OK v) (a : ℝ) : G.send (a • v) = a • G.send v := by
  apply coord_ext G.closed.vec
  intro c hc x hx
  rw [G.send_coord (h.smul a) hc hx, (V).coord_smul, Pi.smul_apply,
    G.send_coord h hc hx, Bundle.coord_smul]
  exact flux_smul (h.reg c hc x hx) a

theorem send_zero : G.send 0 = 0 := by simpa using G.send_smul ok_zero 0

theorem send_supp (h : OK v) : tsupport (G.send v) ⊆ tsupport v := by
  refine coord_ts (K) G.closed.vec ?_
  intro c hc x hx he
  rw [G.send_coord h hc hx, flux_congr
    (show _ =ᶠ[𝓝 x] fun _ => 0 from he)]
  simp [flux]

theorem paste_sym {m : D → T} (hs : ∀ x, (m x).Symm) (c : Chart 3 M) (p) :
    ((K).paste c m p).Symm := by
  by_cases hp : p ∈ c.dom
  · rw [Bundle.paste_of_mem _ hp, contra2_ijac]
    exact (hs _).pull _
  · rw [Bundle.paste_of_notMem _ hp]
    exact fun _ _ => rfl

theorem flux_supp (g m) : tsupport (flux g m) ⊆ tsupport m := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
  by_contra hz
  apply hx
  rw [flux_congr (show m =ᶠ[𝓝 x] fun _ => 0 from notMem_tsupport_iff_eventuallyEq.mp hz)]
  simp [flux]

theorem flux_smooth (hc : c ∈ M.charts) {m} (h : COn ⊤ m c.box) :
    COn ⊤ (flux (c.metric G.g) m) c.box := by
  intro x hx
  refine ContDiffAt.add ?_ (((G.christAt hc hx).clm low).clm_apply (h x hx))
  exact ContDiffAt.sum (fun j _ => ((h x hx).pd j le_top).clm _)

theorem send_smooth (hv : OK v) (h : (K).IsC ⊤ v) : (V).IsC ⊤ (G.send v) := by
  intro c hc x hx
  apply CAt.congr (G.flux_smooth hc (h c hc) x hx)
  filter_upwards [G.closed.box hc hx] with y hy using G.send_coord hv hc hy

/-! ### Formal adjoint

With integration against coordinate measure, solutions of the adjoint
equation for divergence are Killing covectors times the metric density.
We show this via compact tests (to apply once we have local regularity
of annihilators).
-/

theorem wzero (ho : IsOpen U) {f g : D → ℝ} (hf : ContinuousOn f U)
    (hg : ContinuousOn g U)
    (h : ∀ φ, WTest U φ → (∫ x, φ x • f x) = ∫ x, φ x • g x) : EqOn f g U := by
  have a := ae_eq_of_wtest
    (by rw [ho.interior_eq]; exact hf.locallyIntegrableOn ho.measurableSet)
    (by rw [ho.interior_eq]; exact hg.locallyIntegrableOn ho.measurableSet) h
  rw [volIn, ho.interior_eq] at a
  exact Measure.eqOn_open_of_ae_eq a ho hf hg

theorem first (ho : IsOpen U) (f : I → D → ℝ) (g : D → ℝ) (hf : ∀ i, COn 1 (f i) U)
    (hg : ContinuousOn g U)
    (h : ∀ φ, WTest U φ → (∫ x, (∑ i, pd i φ x • f i x) + φ x • g x) = 0) :
    EqOn (fun x => ∑ i, pd i (f i) x) g U := by
  have hd (i) := (hf i).pd i (l := 0) (by decide)
  refine wzero ho (continuousOn_finsetSum _ (fun i _ => (hd i).continuousOn)) hg ?_
  intro φ t
  have loc {u : D → ℝ} (h : ContinuousOn u U) : LocallyIntegrableOn u (interior U) := by
    rw [ho.interior_eq]
    exact h.locallyIntegrableOn ho.measurableSet
  have hf' (i) := loc (hf i).continuousOn
  have hd' (i) := loc (hd i).continuousOn
  have ib (i) := t.ibp (hf' i) (hd' i) fun x hx => (hf i x (interior_subset hx)).diff1

  specialize h φ t
  have hi (i) := (t.pder i).integrable (hf' i)
  rw [integral_add (integrable_finsetSum _ (fun i _ => hi i)) (t.integrable (loc hg)),
    integral_finsetSum _ (fun i _ => hi i)] at h
  simp_rw [Finset.smul_sum]
  rw [integral_finsetSum _ (fun i _ => t.integrable (hd' i))]
  simp only [ib, Finset.sum_neg_distrib]
  exact neg_eq_of_add_eq_zero_right h

def e (i : I) : D := Pi.single i 1

def unit (i j : I) : T := fun a b => if b = j then e i a else 0

theorem low_unit (Γ : Arr3 3) (i j : I) :
    low Γ (unit i j) = (fun k => Γ k j i) + (∑ a, Γ a a j) • e i := by
  ext k
  simp [low_apply, unit, e, Pi.single_apply, Finset.sum_add_distrib]

theorem col_unit (i j k : I) : col k (unit i j) = if k = j then e i else 0 := by
  ext a
  change (if k = j then _ else _) = _
  split <;> rfl

theorem expand (q : D →L[ℝ] ℝ) (v) : q v = ∑ i, v i * q (e i) := by
  have h : v = ∑ i, v i • e i := (Axes.expansion v).symm
  conv_lhs => rw [h]
  simp

/-- Evaluate the pointwise adjoint on symmetric matrix units.
Separate algebraically, before dealing with density. -/
theorem entries (Γ : Arr3 3) (q : D →L[ℝ] ℝ)
    (d : I → (D →L[ℝ] ℝ))
    (rel : ∀ m : T, m.Symm → ∑ k, d k (col k m) = q (low Γ m)) (i j : I) :
    d j (e i) + d i (e j) =
      (q (fun k => Γ k j i) + (∑ a, Γ a a j) * q (e i)) +
      (q (fun k => Γ k i j) + (∑ a, Γ a a i) * q (e j)) := by
  have tp (i j a b : I) : unit i j a b = unit j i b a := by
    simp only [unit, e, Pi.single_apply]
    split_ifs <;> rfl
  have sy : (unit i j + unit j i).Symm := by
    intro a b
    simp only [Pi.add_apply, tp _ _ a b, add_comm]
  have ce (i j k) : d k (col k (unit i j)) = if k = j then d k (e i) else 0 := by
    rw [col_unit]; split <;> simp
  simpa only [map_add, ce, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, low_unit, map_smul, smul_eq_mul] using rel _ sy

theorem killing (ho : IsOpen U) (g : D → T)
    (hg : ∀ x ∈ U, MetricAt ⊤ g x)
    (q : D → (D →L[ℝ] ℝ)) (hq : COn 6 q U)
    (h : ∀ (m : T), m.Symm → ∀ φ, WTest U φ →
      (∫ x, q x (flux g (fun y => φ y • m) x)) = 0) :
    ∃ Y : D → D, COn 4 Y U ∧ (∀ x ∈ U, Y x = 0 ↔ q x = 0) ∧
      ∀ x ∈ U, ∀ i j, pd i Y x j + pd j Y x i = 2 * ∑ k, christ g x k i j * Y x k := by
  let ρ := fun y => (g y).dens
  let Y : D → D := fun y i => q y (e i) / ρ y
  have dn (x) (hx : x ∈ U) : ρ x ≠ 0 := (Mat.dens_pos (hg x hx).det).ne'
  have dd : COn ⊤ ρ U := fun x hx => (hg x hx).reg.dens (hg x hx).det
  have hy : COn 4 Y U := fun x hx => CAt.pi_iff.mpr fun i =>
    (((hq x hx).lower (by decide)).clm_apply contDiffAt_const).div
      ((dd x hx).lower le_top) (dn x hx)
  have ee (x) (hx : x ∈ U) (i) : q x (e i) = ρ x * Y x i :=
    (mul_div_cancel₀ _ (dn x hx)).symm
  refine ⟨Y, hy, ?_, ?_⟩
  · intro x hx
    constructor <;> intro hz
    · ext u
      rw [expand]
      simp [ee x hx, hz]
    · ext; simp [Y, hz]
  intro x hx i j
  have hg1 := (hg x hx).lower (l := 1) le_top
  have der (k) (v) : pd k (fun y => q y v) x = pd k q x v := by
    simp [pd_eval k ((hq x hx).diff (by decide)) (differentiableAt_const v)]
  -- Adjoint equation pointwise, still in terms of q itself.
  have rel (m) (hs : Mat.Symm m) :
      ∑ k, pd k q x (col k m) = q x (low (christ g x) m) := by
    simp_rw [← der]
    refine first ho _ (fun y => q y (low (christ g y) m)) ?_ ?_ ?_ hx
    · exact fun k y hy => ((hq y hy).lower (by decide)).clm_apply contDiffAt_const
    · apply hq.continuousOn.clm_apply
      refine (COn.continuousOn (k := 1) fun y hy => ?_)
      exact ((christ_reg ((hg y hy).reg.lower le_top) (hg y hy).det).clm low).clm_apply
        contDiffAt_const
    · intro φ ht
      rw [← h m hs φ ht]
      apply integral_congr_ae
      filter_upwards with y
      rw [flux_mul (ht.smooth.contDiffAt.of_le (by decide)) (CAt.const m)]
      rw [add_comm]
      simp only [flux, pd_const, map_zero, Finset.sum_const_zero, zero_add,
        map_add, map_smul, map_sum, smul_eq_mul]
  have eqn := entries _ _ _ rel i j
  -- Rewriting in terms of Y, the Christoffel trace (from differentiating
  -- the density) exactly cancels the same term from the divergence.
  have dp (i j) : pd i q x (e j) =
      ρ x * (∑ a, christ g x a a i) * Y x j + ρ x * pd i Y x j := by
    have yd := (hy x hx).diff (by decide)
    have he : (fun y => q y (e j)) =ᶠ[𝓝 x] fun y => ρ y * Y y j := by
      filter_upwards [ho.mem_nhds hx] with y hy using ee y hy j
    have dr : pd i ρ x = ρ x * (∑ a, christ g x a a i) := by
      unfold ρ
      rw [pd_dens_christ hg1]
      simp_rw [christ_symm hg1 _ i]
    rw [← der, pd_congr i he, pd_mul i ((dd x hx).diff le_top) (differentiableAt_pi.mp yd j),
      dr, pd_apply i yd]
  have qe : q x (fun k => christ g x k i j) = ρ x * ∑ k, christ g x k i j * Y x k := by
    rw [expand]
    simp_rw [ee x hx, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  simp only [dp, christ_symm hg1 _ j i, qe, ee x hx] at eqn
  apply mul_left_cancel₀ (dn x hx)
  linear_combination eqn

/-! ### No annihilator

Applied in a chart to local `zeta`-potentials, any annihilator of
`send` must be given on a smaller chart by a C⁶ density
(`lap_adjoint`). Testing arbitrary tensors in this smaller chart,
we deduce the density encodes a Killing field.

Near the marker, no such field exists, so the point is quiet: the
annihilator vanishes as a germ of distributions there.
This quiet propagates across any such smaller chart (if connected)
by continuation for Killing fields, and thus globally.

In particular we don't have to convert these densities across
coordinate changes.
-/

theorem zeta_supp (p) : tsupport (zeta p) ⊆ tsupport p := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
  by_contra h
  apply hx
  have hz : (fun i => pd i p x) = 0 :=
    funext fun i => image_eq_zero_of_notMem_tsupport
      (fun hi => h (tsupport_fderiv_apply_subset ℝ _ hi))
  rw [zeta, hz, map_zero]

open Gauge

def Bounded (l : (M → D) →ₗ[ℝ] ℝ) : Prop :=
  ∀ {f : ℋ (M → D)} {r}, BDom M.vecBundle 10 f r → ordinary.Dom (l f) r

structure Ann (l : (M → D) →ₗ[ℝ] ℝ) : Prop where
  bound : Bounded l
  zero (v : M → T) : OK v → (K).IsC ⊤ v → l (G.send v) = 0

namespace Ann
variable {G} {l : (M → D) →ₗ[ℝ] ℝ} (h : G.Ann l)
include h

theorem local_zero (hc : c ∈ M.charts) {F : Set D} (hf : IsCompact F) (hs : F ⊆ c.box)
    (m : D → T) (hm : COn ⊤ m c.box) (hy : ∀ x, (m x).Symm) (hz : tsupport m ⊆ F) :
    l ((V).paste c (flux (c.metric G.g) m)) = 0 := by
  have k := G.closed.contra2
  have vr := G.closed.vec
  have hms := (subset_tsupport _).trans hz
  have hp := k.isC_paste hc hf hs hms hm
  have ok : OK ((K).paste c m) := ⟨hp.of_le le_top, paste_sym hy c⟩
  convert h.zero _ ok hp using 2
  funext p
  by_cases hd : p ∈ c.dom
  · rw [← vr.paste_coord hc (G.send _) hd, Bundle.paste_of_mem _ hd, Bundle.paste_of_mem _ hd]
    have hx := G.closed.maps hc hd
    rw [G.send_coord ok hc hx]
    rw [flux_congr ((k.coord_paste hc m).eventuallyEq_of_mem (G.closed.box hc hx))]
  · rw [Bundle.paste_of_notMem _ hd]
    symm
    by_contra ne
    obtain ⟨x, hx, rfl⟩ := k.tsupport_paste hc hf hs hms (G.send_supp ok (subset_tsupport _ ne))
    exact hd (G.closed.into hc (hs hx))

theorem rep (hc : c ∈ M.charts) (hu : IsOpen U)
    (hb : Bornology.IsBounded U) (hs : closure U ⊆ c.box) :
    ∃ q : D → (D →L[ℝ] ℝ), COn 6 q U ∧
      (∀ f, COn ⊤ f c.box → tsupport f ⊆ U →
        l ((V).paste c f) = ∫ x, q x (f x)) ∧
      ∃ Y : D → D, COn 4 Y U ∧ (∀ x ∈ U, Y x = 0 ↔ q x = 0) ∧
        ∀ x ∈ U, ∀ i j, pd i Y x j + pd j Y x i =
          2 * ∑ k, christ (c.metric G.g) x k i j * Y x k := by
  let A (x) := (low (christ (c.metric G.g) x)).comp
    (potential.comp (ContinuousLinearMap.fst ℝ _ D))
  have ha x (hx : x ∈ c.box) : HAt 10 A x := by
    have : CAt ⊤ A x := ((G.christAt hc hx).clm low).clm_comp contDiffAt_const
    exact (this.lower le_top).hAt
  let z := l.comp ((V).pasteLinear c)

  -- The two hypotheses on the local annihilator.
  have norm F (hf : IsCompact F) (hs : F ⊆ c.box) {f : ℋ (D → D)} {r}
      (hf' : HDom 10 f univ r) (ht : Ev (tsupport f ⊆ F)) : ordinary.Dom (z f) r := by
    obtain ⟨b, -, paste⟩ := G.closed.vec.paste_bound 10 hc hf hs
    apply h.bound (f := (V).paste c f)
    apply (hf'.hMono (Ev.const_iff.mpr (subset_univ c.box))).map_const (C := b)
    evt [ht]
    intro hf
    obtain ⟨hp, h⟩ := paste f hf ((subset_tsupport _).trans ht)
    exact ⟨hp, h⟩

  have annihilate p (hp : ContDiff ℝ ∞ p) (hk : HasCompactSupport p) (ht : tsupport p ⊆ c.box) :
      z (fun x => lap p x + A x ((fun i => pd i p x), p x)) = 0 := by
    have eq : (fun x => lap p x + A x ((fun i => pd i p x), p x)) =
        flux (c.metric G.g) (zeta p) := funext fun _ =>
      (zeta_flux _ (hp.contDiffAt.of_le (by decide))).symm
    rw [eq]
    refine h.local_zero hc hk ht (zeta p) ?_ (zeta_symm p) (zeta_supp _)
    exact fun _ _ => (CAt.pi_iff.mpr fun i =>
      CAt.pd hp.contDiffAt i le_top).clm potential

  obtain ⟨q, hq, qr⟩ := lap_adjoint le_rfl (G.closed.isOpen _ hc)
    isClosed_closure hs ha norm annihilate
  have eq f (hf : COn ⊤ f c.box) (ht : tsupport f ⊆ U) :
      l ((V).paste c f) = ∫ x, q x (f x) :=
    qr f (fun x hx => ((hf x hx).lower le_top).hAt)
      (supp_compact hb ht) (ht.trans subset_closure)

  -- With representation now established, we deduce the Killing property.
  have hq : COn 6 q U := fun x _ => hq x trivial
  refine ⟨q, hq, eq, killing hu _ (fun _ hx => G.met hc (hs (subset_closure hx))) q hq ?_⟩
  intro m hm φ t
  let v x := φ x • m
  have hv : COn ⊤ v c.box := fun _ _ => t.smooth.contDiffAt.smul contDiffAt_const
  have ht : tsupport v ⊆ U := t.support_smul _
  rw [← eq _ (G.flux_smooth hc hv) ((flux_supp _ _).trans ht)]
  exact h.local_zero hc hb.isCompact_closure hs v hv (fun _ => hm.smul _) (ht.trans subset_closure)

omit h

/-- Vanishing near a point. -/
def Quiet (l : (M → D) →ₗ[ℝ] ℝ) (p : M) : Prop :=
  ∃ N, IsOpen N ∧ p ∈ N ∧ ∀ f, M.vecBundle.IsC ⊤ f → support f ⊆ N → l f = 0

section
variable (hm : M.Closed) (hc : c ∈ M.charts) (ho : IsOpen U) (hs : U ⊆ c.box)
    {q : D → (D →L[ℝ] ℝ)}
    (qr : ∀ f, COn ⊤ f c.box → tsupport f ⊆ U →
      l (M.vecBundle.paste c f) = ∫ x, q x (f x))
include hm hc ho hs qr

theorem qzero (hx : x ∈ U) (hz : Quiet l (c.pt x)) (hq : COn 6 q U) :
    q =ᶠ[𝓝 x] fun _ => 0 := by
  obtain ⟨N, hn, hnx, hl⟩ := hz
  obtain ⟨S, hsu, os, hx⟩ := mem_nhds_iff.mp
    (inter_mem (ho.mem_nhds hx) ((hm.nhds_pt hc (hs hx)).preimage_mem_nhds (hn.mem_nhds hnx)))
  filter_upwards [os.mem_nhds hx] with y hy
  ext v
  refine wzero os ((hq.continuousOn.clm_apply (continuousOn_const (c := v))).mono
    (fun _ h => (hsu h).1)) (continuousOn_const (c := 0)) ?_ hy
  intro φ t
  let f y := φ y • v
  have hf : COn ⊤ f c.box := fun _ _ => t.smooth.contDiffAt.smul contDiffAt_const
  have ht := t.supp.trans (interior_subset.trans hsu)
  have hu : tsupport φ ⊆ U := fun _ h => (ht h).1
  have tf : tsupport f ⊆ tsupport φ := tsupport_smul_subset_left _ _
  have hff := (subset_tsupport _).trans tf
  have hr := hm.vec.isC_paste hc t.compact (hu.trans hs) hff hf
  have hsupp := hm.vec.tsupport_paste hc t.compact (hu.trans hs) hff
  have eq := hl ((V).paste c f) hr ((subset_tsupport _).trans (hsupp.trans (image_subset_iff.mpr
    (fun _ h => (ht h).2))))
  rw [qr f hf (tf.trans hu)] at eq
  simpa [f] using eq

theorem quiet (hz : ∀ y ∈ U, q y = 0)
    (hx : x ∈ U) : Quiet l (c.pt x) := by
  -- Test in a smaller neighborhood, using a cutoff equal one there.
  obtain ⟨χ, hχ, he⟩ :=
    WTest.exists_cutoff_open isCompact_singleton ho (singleton_subset_iff.mpr hx)
  have hp := hm.into hc (hs hx)
  have ht := (hm.nhds_coord hc hp).tendsto
  rw [hm.right hc (hs hx)] at ht
  obtain ⟨N, hN, o, hn⟩ := mem_nhds_iff.mp (inter_mem ((hm.dom_open hc).mem_nhds hp)
    (ht.eventually (he _ rfl)))
  refine ⟨N, o, hn, fun f hf hff => ?_⟩
  let g := χ • (V).coord c f
  have hg : COn ⊤ g c.box := fun y hy => hχ.smooth.contDiffAt.smul (hf c hc y hy)
  have hu : tsupport g ⊆ U := hχ.support_smul _
  have eq : (V).paste c g = f := by
    funext p
    by_cases hd : p ∈ c.dom
    · rw [Bundle.paste_of_mem _ hd]
      change (V).ijac c p (χ (c.coord p) • (V).coord c f (c.coord p)) = _
      rw [map_smul, hm.vec.ijac_coord hc hd]
      by_cases hfp : f p = 0
      · simp [hfp]
      · rw [show χ (c.coord p) = 1 from (hN (hff hfp)).2, one_smul]
    · rw [Bundle.paste_of_notMem _ hd]
      exact (not_ne_iff.mp fun ne => hd (hN (hff ne)).1).symm
  rw [← eq, qr _ hg hu]
  have : (fun x => q x (g x)) = fun _ => 0 := by
    funext y
    by_cases hgy : g y = 0
    · rw [hgy, map_zero]
    · simp [hz y (hu (subset_tsupport _ hgy))]
  rw [this, integral_zero]

end

include h
open _root_.Metric

/-- A point becomes quiet if quiet points are near, or if it's a rigidity marker. -/
theorem enter (hc : c ∈ M.charts) (hx : x ∈ c.box)
    (he : c.pt x ∈ closure {p | Quiet l p} ∨
      (∀ Y : D → D, CAt 4 Y x →
        (∀ᶠ y in 𝓝 x, ∀ i j, pd i Y y j + pd j Y y i =
          2 * ∑ k, christ (c.metric G.g) y k i j * Y y k) →
        Y x = 0 ∧ ∀ i, pd i Y x = 0)) :
    Quiet l (c.pt x) := by
  have hm := G.closed.toClosed
  obtain ⟨r, rp, hr⟩ := nhds_basis_closedBall.mem_iff.mp (hm.box hc hx)
  let U := ball x r
  have hu : IsOpen U := isOpen_ball
  have hs := closure_ball_subset_closedBall.trans hr
  have sub : U ⊆ c.box := subset_closure.trans hs
  have hx' : x ∈ U := mem_ball_self rp
  obtain ⟨q, hq, qr, Y, hy, iffz, hk⟩ := h.rep hc hu isBounded_ball hs
  obtain ⟨z, hz, h0, h1⟩ : ∃ z ∈ U, Y z = 0 ∧ ∀ i, pd i Y z = 0 := by
    rcases he with hc' | h
    · have hp := hm.into hc hx
      have ht := (hm.nhds_coord hc hp).tendsto
      rw [hm.right hc hx] at ht
      obtain ⟨p, hp', hd, hx⟩ := ((mem_closure_iff_frequently.mp hc').and_eventually
        (inter_mem ((hm.dom_open hc).mem_nhds hp) (ht (hu.mem_nhds hx')))).exists
      have hx'' : c.coord p ∈ U := hx
      have eq := qzero hm hc hu sub qr hx'' (by rw [hm.left hc hd]; exact hp') hq
      have eq' : Y =ᶠ[𝓝 (c.coord p)] fun _ => 0 := by
        filter_upwards [hu.mem_nhds hx'', eq] with y hy h using (iffz y hy).mpr h
      exact ⟨_, hx'', eq'.self_of_nhds, fun i => (pd_congr i eq').trans (pd_const _ _)⟩
    · exact ⟨x, hx', h Y (hy x hx') (by
        filter_upwards [hu.mem_nhds hx'] with y hy using hk y hy)⟩
  refine quiet hm hc hu sub qr (fun y hyu => (iffz y hyu).mp ?_) hx'
  exact Killing.zero hu (convex_ball _ _).isPreconnected (fun w hw => (hy w hw).lower (by decide))
    (fun w hw => (G.christAt hc (sub hw)).lower le_top) hk hz h0 h1 y hyu

theorem all_quiet (hg : G.Marked) (p : M) : Quiet l p := by
  have hm := G.closed
  let : PreconnectedSpace M := ⟨hm.pts ▸ hm.connected.isPreconnected⟩
  have ho : IsOpen {p | Quiet l p} := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro p ⟨N, o, hp, hn⟩
    exact mem_of_superset (o.mem_nhds hp) fun q hq => ⟨N, o, hq, hn⟩
  have hc : IsClosed {p | Quiet l p} := by
    refine isClosed_of_closure_subset (fun p hp => ?_)
    have cc := hm.chart p
    have hd := hm.dom p
    have eq := hm.left cc hd
    rw [← eq]
    exact h.enter cc (hm.maps cc hd) (.inl (by rw [eq]; exact hp))
  obtain ⟨c, hc', hx, f, hf, hp, he⟩ := hg
  refine eq_univ_iff_forall.mp (IsClopen.eq_univ ⟨hc, ho⟩ ?_) p
  exact ⟨_, h.enter hc' hx (.inr fun _ =>
    mark_rigid (hf.lower le_top) hp he ((G.met hc' hx).inv.reg.lower le_top))⟩

theorem vanish (hg : G.Marked) {f} (hf : (V).IsC ⊤ f) : l f = 0 := by
  choose N o hx hl using h.all_quiet hg
  have hm := G.closed
  obtain ⟨s, _, hs⟩ := hm.compact.elim_nhds_subcover N (fun p _ => (o p).mem_nhds (hx p))
  obtain ⟨χ, hc, h1⟩ := hm.partition s (fun p _ => o p)
    (fun p => by simpa using hs (hm.mem p))
  let z p := fun y => χ p y • f y
  have eq : f = ∑ p ∈ s, z p := by
    funext y
    simp [z, Finset.sum_apply, ← Finset.sum_smul, h1]
  rw [eq, map_sum]
  refine Finset.sum_eq_zero fun p hp => hl p _ ?_ ?_
  · intro c ha x hx
    unfold z
    rw [Bundle.coord_mul]
    exact ((hc p hp).1 c ha x hx).smul (hf c ha x hx)
  · exact (subset_tsupport _).trans ((tsupport_smul_subset_left _ _).trans (hc p hp).2.1)

end Ann

abbrev XS (M : Atlas 3) (n : ℕ) := M.vecBundle.raw n
abbrev KS (M : Atlas 3) (n : ℕ) := M.contra2Bundle.raw n

structure Column (M : Atlas 3) where
  v : M → Mat 3
  ok : OK v
  smooth : M.contra2Bundle.IsC ⊤ v

def emit (c : Column M) : (XS M 10).El :=
  ⟨G.send c.v, (G.send_smooth c.ok c.smooth).isH_all _⟩

theorem extend (q : (XS M 10).El →L[ℝ] ℝ) :
    ∃ l : (M → D) →ₗ[ℝ] ℝ, (∀ x : (XS M 10).El, l x.val = q x) ∧ Bounded l := by
  obtain ⟨r, hr⟩ := (XS M 10).valLinear.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (XS M 10).injective)
  let l := q.toLinearMap.comp r
  have eq (x : (XS M 10).El) : l x.val = q x := congrArg q (DFunLike.congr_fun hr x)
  refine ⟨l, eq, fun {f b} hf => ?_⟩
  refine Dom.trans (Dom.of_const (C := ‖q‖) ?_) hf.dom
  evt [hf.has] with hf
  rw [abs_of_nonneg ((XS M 10).nonneg hf)]
  let x : (XS M 10).El := ⟨f, hf⟩
  change ‖l x.val‖ ≤ ‖q‖ * ‖x‖
  rw [eq]
  exact q.le_opNorm x

/-- Density with smooth columns. -/
theorem dense (hg : G.Marked) (P : Submodule ℝ (XS M 10).El)
    (hp : ∀ c, G.emit c ∈ P) : Dense (P : Set (XS M 10).El) := by
  intro y
  let N := P.topologicalClosure
  have : IsClosed (N : Set (XS M 10).El) := isClosed_closure
  obtain ⟨g, _, he⟩ := exists_dual_vector'' ℝ (N.mkQL y)
  let L := g.comp N.mkQL
  obtain ⟨l, eq, hl⟩ := extend L
  have h : G.Ann l := by
    refine ⟨hl, fun v hv hs => ?_⟩
    let z := G.emit ⟨v, hv, hs⟩
    have hz : N.mkQL z = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (P.le_topologicalClosure (hp _))
    change l z.val = 0
    rw [eq]
    change g (N.mkQL z) = 0
    rw [hz, map_zero]
  have hy : L y = 0 := by
    refine (isClosed_eq L.continuous continuous_const).closure_subset ?_
    exact closure_mono (fun x hx => (eq x).symm.trans (h.vanish hg hx)) (G.closed.vec.dense 10 y)
  exact (Submodule.Quotient.mk_eq_zero N).mp (norm_eq_zero.mp (he.symm.trans hy))

/-! ### Parametrix

`pot` inverts Δ−1 on the torus at all high levels. Localize and
return via `zeta`: principal terms cancel on each chip and residual
is regularizing. Adding gives the global parametrix.
-/

open Torus

def pot := invFunOn (fun p : D → D => -sh 1 p) {p | Has (2+2) p}

theorem pot_lin {s : ℝ} (hs : 2 ≤ s) :
    Lin (tRaw s) (tRaw (s+2)) pot ∧ ∀ f, Has s f → -sh 1 (pot f) = f := by
  have L := sh_lin (E := D) hs 1
  have L' : Lin (tRaw (s+2)) (tRaw s) (fun p : D → D => -sh 1 p) :=
    { sub h k := by rw [L.sub h k]; abel
      bd h := (L.bd h).neg }
  have := tComplete (E := D) hs
  have := tComplete (E := D) (by linarith : 2 ≤ s+2)
  have := tSep (E := D) (s := s)
  have := tSep (E := D) (s := s+2)
  refine L'.inverse ?_ (fun _ h => Has.lower h (by linarith)) ?_
  · intro u hu v hv e
    change Has _ _ at hu hv
    have hz : Bd 2 (sh 1 (u-v)) 0 := by
      rw [(sh_lin le_rfl _).sub hu hv, neg_inj.mp e, sub_self]
      exact bd_zero _
    exact sub_eq_zero.mp (Bd.eq_zero (sh_gain le_rfl (hu.sub hv).per
      (torC le_rfl (hu.sub hv)) hz).1)
  · intro _ f
    obtain ⟨p, hp, h⟩ := sh_exists le_rfl (by linarith) (Has.neg f.has)
    exact ⟨⟨p, hp⟩, (tRaw s).injective (neg_eq_iff_eq_neg.mpr h)⟩

/-- P corrects F up to a regularizing residual. -/
structure Approx (n : ℕ) (F : (M → D) → (M → D)) (P : (M → D) → (M → T)) : Prop where
  lin : Lin (XS M n) (KS M (n+1)) P
  ok {f} : (XS M n).Has f → OK (P f)
  gain {f : ℋ (M → D)} {r : ℋ ℝ} : RDom (XS M n) f r →
    RDom (XS M (n+1)) (G.send (P f) - F f) r

namespace Approx
variable {G} {F H : (M → D) → (M → D)} {P Q : (M → D) → (M → T)}

theorem zero : G.Approx n (fun _ => 0) (fun _ => 0) where
  lin := ⟨by simp, fun _ => RDom.zero⟩
  ok _ := ok_zero
  gain _ := by simp only [G.send_zero, sub_zero]; exact RDom.zero

theorem add (a : G.Approx n F P) (b : G.Approx n H Q) :
    G.Approx n (fun f => F f + H f) (fun f => P f + Q f) where
  lin := {
    sub h k := by rw [a.lin.sub h k, b.lin.sub h k]; abel
    bd h := (a.lin.bd h).add (b.lin.bd h)
  }
  ok h := (a.ok h).add (b.ok h)
  gain h := by
    apply ((a.gain h).add (b.gain h)).congr
    evt [h.has] with k
    rw [G.send_add (a.ok k) (b.ok k)]
    abel

theorem sum {ι : Type} {F : ι → (M → D) → (M → D)} {P : ι → (M → D) → (M → T)}
    (h : ∀ i, G.Approx n (F i) (P i)) (s : Finset ι) :
    G.Approx n (fun f => ∑ i ∈ s, F i f) (fun f => ∑ i ∈ s, P i f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (G := G) (n := n))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h i) ih

end Approx

theorem zeta_dom (hn : 2 ≤ n) {p : ℋ (D → D)} {r : ℋ ℝ}
    (hp : LDom (n+1) p x r) : LDom n (zeta p) x r :=
  (LDom.pi (fun i => l_pd hn hp i)).clm potential

include G in
theorem ext_zeta (a : Chip M) (hn : 2 ≤ n) :
    Lin (tRaw ((n:ℝ)+2)) (KS M (n+1)) (fun p => a.extd (K) (zeta p)) := by
  have hnr : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  constructor
  · intro p q hp hq
    rw [← a.extd_sub]
    congr 1
    funext y
    unfold zeta
    rw [Pi.sub_apply, ← map_sub]
    exact congrArg potential (funext fun i => pd_sub i
      ((torC hnr hp).differentiable (by decide) _)
      ((torC hnr hq).differentiable (by decide) _))
  · intro p r hp
    have hp' : TDom (↑(n+2 : ℕ)) p r := by push_cast; exact hp
    exact a.extd_dom G.closed.contra2 (by omega)
      (fun _ _ => zeta_dom (by omega) (torRead hp' _))

theorem chip_approx {a : Chip M} (b : a.Larger) (hn : 2 ≤ n) :
    G.Approx n (fun f => a.ψ • f)
      (fun f => a.extd (K) (zeta (pot (b.source (V) f)))) := by
  let base := pot ∘ b.source (V)
  let P f := a.extd (K) (zeta (base f))
  have hnr : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have ls := b.source_lin G.closed.vec n
  have lp := (pot_lin hnr).1.comp ls
  have L : Lin (XS M n) (KS M (n+1)) P := (G.ext_zeta a hn).comp lp
  have ok {f} (hf : (XS M n).Has f) : OK (P f) := by
    have h' : (K).IsH (n+1) (P f) := L.has hf
    exact ⟨h'.isC (m := 1) (by omega),
      fun p => (paste_sym (zeta_symm _) a.c p).smul _⟩
  refine ⟨L, ok, ?_⟩
  intro f r hf
  change RDom _ (G.send (P f) - (fun p => a.ψ p • f p)) _
  apply supportedB G.closed.vec a.chart (isClosed_tsupport _) a.footprint
  · evt [hf.has] with h
    exact (tsupport_sub _ _).trans (union_subset
      ((G.send_supp (ok h)).trans (a.extd_supp _)) (tsupport_smul_subset_left _ _))
  intro x hx
  have hn' : 2 ≤ n+1 := by omega
  let w := a.ψ ∘ a.c.pt
  have hw : COn ⊤ w a.c.box := a.smooth _ a.chart
  have hp : LDom (n+2) (base f) x r :=
    torRead (by push_cast; exact lp.bd hf) x
  have hz := zeta_dom hn' hp
  have lower := l_bil hn' low (G.christAt a.chart hx) hz
  have d₁ := l_mul hn' (hw x hx) ((hp.lower (by omega)).add lower)
  have d₂ := l_sum (fun i => l_mul hn' ((hw x hx).pd i le_top) (hz.clm (col i)))
  apply l_eq (d₁.add d₂) (G.closed.box a.chart hx)
  evt [hf.has] with h
  intro y hy
  symm
  rw [Bundle.coord_sub, Bundle.coord_mul, Pi.sub_apply, G.send_coord (ok h) a.chart hy]

  have ee : (K).coord a.c (P f) =ᶠ[𝓝 y] fun t => w t • zeta (base f) t :=
    (a.extd_eq G.closed.contra2 _).eventuallyEq_of_mem (G.closed.box a.chart hy)
  have cp : CAt 2 (base f) y := (torC hnr (lp.has h)).contDiffAt
  have cz : CAt 1 (zeta (base f)) y :=
    (CAt.pi_iff.mpr fun i => cp.pd i le_rfl).clm potential
  rw [flux_congr ee, flux_mul ((hw y hy).lower le_top) cz, zeta_flux _ cp]
  simp only [Pi.add_apply]
  have src : lap (base f) y - base f y = b.source (V) f y := by
    simpa [sh] using! congrFun ((pot_lin hnr).2 _ (ls.has h)) y
  have e : w y • _ = w y • _ := b.source_eq (B := V) hy f
  change _ - w y • _ = _
  rw [← e, ← src, smul_sub, smul_add, smul_add]
  abel

theorem approximate : ∃ P, ∀ n, 2 ≤ n → G.Approx n id P := by
  obtain ⟨ι, _, a, ha, h1⟩ := Chip.partition G.closed.toClosed (P := fun c => c.box = patch)
    (fun p => by
      obtain ⟨c, hc, hb, -, hp⟩ := small G.closed (p := p) univ_mem
        (show 0 < (1:ℝ)/2 by norm_num)
      exact ⟨c, hc, hb, hp⟩)
  let b i := ((a i).larger G.closed.toClosed (ha i)).some
  refine ⟨fun f => ∑ i, (a i).extd (K) (zeta (pot ((b i).source (V) f))), fun n hn => ?_⟩
  have : (id : (M → D) → _) = fun f => ∑ i, (a i).ψ • f := by
    funext f
    rw [← Finset.sum_smul, show ∑ i, (a i).ψ = 1 by funext p; rw [Finset.sum_apply, h1]; rfl,
      one_smul, id_eq]
  rw [this]
  exact Approx.sum (fun i => G.chip_approx (b i) hn) Finset.univ

section
variable [FiniteDimensional ℝ E]
theorem b_lower {m : ℕ} (hm : m ≤ n) {f : ℋ (M → E)} {r : ℋ ℝ} (hf : BDom B n f r) :
    BDom B m f r :=
  hf.map_le (Ev.all fun h => ⟨Bundle.IsH.of_le h hm, B.hNorm_of_le _ hm⟩)
end

/-! ### Finite-rank correction

For the parametrix P, total = send ∘ P is Fredholm of index zero on
each high level. On the lowest such, n=10, smooth columns suffice to
correct to an isomorphism by the density result. The modified operator
is still an approximation at each higher level; injectivity there is
automatic and so surjectivity also follows.
-/

theorem send_sub (h : OK v) (k : OK w) : G.send (v-w) = G.send v - G.send w := by
  simpa [sub_eq_add_neg] using (show G.send (v+(-1:ℝ) • w) = G.send v + (-1:ℝ) • G.send w by
    rw [G.send_add h (k.smul _), G.send_smul k])

namespace Approx
variable {G} {P : (M → D) → (M → T)} (a : G.Approx n id P)

include a

theorem residual : Lin (XS M n) (XS M (n+1)) (fun f => G.send (P f) - f) where
  sub h k := by rw [a.lin.sub h k, G.send_sub (a.ok h) (a.ok k)]; abel
  bd h := a.gain h

theorem total : Lin (XS M n) (XS M n) (fun f => G.send (P f)) where
  sub h k := by rw [a.lin.sub h k, G.send_sub (a.ok h) (a.ok k)]
  bd h := ((b_lower (Nat.le_succ _) (a.gain h)).add h).congr (Ev.all (sub_add_cancel _ _))

variable [Fact M.vecBundle.Good] [Fact (3 < 2*n)]

theorem fred : Fredholm a.total.clm 0 := by
  have h := G.closed.vec.compact_incl (n := n+1)
    (by have := Fact.out (p := 3 < 2*n); omega) (Nat.lt_succ_self _)
  have eq : a.total.clm = ContinuousLinearMap.id ℝ _ +
      ((V).incl (Nat.le_succ _)).comp a.residual.clm := by
    apply ContinuousLinearMap.ext
    intro x
    apply (XS M n).injective
    exact (add_sub_cancel _ _).symm
  rw [eq]
  exact Fredholm.id.add_compact (h.comp_clm _)

end Approx

theorem send_sum {ι : Type} {d : ι → M → T} (h : ∀ i, OK (d i)) (s : Finset ι) :
    OK (∑ i ∈ s, d i) ∧ G.send (∑ i ∈ s, d i) = ∑ i ∈ s, G.send (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ok_zero, G.send_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, G.send_add (h i) ih.1, ih.2]
    exact ⟨(h i).add ih.1, rfl⟩

theorem rank (c : Column M) (l : (M → D) →ₗ[ℝ] ℝ)
    (hl : Bounded l)
    (hn : 10 ≤ n) :
    G.Approx n (fun _ => 0) (fun f => l f • c.v) where
  lin := {
    sub _ _ := by rw [map_sub, sub_smul]
    bd h := ((RDom.const (S := KS M (n+1)) (c.smooth.isH_all _)).smul
      (hl (b_lower hn h))).congr_right (Ev.all (mul_one _))
  }
  ok _ := c.ok.smul _
  gain h := by
    simp only [G.send_smul c.ok, sub_zero]
    exact ((RDom.const (S := XS M (n+1)) (
      (G.send_smooth c.ok c.smooth).isH_all _)).smul
      (hl (b_lower hn h))).congr_right (Ev.all (mul_one _))

theorem correct [Fact M.vecBundle.Good] (hg : G.Marked) :
    ∃ P, ∃ h : ∀ n, 10 ≤ n → G.Approx n id P, Bijective (h 10 le_rfl).total.clm := by
  obtain ⟨P, hP⟩ := G.approximate
  let S := XS M 10
  have a := hP 10 (by decide)
  let : Fact (3 < 2*10) := ⟨by decide⟩
  obtain ⟨n, p, q, hb⟩ := a.fred.correct G.emit id
    (G.dense hg _ (fun c => Submodule.mem_sup_right
      (Submodule.subset_span (mem_range_self c))))
    (fun x _ h => by
      obtain ⟨g, _, e⟩ := exists_dual_vector'' ℝ x
      exact norm_eq_zero.mp (e.symm.trans (h g)))
  choose l eq hl using fun i => extend (q i)
  let T' f := P f + ∑ i, l i f • (p i).v
  have h (m) (hm : 10 ≤ m) : G.Approx m id T' := by
    simpa using! (hP m (by omega)).add (Approx.sum
      (fun i => G.rank (p i) (l i) (hl i) hm) Finset.univ)
  refine ⟨T', h, ?_⟩
  convert hb 1 one_ne_zero using 1
  funext x
  simp only [id_eq, one_smul]
  apply S.injective
  change G.send (T' x.val) = S.valLinear (a.total.clm x + ∑ i, q i x • G.emit (p i))
  unfold T'
  obtain ⟨u, s⟩ := G.send_sum (fun i => (p i).ok.smul (l i x.val)) Finset.univ
  rw [G.send_add (a.ok x.has) u, s, map_add, map_sum]
  simp_rw [fun i => G.send_smul (p i).ok, eq, map_smul]
  rfl

/-- Divergence solver gaining one level. -/
theorem solver (hg : G.Marked) :
    ∃ Q, ∀ n, 10 ≤ n → Lin (XS M n) (KS M (n+1)) Q ∧
      ∀ f, (XS M n).Has f → OK (Q f) ∧ G.send (Q f) = f := by
  let : Fact M.vecBundle.Good := ⟨G.closed.vec⟩
  obtain ⟨P, h, hb⟩ := G.correct hg
  let S := XS M 10
  let A := {f | S.Has f}
  have hi : InjOn (G.send ∘ P) A :=
    fun f hf g hg e => congrArg RawSpace.El.val
      (hb.1 (a₁ := ⟨f, hf⟩) (a₂ := ⟨g, hg⟩) (S.injective e))
  refine ⟨P ∘ invFunOn (G.send ∘ P) A, fun n hn => ?_⟩
  have : Fact (3 < 2*n) := ⟨by omega⟩
  have a := h n hn
  obtain ⟨L, e⟩ := a.total.inverse hi (fun _ hf => Bundle.IsH.of_le hf hn)
    a.fred.injective_iff_surjective.mp
  exact ⟨a.lin.comp L, fun _ hf => ⟨a.ok (L.has hf), e _ hf⟩⟩

/-! ### Constraint linearization

We take k=g, the metric of scalar curvature −6. The momentum constraint
holds automatically in any such pure-trace family (even without assuming
constant scalar curvature); the Hamiltonian constraint is just
scalar curvature plus six. Here `equal_phi` translates this into
semilinear variables (H,K).

For a conformal path through g in this family,
the constraint derivative has zero momentum and a density times
(3−Δ) applied to the conformal variation, see `dconf`.
Thus we can reach any momentum using divergence alone (vary K),
then correct the remaining scalar error by this conformal variation.
-/

/-- Coordinate fields encoding (g,g). -/
def Here (g : D → T) (u : CData D) (x : D) :=
  ∀ᶠ y in 𝓝 x, (g y).PosDef ∧ u.1 y = encH (g y) ∧ u.2 y = encK (g y) (g y)

theorem here_bg (hc : c ∈ M.charts) (hx : x ∈ c.box) :
    Here (c.metric G.g) (ecoord M c G.bg) x := by
  unfold Here
  filter_upwards [G.closed.box hc hx] with y hy using ⟨G.pdm hc hy, G.coord_bg hc hy⟩

theorem equal_phi {g : D → T} {u} (hg : CAt 2 g x) (hu : Here g u x) :
    phi 0 u x = (-(g x).det * (scal g x + 6), 0) := by
  rw [phi_congr (w := encode (g, g)) 0 (hu.mono fun _ h => h.2.1) (hu.mono fun _ h => h.2.2)]
  have hp := hu.mono fun _ h => h.1
  have hm : MetricAt 1 g x := MetricAt.of_ev (hg.lower (by decide))
    (hp.mono fun _ h => h.isMetric)
  have mom : momentum g g x = 0 := by
    have ee : (fun y => g y - (g y).trace (g y) • g y) =ᶠ[𝓝 x] fun y => (-2:ℝ) • g y := by
      filter_upwards [hm.ev_isMetric] with y hy
      rw [hy.trace_self]
      norm_num; module
    rw [momentum, div2_congr .rfl ee, div2_smul_metric hm (CAt.const _)]
    ext; exact pd_const _ _
  rw [phi_encode 0 (hp.mono fun _ h => ⟨h, h.symm⟩) hg hm.reg]
  dsimp only
  rw [mom, Mat.mv_zero, hamilton, hm.isMetric.pair_self_left, hm.isMetric.trace_self]
  congr 1; ring

theorem enc_self {g : T} (hg : g.PosDef) : encK g g = (-2:ℝ) • g.inv := by
  rw [encK, hg.isMetric.trace_self, show g - (↑(3:ℕ):ℝ) • g = (-2:ℝ) • g by norm_num; module,
    Mat.smul_mm, Mat.mm_inv hg.isMetric.det, Mat.mm_smul, Mat.mm_one]

theorem enc_scale {g : T} (hg : g.PosDef) {r : ℝ} (hr : 0 < r) :
    r^8 • encH g = encH (r^4 • g) ∧
    (r^4)⁻¹ • encK g g = encK (r^4 • g) (r^4 • g) := by
  constructor
  · rw [encH, encH, Mat.det_smul, Mat.inv_smul, smul_smul, smul_smul]
    congr 1
    field_simp
  · rw [enc_self hg, enc_self (hg.smul (by positivity)), Mat.inv_smul, smul_comm]

/-- One-variable part of differentiating the conformal formula. -/
theorem diff_conformal {s : ℝ → ℝ} {z} (h : s 0 = 1) (ds : HasDerivAt s z 0)
    (l d : ℝ) :
    HasDerivAt (fun t =>
      (-((s t ^ 4)^3 * d) * ((-6*s t - 8*(t*l)) / s t ^ 5 + 6), (0 : D)))
      (-8*d*(3*z - l), 0) 0 := by
  let w t := (-6*s t - 8*(t*l)) / s t ^ 5 + 6
  have dw : HasDerivAt w (8 * (3*z - l)) 0 := by
    refine ((((ds.const_mul (-6)).sub (((hasDerivAt_id' 0).mul_const l).const_mul 8)).div
      (ds.pow 5) (by simp [h])).add_const 6).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.pow_apply, h]
    ring
  apply HasDerivAt.prodMk _ (hasDerivAt_const _ _)
  refine ((((ds.pow 4).pow 3).mul_const d).neg.mul dw).congr_deriv ?_
  unfold w
  simp only [Pi.neg_apply, Pi.pow_apply, h]
  ring

theorem dconf {g : D → T} {u : CData D} {z : D → ℝ}
    (hg : MetricAt 2 g x) (hu : Here g u x)
    (h₁ : CAt 3 u.1 x) (h₂ : CAt 2 u.2 x) (hs : scal g x = -6)
    (hz : CAt 3 z x) :
    dphi 0 u ((fun y => (8*z y) • u.1 y), (fun y => (-4*z y) • u.2 y)) x =
      (-8 * (g x).det * (3 * z x - box g z x), 0) := by
  let r (t : ℝ) y := 1 + t * z y
  have r0 y : r 0 y = 1 := by simp [r]
  have dr y : HasDerivAt (fun t => r t y) (z y) 0 := by
    simpa [r] using ((hasDerivAt_id' (0:ℝ)).mul_const (z y)).const_add 1
  let v (t : ℝ) : CData D :=
    (fun y => r t y ^ 8 • u.1 y, fun y => (r t y ^ 4)⁻¹ • u.2 y)
  have v0 : v 0 = u := by simp [v, r0]
  rw [show dphi 0 u = dphi 0 (v 0) from by rw [v0]]
  have hp : 0 < ((v 0).1 x).det := by
    rw [v0, hu.self_of_nhds.2.1]
    exact (posDef_encH hu.self_of_nhds.1).det_pos
  have cr : CAt 3 (Function.uncurry r) (0, x) :=
    contDiffAt_const.add (contDiffAt_fst.mul (hz.chain contDiffAt_snd))
  have cr' : CAt 2 (uncurry r) (0, x) := cr.lower (by decide)
  apply HasDerivAt.unique
    (dphi_deriv 0 (v := v) hp
      ((cr.pow 8).smul (h₁.chain contDiffAt_snd))
      (((cr'.pow 4).inv (by simp [uncurry, r0])).smul (h₂.chain contDiffAt_snd)) ?_ ?_)
  · apply (diff_conformal (s := fun t => r t x) (r0 x) (dr x) _ _).congr_of_eventuallyEq
    have ht : ∀ᶠ t in 𝓝 0, 0 < r t x :=
      (dr x).continuousAt.eventually (lt_mem_nhds (by simp [r0]))
    filter_upwards [ht] with t ht
    have crt : CAt 2 (r t) x :=
      contDiffAt_const.add (contDiffAt_const.mul (hz.lower (by decide)))
    let k y := r t y ^ 4 • g y
    have hk : CAt 2 k x := (crt.pow 4).smul hg.reg
    have e : Here k (v t) x := by
      unfold Here
      filter_upwards [hu, crt.continuousAt.eventually (lt_mem_nhds ht)] with y hy hp
      exact ⟨hy.1.smul (pow_pos hp _),
        by simpa only [v, hy.2.1, hy.2.2] using enc_scale hy.1 hp⟩
    have br : box g (r t) x = t * box g z x := by
      have ct : CAt 2 (t • z) x := contDiffAt_const.smul (hz.lower (by decide))
      rw [show r t = (fun _ => 1) + t • z from rfl]
      rw [box_add g (CAt.const _) ct, StableAttractors.box_const, box_const_smul, Pi.zero_apply, zero_add]
      rfl
    rw [equal_phi hk e]
    unfold k
    rw [Mat.det_smul, scal_conformal_three hg crt ht.ne', hs, br]
  · filter_upwards with y
    simpa [v, r0] using ((dr y).pow 8).smul_const (u.1 y)
  · filter_upwards with y
    simpa [v, r0] using (((dr y).pow 4).inv (by simp [r0])).smul_const (u.2 y)

theorem reg_bg2 : (K).IsC ⊤ G.bg.2 := by
  intro c hc x hx
  refine CAt.congr ((smooth_encK (G.pdm hc hx).det_pos.ne' _).chain
    (f := fun y => (c.metric G.g y, c.metric G.g y))
    ((G.smooth c hc x hx).prodMk (G.smooth c hc x hx))) ?_
  filter_upwards [G.closed.box hc hx] with y hy using (G.coord_bg hc hy).2

theorem ok_bg : OK G.bg.2 := ⟨G.reg_bg2.of_le le_top,
  fun p => symm_encK (G.pos p).symm (G.pos p).symm⟩

theorem sound_bg : Sound M G.bg := G.sound G.ok_bg

theorem eq_bg (hs : ∀ p, G.scalF p = -6) : ePhi M 0 G.bg = 0 := by
  apply coord_ext G.closed.y
  intro c hc x hx
  rw [G.sound_bg.coord G.closed.toClosed 0 hc hx, Bundle.coord_zero]
  rw [equal_phi ((G.met hc hx).reg.lower le_top) (G.here_bg hc hx),
    ← G.scalF_pt hc hx, hs, neg_add_cancel, mul_zero]
  rfl

theorem OK.regular (h : OK v) : Regular M (0, v) := {
  symmH _ := fun _ _ => rfl
  symmK := h.sym
  reg := fun _ hc _ hx => ⟨M.density2Bundle.isC_zero 2 _ hc _ hx, h.reg _ hc _ hx⟩
}

theorem second (hv : OK v) (p : M) :
    (eLinPhi M 0 G.bg (0, v) p).2 = G.send v p := by
  have d₁ : HasDerivAt (fun t => (ePhi M 0 (G.bg + (t:ℝ) • (0, v)) p).2)
      (eLinPhi M 0 G.bg (0, v) p).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ D).hasFDerivAt.comp_hasDerivAt _
      (G.sound_bg.deriv G.closed.toClosed 0 hv.regular p)
  apply d₁.unique
  have d : HasDerivAt (fun t : ℝ => G.send G.bg.2 p + t • G.send v p) (G.send v p) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (G.send v p)).const_add (G.send G.bg.2 p)
  apply d.congr_of_eventuallyEq
  filter_upwards with t
  rw [show G.bg + t • (0, v) = (G.bg.1, G.bg.2 + t • v) from Prod.ext (by simp) rfl]
  change G.send _ p = _
  rw [G.send_add G.ok_bg (hv.smul _), G.send_smul hv]
  rfl

/-- Zeroth-order coefficient: when varying K the scalar component of
the linearization is order zero. -/
def coeff (c : Chart 3 M) (x : D) : T →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ D).comp ((fderiv ℝ (uncurry (N 0))
    (valJet (ecoord M c G.bg) x)).comp (ContinuousLinearMap.inr ℝ _ _ |>.comp
      (ContinuousLinearMap.inr ℝ _ _)))

theorem coeff_coord (c : Chart 3 M) (v : M → T) (x : D) :
    (dphi 0 (ecoord M c G.bg) (ecoord M c (0, v)) x).1 = G.coeff c x ((K).coord c v x) := by
  unfold ecoord
  dsimp only
  rw [Bundle.coord_zero]
  have pd0 (i : I) : pd i (0 : D → T) = 0 := funext fun _ => pd_const i 0
  simp only [dphi, L, valJet, jet, pd0, Pi.zero_apply, Finset.sum_const_zero, Prod.fst_add,
    zero_add]
  rfl

theorem coeff_smooth (hc : c ∈ M.charts) (hx : x ∈ c.box) :
    CAt ⊤ (G.coeff c) x := by
  let u := ecoord M c G.bg
  have a := G.reg_bg1 c hc x hx
  have b := G.reg_bg2 c hc x hx
  have hv : CAt ⊤ (valJet u) x :=
    a.prodMk ((CAt.pi_iff.mpr (fun i => a.pd i le_top)).prodMk b)
  have hn : CAt ⊤ (uncurry (N 0)) (valJet u x) :=
    (smooth_N (G.pos_bg.ecoord_pos G.closed.toClosed hc hx).det_pos 0 _).chain
      (f := fun z => ((0:ℝ), z)) (contDiffAt_const.prodMk contDiffAt_id)
  exact contDiffAt_const.clm_comp (((hn.fderiv_c le_top).chain hv).clm_comp contDiffAt_const)

def proj (f : M → Y) (p : M) := (f p).2

/-- Scalar remainder after varying K (divided by density to prepare for
solving by conformal variation). -/
def remd (v : M → T) (f : M → Y) (p : M) :=
  ((f p).1 - (eLinPhi M 0 G.bg (0, v) p).1) / (-8 * (G.g p).det)

theorem divide (hc : c ∈ M.charts) (hx : x ∈ c.box) (f v) :
    G.remd v f (c.pt x) =
      (((yBundle M).coord c f x).1 -
       ((yBundle M).coord c (eLinPhi M 0 G.bg (0, v)) x).1) /
        (-8 * (c.metric G.g x).det) := by
  simp only [Bundle.coord, y_jac, Chart.metric, Mat.det_pull, remd]
  have hd := G.closed.det_pt hc hx
  have hg := (G.pos (c.pt x)).det_pos.ne'
  rw [Mat.det_inv]
  field_simp

theorem remd_coord (hc : c ∈ M.charts) (hx : x ∈ c.box) (hv : OK v) (f) :
    (line M).coord c (G.remd v f) x =
      (-8 * (c.metric G.g x).det)⁻¹ *
      (((yBundle M).coord c f x).1 - G.coeff c x ((K).coord c v x)) := by
  change G.remd _ _ _ = _
  rw [G.divide hc hx, G.sound_bg.coord_lin G.closed.toClosed 0 hv.regular hc hx,
    G.coeff_coord, div_eq_inv_mul]

abbrev YS (M : Atlas 3) (n : ℕ) := (yBundle M).raw n
abbrev HS (M : Atlas 3) (n : ℕ) := M.density2Bundle.raw n

theorem proj_lin (h : M.Closed) : Lin (YS M n) (XS M n) proj where
  sub _ _ := rfl
  bd hf :=
    makeB h.vec (fun _ hc _ hx => (readB h.y hc hx hf).clm (ContinuousLinearMap.snd ℝ ℝ D))

def conf (z : M → ℝ) : CData M :=
  (fun p => (8 * z p) • G.bg.1 p,
   fun p => (-4 * z p) • G.bg.2 p)

theorem equation (hs : ∀ p, G.scalF p = -6) {f z}
    (hv : OK v) (hsend : G.send v = proj f) (hZ : (line M).IsC 3 z)
    (ha : Regular M (G.conf z)) (hop : G.op 3 z = G.remd v f)
    (hc : c ∈ M.charts) (hx : x ∈ c.box) :
    dphi 0 (ecoord M c G.bg) (ecoord M c (G.conf z + (0, v))) x =
      (yBundle M).coord c f x := by
  let u := ecoord M c G.bg
  have a := ha.reg hc hx
  have b := hv.regular.reg hc hx
  let Z := z ∘ c.pt
  have eq : ecoord M c (G.conf z) =
      ((fun y => (8*Z y) • u.1 y), (fun y => (-4*Z y) • u.2 y)) :=
    Prod.ext (M.density2Bundle.coord_mul c (fun p => 8 * z p) G.bg.1)
      ((K).coord_mul c (fun p => -4 * z p) G.bg.2)
  have op : 3 * Z x - box (c.metric G.g) Z x = G.remd v f (c.pt x) :=
    (G.op_pt hc hx (hZ.of_le (by decide)) 3).symm.trans (congrFun hop _)
  have met := G.met hc hx
  have dc := dconf (z := Z) (met.lower le_top) (G.here_bg hc hx)
    ((G.reg_bg1 _ hc _ hx).lower le_top) ((G.reg_bg2 _ hc _ hx).lower le_top)
    ((G.scalF_pt hc hx).symm.trans (hs _)) (hZ c hc x hx)
  rw [ecoord_add, dphi_add _ _ a.H a.K b.H b.K,
    ← G.sound_bg.coord_lin G.closed.toClosed 0 hv.regular hc hx, eq, dc,
    op, G.divide hc hx]
  apply Prod.ext
  · dsimp only [Prod.fst_add]
    rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) met.det), sub_add_cancel]
  · dsimp only [Prod.snd_add]
    rw [zero_add]
    simp only [Bundle.coord, y_jac, G.second hv, hsend, proj]

/-! ### Boundedness and assembly -/

open ContinuousLinearMap (fst snd lsmul)

variable {R : (M → Y) → M → T}

theorem remd_lin (hn : 10 ≤ n) (lin : Lin (YS M n) (KS M (n+1)) R)
    (ok : ∀ f, (YS M n).Has f → OK (R f)) :
    Lin (YS M n) (LS M n) (fun f => G.remd (R f) f) where
  sub hx hy := by
    apply coord_ext G.line_good
    intro c hc x h
    rw [G.remd_coord hc h (ok _ ((YS M n).sub hx hy)), (line M).coord_sub, Pi.sub_apply,
      G.remd_coord hc h (ok _ hx), G.remd_coord hc h (ok _ hy), lin.sub hx hy]
    simp only [Bundle.coord_sub, Pi.sub_apply, Prod.fst_sub, map_sub]
    ring
  bd {f b} hf := by
    apply makeB G.line_good
    intro c hc x hx
    have d₁ := (readB G.closed.y hc hx hf).clm (fst ℝ ℝ D)
    have d₂ := (readB G.closed.contra2 hc hx (lin.bd hf)).lower (Nat.le_succ _)
    have d₃ := l_bil (by omega) (.id ..) (G.coeff_smooth hc hx) d₂
    have a : CAt ⊤ (fun y => (-8 * (c.metric G.g y).det)⁻¹) x :=
      (contDiffAt_const.mul (G.met hc hx).reg.det).inv
        (mul_ne_zero (by norm_num) (G.met hc hx).det)
    apply l_eq (l_times (by omega) a (d₁.sub d₃)) (G.closed.box hc hx)
    evt [hf.has] with h
    exact fun _ hy => (G.remd_coord hc hy (ok _ h) f).symm

theorem lin_scale [FiniteDimensional ℝ E] (hB : B.Good) (hn : 2 ≤ n)
    {u} (hu : B.IsC ⊤ u) (t : ℝ) :
    Lin (LS M n) (B.raw n) (fun z p => (t*z p) • u p) := by
  constructor
  · intro z w _ _
    funext
    simp [mul_sub, sub_smul]
  · intro z r hz
    apply makeB hB
    intro c hc x hx
    have a := readB (hB.closed.good_triv ℝ) hc hx hz
    have d := l_times hn (CAt.const t) a
    apply l_eq (l_bil hn (lsmul ℝ ℝ).flip (hu c hc x hx) d) (hB.closed.box hc hx)
    evt []
    rw [B.coord_mul (χ := fun p => t*z p)]
    exact fun _ _ => rfl

structure Solves (j : ℕ) (S : (M → Y) → CData M) : Prop where
  linH : Lin (YS M (j-2)) (HS M j) (Prod.fst ∘ S)
  linK : Lin (YS M (j-2)) (KS M (j-1)) (Prod.snd ∘ S)
  reg f : (YS M (j-2)).Has f → Regular M (S f)
  eq f : (YS M (j-2)).Has f → ∀ c ∈ M.charts, ∀ x ∈ c.box,
    dphi 0 (ecoord M c G.bg) (ecoord M c (S f)) x = (yBundle M).coord c f x

theorem assemble (hs : ∀ p, G.scalF p = -6) (hg : G.Marked) :
    ∃ S, ∀ j, 12 ≤ j → G.Solves j S := by
  obtain ⟨Q, hQ⟩ := G.solver hg
  let R := Q ∘ proj
  let z f := G.solve 3 (G.remd (R f) f)
  let c := G.conf ∘ z
  let S f := c f + (0, R f)
  refine ⟨S, fun j hj => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j-2, by omega⟩
  have hn : 10 ≤ n := by omega
  obtain ⟨linQ, goodQ⟩ := hQ n hn
  have linP := proj_lin (n := n) G.closed.toClosed
  have ok (f) (hf : (YS M n).Has f) : OK (R f) := (goodQ _ (linP.has hf)).1
  have linR := linQ.comp linP
  have linD := G.remd_lin hn linR ok
  obtain ⟨lin, hop⟩ := G.solves (m := 3) (n := n) (by norm_num) (by omega)
  have linZ : Lin (YS M n) (LS M (n+2)) z := lin.comp linD
  have h : Lin (YS M n) (HS M (n+2)) (fun f => (c f).1) :=
    (lin_scale G.closed.dens2 (by omega) G.reg_bg1 8).comp linZ
  have k : Lin (YS M n) (KS M (n+2)) (fun f => (c f).2) :=
    (lin_scale G.closed.contra2 (by omega) G.reg_bg2 (-4)).comp linZ
  have reg (f) (hf : (YS M n).Has f) : Regular M (c f) := {
    symmH p := (G.pos_bg p).symm.smul _
    symmK p := (G.ok_bg.sym p).smul _
    reg _ hc _ hx :=
      ⟨Bundle.IsH.isC (m := 2) (h.has hf) (by omega) _ hc _ hx,
       Bundle.IsH.isC (m := 1) (k.has hf) (by omega) _ hc _ hx⟩
  }
  constructor
  · change Lin (YS M n) _ (fun f => (c f).1 + 0)
    simpa only [add_zero] using h
  · change Lin (YS M n) (KS M (n+1)) (fun f => (c f).2 + R f)
    change Lin (YS M n) _ R at linR
    exact { sub hf hg := by rw [k.sub hf hg, linR.sub hf hg]; abel
            bd hf := (b_lower (Nat.le_succ _) (k.bd hf)).add (linR.bd hf) }
  · exact fun f hf => (reg f hf).add (ok f hf).regular
  · exact fun f hf _ hc _ hx => G.equation hs (ok f hf)
      (goodQ _ (linP.has hf)).2
      (Bundle.IsH.isC (m := 3) (linZ.has hf) (by omega))
      (reg f hf) (hop _ (linD.has hf)) hc hx

end Global.Elliptic.Riem
end

-- end internal

namespace ClosedPrep

/-- A closed background at cosmological constant zero, with bounded
right inverse at all high levels. See [V], P6.1. -/
public theorem background {M : Atlas 3} (hM : M.ClosedConn) : Nonempty (Background M) := /-impl-/ by
  obtain ⟨G, hg, h⟩ := Global.Elliptic.Riem.exists_marked hM
  have hs (p) : G.scalF p = -6 := h _ (hM.chart p) _ (hM.maps (hM.chart p) (hM.dom p))
  obtain ⟨S, hS⟩ := G.assemble hs hg
  exact ⟨{
    u := G.bg
    reg _ _ := ⟨G.sound_bg.symmH, G.sound_bg.symmK, G.reg_bg1.isH_all _, G.reg_bg2.isH_all _⟩
    pos := G.pos_bg
    eqn := G.eq_bg hs
    solver := S
    solver_zero := Prod.ext (hS _ le_rfl).linH.zero (hS _ le_rfl).linK.zero
    solver_mem j hj f hf := by
      have q := hS j (by omega)
      exact ⟨(q.reg f hf).symmH, (q.reg f hf).symmK, q.linH.has hf, q.linK.has hf⟩
    solver_bound j hj := by
      have q := hS j (by omega)
      obtain ⟨a, _, ha⟩ := q.linH.bound
      obtain ⟨b, _, hb⟩ := q.linK.bound
      refine ⟨a+b, fun f g hf hg => ?_⟩
      have e : S (f - g) = S f - S g := Prod.ext (q.linH.sub hf hg) (q.linK.sub hf hg)
      rw [← e, add_mul]
      exact add_le_add (ha _ (hf.sub hg)).2 (hb _ (hf.sub hg)).2
    solves j hj := (hS j (by omega)).eq
  }⟩

end ClosedPrep

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
