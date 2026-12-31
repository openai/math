module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Local
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Quadratic kernel and cone normal

The quadratic step of Echo cone propagation (ADS).
Rather than do many stationary phase estimates, we use a Wigner-type
argument: the difference of two phases linearizes exactly at a
suitable midpoint. We get joint stationarity in the separation variables
and the multiplier. A geometric correction then gives the conormal.

All WF tests and stationarity are on price-zero tiles.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Cone

set_option autoImplicit false

noncomputable section

open ZoomCalc Box

@[expose] public section Defs
variable [Zoom]

/-- A smooth wave packet from frequencies in a positive annulus. -/
structure Profile (ψ : K → KC) : Prop where
  band : PhaseBand 0 0 ψ
  repr : ∃ g : K → KC, Test g ∧ (∀ s, g s ≠ 0 → s ∈ Set.Icc 1 2) ∧
    ∀ x, ψ x = ∫ᶻ s, g s * KC.phase (s * x)

abbrev Transverse := Fin 2 → K
abbrev Axial := (K × K) × Transverse

/-- The quadric in the optical separation variables.
No a priori control on the parameter. -/
def quad (a : K) (x : Axial) : K := x.1.1 * x.1.2 - a * (x.2 ⬝ᵥ x.2)

def qgrad (a : K) (x : Axial) : Axial :=
  ((x.1.2, x.1.1), (-2 * a) • x.2)

end Defs

namespace Wigner
open scoped ZoomCalc.ZRead KArith KArith.Vector

open scoped ComplexConjugate

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Zoom]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

public theorem val_pair_self (x : A) :
    valZ (pairZ x x) = valZ x + valZ x := by
  by_cases hx : x = 0
  · rw [hx, pairZ_zero_left]; zprice []
  obtain ⟨p, hp⟩ := exists_exact hx
  have h : ExactPrice (p+p) (pairZ x x) :=
    ⟨price_pairZ_self.mpr hp.1, low_pairZ_self.mpr hp.2⟩
  zprice [h, hp]

public theorem price_dual {p : ℝ} {x : A}
    (h : ∀ y ∈ tile A, Price p (pairZ x y)) : Price p x := by
  by_cases hx : x = 0
  · exact hx ▸ Price.zero
  obtain ⟨q, hq⟩ := exists_exact hx
  have := h (mon (-q) • x) (mem_tile.mpr (by zprice [hq]))
  rw [pairZ_smul_right] at this
  zprice [this, val_pair_self x, hq]

public theorem integral_factor {T : Type} (μ : MeasureZ T) (z : KC) (f : T → KC) :
    ∫ᶻ x, z * f x ∂μ = z * integralZ μ f :=
  (map_integralZ μ f (z • (LinearMap.id : KC →ₗ[K] KC))).symm

variable [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

section
variable [LocalTheory]

theorem tensor {f g : A → KC} (hf : WF f 0) (hg : WF g 0)
    (lf : Lifts f) (lg : Lifts g) :
    WF (fun x : A × A => f x.1 * g x.2) 0 := by
  obtain ⟨χ, hc, h⟩ := hg
  let c := ∫ᶻ y, χ y * g y
  have hne : c ≠ 0 := by
    intro eq
    unfold c at eq
    apply h
    rw [fourierZ_zero_index, eq, smul_zero]
  obtain ⟨s, hs, hs', hs''⟩ := hc.support
  have lc : LiftsOn (fun x : A × A => χ x.2) (tile _) :=
    hc.lifts.comp (f := Prod.snd) (.snd .id) (fun _ _ => trivial)
  refine WF.of_quiet_mul ?_
    ⟨lc, hc.hol.comp (f := Prod.snd) (.snd .id) (fun _ h => h.2)⟩
  refine WF.of_volumeZ (ξ := 0) ?_ (lc.mul (.mul
    (lf.comp (f := Prod.fst) (.fst .id) (fun _ _ => trivial))
    (lg.comp (f := Prod.snd) (.snd .id) (fun _ _ => trivial)))) hs hs'
    (fun _ _ y h => hs'' y (left_ne_zero_of_mul h))
  apply WF.of_const_mul (z := c⁻¹)
  refine hf.congr (fun x _ => ?_)
  simp only [mul_left_comm _ (f x), integral_factor]
  change f x = f x * (c⁻¹ * c)
  rw [inv_mul_cancel₀ hne, mul_one]

/-- Zero-frequency version of the linear covariance. -/
theorem of_linear {f : A → KC} (L : A →ₗ[K] A)
    (h : WF (fun x => f (L x)) 0) (lf : Lifts f)
    (hmap : Set.MapsTo L (tile A) (tile A))
    (onto : ∀ y ∈ tile A, ∃ x ∈ tile A, L x = y) : WF f 0 := by
  obtain ⟨η, hη, he⟩ := WF.of_affine (ξ := 0)
    (by simpa only [zero_add] using h) (lf.mono (Set.subset_univ _)) hmap
    (mem_tile.mpr Price.zero)
  refine hη.saturate (price_dual ?_)
  rintro y hy
  obtain ⟨x, hx, rfl⟩ := onto y hy
  simpa only [pairZ_sub_left, pairZ_zero_left] using he x hx

theorem freq_small (x : A) (h : WF (fun y => KC.phase (pairZ x y)) 0) : Price 0 x := by
  have h' : WF (fun _ : A => 1) (0 - x) :=
    (wf_modulate_iff x).mp (by simpa only [mul_one])
  have := (hol_tile_iff_wf (.const (1 : KC))).mp (.const _) _ h'
  simpa only [zero_sub, price_neg_iff] using this

theorem difference {P : A → K} (lp : Lifts P)
    (h : WF (fun x => KC.phase (P x)) 0) :
    WF (fun x : A × A => KC.phase
      (P (x.1 + (1/2 : K) • x.2) - P (x.1 - (1/2 : K) • x.2))) 0 := by
  let L : A × A →ₗ[K] A × A :=
    { toFun x := ((1/2 : K) • (x.1 + x.2), x.1 - x.2)
      map_add' x y := Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; kmodule K)
        (by simp only [Prod.fst_add, Prod.snd_add]; kmodule K)
      map_smul' c x := Prod.ext
        (by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]; kmodule K)
        (by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]; kmodule K) }
  have eq (x : A × A) : L x = ((1/2 : K) • (x.1 + x.2), x.1 - x.2) := rfl
  apply of_linear L _ (by zread [lp])
  · rintro x ⟨hx,hy⟩
    rw [eq, mem_tile]
    zprice [hx, hy]
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    dsimp only at hx hy
    have hd : Price 0 ((1/2 : K) • y) := by zprice [hy]
    refine ⟨(_, _), ⟨hx.add hd, hx.sub hd⟩, ?_⟩
    rw [eq]
    exact Prod.ext (by dsimp; kmodule K) (by dsimp; kmodule K)
  · refine (tensor h (wf_conj_iff.mpr (by rw [neg_zero]; exact h)) lp.phase lp.phase.conj).congr ?_
    intro x _
    simp only [eq]
    rw [KC.conj_phase, ← KC.phase_add, ← sub_eq_add_neg]
    congr 3 <;> kmodule K

end

/-! ## Joint stationarity

Consider a phase `s Q(x) - ξ⋅x`, with `Q` of degree ≤2.
The difference at two endpoints is exactly the gradient pairing with
the displacement, provided we take the gradient at a slightly
modified midpoint. If the endpoints have final coordinates
`m+d` and `m-d`, take their geometric mean for the final
midpoint coordinate and adjust the spatial midpoint by a
fraction of the spatial displacement as well. We first derive
the correction coefficient `k = d / (m + √(m²-d²))`. -/

theorem k_data {p : ℝ} (hp : 0 < p) {m d : K} (hm : ExactPrice 0 m)
    (hm' : 0 < m) (hd : Price p d) :
    let s := K.sqrt (m^2 - d^2)
    let k := d / (m+s)
    ExactPrice 0 (m+s) ∧ Price p k ∧ d*(1+k^2) = 2*m*k := by
  intro s k
  have he : 0 ≤ m^2 - d^2 := by zprice +sign [hm, hd, hp]
  have hs : s^2 = m^2 - d^2 := K.sq_sqrt he
  have hs' : ExactPrice 0 s := by zprice [hs, hm, hd, hp]
  have hh : ExactPrice 0 (m+s) := by
    zprice +sign [hm, hm', hs', show 0 ≤ s from K.sqrt_nonneg _]
  have hn : m+s ≠ 0 := by zprice [hh]
  have eq : k*(m+s) = d := div_mul_cancel₀ _ hn
  have eq' : d*k = m-s := by
    apply mul_right_cancel₀ hn
    karith [eq * d, hs]
  exact ⟨hh, by zprice [eq, hd, hh], by karith [eq, eq' * k]⟩

theorem quiet_k [ArcTheory] [ElemTheory] {D S : Type} [Prices D] [Arcs D] [Reps D S]
    {m d : D → K} (qm : Quiet m) (qd : Quiet d) {p : ℝ} (hp : 0 < p)
    (hm : ∀ x ∈ tile D, ExactPrice 0 (m x) ∧ 0 < m x)
    (hd : ∀ x ∈ tile D, Price p (d x)) :
    ∃ k, Quiet k ∧ ∀ x ∈ tile D,
      Price p (k x) ∧ d x * (1 + k x ^ 2) = 2 * m x * k x := by
  have h x hx := k_data hp (hm x hx).1 (hm x hx).2 (hd x hx)
  let f x := m x ^ 2 - d x ^ 2
  have hf x (hx : x ∈ tile D) : ExactPrice 0 (f x) := by
    unfold f; zprice [hp, (hm x hx).1, hd x hx]
  have hs : Hol (fun x => K.sqrt (f x)) (tile D) := by
    intro g hg hmap
    have h0 := hf _ (hmap (show 0 ∈ delta by zprice []))
    exact Arc.sqrt (((qm.hol hg hmap).pow 2).sub ((qd.hol hg hmap).pow 2))
      h0.low (fun _ ht => (hf _ (hmap ht)).price.sub h0.price)
  refine ⟨_, ⟨?_, qd.hol.div (qm.hol.add hs) (fun x hx => (h x hx).1)⟩, (fun x hx => (h x hx).2)⟩
  exact qd.lifts.div (qm.lifts.add (((qm.lifts.pow 2).sub (qd.lifts.pow 2)).sqrt))
    (fun x hx => (h x hx).1.low.ne_zero)

structure Expansion (Q : A → K) (dQ : A → A) : Prop where
  val : Lifts Q
  grad : Lifts dQ
  expand (x v : A) : ∃ e : K, ∀ t : K,
    Q (x + t • v) = Q x + t * pairZ (dQ x) v + t^2 * e

def phase (Q : A → K) (ξ : A) (x : A × K) : K :=
  x.2 * Q x.1 - pairZ ξ x.1

def grad (Q : A → K) (dQ : A → A) (ξ : A) (x : A × K) : A × K :=
  (x.2 • dQ x.1 - ξ, Q x.1)

variable {Q : A → K} {dQ : A → A}

def shift (k : K) (v : A × K) : A × K :=
  ((k/2) • v.1, -(k/2) * v.2)

omit [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
theorem midpoint (h : Expansion Q dQ) (ξ : A) (x v : A × K)
    (k : K) (hk : 1/2 * v.2 * (1+k^2) = 2*x.2*k) :
    phase Q ξ (x + (1/2 : K) • v) - phase Q ξ (x - (1/2 : K) • v) =
      pairZ (grad Q dQ ξ (x + shift k v)) v := by
  simp only [pairZ_prod, pairZ_k, phase, grad, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    pairZ_sub_left, pairZ_smul_left, pairZ_add_right, pairZ_sub_right,
    pairZ_smul_right, shift]
  obtain ⟨e, he⟩ := h.expand (x.1 + (k/2) • v.1) v.1
  rw [show x.1 + (1/2 : K) • v.1 = x.1 + (k/2) • v.1 + ((1-k)/2) • v.1 by kmodule K,
      show x.1 - (1/2 : K) • v.1 = x.1 + (k/2) • v.1 + ((-1-k)/2) • v.1 by kmodule K,
      he, he]
  karith [hk * e]

local notation "B" => A × K

theorem lifts_grad (h : Expansion Q dQ) (ξ : A) :
    Lifts (grad Q dQ ξ) := by
  unfold grad
  zread [h.val, h.grad]

theorem lifts_phase (h : Expansion Q dQ) (ξ : A) :
    Lifts (phase Q ξ) := by
  unfold phase
  zread [h.val, show Lifts (pairZ ξ) from (.pairZ (.const ξ) .id)]

theorem zoom_phase [LocalTheory] [ArcTheory] [ElemTheory]
    (h : Expansion Q dQ) (ξ : A) {b : B}
    (hb : ExactPrice 0 b.2) (hb' : 0 < b.2) {p : ℝ} (hp : 0 < p)
    {c : K} (hc : Price p c)
    (hw : WF (fun x => KC.phase (phase Q ξ (b + c • x))) 0) :
    ∃ x : B, Price 0 x ∧ Price 0 (c • grad Q dQ ξ (b + c • x)) := by
  let m (x : (B) × B) := b.2 + c * x.1.2
  let d (x : (B) × B) := (1/2*c) * x.2.2
  have qm : Quiet m :=
    ⟨by unfold m; zread, (.add (.const b.2) (.mul (.const c) (.snd (.fst .id))))⟩
  have qd : Quiet d :=
    ⟨by unfold d; zread, (.mul (.const (1/2*c)) (.snd (.snd .id)))⟩
  obtain ⟨k, qk, hk⟩ := quiet_k qm qd hp
    (fun x hx => by unfold m; zprice +sign [hp, hb, hb', hc, hx.1.2])
    (fun x hx => by unfold d; zprice [hc, hx.2.2])
  -- midpoint/difference correction map
  let g (x : (B) × B) := (x.1 + shift (k x) x.2, x.2)
  have qg : Quiet g := by
    refine ⟨by unfold g shift; zread [qk.lifts]; exact two_ne_zero, ?_⟩
    have hs := qk.hol.mul (.const (2⁻¹))
    simp only [g, shift, div_eq_mul_inv]
    exact .pair (.add (.fst .id)
      (.pair (hs.smul (.fst (.snd .id))) (hs.neg.mul (.snd (.snd .id))))) (.snd .id)
  have gz : g 0 = 0 := by simp [g, shift]
  have gp x (hx : x ∈ tile ((B) × B)) : Price p (g x - g 0 - x) := by
    rw [gz, sub_zero, show g x - x = (shift (k x) x.2, 0) by
      simp [g]; exact Prod.ext (add_sub_cancel_left ..) (sub_self _)]
    unfold shift
    zprice [(hk x hx).1, hx.2]
  let f (x : (B) × B) :=
    KC.phase (pairZ (c • grad Q dQ ξ (b + c • x.1)) x.2)
  have lf : LiftsOn f (tile _) := by
    apply LiftsOn.phase
    apply LiftsOn.pairZ _ (by zread)
    zread [lifts_grad h ξ]
  suffices WF f 0 by
    obtain ⟨x, hx, hx'⟩ := this.snd lf
    exact ⟨x, hx, freq_small _ hx'⟩
  refine WF.of_near_id ?_ lf qg (by rw [gz, mem_tile]; exact Price.zero) gp hp Price.zero
  refine (difference (by zread [lifts_phase h ξ]) hw).congr ?_
  intro x hx
  simp only [f, g]
  rw [show b + c • (x.1 + (1/2 : K) • x.2) =
        b + c • x.1 + (1/2 : K) • c • x.2 by kmodule K,
      show b + c • (x.1 - (1/2 : K) • x.2) =
        b + c • x.1 - (1/2 : K) • c • x.2 by kmodule K,
      midpoint h _ _ _ (k x)]
  · have eq : shift (k x) (c • x.2) = c • shift (k x) x.2 := by
      simp only [shift, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      apply Prod.ext
      · dsimp; kmodule K
      · dsimp; karith
    rw [eq, smul_add, add_assoc, pairZ_smul_right, pairZ_smul_left]
  · rw [Prod.smul_snd, smul_eq_mul, ← mul_assoc]
    exact (hk x hx).2

-- Endpoint by compact minimization (to recover price exactly zero).

theorem attain [IntegrationTheory] [GenericTheory]
    {f : A → A} (lf : Lifts f)
    (h : ∀ p < (0:ℝ), ∃ x, Price 0 x ∧ Price p (f x)) :
    ∃ x, Price 0 x ∧ Price 0 (f x) := by
  let μ : MeasureZ A := boxZ (Cart.const (-mon (-1))) (Cart.const (mon (-1)))
  have hc : CompactZ μ.set := (boxZ _ _).compact_set
  have sub (x : A) (hx : Price 0 x) : x ∈ μ.set := by
    intro i
    rw [Cart.coord_const, Cart.coord_const]
    apply Set.mem_uIcc_of_le <;> zprice +sign [Cart.price_iff.mp hx i]
  have lg : LiftsOn (fun x => (x, f x)) μ.set := by zread [lf]
  obtain ⟨x, _, hm⟩ := hc.exists_isMinOn ⟨_, sub _ Price.zero⟩ (lg.pairZ lg)
  refine ⟨x, show Price 0 (x, f x) from Price.close ?_⟩
  intro p hp
  obtain ⟨y, hy, hy'⟩ := h p hp
  have hp' : Price p (y, f y) := ⟨hy.mono hp.le, hy'⟩
  apply price_pairZ_self.mp
  exact (hp'.pairZ hp').of_le (pairZ_self_nonneg _) (hm (sub y hy))

theorem stationary [LocalTheory] [IntegrationTheory] [GenericTheory]
    [ArcTheory] [ElemTheory] {ψ ξ} (hp : Profile ψ)
    (h : Expansion Q dQ) (hw : WF (fun x => ψ (Q x)) ξ) :
    ∃ x, Price 0 x ∧ Price 0 (grad Q dQ ξ x) := by
  obtain ⟨g, hg, hs, he⟩ := hp.repr
  let f (x : B) := g x.2 * KC.phase (phase Q ξ x)
  have lf : LiftsOn f (tile _) := by
    unfold f; zread [hg.lifts, lifts_phase h ξ]
  -- The frequency variable of the annular transform now becomes
  -- a spatial variable; we test at frequency zero.
  have hw0 : WF f 0 := by
    obtain ⟨_, hc, hc', hc''⟩ := hg.support
    refine WF.of_volumeZ (ξ := 0) ?_ lf hc hc' (fun _ _ y h => hc'' y (left_ne_zero_of_mul h))
    refine ((wf_modulate_iff (f := fun x => ψ (Q x)) (-ξ)).mpr
      (by simpa only [zero_sub, neg_neg])).congr ?_
    intro x _
    simp only [he, ← integral_factor, f, phase, pairZ_neg_left]
    congr 1
    funext s
    rw [mul_left_comm, ← KC.phase_add, add_comm, ← sub_eq_add_neg]
  refine attain (lifts_grad h ξ) ?_
  intro p hp
  obtain ⟨b, hb, hw'⟩ := hw0.zoom_in lf
    ((Price.mon (-p)).mono (neg_nonneg.mpr hp.le))
  rw [smul_zero] at hw'
  -- Zoom center also near the annulus.
  have he : ExactPrice 0 b.2 ∧ 0 < b.2 := by
    obtain ⟨x, hx, hx'⟩ := hw'.exists_ne
    have := hs _ (left_ne_zero_of_mul hx')
    rw [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
    zprice +sign [this.1, hb.2, hp, hx.2]
  have hm x (hx : x ∈ tile (B)) : Price 0 (b + mon (-p) • x) := by
    zprice [mem_tile.mp hb, mem_tile.mp hx, hp]
  have hq : Quiet (fun x : B => g (b + mon (-p) • x).2) :=
    ⟨by zread [hg.lifts],
      hg.hol.comp (f := fun x => (b + mon (-p) • x).2)
        (.snd (.add (.const b) (.smul (.const (mon (-p))) .id)))
        (fun x hx => (hm x hx).2)⟩
  obtain ⟨x, hx, hx'⟩ := zoom_phase h ξ he.1 he.2
    (neg_pos.mpr hp) (.mon _) (WF.of_quiet_mul hw' hq)
  exact ⟨_, hm x hx, by zprice [hx']⟩

/-! ## From stationarity to the actual quadric -/

public theorem pairZ_transverse (x y : Transverse) : pairZ x y = x ⬝ᵥ y := by
  simp only [pairZ_pi, pairZ_k, dotProduct]

public theorem quad_expand (a : K) (x v : Axial) (t : K) :
    quad a (x + t • v) = quad a x + t * pairZ (qgrad a x) v + t^2 * quad a v := by
  simp only [quad, pairZ_prod, pairZ_transverse, pairZ_k, qgrad,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm v.2 x.2]
  karith

theorem axial_expansion (a r : K) (b : Axial) :
    Expansion (fun x => r * quad a (b + x)) (fun x => r • qgrad a (b + x)) where
  val := by unfold quad; zread
  grad := by unfold qgrad; zread
  expand x v := by
    refine ⟨r * quad a v, fun t => ?_⟩
    rw [← add_assoc, quad_expand, pairZ_smul_left]
    karith

-- Transverse rescaling when the normal multiplier is small.
-- If the old cone radius is not too small we copy that radius; the
-- rescaling then has to keep us in the tile even if that radius is large.

public theorem val_square (z : Transverse) :
    valZ (z ⬝ᵥ z) = valZ z + valZ z := by
  rw [← pairZ_transverse, val_pair_self]

theorem rescale {z z₀ : Transverse} (hz : Price 0 (z-z₀))
    {w : K} (hw : High 0 w) (hz' : z ≠ 0) :
    ∃ k : K, valZ k ≤ valZ w ∧ Price 0 (k • z - z₀) ∧
      (k^2 * (z ⬝ᵥ z) = z₀ ⬝ᵥ z₀ ∨
       (k = w ∧ valZ (k^2 * (z ⬝ᵥ z)) ≤ valZ (z₀ ⬝ᵥ z₀))) := by
  rcases le_or_gt (valZ (w^2 * (z ⬝ᵥ z))) (valZ (z₀ ⬝ᵥ z₀)) with h|h
  · refine ⟨w, le_rfl, ?_, .inr ⟨rfl, h⟩⟩
    zprice [hw, hz, h, val_square z, val_square z₀]
  have hn : z ⬝ᵥ z ≠ 0 := by zprice [val_square z, hz']
  have pos (x : Transverse) : 0 ≤ x ⬝ᵥ x := by
    rw [← pairZ_transverse]
    exact pairZ_self_nonneg _
  let k := K.sqrt ((z₀ ⬝ᵥ z₀) / (z ⬝ᵥ z))
  have hk : 0 ≤ k := K.sqrt_nonneg _
  have he : k^2 * (z ⬝ᵥ z) = z₀ ⬝ᵥ z₀ := by
    unfold k
    rw [K.sq_sqrt (div_nonneg (pos _) (pos _)), div_mul_cancel₀ _ hn]
  refine ⟨k, by zprice [he, h], ?_, .inl he⟩
  by_cases hp : Price 0 z
  · zprice [val_square z, val_square z₀, he, hp, hz]
  have hd : (1-k) * (1+k) * (z ⬝ᵥ z) = (z-z₀) ⬝ᵥ (z+z₀) := by
    rw [sub_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm z₀ z]
    karith [he]
  have h1 : valZ (1+k) ≤ 0 := by zprice +sign [hk]
  rw [show k • z - z₀ = z-z₀ - (1-k) • z by kmodule K]
  apply hz.sub
  zprice [hd, h1, val_square z, hp, hz]

-- When we take the smaller-radius case of rescale, our
-- candidate second coordinate is actually Price 0, by absorption.

theorem absorption {u v u₀ v₀ v' S b : K}
    (hu : High 0 (b*u)) (hu₀ : High 0 (b*u₀)) (hne : u₀ ≠ 0)
    (hv : Price 0 (v-v₀))
    (hr : Price 0 (b*(u*v - S)))
    (he : u₀*v' = (b*u₀)^2 * S)
    (h : valZ ((b*u₀)^2 * S) ≤ valZ (u₀*v₀)) :
    Price 0 (v'-v₀) := by
  have h1 : valZ v' ≤ valZ v₀ := by zprice [he, h, hne]
  have h2 : v' = (b*u₀) * ((b*u)*v - b*(u*v - S)) :=
    mul_left_cancel₀ hne (by karith [he])
  zprice [hr, hv, hu, hu₀, h1, h2]

def Corrects (a b : K) (x : Axial) : Prop :=
  ∃ y, Price 0 (y - x) ∧ quad a y = 0 ∧
    ∃ t : K, Price 0 (b • qgrad a x - t • qgrad a y)

-- Large second normal component: simply correct
-- the second position coordinate.

theorem correct_large {a b u v : K} {z : Transverse}
    (hu : ¬Price 0 u) (hb : ¬High 0 (b*u))
    (hr : Price 0 (b*(u*v - a * (z ⬝ᵥ z)))) :
    Corrects a b ((u,v),z) := by
  have hn : u ≠ 0 := by zprice [hu]
  let v' := a * (z ⬝ᵥ z) / u
  have he : u*v' = a * (z ⬝ᵥ z) := mul_div_cancel₀ _ hn
  rw [← he, ← mul_sub] at hr
  refine ⟨((u,v'),z), ?_, sub_eq_zero.mpr he, b, ?_⟩
  · change Price 0 ((u-u,v'-v), z-z)
    rw [sub_self, sub_self]
    zprice [hr, hb]
  · rw [← smul_sub]
    let w := (-2*a) • z
    change Price 0 (b • ((v-v', u-u), w-w))
    rw [sub_self, sub_self]
    zprice [hr, hu]

-- We now consider a small second normal component. With first
-- position coordinate large and dominant, the target conormal
-- is then purely transverse modulo Price 0.

theorem correct_left {a b u v u₀ v₀ : K} {z z₀ : Transverse}
    (hu₀ : ¬Price 0 u₀) (hdom : valZ u₀ ≤ valZ v₀)
    (hx : u₀*v₀ = a * (z₀ ⬝ᵥ z₀))
    (hu : Price 0 (u-u₀)) (hv : Price 0 (v-v₀)) (hz : Price 0 (z-z₀))
    (hr : Price 0 (b*(u*v - a * (z ⬝ᵥ z)))) :
    Corrects a b ((u,v),z) := by
  by_cases hb : High 0 (b*u)
  swap
  · exact correct_large (by zprice [hu, hu₀]) hb hr
  have hn : u₀ ≠ 0 := by zprice [hu₀]
  have hb' : High 0 (b*u₀) := by zprice [hu₀, hu, hb]
  have hb'' : Price 0 (b*v) := by zprice [hdom, hv, hb', hu₀]
  by_cases h0 : b = 0 ∨ z = 0
  · refine ⟨((u₀,v₀),z₀), ?_, sub_eq_zero.mpr hx, 0, ?_⟩
    · change Price 0 ((u₀-u,v₀-v),z₀-z)
      zprice [hu, hv, hz]
    · rw [zero_smul, sub_zero]
      change Price 0 ((b*v,b*u), b • (-2*a) • z)
      zprice [hb, hb'', h0]
  obtain ⟨bne, zne⟩ := not_or.mp h0
  obtain ⟨k, hk, hkz, hradius⟩ := rescale hz hb' zne
  have kne : k ≠ 0 := by zprice [hk, bne, hn]
  let v' := a * (k^2 * (z ⬝ᵥ z)) / u₀
  have he : u₀*v' = a * (k^2 * (z ⬝ᵥ z)) := mul_div_cancel₀ _ hn
  have hv' : Price 0 (v'-v₀) := by
    rcases hradius with e|⟨rfl,h⟩
    · rw [e, ← hx] at he
      rw [mul_left_cancel₀ hn he, sub_self]; exact .zero
    · refine absorption hb hb' hn hv hr (he.trans (mul_left_comm ..)) ?_
      rw [hx, mul_left_comm ((b*u₀)^2)]
      zprice [h]
  let t := b / k
  have htu : Price 0 (t*u₀) := by unfold t; zprice [hk, kne]
  have htv : Price 0 (t*v') := by zprice [htu, hv', hdom, hu₀]
  have htz : b • (-2*a) • z = t • (-2*a) • k • z := by
    have e : t*k = b := div_mul_cancel₀ _ kne
    kmodule K [e * ((-2*a) • z)]
  refine ⟨((u₀,v'),k • z), ?_, ?_, t, ?_⟩
  · change Price 0 ((u₀-u,v'-v),k • z-z)
    rw [← sub_add_sub_cancel v' v₀ v, ← sub_add_sub_cancel (k • z) z₀ z]
    zprice [hu, hv', hv, hkz, hz]
  · unfold quad
    dsimp only
    rw [he, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    karith
  · change Price 0 ((b*v-t*v',b*u-t*u₀), b • (-2*a) • z - t • (-2*a) • k • z)
    rw [htz, sub_self]
    exact ⟨⟨hb''.sub htv, hb.price.sub htu⟩, Price.zero⟩

theorem correct {a b} {x y : Axial}
    (hx : quad a x = 0) (h : ¬Price 0 x.1)
    (hy : Price 0 (y - x))
    (hr : Price 0 (b * quad a y)) :
    Corrects a b y := by
  rcases x with ⟨⟨u₀,v₀⟩,z₀⟩
  rcases y with ⟨⟨u,v⟩,z⟩
  simp only [quad, sub_eq_zero] at hx hr
  dsimp only at h
  rcases le_total (valZ u₀) (valZ v₀) with he|he
  · exact correct_left (by zprice [h, he]) he hx hy.1.1 hy.1.2 hy.2 hr
  rw [mul_comm u₀] at hx
  rw [mul_comm u] at hr
  obtain ⟨⟨⟨j,i⟩,w⟩, h1, h2, t, h3⟩ :=
    correct_left (by zprice [h, he]) he hx hy.1.2 hy.1.1 hy.2 hr
  refine ⟨((i,j),w), ⟨⟨h1.1.2,h1.1.1⟩,h1.2⟩, ?_, t, ⟨⟨h3.1.2,h3.1.1⟩,h3.2⟩⟩
  simpa only [quad, mul_comm j i] using h2

end Wigner

open Wigner

/-- When the cone (quadric zero set) crosses a tile where one of
    the two longitudinal coordinates is dominant and large, an annular
    multiplier in the defining function has wavefront only at the
    conormals (modulo price zero). An important point is the normal can
    be taken at an actual cone point within the tile. -/
public theorem Profile.normal [LocalTheory] [IntegrationTheory] [GenericTheory]
    [ArcTheory] [ElemTheory] [Zoom] {ψ a r} {b x ξ : Axial}
    (hp : Profile ψ) (hxb : Price 0 (x - b)) (hx : quad a x = 0) (h : ¬Price 0 x.1)
    (hw : WF (fun t => ψ (r * quad a (b + t))) ξ) :
    ∃ y, Price 0 (y - b) ∧ quad a y = 0 ∧ ∃ s : K, Price 0 (ξ - s • qgrad a y) := by
  obtain ⟨⟨u,s⟩, ⟨hu, hs⟩, hg⟩ := stationary hp (axial_expansion a r b) hw
  dsimp only at hu hs
  change Price 0 (s • r • qgrad a (b + u) - ξ, r * quad a (b + u)) at hg
  rw [smul_smul] at hg
  have hr : Price 0 ((s*r) * quad a (b+u)) := by
    rw [mul_assoc]
    zprice [hs, hg]
  have hd : Price 0 (b + u - x) := by
    rw [add_comm b, add_sub_assoc]
    zprice [hu, hxb]
  obtain ⟨y, hy, he, t, ht⟩ := correct hx h hd hr
  refine ⟨y, ?_, he, t, ?_⟩
  · rw [← sub_add_sub_cancel y (b + u) b, add_sub_cancel_left]
    exact hy.add hu
  · rw [← sub_add_sub_cancel ξ ((s*r) • qgrad a (b + u))]
    zprice [hg, ht]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Cone
