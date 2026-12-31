module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums.Bundle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear

/-!
# Yang-Mills at the wall

Here we work on discs centred at (or equivalently, meeting) the wall.
`u =ₑ v` means equality on the wall; this is precisely reduction mod `depth`.
We use that every section has a unique expansion
`u = takeEdge u + depth * rho u`,
where the first term is constant on normals.

One application is the order filtration, equivalently given by vanishing
of normal jets. Another is to the Yang-Mills Cauchy constraints.

In a prepared `Score`, the connection field A vanishes on the wall, with
inward normal derivative β determined by a symmetric tangential stress τ.
(Here and below we only impose conditions on τ on the wall; all fields
are extended holomorphically on our discs.) The normal current Jₙ is
minus the tangential divergence of β. Computing Jₙ on X and E shows that
it measures exactly the trace and divergence of τ. This explicit formula
works for both exact and approximate constraints.

For TT stress one gets zero data for the subsidiary quantities
modulo defects, using in particular the Ward identity from `Bundle`.
The proof is "off shell": it doesn't assume the wave equation.
We track the defects explicitly, including the normal derivatives of
gauge and tone on the wall, for use with test ideals.

We then read out τ from the metric cubic when the reduced wave vanishes
to sufficient order; again this is explicit modulo defects. Finally
we explain how to apply these calculations to families at the wall
and complete the proof of `Drums.Theory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums

open scoped TensorLinear

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK Cal Site
open scoped Matrix Accounting

variable [Zoom] {S : Site}

class Edge (S : Site) : Prop where
  width (o : S.Obj) : 0 ≤ S.width o
  high (o : S.Obj) : High (S.width o) (z (S.center o))

def foot (x : KV 4) := x + (-z x) • (-dr x)

theorem foot_on {x} (h : z x = 0) : foot x = x := by simp [foot,h]

namespace Edge
variable [Edge S] [AxK.Theory] {o : S.Obj} {x : KV 4} (h : x ∈ S.discAt o)
include h

theorem high' : High (S.width o) (z x) := by
  simpa only [sub_add_cancel] using (z_high h).add (high o)

theorem around : x ∈ Around := (high' h).mono (width o)

theorem low : Low (S.width o) (srad x) := (around_low (around h)).mono (width o)

omit [Edge S] in
theorem slide {t : K} (ht : High (S.width o) t) :
    x + t • (-dr x) ∈ S.discAt o := by
  change High _ (_ - S.center o)
  rw [add_sub_right_comm]
  refine High.add h ?_
  simpa only [add_zero] using ht.smul_price (price_dr x).neg

theorem shift {t : K} (ht : High (S.width o) t) :
    z (x + t • (-dr x)) = z x + t ∧ dr (x + t • (-dr x)) = dr x := by
  have hn := (low h).ne_zero
  have hp : 0 < srad x - t :=
    sub_pos.mpr (by simpa only [abs_of_nonneg (srad_nonneg x)]
      using (le_abs_self t).trans_lt (ht.abs_lt (low h)))
  have e : ksp (x + t • (-dr x)) = (srad x - t) • sdir x := by
    rw [sub_smul, sdir, smul_inv_smul₀ hn]
    ext
    simp [ksp, dr, sub_eq_add_neg]
  have e' : srad (x + t • (-dr x)) = srad x - t := by
    rw [srad, e, smul_dotProduct, dotProduct_smul, unit ((srad_nonneg _).lt_of_ne hn.symm),
      smul_eq_mul, smul_eq_mul, mul_one, ← sq, K.sqrt_sq hp.le]
  exact ⟨by unfold z; rw [e', sub_sub_eq_add_sub, add_sub_right_comm],
    by rw [dr, e', e, inv_smul_smul₀ hp.ne']; rfl⟩

theorem here : foot x ∈ S.discAt o := slide h (high' h).neg

theorem on : z (foot x) = 0 :=
  (shift h (high' h).neg).1.trans (add_neg_cancel _)

theorem constant {t : K} (ht : High (S.width o) t) : foot (x + t • (-dr x)) = foot x := by
  rw [foot, foot, (shift h ht).1, (shift h ht).2, add_assoc, ← add_smul, neg_add_rev,
    ← add_assoc, add_neg_cancel, zero_add]

omit h

theorem hol_z (o : S.Obj) : Hol z (S.discAt o) :=
  (Hol.const _).sub (hol_srad (low mem_disc_self))

theorem hol_n (o : S.Obj) : Hol (fun x => -dr x) (S.discAt o) :=
  (hol_dr (low mem_disc_self)).neg

theorem hol_foot (o : S.Obj) : Hol foot (S.discAt o) :=
  Hol.id.add ((hol_z o).neg.smul (hol_n o))

theorem hol_slope [ArcTheory] {f : KV 4 → K} (g : Hol f (S.discAt o)) :
    Hol (fun x => slopeZ f x (-dr x) (-z x)) (S.discAt o) := by
  let c := mon (S.width o)
  have hc : ExactPrice (S.width o) c := .mon _
  have ha : Hol (fun x => -z x / c) (S.discAt o) := by
    simp only [div_eq_mul_inv]
    exact (hol_z o).neg.mul (.const _)
  have hb : Hol (fun x => slopeZ f x (c • (-dr x)) (-z x / c)) (S.discAt o) := by
    refine g.hol_slopeZ.comp
      (Hol.id.pair (((Hol.const c).smul (hol_n o)).pair ha)) ?_
    intro y hy
    refine ⟨hy, ?_, ?_⟩
    · change Price _ (c • -dr y)
      simpa only [add_zero] using hc.price.smul (price_dr y).neg
    · change High 0 _
      simpa only [sub_self] using (high' hy).neg.div hc.low
  exact ((Hol.const c⁻¹).smul hb).congr fun _ hx =>
    ((holAt_of_hol g hx).slope_scale _ hc.low.ne_zero _).symm

end Edge

namespace Site

/-- Equality on the wall. -/
def Along (u v : S.R) : Prop :=
  ∀ p : S.Point, z p.x = 0 → p.ev u = p.ev v

scoped infix:50 " =ₑ " => Along

variable {u v w : S.R}

theorem Along.read (h : u =ₑ v) (p : S.Point) (hp : z p.x = 0) :
    p.ev u = p.ev v := h p hp

theorem Along.of_eq (h : u = v) : u =ₑ v := fun p _ => congrArg p.ev h
theorem Along.symm (h : u =ₑ v) : v =ₑ u := fun p hp => (h p hp).symm
theorem Along.trans (h : u =ₑ v) (g : v =ₑ w) : u =ₑ w := fun p hp => (h p hp).trans (g p hp)

variable [Edge S] [AxK.Theory]

def Point.root (p : S.Point) : S.Point := ⟨_, _, Edge.here p.mem⟩

theorem Point.root_on {p : S.Point} (h : z p.x = 0) : p.root = p := by
  rcases p with ⟨o,x,hx⟩
  simpa only [root] using congr_point (o := o) (foot_on h) (hx := Edge.here hx) (hy := hx)
where
  congr_point {o : S.Obj} {x y} (h : x = y) {hx hy} :
      Point.mk o x hx = Point.mk o y hy := by cases h; rfl

def takeEdge (u : S.R) : S.R := S.lift _
  (fun o => (u.hol o).comp (Edge.hol_foot o) (fun _ => Edge.here))

theorem ev_takeEdge (p : S.Point) (u) : p.ev (takeEdge u) = p.root.ev u :=
  (ev_lift ..).trans (u.rep _ p.root.mem).symm

theorem takeEdge_edge (u : S.R) : takeEdge u =ₑ u :=
  fun p hp => by rw [ev_takeEdge, Point.root_on hp]

theorem Along.trace_zero (h : u =ₑ 0) : takeEdge u = 0 :=
  ext fun p => by rw [ev_takeEdge, h p.root (Edge.on p.mem), map_zero, map_zero]

variable [ArcTheory]

/-- The shift on normal expansions; `u = takeEdge u + depth * rho u`. -/
def rho (u : S.R) : S.R := S.lift _ (fun o => Edge.hol_slope (u.hol o))

theorem ev_rho (p : S.Point) (u : S.R) :
    p.ev (rho u) = slopeZ (u.raw p.obj) p.x (-dr p.x) (-z p.x) := ev_lift ..

end Site

namespace Ground
variable (b : Ground S)

theorem ev_n (p : S.Point) (i) : p.ev (b.n i) = (-dr p.x) i := by
  rw [n, map_neg, ev_radial]; rfl

theorem depth_edge : b.depth =ₑ 0 := by
  intro p hp; rw [map_zero, b.ev_depth, hp]

variable [ArcTheory]

def Nd (u : S.R) : S.R := ∑ i, b.n i * ∂[i] u

theorem rep_Nd {o u f} (h : Rep o u f) :
    Rep o (b.Nd u) (fun x => difZ f x (-dr x)) := by
  intro x hx
  dsimp only
  rw [Nd, map_sum, difZ_eq (h.holAt hx)]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, b.ev_n, h.diff i hx]; rfl

theorem Nd_zero : b.Nd 0 = 0 := by simp [Nd, diff_zero]

theorem Nd_add (u v) : b.Nd (u + v) = b.Nd u + b.Nd v := by
  simp [Nd, diff_add, mul_add, Finset.sum_add_distrib]

def NdHom : S.R →+ S.R := ⟨⟨b.Nd, b.Nd_zero⟩, b.Nd_add⟩

theorem Nd_sub (u v) : b.Nd (u - v) = b.Nd u - b.Nd v := map_sub b.NdHom ..

theorem Nd_mul (u v) : b.Nd (u * v) = b.Nd u * v + u * b.Nd v := by
  simp only [Nd, diff_mul]
  tensor_linear over ℚ

theorem Nd_depth : b.Nd b.depth = 1 := by
  simpa [Nd, d_depth, n] using b.radial_radial

variable {u v : S.R}

theorem cancel_depth (h : b.depth * u = b.depth * v) : u = v := by
  refine Site.ext fun p => ?_
  by_cases hz : p.ev b.depth = 0
  · simpa only [Nd_mul, Nd_depth, one_mul, map_add, map_mul, hz, zero_mul, add_zero]
      using congrArg (fun x => p.ev (b.Nd x)) h
  · exact mul_left_cancel₀ hz (by simpa only [map_mul] using congrArg p.ev h)

variable [Edge S] [AxK.Theory]

theorem rho_eq (u) : u = takeEdge u + b.depth * rho u := by
  refine Site.ext fun p => ?_
  rw [map_add, map_mul, ev_rho, ev_depth, ev_takeEdge]
  have e := smul_slopeZ (u.raw p.obj) p.x (-dr p.x) (-z p.x)
  rw [smul_eq_mul, neg_mul] at e
  change -_ = u.raw p.root.obj p.root.x - _ at e
  rw [← u.rep _ p.mem, ← u.rep _ p.root.mem] at e
  linear_combination e

theorem rho_exact (h : u =ₑ 0) : u = b.depth * rho u := by
  simpa only [h.trace_zero, zero_add] using b.rho_eq u

omit [ArcTheory] [Edge S] [AxK.Theory] in
theorem edge_depth (v) : b.depth * v =ₑ 0 := by
  intro p hp; rw [map_mul, b.depth_edge p hp, map_zero, zero_mul]

theorem rho_depth (v) : rho (b.depth * v) = v :=
  b.cancel_depth (b.rho_exact (b.edge_depth v)).symm

theorem rho_edge (u) : rho u =ₑ b.Nd u := by
  intro p hp
  rw [ev_rho, hp, neg_zero, slopeZ_zero]
  exact (b.rep_Nd (u.rep _) p.mem).symm

theorem tangential {u v} (h : u =ₑ v) (i) :
    ∂[i] u =ₑ ∂[i] v + b.n i * rho (u - v) := by
  have e : u - v =ₑ 0 := by intro p hp; rw [map_sub, h p hp, sub_self, map_zero]
  have g := congrArg (∂[i]) (b.rho_exact e)
  rw [diff_sub, diff_mul, d_depth, sub_eq_iff_eq_add'] at g
  intro p hp
  rw [g]
  simp only [map_add, map_mul, b.depth_edge p hp, map_zero, zero_mul, add_zero]

theorem tangential' (h : u =ₑ v) (i) :
    ∂[i] u =ₑ ∂[i] v + b.n i * (b.Nd u - b.Nd v) := by
  apply (b.tangential h i).trans
  intro p hp; simp only [← Nd_sub, map_add, map_mul, b.rho_edge _ p hp]

theorem Nd_takeEdge (u) : b.Nd (takeEdge u) = 0 := by
  refine Site.ext fun p => ?_
  have e : Rep p.obj (takeEdge u) (fun x => u.raw p.obj (foot x)) :=
    rep_lift ..
  rw [map_zero]
  refine (b.rep_Nd e p.mem).trans ?_
  dsimp only
  rw [← difZ_line]
  refine (difZ_congr ?_ _).trans (difZ_const (u.raw p.obj (foot p.x)) _ _)
  refine mem_nhdsZ.mpr ⟨S.width p.obj, fun t ht => ?_⟩
  change High _ (t - 0) at ht
  exact congrArg _ (Edge.constant p.mem (by simpa using ht))

end Ground

namespace Ground
variable [ArcTheory] (b : Ground S)

/-- Iterated normal derivative. -/
def jet : ℕ → S.R →+ S.R
  | 0 => AddMonoidHom.id _
  | m+1 => b.NdHom.comp (jet m)

theorem jet_zero (u) : b.jet 0 u = u := by rw [jet]; rfl

theorem jet_succ (m u) : b.jet (m+1) u = b.Nd (b.jet m u) := by rw [jet]; rfl

theorem jet_one (u) : b.jet 1 u = b.Nd u := by rw [jet_succ, jet_zero]

theorem jet_mul_const (m u v) (h : b.Nd u = 0) :
    b.jet m (u * v) = u * b.jet m v := by
  induction m with
  | zero => rw [jet_zero, jet_zero]
  | succ m ih => rw [jet_succ, jet_succ, ih, Nd_mul, h, zero_mul, zero_add]

theorem jet_depth_smul (m u) :
    b.jet (m+1) (b.depth * u) = (m+1 : ℕ) • b.jet m u + b.depth * b.jet (m+1) u := by
  induction m with
  | zero => rw [jet_one, jet_one, Nd_mul, Nd_depth, one_mul, zero_add, one_smul, jet_zero]
  | succ m ih =>
    rw [jet_succ, ih, Nd_add, Nd_mul, Nd_depth, one_mul]
    have e : ∀ k : ℕ, b.Nd (k • b.jet m u) = k • b.jet (m+1) u :=
      fun k => by rw [jet_succ]; exact map_nsmul b.NdHom ..
    rw [e, ← jet_succ, add_smul (m+1), one_smul, ← add_assoc]

theorem jet_depth (m u) :
    b.jet (m+1) (b.depth * u) =ₑ ((m : S.R) + 1) * b.jet m u := by
  intro p hp
  rw [b.jet_depth_smul, map_add, map_mul _ b.depth, b.depth_edge p hp, map_zero,
    zero_mul, add_zero, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

theorem jet_depth_zero (m u) :
    b.jet (m+1) (b.depth * u) =ₑ 0 ↔ b.jet m u =ₑ 0 := by
  have e {p : S.Point} (hp : z p.x = 0) :
      p.ev (b.jet (m+1) (b.depth * u)) = p.ev 0 ↔ p.ev (b.jet m u) = p.ev 0 := by
    have g : (m : K) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
    rw [b.jet_depth m u p hp, map_zero, map_mul, map_add, map_one, map_natCast,
      mul_eq_zero, or_iff_right g]
  exact ⟨fun h p hp => (e hp).mp (h p hp), fun h p hp => (e hp).mpr (h p hp)⟩

variable [Edge S] [AxK.Theory]

theorem rep_jet {o u f} (h : Rep o u f) (m) :
    Rep o (b.jet m u) (fun x => iterZ m f x (fun _ => -dr x)) := by
  induction m with
  | zero => simpa only [jet_zero, iterZ_zero] using h
  | succ m ih =>
    rw [jet_succ]
    intro x hx
    refine (b.rep_Nd ih hx).trans ?_
    dsimp only
    rw [iterZ_succ]
    refine difZ_line.symm.trans ((difZ_congr ?_ _).trans difZ_line)
    refine mem_nhdsZ.mpr ⟨S.width o, fun t ht => ?_⟩
    change High _ (t - 0) at ht
    rw [sub_zero] at ht
    change iterZ m f _ _ = iterZ m f _ _
    rw [(Edge.shift hx ht).2]

theorem ev_jet2 {ι κ : Type} [Finite ι] [Finite κ]
    (f : S.Obj → KV 4 → ι → κ → K) {u : ι → κ → S.R}
    (e : ∀ (p : S.Point) i j, p.ev (u i j) = f p.obj p.x i j) (m) (p : S.Point) (i j) :
    p.ev (b.jet m (u i j)) = iterZ m (f p.obj) p.x (fun _ => -dr p.x) i j :=
  let h : Rep p.obj (u i j) (fun x => f p.obj x i j) := fun _ _ => e _ i j
  let L : (ι → κ → K) →ₗ[K] K :=
    (LinearMap.proj j : (κ → K) →ₗ[K] K).comp (LinearMap.proj i)
  (b.rep_jet h m p.mem).trans
    ((holAt_of_hol (hol2 f e _) p.mem).iterZ_linear L m _)

end Ground

namespace Ground
variable (b : Ground S)

/-- Order filtration (cost is minus the vanishing order). -/
def ord : Scale ℤ S.R where
  cost n u := b.depth ^ (-n).toNat ∣ u
  zero := dvd_zero _
  add := dvd_add
  neg := dvd_neg.mpr
  mono h le := (pow_dvd_pow _ (by omega)).trans h
  rat _ := by simp
  mul {n _ m _} h k := by
    refine (pow_dvd_pow _ (show (-(n+m)).toNat ≤ (-n).toNat + (-m).toNat by omega)).trans ?_
    rw [pow_add]
    exact mul_dvd_mul h k

theorem ord_nat (m : ℕ) (u) : b.ord.cost (-m) u ↔ b.depth ^ m ∣ u := by
  change b.depth ^ (- - (m : ℤ)).toNat ∣ u ↔ _
  rw [neg_neg, Int.toNat_natCast]

theorem ord_free (u) : b.ord.cost 0 u :=
  (b.ord_nat 0 _).mpr (by simp)

theorem ord_of_nonneg {n : ℤ} (hn : 0 ≤ n) (u) : b.ord.cost n u :=
  b.ord.mono (b.ord_free u) hn

theorem ord_one (u) : b.ord.cost (-1) u ↔ b.depth ∣ u := by
  simpa only [Nat.cast_one, pow_one] using b.ord_nat 1 u

theorem ord_depth : b.ord.cost (-1) b.depth := (b.ord_one _).mpr (dvd_refl _)

variable {u : S.R} {n : ℤ}

theorem factor_ord (h : b.ord.cost n u) (hn : n ≤ -1) :
    ∃ v, u = b.depth * v ∧ b.ord.cost (n+1) v := by
  obtain ⟨w,e⟩ := h
  rw [show (-n).toNat = (-(n+1)).toNat+1 by omega, pow_succ', mul_assoc] at e
  exact ⟨_, e, dvd_mul_right _ _⟩

theorem edge_ord (h : b.ord.cost n u) (hn : n ≤ -1) : u =ₑ 0 := by
  obtain ⟨v, rfl, _⟩ := b.factor_ord h hn
  exact b.edge_depth _

variable [ArcTheory]

theorem cancel_ord (h : b.ord.cost n (b.depth * u)) : b.ord.cost (n+1) u := by
  rcases le_total n (-1) with hn | hn
  · obtain ⟨v,e,hv⟩ := b.factor_ord h hn
    rwa [b.cancel_depth e]
  · exact b.ord_of_nonneg (by omega) _

theorem ord_diff (i n u) (h : b.ord.cost n u) :
    b.ord.cost (n+1) (∂[i] u) := by
  induction k : (-n).toNat generalizing n u with
  | zero => exact b.ord_of_nonneg (by omega) _
  | succ m ih =>
    obtain ⟨v,rfl,g⟩ := b.factor_ord h (by omega)
    rw [diff_mul]
    apply b.ord.add
    · exact b.ord.mono (b.ord.mul (b.ord_free _) g) (by omega)
    · exact b.ord.mono (b.ord.mul b.ord_depth (ih _ _ g (by omega))) (by omega)

variable [Edge S] [AxK.Theory]

theorem ord_rho (n u) (h : b.ord.cost n u) : b.ord.cost (n+1) (rho u) := by
  rcases le_total n (-1) with hn | hn
  · obtain ⟨v,rfl,g⟩ := b.factor_ord h hn
    rwa [rho_depth]
  · exact b.ord_of_nonneg (by omega) _

theorem ord_edge (h : u =ₑ 0) : b.ord.cost (-1) u :=
  (b.ord_one _).mpr ⟨_, b.rho_exact h⟩

theorem ord_jet (m : ℕ) (u) :
    b.ord.cost (-m) u ↔ ∀ k < m, b.jet k u =ₑ 0 := by
  induction m generalizing u with
  | zero => exact ⟨fun _ => by simp, fun _ => b.ord_free _⟩
  | succ m ih =>
    constructor
    · intro h k hk
      cases k with
      | zero => rw [jet_zero]; exact b.edge_ord h (by omega)
      | succ k =>
        obtain ⟨v,rfl,g⟩ := b.factor_ord h (by omega)
        exact (b.jet_depth_zero ..).mpr
          ((ih v).mp (b.ord.mono g (by omega)) k (by omega))
    · intro h
      have e := h 0 (by omega)
      rw [jet_zero] at e
      obtain ⟨v,ev⟩ := (b.ord_one _).mp (b.ord_edge e)
      subst u
      have g := (ih v).mpr fun k hk => (b.jet_depth_zero ..).mp (h _ (by omega))
      exact b.ord.mono (b.ord.mul b.ord_depth g) (by omega)

theorem ord_two (u) :
    b.ord.cost (-2) u ↔ u =ₑ 0 ∧ b.Nd u =ₑ 0 := by
  simpa only [Nat.cast_ofNat, Nat.forall_lt_succ_right, Nat.not_lt_zero, IsEmpty.forall_iff,
    implies_true, true_and, jet_zero, jet_one] using b.ord_jet 2 u

end Ground

end
end

section
namespace Site

open Lean Meta Elab Tactic

meta section

def pass (names : Array Name) : MetaM Simp.Context := do
  let lemmas ← names.foldlM (fun s n => s.addConst n (post := false)) ({} : SimpTheorems)
  Simp.mkContext (config := {singlePass := true}) (simpTheorems := #[lemmas])

def ds : Array Name :=
  #[``diff_zero, ``diff_one, ``diff_ofNat, ``diff_coeff, ``diff_neg,
    ``diff_add, ``diff_sub, ``diff_mul, ``diff_sum, ``diff_delta]

def maps : Array Name :=
  #[``Point.zero, ``Point.one, ``Point.numeral, ``Point.coeff,
    ``Point.neg, ``Point.add, ``Point.sub, ``Point.mul, ``Point.sum, ``Point.pow,
    ``Point.ev_ite]

def closeVars (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasMVar then throwError "unexpected metavariable: {e}"
  return e

def tangent (b pr : Expr) : MetaM Expr := do
  forallTelescope (← inferType pr) fun xs _ => do
    let e ← mkAppM ``Ground.tangential #[b, mkAppN pr xs]
    let ctx ← pass ds
    mkLambdaFVars xs (← simpType (fun t => Prod.fst <$> simp t ctx) e)

/-- Evaluate an identity (bulk or edge) at an edge point. -/
def readAt (ctx : Simp.Context) (p hp pr : Expr) : MetaM Expr := do
  forallTelescope (← inferType pr) fun xs e => do
    let pr := mkAppN pr xs
    let pr ← if e.isAppOf ``Along then pure pr else mkAppM ``Along.of_eq #[pr]
    let pr ← mkAppM ``Along.read #[pr, p, hp]
    mkLambdaFVars xs (← simpType (fun t => Prod.fst <$> simp t ctx) pr)

public section

/-- Differentiate tangentially. Adds an unspecified normal correction. -/
scoped syntax "tang% " term:max term : term
elab_rules : term
| `(tang% $b $pr) => do
  let b ← closeVars (← Term.withSynthesize <| Term.elabTerm b none)
  let pr ← closeVars (← Term.withSynthesize <| Term.elabTerm pr none)
  tangent b pr

open TensorLinear

/-- Prove an identity on the edge. Evaluates all rules there
and applies `tensor_linear over ℚ`. -/
scoped syntax "edge_linear" (&" degree " num)? " [" triggerRule,* "]" : tactic
elab_rules : tactic
| `(tactic| edge_linear $[degree $d]? [$rs,*]) => do
    let (p, g) ← (← getMainGoal).intro1
    let (hp, g) ← g.intro1
    g.withContext do
      let ctx ← pass maps
      let rules ← rs.getElems.mapM fun r => do
        let `(triggerRule| $pr $[=> [$ts,*]]?) := r | throwUnsupportedSyntax
        let e ← closeVars (← elabTerm pr none)
        let rule ← Term.exprToSyntax (← readAt ctx (.fvar p) (.fvar hp) e)
        `(triggerRule| $rule $[=> [$ts,*]]?)
      let (g?, _) ← simpTarget g ctx (mayCloseGoal := false)
      replaceMainGoal g?.toList
      if g?.isSome then
        evalTactic (← `(tactic| tensor_linear over ℚ $[degree $d]? [$rules,*]))

end
end
end Site
end

@[expose] public section
noncomputable section

open ZoomCalc AxK Cal Site
open scoped Matrix Accounting

variable [Zoom] {S : Site}

namespace Ground
variable (b : Ground S)

theorem wall_Ω : b.Ω =ₑ 0 := by
  intro p hp
  rw [map_zero, b.ev_Ω, omega, ← sub_eq_zero.mp hp, K.cos_pi_div_two]

theorem wall_sn : b.sn =ₑ 1 := by
  intro p hp
  rw [map_one, b.ev_sn, ← sub_eq_zero.mp hp, K.sin_pi_div_two]

theorem wall_En (a) : ∑ i, b.n i * b.E i a =ₑ 0 := by
  edge_linear [b.En, b.wall_Ω]

theorem wall_q (i) : b.q i =ₑ b.n i := by
  edge_linear [formula% b.q, formula% b.n, b.wall_sn]

theorem wall_σ : b.σ =ₑ 0 := by
  edge_linear [formula% b.σ, b.wall_Ω]

theorem wall_XX : ip[b; b.X, b.X] =ₑ 0 := by
  edge_linear [b.XX, b.wall_Ω]

theorem wall_XU : ip[b; b.X, b.U] =ₑ 1 := by
  edge_linear [b.XU, b.wall_Ω]

theorem wall_EX (i) : ip[b; b.E i, b.X] =ₑ 0 := by
  edge_linear [b.EX, b.wall_Ω]

theorem wall_EU (i) : ip[b; b.E i, b.U] =ₑ 0 := by
  edge_linear [b.EU, b.wall_σ]

theorem wall_EE (i j) : ip[b; b.E i, b.E j] =ₑ b.blank i j - b.n i * b.n j := by
  edge_linear [b.EE, b.wall_q]

theorem P_n (a c) : ∑ i, b.n i * b.P i a c = 0 := by
  tensor_linear over ℚ [formula% b.P, formula% b.n, b.clock_radial]

section

variable [ArcTheory] [ZoomTheory]

theorem wall_dn (i j) : b.dn i j =ₑ 0 := by
  edge_linear [b.dn_eq, b.wall_Ω]

theorem wall_shape (i j) : b.shape i j =ₑ 0 := by
  edge_linear [b.shape_dn, b.wall_dn]

theorem wall_dn_low (i j) : ∂[i] (b.n j) =ₑ ∑ k, b.lc k i j * b.n k := by
  edge_linear [formula% b.dn => [1], b.wall_dn]

theorem wall_dn_high (i j) : ∂[i] (b.n j) =ₑ -∑ k, b.lc j i k * b.n k := by
  edge_linear [formula% b.shape => [1], b.wall_shape]

end

/-- Tangential inverse. -/
def proj (i j) := b.inv i j - b.n i * b.n j

theorem inv_proj (i j) : b.inv i j = b.proj i j + b.n i * b.n j := by
  tensor_linear over ℚ [formula% b.proj]

theorem proj_sym (i j) : b.proj i j = b.proj j i := by
  tensor_linear over ℚ [formula% b.proj, b.inv_sym]

theorem proj_n (i) : ∑ j, b.proj i j * b.n j = 0 := by
  tensor_linear over ℚ [formula% b.proj, b.inv_n, b.n_n]

theorem proj_blank (i j) : ∑ k, b.blank i k * b.proj j k = δ[i,j] - b.n i * b.n j := by
  tensor_linear over ℚ [formula% b.proj, b.blank_inv, b.blank_n]

theorem proj_trace : ∑ i, ∑ j, b.blank i j * b.proj i j = 3 := by
  tensor_linear over ℚ [b.proj_blank, b.n_n]

theorem ev_proj (p : S.Point) (i j) : p.ev (b.proj i j) = (b.d p.obj).tangential p.x i j := by
  reading [proj, b.ev_inv, b.ev_n, Drum.tangential, neg_mul_neg]

theorem lc_formula [ArcTheory] (k i j) :
    b.lc k i j =
      ½ * ∑ p, b.inv k p *
        (∂[i] (b.blank j p) + ∂[j] (b.blank i p) - ∂[p] (b.blank i j)) := rfl

theorem diff_edge [ArcTheory] [Edge S] [AxK.Theory] {u} (h : u =ₑ 0) (i) :
    ∂[i] u =ₑ b.n i * b.Nd u := by
  simpa only [diff_zero, b.Nd_zero, sub_zero, zero_add] using b.tangential' h i

end Ground

theorem Studio.u_diff (s : Studio S) (i j) :
    s.u i j - s.inv i j =
      -∑ k, ∑ l, s.inv i k * s.u j l * (s.g k l - s.blank k l) := by
  tensor_linear over ℚ [s.gu, s.u_sym, s.inv_sym, s.blank_inv, s.blank_sym]

/-! ## The Cauchy condition on the edge -/

structure Score (S : Site) extends Studio S where
  τ : i4 → i4 → S.R

namespace Score
variable (s : Score S)

def t (i j) := (3 * ½) * s.τ i j

def ℓ (i a) := ∑ j, ∑ k, s.E j a * s.inv j k * s.t k i

/-- The prescribed slope X ∧ ℓᵢ. -/
def β (i a c) :=
  ∑ d, (s.X a * s.ℓ i d - s.ℓ i a * s.X d) * s.η d c

def traceT := ∑ i, ∑ j, s.inv i j * s.t j i

variable [ArcTheory]

def dtensor (i j k) :=
  ∂[i] (s.t j k) - ∑ p, (s.lc p i j * s.t p k + s.lc p i k * s.t j p)

def divT (k) := ∑ i, ∑ j, s.proj i j * s.dtensor i j k

structure Prepared : Prop where
  skilled : s.Skilled
  t_sym (i j) : s.t i j =ₑ s.t j i
  t_n (i) : ∑ j, s.t i j * s.n j =ₑ 0
  A (i a c) : s.A i a c =ₑ 0
  slope (i a c) : s.Nd (s.A i a c) =ₑ s.β i a c

structure TT : Prop extends s.Prepared where
  trace : s.traceT =ₑ 0
  div (i) : s.divT i =ₑ 0

def Shows (τ : S.Obj → KV 4 → Sq 4 K) : Prop :=
  ∀ (p : S.Point) i j, p.ev (s.τ i j) = τ p.obj p.x i j

namespace Shows
variable {s} {τ} (e : s.Shows τ)
include e
section
omit [ArcTheory]

theorem t (p : S.Point) (i j) : p.ev (s.t i j) = 3/2 * τ p.obj p.x i j := by
  rw [Score.t, map_mul, map_mul, map_ofNat, AlgHom.commutes, e]
  simp [div_eq_mul_inv]

theorem trace (p : S.Point) :
    p.ev s.traceT = 3/2 * (s.d p.obj).wallTrace (τ p.obj) p.x := by
  reading [traceT, e.t, s.ev_inv, Drum.wallTrace, Matrix.trace, Matrix.diag_apply]
  tensor_linear

end

theorem β (p : S.Point) (i a c) :
    p.ev (s.β i a c) = (s.d p.obj).slope p.x (τ p.obj p.x) i a c := by
  reading [Score.β, ℓ, e.t, s.ev_inv, s.ev_E, s.ev_X, s.ev_η, Drum.slope, Drum.wedge,
    Finset.sum_apply]
  tensor_linear

theorem dif (p : S.Point) (i j k) :
    p.ev (∂[i] (s.t j k)) = 3/2 * difZ (τ p.obj) p.x (Pi.single i 1) j k := by
  rw [Score.t, diff_mul, diff_mul, diff_coeff, diff_ofNat, zero_mul, mul_zero, zero_add,
    zero_mul, zero_add, map_mul, map_mul, map_ofNat, AlgHom.commutes, ev_diff2 τ e]
  simp [div_eq_mul_inv]
  rfl

theorem div (p : S.Point) (i) :
    p.ev (s.divT i) = 3/2 * (s.d p.obj).wallDiv (τ p.obj) p.x i := by
  reading [divT, dtensor, e.dif, e.t, s.ev_proj, s.ev_lc, Drum.wallDiv, Drum.nabla]
  tensor_linear

end Shows

variable [Edge S] [AxK.Theory]

/-- The first radial factor: A=zα. On the wall α is the prescribed slope β. -/
def α (i a c) := rho (s.A i a c)

def Dα := s.B s.α

theorem Dα_eq (i j a c) :
    s.Dα i j a c =
      ∂[i] (s.α j a c) + br[s.P i, s.α j; a,c] - ∑ k, s.lc k i j * s.α k a c := rfl

theorem Hessα_eq (i j k a c) :
    s.Hess s.α i j k a c =
      ∂[i] (s.Dα j k a c) + br[s.P i, s.Dα j k; a,c] -
        ∑ l, (s.lc l i j * s.Dα l k a c + s.lc l i k * s.Dα j l a c) := rfl

/-- The second radial factor: αX=zV. -/
def V (i a) := rho (∑ c, s.α i a c * s.X c)

def DV (i j a) :=
  ∂[i] (s.V j a) + (∑ c, s.P i a c * s.V j c) - ∑ k, s.lc k i j * s.V k a

def factor (i j) := ip[s; s.E i, s.V j] + ip[s; s.e j, s.V i]

namespace Prepared
variable {s} (h : s.Prepared)
include h

theorem A_eq (i a c) : s.A i a c = s.depth * s.α i a c := s.rho_exact (h.A i a c)

theorem α (i a c) : s.α i a c =ₑ s.β i a c :=
  (s.rho_edge _).trans (h.slope i a c)

section

omit [Edge S] [AxK.Theory]

theorem ℓ_n (a) : ∑ i, s.n i * s.ℓ i a =ₑ 0 := by
  edge_linear [formula% s.ℓ, h.t_n]

theorem ℓ_E (i j) : ip[s; s.ℓ i, s.E j] =ₑ s.t i j := by
  edge_linear
    [formula% s.ℓ, s.wall_EE, s.blank_sym, s.blank_inv, s.inv_sym, s.inv_n, h.t_sym, h.t_n]

theorem ℓ_proj (i a) : s.ℓ i a =ₑ ∑ j, ∑ k, s.proj j k * s.t i j * s.E k a := by
  edge_linear [formula% s.ℓ, formula% s.proj, s.inv_sym, h.t_sym, h.t_n]

end

theorem α_n (a c) : ∑ i, s.n i * s.α i a c =ₑ 0 := by
  edge_linear [h.α, formula% s.β, h.ℓ_n]

theorem α_X (i a) : ∑ c, s.α i a c * s.X c =ₑ 0 := by
  edge_linear [h.α, formula% s.β, formula% s.ℓ, s.wall_EX, s.wall_XX]

theorem α_U (i a) : ∑ c, s.α i a c * s.U c =ₑ -s.ℓ i a := by
  edge_linear [h.α, formula% s.β, formula% s.ℓ, s.wall_XU, s.wall_EU]

theorem α_E (i j a) : ∑ c, s.α i a c * s.E j c =ₑ s.t i j * s.X a := by
  edge_linear [h.α, formula% s.β, h.ℓ_E, s.wall_EX, s.η_sym]

theorem αX_eq (i a) : ∑ c, s.α i a c * s.X c = s.depth * s.V i a := s.rho_exact (h.α_X i a)

theorem DαX_eq (i j a) :
    ∑ c, s.Dα i j a c * s.X c =
      s.n i * s.V j a + s.depth * s.DV i j a - ∑ c, s.α j a c * s.E i c := by
  tensor_linear over ℚ [s.Dα_eq, dd% h.αX_eq, h.αX_eq, formula% s.DV, s.d_depth, s.toGround.d_X]

theorem B_eq (i j a c) : s.B s.A i j a c = s.n i * s.α j a c + s.depth * s.Dα i j a c := by
  tensor_linear over ℚ [formula% s.B s.A, s.Dα_eq, dd% h.A_eq, h.A_eq, s.d_depth]

theorem Hess_eq (i j k a c) :
    s.Hess s.A i j k a c =
      s.n i * s.Dα j k a c + s.n j * s.Dα i k a c +
      s.dn i j * s.α k a c + s.depth * s.Hess s.α i j k a c := by
  tensor_linear over ℚ
    [formula% s.Hess s.A, dd% h.B_eq, h.B_eq, s.Hessα_eq, s.Dα_eq => [1], formula% s.dn, s.d_depth]

theorem frame_eq (i a) : s.e i a = s.E i a + s.depth * (s.depth * s.V i a) := by
  tensor_linear over ℚ [s.e_eq, h.A_eq, h.αX_eq]

theorem metric_eq (i j) : s.g i j - s.blank i j = s.depth * (s.depth * s.factor i j) := by
  tensor_linear over ℚ [s.g_eq, formula% s.factor, h.frame_eq, s.EE, s.η_sym]

theorem e (i a) : s.e i a =ₑ s.E i a := by
  edge_linear [h.frame_eq, s.depth_edge]

theorem d_e (i j a) : ∂[i] (s.e j a) =ₑ ∂[i] (s.E j a) := by
  edge_linear [dd% h.frame_eq, s.depth_edge]

theorem g (i j) : s.g i j =ₑ s.blank i j := by
  edge_linear [h.metric_eq, s.depth_edge]

theorem d_g (i j k) : ∂[i] (s.g j k) =ₑ ∂[i] (s.blank j k) := by
  edge_linear [dd% h.metric_eq, s.depth_edge]

theorem u (i j) : s.u i j =ₑ s.inv i j := by
  edge_linear [s.u_diff, h.g]

theorem Γ (k i j) : s.Γ k i j =ₑ s.lc k i j := by
  edge_linear [s.Γ_eq, s.lc_formula, h.u, h.d_g]

theorem d_u (i j k) : ∂[i] (s.u j k) =ₑ ∂[i] (s.inv j k) := by
  edge_linear [s.d_u, s.d_inv, h.Γ, h.u]

theorem shift (k i j) : s.shift k i j =ₑ 0 := by
  edge_linear [formula% s.shift, h.Γ]

theorem d_A (i j a c) : ∂[i] (s.A j a c) =ₑ s.n i * s.α j a c := by
  edge_linear [dd% h.A_eq, s.d_depth, s.depth_edge]

theorem B (i j a c) : s.B s.A i j a c =ₑ s.n i * s.α j a c := by
  edge_linear [h.B_eq, s.depth_edge]

theorem div (a c) : s.div a c =ₑ 0 := by
  edge_linear [formula% s.div, h.B, h.u, s.inv_sym, s.inv_n, h.α_n]

theorem F (i j a c) : s.F i j a c =ₑ s.n i * s.α j a c - s.n j * s.α i a c := by
  edge_linear [formula% s.F, h.B, h.A]

variable [ZoomTheory]

theorem Hess (i j k a c) :
    s.Hess s.A i j k a c =ₑ
      s.n i * s.Dα j k a c + s.n j * s.Dα i k a c := by
  edge_linear [h.Hess_eq, s.depth_edge, s.wall_dn]

omit [ZoomTheory] in
theorem dF (i j k a c) : s.dF i j k a c =ₑ s.Hess s.A i j k a c - s.Hess s.A i k j a c := by
  edge_linear [s.dF_eq, h.A, h.shift]

/-! ### The normal component of the Yang-Mills current -/

theorem J_n (a c) : ∑ i, s.n i * s.J i a c =ₑ -∑ i, ∑ j, s.proj i j * s.Dα i j a c := by
  edge_linear [formula% s.J, h.u, h.dF, h.Hess, s.inv_sym, s.inv_n, s.n_n, formula% s.proj]

theorem J_X (a) : ∑ i, s.n i * ∑ c, s.J i a c * s.X c =ₑ s.traceT * s.X a := by
  edge_linear
    [h.J_n, h.DαX_eq, s.depth_edge, h.α_E, s.proj_sym, s.proj_n, formula% s.traceT, s.inv_proj,
     h.t_n, h.t_sym]

theorem Dα_E (l j k a) :
    ∑ i, s.proj l i * ∑ c, s.Dα i j a c * s.E k c =ₑ
      ∑ i, s.proj l i * (s.dtensor i j k * s.X a + s.t j k * s.E i a -
        s.blank i k * s.ℓ j a) := by
  edge_linear
    [s.Dα_eq, tang% s.toGround h.α_E, s.proj_n, h.α_E, h.α_U, h.α_X, s.d_E, s.toGround.d_X,
     formula% s.dtensor]

theorem J_E (j a) : ∑ i, s.n i * ∑ c, s.J i a c * s.E j c =ₑ -(s.divT j * s.X a) := by
  edge_linear
    [h.J_n, s.proj_sym, h.Dα_E, formula% s.divT, h.t_sym, h.ℓ_proj => [1], s.proj_blank,
     s.blank_sym, h.ℓ_n]

omit [ZoomTheory] in
theorem dt_proj (j) : ∑ i, ∑ k, s.proj i k * s.dtensor i j k =ₑ s.divT j := by
  edge_linear
    [formula% s.divT, formula% s.dtensor, tang% s.toGround h.t_sym, h.t_sym, s.proj_sym, s.proj_n]

theorem Dα_tr (j a) :
    ∑ i, ∑ k, s.inv i k * ∑ c, s.Dα i j a c * s.E k c =ₑ
      s.divT j * s.X a - 2 * s.ℓ j a := by
  edge_linear [s.inv_proj, s.wall_En, h.Dα_E, h.dt_proj, s.proj_sym, s.proj_trace, h.ℓ_proj => [1]]

theorem trace_J : s.traceT =ₑ ∑ i, s.n i * ip[s; (fun a => ∑ c, s.J i a c * s.X c), s.U] := by
  edge_linear [h.J_X, s.wall_XU]

theorem div_J (k) :
    s.divT k =ₑ -∑ i, s.n i * ip[s; (fun a => ∑ c, s.J i a c * s.E k c), s.U] := by
  edge_linear [h.J_E, s.wall_XU]

end Prepared
end Score

/-! The remaining column of a skew map is redundant. -/

namespace Ground
variable (b : Ground S)

theorem split_row (w : i5 → S.R) (c) :
    w c = ∑ a, b.η c a *
      ((∑ d, w d * b.X d) * b.U a + (∑ d, w d * b.U d) * b.X a +
          ∑ i, ∑ j, b.inv i j * (∑ d, w d * b.E i d) * b.E j a) := by
  tensor_linear over ℚ [b.splitFrame, b.η_η]

theorem sk_U (M : i5 → i5 → S.R) (h : ∀ a c, anti[b; M; a,c]) (a) :
    ∑ c, M a c * b.U c =
      -(ip[b; b.U, (fun c => ∑ d, M c d * b.X d)] * b.U a) -
        ∑ i, ∑ j, b.inv i j * ip[b; b.U, (fun c => ∑ d, M c d * b.E i d)] * b.E j a := by
  refine (b.expand (fun f => ∑ c, M f c * b.U c) 0 a).trans ?_
  tensor_linear over ℚ [h, b.η_sym]

theorem Nd_anti [ArcTheory] {u v} (h : u = -v) : b.Nd u = -b.Nd v := by
  rw [h]
  exact map_neg b.NdHom v

end Ground

namespace Score.TT

variable [ArcTheory] [ZoomTheory] [Edge S] [AxK.Theory] {s : Score S} (h : s.TT)
include h

theorem J_X (a) : ∑ i, s.n i * ∑ c, s.J i a c * s.X c =ₑ 0 := by
  edge_linear [h.toPrepared.J_X, h.trace]

theorem J_E (j a) : ∑ i, s.n i * ∑ c, s.J i a c * s.E j c =ₑ 0 := by
  edge_linear [h.toPrepared.J_E, h.div]

theorem J_U (a) : ∑ i, s.n i * ∑ c, s.J i a c * s.U c =ₑ 0 := by
  edge_linear [fun i => s.sk_U (s.J i) (h.skilled.J i), h.J_E, h.J_X]

theorem J_n (a c) : ∑ i, s.n i * s.J i a c =ₑ 0 := by
  refine (Along.of_eq (s.split_row (fun c => ∑ i, s.n i * s.J i a c) c)).trans ?_
  edge_linear [h.J_E, h.J_U, h.J_X]

end Score.TT

namespace Studio
variable (s : Studio S)

theorem ord_target (a c) : s.ord.cost (-3) (s.target a c) := by
  unfold target
  billing [s.ord_depth, s.ord_free]

theorem wall_target (a c) : s.target a c =ₑ 0 := s.edge_ord (s.ord_target ..) (by decide)

variable [ArcTheory]

theorem ord_cov_target (i a c) : s.ord.cost (-2) (s.cov s.target i a c) := by
  unfold cov
  billing [s.ord_target, s.ord_diff, s.ord_free]

theorem wall_cov_target (i a c) : s.cov s.target i a c =ₑ 0 :=
  s.edge_ord (s.ord_cov_target ..) (by decide)

end Studio

/-! ## Subsidiary quantities at the wall -/

namespace Score

variable [ArcTheory] [Edge S] [AxK.Theory] {s : Score S}

namespace Prepared

variable (h : s.Prepared)
include h

theorem C (a c) : s.C a c =ₑ 0 := by
  edge_linear [formula% s.C, s.wall_target, h.div]

theorem d_C (i a c) : ∂[i] (s.C a c) =ₑ s.n i * s.Nd (s.C a c) :=
  s.diff_edge (h.C a c) i

theorem W_C (i a c) : s.W i a c =ₑ s.J i a c + s.n i * s.Nd (s.C a c) := by
  edge_linear [formula% s.W, formula% s.cov s.C, h.d_C, h.C]

theorem tor (i j a) : s.tor i j a =ₑ 0 := by
  edge_linear [formula% s.tor, h.F, h.α_X]

theorem Fe (i j k a) : s.Fe i j k a =ₑ (s.n i * s.t j k - s.n j * s.t i k) * s.X a := by
  edge_linear [formula% s.Fe, h.e, h.F, h.α_E]

theorem v (i a) : s.v i a =ₑ -(s.n i * (s.traceT * s.X a)) := by
  edge_linear [s.v_eq, h.Fe, h.u, s.inv_sym, s.inv_n, h.t_n, formula% s.traceT]

variable [ZoomTheory]

theorem block (i j k l a) : s.block i j k l a =ₑ 0 := by
  edge_linear [formula% s.block, h.tor, formula% s.tangent, h.skilled.cont_eq]

theorem dK (i j k a) : s.dK i j k a =ₑ 0 := by
  edge_linear [s.dK_eq, h.Fe, h.t_sym]

theorem cov_dK (i j k l a) :
    s.cov₃ s.dK i j k l a =ₑ s.n i * s.Nd (s.dK j k l a) := by
  unfold Studio.cov₃ Studio.action₃ Studio.action
  edge_linear [fun j k l a => s.diff_edge (h.dK j k l a), h.dK]

theorem div_dK (j a) : ∑ i, s.n i * s.div₃ s.dK i j a =ₑ 0 := by
  edge_linear
    [formula% s.div₃ s.dK, h.cov_dK, h.u, s.inv_sym, s.inv_n,
     fun i j k a => s.Nd_anti (s.dK_left i j k a)]

omit [ZoomTheory] in
theorem cov_tor (i j k a) :
    s.cov₂ s.tor i j k a =ₑ s.n i * s.Nd (s.tor j k a) := by
  unfold Studio.cov₂ Studio.action₂ Studio.action
  edge_linear [fun j k a => s.diff_edge (h.tor j k a), h.tor]

end Prepared

namespace TT
variable (h : s.TT)
include h

theorem v (i a) : s.v i a =ₑ 0 := by
  edge_linear [h.toPrepared.v, h.trace]

theorem div_tor (j a) : ∑ i, s.n i * s.Nd (s.tor i j a) =ₑ ∑ c, s.J j a c * s.X c := by
  edge_linear [s.div_K => [1], formula% s.div₂ s.tor, h.cov_tor, h.v, h.u, s.inv_sym, s.inv_n]

theorem cov_v (i j a) : s.cov₁ s.v i j a =ₑ s.n i * s.Nd (s.v j a) := by
  unfold Studio.cov₁ Studio.action₁ Studio.action
  edge_linear [fun j a => s.diff_edge (h.v j a), h.v]

variable [ZoomTheory]

theorem Nd_C (a c) : s.Nd (s.C a c) =ₑ ∑ i, s.n i * s.W i a c := by
  edge_linear [h.W_C, h.J_n, s.n_n]

theorem Ward (j a) : ∑ i, s.n i * s.Ward i j a =ₑ 0 := by
  edge_linear
    [formula% s.Ward, formula% s.combo s.block, h.block, formula% s.Je, h.J_n, h.e, s.wall_En]

theorem dv (j a) : ∑ i, s.n i * s.dv i j a =ₑ 0 := by
  edge_linear [h.skilled.ward => [1], h.div_dK, h.Ward]

theorem div_v (a) :
    ∑ i, s.n i * s.Nd (s.v i a) =ₑ
      -(∑ i, ∑ j, s.u i j * ∑ c, s.J i a c * s.e j c) := by
  edge_linear [s.div_v => [1], h.tor, formula% s.div₁ s.v, h.cov_v, h.u, s.inv_sym, s.inv_n]

theorem Nd_v (j a) :
    s.Nd (s.v j a) =ₑ
      -s.n j * ∑ i, ∑ k, s.u i k * ∑ c, s.J i a c * s.e k c := by
  refine Along.trans (v := (∑ i, s.n i * s.dv i j a) +
    s.n j * ∑ i, s.n i * s.Nd (s.v i a)) ?_ ?_
  · edge_linear [formula% s.dv, h.cov_v, s.n_n]
  · edge_linear [h.dv, h.div_v]

theorem Nd_tor (j k a) :
    s.Nd (s.tor j k a) =ₑ
      (s.n j * ∑ c, s.J k a c * s.X c) - s.n k * ∑ c, s.J j a c * s.X c := by
  refine Along.trans (v := (∑ i, s.n i * s.dK i j k a) +
    (s.n j * ∑ i, s.n i * s.Nd (s.tor i k a)) -
    s.n k * ∑ i, s.n i * s.Nd (s.tor i j a)) ?_ ?_
  · edge_linear [formula% s.dK, h.cov_tor, s.n_n, fun i j a => s.Nd_anti (s.tor_anti i j a)]
  · edge_linear [h.dK, h.div_tor]

end TT
end Score

namespace Ground
variable (b : Ground S) [ArcTheory]

theorem Nd_eq (u) : b.Nd u = ∑ i, b.n i * ∂[i] u := rfl

theorem rho_Ω [Edge S] [AxK.Theory] : rho b.Ω =ₑ 1 := by
  edge_linear [b.rho_edge b.Ω, b.Nd_eq b.Ω, b.q_eq, b.wall_q, b.n_n]

theorem jet3 (u) : b.jet 3 (b.depth * u) =ₑ 3 * b.jet 2 u := by
  simpa only [Nat.cast_ofNat, show (2:S.R)+1 = 3 by ring] using b.jet_depth 2 u

theorem jet2 (u) : b.jet 2 (b.depth * u) =ₑ 2 * b.Nd u := by
  simpa only [Nat.cast_one, one_add_one_eq_two, jet_one] using b.jet_depth 1 u

end Ground

local notation "⅓" => algebraMap ℚ _ 3⁻¹
local notation "⅙" => algebraMap ℚ _ 6⁻¹

namespace Studio
variable (s : Studio S)

def nA (a c) := ∑ i, s.n i * s.A i a c

variable [ArcTheory]

def Wn (a c) := ∑ i, s.n i * s.W i a c

end Studio

namespace Score
variable [ArcTheory] [Edge S] [AxK.Theory] (s : Score S)

/-! ## Factor the reduced wave

In W the principal Hessian term contributes twice the normal derivative
of α (`lead`) plus terms divisible by z (`tail`). The other terms are
likewise divisible by z; we prepare a formula for `tail`, allowing
contributions that vanish on the edge (`damped`).
-/

def h₁ (i j) := rho (s.u i j - s.inv i j)

/-- The Lie bracket contribution with radial factor extracted. -/
def comm (i j k a c) :=
  br[s.α i, (fun d f => s.F j k d f + s.B s.A j k d f); a,c]

def corr (i j k a c) :=
  ∑ l, (s.curv i k j l * s.α l a c -
        rho (s.shift l i j) * s.F l k a c -
        rho (s.shift l i k) * s.mixed j l a c)

def damped (i a c) :=
  2 * (∑ j, ∑ k, s.h₁ j k * s.n j * s.Dα k i a c) -
    rho (s.cov s.target i a c)

def tail (i a c) :=
  s.damped i a c + ∑ j, ∑ k, s.u j k *
    (s.Hess s.α j k i a c + rho (s.dn j k) * s.α i a c +
     s.comm j k i a c + s.corr j k i a c)

def lead (i a c) := 2 * ∑ j, s.n j * s.Dα j i a c

namespace Prepared
variable {s} (h : s.Prepared)
include h

theorem u_ord (i j) : s.ord.cost (-2) (s.u i j - s.inv i j) := by
  rw [s.u_diff]
  simp only [h.metric_eq]
  billing [s.ord_free, s.ord_depth]

theorem damped (i a c) : s.damped i a c =ₑ 0 := by
  unfold Score.damped h₁
  refine s.edge_ord (n := -1) ?_ (by decide)
  billing [s.ord_free, h.u_ord, s.ord_cov_target, s.ord_rho]

theorem h₁_eq (i j) : s.u i j - s.inv i j = s.depth * s.h₁ i j :=
  s.rho_exact (s.edge_ord (h.u_ord i j) (by decide))

theorem shift_eq (i j k) : s.shift i j k = s.depth * rho (s.shift i j k) :=
  s.rho_exact (h.shift i j k)

theorem comm_eq (i j k a c) : s.bracketTerm i j k a c = s.depth * s.comm i j k a c := by
  tensor_linear over ℚ [formula% s.bracketTerm, formula% s.comm, h.A_eq]

theorem corr_eq (i j k a c) : s.connectionTerm i j k a c = s.depth * s.corr i j k a c := by
  tensor_linear over ℚ [formula% s.connectionTerm, formula% s.corr, h.A_eq, h.shift_eq]

variable [ZoomTheory]

theorem W (i a c) : s.W i a c = s.lead i a c + s.depth * s.tail i a c := by
  tensor_linear over ℚ
    [s.W_expanded, formula% s.expanded, formula% s.lead, formula% s.tail, formula% s.damped,
     h.comm_eq, h.corr_eq, h.Hess_eq, fun j k => s.rho_exact (s.wall_dn j k),
     fun i a c => s.rho_exact (s.wall_cov_target i a c), s.u_sym, h.h₁_eq, s.inv_sym, s.inv_n]

end Prepared

/-! ## Recovering the cubic coefficient

On applying to X, `lead` becomes 2V plus terms divisible by z.
This gives WX = 2V + z·nextX. The key computation (using TT) is
nextX = 4DₙV − 2ℓ on the edge. This uses
(tr Hess α) X = 2DₙV there, itself via a tangential divergence
calculation already made (`Dα_tr`).

If W vanishes there through first order, we conclude V=0 and ∂ₙV=ℓ/3.
Then e=E+z²V gives g−blank vanishing through second order
and cubic exactly τ. Again, we make this quantitative.
-/

/-- Normal version of DV -/
def DVn (i a) := ∑ j, s.n j * s.DV j i a

def WX (i a) := ∑ c, s.W i a c * s.X c

def tailX (i a) := ∑ c, s.tail i a c * s.X c

def nextX (i a) :=
  2 * (s.DVn i a + rho s.Ω * ∑ c, s.α i a c * s.radial5 c) + s.tailX i a

namespace Prepared
variable {s} (h : s.Prepared)
include h

theorem α_radial5 (i a) : ∑ c, s.α i a c * s.radial5 c =ₑ -s.ℓ i a := by
  edge_linear [h.α_U => [1], formula% s.U, formula% s.X => [1], h.α_X, s.wall_sn]

theorem comm_X (i j k a) : ∑ c, s.comm i j k a c * s.X c =ₑ 0 := by
  edge_linear [formula% s.comm, h.F, h.B, h.α_X]

theorem corr_X (i j k a) : ∑ c, s.corr i j k a c * s.X c =ₑ 0 := by
  edge_linear [formula% s.corr, s.mixed_eq, h.F, h.B, h.α_X]

variable [ZoomTheory]

theorem Hess_X (i j k a) :
    ∑ c, s.Hess s.α i j k a c * s.X c =ₑ
      s.n i * s.DV j k a + s.n j * s.DV i k a -
      (∑ c, s.Dα i k a c * s.E j c) - (∑ c, s.Dα j k a c * s.E i c) -
      s.blank i j * s.ℓ k a := by
  edge_linear
    [s.Hessα_eq, dd% h.DαX_eq, h.DαX_eq, s.toGround.d_X, s.d_E, s.depth_edge, s.d_depth,
     s.wall_dn_low, s.Dα_eq => [1], h.α_X, h.α_U, formula% s.DV]

theorem WX_eq (i a) : s.WX i a = 2 * s.V i a + s.depth * s.nextX i a := by
  tensor_linear over ℚ
    [formula% s.WX, h.W, formula% s.nextX, formula% s.DVn, formula% s.lead, formula% s.tailX,
     h.DαX_eq, s.En, s.n_n, s.rho_exact s.wall_Ω]

end Prepared

def drive (i a) := s.Nd (s.V i a) - ⅓ * s.ℓ i a

namespace TT

variable [ZoomTheory] {s} (h : s.TT)

include h

theorem tailX (k a) : s.tailX k a =ₑ 2 * s.DVn k a := by
  edge_linear
    [formula% s.tailX, formula% s.tail, h.corr_X, h.comm_X, h.α_X, h.damped, h.u, h.Hess_X,
     formula% s.DVn, s.inv_sym, s.inv_n, h.Dα_tr, h.div, s.blank_inv]

theorem nextX (i a) : s.nextX i a =ₑ 4 * s.DVn i a - 2 * s.ℓ i a := by
  edge_linear [formula% s.nextX, h.tailX, s.rho_Ω, h.α_radial5]

theorem V (i a) : s.V i a =ₑ ½ * s.WX i a := by
  edge_linear [h.WX_eq, s.depth_edge]

theorem drive (i a) :
    s.drive i a =ₑ ⅙ *
      (s.Nd (s.WX i a) + 4 * ∑ j, ∑ k, s.n j * s.lc k j i * s.V k a) := by
  unfold Score.drive Ground.Nd
  edge_linear [dd% h.WX_eq, s.d_depth, s.depth_edge, s.n_n, h.nextX, formula% s.DVn,
    formula% s.DV, s.P_n]

end TT

namespace Prepared
variable {s} (h : s.Prepared)
include h

theorem d2 (i j k l) :
    ∂[i] (∂[j] (s.g k l)) - ∂[i] (∂[j] (s.blank k l)) =ₑ
      2 * s.n i * s.n j * s.factor k l := by
  edge_linear [dd% dd% h.metric_eq, s.d_depth, s.depth_edge]

theorem cubic (i j) :
    ⅙ * s.jet 3 (s.g i j - s.blank i j) =ₑ s.Nd (s.factor i j) := by
  rw [h.metric_eq]
  edge_linear [s.jet3 (s.depth * s.factor i j), s.jet2 (s.factor i j)]

theorem cubic_error (i j) :
    s.Nd (s.factor i j) - s.τ i j =ₑ
      ip[s; s.E i, s.drive j] + ip[s; s.E j, s.drive i] +
      ip[s; (fun a => s.Nd (s.E i a)), s.V j] +
      ip[s; (fun a => s.Nd (s.E j a)), s.V i] := by
  unfold drive Ground.Nd
  edge_linear [dd% formula% s.factor, s.d_η, h.e, h.d_e, h.ℓ_E, s.η_sym, h.t_sym, formula% s.t]

end Prepared
end Score

/-! ## A companion normal-component calculation

For the converse direction (building the Yang-Mills field from an
approximate FG metric) we need control of the low gauge jets. Here
we use extra orders known for that construction.
-/

namespace Studio
variable [ArcTheory] (s : Studio S)

theorem shift_diff (k i j) :
    s.shift k i j = ½ * ∑ l,
      ((s.u k l - s.inv k l) *
        (∂[i] (s.g j l) + ∂[j] (s.g i l) - ∂[l] (s.g i j)) +
       s.inv k l *
        (∂[i] (s.g j l - s.blank j l) +
         ∂[j] (s.g i l - s.blank i l) -
         ∂[l] (s.g i j - s.blank i j))) := by
  simp only [diff_sub]
  tensor_linear over ℚ [formula% s.shift, s.Γ_eq, s.lc_formula]

end Studio

namespace Score
variable [ArcTheory] (s : Score S)

structure Radial : Prop extends s.Prepared where
  metric (i j) : s.ord.cost (-3) (s.g i j - s.blank i j)
  radial (a c) : s.ord.cost (-4) (s.nA a c)

variable [Edge S] [AxK.Theory]

def nα (a c) := ∑ i, s.n i * s.α i a c

def rα (i a c) := ∑ k, s.n k * s.Dα i k a c

def rrα (a c) := ∑ i, s.n i * s.rα i a c

theorem rα_eq (i a c) :
    s.rα i a c =
      ∂[i] (s.nα a c) + br[s.P i, s.nα; a,c] - ∑ k, s.shape i k * s.α k a c := by
  tensor_linear over ℚ
    [formula% s.rα, dd% formula% s.nα, formula% s.nα, s.Dα_eq, formula% s.shape]

theorem rrα_eq [ZoomTheory] (a c) : s.rrα a c = s.Nd (s.nα a c) := by
  tensor_linear over ℚ unfolding [Ground.Nd] [formula% s.rrα, s.rα_eq, s.n_shape, s.P_n]

theorem lead_n (a c) : ∑ i, s.n i * s.lead i a c = 2 * s.rrα a c := by
  tensor_linear over ℚ [formula% s.lead, formula% s.rrα, formula% s.rα]

namespace Radial
variable {s} (h : s.Radial)
include h

theorem nα_ord (a c) : s.ord.cost (-3) (s.nα a c) := by
  have e : s.depth * s.nα a c = s.nA a c := by
    tensor_linear over ℚ [formula% s.nA, h.A_eq, formula% s.nα]
  exact s.cancel_ord (n := -4) (by rw [e]; exact h.radial a c)

theorem shift_rho (k i j) : rho (s.shift k i j) =ₑ 0 := by
  rw [s.shift_diff]
  refine s.edge_ord (n := -1) ?_ (by decide)
  billing [s.ord_free, s.ord_rho, s.ord_diff, h.u_ord, h.metric]

variable [ZoomTheory]

theorem rrα_ord (a c) : s.ord.cost (-2) (s.rrα a c) := by
  rw [s.rrα_eq]
  unfold Ground.Nd
  billing [s.ord_free, s.ord_diff, h.nα_ord]

theorem rα (i a c) : s.rα i a c =ₑ 0 := by
  have p (a c) : s.nα a c =ₑ 0 := s.edge_ord (h.nα_ord a c) (by decide)
  have q (i a c) : ∂[i] (s.nα a c) =ₑ 0 :=
    s.edge_ord (s.ord_diff i _ _ (h.nα_ord a c)) (by decide)
  edge_linear [s.rα_eq, p, q, s.wall_shape]

theorem drα (a c) : ∑ i, ∑ j, s.inv i j * ∂[i] (s.rα j a c) =ₑ 0 := by
  have p (i a c) : ∂[i] (s.rrα a c) =ₑ 0 :=
    s.edge_ord (s.ord_diff i _ _ (h.rrα_ord a c)) (by decide)
  edge_linear [s.inv_proj, tang% s.toGround h.rα, s.proj_sym, s.proj_n,
    dd% formula% s.rrα => [2], h.rα, p]

theorem Hess_n (i j a c) : ∑ k, s.n k * s.Hess s.α i j k a c =ₑ ∂[i] (s.rα j a c) := by
  edge_linear [s.Hessα_eq, dd% formula% s.rα, s.wall_dn_high, formula% s.rα => [1], h.rα]

omit [ZoomTheory] in
theorem comm_n (a c) : ∑ k, s.n k * ∑ i, ∑ j, s.inv i j * s.comm i j k a c =ₑ 0 := by
  edge_linear [formula% s.comm, h.F, h.B, h.α_n, s.inv_sym, s.n_n]

theorem corr_n (a c) : ∑ k, s.n k * ∑ i, ∑ j, s.inv i j * s.corr i j k a c =ₑ 0 := by
  edge_linear [formula% s.corr, h.shift_rho, s.curv_trace_n, h.α_n]

theorem tail_n (a c) : ∑ i, s.n i * s.tail i a c =ₑ 0 := by
  edge_linear [formula% s.tail, h.damped, h.u, h.corr_n, h.comm_n, h.α_n, h.Hess_n, h.drα]

theorem Wn (a c) : s.ord.cost (-2) (s.Wn a c) := by
  have e : s.Wn a c = 2 * s.rrα a c + s.depth * ∑ i, s.n i * s.tail i a c := by
    tensor_linear over ℚ [formula% s.Wn, h.W, s.lead_n]
  rw [e]
  billing [h.rrα_ord, s.ord_depth, s.ord_edge (h.tail_n a c)]

/-- The gauge normal derivative to order one is controlled by J. -/
theorem gauge (a c) : s.ord.cost (-2)
    (s.Nd (s.C a c) + ∑ i, s.n i * s.J i a c) := by
  have e : s.Nd (s.C a c) + (∑ i, s.n i * s.J i a c) = s.Wn a c - br[s.nA, s.C; a,c] := by
    tensor_linear over ℚ unfolding [Ground.Nd] [formula% s.Wn, formula% s.W,
      formula% s.cov s.C, formula% s.conn, formula% s.nA, s.P_n]
  rw [e]
  billing [h.Wn, h.radial, s.ord_free]

end Radial
end Score

/-! ## Wall identities with errors in a test ideal -/

variable [ArcTheory]

namespace Score.TT
variable [Edge S] [AxK.Theory] [ZoomTheory] {s : Score S} (h : s.TT)
variable (c : Claim s.wt)
  (respect : ∀ {u v}, u =ₑ v → ∀ {n}, c.cost n v → c.cost n u)
include h respect

section
variable (yang : ∀ i a d, c.cost 2 (s.J i a d))
include yang

theorem tor_cost (j k a) : c.cost 2 (s.Nd (s.tor j k a)) := by
  apply respect (h.Nd_tor j k a)
  billing [yang, s.wt_fixed, s.fixed_n, s.fixed_X]

theorem v_cost (j a) : c.cost 2 (s.Nd (s.v j a)) := by
  apply respect (h.Nd_v j a)
  billing [yang, s.wt_fixed, s.fixed_n, s.wt_u, s.wt_e]

end

variable (wave : ∀ i a d, c.cost 2 (s.W i a d))
include wave

theorem V_cost (i a) : c.cost 2 (s.V i a) := by
  apply respect (h.V i a)
  unfold WX
  billing [wave, s.wt_fixed, s.fixed_X]

theorem d2_cost (i j k l) :
    c.cost 2 (∂[i] (∂[j] (s.g k l)) - ∂[i] (∂[j] (s.blank k l))) := by
  apply respect (h.d2 i j k l)
  unfold factor
  billing [h.V_cost c @respect wave, s.wt_fixed, s.fixed_n, s.fixed_E, s.fixed_η, s.wt_e]

variable (dw : ∀ j i a d, c.cost 3 (∂[j] (s.W i a d)))
include dw

theorem drive_cost (i a) : c.cost 3 (s.drive i a) := by
  apply respect (h.drive i a)
  simp only [Ground.Nd, WX, diff_sum, diff_mul]
  billing [wave, dw, h.V_cost c @respect wave, s.wt_fixed, s.fixed_X, s.fixed_lc, s.fixed_n,
    s.fixed_diff]

theorem cubic_cost (i j) : c.cost 3 (s.Nd (s.factor i j) - s.τ i j) := by
  apply respect (h.cubic_error i j)
  unfold Ground.Nd
  billing [h.V_cost c @respect wave, h.drive_cost c @respect wave dw, s.wt_fixed, s.fixed_E,
    s.fixed_n, s.fixed_η, s.fixed_diff]

end Score.TT

/-! ## Evaluation -/

namespace Ground

theorem ev_Nd (b : Ground S)
    {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (p : S.Point) {f : KV 4 → A} (g : HolAt f p.x) (L : A →ₗ[K] K)
    {u} (h : Rep p.obj u (fun x => L (f x))) :
    p.ev (b.Nd u) = L (difZ f p.x (-dr p.x)) :=
  (b.rep_Nd h p.mem).trans (g.difZ_linear L _)

end Ground

namespace Studio
variable (s : Studio S)

theorem Nd_A (p : S.Point) (i a c) :
    p.ev (s.Nd (s.A i a c)) = difZ (s.kit p.obj).A p.x (-dr p.x) i a c := by
  let L : Paint K →ₗ[K] K := {
    toFun := fun m => m i a c
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  exact s.ev_Nd p (s.fit p).A L (s.codes_A i a c _)

theorem Nd_C (p : S.Point) (a c) :
    p.ev (s.Nd (s.C a c)) = difZ (s.kit p.obj).gauge p.x (-dr p.x) a c := by
  let L : Sq 5 K →ₗ[K] K := {
    toFun := fun m => m a c
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  exact s.ev_Nd p (s.facts p).gauge L (s.codes_C a c _)

def readingTone : ToneIx → S.R
  | .inl (i,j,a,_) => s.tor i j a
  | .inr (i,a,_) => s.v i a

theorem Nd_tone (p : S.Point) (i) :
    p.ev (s.Nd (s.readingTone i)) = toneRow i (difZ (s.kit p.obj).tone p.x (-dr p.x)) := by
  let L (i) : Tone K →ₗ[K] K := {
    toFun := toneRow i
    map_add' := by cases i <;> intros <;> rfl
    map_smul' := by cases i <;> intros <;> rfl }
  refine s.ev_Nd p (s.facts p).tone (L i) ?_
  cases i
  · exact s.codes_tor _ _ _ _
  · exact s.codes_v _ _ _

end Studio

namespace Score

namespace Shows
variable {s : Score S} {τ} (e : s.Shows τ)
include e

theorem tt (skilled : s.Skilled) (h : ∀ p : S.Point, z p.x = 0 →
    (s.d p.obj).StressAt (τ p.obj) p.x ∧
    (s.kit p.obj).A p.x = 0 ∧
    difZ (s.kit p.obj).A p.x (-dr p.x) = (s.d p.obj).slope p.x (τ p.obj p.x)) :
    s.TT where
  skilled := skilled
  A i a c p hp := by
    rw [map_zero, s.codes_A i a c _ p.mem]
    exact congrArg (fun m : Paint K => m i a c) (h p hp).2.1
  slope i a c p hp := by rw [s.Nd_A, e.β, (h p hp).2.2]
  trace p hp := by rw [map_zero, e.trace, (h p hp).1.trace, mul_zero]
  div i p hp := by rw [map_zero, e.div, (h p hp).1.div, Pi.zero_apply, mul_zero]
  t_sym i j p hp := by rw [e.t, e.t, (h p hp).1.symm.apply]
  t_n i p hp := by
    have q := congrFun (h p hp).1.tangent i
    change ∑ j, τ p.obj p.x i j * dr p.x j = 0 at q
    simp only [map_zero, map_sum, map_mul, e.t, s.ev_n, Pi.neg_apply, mul_neg, mul_assoc,
      Finset.sum_neg_distrib, ← Finset.mul_sum, q, mul_zero, neg_zero]

end Shows

variable [Edge S] [AxK.Theory] {s : Score S}

theorem TT.facts [ZoomTheory] (h : s.TT) {p : S.Point} (hp : z p.x = 0) :
    WallFacts (s.kit p.obj) p.x where
  gauge := by
    ext a c
    rw [← s.ev_C, h.C a c p hp, map_zero]; rfl
  gauge_dif := by
    ext a c
    rw [← s.Nd_C, h.Nd_C a c p hp]
    simp only [map_sum, map_mul, s.ev_n, Pi.neg_apply, s.ev_W, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
  tone := by
    apply Prod.ext
    · funext i j a
      rw [← s.ev_tor, h.tor i j a p hp, map_zero]; rfl
    · funext i a
      rw [← s.ev_v, h.v i a p hp, map_zero]; rfl
  g := by
    ext i j
    rw [← s.ev_g, h.g i j p hp, s.ev_blank]; rfl
  g_dif := by
    ext i j k
    exact (s.dynamic_shows.dm p i j k).symm.trans
      ((h.d_g i j k p hp).trans (s.shows.dm ..))

theorem Prepared.ev_cubic (h : s.Prepared) {p : S.Point} (hp : z p.x = 0) (i j) :
    p.ev (s.Nd (s.factor i j)) = (s.kit p.obj).cubic p.x i j := by
  let f (o) := (s.kit o).g - (s.kit o).d.blank
  have e (q : S.Point) (i j) : q.ev (s.g i j - s.blank i j) = f q.obj q.x i j := by
    rw [map_sub, s.ev_g, s.ev_blank]; rfl
  rw [← h.cubic i j p hp, map_mul, s.ev_jet2 f e, AlgHom.commutes, map_inv₀, map_ofNat]
  rfl

end Score

variable [AxK.Theory] [ZoomTheory] {ι : Type} {d : Sample ι}

namespace Score.TT

variable [Edge S] {s : Score S} (h : s.TT) (b : Session s.kit d)

include h

theorem laws {τ} (hz : ∀ i, z (b.p i).x = 0)
    (ht : ∀ a i j, (b.p a).ev (s.τ i j) = τ a (d.pt a) i j)
    (E : Test d) : WallLaws E τ := by
  let c := b.claim E.claim
  have respect : ∀ {u v}, u =ₑ v → ∀ {n}, c.cost n v → c.cost n u :=
    fun e _ hv => E.congr hv (fun i _ => (e _ (hz i)).symm)
  have read {u f} (hu : c.cost 2 u)
      (e : ∀ p : S.Point, p.ev u = f (s.kit p.obj) p.x) : E.Zero f :=
    (b.claim_iff _ _ (codes e)).mp hu
  constructor
  · intro hy i
    have yang (i a l) : c.cost 2 (s.J i a l) :=
      (b.claim_iff _ _ (s.codes_J i a l)).mpr (hy (i,a,l,()))
    apply read _ (fun p => s.Nd_tone p i)
    cases i
    · exact h.tor_cost c @respect yang ..
    · exact h.v_cost c @respect yang ..
  · intro hw a k i j
    have wave (i x y) : c.cost 2 (s.W i x y) :=
      (b.claim_iff _ _ (s.codes_W i x y)).mpr (hw (i,x,y,()))
    refine read (h.d2_cost c @respect wave a k i j) ?_
    intro p
    rw [map_sub]
    exact congrArg₂ (· - ·) (s.dynamic_shows.ddm ..) (s.shows.ddm ..)
  · intro hw i j
    have wave (i x y) : c.cost 2 (s.W i x y) :=
      (b.claim_iff _ _ (s.codes_W i x y)).mpr (hw (i,x,y,())).value
    have dw (a i x y) : c.cost 3 (∂[a] (s.W i x y)) :=
      (b.claim_iff _ _ ((s.codes_W i x y).diff a)).mpr ((hw (i,x,y,())).dif a)
    refine E.congr (h.cubic_cost c @respect wave dw i j) (fun a _ => ?_)
    change (b.p a).ev _ = _
    rw [map_sub, h.ev_cubic (hz a), ht, b.kit, b.pt]

end Score.TT

namespace HasRound

open Filter
variable (R : HasRound) {τ : ι → KV 4 → Sq 4 K}
include R

theorem walls (h : ∀ i, (d.kit i).WallAt (τ i) (d.pt i)) :
    (∀ i, WallFacts (d.kit i) (d.pt i)) ∧ ∀ E : Test d, WallLaws E τ := by
  have good (i) := ((R.ready (h i).toFitAt).and ((hol_tail (h i).hol).and
    ((eventually_ge_atTop 0).and ((disc_tail (h i).skew).and (disc_tail (h i).cauchy))))).exists
  choose r ready hol nonneg skew wall using good
  let S : Site := ⟨ι, d.pt, r⟩
  let : Edge S := {
    width := nonneg
    high := fun i => show High (r i) (z (d.pt i)) by rw [(h i).on]; exact .zero }
  let s : Score S := {
    toStudio := openStudio d.kit ready
    τ := fun i j => S.lift (fun o x => τ o x i j) (fun o _ g k => hol o g k i j) }
  have sh : s.Shows τ := by
    intro p i j
    dsimp only [s]
    erw [ev_lift]
  have tt : s.TT :=
    sh.tt ((s.skilled_iff).mpr fun p => skew _ _ p.mem) (fun p => wall _ _ p.mem)
  let b : Session s.kit d := ⟨fun i => ⟨i, d.pt i, mem_disc_self⟩, fun _ => rfl, fun _ => rfl⟩
  have hz (i) : z (b.p i).x = 0 := (h i).on
  exact ⟨fun i => tt.facts (hz i), tt.laws b hz (fun i => sh (b.p i))⟩

theorem wall {k τ x} (h : Kit.WallAt k τ x) : WallFacts k x :=
  (R.walls (d := ⟨fun _ => k, fun _ => x, Set.univ⟩) (τ := fun _ => τ) (fun _ => h)).1 ()

theorem wallLaws (h : d.Wall τ) (E : Test d) : WallLaws E τ :=
  let g := (R.walls (d := d.trim) (τ := fun i => τ i.val) (fun i => h i.val i.2)).2 E.trim
  { tone := fun e i => (E.trim_zero _).mp (g.tone (fun j => (E.trim_zero _).mpr (e j)) i)
    g := fun e _ _ _ _ => (E.trim_zero _).mp (g.g (fun j => (E.trim_zero _).mpr (e j)) ..)
    cubic := fun e i j => (E.trim_iff _).mp (g.cubic (fun k => E.trim_one (e k)) i j) }

end HasRound

omit [Zoom] in
theorem drumProvider [ElemTheory] [WAction.Theory] : Drums.Theory where
  weights := by
    intro _
    obtain ⟨_, _, f⟩ := hasRound.full
    exact f.weights
  systems := hasRound.systems
  fit h := by obtain ⟨_, s, p, rfl, rfl⟩ := hasRound.fitPoint h; exact s.facts p
  wave_expanded h := by
    obtain ⟨_, s, p, rfl, rfl⟩ := hasRound.fitPoint h
    exact s.wave_expanded p
  wave_skew := hasRound.wave_skew
  cov := hasRound.cov
  ein := hasRound.ein
  wall := hasRound.wall
  wallLaws := hasRound.wallLaws
  fabric_zero h := by
    obtain ⟨_, b, p, rfl, rfl⟩ := hasRound.visit h
    exact b.fabric_zero p
  fabric_pull hx R := Motion.fabric R hasRound ((Motion.regular R _).mpr hx)
  slope_pull hx R := Motion.slope R hasRound ((Motion.regular R _).mpr hx)
  blank_ein h := by
    obtain ⟨_, b, p, rfl, rfl⟩ := hasRound.visit h
    exact b.ein p

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Drums.drumProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums
