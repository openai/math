module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelMotion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelFilter
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelTravel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelTame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Asym

/-!
# Frozen-symbol action on packets

At fixed time we can "print" a symbol (`print_scan`): approximate by
stamps in position and frequency, via interpolation. First on a ray
through the origin in frequency space (`Print.radial`), then with
position frozen (`print_frozen`), then in general.

Stamps act directly on packets (`Stamp.relay`) and thus so do printed
symbols up to arbitrary power accuracy (`Print.approximate`).
Finally some direct estimates also for the time-dependent action.

Internal to Parcel; applied in Action.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.PO

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Set Filter Topology

open Ep (K H)

open Gauge Parcel Net PO

section
open scoped Price

/-! ## Stamp polynomials

Polynomials in spatial coordinates and frequencies, also allowing (cut)
integer powers of the square root of normalized axial frequency.
-/

/-- Symbol sampled at packet arguments. -/
abbrev Ink (A : Type) := X 3 → Key → A

variable [Epoch]

def lam [Cur] (p : Parcel) (k : Key) := -eta k 0 / p.tone

/-- A stamp. The three types of generator will correspond to
multiplying by coordinates, differentiating, and radial multipliers. -/
inductive Stamp (p : ℋ Parcel) {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] :
    (ℋ (Ink A)) → Prop
  | const {c : ℋ A} : K.Modt c → Stamp p (fun _ _ => c)
  | add {u v : ℋ (Ink A)} :
      Stamp p u → Stamp p v → Stamp p (fun y k => u y k + v y k)
  | x {u : ℋ (Ink A)} (i : Fin 3) :
      Stamp p u → Stamp p (fun y k => y i • u y k)
  | ξ {u : ℋ (Ink A)} (i : Fin 3) :
      Stamp p u → Stamp p (fun y k => eta k i • u y k)
  | rad {u : ℋ (Ink A)} (e : ℤ) :
      Stamp p u → Stamp p (fun y k => radPow e (lam p k) • u y k)

section
variable {p : ℋ Parcel} {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {u v : ℋ (Ink A)} {s : ℋ (Ink ℝ)}

namespace Stamp

theorem zero : Stamp p (fun _ _ => (0 : A)) := const (by dust [])

theorem congr (hu : Stamp p u) (he : ∀ [Cur] y k, u y k = v y k) : Stamp p v := by
  have e : @u = @v := by funext _ y k; exact he y k
  subst v; exact hu

theorem sum {I : Type} (r : Finset I) {w : ℋ (I → Ink A)}
    (h : ∀ i ∈ r, Stamp p (w i)) : Stamp p (fun y k => ∑ i ∈ r, w i y k) := by
  classical
  induction r using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i r hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h _ (by simp)) (ih fun j hj => h _ (by simp [hj]))

theorem scale {c : ℋ ℝ} (hu : Stamp p @u) (hc : K.Modt c) :
    Stamp p (fun y k => c • u y k) := by
  induction hu with
  | const h => exact const (by dust [hc, h])
  | add _ _ ih ih' => simp only [smul_add]; exact add ih ih'
  | x i _ ih => exact (ih.x i).congr (fun _ _ => smul_comm _ _ _)
  | ξ i _ ih => exact (ih.ξ i).congr (fun _ _ => smul_comm _ _ _)
  | rad e _ ih => exact (ih.rad e).congr (fun _ _ => smul_comm _ _ _)

theorem smul (hs : Stamp p @s) (hu : Stamp p u) :
    Stamp p (fun y k => s y k • u y k) := by
  induction hs with
  | const h => exact hu.scale h
  | add _ _ ih ih' => simp only [add_smul]; exact add ih ih'
  | x i _ ih => exact (ih.x i).congr (fun _ _ => (smul_assoc _ _ _).symm)
  | ξ i _ ih => exact (ih.ξ i).congr (fun _ _ => (smul_assoc _ _ _).symm)
  | rad e _ ih => exact (ih.rad e).congr (fun _ _ => (smul_assoc _ _ _).symm)

theorem pow (hs : Stamp p s) (i : ℕ) : Stamp p (fun y k => (s y k)^i) := by
  induction i with
  | zero => simp only [pow_zero]; exact const (by dust [])
  | succ i ih => simp only [pow_succ]; exact ih.smul hs

theorem prod {I : Type} (r : Finset I) {w : ℋ (I → Ink ℝ)}
    (h : ∀ i, Stamp p (w i)) : Stamp p (fun y k => ∏ i ∈ r, w i y k) := by
  classical
  induction r using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const (by dust [])
  | @insert i r hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).smul ih

private theorem grid {n d : ℕ} (z : Fin (d+1) → ℝ)
    {w : ℋ (Ink (X n))} (h : ∀ i, Stamp p (fun y k => w y k i))
    (j : Fin n → Fin (d+1)) : Stamp p (fun y k => Poly.gridWeight z (w y k) j) := by
  unfold Poly.gridWeight Poly.weight
  refine prod _ (fun i => sum _ (fun l _ => ((h i).pow _).smul (const (by dust []))))

end Stamp

/-- Printable through every power accuracy, for given coordinates and all band keys. -/
def Print (p : ℋ Parcel) (D : (ℋ (X 3)) → Prop) (u : ℋ (Ink A)) : Prop :=
  ∀ r : ℝ, ∃ v : ℋ (Ink A), Stamp p v ∧
    ∀ y : ℋ (X 3), D y → ∀ k : ℋ Key, Ev (k ∈ p.band) → K.Bd r (u y k - v y k)

namespace Print

variable {D : (ℋ (X 3)) → Prop}

theorem congr (hu : Print p D u)
    (he : ∀ y : ℋ (X 3), D y → ∀ k : ℋ Key, Ev (k ∈ p.band) → Ev (u y k = v y k)) :
    Print p D v := by
  intro r
  obtain ⟨a, ha, hb⟩ := hu r
  refine ⟨a, ha, fun y hy k hk => (hb y hy k hk).congr ?_⟩
  evt [he y hy k hk] with e
  rw [e]

variable {n : ℕ}

omit [Epoch] in
private theorem interp_sym {m δ r : ℝ} {N : ℕ} (hN : m + (N+1)*(-δ) ≤ r)
    {f : ℋ (X n → A)} (hf : ∀ x : ℋ (X n), (∀ i, K.Bd 0 (x i)) →
      K.g.Sym ⊤ f x (fun _ => K.val ^ (-δ)) (K.val ^ m)) :
    Poly.ApproxSep K N r f := by
  intro x hx i
  let y : ℋ (X n) := Function.update x i 0
  have e : ∀ [Cur] (t : ℝ), y + t • Pi.single i (1 : ℝ) = Function.update x i t := by
    intro _ t
    funext j
    by_cases h : j = i <;> simp [h, y]
  simp only [← e]
  refine Poly.Approx.line (a := -δ) (fun t ht => hf _ ?_) ?_ (by simpa using hN)
  · intro j
    simp only [e]
    by_cases h : j = i
    · simpa only [h, Function.update_self] using ht
    · simpa only [Function.update_of_ne h] using hx j
  · intro j; dust []

/-- Grid interpolation upgrade from constant parameters to tame stamps. -/
theorem grid {m δ : ℝ} (hδ : 0 < δ) {g : ℋ (Ink (X n → A))}
    (hs : ∀ y : ℋ (X 3), D y → ∀ k : ℋ Key, Ev (k ∈ p.band) →
      ∀ x : ℋ (X n), (∀ i, K.Bd 0 (x i)) →
        K.g.Sym ⊤ (g y k) x (fun _ => K.val ^ (-δ)) (K.val ^ m))
    (hp : ∀ x : X n, Print p D (fun y k => g y k x))
    {w : ℋ (Ink (X n))} (hw : ∀ i, Stamp p (fun y k => w y k i))
    (hb : ∀ y : ℋ (X 3), D y → ∀ k : ℋ Key, Ev (k ∈ p.band) →
      ∀ i, K.Bd 0 (w y k i)) :
    Print p D (fun y k => g y k (w y k)) := by
  intro r
  obtain ⟨N, hN⟩ := exists_nat_gt ((m-r)/δ)
  rw [div_lt_iff₀ hδ] at hN
  have h : m + (N+1)*(-δ) ≤ r := by linarith only [hN, hδ]
  let z := Poly.node N
  choose v hv he using fun j => hp (z ∘ j) r
  refine ⟨(fun y k => Poly.gridInterp z (fun j => v j y k) (w y k)), ?_, ?_⟩
  · exact Stamp.sum _ (fun j _ => (Stamp.grid z hw j).smul (hv j))
  · intro y hy k hk
    have hg := interp_sym h (hs y hy k hk)
    refine (hg.sub (.of_poly (.all (Poly.gridInterp_sep z (fun j => v j y k))))).of_nodes
      (Poly.node_injective _) (fun j => ?_) _ (hb y hy k hk)
    simpa only [z, Poly.gridInterp_node (Poly.node_injective _)] using he j y hy k hk

end Print
end

section
variable {p : ℋ Parcel} {D : (ℋ (X 3)) → Prop} {k : ℋ Key}

theorem lam_range (hk : Ev (k ∈ p.band)) : Ev (|lam p k - 1| ≤ 0.05) :=
  (band_bounds hk).2.1

theorem lam_bounds (hk : Ev (k ∈ p.band)) :
    Ev (0.95 ≤ lam p k) ∧ Ev (lam p k ≤ 1.05) := by
  rw [← Ev.and_iff]
  evt [lam_range hk] with h
  constructor <;> linarith only [abs_le.mp h]

theorem lam_pos (hk : Ev (k ∈ p.band)) : Ev (0 < lam p k) := by
  evt [(lam_bounds hk).1] with h; linarith

theorem lam_mag (hk : Ev (k ∈ p.band)) : K.Mag 0 (lam p k) := by
  dust +defeq [(lam_bounds hk).1, (lam_bounds hk).2, show (0 : ℝ) < 0.95 from by norm_num]

theorem Print.radial {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : ℋ (ℝ → A)} (hf : K.Plot .laur f)
    {r : ℋ ℝ} (hr : Ev (r ∈ Icc 0.96 1.04)) :
    Print p D (fun _ k => f (lam p k/r)) := by
  intro b
  obtain ⟨N, hN⟩ := hf.series b
  let c : ℋ (ℤ → A) := fun j => ((Real.sqrt r) ^ j)⁻¹ • K.pcoeff .laur f j
  refine ⟨(fun _ k => ∑ j ∈ PlotKind.laur.range N, radPow j (lam p k) • c j), ?_, ?_⟩
  · refine Stamp.sum _ (fun j _ => (Stamp.const (c := c j) ?_).rad j)
    obtain ⟨a, ha⟩ := hf.bound
    unfold c
    simp only [mem_Icc, Ev.and_iff] at hr
    dust +defeq [Scale.pcoeff_bd ha j, hr.1, hr.2, show (0 : ℝ) < 0.96 from by norm_num]
  · intro y _ k hk
    refine (hN N le_rfl (lam p k/r) ?_).congr ?_
    · change Ev (lam p k/r ∈ Icc 0.8 1.2)
      evt [hr, (lam_bounds hk).1, (lam_bounds hk).2] with hr hl hu
      obtain ⟨l, u⟩ := hr
      have rp : 0 < r := lt_of_lt_of_le (by norm_num) l
      rw [mem_Icc, div_le_iff₀ rp, le_div_iff₀ rp]
      constructor
      · linarith only [hl, u]
      · linarith only [hu, l]
    · evt [lam_range hk, lam_pos hk] with he hpos
      simp only [PlotKind.part, PlotKind.mono, c, rad_eq he, Real.sqrt_div hpos.le,
        div_zpow, smul_smul]
      simp only [div_eq_mul_inv]

end

/-! ## Printing sampled symbols -/

open Ep (p α)
open PS (Z3)

omit [Epoch] in
theorem drift_diag {n : ℕ} {y c : ℋ (X n)} {a r : ℋ ℝ} (i : Fin n)
    (hn : Ev (c i ≠ 0)) (h : K.g.Dom a (r * c i)) :
    K.g.Drift ⊤ (fun z => a * z i) y c r :=
  (drift_mul (drift_coord (r := (c i)⁻¹) i (by dust [hn])) a).mono (by dust [h])

theorem fits_pos {b : ℋ Birth} {t : ℋ ℝ} {c d : ℋ (X 3)}
    (hc : ∀ i, Ev (c i ≠ 0)) (hd : ∀ i, Ev (d i ≠ 0))
    (hs : ∀ i, K.g.Dom (d i * b.scale t i) (c i)) (x : ℋ (X 3)) :
    K.g.Fits ⊤ (b.pos t) x c d := by
  apply Fits.of_inv; intro i
  simp only [Axes.coord_pi, Birth.pos_apply]
  exact (Drift.const _).add (drift_diag i (hc i) (by dust [hd i, hs i]))

namespace Ray

/-- Physical transverse unit used in frequency interpolation. -/
@[price_unfold] def span : ℋ ℝ := K.val ^ (0.01 * p)

def pt [Cur] (b : Birth) (t : ℝ) (k : Key) (v : X 2) :=
  let l := lam b.parcel k
  X.cons (-(l * b.L t)) ((l*span) • v)

/-- Stamp realizing the required transverse parameter on the band. -/
def param [Cur] (b : Birth) (t : ℝ) (k : Key) : X 2 :=
  (radPow (-2) (lam b.parcel k) / span) • X.tail (b.freq t (eta k))

variable {b : ℋ Birth} {t : ℋ ℝ} {k : ℋ Key}

theorem realize (hp : Shape b.parcel) (hk : Ev (k ∈ b.parcel.band)) :
    Ev (pt b t k (param b t k) = b.freq t (eta k)) := by
  evt [lam_range hk, lam_pos hk, hp.pos] with hr hl hp
  unfold pt param
  dsimp only
  rw [rad_eq hr, zpow_neg, zpow_ofNat, Real.sq_sqrt hl.le, smul_smul]
  have hs : 0 < span := Real.rpow_pos_of_pos K.pos _
  rw [show _ * (_ / span) = 1 from ?_, one_smul]
  · have e : -(lam b.parcel k * b.L t) = b.freq t (eta k) 0 := by
      rw [lam, Birth.L, b.freq_apply, b.scale_zero]
      field_simp
    rw [e, X.cons_tail]
  · field_simp

theorem fits [Ladder] (hk : Ev (k ∈ b.parcel.band)) (x : ℋ (X 3)) (v : ℋ (X 2)) :
    K.g.Fits ⊤ (fun w => (x, pt b t k w)) v (fun _ => K.val ^ (-(0.5*p))) cpCaps := by
  refine Fits.prodMk (Fits.const _) ?_
  apply Fits.of_inv; intro i
  simp only [Axes.coord_pi, pt]
  cases i using Fin.cases with
  | zero => exact Drift.const _
  | succ i =>
    refine drift_diag i ?_ ?_
    · exact Ev.all (Real.rpow_pos_of_pos K.pos _).ne'
    · dust [lam_mag hk]

variable [Ladder]

theorem near (ht : Air b t) (hp : Shape b.parcel) (hk : Ev (k ∈ b.parcel.band))
    {v : ℋ (X 2)} (hv : ∀ i, K.Bd 0 (v i)) :
    NearFreq b t (pt b t k v) := by
  refine ⟨?_, ?_⟩
  · have e : Ev (b.L t ≠ 0) := by dust [ht.L_lo hp]
    evt [(lam_bounds hk).1, (lam_bounds hk).2, e] with l u he
    rw [pt, X.cons_zero, neg_neg, mul_div_cancel_right₀ _ he]
    exact ⟨le_trans (by norm_num) l, u.trans (by norm_num)⟩
  · have hb := Dom.pi fun i => (hv i).dom
    simp only [pt, X.tail_cons]; dust [lam_mag hk, hb]

variable [Fact (Source.Good Ep.cfg Ep.rates)]

theorem param_bd (ht : Air b t) (hk : Ev (k ∈ b.parcel.band)) (i : Fin 2) :
    K.Bd 0 (param b t k i) := by
  have hv : K.Bd 0 (param b t k) := by
    unfold param
    dust [(ht.band_freq hk).2, ((Pulse.rad (-2)).sym (lam b.parcel k)).val]
  dust [hv, Ev.all (norm_le_pi_norm (param b t k) i)]

theorem stamp (ht : Air b t) (i : Fin 2) :
    Stamp b.parcel (fun _ k => param b t k i) := by
  have h : K.Modt ((b.scale t i.succ)⁻¹ / span) := by dust [(ht.scale_tail i).1]
  refine (((Stamp.const h).ξ i.succ).rad (-2)).congr ?_
  intro _ y k
  change _ = _ * b.freq t (eta k) i.succ
  rw [b.freq_apply]
  simp only [smul_eq_mul]; ring

end Ray

section

variable [Ladder] [Fact (Source.Good Ep.cfg Ep.rates)]
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {b : ℋ Birth} {t : ℋ ℝ} {a : ℋ (Z3 → A)} {m : ℝ}

/-- Print with position frozen. Interpolate transverse frequency:
a transverse stamp times the axial ratio `lam` to stay on rays. -/
theorem print_frozen (hp : Shape b.parcel) (ht : Air b t) {x : ℋ (X 3)}
    (ha : ∀ ξ : ℋ (X 3), NearFreq b t ξ →
      K.g.Sym ⊤ a (x, ξ) cpCaps (K.val ^ m)) (hr : RayPoly b t a x)
    (D : (ℋ (X 3)) → Prop) :
    Print b.parcel D (fun _ k => a (x, b.freq t (eta k))) := by
  refine (Print.grid (δ := 0.5*p) (m := m) (g := fun _ k w => a (x, Ray.pt b t k w))
    (by price) ?_ ?_ (Ray.stamp ht) (fun _ _ _ => Ray.param_bd ht)).congr ?_
  · intro _ _ k hk v hv
    exact (ha _ (Ray.near ht hp hk hv)).comp (f := fun w => (x, Ray.pt b t k w)) (Ray.fits hk _ _)
  · intro v
    let θ : ℋ (X 2) := (Ray.span / b.L t) • v
    obtain ⟨r, he, hf⟩ := hr θ (by unfold θ; dust [ht.L_lo hp])
    refine (Print.radial hf he).congr ?_
    intro _ _ k _
    have e : Ev (b.L t ≠ 0) := by dust [ht.L_lo hp]
    evt [he, e]
    have hr : r ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) he.1)
    unfold θ
    rw [div_mul_cancel₀ _ hr, ← X.cons_smul, mul_neg_one, smul_smul,
      mul_assoc, mul_div_cancel₀ _ e]
    rfl
  · intro _ _ _ hk
    evt [Ray.realize (t := t) hp hk] with e; rw [e]

/-- Spatially slow after pulling back position (frequency fixed). -/
theorem pull_pos_sym (ht : Air b t) (y ξ : ℋ (X 3))
    (ha : K.g.Sym ⊤ a (b.pos t y, ξ) cpCaps (K.val ^ m)) :
    K.g.Sym ⊤ (fun z => a (b.pos t z, ξ)) y (fun _ => K.val ^ (-(0.9*α*p))) (K.val ^ m) := by
  refine ha.comp (f := fun z => (b.pos t z, ξ)) (Fits.prodMk
    (fits_pos (fun _ => ?_) (fun _ => ?_) (fun i => ?_) y) (Fits.const _))
  · exact Ev.all (Real.rpow_pos_of_pos K.pos _).ne'
  · exact Ev.all (Real.rpow_pos_of_pos K.pos _).ne'
  · unfold pslope; dust [ht.scale_small i]

theorem near_pos (ht : Air b t) {x : ℋ (X 3)} (hx : K.Bd 0 x) : NearPos (b.pos t x) := by
  unfold NearPos pslope
  dust [ht.pos_bd hx]

def scan [Cur] (b : Birth) (t : ℝ) (a : Z3 → A) : Ink A :=
  fun y k => a (b.pos t y, b.freq t (eta k))

/-- Print in general. Interpolate comoving coordinates. -/
theorem print_scan (hp : Shape b.parcel) (ht : Air b t) (ha : SliceOK b t a m) :
    Print b.parcel (fun y => Ev (y ∈ b.parcel.box)) (scan b t a) := by
  refine Print.grid (δ := 0.9*α*p) (m := m)
    (g := fun _ k w => scan b t a w k) (w := fun y _ => y) (by price) ?_ ?_ ?_ ?_
  · intro _ _ k hk x hx
    exact pull_pos_sym ht _ _ (ha.sym _ _
      (near_pos ht (Scale.Bd.of_dom (Dom.pi fun i => (hx i).dom)))
      (ht.near_freq hp hk))
  · intro x
    have hx : NearPos (b.pos t x) := near_pos ht (by dust [])
    exact print_frozen hp ht (fun ξ => ha.sym _ ξ hx) (ha.radial _ hx) _
  · intro i
    exact ((Stamp.const (A := ℝ) (c := 1) (by dust [])).x i).congr (fun _ _ => mul_one _)
  · intro y hy _ _ i
    dust [hp.box_size hy, Ev.all (norm_le_pi_norm y i)]

end

/-! ## Band action -/

open PS (Join)
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [Join A E F] [Join.OK A E F]

section
omit [Epoch]

theorem m_real_left (c : ℝ) (a : A) (f : E) : Join.m (c • a) f = c • Join.m a f :=
  Join.m_smul_left c a f

theorem m_real_right (c : ℝ) (a : A) (f : E) : Join.m a (c • f) = c • Join.m a f :=
  Join.m_smul_right c a f

theorem m_sum_left {I : Type} (s : Finset I) (a : I → A) (f : E) :
    Join.m (∑ i ∈ s, a i) f = ∑ i ∈ s, Join.m (a i) f := by
  simp only [← Join.map_apply, map_sum, sum_apply]

theorem m_sum_right {I : Type} (s : Finset I) (a : A) (f : I → E) :
    Join.m a (∑ i ∈ s, f i) = ∑ i ∈ s, Join.m a (f i) := by
  simp only [← Join.map_apply, map_sum]

private theorem m_dom {a : ℋ A} {b : ℋ ℝ} (ha : K.g.Dom a b) :
    K.g.Dom (Join.map (B := E) a) b :=
  (dom_eval (L := Join.map (A := A) (B := E)) (Dom.const _) ha).congr_right (.all (one_mul _))

theorem m_bound (a : ℋ A) (f : ℋ E) : K.g.Dom (Join.m a f) (‖a‖ * ‖f‖) := by
  simp only [← Join.map_apply]
  exact dom_eval (m_dom Dom.self_norm) Dom.self_norm

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type} [Axes V ι]

theorem m_sym {a : ℋ (V → A)} {f : ℋ (V → E)} {x : ℋ V} {c : ℋ (ι → ℝ)} {b d : ℋ ℝ}
    (ha : K.g.Sym ⊤ a x c b) (hf : K.g.Sym ⊤ f x c d) :
    K.g.Sym ⊤ (fun y => Join.m (a y) (f y)) x c (b*d) := by
  simp only [← Join.map_apply]
  exact ha.bilinear hf (Join.map.bilinearRestrictScalars ℝ)

end

/-- Generic band action; definitionally cpOp when using scan. -/
def emit [Cur] (p : Parcel) (u : Ink A) (f : X 3 → E) (y : X 3) : F :=
  ∑ k ∈ p.band, plane k y • Join.m (u y k) (p.hear f k)

section
variable [Cur] (p : Parcel)

theorem emit_add (u v : Ink A) (f : X 3 → E) (y : X 3) :
    emit p (fun x k => u x k + v x k) f y = emit p u f y + emit p v f y := by
  simp only [emit, Join.m_add_left, smul_add, Finset.sum_add_distrib]

theorem emit_sub (u v : Ink A) (f : X 3 → E) (y : X 3) :
    emit p (fun x k => u x k - v x k) f y = emit p u f y - emit p v f y := by
  simp only [emit, Join.m_sub_left, smul_sub, Finset.sum_sub_distrib]

end

variable {p : ℋ Parcel} {u v : ℋ (Ink A)} {f g : ℋ (X 3 → E)} {y : ℋ (X 3)} {s d : ℋ ℝ}

omit [NormedAddCommGroup A] [NormedSpace ℂ A] [Join.OK A E F] in
theorem emit_diff (h : ∀ k : ℋ Key, Ev (k ∈ p.band) →
    Dust (Join.m (u y k) (p.hear f k) - Join.m (v y k) (p.hear g k)) s) :
    Dust (emit p u f y - emit p v g y) s := by
  simp only [emit, ← Finset.sum_sub_distrib, ← smul_sub]
  exact Dust.sum (band_modt p) fun k hk => by dust [h k hk, dom_plane k y]

theorem emit_exchange {a : ℋ (Key → ℂ)}
    (he : ∀ k : ℋ Key, Ev (k ∈ p.band) → Ev (u y k = a k • v y k))
    (hb : ∀ k : ℋ Key, Ev (k ∈ p.band) → K.Modt (v y k))
    (hf : ∀ k : ℋ Key, Ev (k ∈ p.band) → Dust (p.hear g k - a k • p.hear f k) s) :
    Dust (emit p u f y - emit p v g y) s := by
  refine emit_diff fun k hk => Dust.symm ?_
  have h : Dust (Join.m (v y k) (p.hear g k - a k • p.hear f k)) s := by
    dust [hb k hk, hf k hk, m_bound (v y k) (p.hear g k - a k • p.hear f k)]
  refine h.congr ?_
  evt [he k hk] with hk
  rw [hk, Join.m_sub_right, Join.m_smul_left, Join.m_smul_right]

variable [Ladder]

theorem emit_bd (hf : Packed p f s) (hp : Shape p)
    (hu : ∀ k : ℋ Key, Ev (k ∈ p.band) → K.g.Dom (u y k) d) :
    K.g.Dom (emit p u f y) (d * (s * H.val ^ 18)) := by
  have h : K.g.Dom (∑ k ∈ p.band, |‖p.hear f k‖|) (s * H.val ^ 18) := by
    simpa using hf.sum_hear hp
  unfold emit
  refine (Dom.hsum ?_).trans ((weight_mul (B := d) h).trans (by dust []))
  intro k hk
  dust [hu k hk, m_bound (u y k) (p.hear f k), dom_plane k y]

/-- A sealed packed proxy, up to polynomial loss. -/
def Relayed (p : ℋ Parcel) (f : ℋ (X 3 → E)) (s : ℋ ℝ) : Prop :=
  ∃ c : ℝ, ∃ g : ℋ (X 3 → E), Packed p g (s*K.val ^ c) ∧
    ∀ x : ℋ (X 3), Ev (x ∈ tile) → Dust (f x - p.sealAt g x) s

namespace Relayed
omit [Ladder]

theorem mono (h : Relayed p f s) (r : ℝ) (hs : K.g.Dom s (d * K.val ^ r)) :
    Relayed p f d := by
  obtain ⟨c, g, hg, he⟩ := h
  exact ⟨c+r, g, hg.mono (by dust [hs]), fun x hx => by dust [hs, he x hx]⟩

theorem add (hf : Relayed p f s) (hg : Relayed p g s) :
    Relayed p (fun x => f x + g x) s := by
  obtain ⟨a, u, hu, eu⟩ := hf
  obtain ⟨b, v, hv, ev⟩ := hg
  refine ⟨max a b, _, (hu.mono (by dust [le_max_left a b])).add
    (hv.mono (by dust [le_max_right a b])), fun x hx => ?_⟩
  have h : Dust ((f x - p.sealAt u x) + (g x - p.sealAt v x)) s := by
    dust [eu x hx, ev x hx]
  simpa only [sealAt, smul_add, ← add_sub_add_comm] using h

theorem congr (hf : Relayed p f s)
    (he : ∀ x : ℋ (X 3), Ev (x ∈ tile) → Dust (g x - f x) s) : Relayed p g s := by
  obtain ⟨a, u, hu, eu⟩ := hf
  exact ⟨a, u, hu, fun x hx => (he x hx).trans (eu x hx)⟩

end Relayed

omit [Ladder] in
theorem tile_modt (hy : Ev (y ∈ tile)) (i : Fin 3) : K.Modt (y i : ℋ ℝ) := by
  change Ev (‖y‖ ≤ Real.pi * rad) at hy
  dust [hy, rad_mag, Ev.all (norm_le_pi_norm y i)]

theorem Relayed.coord (hf : Relayed p f s) (hp : Shape p) (i : Fin 3) :
    Relayed p (fun x => x i • f x) s := by
  obtain ⟨a, u, hu, eu⟩ := hf
  refine ⟨a, _, hu.coord hp i, fun x hx => ?_⟩
  have h : Dust (x i • (f x - p.sealAt u x)) s := by dust [eu x hx, tile_modt hx i]
  refine h.congr ?_
  evt []
  simp only [sealAt, smul_sub]
  rw [smul_comm _ _ (u x)]

omit [Ladder] in
theorem Stamp.modt (hu : Stamp p @u) (hy : Ev (y ∈ tile)) {k : ℋ Key} (hk : Ev (k ∈ keys)) :
    K.Modt (u y k) := by
  induction hu with
  | const h => exact h
  | add _ _ h g => dust [h, g]
  | x i _ h => dust [h, tile_modt hy i]
  | ξ i _ h => dust [h, eta_coord_bound hk i]
  | rad e _ h => dust [h, ((Pulse.rad e).sym (lam p k)).val]

/-- Action by stamps. Frequency factors act first
(on the packed profile). Spatial coordinates act last (on the proxy). -/
theorem Stamp.relay (hp : Shape p) (hu : Stamp p @u) (hf : Packed p f s) :
    Relayed p (emit p u f) s := by
  induction hu generalizing f s with
  | @const c hc =>
    obtain ⟨a, ha⟩ := hc
    refine ⟨a, _, (hf.clm (m_dom ha.dom)).mono (by dust []), fun y hy => ?_⟩
    let z : ℋ E := (∑ k ∈ p.band, plane k y • p.hear f k) - p.sealAt f y
    have hz : Dust z s := hf.play_tile hp hy
    have h : Dust (Join.m c z) s := by dust [ha, hz, m_bound c z]
    refine h.congr ?_
    evt []
    simp only [z, Join.m_sub_right, m_sum_right, Join.m_smul_right, emit, sealAt,
      m_real_right, Join.map_apply]
  | add _ _ ih ih' =>
    exact ((ih hf).add (ih' hf)).congr fun _ _ => Dust.of_eq (Ev.all (emit_add ..))
  | x i _ ih =>
    refine ((ih hf).coord hp i).congr fun y _ => Dust.of_eq ?_
    evt []
    simp only [emit, m_real_left, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun _ _ => smul_comm _ _ _)
  | rad e hu ih =>
    have hm := fit_rad hp e
    refine (ih (hm.packed hp hf)).congr fun y hy =>
      emit_exchange (a := fun k => radPow e (lam p k)) (fun _ _ => Ev.all rfl)
        (fun _ hk => hu.modt hy (band_bounds hk).1) ?_
    exact fun _ hk => hm.freq hp hf.envelope (band_bounds hk).1
  | ξ i hu ih =>
    let v : ℋ (X 3 → E) := fun x => (-Complex.I) • pd i f x
    have hv : Packed p v (s*p.tone) :=
      ((hf.spatial hp i).smul Dom.self_norm).mono (by dust [])
    refine ((ih hv).mono (4*Ep.p) (by dust [hp.tone_bd])).congr fun y hy =>
      emit_exchange (a := fun k => eta k i) (fun _ _ => Ev.all rfl)
        (fun _ hk => hu.modt hy (band_bounds hk).1) ?_
    intro k hk
    have hd := hf.hear_pd hp i (band_bounds hk).1
    have hd' : Dust ((-Complex.I) • (p.hear (pd i f) k -
        (Complex.I * (eta k i : ℂ)) • p.hear f k)) s := by dust +defeq [hd]
    refine hd'.congr ?_
    evt []
    rw [smul_sub, smul_smul, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    exact congrArg (· - _) ((ear p k).map_smul (-Complex.I) (pd i f)).symm

/-- A printed symbol gives profile approximation, including at exterior points. -/
theorem Print.approximate {D : (ℋ (X 3)) → Prop} (hu : Print p D u)
    (hp : Shape p) (hf : Packed p f s) (r : ℝ) :
    ∃ c : ℝ, ∃ g : ℋ (X 3 → F), Packed p g (s * K.val ^ c) ∧
      ∀ y : ℋ (X 3), D y → Ev (y ∈ tile) →
        K.g.Dom (emit p u f y - p.sealAt g y) (s * K.val ^ r) := by
  obtain ⟨v, hv, h⟩ := hu (r-1)
  obtain ⟨c, g, hg, he⟩ := hv.relay hp hf
  refine ⟨c, g, hg, fun y hy ht => ?_⟩
  have e := emit_bd (u := fun y k => u y k - v y k) hf hp (fun k hk => (h y hy k hk).dom)
  simp only [emit_sub] at e
  simpa only [sub_add_sub_cancel] using
    (e.trans (by dust [])).add (he y ht r)

end

open scoped EvRW

/-! ## Time-dependent symbol pullback -/

variable [Epoch] [Ladder] [Fact (Source.Good Ep.cfg Ep.rates)]
  {b : ℋ Birth} {t : ℋ ℝ} {x : ℋ (X 3)} {k : ℋ Key}

/-- Aligned arguments of a flying symbol, for fixed mode k. -/
def outlook [Cur] (b : Birth) (k : Key) (z : X 4) : PS.Z4 :=
  (X.cons (z 0) (b.pos (z 0) (X.tail z)), b.freq (z 0) (eta k))

theorem freq_dom (hp : Shape b.parcel) (ht : Air b t) (hk : Ev (k ∈ b.parcel.band))
    (i : Fin 3) : K.g.Dom (b.freq t (eta k) i) (b.L t) := by
  evrw [← Ray.realize (t := t) hp hk]
  cases i using Fin.cases with
  | zero =>
    simp only [Ray.pt, X.cons_zero]
    dust [lam_mag hk]
  | succ i =>
    simp only [Ray.pt, X.cons_succ, Pi.smul_apply]
    dust [lam_mag hk, Ray.param_bd ht hk i, ht.L_lo hp]

omit [Epoch] [Ladder] [Fact (Source.Good Ep.cfg Ep.rates)] in
theorem sym_head_uni {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (ℝ → E)} {s d : ℋ ℝ}
    (h : K.g.Sym ⊤ f t (fun _ => d) s) :
    K.g.Sym ⊤ (fun z => f (z 0)) (X.cons t x) (fun _ => d) s := by
  refine (sym_head (c := fun _ => d) h).cost ?_
  intro i; cases i using Fin.cases <;> exact Dom.refl

/-- Pullback respects caps with all input costs `fastT`, even in time
(factor `L` when differentiating frequency, but frequency cap is `fastT/L`). -/
theorem fits_outlook (hp : Shape b.parcel) (ht : Air b t) (hk : Ev (k ∈ b.parcel.band))
    (hx : Ev (x ∈ b.parcel.box)) :
    K.g.Fits ⊤ (outlook b k) (X.cons t x) (fun _ => fastT) (cpCapsT b t) := by
  have hl : K.Lo 0 fastT := by dust [fastT_mag]
  unfold outlook cpCapsT
  refine Fits.prodMk (Fits.of_inv ?_) (Fits.of_inv ?_)
  · intro i
    simp only [Axes.coord_pi]
    cases i using Fin.cases with
    | zero => simp only [X.cons_zero]; exact drift_coord _ (by dust [hl])
    | succ i =>
      simp only [X.cons_succ, Birth.pos_apply]
      refine (Drift.const _).add (Sym.drift ?_)
      have hxy : K.g.Sym ⊤ (fun z => z i.succ) (X.cons t x) (fun _ => fastT) 1 := by
        refine (drift_coord _ (by dust [hl])).sym ?_
        simp only [X.cons_succ]
        dust [hp.box_size hx, Ev.all (norm_le_pi_norm x i)]
      refine (((sym_head_uni (Birth.sym_scale b t i)).cost (fun _ => by dust [hl])).mul hxy).mono ?_
      unfold pslope
      dust [ht.scale_small i]
  · intro i
    simp only [Axes.coord_pi, Birth.freq_apply]
    refine ((sym_head_uni (Birth.sym_inv_scale b t i)).mul
      (Sym.const Dom.refl)).drift.reprice (fun _ => by dust [hl]) (fun _ => ?_)
    have e := freq_dom hp ht hk i
    simp only [Birth.freq_apply] at e
    dust [e, hl]

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [PS.Join A E F] [PS.Join.OK A E F]
  {a : ℋ (PS.Z4 → A)} {m : ℝ} {f : ℋ (X 4 → E)} {s : ℋ ℝ}

theorem outlook_sym (ha : FlightOK b t a m)
    (hp : Shape b.parcel) (ht : Air b t) (hk : Ev (k ∈ b.parcel.band))
    (hx : Ev (x ∈ b.parcel.box)) :
    K.g.Sym ⊤ (fun z => a (outlook b k z)) (X.cons t x)
      (fun _ => fastT) (K.val ^ m) :=
  (ha.sym _ _ (ht.near_pos hp hx) (ht.near_freq hp hk)).comp
    (f := outlook b k) (fits_outlook hp ht hk hx)

omit [Fact (Source.Good Ep.cfg Ep.rates)] in
theorem plane_fast (hk : Ev (k ∈ b.parcel.band)) :
    K.g.Sym ⊤ (plane k) x (fun _ => fastT) 1 := by
  refine plane_sym (fun i => ?_) x
  dust [(band_bounds hk).2.2, Ev.all (norm_le_pi_norm (eta k) i), fastT_mag]

omit [Fact (Source.Good Ep.cfg Ep.rates)] in
theorem band_one (hp : Shape b.parcel) : K.Bd 1 (b.parcel.band.card : ℋ ℝ) := by
  dust [hp.band_size, rad_mag]

theorem cpT_sym (ha : FlightOK b t a m)
    (hp : Shape b.parcel) (ht : Air b t) (hf : Roll b.parcel f t fastT s)
    (hx : Ev (x ∈ b.parcel.box)) :
    K.g.Sym ⊤ (cpOpT b a f) (X.cons t x) (X.cons fastT (fun _ => fastT))
      (K.val ^ m * (s * H.val ^ 18) * K.val ^ (1 : ℝ)) := by
  unfold cpOpT cpOp
  refine (sym_sum (A := 1 * (K.val ^ m * s)) (fun k hk => ?_)).mono ?_
  · exact (sym_tail (plane_fast hk)).smul (m_sym
      ((outlook_sym ha hp ht hk hx).cost (by intro i; cases i using Fin.cases <;> exact Dom.refl))
      (sym_head (sym_listen hf hp k)))
  · dust [band_one hp]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.PO
