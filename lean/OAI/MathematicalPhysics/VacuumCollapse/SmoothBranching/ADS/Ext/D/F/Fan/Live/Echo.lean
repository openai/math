module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Estimate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tree.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Ward
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender

/-!
# Echo algebra for live controls

In the final fan, the **echo** is a density calculation after
phase and scale normalization. This file handles its algebra,
including the special role of coatom enhancement, and the exact
mode extraction. See `Live.Reed` for the quotes at an actual
transaction; `Live.Letterpress` and `Live.Matinee` to apply
this to pay all old receipts.

(This `Live` calculation should not be confused with global
echo propagation or periodization, elsewhere in the project.)

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Live

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped Matrix

/-! ## Density echo: chart, normalization, and polynomial relations

Algebra for the leading emission calculation (cf. F1 in the geon construction).
Work with metric jets after boost and division by the incident carrier scale, and
volume convention as for the action trees. `Scan.echo` then computes minus the
Einstein density.

* `echo_snapshot`: pullback and scale change, vs. the literal spacetime
  calculation `Logic.dens`.
* `rel`, `rel_pi`: use ANY suitable arithmetic relation as in `EE.Rel` to
  compare echoes, e.g. for extraction of the desired Fourier mode.
* For the squarefree source `Scan.tip` calculated from such jets:
    * `Model.beat_tip`: comparison with virtual tree propagation, to be
      iterated through proper subsets.
    * `Scan.stress`: sum of opposite-pair stresses at full order where
      the coatom pole enhancement matters.

`Beat z a b` means unit prices (Price 0), with bonus z on the difference.
What are called cheap coefficients below are not amplified (they pay 0 without
weighting).
-/

section

inductive Depth
  | val
  | d (i : Fin 4)
  | dd (i j : Fin 4)

def Depth.freq {R} [Monoid R] (p : Fin 4 → R) : Depth → R
  | .val => 1
  | .d i => p i
  | .dd i j => p i * p j

/-- Input jet for the curvature polynomial. `di` is the inverse determinant of the
*head* metric, included as a separate input. -/
structure Scan (R : Type) where
  Λ : R
  di : R
  g : Depth → Tree.M R

namespace Scan

section
variable {R S X : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

/-- Sign as in `Tree.current` (depths divide out a factor iΩ per derivative).
Constant term of volume factor normalized to one. A polynomial (freeze
an iteration count `k` at least all sizes needed). -/
def echo (k : ℕ) (s : Scan R) : Tree.M R :=
  -EE.density s.Λ (Series.volMIt k EE.half s.di 1 (s.g .val))
    (s.g .val) (Series.invMIt k s.di (s.g .val))
    (fun i => s.g (.d i)) (fun i j => s.g (.dd i j))

theorem rel (P : EE.Rel R S) (k : ℕ) {s : Scan R} {t : Scan S}
    (hΛ : P.r 0 s.Λ t.Λ) (hi : P.r 0 s.di t.di) (hg : ∀ d, P.mat 0 (s.g d) (t.g d)) :
    P.mat 0 (s.echo k) (t.echo k) :=
  P.neg_mat (P.density hΛ (P.volMIt k P.half hi P.one (hg .val)) (hg .val)
    (P.invMIt k hi (hg .val)) (fun i => hg (.d i)) (fun i j => hg (.dd i j)))

theorem rel_pi (P : EE.Rel R (X → S)) (k : ℕ) {s : Scan R} {t : X → Scan S}
    (hΛ : P.r 0 s.Λ (fun x => (t x).Λ)) (hi : P.r 0 s.di (fun x => (t x).di))
    (hg : ∀ d, P.mat_pi 0 (s.g d) (fun x => (t x).g d)) :
    P.mat_pi 0 (s.echo k) (fun x => (t x).echo k) := by
  let u : Scan (X → S) := ⟨fun x => (t x).Λ, fun x => (t x).di,
    fun d => Matrix.of fun i j x => (t x).g d i j⟩
  intro i j
  refine P.family (rel P k (t := u) hΛ hi hg i j) fun x => ?_
  exact rel (.eval x) k (s := u) (t := t x) rfl rfl (fun _ _ _ => rfl) i j

end

variable {R σ : Type} [Field R] [CharZero R] [Finite σ]

private def agree (k : ℕ) : EE.Rel (Series σ R) (Series σ R) where
  r _ := Series.Agree {n | n.size ≤ k}
  mono h _ := h
  add := Series.Agree.add
  mul := Series.Agree.mul (MI.down_size k)
  neg := Series.Agree.neg
  zero := .refl _
  one := .refl _
  half := .refl _

theorem echo_eq (s : Scan (Series σ R)) (h : s.di 0 * (s.g .val).det 0 = 1)
    {k : ℕ} {n : MI σ} (hn : n.size ≤ k) :
    Series.mat (s.echo k) n =
      -Series.mat (EE.density s.Λ (Series.volM EE.half s.di 1 (s.g .val)) (s.g .val)
        (Series.invM s.di (s.g .val)) (fun i => s.g (.d i)) (fun i j => s.g (.dd i j))) n := by
  apply Matrix.ext; intro i j
  apply congrArg Neg.neg
  refine (agree k).density (p := 0) ?_ (Series.volMIt_agree _ _ h k) ?_
    (Series.invMIt_agree h k) ?_ ?_ i j hn <;> (repeat' intro) <;> rfl

/-- Plane jet. -/
def plane (p : σ → Tree.V R) (Y : Finset σ → Tree.M R) : Scan (Series σ R) where
  Λ := 0
  di := Tree.di Y
  g
    | .val => Tree.series Y
    | .d i => (Tree.planeD p).dm (Tree.series Y) i
    | .dd i j => (Tree.planeD p).ddm (Tree.series Y) i j

variable (p : σ → Tree.V R) (Y : Finset σ → Tree.M R)

theorem plane_g (d : Depth) (I : Finset σ) :
    Series.mat ((plane p Y).g d) (MI.mark I) = d.freq (Tree.mom p I) • Y I := by
  ext i j
  cases d <;> simp [plane, EE.CoordD.dm, EE.CoordD.ddm, Depth.freq,
    Tree.planeD_apply, Tree.series, mul_assoc]

theorem echo_plane (h : (Y ∅).det ≠ 0) {k : ℕ} {I : Finset σ} (hI : I.card ≤ k) :
    Series.mat ((plane p Y).echo k) (MI.mark I) = Tree.current p Y I := by
  rewrite [echo_eq _ ?_ (by rwa [MI.size_mark])]
  · rewrite [Tree.current]
    apply congrArg (fun x => -Series.mat x (MI.mark I))
    simp only [Tree.vol, Tree.inv, plane]
  rw [Series.det_zero]
  change Series.C _ _ * (Series.mat ((plane p Y).g .val) 0).det = _
  rw [Series.C_zero, ← MI.mark_empty, plane_g, Depth.freq, one_smul]
  exact inv_mul_cancel₀ h

/-! ### Boost, scale, and normalize

Pullback for the `Logic.dens` series at fixed clocks, followed by scaling the
metric by `a` and multiplying each derivative slot by `c`.
-/
section Focus

open Series
local notation "Cσ" => C (σ := σ)
local notation "M" => Tree.M (Series σ R)

private def rootVol (g : M) : Series σ R :=
  volM EE.half (C ((g.det 0)⁻¹)) 1 g

/-- The coefficient of density with unit normalized leading volume. -/
private def bare (n : MI σ) (Λ : R)
    (g : M) (dg : Fin 4 → M) (ddg : Fin 4 → Fin 4 → M) : Tree.M R :=
  mat (EE.density (C Λ) (rootVol g) g g⁻¹ dg ddg) n

private theorem rootVol_invariant {g q : M} {s : R} (hs : s ≠ 0)
    (h : q.det = C s * g.det) : rootVol q = rootVol g := by
  unfold rootVol volM
  rw [h, mul_apply_zero, C_zero, ← mul_assoc, ← map_mul, mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ hs, mul_one]

def focus (Λ a c : R)
    (q : M) (dq : Fin 4 → M) (ddq : Fin 4 → Fin 4 → M) : Scan (Series σ R) where
  Λ := C (a⁻¹ * c ^ 2 * Λ)
  di := Cσ (((Cσ a • q).det 0)⁻¹)
  g
    | .val => Cσ a • q
    | .d i => Cσ (a * c) • dq i
    | .dd i j => Cσ (a * c ^ 2) • ddq i j

private theorem echo_focus (Λ c : R) {a : R} {q : M} (ha : a ≠ 0) (hq : IsUnit q.det)
    (dq ddq) {k : ℕ} {n : MI σ} (hn : n.size ≤ k) :
    mat ((focus Λ a c q dq ddq).echo k) n = -((a⁻¹ ^ 2 * c ^ 2) • bare n Λ q dq ddq) := by
  have hdet : (Cσ a • q).det = C (a ^ 4) * q.det := by
    rw [Matrix.det_smul, map_pow, Fintype.card_fin]
  have h : Cσ ((Cσ a • q).det 0)⁻¹ (0 : MI σ) * (Cσ a • q).det 0 = 1 := by
    rw [C_zero, hdet, mul_apply_zero, C_zero]
    exact inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ ha) (isUnit_iff.mp hq).ne_zero)
  have hi : invM (Cσ ((Cσ a • q).det 0)⁻¹) (Cσ a • q) = Cσ a⁻¹ • q⁻¹ := by
    refine left_inv_eq_right_inv (invM_mul h) ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul, mul_inv_cancel₀ ha,
      map_one, one_smul, Matrix.mul_nonsing_inv _ hq]
  have hac : (Cσ a) * C a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  rewrite [echo_eq _ h hn]
  unfold bare
  rewrite [← EE.Formal.Coeff.smul]
  apply congrArg (fun x => -mat x n)
  simp only [focus, hi, map_mul, map_pow]
  rewrite [← rootVol, rootVol_invariant (pow_ne_zero _ ha) hdet]
  have e := EE.density_rescale hac (C c) 1 (C Λ) (rootVol q) q q⁻¹ dq ddq
  rw [one_mul, one_mul] at e
  exact e

open EE.Formal.Coeff in
private theorem bare_pull (n : MI σ) (Λ : R)
    {J : Tree.M R} {dJ ddJ} {g q : M} {dg ddg dq ddq}
    (h : EE.PullFacts ((Cσ).mapMatrix J) dJ ddJ g dg ddg q dq ddq)
    (hJ : IsUnit J.det) (hq : q = EE.pull ((Cσ).mapMatrix J) g) :
    bare n Λ q dq ddq = J⁻¹ * bare n Λ g dg ddg * (J⁻¹)ᵀ := by
  have he : J * bare n Λ q dq ddq * Jᵀ = bare n Λ g dg ddg := by
    have hv : rootVol q = rootVol g := by
      apply rootVol_invariant (pow_ne_zero 2 hJ.ne_zero)
      rw [hq, EE.pull, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        ← RingHom.map_det, map_pow, mul_right_comm, sq]
    have hh := h.density_pull (C Λ) (rootVol g) 1
    rw [one_mul, one_smul] at hh
    unfold bare
    rw [hv, ← left, ← right, ← map_transpose, hh]
  rw [← he, ← mul_assoc, ← mul_assoc, Matrix.nonsing_inv_mul _ hJ, one_mul, mul_assoc,
    ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hJ, Matrix.transpose_one, mul_one]

end Focus

/-! ### At fixed clocks -/

variable [Zoom] {α : Type} {ι : α → Type}
open EE EE.Formal Series

def slice (g : Logic.Meter σ ι) (θ : Clocks ι) : Tensor σ (Fin 4) K KC :=
  ⟨fun n x => g n (θ, x)⟩

private theorem bare_logic_aux {g : Logic.Meter σ ι} {z}
    (hg : (g 0 z).det ≠ 0) (Λ : KC) :
    Logic.pack (Logic.dens Λ g) z =
      C (σ := σ) (KC.sqrt (-(g 0 z).det)) • EE.density (C Λ) (rootVol (Logic.pack g z))
        (Logic.pack g z) (Logic.pack g z)⁻¹
        (fun i => Logic.pack (Logic.dxMeter i g) z)
        (fun i j => Logic.pack (Logic.dxMeter i (Logic.dxMeter j g)) z) := by
  have hv : Logic.point (Logic.volume g) z =
      C (KC.sqrt (-(g 0 z).det)) * rootVol (Logic.pack g z) := by
    rw [Logic.point_volume hg, map_half, rootVol, volM, volM, Series.det_zero, one_mul,
      show Series.head.mapMatrix (Logic.pack g z) = g 0 z from rfl]
  have hi : (Logic.pack g z)⁻¹ = Logic.pack (Logic.upper g) z :=
    Matrix.inv_eq_left_inv (Logic.upper_mul hg)
  rw [Logic.pack_dens, hv, hi,
    EE.density, EE.density, smul_smul, mul_left_comm]

omit [Finite σ] in
private theorem slice_pack (g : Logic.Meter σ ι) (θ : Clocks ι) (x : K4) :
    packM (slice g θ) x = Logic.pack g (θ, x) ∧
    packDM (slice g θ) x = (fun i => Logic.pack (Logic.dxMeter i g) (θ, x)) ∧
    packDDM (slice g θ) x =
      (fun i j => Logic.pack (Logic.dxMeter i (Logic.dxMeter j g)) (θ, x)) :=
  ⟨rfl, rfl, rfl⟩

private theorem bare_logic {g : Logic.Meter σ ι} {θ : Clocks ι} {x : K4}
    (hg : (g 0 (θ, x)).det ≠ 0) {v : KC}
    (hv : KC.sqrt (-(g 0 (θ, x)).det) = v) (h : v ≠ 0) (Λ : KC) (n : MI σ) :
    bare n Λ (packM (slice g θ) x) (packDM (slice g θ) x) (packDDM (slice g θ) x) =
      v⁻¹ • Logic.dens Λ g n (θ, x) := by
  change _ = v⁻¹ • mat (Logic.pack (Logic.dens Λ g) (θ, x)) n
  obtain ⟨h0, h1, h2⟩ := slice_pack g θ x
  rw [bare, h0, h1, h2, bare_logic_aux hg, hv, Coeff.smul, inv_smul_smul₀ h]

/-- Pulled, scaled scan at fixed clocks. -/
def snapshot (Λ a c : KC) (f : K4 → K4) (x : K4)
    (g : Logic.Meter σ ι) (θ : Clocks ι) : Scan (Series σ KC) :=
  let q := Formal.pull f (slice g θ)
  focus Λ a c (packM q x) (packDM q x) (packDDM q x)

/-- Exact chart identity; `v` is the unboosted volume at the head. -/
theorem echo_snapshot [Cal.ZoomTheory] [EE.Theory] (Λ c : KC)
    {a v : KC} (ha : a ≠ 0) {f : K4 → K4} {x : K4} (hf : Spot.IsChartAt f x)
    {g : Logic.Meter σ ι} {θ : Clocks ι} (hg : IsMetricAt (slice g θ) (f x))
    (hv : KC.sqrt (-(g 0 (θ, f x)).det) = v) (h : v ≠ 0)
    {k : ℕ} {n : MI σ} (hn : n.size ≤ k) :
    mat ((snapshot Λ a c f x g θ).echo k) n =
      (-(a⁻¹ ^ 2 * c ^ 2 * v⁻¹)) •
      ((Spot.jac KC f x)⁻¹ * Logic.dens Λ g n (θ, f x) * (Spot.jac KC f x)⁻¹ᵀ) := by
  have hp := Formal.pullFacts hf hg
  rw [snapshot, echo_focus _ _ ha hp.isMetricJet.isUnit_det _ _ hn,
    bare_pull _ _ hp (hf.jet KC).isUnit_det packM_pull,
    bare_logic hg.det_ne hv h, Matrix.mul_smul, Matrix.smul_mul, smul_smul, neg_smul]

/-- Normalized jet of an actual field. -/
def rake (c : KC) (d : Depth) (b : K4 → Tree.M KC) (x : K4) : Tree.M KC :=
  match d with
  | .val => b x
  | .d i => c • Spot.dm b x i
  | .dd i j => c ^ 2 • Spot.ddm b x i j

theorem rake_linear [Cal.ZoomTheory] (c : KC) (d : Depth) :
    Spot.LocalLinear (rake c d) where
  add hh hk := by cases d <;>
    simp only [rake, Spot.dm_add hh hk, Spot.ddm_add hh hk, Pi.add_apply, smul_add]
  smul a hh := by
    cases d
    · rfl
    · rw [rake, rake, Spot.dm_const_smul _ hh, Pi.smul_apply, smul_comm]
    · rw [rake, rake, Spot.ddm_const_smul _ hh, Pi.smul_apply, Pi.smul_apply, smul_comm]
  congr hh e := by cases d <;>
    simp only [rake, Cal.hood_self e, Spot.dm_congr hh e, Spot.ddm_congr hh e]

variable (Λ a c : KC) (f : K4 → K4) (x : K4) (g : Logic.Meter σ ι) (θ : Clocks ι)

theorem snapshot_di :
    (snapshot Λ a c f x g θ).di =
      C ((a • Spot.pull f (slice g θ 0) x).det⁻¹) := by
  simp only [snapshot, focus, Series.det_zero]
  have e := Coeff.smul (0 : MI σ) a (packM (Formal.pull f (slice g θ)) x)
  apply congrArg (fun b : Tree.M KC => C (b.det⁻¹))
  exact e

theorem snapshot_g [Cal.ZoomTheory] (d : Depth) (n : MI σ)
    (h : Cal.niceM (Spot.pull f (slice g θ n)) x) :
    mat ((snapshot Λ a c f x g θ).g d) n =
      rake c d (fun y => a • Spot.pull f (slice g θ n) y) x := by
  rw [(rake_linear ..).smul _ h]
  cases d <;> simp only [rake, snapshot, focus, Coeff.smul, smul_smul] <;> rfl

end Scan

open Logic

/-! ### Close comparisons at unit scale -/

/-- Both pay 0; difference pays z. -/
abbrev Beat {A : Type} [Prices A] [Sub A] (z : ℝ) := PairPay (A := A) z 0

namespace Beat

variable {z : ℝ} {A : Type} [Prices A]

theorem gap [Sub A] {a b : A} (h : Beat z a b) : Price z (a-b) := by
  simpa only [zero_add] using h.diff

section

variable [AddCommGroup A] [PriceGroup A] {a b c : A}

theorem symm (h : Beat z a b) : Beat z b a :=
  ⟨h.right, h.left, h.diff.sub_symm⟩

theorem trans (h : Beat z a b) (k : Beat z b c) : Beat z a c :=
  ⟨h.left, k.right, h.diff.sub_trans k.diff⟩

theorem by_right (hz : 0 ≤ z) (hb : Price 0 b) (h : Price z (a-b)) : Beat z a b :=
  ⟨by simpa using (h.mono hz).add hb, hb, by rwa [zero_add]⟩

end

theorem times [Ring A] [PriceGroup A] [PriceMul A] {a b c d : A}
    (h : Beat z a b) (k : Beat z c d) : Beat z (a*c) (b*d) := by
  simpa only [zero_add] using h.mul k

variable [Zoom]

def rel (z : ℝ) : EE.Rel KC KC where
  r _ := Beat z
  mono h _ := h
  zero := .zero
  one := .refl Price.one
  half := .refl price_half
  add := PairPay.add
  neg := PairPay.neg
  mul := times

theorem smat {a b : KC} {x y : Tree.M KC} (h : Beat z a b) (k : Beat z x y) :
    Beat z (a • x) (b • y) :=
  PairPay.matrix fun i j => h.times (k.entry i j)

theorem det {x y : Tree.M KC} (h : Beat z x y) : Beat z x.det y.det :=
  (rel z).det (p := 0) h.entry

theorem inv {a b : KC} (hz : 0 < z) (h : Beat z a b) (hb : Low 0 b) :
    Beat z a⁻¹ b⁻¹ := by
  have ha : Low 0 a := by simpa using hb.add (h.gap.high hz)
  have ha' : Price 0 a⁻¹ := by simpa using ha.inv
  have hb' : Price 0 b⁻¹ := by simpa using hb.inv
  apply by_right hz.le hb'
  rw [inv_sub_inv ha.ne_zero hb.ne_zero, div_eq_mul_inv, mul_inv]
  simpa using h.gap.sub_symm.mul (ha'.mul hb')

end Beat

namespace Scan

open MI (mark)
open Series
open scoped Classical

/-! ### Squarefree jets; the good-frequency current -/

variable [Zoom] {z : ℝ} {σ : Type} [Finite σ]

/-- Excise the desired output label's own field coefficient. -/
def only (Λ : KC) (g : Depth → Finset σ → Tree.M KC) (I : Finset σ) :
    Scan (Series σ KC) where
  Λ := C Λ
  di := C ((g .val ∅).det⁻¹)
  g d := Tree.series fun J => if J ⊂ I then g d J else 0

theorem only_g (Λ : KC) (g : Depth → Finset σ → Tree.M KC) (I J : Finset σ)
    (d : Depth) [Decidable (J ⊂ I)] :
    mat ((only Λ g I).g d) (mark J) = if J ⊂ I then g d J else 0 := by
  apply Matrix.ext; intro i j
  by_cases h : J ⊂ I <;> simp [only, Tree.series, h]

/-- Nonlinear source from strict-subset good-mode jets (in echo normalization). -/
def tip (Λ : KC) (g : Depth → Finset σ → Tree.M KC) (I : Finset σ) : Tree.M KC :=
  mat ((only Λ g I).echo I.card) (mark I)

/-! ### Comparison for a proper output -/

private def part (z : ℝ) (L : Finset σ) (a b : Series σ KC) :=
  ∀ J, J ⊆ L → Beat z (a (mark J)) (b (mark J))

private theorem marked_c {J : Finset σ} (h : J.Nonempty) (a : KC) :
    C a (mark J) = 0 := by
  have he : mark J ≠ 0 := by rw [← MI.mark_empty, Ne, MI.mark_inj]; exact h.ne_empty
  simp [C_apply, he]

private theorem part_c {L : Finset σ} {a b : KC} (h : Beat z a b) : part z L (C a) (C b) := by
  intro J _
  rcases J.eq_empty_or_nonempty with rfl | hj
  · simpa using h
  · rw [marked_c hj, marked_c hj]
    exact .zero

private def partRel (z : ℝ) (L : Finset σ) : EE.Rel (Series σ KC) (Series σ KC) where
  r _ := part z L
  mono h _ := h
  zero _ _ := .zero
  one := by simpa using part_c (z := z) (L := L) (.refl Price.one)
  half := by
    simpa only [EE.map_half] using part_c (z := z) (L := L) (.refl price_half)
  add h k J hj := (h J hj).add (k J hj)
  neg h J hj := (h J hj).neg
  mul h k J hj := by
    rw [mul_mark, mul_mark]
    exact PairPay.sum fun K hK =>
      (h K ((Finset.mem_powerset.mp hK).trans hj)).times (k _ (Finset.sdiff_subset.trans hj))

/-- Proper-output estimate. It assumes unit prices without any coatom
reweighting on all strict inputs. -/
theorem tip_beat {Λ : KC} {g : Depth → Finset σ → Tree.M KC} {I : Finset σ}
    (hI : I.Nonempty) (hz : 0 < z) (hΛ : Price z Λ)
    {p : σ → Tree.V KC} {Y : Finset σ → Tree.M KC}
    (hd : Low 0 (Y ∅).det) (h0 : Y I = 0)
    (hg : ∀ J, J ⊂ I → ∀ d, Beat z (g d J) (d.freq (Tree.mom p J) • Y J)) :
    Beat z (tip Λ g I) (Tree.current p Y I) := by
  rw [tip, ← echo_plane p Y hd.ne_zero le_rfl]
  apply PairPay.matrix
  intro i j
  refine rel (partRel z I) I.card (s := only Λ g I) (t := plane p Y) ?_ ?_ ?_ i j I le_rfl
  · change part z I (C Λ) 0
    rw [← C.map_zero]
    exact part_c (Beat.by_right hz.le Price.zero (by simpa))
  · have h := hg ∅ (Finset.empty_ssubset.mpr hI) .val
    rw [Depth.freq, one_smul] at h
    exact part_c (h.det.inv hz hd)
  · intro d a b J hj
    rw [← mat_apply, ← mat_apply]
    apply PairPay.entry
    rw [only_g, plane_g]
    rcases eq_or_lt_of_le hj with rfl | hs
    · rw [ite_eq_right (lt_irrefl _), h0, smul_zero]
      exact .zero
    · rw [ite_eq_left hs]
      exact hg J hs d

end Scan

namespace Scan

/-! ### Comparison at the full output

Here the proper channels close to the pole arrive with an extra inverse `ρ`.
After multiplying through by `ρ`, only pairs contribute. The ring relation to
use compares **simultaneously** with an array of two-leg problems. It compares
each singleton and each `ρ`-weighted coatom against the corresponding single
inputs, but at top compares the `ρ`-weighted label to the **sum** over the full
pair labels. Thus we get the pole extraction by multiplicative algebra alone.
-/

open Finset
open MI (mark)
open Series

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem mul_full {R : Type} [Semiring R] (a b : Series σ R) (L : Finset σ)
    (h : L.Nonempty) :
    (a*b) (mark L) = a 0 * b (mark L) + a (mark L) * b 0 +
      ∑ J ∈ (L.powerset.erase ∅).erase L, a (mark J) * b (mark (L \ J)) := by
  rw [mul_mark, ← add_sum_erase _ _ (by simp : ∅ ∈ L.powerset),
    ← add_sum_erase _ _ (by simp [h.ne_empty] : L ∈ L.powerset.erase ∅)]
  rw [sdiff_empty, Finset.sdiff_self, MI.mark_empty, add_assoc]

private theorem mul_sing {R : Type} [Semiring R] (a b : Series σ R) (i : σ) :
    (a*b) (mark {i}) = a 0 * b (mark {i}) + a (mark {i}) * b 0 := by
  rw [mul_full _ _ _ (singleton_nonempty i)]
  have e : (({i} : Finset σ).powerset.erase ∅).erase {i} = ∅ := by
    ext J
    simp [subset_singleton_iff]
    grind
  rw [e, sum_empty, add_zero]

private theorem mul_two {R : Type} [Semiring R] (a b : Series Bool R) :
    (a*b) (mark univ) = a 0 * b (mark univ) + a (mark univ) * b 0 +
      (a (mark {false}) * b (mark {true}) + a (mark {true}) * b (mark {false})) := by
  rw [mul_full _ _ _ univ_nonempty,
    show (univ.powerset.erase ∅).erase univ = {{false}, {true}} by decide,
    sum_insert (by decide), sum_singleton,
    show univ \ {false} = {true} by decide, show univ \ {true} = {false} by decide]

private theorem split_sum {A : Type} [AddCommMonoid A]
    (m : 3 ≤ Fintype.card σ) (f : Finset σ → A) :
    let S := ((univ : Finset σ).powerset.erase ∅).erase univ
    ∑ J ∈ S, f J = ∑ i, (f {i} + f ({i} : Finset σ)ᶜ) +
      ∑ J ∈ S.filter (fun J => J.card ≠ 1 ∧ Jᶜ.card ≠ 1), f J := by
  intro S
  rw [← sum_filter_add_sum_filter_not S (fun J => J.card = 1),
    ← sum_filter_add_sum_filter_not (S.filter (fun J => ¬ J.card = 1)) (fun J => Jᶜ.card = 1),
    filter_filter, filter_filter, ← add_assoc, sum_add_distrib]
  have hs (i : σ) : ({i} : Finset σ) ≠ univ := by
    intro e
    apply (by omega : Fintype.card σ ≠ 1)
    rw [← card_univ, ← e, card_singleton]
  apply congrArg (· + _)
  apply congrArg₂ (· + ·)
  · symm
    apply sum_bij (fun i _ => {i})
    · intro i _; simp [S, hs]
    · intro i _ j _; simp
    · intro J hJ
      obtain ⟨i, rfl⟩ := card_eq_one.mp (mem_filter.mp hJ).2
      exact ⟨i, mem_univ i, rfl⟩
    · intros; rfl
  · symm
    apply sum_bij (fun i _ => ({i} : Finset σ)ᶜ)
    · intro i _
      simp [S, hs, card_compl]
      omega
    · intro i _ j _; simp
    · intro J hJ
      obtain ⟨i, hi⟩ := card_eq_one.mp (mem_filter.mp hJ).2.2
      exact ⟨i, mem_univ i, by rw [← hi, compl_compl]⟩
    · intros; rfl

variable [Zoom] {z : ℝ} {ρ : KC}

structure Pole (z : ℝ) (ρ : KC) (a : Series σ KC) (b : σ → Series Bool KC) : Prop where
  cheap : ∀ J : Finset σ, J.card + 2 ≤ Fintype.card σ → Price 0 (a (mark J))
  common : ∀ i j, b i 0 = b j 0
  head : ∀ i, Beat z (a 0) (b i 0)
  sing : ∀ i, Beat z (a (mark {i})) (b i (mark {false}))
  coat : ∀ i, Beat z (ρ * a (mark ({i} : Finset σ)ᶜ)) (b i (mark {true}))
  full : Beat z (ρ * a (mark univ)) (∑ i, b i (mark univ))

section
variable (m : 3 ≤ Fintype.card σ)
include m

omit [Zoom] in
private theorem size_coat (i : σ) :
    (({i} : Finset σ)ᶜ).card + 1 = Fintype.card σ := by
  rw [card_compl, card_singleton]; omega

omit [Zoom] [DecidableEq σ] in
private theorem pop : (univ : Finset σ).Nonempty :=
  card_pos.mp (by rw [card_univ]; omega)

private theorem pole_c {a b : KC} (h : Beat z a b) :
    Pole z ρ (C a) (fun _ : σ => C b) where
  cheap J _ := (show Beat z (C a (mark J)) (C b (mark J)) from part_c h J le_rfl).left
  common _ _ := rfl
  head _ := by simpa using h
  sing i := by rw [marked_c (singleton_nonempty _), marked_c (singleton_nonempty _)]; exact .zero
  coat i := by
    have hi : (({i} : Finset σ)ᶜ).Nonempty :=
      card_pos.mp (by have := size_coat m i; omega)
    rw [marked_c hi, marked_c (singleton_nonempty _), mul_zero]
    exact .zero
  full := by
    simp only [marked_c (pop m), marked_c (σ := Bool) univ_nonempty, sum_const_zero, mul_zero]
    exact .zero

variable (hr : Beat z ρ 0)
include hr
variable {a a' : Series σ KC} {b b' : σ → Series Bool KC}
    (ha : Pole z ρ a b) (ha' : Pole z ρ a' b')
include ha ha'

omit m in
private theorem drop_cost {J K : Finset σ}
    (hj : J.card + 2 ≤ Fintype.card σ) (hk : K.card + 2 ≤ Fintype.card σ) :
    Beat z (ρ * (a (mark J) * a' (mark K))) 0 := by
  have h : Price 0 (a (mark J) * a' (mark K)) := by
    simpa only [zero_add] using (ha.cheap _ hj).mul (ha'.cheap _ hk)
  simpa only [zero_mul] using hr.times (.refl h)

omit m hr ha ha' in
private theorem add_loss {ι : Type} {S : Finset ι} {f : ι → KC} {a b : KC}
    (h : Beat z a b) (k : ∀ i ∈ S, Beat z (f i) 0) :
    Beat z (a + ∑ i ∈ S, f i) b := by
  simpa using h.add (PairPay.sum k)

private theorem pole_mul_coat (i : σ) :
    Beat z (ρ * (a*a') (mark ({i} : Finset σ)ᶜ)) ((b i*b' i) (mark {true})) := by
  let L := ({i} : Finset σ)ᶜ
  have hL : L.card + 1 = Fintype.card σ := size_coat m i
  rw [mul_sing, mul_full _ _ L (card_pos.mp (by omega)), mul_add, mul_add, mul_sum]
  rw [mul_left_comm ρ (a 0), ← mul_assoc ρ]
  apply add_loss (((ha.head i).times (ha'.coat i)).add ((ha.coat i).times (ha'.head i)))
  intro J hj
  obtain ⟨neL, hj⟩ := mem_erase.mp hj
  obtain ⟨hne, hj⟩ := mem_erase.mp hj
  have hsub := mem_powerset.mp hj
  have := card_lt_card (lt_of_le_of_ne hsub neL)
  have := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
  apply drop_cost hr ha ha' (by omega)
  rw [card_sdiff_of_subset hsub]
  omega

private theorem pole_mul_full :
    Beat z (ρ * (a*a') (mark univ)) (∑ i, (b i*b' i) (mark univ)) := by
  have univ_sdiff (J : Finset σ) : univ \ J = Jᶜ := rfl
  obtain ⟨j, _⟩ := pop m
  simp only [mul_two]
  rw [sum_add_distrib, sum_add_distrib, mul_full _ _ _ (pop m), split_sum m,
    ← add_assoc, mul_add, mul_sum]
  apply add_loss
  · rw [mul_add, mul_add, mul_sum]
    refine PairPay.add (PairPay.add ?_ ?_) (PairPay.sum fun i _ => ?_)
    · rw [mul_left_comm, show (∑ i, b i 0 * b' i (mark univ)) =
        b j 0 * (∑ i, b' i (mark univ)) from by
          rw [mul_sum]; apply sum_congr rfl; intro i _; rw [ha.common i j]]
      exact (ha.head j).times ha'.full
    · rw [← mul_assoc, show (∑ i, b i (mark univ) * b' i 0) =
        (∑ i, b i (mark univ)) * b' j 0 from by
          rw [sum_mul]; apply sum_congr rfl; intro i _; rw [ha'.common i j]]
      exact ha.full.times (ha'.head j)
    · rw [mul_add, mul_left_comm, ← mul_assoc ρ, univ_sdiff, univ_sdiff, compl_compl]
      exact ((ha.sing i).times (ha'.coat i)).add ((ha.coat i).times (ha'.sing i))
  · intro J hj
    simp only [mem_filter, mem_erase, card_compl] at hj
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr hj.1.2.1)
    have := card_lt_card (lt_of_le_of_ne (subset_univ J) hj.1.1)
    rw [card_univ] at this
    apply drop_cost hr ha ha' (by omega)
    rw [univ_sdiff, card_compl]
    omega

private theorem pole_mul : Pole z ρ (a*a') (b*b') where
  cheap J hJ := by
    rw [mul_mark]
    apply Price.sum
    intro K hK
    have h := card_le_card (mem_powerset.mp hK)
    have h' := card_le_card (sdiff_subset (t := K) (s := J))
    simpa only [zero_add] using
      (ha.cheap K (by omega)).mul (ha'.cheap (J \ K) (by omega))
  common i j := by
    simp only [Pi.mul_apply, mul_apply_zero]
    rw [ha.common i j, ha'.common i j]
  head i := by
    rw [Pi.mul_apply, mul_apply_zero, mul_apply_zero]
    exact (ha.head i).times (ha'.head i)
  sing i := by
    rw [Pi.mul_apply, mul_sing, mul_sing]
    exact ((ha.head i).times (ha'.sing i)).add ((ha.sing i).times (ha'.head i))
  coat := pole_mul_coat m hr ha ha'
  full := pole_mul_full m hr ha ha'

end

private def poleRel (m : 3 ≤ Fintype.card σ) (h : Beat z ρ 0) :
    EE.Rel (Series σ KC) (σ → Series Bool KC) where
  r _ := Pole z ρ
  mono h _ := h
  mul := pole_mul m h
  zero := by simpa using! pole_c (z := z) (ρ := ρ) m .zero
  one := by simpa using! pole_c (z := z) (ρ := ρ) m (.refl Price.one)
  half := by
    have e : (EE.half : σ → Series Bool KC) = fun _ => EE.half :=
      funext fun i => EE.map_half (Pi.evalRingHom (fun _ => Series Bool KC) i)
    rw [e]
    simpa only [EE.map_half] using pole_c (z := z) (ρ := ρ) m (.refl price_half)
  add ha ha' := {
    cheap := fun J hJ => (ha.cheap J hJ).add (ha'.cheap J hJ)
    common := fun i j => congrArg₂ (· + ·) (ha.common i j) (ha'.common i j)
    head := fun i => (ha.head i).add (ha'.head i)
    sing := fun i => (ha.sing i).add (ha'.sing i)
    coat := fun i => by rw [Series.add_apply, mul_add]; exact (ha.coat i).add (ha'.coat i)
    full := by
      simp only [Series.add_apply, mul_add, Pi.add_apply, sum_add_distrib]
      exact ha.full.add ha'.full }
  neg ha := {
    cheap := fun J hJ => (ha.cheap J hJ).neg
    common := fun i j => congrArg (- ·) (ha.common i j)
    head := fun i => (ha.head i).neg
    sing := fun i => (ha.sing i).neg
    coat := fun i => by rw [Series.neg_apply, mul_neg]; exact (ha.coat i).neg
    full := by
      simp only [Series.neg_apply, mul_neg, Pi.neg_apply, sum_neg_distrib]
      exact ha.full.neg }

private def bits (G h r : Tree.M KC) (J : Finset Bool) : Tree.M KC :=
  if J = ∅ then G else if J = {false} then h else if J = {true} then r else 0

private def signs (p : Tree.V KC) : Bool → Tree.V KC
  | false => p
  | true => -p

private def duplex (G : Tree.M KC) (p : Tree.V KC) (h r : Tree.M KC) :=
  plane (signs p) (bits G h r)

private theorem duplex_echo [Tree.Theory] {G h r : Tree.M KC} {p : Tree.V KC}
    (hG : EE.IsMetric G) (hh : Tree.Polar G p h) (hr : Tree.Polar G (-p) r)
    {k : ℕ} (hk : 2 ≤ k) :
    mat ((duplex G p h r).echo k) (mark univ) =
      (-EE.pair (EE.raise G⁻¹ h) r) • Matrix.vecMulVec (G⁻¹ *ᵥ p) (G⁻¹ *ᵥ p) := by
  have ok : Tree.FieldOK (bits G h r) univ := by
    refine ⟨hG, fun J _ => ?_⟩
    unfold bits
    split_ifs
    · exact hG.isSymm
    · exact hh.symm
    · exact hr.symm
    · exact Matrix.isSymm_zero
  rw [duplex, echo_plane _ _ ok.metric.isUnit_det.ne_zero (by simpa)]
  exact (ok.fieldFacts (signs p)).opposite (i := false) (j := true)
    (by decide) (by decide) rfl hh hr

variable {Λ : KC} {g : Depth → Finset σ → Tree.M KC}
  {p : σ → Tree.V KC} {G : Tree.M KC} {h r : σ → Tree.M KC}
  (m : 3 ≤ Fintype.card σ)
  (head : ∀ d : Depth, Beat z (g d ∅) (d.freq (0 : Tree.V KC) • G))
  (cheap : ∀ J : Finset σ, J.card + 2 ≤ Fintype.card σ → ∀ d, Price 0 (g d J))
  (sing : ∀ i (d : Depth), Beat z (g d {i}) (d.freq (p i) • h i))
  (coat : ∀ i (d : Depth), Beat z (ρ • g d (({i} : Finset σ)ᶜ)) (d.freq (-p i) • r i))

include m head cheap sing coat

private theorem pole_g (d : Depth) (i j : Fin 4) :
    Pole z ρ ((only Λ g univ).g d i j)
      (fun l => (duplex G (p l) (h l) (r l)).g d i j) := by
  have strict (J : Finset σ) (hJ : J.card < Fintype.card σ) : J ⊂ univ :=
    lt_of_le_of_ne (subset_univ _) (by rintro rfl; simp at hJ)
  have e (l) : (duplex G (p l) (h l) (r l)).g d i j 0 = (d.freq (0 : Tree.V KC) • G) i j := by
    rw [duplex, ← MI.mark_empty, ← mat_apply, plane_g, Tree.mom, sum_empty]
    rfl
  constructor
  · intro J hJ
    rw [← mat_apply, only_g, ite_eq_left (strict J (by omega))]
    exact cheap J hJ d i j
  · intro l l'; rw [e, e]
  · intro l
    rw [e, ← MI.mark_empty, ← mat_apply, only_g, ite_eq_left (empty_ssubset.mpr (pop m))]
    exact (head d).entry i j
  · intro l
    rw [duplex, ← mat_apply, ← mat_apply, only_g, plane_g, Tree.mom, sum_singleton,
      ite_eq_left (strict _ (by rw [card_singleton]; omega))]
    exact (sing l d).entry i j
  · intro l
    rw [duplex, ← mat_apply, ← mat_apply, only_g, plane_g, Tree.mom, sum_singleton,
      ite_eq_left (strict _ (by have := size_coat m l; omega))]
    exact (coat l d).entry i j
  · rw [← mat_apply, only_g, ite_eq_right (lt_irrefl _), Matrix.zero_apply, mul_zero,
      sum_eq_zero (fun l _ => ?_)]
    · exact .zero
    · rw [duplex, ← mat_apply, plane_g,
        show bits G (h l) (r l) univ = 0 from rfl, smul_zero, Matrix.zero_apply]

/-- Opposite-pair stress estimate with all coatom residues included. -/
theorem stress [Tree.Theory] (hz : 0 < z) (hρ : Price z ρ) (hΛ : Price z Λ)
    (hG : EE.IsMetric G) (hd : Low 0 G.det)
    (hh : ∀ i, Tree.Polar G (p i) (h i))
    (hr : ∀ i, Tree.Polar G (-p i) (r i)) :
    Beat z (ρ • tip Λ g univ)
      (∑ i, (-EE.pair (EE.raise G⁻¹ (h i)) (r i)) •
        Matrix.vecMulVec (G⁻¹ *ᵥ p i) (G⁻¹ *ᵥ p i)) := by
  let k := (univ : Finset σ).card
  have hk : 2 ≤ k := by dsimp [k]; omega
  have br : Beat z ρ 0 := Beat.by_right hz.le Price.zero (by simpa)
  simp only [← fun i => duplex_echo hG (hh i) (hr i) hk, tip]
  apply PairPay.matrix
  intro i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mat_apply]
  refine Pole.full (rel_pi (poleRel m br) k
    (s := only Λ g univ) (t := fun i => duplex G (p i) (h i) (r i))
    ?_ ?_ (pole_g m head cheap sing coat) i j)
  · change Pole z ρ (C Λ) (fun _ => 0)
    rw [← C.map_zero]
    exact pole_c m (Beat.by_right hz.le Price.zero (by simpa))
  · have hb := head .val
    rw [Depth.freq, one_smul] at hb
    exact pole_c m (hb.det.inv hz hd)

end Scan

/-! ### Tree iteration conveniences -/

namespace Model

open Ext.Tree

variable [Zoom] {σ : Type} [Finite σ]
variable (G : M KC) (p : σ → V KC) (h : σ → M KC) (v : Finset σ → V KC)

private theorem build_lt {L I : Finset σ} (hs : I ⊂ L) :
    build G p h {J | J ⊂ L} v I = build G p h Set.univ v I := by
  classical
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rw [build_eq, build_eq, ite_eq_left (show I ∈ {J | J ⊂ L} from hs), ite_eq_left (Set.mem_univ I)]
    have e : (fun J => if J ⊂ I then build G p h {J | J ⊂ L} v J else 0) =
        (fun J => if J ⊂ I then build G p h Set.univ v J else 0) := by
      funext J
      split
      · exact ih J ‹_› (lt_trans ‹_› hs)
      · rfl
    rw [e]

private theorem build_cut {I : Finset σ} (hi : 2 ≤ I.card) :
    build G p h {J | J ⊂ I} v I = 0 := by
  rw [build_eq, ite_eq_right (Finset.card_pos.mp (by omega : 0 < I.card)).ne_empty,
    ite_eq_right (by omega), ite_eq_right]
  exact lt_irrefl I

/-- The unrestricted recursion step. -/
theorem step [Tree.Theory] {I : Finset σ} (hi : 2 ≤ I.card) :
    build G p h Set.univ v I =
      propagator G (mom p I) (v I) (tip G p h v I) := by
  rw [build_eq, ite_eq_right (Finset.card_pos.mp (by omega : 0 < I.card)).ne_empty,
    ite_eq_right (by omega), ite_eq_left (Set.mem_univ _), tip]
  apply congrArg
  refine (maps_output (φ := RingHom.id KC) (fun _ _ => rfl) ?_).current
  intro J hj
  rcases eq_or_lt_of_le hj with rfl | hs
  · rw [ite_eq_right (lt_irrefl _), build_cut G p h v hi]; rfl
  · rw [ite_eq_left hs, build_lt G p h v hs]; rfl

variable {G p h v} {I L : Finset σ} {z : ℝ}

/-- Proper-output estimate against the unrestricted tree recursion. -/
theorem beat_tip {Λ : KC} {g : Depth → Finset σ → M KC} (hi : 2 ≤ I.card)
    (hz : 0 < z) (hΛ : Price z Λ) (hd : Low 0 G.det)
    (hg : ∀ J, J ⊂ I → ∀ d, Beat z (g d J)
      (d.freq (mom p J) • build G p h Set.univ v J)) :
    Beat z (Scan.tip Λ g I) (tip G p h v I) := by
  unfold tip
  apply Scan.tip_beat (Finset.card_pos.mp (by omega)) hz hΛ _ (build_cut G p h v hi)
  · intro J hj d
    rw [build_lt G p h v hj]
    exact hg J hj d
  · simpa using hd

variable [Tree.Theory]

theorem tip_facts (hs : Shell G p h L) (hl : I ⊂ L) (hi : 2 ≤ I.card) :
    (tip G p h v I).IsSymm ∧ mom p I ᵥ* tip G p h v I = 0 := by
  have hm : Inputs G p h I :=
    ⟨hs.metric, fun i hi => hs.symm i (hl.1 hi), fun i hi => hs.symbol i (hl.1 hi)⟩
  refine ⟨((hm.inputFacts.field _ v).fieldFacts p).symm, hm.inputFacts.tip_conserved hi ?_ v⟩
  intro J hJ hd
  have := Finset.card_lt_card (show J ⊂ I from hd)
  have := Finset.card_lt_card hl
  exact hs.hard J (hJ.trans hl.1) ⟨hJ.trans hl.1, by omega⟩

theorem amp_beat {r : σ → M KC}
    (hG : Price 0 G) (hd : Low 0 G.det)
    (hp : ∀ i ∈ L, Price 0 (p i))
    (hs : ∀ J ∈ channel L, 2 ≤ J.card → Low 0 (Tree.sq G (mom p J)))
    (hh : ∀ i ∈ L, Beat z (h i) (r i)) :
    Beat z (amp G p h L) (amp G p r L) := by
  have ha : Across (pointRel (Beat.rel z)) L (fun _ => G) (fun _ => G)
      (fun _ => p) (fun _ => p) := {
    metric := fun i j => PairPay.refl (hG i j)
    di := PairPay.refl (by simpa using hd.inv)
    unit := PairPay.refl (by rw [inv_mul_cancel₀ hd.ne_zero]; exact Price.one)
    momenta := fun i hi a => PairPay.refl (hp i hi a)
  }
  exact ha.amp (h := fun _ => h) (h' := fun _ => r)
    (fun i hi => (hh i hi).entry)
    (fun J _ hj hn => PairPay.refl (by simpa using (hs J hj hn).inv))

theorem amp_rescale (t : σ → KC) :
    amp G p (fun i => t i • h i) L = (∏ i ∈ L, t i) * amp G p h L := by
  classical
  let f (S : Finset σ) (i : σ) := if i ∈ S then t i • h i else h i
  have hm := (treeFacts G p L).multi_amp
  refine (hm.congr (b := f L) (fun i hi => by simp [f, hi])).trans ?_
  suffices ∀ S, S ⊆ L → amp G p (f S) L = (∏ i ∈ S, t i) * amp G p h L from this L le_rfl
  intro S hs
  induction S using Finset.induction_on with
  | empty => simp [f]
  | @insert i S hi ih =>
    obtain ⟨hil, hs⟩ := Finset.insert_subset_iff.mp hs
    rw [Finset.prod_insert hi, mul_assoc, ← ih hs]
    simpa only [zero_mul, add_zero, smul_eq_mul] using
      hm.lin (a := f S) (b := f S) (c := f (insert i S))
        (s := t i) (t := 0) hil (by simp [f, hi])
        (fun j _ hji => by simp [f, hji])

end Model

end

/-! ## Extracting one mode of the density

Suppose a transaction determines the combinatorics of good and bad
frequencies (`Score`). We use a ring relation for isolating one
frequency through squarefree degrees. On a given subset the allowed
frequencies include choices such as sums of signed leg frequencies;
the one we want corresponds to all plus signs. Our coefficients have
both a phase and a price normalization.

`Score.snapshot` combines:

* Differentiation through axial coefficients.
* The frequency relation applied to the density polynomial.
* The chart identity of `Echo`.

Thus we have the exact echo of a nonlinear source at one mode,
using only boosted good-mode metric inputs on strict subsets.
-/

section

open EE

variable [Zoom]

structure Score (σ : Type) where
  pitch : Finset σ → K
  fee : Finset σ → KC
  allow : Finset σ → K → Prop

namespace Score

variable {σ : Type} {s : Score σ}

structure Sound [DecidableEq σ] (s : Score σ) : Prop where
  pitch : s.pitch ∅ = 0
  fee : s.fee ∅ = 1
  allow : s.allow ∅ 0
  int (J) : CartInt (s.pitch J)
  pitch_add {I J} : Disjoint I J → s.pitch (I ∪ J) = s.pitch I + s.pitch J
  fee_mul {I J} : Disjoint I J → s.fee (I ∪ J) = s.fee I * s.fee J
  add {I J j k} : Disjoint I J → s.allow I j → s.allow J k → s.allow (I ∪ J) (j+k)
  unique {I J j k} : Disjoint I J → s.allow I j → s.allow J k →
    j+k = s.pitch (I ∪ J) → j = s.pitch I

/-- Spectral support and computation of one harmonic. -/
structure Tone (s : Score σ) (I : Finset σ) (a : KC) (b : K → KC) : Prop where
  lifts : Lifts b
  period : PeriodicZ b
  support {j} : CartInt j → ¬s.allow I j → fourierCoeffZ b j = 0
  value : a = s.fee I * fourierCoeffZ b (s.pitch I)

variable {I J : Finset σ}

private theorem Tone.zero : s.Tone I 0 (fun _ => 0) :=
  ⟨LiftsOn.const _, fun _ _ _ => rfl, fun _ _ => fourierCoeffZ_zero _, by
    simp only [fourierCoeffZ_zero, mul_zero]⟩

section
variable {a b : KC} {f g : K → KC}

private theorem Tone.add (h : s.Tone I a f) (k : s.Tone I b g) :
    s.Tone I (a+b) (fun x => f x + g x) :=
  ⟨h.lifts.add k.lifts, fun _ _ e => congrArg₂ (· + ·) (h.period _ _ e) (k.period _ _ e),
    fun e n => by rw [fourierCoeffZ_add, h.support e n, k.support e n, add_zero],
    by rw [fourierCoeffZ_add, mul_add, ← h.value, ← k.value]⟩

private theorem Tone.neg (h : s.Tone I a f) : s.Tone I (-a) (fun x => -f x) :=
  ⟨h.lifts.neg, fun _ _ e => congrArg (- ·) (h.period _ _ e),
    fun e n => by rw [fourierCoeffZ_neg, h.support e n, neg_zero],
    by rw [fourierCoeffZ_neg, mul_neg, ← h.value]⟩

private theorem Tone.sum {τ : Type} (S : Finset τ) {a : τ → KC} {b : τ → K → KC}
    (h : ∀ i ∈ S, s.Tone I (a i) (b i)) :
    s.Tone I (∑ i ∈ S, a i) (fun x => ∑ i ∈ S, b i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Tone.zero (s := s) (I := I))
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ e => h _ (Finset.mem_insert_of_mem e))

theorem Tone.allow (h : s.Tone I a f) {j} (e : CartInt j)
    (n : fourierCoeffZ f j ≠ 0) : s.allow I j := by_contra fun r => n (h.support e r)

section
variable [DecidableEq σ] [FourierTheory]

private theorem Tone.head (B : s.Sound) (a : KC) : s.Tone ∅ a (fun _ => a) := by
  refine ⟨LiftsOn.const _, fun _ _ _ => rfl, fun e n => ?_, ?_⟩
  · rw [fourierCoeffZ_const a e, ite_eq_right (by rintro rfl; exact n B.allow)]
  · rw [fourierCoeffZ_const a (B.int ∅), ite_eq_left B.pitch, B.fee, one_mul]

private theorem Tone.mul [IntegrationTheory] (B : s.Sound) (d : Disjoint I J)
    (h : s.Tone I a f) (k : s.Tone J b g) : s.Tone (I ∪ J) (a*b) (fun x => f x * g x) := by
  refine ⟨h.lifts.mul k.lifts,
    fun _ _ e => congrArg₂ (· * ·) (h.period _ _ e) (k.period _ _ e), ?_, ?_⟩
  · intro j e n
    by_contra u
    obtain ⟨ℓ, l, r⟩ := exists_of_fourierCoeffZ_bilin_ne (LinearMap.mul KC KC)
      h.lifts h.period k.lifts k.period e u
    apply n
    simpa only [add_sub_cancel] using B.add d (h.allow l (left_ne_zero_of_mul r))
      (k.allow (e.sub l) (right_ne_zero_of_mul r))
  · let rhs : K → KC := fun j =>
      fourierCoeffZ f j * fourierCoeffZ g (s.pitch (I ∪ J) - j)
    have support (j) (e : CartInt j) (n : rhs j ≠ 0) : j = s.pitch I :=
      B.unique d (h.allow e (left_ne_zero_of_mul n))
        (k.allow ((B.int _).sub e) (right_ne_zero_of_mul n)) (add_sub_cancel ..)
    have c : fourierCoeffZ (fun x => f x * g x) (s.pitch (I ∪ J)) = rhs (s.pitch I) := calc
      _ = integralZ gridZ rhs := fourierCoeffZ_bilin (LinearMap.mul KC KC)
        h.lifts h.period k.lifts k.period (B.int _) (by
          obtain ⟨p, hp⟩ := exists_price (s.pitch I)
          exact ⟨p, fun j e n => (support j e n).symm ▸ hp⟩)
      _ = _ := gridZ_eq_single (B.int _) fun j e n => by_contra (mt (support j e) n)
    rw [h.value, k.value, B.fee_mul d, c]
    dsimp only [rhs]
    rw [B.pitch_add d, add_sub_cancel_left, mul_mul_mul_comm]

end

end

structure Chime (s : Score σ) (I : Finset σ) (a : Tree.M KC) (b : K → Tree.M KC) : Prop where
  lifts : Lifts b
  period : PeriodicZ b
  support {j} : CartInt j → ¬s.allow I j → fourierCoeffZ b j = 0
  value : a = s.fee I • fourierCoeffZ b (s.pitch I)

private theorem entry (b : K → Tree.M KC) (j : K) (m n : Fin 4) :
    fourierCoeffZ (fun x => b x m n) j = fourierCoeffZ b j m n :=
  (map_fourierCoeffZ (Matrix.entryLinearMap KC KC m n) b j).symm

private theorem chime {a : Tree.M KC} {b : K → Tree.M KC} :
    s.Chime I a b ↔ ∀ m n, s.Tone I (a m n) (fun x => b x m n) := by
  constructor
  · intro h m n
    refine ⟨h.lifts.entry .., fun _ _ e => ?_, fun e r => ?_, ?_⟩
    · rw [h.period _ _ e]
    · rw [entry, h.support e r, Matrix.zero_apply]
    · rw [entry, h.value, Matrix.smul_apply, smul_eq_mul]
  · intro h
    refine ⟨.matrix fun m n => (h m n).lifts,
      fun _ _ e => Matrix.ext fun m n => (h m n).period _ _ e, fun e r => ?_, ?_⟩
    · ext m n : 1
      rw [← entry]
      exact (h m n).support e r
    · ext m n : 1
      rw [Matrix.smul_apply, ← entry]
      exact (h m n).value

private theorem Chime.zero : s.Chime I 0 (fun _ => 0) :=
  chime.mpr fun _ _ => Tone.zero

theorem Chime.allow {a : Tree.M KC} {b : K → Tree.M KC}
    (h : s.Chime I a b) {j} (e : CartInt j)
    (n : fourierCoeffZ b j ≠ 0) : s.allow I j := by_contra fun r => n (h.support e r)

/-! ### Squarefree arithmetic -/

section

open Series Finset

variable [DecidableEq σ] {τ : Type} [DecidableEq τ]
variable {v : σ → τ}

private def together (s : Score σ) (v : σ → τ) (L : Finset σ)
    (a : Series σ KC) (b : K → Series τ KC) : Prop :=
  ∀ I, I ⊆ L → s.Tone I (a (MI.mark I)) (fun x => b x (MI.mark (I.image v)))

variable [Finite σ] [Finite τ] [FourierTheory]

private theorem togetherC (B : s.Sound) (v : σ → τ) (L) (a : KC) :
    together s v L (C a) (fun _ => C a) := by
  classical
  intro I _
  simp only [C_apply, ← MI.mark_empty, MI.mark_inj, image_eq_empty]
  split
  · subst I; exact .head B a
  · exact .zero

private def rel [IntegrationTheory] (B : s.Sound) (hv : Function.Injective v) (L : Finset σ) :
    EE.Rel (Series σ KC) (K → Series τ KC) where
  r _ := together s v L
  mono h _ := h
  zero _ _ := .zero
  one := by simpa only [map_one] using! togetherC B v L 1
  half := by
    have e : (EE.half : K → Series τ KC) = fun _ => EE.half :=
      funext fun x => EE.map_half (Pi.evalRingHom (fun _ => Series τ KC) x)
    rw [e]
    simpa only [EE.map_half] using togetherC B v L EE.half
  add ha hb I hI := (ha I hI).add (hb I hI)
  neg ha I hI := (ha I hI).neg
  mul ha hb I hI := by
    simp only [Pi.mul_apply, mul_mark]
    simp only [powerset_image, sum_image (image_injective hv).injOn, ← image_sdiff _ _ hv]
    apply Tone.sum
    intro J hJ
    have m := Tone.mul B disjoint_sdiff_self_right
      (ha J ((mem_powerset.mp hJ).trans hI)) (hb (I \ J) (sdiff_subset.trans hI))
    rwa [union_sdiff_of_subset (mem_powerset.mp hJ)] at m

end

/-! ### Differentiating a mode -/

structure Room (D : Set K4) (f : K → K4 → Tree.M KC) : Prop where
  wide : WideZ D
  hol (x) : Hol (f x) D
  lifts : LiftsOn (Function.uncurry f) {z | z.2 ∈ D}
  period {y} : y ∈ D → PeriodicZ (fun x => f x y)

def mode (f : K → K4 → Tree.M KC) (ℓ : K) (y : K4) :=
  fourierCoeffZ (fun x => f x y) ℓ

theorem mode_smul (c : KC) (f : K → K4 → Tree.M KC) (ℓ y) :
    mode (fun x y => c • f x y) ℓ y = c • mode f ℓ y := fourierCoeffZ_smul ..

theorem dm_eq [ArcTheory] {g : K4 → Tree.M KC} {x}
    (h : HolAt g x) (i : Fin 4) :
    Spot.dm g x i = difZ g x (Pi.single i 1) := by
  ext m n : 1
  exact h.difZ_linear (Matrix.entryLinearMap K KC m n) _

namespace Room

variable {D : Set K4} {f : K → K4 → Tree.M KC} {y : K4}
variable (r : Room D f)
include r

private theorem slice (hy : y ∈ D) : Lifts (fun x => f x y) :=
  r.lifts.comp (LiftsOn.id.pair (.const y)) (fun _ _ => hy)

private theorem smul (c : KC) : Room D (fun x y => c • f x y) :=
  ⟨r.wide, fun x => (Hol.const _).smul' (r.hol x),
    (LiftsOn.const c).smul r.lifts,
    fun h _ _ e => congrArg (c • ·) (r.period h _ _ e)⟩

variable [ArcTheory]

private theorem dm [FilterTheory] [TransferTheory] (i : Fin 4) :
    Room D (fun x y => Spot.dm (f x) y i) := by
  have eq (x) {z} (hz : z ∈ D) := dm_eq ((r.hol x).atZ (r.wide.near hz)) i
  refine ⟨r.wide, fun x => ((r.hol x).hol_difZ_const r.wide _).congr fun _ h => (eq x h).symm,
     ?_, ?_⟩
  · obtain ⟨p, hp⟩ := r.wide
    refine (LiftsOn.difZ_family (f := fun z : K × K4 => f z.1) (r := p)
      ?_ ?_ LiftsOn.id.snd (.const _)).congr fun _ h => (eq _ h).symm
    · exact r.lifts.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) fun _ h => hp _ h.1 h.2
    · exact fun _ h => (r.hol _).mono (hp _ h)
  · intro y hy x z e
    dsimp only
    rw [eq _ hy, eq _ hy]
    exact difZ_congr ((r.wide.near hy).mono fun _ h => r.period h _ _ e) _

private theorem rake [FilterTheory] [TransferTheory] (c : KC) (d : Depth) :
    Room D (fun x y => Scan.rake c d (f x) y) := by
  cases d with
  | val => exact r
  | d i => exact (r.dm i).smul c
  | dd i j => exact ((r.dm j).dm i).smul (c^2)

omit [ArcTheory] in
private theorem integrable (ℓ : K) (hy : y ∈ D) :
    LiftsOn (fun x => waveZ (-ℓ) x • f x y) unitZ.set := by
  refine LiftsOn.smul ?_ ((r.slice hy).mono (Set.subset_univ _))
  unfold waveZ
  simp only [pairZ_k]
  exact ((LiftsOn.const _).mul LiftsOn.id).wave

variable [IntegrationTheory]

omit [ArcTheory] in
theorem hol_mode (ℓ : K) : Hol (mode f ℓ) D := by
  unfold mode
  simp only [fourierCoeffZ_apply]
  exact hol_integralZ (fun x _ => (Hol.const _).smul' (r.hol x))
    (fun _ h => (r.integrable ℓ h).integrableZ)

private theorem mode_dm (ℓ : K) (hy : y ∈ D) (i : Fin 4) :
    mode (fun x z => Spot.dm (f x) z i) ℓ y =
      Spot.dm (mode f ℓ) y i := by
  have g := r.wide.near hy
  rw [dm_eq ((r.hol_mode ℓ).atZ g)]
  have h := hasDifZ_integralZ_finite_hol (f := fun z x => waveZ (-ℓ) x • f x z)
    (fun x _ => (Hol.const _).smul' (r.hol x)) (fun _ => r.integrable ℓ) g (Pi.single i 1)
  unfold mode
  simp only [fourierCoeffZ_apply]
  rw [h.difZ]
  refine integralZ_congr' fun x _ => ?_
  rw [dm_eq ((r.hol x).atZ g), (HolAt.const _).difZ_smul' ((r.hol x).atZ g)]
  simp

variable [FilterTheory] [TransferTheory] [Cal.ZoomTheory]

theorem mode_rake (c : KC) (d : Depth) (ℓ : K) (hy : y ∈ D) :
    mode (fun x z => Scan.rake c d (f x) z) ℓ y =
      Scan.rake c d (mode f ℓ) y := by
  cases d with
  | val => rfl
  | d i => rw [Scan.rake]; simp only [Scan.rake]; rw [mode_smul, r.mode_dm ℓ hy]
  | dd i j =>
    have h := (r.dm j).mode_dm ℓ hy i
    simp only [Scan.rake, Spot.ddm]
    rw [mode_smul, h]
    rw [Spot.dm_congr
      (Cal.niceM_zoom.mpr (((r.dm j).hol_mode ℓ).atZ (r.wide.near hy)))
      (g := fun z => Spot.dm (mode f ℓ) z j)
      ((r.wide.near hy).mono fun z hz => r.mode_dm ℓ hz j)]

open Filter

theorem chime (hy : y ∈ D)
    (supp : ∀ j : K, CartInt j → ¬s.allow I j → mode f j =ᶠ[nhdsZ y] 0)
    {p} (e : mode f (s.pitch I) =ᶠ[nhdsZ y] p)
    (c : KC) (d : Depth) :
    s.Chime I (s.fee I • Scan.rake c d p y) (fun x => Scan.rake c d (f x) y) := by
  have h (j) : Cal.niceM (mode f j) y :=
    Cal.niceM_zoom.mpr ((r.hol_mode j).atZ (r.wide.near hy))
  refine ⟨(r.rake c d).slice hy, (r.rake c d).period hy, ?_, ?_⟩
  · intro j n g
    show mode (fun x z => Scan.rake c d (f x) z) j y = 0
    rw [r.mode_rake c d j hy, (Scan.rake_linear ..).congr (h j) (supp j n g)]
    exact (Scan.rake_linear ..).zero y
  · apply congrArg
    show Scan.rake c d p y = mode (fun x z => Scan.rake c d (f x) z) (s.pitch I) y
    rw [r.mode_rake c d _ hy, (Scan.rake_linear ..).congr (h _) e]

end Room

/-! ### Extraction -/

theorem Chime.head [FourierTheory] [DecidableEq σ] (B : s.Sound) (a : Tree.M KC) :
    s.Chime ∅ a (fun _ => a) :=
  chime.mpr (fun _ _ => .head B _)

variable [Finite σ] [DecidableEq σ] {τ : Type} [Finite τ] [DecidableEq τ]

open Series

private def soundbite {τ : Type} [Finite τ] (k : ℕ) (s : Scan (Series τ KC)) (n : MI τ) :=
  mat (s.echo k) n

private theorem echoed [FourierTheory] [IntegrationTheory] (B : s.Sound)
    {leg : σ → τ} (hv : Function.Injective leg)
    {I : Finset σ}
    {g : Depth → Finset σ → Tree.M KC}
    {t : K → Scan (Series τ KC)} {Λ : KC}
    (hl : ∀ x, (t x).Λ = C Λ) (hi : ∀ x, (t x).di = C ((g .val ∅).det⁻¹))
    (hg : ∀ J, J ⊆ I → ∀ d, s.Chime J (if J ⊂ I then g d J else 0)
      (fun x => mat ((t x).g d) (MI.mark (J.image leg)))) :
    s.Chime I (Scan.tip Λ g I)
      (fun x => soundbite I.card (t x) (MI.mark (I.image leg))) := by
  apply chime.mpr
  intro m n
  refine Scan.rel_pi (rel B hv I) I.card
    (s := Scan.only Λ g I) (t := t) ?_ ?_ ?_ m n I le_rfl
  · simp only [hl]; exact togetherC B _ _ _
  · simp only [hi]; exact togetherC B _ _ _
  · intro d i j J k
    rw [← mat_apply, Scan.only_g]
    exact chime.mp (hg J k d) i j

/-- Exact mode calculation. Inputs `g` chime with metric jets after pulling by
`f`, boosting (`a`), derivative scaling (`c`). Then their curvature tip
chimes with the similarly transformed physical density. Only strict subsets
of `I` need to chime; the metric coefficient at `I` itself must be excised.
`x` is axial translation, an argument to the physical input series `F`
and clock `θ`; `z` the event of the calculation in chart coordinates. -/
theorem snapshot [Cal.ZoomTheory] [EE.Theory] [IntegrationTheory] [FourierTheory]
    (B : s.Sound)
    {leg : σ → τ} (hleg : Function.Injective leg)
    {I : Finset σ}
    {g : Depth → Finset σ → Tree.M KC}
    {a v : KC} (ha : a ≠ 0) (hv : v ≠ 0)
    (c Λ : KC)
    {f : K4 → K4} {z} (hf : Spot.IsChartAt f z)
    {α : Type} {ι : α → Type} {F : K → Logic.Meter τ ι} {θ : K → Clocks ι}
    (met : ∀ x, Formal.IsMetricAt (Scan.slice (F x) (θ x)) (f z))
    (vol : ∀ x, KC.sqrt (-(F x 0 (θ x, f z)).det) = v)
    (head : ∀ x, a • Spot.pull f (Scan.slice (F x) (θ x) 0) z = g .val ∅)
    (erase : ∀ x, Scan.slice (F x) (θ x) (MI.mark (I.image leg)) = 0)
    (strict : ∀ J, J ⊂ I → ∀ d, s.Chime J (g d J)
      (fun x => Scan.rake c d
        (fun y => a • Spot.pull f (Scan.slice (F x) (θ x) (MI.mark (J.image leg))) y) z)) :
    s.Chime I (Scan.tip (a⁻¹ * c^2 * Λ) g I)
      (fun x => (-(a⁻¹ ^ 2 * c^2 * v⁻¹)) •
        ((Spot.jac KC f z)⁻¹ * Logic.dens Λ (F x) (MI.mark (I.image leg)) (θ x, f z) *
          (Spot.jac KC f z)⁻¹ᵀ)) := by
  have hn : (MI.mark (I.image leg)).size ≤ I.card := by
    rw [MI.size_mark]; exact Finset.card_image_le
  rw [← funext (fun x => Scan.echo_snapshot Λ c ha hf (met x) (vol x) hv hn)]
  suffices s.Chime I (Scan.tip (a⁻¹ * c^2 * Λ) g I)
      (fun x => soundbite I.card (Scan.snapshot Λ a c f z (F x) (θ x))
        (MI.mark (I.image leg))) from this
  refine echoed B hleg (fun _ => rfl) ?_ ?_
  · intro x
    rw [Scan.snapshot_di, head]
  · intro J hj d
    rw [funext (fun x => Scan.snapshot_g _ _ _ _ _ _ _ _ _
      (Spot.nice_pull hf.nice (((met x).isSymmAt _).nice)))]
    rcases eq_or_lt_of_le hj with rfl | h
    · rw [ite_eq_right (lt_irrefl _)]
      have w (x) : (fun y => a • Spot.pull f
          (Scan.slice (F x) (θ x) (MI.mark (J.image leg))) y) = (fun _ => 0) := by
        funext y; simp [erase, Spot.pull, EE.pull]
      simp only [w, (Scan.rake_linear ..).zero]
      exact .zero
    · rw [ite_eq_left h]
      exact strict J h d

end Score

/-! ### Replacing jets by frequency multiples -/

namespace Scan

/-- On a disc the stripped amplitude is analytic with unit price.
The carrier has frequency close (in the derivative scale `c`)
to the fixed momentum `p`; no assumption on its total
variation across this disc. -/
structure Motion (c : KC) (r bonus : ℝ) (x : K4) (p : Tree.V KC)
    (w : K4 → KC) (k : Fin 4 → K4 → KC) : Prop where
  bonus_nonneg : 0 ≤ bonus
  speed : Price (r+bonus) c
  ne : w x ≠ 0
  nice {y} : y ∈ disc r x → HolAt w y
  freq (i) {y} : y ∈ disc r x → c * Cal.D i w y = w y * k i y
  hol (i) : Hol (k i) (disc r x)
  beat (i) {y} : y ∈ disc r x → Beat bonus (k i y) (p i)

variable [Cal.ZoomTheory] [ArcTheory]
variable {c : KC} {r b : ℝ} {x : K4} {p : Tree.V KC} {w : K4 → KC} {k : Fin 4 → K4 → KC}
variable (m : Motion c r b x p w k)
include m

private theorem advance {A : K4 → Tree.M KC}
    (ha : Hol A (disc r x)) (h : ∀ y ∈ disc r x, Price 0 (A y)) (i : Fin 4) :
    ∃ B : K4 → Tree.M KC, Hol B (disc r x) ∧
      (∀ y ∈ disc r x, Beat b (B y) (p i • A y)) ∧
      (∀ y ∈ disc r x,
        c • Spot.dm (fun z => w z • A z) y i = w y • B y) := by
  refine ⟨fun y => k i y • A y + c • difZ A y (Pi.single i 1),
    ((m.hol i).smul' ha).add ((Hol.const _).smul' (ha.hol_difZ_const (.disc ..) _)),
    ?_, ?_⟩
  · intro y hy
    have hsmall : Price b (c • difZ A y (Pi.single i 1)) := by
      rw [show b = (r+b)+(0+0-r) by ring]
      refine m.speed.smul (ha.price_difZ_disc h hy (q := 0) ?_)
      intro j
      rw [Pi.single_apply]
      split
      · exact Price.one
      · exact Price.zero
    have tiny := Beat.by_right m.bonus_nonneg Price.zero (by rwa [sub_zero])
      (a := c • difZ A y (Pi.single i 1))
    simpa only [add_zero] using ((m.beat i hy).smat (.refl (h _ hy))).add tiny
  · intro y hy
    have hi := ha.atZ ((WideZ.disc ..).near hy)
    rw [Spot.dm_smul (Cal.nice_zoom.mpr (m.nice hy)) (Cal.niceM_zoom.mpr hi),
      Score.dm_eq hi, smul_add, smul_smul, m.freq i hy,
      mul_smul, smul_comm c (w y), smul_add]

private theorem raw_motion {A : K4 → Tree.M KC}
    (ha : Hol A (disc r x)) (h : ∀ y ∈ disc r x, Price 0 (A y)) (d : Depth) :
    Beat b ((w x)⁻¹ • rake c d (fun y => w y • A y) x) (d.freq p • A x) := by
  have hx : x ∈ disc r x := mem_disc_self
  cases d with
  | val =>
    simp only [rake, Depth.freq, inv_smul_smul₀ m.ne, one_smul]
    exact .refl (h x hx)
  | d i =>
    obtain ⟨_, _, e, u⟩ := advance m ha h i
    rw [rake, u x hx, inv_smul_smul₀ m.ne]
    exact e x hx
  | dd i j =>
    obtain ⟨B, hB, e, u⟩ := advance m ha h j
    obtain ⟨_, _, g, v⟩ := advance m hB (fun y h => (e y h).left) i
    have z : Cal.niceM (fun y => Spot.dm (fun t => w t • A t) y j) x :=
      Spot.nice_dm (Cal.niceM_zoom.mpr ((m.nice hx).smul' (ha.atZ (.disc ..)))) j
    have t : Cal.niceM (fun y => w y • B y) x :=
      Cal.niceM_zoom.mpr ((m.nice hx).smul' (hB.atZ (.disc ..)))
    have d := Spot.dm_congr t (Filter.EventuallyEq.symm ((NearZ.disc ..).mono u))
    rw [Spot.dm_const_smul c z] at d
    have d' := congrFun d i
    rw [Pi.smul_apply] at d'
    rw [rake, Spot.ddm, sq, mul_smul, ← d', v x hx, inv_smul_smul₀ m.ne, Depth.freq,
      mul_smul]
    exact Beat.trans (g x hx) (Beat.smat (.refl (m.beat i hx).right) (e x hx))

theorem Motion.estimate {A : K4 → Tree.M KC} {a : KC}
    (ha : Hol A (disc r x)) (h : ∀ y ∈ disc r x, Price 0 (a • A y)) (d : Depth) :
    Beat b ((a * (w x)⁻¹) • rake c d (fun y => w y • A y) x)
      (d.freq p • a • A x) := by
  have ht : Cal.niceM (fun y => w y • A y) x :=
    Cal.niceM_zoom.mpr ((m.nice mem_disc_self).smul' (ha.atZ (.disc ..)))
  have eq : (fun y => w y • a • A y) = (fun y => a • w y • A y) :=
    funext fun _ => smul_comm _ _ _
  have k := raw_motion m ((Hol.const a).smul' ha) h d
  rw [eq, (rake_linear ..).smul _ ht, smul_comm] at k
  rw [mul_smul]; exact k

omit m

theorem still {A : K4 → Tree.M KC} (hb : 0 ≤ b) (hc : Price (r+b) c)
    (ha : Hol A (disc r x)) (h : ∀ y ∈ disc r x, Price 0 (A y)) (d : Depth) :
    Beat b (rake c d A x) (d.freq (0 : Tree.V KC) • A x) := by
  have m : Motion c r b x 0 (fun _ => 1) (fun _ _ => 0) :=
    ⟨hb, hc, one_ne_zero, fun _ => .const _, fun _ _ => by simp [Cal.D_zoom],
      fun _ => .const _, fun _ {_} _ => .zero⟩
  simpa only [inv_one, one_smul] using raw_motion m ha h d

end Scan

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Live
