module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder.PolyPacket

/-!
# Multipliers and local operators

Background material entering either slot of our density
operators: angular threads with polynomial radial dependence.
They act as multipliers with immediate classical symbols.
Using the finite Einstein recipes we pass to the linearized
density on packets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped DPrice

open ZoomCalc Det
open scoped Matrix ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast] {g : Setup}

inductive Material (g : Setup) : K → ℕ → (K4 → KC) → Prop where
  | angle {ℓ d u} (h : Thread g ℓ d u) : Material g ℓ d (fun X => u (X 3))
  | radius : Material g 0 1 (fun X => X 2)
  | add {ℓ d f v} (hf : Material g ℓ d f) (hv : Material g ℓ d v) :
      Material g ℓ d (fun X => f X + v X)
  | mul {ℓ k d e f v} (hf : Material g ℓ d f) (hv : Material g k e v) :
      Material g (ℓ + k) (d + e) (fun X => f X * v X)
  | mono {ℓ d e f} (hf : Material g ℓ d f) (le : d ≤ e) : Material g ℓ e f

def there (p : Plane) (z : PathPoint) : K4 :=
  section4 (radialX p z) z.t

variable {ℓ : K} {d e : ℕ}

namespace Material

variable {f v : K4 → KC}

theorem zero : Material g ℓ d (fun _ => 0) := .angle .zero

theorem one : Material g 0 d (fun _ => 1) := .angle .one

theorem const₀ {b} (p : Price 0 b) : Material g 0 d (fun _ => b) := .angle (.const₀ p)

theorem seed {u} (h : Seed g u) : Material g 0 0 (fun X => u (X 3)) := .angle h.thread

theorem cong (hf : Material g ℓ d f) (h : ∀ X, f X = v X) :
    Material g ℓ d v :=
  funext h ▸ hf

theorem mul0 (hf : Material g ℓ d f) (hv : Material g 0 e v) :
    Material g ℓ (d + e) (fun X => f X * v X) := by simpa using hf.mul hv

theorem mul' (hf : Material g 0 d f) (hv : Material g ℓ e v) :
    Material g ℓ (d + e) (fun X => f X * v X) := by simpa using hf.mul hv

theorem neg (hf : Material g ℓ d f) : Material g ℓ d (fun X => -(f X)) :=
  (hf.mul0 (const₀ (d := 0) (.neg .one))).cong fun _ => mul_neg_one _

theorem pow (hf : Material g 0 d f) (m : ℕ) :
    Material g 0 (d * m) (fun X => f X ^ m) := by
  induction m with
  | zero => simp only [pow_zero]; exact .one
  | succ m ih => simp only [Nat.mul_succ, pow_succ]; exact ih.mul0 hf

theorem sum {ι : Type*} {s : Finset ι} {f : K4 → ι → KC}
    (h : ∀ i ∈ s, Material g ℓ d (fun X => f X i)) :
    Material g ℓ d (fun X => ∑ i ∈ s, f X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem reg (hf : Material g ℓ d f) : Reg f := by
  induction hf with
  | angle h => exact angle_reg h.reg
  | radius => exact (Reg.id.linear (LinearMap.proj 2 : K4 →ₗ[K] K)).ofK
  | add _ _ ih ih' => exact ih.add ih'
  | mul _ _ ih ih' => exact ih.mul ih'
  | mono _ _ ih => exact ih

theorem op [PlaneTheory] [ArcTheory] [ElemTheory] [LightTheory]
    (hf : Material g ℓ d f) :
    Op g ℓ d (fun _ => f) (fun z => f (there g.p z)) := by
  induction hf with
  | angle h => exact h.op
  | radius => exact .radial
  | add _ _ ih ih' => exact ih.add ih'
  | mul _ _ ih ih' => exact ih.mul ih'
  | mono _ le ih => exact ih.mono le

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem D (hf : Material g ℓ d f) (i : Fin 4) :
    Material g ℓ (d + 1) (Cal.D i f) := by
  induction hf with
  | @angle ℓ d u h =>
    by_cases hi : 3 = i
    · subst i
      refine (angle h.dif).cong fun X => ?_
      rw [Cal.D_zoom]
      refine difZ_congr_line (.of_forall fun b => ?_)
      simp
    · refine zero.cong fun X => ?_
      rw [Cal.D_zoom, ← difZ_const (u (X 3)) X (Pi.single i 1)]
      refine difZ_congr_line (.of_forall fun b => ?_)
      simp [hi]
  | radius =>
    have p : Price 0 ((Pi.single i 1 : K4) 2) := by
      rw [Pi.single_apply]
      split
      · exact .one
      · exact .zero
    refine (const₀ p.ofK).cong fun X => ?_
    exact (ofK_dv ((HasDifZ.id (x := X) (v := Pi.single i 1)).linear (LinearMap.proj 2 : K4 →ₗ[K] K))).difZ.symm
  | add h h' ih ih' =>
    rw [D_add h.reg h'.reg]
    exact ih.add ih'
  | @mul ℓ k d e f v h h' ih ih' =>
    refine (((ih.mul h').mono (by omega)).add (h.mul ih')).cong fun X => ?_
    exact ((h.reg.holAt X).difZ_mul (h'.reg.holAt X) _).symm
  | mono _ _ ih => exact ih.mono (by omega)

theorem jet {f : MF} (hf : ∀ i j, Material g ℓ d (fun X => f X i j)) (a : Invoice.Spot) :
    Material g ℓ (d + 2) (fun X => jet4 f X a) :=
  match a with
  | .v i j => (hf i j).mono (by omega)
  | .d k i j => ((hf i j).D k).mono (by omega)
  | .dd k k' i j => ((hf i j).D k').D k

end Material

/-! ## Interpolation criterion -/

namespace Material

variable {f : K4 → KC}

omit [Request] [Design] [Forecast] in
private theorem section_unif {w : ℝ} (hf : UniformZ w f) (x : K) :
    UniformZ w (fun t => f (section4 x t)) := by
  refine hf.comp (UniformZ.pi fun i => ?_) ?_
  · fin_cases i
    · exact .const 0
    · exact .const 0
    · exact .const x
    · exact .id
  · intro s t ht
    rw [mem_disc, high_pi_iff]
    intro i
    fin_cases i <;> simp [section4]
    exact mem_disc.mp ht

theorem interpolate (reg : Reg f) (flo : Flo (mute ℓ) f)
    (poly : ∀ t, LowDegree d (fun x => f (section4 x t)))
    (tight : g.tight → UniformZ g.w f ∧ Balm 0 f) :
    Material g ℓ d f := by
  have sec (x : K) (px : Price 0 x) : Thread g ℓ 0 (fun t => f (section4 x t)) := {
    reg := let ⟨_, h⟩ := reg; .of_uniform (section_unif h x)
    twist t j hj := by
      rw [show section4 x (t + 2 * K.pi * j) = section4 x t + shift4 0 0 j by
          funext i; fin_cases i <;> simp [section4, shift4],
        flo _ _ _ _ hj, ph_mute, smul_eq_mul]
    unif h := section_unif (tight h).1 _
    price h t := by rw [g.fee_zero]; exact (tight h).2 _ px
  }
  have e (X : K4) : f X = f (section4 (X 2) (X 3)) := by
    have a : section4 (X 2) (X 3) + shift4 (X 0) (X 1) 0 = X := by
      funext i; fin_cases i <;> simp [section4, shift4]
    simpa [a, ph_mute] using flo (section4 (X 2) (X 3)) (X 0) (X 1) 0 .zero
  rw [funext fun X => (e X).trans ((poly (X 3)).expand _)]
  simp only [LowDegree.cut_apply, KC.smul_def, KC.ofK_pow]
  refine sum fun i hi => ?_
  have hi : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine ((radius.pow i).mul' (e := 0) (sum ?_)).mono (by omega)
  intro j _
  exact (const₀ (d := 0) (LowDegree.dial_price d i j).ofK).mul'
    (angle (sec _ (.natCast _)))

theorem ofBud {L : MF} (h : Bud g.s ℓ L) (i j) :
    Material g ℓ 32 (fun X => L X i j) :=
  interpolate (.of_uniform (h.twig.uniform.entry i j)) (h.twig.flo.entry i j)
    (fun t => (h.twig.low t).entry i j)
    (fun _ => ⟨h.twig.uniform.entry i j, fun X px => h.balm X px i j⟩)

end Material

/-! ## The plane metric and density coefficients -/

section
variable [PlaneTheory]

theorem Setup.geometry (g : Setup) : g.p.Geometry g.narrow := PlaneTheory.geometry g.hp

namespace Material

theorem gc (i j : Fin 4) :
    Material g 0 2 (fun X => g.p.rest.gc X i j) := by
  change Material g 0 2 (fun X => g.p.metric X i j)
  fin_cases i <;> fin_cases j <;> simp [Plane.metric]
  all_goals try exact .zero
  all_goals try exact .one
  · exact ((seed g.seedA).pow 2).mono (by decide)
  · exact ((seed g.seedB).mul0 radius).mono (by decide)
  · exact ((seed g.seedB).mul0 radius).mono (by decide)
  · exact (seed g.seedC).mul0 (radius.pow 2)

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem base (i : Invoice.Port) :
    Material g 0 4 (fun X => g.p.rest.base X i) := by
  cases i with
  | metric a => exact jet gc a
  | vol =>
    refine (((seed g.seedA).mono (by decide)).cong fun X => ?_)
    exact (congrArg KC.ofK (g.geometry.vol X)).symm
  | di =>
    refine ((((seed g.seedA_inv).pow 2).neg.mono (by decide)).cong fun X => ?_)
    change _ = ((g.p.metric X).map (algebraMap K KC)).det⁻¹
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, g.geometry.metric_det]
    rw [map_neg, map_pow, inv_neg, ← inv_pow, KC.ofK_inv]
    rfl
  | lam => exact zero.cong fun _ => KC.ofK_zero.symm
  | aux _ => exact zero

theorem coeff {c} {x : Invoice.Base KC → KC}
    (h : Invoice.Coeff d c x) :
    Material g 0 (4 * c) (fun X => x (g.p.rest.base X)) := by
  induction h with
  | atom i => exact base i
  | zero => exact .zero
  | one => exact .one
  | half =>
    apply const₀
    rw [EE.half, map_inv₀, map_ofNat]
    dprice []
  | mono _ _ ih => exact ih.mono (by omega)
  | neg _ ih => exact ih.neg
  | add _ _ ih ih' => exact ih.add ih'
  | mul _ _ ih ih' => rw [Nat.mul_add]; exact ih.mul0 ih'

theorem Lc (a : Invoice.Spot) (i j) :
    Material g 0 136 (fun X => Invoice.Lc a (g.p.rest.base X) i j) :=
  coeff (Invoice.kernel_L a i j).recipe

theorem Bc (a b : Invoice.Spot) (i j) :
    Material g 0 156 (fun X => Invoice.Bc a b (g.p.rest.base X) i j) :=
  coeff (Invoice.kernel_B a b i j).recipe

end Material

end

/-! ## Tensor packets -/

structure Tensor (g : Setup) (ℓ : K) (d : ℕ) (f : Row g → MF) (F : PathPoint → KM) : Prop where
  part (i j : Fin 4) : Packet g ℓ d (fun r X => f r X i j) (fun z => F z i j)

namespace Tensor

variable {f f' : Row g → MF} {F F' : PathPoint → KM}

theorem cong (h : Tensor g ℓ d f F) (hx : ∀ r, f r = f' r) (hz : ∀ z, F z = F' z) :
    Tensor g ℓ d f' F' :=
  funext hx ▸ funext hz ▸ h

theorem mono (h : Tensor g ℓ d f F) (he : d ≤ e) :
    Tensor g ℓ e f F :=
  ⟨fun i j => (h.part i j).mono he⟩

theorem zero : Tensor g ℓ d (fun _ => 0) (fun _ => 0) :=
  ⟨fun _ _ => .zero⟩

theorem add (h : Tensor g ℓ d f F) (h' : Tensor g ℓ d f' F') :
    Tensor g ℓ d (fun r => f r + f' r) (fun z => F z + F' z) :=
  ⟨fun i j => (h.part i j).add (h'.part i j)⟩

theorem neg (h : Tensor g ℓ d f F) :
    Tensor g ℓ d (fun r => -(f r)) (fun z => -(F z)) :=
  ⟨fun i j => (h.part i j).neg⟩

theorem profile [LightTheory] (h : Tensor g ℓ d f F) (r : Row g) :
    Profile (r.label ℓ) (f r) :=
  .matrix fun i j => (h.part i j).profile r

theorem inv (h : Tensor g ℓ d f F) :
    Tensor g ℓ (d + 1) (fun r => (r.q : KC)⁻¹ • f r) (fun _ => 0) :=
  ⟨fun i j => (Op.inv.act0 (h.part i j)).cong (fun _ _ => rfl) (fun _ => zero_mul _)⟩

theorem sym (h : Tensor g ℓ d f F) (hs : ∀ r, SymF (f r)) :
    ∃ G : PathPoint → KM, Tensor g ℓ d f G ∧ ∀ z, (G z).IsSymm := by
  let G := fun z => Matrix.of fun i j => (2 : KC)⁻¹ * (F z i j + F z j i)
  refine ⟨G, ⟨fun i j => ?_⟩, fun z => ?_⟩
  · have p : Price 0 (2 : KC)⁻¹ := by dprice []
    refine (((h.part i j).add (h.part j i)).const_mul p).cong (fun r X => ?_) (fun _ => rfl)
    rw [(hs r X).apply]
    ring
  · exact Matrix.ext fun i j => congrArg _ (add_comm (F z j i) (F z i j))

end Tensor

/-! ## Supplied density recipes act on packets -/

/-- Pure-DD jet of the momentum wave. -/
def spike (p : Plane) (z : PathPoint) (h : KM) : Invoice.Jet KC
  | .dd k k' i j => -((momentum p z k : KC) * momentum p z k') * h i j
  | _ => 0

def principal (p : Plane) (z : PathPoint) (h : KM) :=
  Invoice.L (p.rest.base (there p z)) (spike p z h)

def mixed (p : Plane) (z : PathPoint) (L : MF) (h : KM) :=
  Invoice.B (p.rest.base (there p z)) (jet4 L (there p z)) (spike p z h)

/-- Scale factor converting a source to packet size. -/
def Row.scaleDown (r : Row g) : KC := ((r.q : KC) ^ 2)⁻¹

namespace Tensor

variable {f : Row g → MF} {F : PathPoint → KM}
variable [PlaneTheory] [ArcTheory] [ElemTheory] [LightTheory] [TransferTheory] [FilterTheory]

theorem jet (h : Tensor g ℓ d f F) (a : Invoice.Spot) :
    Packet g ℓ (d + 4) (fun r X => r.scaleDown * jet4 (f r) X a)
      (fun z => spike g.p z (F z) a) := by
  cases a with
  | v i j =>
    refine (((Op.inv.pow 2).act0 (h.part i j)).mono (by omega)).cong ?_ ?_
    · intro r X; rw [inv_pow]; rfl
    · simp [spike]
  | d k i j =>
    refine ((Op.inv.act0 ((h.part i j).deriv k)).mono (by omega)).cong ?_ ?_
    · intro r X; rw [div_eq_inv_mul, ← mul_assoc, ← sq, inv_pow]; rfl
    · simp [spike]
  | dd k k' i j =>
    simp only [spike, ← neg_mul]
    exact ((h.part i j).deriv2 k k').cong (fun _ _ => div_eq_inv_mul ..) (fun _ => rfl)

theorem density (h : Tensor g ℓ d f F) :
    Tensor g ℓ (d + 140) (fun r => r.scaleDown • g.p.rest.L (f r))
      (fun z => principal g.p z (F z)) := by
  refine ⟨fun i j => ?_⟩
  simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    g.geometry.valid.expand_L, Finset.mul_sum, principal, Invoice.expand_L]
  exact .sum fun a _ =>
    ((Material.Lc a i j).op.act0 (h.jet a)).cong
      (fun _ _ => mul_left_comm ..) (fun _ => rfl)

theorem vary (h : Tensor g 0 d f F) {L : MF} (hL : Bud g.s ℓ L) :
    Tensor g ℓ (d + 194) (fun r => r.scaleDown • g.p.rest.D2 L (f r))
      (fun z => mixed g.p z L (F z)) := by
  refine ⟨fun i j => ?_⟩
  simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    Rest.expand_D2, Finset.mul_sum, mixed, Invoice.expand_B]
  exact .sum fun a _ => .sum fun b _ =>
    (((Material.Bc a b i j).mul' (Material.jet (Material.ofBud hL) a)).op.act'
      (h.jet b)).cong (fun _ _ => mul_left_comm ..) (fun _ => rfl)

end Tensor

/-! ## Polarization and light gauge extension -/

def endRatio (p : Plane) (τ : K) (z : PathPoint) : KC :=
  -(px p z : KC) - KC.I * τ * transverse p z.t z.y (radialX p z)

def last : Fin 4 → KC := ![0, 0, 0, 1]

def polarization (p : Plane) (τ : K) (z : PathPoint) (i : Fin 4) : KC :=
  Plane.pol τ (p.A z.t) i + last i * endRatio p τ z

/-- Classical leading polarization tensor. -/
def principalWave (p : Plane) (τ : K) (z : PathPoint) : KM :=
  Matrix.of fun i j => polarization p τ z i * polarization p τ z j / 2

namespace Material

theorem pol {τ : K} (hτ : UnitSign τ) {a} (ha : Seed g a) (i : Fin 4) :
    Material g 0 0 (fun X => Plane.pol τ (a (X 3)) i) := by
  fin_cases i
  · change Material _ _ _ (fun X => _ • KC.I)
    simp only [KC.smul_def]
    exact (seed ((Seed.const hτ.price).mul ha)).mul0 (const₀ (d := 0) .I)
  · exact zero
  · exact one
  · exact zero

theorem circ {τ : K} (hτ : UnitSign τ) {a} (ha : Seed g a) (i j : Fin 4) :
    Material g 0 0 (fun X => Plane.circ τ (a (X 3)) i j) := by
  simp only [Plane.circ, Matrix.of_apply, div_eq_mul_inv]
  exact ((pol hτ ha i).mul0 (pol hτ ha j)).mul0 (const₀ (d := 0) (by dprice []))

theorem last (i : Fin 4) : Material g 0 0 (fun _ => last i) := by
  fin_cases i
  · exact zero
  · exact zero
  · exact zero
  · exact one

end Material

namespace Row

variable (r : Row g)

def next (τ : K) (f : K4 → KC) (X : K4) : KC :=
  KC.I * g.p.circD r.note.lab τ f X / r.q

theorem next_eq (τ : K) (f : K4 → KC) (X : K4) :
    r.next τ f X = KC.I * (Cal.D 2 f X / r.q -
      τ * transverse g.p (X 3) r.y (X 2) * f X) := by
  have e : τ * (r.note.lab.b - g.p.B (X 3) * X 2 * r.note.lab.q) / g.p.A (X 3) =
      τ * transverse g.p (X 3) r.y (X 2) * r.q := by
    rw [show r.note.lab.b = r.y * r.q from (div_mul_cancel₀ _ r.ne).symm]
    change τ * (_ - _ * r.q) / _ = _
    unfold transverse; ring
  rw [next, Plane.circD, e, KC.smul_def, KC.ofK_mul, KC.ofK_mul, mul_div_assoc,
      sub_div, mul_right_comm _ (r.q : KC), mul_div_cancel_right₀ _ r.cne]

def top (τ : K) (f : K4 → KC) (X : K4) : KC :=
  r.next τ (r.next τ f) X +
   (r.q : KC)⁻¹ * (KC.I * ((difZ g.p.A (X 3) 1 / g.p.A (X 3) : K) * f X))

theorem extend_entry (ℓ τ : K) (f : K4 → KC) (X : K4) (i j : Fin 4) :
    g.p.extend (r.label ℓ) τ f X i j =
      Plane.circ τ (g.p.A (X 3)) i j * f X +
      EE.sym (Plane.pol τ (g.p.A (X 3))) last i j * ((2 : KC)⁻¹ * r.next τ f X) +
      EE.sym last last i j * ((4 : KC)⁻¹ * r.top τ f X) := by
  let w := KC.I * (g.p.circD r.note.lab τ (r.next τ f) X +
      (difZ g.p.A (X 3) 1 / g.p.A (X 3)) • f X) / r.q
  have eq : r.top τ f X = w := by
    unfold w top
    rw [mul_add, add_div, KC.smul_def, ← div_eq_inv_mul]
    rfl
  rw [eq, ← div_eq_inv_mul, ← div_eq_inv_mul, mul_comm _ (f X),
    mul_comm _ (_ / 2), mul_comm _ (w / 4)]
  rfl

theorem next_smul [ArcTheory] (τ : K) {f : K4 → KC} (hf : Reg f) (a : KC) :
    r.next τ (fun X => a * f X) = fun X => a * r.next τ f X := by
  funext X
  rw [r.next_eq, r.next_eq, D_const_mul hf]
  ring

end Row

section
variable [PlaneTheory] [ArcTheory] [ElemTheory] [LightTheory] [TransferTheory] [FilterTheory]

namespace Packet

variable {τ : K} {f : Family g} {F : PathPoint → KC}

theorem next (h : Packet g ℓ d f F) (hτ : UnitSign τ) :
    Packet g ℓ (d + 1) (fun r => r.next τ (f r)) (fun z => endRatio g.p τ z * F z) := by
  refine (Op.I.act0 (h.dx.sub
    (((Op.const₀ hτ.price.ofK).mul0 Op.transverse).act0 h))).cong
      (fun r X => (r.next_eq ..).symm) (fun z => ?_)
  unfold endRatio
  linear_combination (px g.p z : KC) * F z * KC.I_sq

theorem top (h : Packet g ℓ d f F) (hτ : UnitSign τ) :
    Packet g ℓ (d + 2) (fun r => r.top τ (f r))
      (fun z => endRatio g.p τ z * (endRatio g.p τ z * F z)) := by
  have t := Op.inv.act0 (Op.I.act0 ((g.seedA'.div g.seedA g.exactA).op.act0 h))
  exact (((h.next hτ).next hτ).add (t.mono (by omega))).cong
    (fun _ _ => rfl) (by simp)

theorem extend_smul (h : Packet g ℓ d f F) (r : Row g) (hτ : UnitSign τ) (a : KC) :
    g.p.extend (r.label ℓ) τ (fun X => a * f r X) =
      a • g.p.extend (r.label ℓ) τ (f r) := by
  ext X i j : 2
  rw [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, r.extend_entry, r.extend_entry]
  unfold Row.top
  rw [r.next_smul _ (h.profile r).reg, r.next_smul _ ((h.next hτ).profile r).reg]
  ring

theorem extend (h : Packet g ℓ d f F) (hτ : UnitSign τ) :
    Tensor g ℓ (d + 2) (fun r => g.p.extend (r.label ℓ) τ (f r))
      (fun z => F z • principalWave g.p τ z) := by
  refine ⟨fun i j => ?_⟩
  have m : Material g 0 0 (fun X => EE.sym (Plane.pol τ (g.p.A (X 3))) last i j) :=
    ((Material.pol hτ g.seedA i).mul0 (.last j)).add
      ((Material.last i).mul0 (.pol hτ g.seedA j))
  have n : Material g 0 0 (fun _ => EE.sym last last i j) :=
    ((Material.last i).mul0 (.last j)).add ((Material.last i).mul0 (.last j))
  have c := (Material.circ hτ g.seedA i j).op.act0 h
  have p : Price 0 (2 : KC)⁻¹ := by dprice []
  have q : Price 0 (4 : KC)⁻¹ := by dprice []
  have a := m.op.act0 ((h.next hτ).const_mul p)
  have b := n.op.act0 ((h.top hτ).const_mul q)
  refine (((c.mono (by omega)).add (a.mono (by omega))).add b).cong
    (fun r X => (r.extend_entry ..).symm) (fun z => ?_)
  rw [show there g.p z 3 = z.t from rfl]
  simp only [Matrix.smul_apply, smul_eq_mul, Plane.circ, principalWave, polarization, EE.sym,
    Matrix.of_apply]
  ring

end Packet

theorem Tensor.wave :
    Tensor g 0 2 (fun r => g.p.wave r.note) (principalWave g.p g.σ) := by
  refine ((Packet.base (d := 0)).extend g.spin).cong (fun r => ?_) (fun _ => one_smul ..)
  rw [r.label_zero, ← r.spin]
  rfl

def readout (p : Plane) (τ : K) (z : PathPoint) (H : KM) : KC :=
  ((p.A z.t * p.clockRate z.t)⁻¹ : K) * EE.pair (principalWave p (-τ) z) H

omit [PlaneTheory] [ArcTheory] [ElemTheory] [LightTheory] [TransferTheory] [FilterTheory] in
private theorem extend_screen (r : Row g) (ℓ τ : K) (f : K4 → KC) (X : K4) (i j : Fin 4)
    (h : i ≠ 1 → j ≠ 1 → (i = 3 ∨ j = 3) → ∀ X, f X = 0) :
    g.p.extend (r.label ℓ) τ f X i j =
      Plane.circ τ (g.p.A (X 3)) i j * f X := by
  rw [r.extend_entry]
  simp only [EE.sym, Matrix.of_apply]
  have z : last 1 = 0 := rfl
  have p : Plane.pol τ (g.p.A (X 3)) 1 = 0 := rfl
  by_cases hi : i = 1
  · simp [hi, z, p]
  by_cases hj : j = 1
  · simp [hj, z, p]
  by_cases he : i = 3 ∨ j = 3
  · rw [funext (h hi hj he)]
    have n : r.next τ (fun _ => 0) = fun _ => 0 := by
      funext Y
      rw [r.next_eq, Cal.D_zoom, difZ_const]; simp
    simp [Row.top, n]
  have zi (k : Fin 4) (hk : k ≠ 3) : last k = 0 := by
    fin_cases k <;> first | rfl | contradiction
  simp [zi i (not_or.mp he).1, zi j (not_or.mp he).2]

/-- On a screen residual (modulo U), compute the ordinary screen
contraction but with the symbol of the full polarization contraction.
We can add action by operators on the identically vanishing longitudinal
components; extension conveniently supplies the symbols needed. -/
theorem Tensor.tone {τ : K} {f F} (h : Tensor g ℓ d f F) (hτ : UnitSign τ)
    (off : ∀ r i j, i ≠ 1 → j ≠ 1 → (i = 3 ∨ j = 3) → ∀ X, f r X i j = 0) :
    Packet g ℓ (d + 2) (fun r => g.p.toneGet τ (f r))
      (fun z => readout g.p τ z (F z)) := by
  have c := (g.seedA.mul g.seedClock).inv (fun t => by
    simpa using (g.exactA t).mul (g.exactClock t))
  unfold Plane.toneGet readout
  simp only [KC.smul_def]
  refine c.op.act0 ?_
  unfold EE.pair
  refine .sum (fun i _ => .sum (fun j _ => ?_))
  exact (((h.part i j).extend hτ.neg).part i j).cong
    (fun r X => extend_screen r _ _ _ X i j (off r i j))
    (fun z => mul_comm (F z i j) _)

end

/-! ## Existential symbols -/

def Piece (g : Setup) (ℓ : K) (d : ℕ) (f : Family g) : Prop :=
  ∃ F, Packet g ℓ d f F

def Bundle (g : Setup) (ℓ : K) (d : ℕ) (f : Row g → MF) : Prop :=
  ∃ F, Tensor g ℓ d f F

namespace Piece

variable {f f' : Family g}

theorem cong (h : Piece g ℓ d f) (e : ∀ r X, f r X = f' r X) :
    Piece g ℓ d f' :=
  (funext fun r => funext (e r)) ▸ h

theorem zero : Piece g ℓ d (fun _ _ => 0) := ⟨_, .zero⟩

theorem mono (h : Piece g ℓ d f) (le : d ≤ e) : Piece g ℓ e f :=
  let ⟨_, h⟩ := h; ⟨_, h.mono le⟩

theorem add (h : Piece g ℓ d f) (h' : Piece g ℓ d f') :
    Piece g ℓ d (fun r X => f r X + f' r X) :=
  let ⟨_, h⟩ := h; let ⟨_, h'⟩ := h'; ⟨_, h.add h'⟩

theorem neg (h : Piece g ℓ d f) : Piece g ℓ d (fun r X => -(f r X)) :=
  let ⟨_, h⟩ := h; ⟨_, h.neg⟩

theorem mul (h : Piece g ℓ d f) {t T} (ht : Op g 0 e t T) :
    Piece g ℓ (d + e) (fun r X => t r X * f r X) :=
  let ⟨_, h⟩ := h; ⟨_, ht.act0 h⟩

end Piece

variable {f f' : Row g → MF}

namespace Bundle

theorem cong (h : Bundle g ℓ d f) (e : ∀ r, f r = f' r) : Bundle g ℓ d f' :=
  funext e ▸ h

theorem part (h : Bundle g ℓ d f) (i j) : Piece g ℓ d (fun r X => f r X i j) :=
  let ⟨_, h⟩ := h; ⟨_, h.part i j⟩

theorem intro (h : ∀ i j, Piece g ℓ d (fun r X => f r X i j)) :
    Bundle g ℓ d f := by
  choose F p using h
  exact ⟨fun z => Matrix.of fun i j => F i j z, ⟨p⟩⟩

theorem mono (h : Bundle g ℓ d f) (le : d ≤ e) : Bundle g ℓ e f :=
  let ⟨_, h⟩ := h; ⟨_, h.mono le⟩

theorem add (h : Bundle g ℓ d f) (h' : Bundle g ℓ d f') :
    Bundle g ℓ d (fun r => f r + f' r) :=
  let ⟨_, h⟩ := h; let ⟨_, h'⟩ := h'; ⟨_, h.add h'⟩

end Bundle

/-- Scale a source to packet size. -/
def small (f : Row g → MF) (r : Row g) : MF := r.scaleDown • f r

theorem scale_add (f f' : Row g → MF) :
    small (fun r => f r + f' r) = fun r => small f r + small f' r :=
  funext fun _ => smul_add ..

/-! ## Auxiliary corrections -/

namespace Bundle

variable [PlaneTheory] [ArcTheory]

private theorem scaled_trace {u : Family g}
    (h : Piece g ℓ d (fun r X => r.scaleDown * u r X)) :
    Piece g ℓ d (fun r X => (-(2 * g.p.A (X 3) * r.q ^ 2)⁻¹) • u r X) := by
  have p : Price 0 (2 : KC)⁻¹ := by dprice []
  refine ((h.mul ((Op.const₀ p).mul0 g.seedA_inv.op)).neg).cong fun r X => ?_
  rw [Row.scaleDown, KC.smul_def]
  push_cast
  rw [mul_inv, mul_inv]
  ring

private theorem traceFix (h : Bundle g ℓ d (small f)) :
    Bundle g ℓ d (fun r => g.p.traceFix (r.label ℓ) (f r)) := by
  have t := scaled_trace (u := fun r X => f r X 3 3) (h.part 3 3)
  apply Bundle.intro
  apply Plane.byFour <;> apply Plane.byFour <;>
    simp only [Plane.traceFix, Matrix.of_apply, Plane.getFour] <;> try exact Piece.zero
  · simp only [KC.smul_def ( _ ^ 2)]
    exact t.mul g.seedA.sq.op
  · exact t

private theorem mixFix (h : Bundle g ℓ d (small f)) :
    Bundle g ℓ d (fun r => g.p.mixFix (r.label ℓ) (f r)) := by
  have y : Piece g ℓ d (fun r X => (g.p.A (X 3) / r.q ^ 2) • f r X 0 3) := by
    refine ((h.part 0 3).mul g.seedA.op).cong fun r X => ?_
    simp only [small, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, KC.smul_def,
      KC.ofK_mul, KC.ofK_inv, KC.ofK_pow, div_eq_mul_inv, mul_assoc, Row.scaleDown]
  have z : Piece g ℓ d (fun r X => (g.p.A (X 3) * r.q ^ 2)⁻¹ • f r X 2 3) := by
    refine ((h.part 2 3).mul g.seedA_inv.op).cong fun r X => ?_
    simp only [small, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, KC.smul_def, mul_inv,
      KC.ofK_mul, KC.ofK_inv, KC.ofK_pow, mul_assoc, Row.scaleDown]
  apply Bundle.intro
  apply Plane.byFour <;> apply Plane.byFour <;>
    simp only [Plane.mixFix, Matrix.of_apply, Plane.getFour] <;> try exact Piece.zero
  · exact y
  · exact z
  · exact y
  · exact z

private theorem lastFix (h : Bundle g ℓ d (small f)) :
    Bundle g ℓ d (fun r => g.p.lastFix (r.label ℓ) (f r)) := by
  apply Bundle.intro
  apply Plane.byFour <;> apply Plane.byFour <;>
    simp only [Plane.lastFix, Matrix.of_apply, Plane.getFour] <;> try exact Piece.zero
  apply scaled_trace
  refine (((h.part 0 0).mul g.seedA.sq.op).add (h.part 2 2)).cong fun r X => ?_
  rw [KC.smul_def, mul_add, mul_left_comm r.scaleDown]
  rfl

variable [ElemTheory] [LightTheory] [TransferTheory] [FilterTheory]

private theorem residual (h : Bundle g ℓ d (small f)) (h' : Bundle g ℓ d f') :
    Bundle g ℓ (d + 140) (small (fun r => g.p.rest.L (f' r) + f r)) := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  rw [scale_add]
  exact ⟨_, h'.density.add (h.mono (by omega))⟩

theorem auxiliary (h : Bundle g ℓ d (small f)) :
    Bundle g ℓ (d + 280) (fun r => g.p.aux (r.label ℓ) (f r)) := by
  have v := h.traceFix
  have u := (v.mono (by omega)).add (h.residual v).mixFix
  exact (u.mono (by omega)).add ((h.mono (by omega)).residual u).lastFix

end Bundle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder
