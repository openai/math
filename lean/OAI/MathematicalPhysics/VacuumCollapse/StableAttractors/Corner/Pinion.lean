module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.DiagonalAPI

/-!
# Diagonal operators at a focus

Boots up the calculations in `Pinion` for [V] K3. How the diagonal
operators, on fields with expansions, reduce for the leading coefficient
to the same operators in a frozen model. And basic calculus in the
normalized frame at the center.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Pinion

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

open ER Veil Focus
open scoped Accelerate FieldCache

/-!
# Passage to indicial operators

V K3. We pass each polynomial diagonal operator on either face to
its indicial part. The mean, phase and amplitude operators share
a calculation: apply polynomial naturality to slots in the dual
numbers ring — static coefficient and increment — on top of a
relation respected by the scaled derivatives.

Three uses:
* leading term, preserving order of vanishing in the increment,
* class closure (including seminorm estimates for sequences),
* linearity and locality.

The remaining calculation to identify the indicial part is a
flat pencil calculation with all coefficients frozen at the center.
-/

section

/-- Static brush data for taking a diagonal. -/
structure Setup extends Plate where
  phase : Branch → W

/-- The coefficients on one face. -/
def live (h : Hub) (f : Face) : Setup := ⟨f.plate h, f.staticPhase h⟩

/-- Their common zero-degree model: frame, metric, etc. at spatial center,
normalized period zero, scale zero, sharp radius and constant phase field χ. -/
def model (h : Hub) : Setup :=
  { live h .inner with
    brush := { Face.inner.static h with radius := rad }
    p := 0 }

def ink (S : Setup) (B : Branch) : Pencil W := S.toPlate.ink (S.phase B)

/-- Variation with given metric, phase and amplitude increments (single harmonic). -/
def dual (S : Setup) (B : Branch) (k : ℤ) (G : Ten W) (dχ : W) (A : Ten W) :
    Pencil (DualNumber W) :=
  withVar (ink S B) (S.brush.stroke k 0 G dχ A)

/-- One block of the diagonal operator. -/
abbrev Block (ι : Type) := Setup → (ι → W) → (ι → W)

def meanBlock : Block IdS := fun S u l =>
  (Pencil.wave (dual S .incoming 0 u 0 0) l).snd

def ampBlock (B : Branch) (k : ℤ) : Block IdS := fun S u l =>
  (Pencil.wave (dual S B k 0 0 u) l).snd

def phaseBlock (B : Branch) : Block Unit := fun S u i =>
  (Pencil.eik (dual S B 0 0 (u i) 0)).snd

variable {h : Hub} {f : Face}

/-! ## Static coefficients -/

/-- Around the corner: static u on one face has head v. -/
structure Lead (h : Hub) (f : Face) (u v : W) : Prop where
  ph (G : Gauge) : PH G h f 0 u
  head : Head h f 0 u v

namespace Lead

theorem of_series {u v : W} {g : ℕ → W}
    (hu : ∀ G, Series G h f 0 u g) (he : EqOn (g 0) v h.cone) :
    Lead h f u v :=
  ⟨fun G => (hu G).ph, Head.of_zero (hu _).std he⟩

theorem zero : Lead h f 0 0 := ⟨fun _ => .zero, .zero⟩

variable (hh : h.Good)
include hh

theorem fixed (c : ℂ) : Lead h f (fun _ => c) (fun _ => c) :=
  ⟨fun _ => (Series.const hh 0 (Gauge.Dom.const c)).ph, .fixed hh c⟩

theorem scale : Lead h f (live h f).brush.scale 0 := by
  cases f
  · change Lead h .outer (complexify rad) _
    have hd : Face.outer.power 0 4 = 1 := by norm_num [Face.power, Face.slope]
    unfold complexify
    conv => arg 3; ext x; rw [← Real.rpow_one (rad x)]
    apply of_series (fun _ => Series.radial hh 1 hd rfl)
    intro x _
    rfl
  · exact zero

theorem p : Lead h f (live h f).p 0 := by
  cases f
  · exact zero
  · change Lead h .inner (fun x => ((rho x)⁻¹ : ℝ)) _
    have hd : Face.inner.power 0 4 = -1 := by norm_num [Face.power, Face.slope]
    simp_rw [← Real.rpow_neg_one]
    apply of_series (fun _ => Series.radial hh (-1) hd rfl)
    intro x _
    rfl

theorem gradient (i : Fin 3) :
    Lead h f (complexify (pd i.succ f.radius)) (complexify (pd i.succ rad)) := by
  apply of_series (fun _ => Series.radiusGrad hh i)
  intro x hx
  simp [single, complexify, chop_mem hx, pd_rad hx.2]

theorem regular {u : W} (hu : ∀ G, Regular G h.dom u) :
    Lead h f (u ∘ f.anchor) (u ∘ Face.inner.anchor) := by
  have e : u ∘ Face.inner.anchor = spatial 0 u := by
    funext x; simp [spatial_zero, Face.anchor, dilate]
  cases f
  · rw [e]
    apply of_series (fun G => (hu G).outer hh)
    intro x hx
    simp [thin, spatialTerms, chop_mem hx]
  · rw [e]
    apply of_series (fun G => (hu G).inner_one hh (show 4*0 ≤ 0 from le_rfl))
    intro x hx
    simp [single, spatialTerms, chop_mem hx]

theorem frame (i : Fin 3) (s : Fin 4) :
    Lead h f ((live h f).brush.B i s) ((model h).brush.B i s) :=
  regular hh fun _ => hh.jac_reg i.succ s

theorem bg (l : BG) : Lead h f ((live h f).bg l) ((model h).bg l) :=
  regular hh fun _ => hh.back_reg l

theorem phase (B : Branch) :
    Lead h f ((live h f).phase B) ((model h).phase B) := by
  cases f
  · exact ⟨fun _ => (hh.phase_series B).ph, hh.phase_head B⟩
  · exact fixed hh _

end Lead

/-! ## Transfer relation

Compare fields on the live setup and on S.

* Grade false: static coefficient; true: increment.
* Allow I-indexed families on live side (so we can treat seminorm
  estimates and linearity as well).
* Start with the primitive static fields above. Specifically
  `lift` provides a rule every time we have such a `Lead` result.
  We intend S to be either model (when studying head terms) or just
  the same live setup (so `lift` uses an identity relation or
  the PH result).
* Now the whole calculation respects this relation, including
  the spatially scaled vector fields (assumed) and the lab
  derivatives with scale factor (by composition).
-/

structure Transfer (h : Hub) (f : Face) (S : Setup) (I : Type) where
  good : h.Good
  r : Bool → (I → W) → W → Prop
  zero {b} : r b 0 0
  add {b u v U V} : r b u U → r b v V → r b (u + v) (U + V)
  mul {b u v U V} : r false u U → r b v V → r b (u * v) (U * V)
  vec {b u U} : r b u U → ∀ i, r b (fun j => Z f.radius i (u j)) (Z S.brush.radius i U)
  lift (g : Setup → W) : Lead h f (g (live h f)) (g (model h)) →
    r false (fun _ => g (live h f)) (g S)

namespace Transfer
variable {I : Type} {S : Setup} (t : Transfer h f S I)
variable {b : Bool} {u v : I → W} {U V : W}
local notation "S₀" => (live h f)

theorem fixed (c : ℂ) : t.r false (fun _ _ => c) (fun _ => c) :=
  t.lift (fun _ _ => c) (.fixed t.good c)

theorem pow (hu : t.r false u U) (n : ℕ) :
    t.r false (u ^ n) (U ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact t.fixed 1
  | succ n ih => rw [pow_succ, pow_succ]; exact t.mul ih hu

theorem neg (hu : t.r b u U) : t.r b (-u) (-U) := by
  rw [← neg_one_mul u, ← neg_one_mul U]
  exact t.mul (t.fixed (-1)) hu

theorem sub (hu : t.r b u U) (hv : t.r b v V) : t.r b (u-v) (U-V) := by
  simpa only [sub_eq_add_neg] using t.add hu (t.neg hv)

theorem sum {α : Type} (s : Finset α) {a : α → I → W} {A : α → W}
    (ha : ∀ i, t.r b (a i) (A i)) :
    t.r b (fun j => ∑ i ∈ s, a i j) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact t.zero
  | insert _ _ hi ih => simp only [Finset.sum_insert hi]; exact t.add (ha _) ih

theorem spin (hu : t.r b u U) (k : ℤ) :
    t.r b (fun j => spinK k (u j)) (spinK k U) :=
  t.mul (t.fixed _) hu

theorem scale : t.r false (fun _ => (S₀).brush.scale) S.brush.scale :=
  t.lift (fun s => s.brush.scale) (.scale t.good)

theorem frame (i : Fin 3) (s : Fin 4) :
    t.r false (fun _ => (S₀).brush.B i s) (S.brush.B i s) :=
  t.lift (fun s' => s'.brush.B i s) (.frame t.good i s)

theorem d (hu : t.r b u U) (s : Fin 4) :
    t.r b (fun j => (S₀).brush.d s (u j)) (S.brush.d s U) := by
  unfold Brush.d
  refine t.add ?_ ?_
  · split
    · exact t.mul t.scale (t.vec hu 0)
    · exact t.zero
  · exact t.sum _ fun i => t.mul (t.frame i s) (t.vec hu i.succ)

theorem ds (s : Fin 4) :
    t.r false (fun _ => (S₀).brush.ds s) (S.brush.ds s) :=
  t.sum _ fun i => t.mul (t.frame i s) (t.lift
    (fun s' => complexify (pd i.succ s'.brush.radius)) (.gradient t.good i))

theorem pencil_slots {p : I → W} {P : W} (hp : t.r b p P)
    {d : I → Ports W} {D : Ports W} (hd : ∀ i, t.r b (fun j => d j i) (D i))
    {g : I → Ten W} {G : Ten W} (hg : ∀ i, t.r b (fun j => g j i) (G i))
    {q : I → Four W} {Q : Four W} (hq : ∀ i, t.r b (fun j => q j i) (Q i))
    {a : I → Ten W} {A : Ten W} (ha : ∀ i, t.r b (fun j => a j i) (A i))
    (k : ℤ) (i : Slot) :
    t.r b (fun j => pencil (S₀).brush.d (S₀).brush.ds (spinK k) (p j) (d j) (g j) (q j) (a j) i)
      (pencil S.brush.d S.brush.ds (spinK k) P D G Q A i) := by
  have h1 (s i) := t.sub (t.d (ha i) s) (t.mul (t.ds s) (ha i))
  cases i with
  | p => exact hp
  | port i => exact hd i
  | G i => exact hg i
  | G1 s i => exact t.d (hg i) s
  | G2 s z i => exact t.sub (t.d (t.d (hg i) z) s) (t.mul (t.ds s) (t.d (hg i) z))
  | q s => exact hq s
  | q1 s z => exact t.d (hq z) s
  | A i => exact ha i
  | A1 s i => exact h1 s i
  | A2 s z i => exact t.sub (t.d (h1 z i) s) (t.mul (t.mul (t.fixed 2) (t.ds s)) (h1 z i))
  | dot i => exact t.spin (ha i) k
  | ddot i => exact t.spin (t.spin (ha i) k) k
  | dot1 s i => exact t.spin (h1 s i) k

theorem ink_slots (B : Branch) (i : Slot) :
    t.r false (fun _ => ink S₀ B i) (ink S B i) := by
  have χ := t.lift (fun s => s.phase B) (.phase t.good B)
  have bg (l) := t.lift (fun s => s.bg l) (.bg t.good l)
  apply t.pencil_slots
  · exact t.lift (fun s => s.p) (.p t.good)
  · exact fun i => t.mul (t.pow t.scale i.weight) (bg (.port i))
  · exact fun i => bg (.bulk i)
  · intro s
    unfold axisQ
    refine t.add (t.add ?_ (t.mul (t.ds s) χ)) (t.d χ s)
    split
    · exact t.fixed 1
    · exact t.zero
  · exact fun _ => t.zero

theorem mul' (hu : t.r b u U) (hv : t.r false v V) : t.r b (u*v) (U*V) := by
  rw [mul_comm u, mul_comm U]; exact t.mul hv hu

def poly : PolyRel I (DualNumber W) (DualNumber W) where
  rel _ x y := t.r false (fun j => (x j).fst) y.fst ∧ t.r true (fun j => (x j).snd) y.snd
  zero _ := ⟨t.zero, t.zero⟩
  rat q := ⟨t.fixed ((algebraMap ℚ ℂ) q), t.zero⟩
  add hx hy := ⟨t.add hx.1 hy.1, t.add hx.2 hy.2⟩
  mul hx hy := by
    refine ⟨t.mul hx.1 hy.1, ?_⟩
    simp only [DualNumber.snd_mul]
    exact t.add (t.mul hx.1 hy.2) (t.mul' hx.2 hy.1)

theorem dual_slots (B : Branch) (k : ℤ)
    {g : I → Ten W} {G : Ten W} (hg : ∀ i, t.r true (fun j => g j i) (G i))
    {d : I → W} {D : W} (hd : t.r true d D)
    {a : I → Ten W} {A : Ten W} (ha : ∀ i, t.r true (fun j => a j i) (A i))
    (i : Slot) :
    t.poly.rel 0 (fun j => dual S₀ B k (g j) (d j) (a j) i) (dual S B k G D A i) := by
  refine ⟨t.ink_slots B i, ?_⟩
  apply t.pencil_slots
  · exact t.zero
  · exact fun _ => t.zero
  · exact hg
  · exact fun s => t.add (t.mul (t.ds s) hd) (t.d hd s)
  · exact ha

end Transfer

/-- Common criterion for our three uses. -/
def Respects {ι : Type} (r : Block ι) : Prop :=
  ∀ {h f S I} (t : Transfer h f S I)
    (u : I → ι → W) (v : ι → W),
    (∀ i, t.r true (fun j => u j i) (v i)) → ∀ i,
      t.r true (fun j => r (live h f) (u j) i) (r S v i)

theorem mean_transfer : Respects meanBlock := fun {h f S _} t u v hu l =>
  (Pencil.wave.polyrel t.poly (fun j => dual (live h f) .incoming 0 (u j) 0 0)
    (dual S .incoming 0 v 0 0) (t.dual_slots _ _ hu t.zero (fun _ => t.zero)) l).2

theorem amp_transfer (B k) : Respects (ampBlock B k) := fun {h f S _} t u v hu l =>
  (Pencil.wave.polyrel t.poly (fun j => dual (live h f) B k 0 0 (u j))
    (dual S B k 0 0 v) (t.dual_slots _ _ (fun _ => t.zero) t.zero hu) l).2

theorem phase_transfer (B) : Respects (phaseBlock B) := fun {h f S _} t u v hu i =>
  (Pencil.eik.polyrel t.poly (fun j => dual (live h f) B 0 0 (u j i) 0)
    (dual S B 0 0 (v i) 0)
    (t.dual_slots _ _ (fun _ => t.zero) (hu i) (fun _ => t.zero))).2

/-! ## Applications -/

variable (hh : h.Good)

def leading (j : ℕ) : Transfer h f (model h) Unit where
  good := hh
  r b u v := Head h f (if b then j else 0) (u ()) v
  zero := .zero
  add hu hv := hu.add hv
  mul hu hv := hu.mul_left hv hh
  vec hu i := hu.vec i
  lift _ h := h.head

def closure (G : Gauge) : Transfer h f (live h f) Cur where
  good := hh
  r _ u _ := PH G h f 0 @u
  zero := .zero
  add hu hv := hu.add hv
  mul hu hv := hu.mul hv hh
  vec hu i := hu.vec i
  lift _ h := h.ph G

/-- Local linearity: target field agrees locally with difference of inputs. -/
def localDiff {x : Pt} (hx : x ∈ f.zone h) : Transfer h f (live h f) Bool where
  good := hh
  r b u v := (∀ j, Plain h f 0 (u j)) ∧
    if b then v =ᶠ[𝓝 x] u true - u false else ∀ j, u j = v
  zero := by
    refine ⟨fun _ => .zero, ?_⟩
    split
    · simp
    · exact fun _ => rfl
  add {b u v U V} hu hv := by
    rcases hu with ⟨hu, eu⟩
    rcases hv with ⟨hv, ev⟩
    refine ⟨fun j => (hu j).add (hv j), ?_⟩
    split_ifs at *
    · convert eu.add ev using 1
      simp only [Pi.add_apply]
      abel
    · simp [eu, ev]
  mul hu hv := by
    rcases hu with ⟨hu, eu⟩
    rcases hv with ⟨hv, ev⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at eu
    refine ⟨fun j => (hu j).mul (hv j) hh, ?_⟩
    split_ifs at *
    · simp only [Pi.mul_apply, eu, ← mul_sub]
      exact (EventuallyEq.refl _ _).mul ev
    · simp [eu, ev]
  vec {b u v} hu i := by
    rcases hu with ⟨hu, eu⟩
    refine ⟨fun j => (hu j).vec i, ?_⟩
    split_ifs at *
    · have sm (j) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (u j) y :=
        (CAt.ev_nat (n := 1) (((hu j).smooth x hx).lower le_top)).mono fun _ s => s.diff1
      filter_upwards [pd_congr_ev i eu, sm true, sm false] with y e ht hf
      simp only [Z, Pi.sub_apply]
      rw [e, show pd i (u true - u false) y = _ from pd_sub i ht hf, smul_sub]
      rfl
    · exact fun j => congrArg _ (eu j)
  lift _ h := ⟨fun _ => h.head.plain, fun _ => rfl⟩

include hh
variable {ι : Type} {r : Block ι} (tr : Respects r)
include tr

theorem local_sub {x : Pt} (hx : x ∈ f.zone h) {u v w : ι → W}
    (hu : ∀ i, Plain h f 0 (u i)) (hv : ∀ i, Plain h f 0 (v i))
    (he : ∀ i, w i =ᶠ[𝓝 x] u i - v i) (i : ι) :
    r (live h f) w i x = r (live h f) u i x - r (live h f) v i x := by
  have e := tr (localDiff hh hx) (fun b => cond b u v) w (fun i =>
    ⟨by rintro (_|_); exact hv i; exact hu i, he i⟩) i
  exact (show _ =ᶠ[𝓝 x] _ from e.2).eq_of_nhds

/-- Reduction to the frozen calculation. -/
theorem valid {b : W} {ρ : Root}
    (hb : ∀ G, Allowed G h f 0 0 (chop h b))
    (hne : ∀ x ∈ h.cone, b x ≠ 0)
    (eqn : ∀ u : ι → W, (∀ i, COn ⊤ (u i) h.cone) → ∀ i, ∀ x ∈ h.cone,
      r (model h) u i x * b x = ρ.act (u i) x) :
    Gear.Valid ⟨r (live h f), ρ, b⟩ h f where
  good := hh
  multiplier := hb
  nz := hne
  ph {G u} hu i := tr (closure hh (f := f) G) (@u) 0 hu i
  sub hu hv i _ hx := local_sub hh tr hx hu hv (fun _ => .rfl) i
  germ {_ u} hx hu he i := by
    have e := local_sub hh tr hx (w := u) hu hu (fun i => by rw [sub_self]; exact he i) i
    exact e.trans (sub_self _)
  indicial {j u v} hu i x hx := by
    have head : Head h f j (r (live h f) u i) (r (model h) v i) :=
      tr (leading hh (f := f) j) (fun _ => u) v hu i
    change term h f 0 (r (live h f) u i) j x * b x = _
    rw [head.top hx]
    exact eqn v (fun i => (hu i).smooth) i x hx

end

/-!
# The frame at a focus

At each time t, `bulk` and `U` are the center metric in lab frame and
its inverse. In the axis frame it is constant times Minkowski (`L`
factor on inverse). The `knob`s will be our normalizing multipliers
(inverting determinant and L factors).
-/

section

def mid (t : ℝ) : Pt := X.cons t 0
def point (h : Hub) (t : ℝ) := h.ax.lab (mid t)

/-- Center coefficients in lab frame. -/
def bulk (h : Hub) (t : ℝ) : Ten ℂ := fun i => h.g (point h t) i
def U (h : Hub) (t : ℝ) : Ten ℂ := fun i => invTen (h.g (point h t)) i
def N (h : Hub) (t : ℝ) : ℂ := normalizer (h.g (point h t))

def Δ (h : Hub) (t : ℝ) : ℂ := h.d0 (mid t)
def L (h : Hub) (t : ℝ) : ℂ := (((h.G (point h t)).lapse^2)⁻¹ : ℝ)

/-- Frame from lab to axis coordinates: frozen rest frame. -/
def wire (h : Hub) (i s : Fin 4) (t : ℝ) : ℂ := h.toAxis (mid t) i s

def clock (u : ℝ → ℂ) : W := fun x => u (x 0)

def σ (B : Branch) : ℂ := -B.sgn
def ik (k : ℤ) : ℂ := Complex.I * k

def knob (h : Hub) (n : ℕ) (c : ℂ) (t : ℝ) : ℂ :=
  (Δ h t ^ n * c * L h t)⁻¹

variable {h : Hub} {x : Pt} {t : ℝ} {G : Gauge} {f : Face}

theorem mid_reg : CAt ⊤ mid t :=
  X.contDiff_cons.contDiffAt.comp _ (contDiffAt_id.prodMk contDiffAt_const)

theorem mid_mem (ht : t ∈ h.clocks) : mid t ∈ h.stone :=
  Hub.stone_axial ht

theorem det_cast (g : Ten ℝ) :
    (Raw.det (fun i => (g i : ℂ))) = Raw.det g :=
  Eq.symm (Raw.det.polyrel (mapPoly Complex.ofRealHom) (fun _ => g) _ (fun _ => rfl))

theorem det_bulk : Raw.det (bulk h t) = Δ h t := det_cast _

theorem inner_det : h.innerDet = clock (Δ h) := funext fun _ => det_bulk

theorem ik_ne {k : ℤ} (hk : k ≠ 0) : ik k ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)

theorem σ_sq (B : Branch) : σ B ^ 2 = 1 := by cases B <;> norm_num [σ, Branch.sgn]

theorem σ_ne (B : Branch) : σ B ≠ 0 := by cases B <;> norm_num [σ, Branch.sgn]

theorem inv_cast {g : Ten ℝ} (hg : Temporal (unpack g)) :
    Raw.IsInv (fun i => (g i : ℂ)) (fun i => (invTen g i : ℂ)) := by
  intro i j
  have he := congrArg Complex.ofReal (invTen_isInv_temporal hg i j)
  push_cast at he
  rw [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] at he
  exact he

theorem norm_cast {g : Ten ℝ} (hg : Temporal (unpack g)) :
    unpack (fun i => (invTen g i : ℂ)) 0 0 * (normalizer g : ℂ) = 1 :=
  (Complex.ofReal_mul ..).symm.trans ((congrArg _ (mul_normalizer hg)).trans Complex.ofReal_one)

theorem clocked {u : ℝ → ℂ} (hu : COn ⊤ u h.clocks) :
    Regular G h.cyl (clock u) := by
  apply AllSmooth.regular
  intro x hx
  have r := AllSmooth.compact h.compact_clocks hu (x 0) (hx.mono fun p => Hub.clocks_of_times p)
  exact r.comp (f := fun y : Pt => y 0)
    (Gauge.Drift.coord_self 0 (by rw [mul_one]; exact .refl)).fits_one

variable (hh : h.Good)
include hh

theorem Δ_ne (ht : t ∈ h.clocks) : Δ h t ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (hh.d0_nz (mid_mem ht))

theorem Δ_reg (ht : t ∈ h.clocks) : CAt ⊤ (Δ h) t :=
  (CAt.chain (hh.d0_reg (mid_mem ht)) mid_reg).clm Complex.ofRealCLM

theorem inner_recip : Regular G h.cyl (fun x => (h.innerDet x)⁻¹) := by
  rw [inner_det]
  exact clocked (u := (Δ h)⁻¹) fun _ ht => (Δ_reg hh ht).inv (Δ_ne hh ht)

theorem temp (ht : t ∈ h.clocks) : TemporalAt ⊤ h.G (point h t) :=
  hh.temporal (mid_mem ht)

theorem inverse (ht : t ∈ h.clocks) : Raw.IsInv (bulk h t) (U h t) :=
  inv_cast (temp hh ht).temporal

theorem normalized (ht : t ∈ h.clocks) : unpack (U h t) 0 0 * N h t = 1 :=
  norm_cast (temp hh ht).temporal

theorem L_ne (ht : t ∈ h.clocks) : L h t ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ (temp hh ht).temporal.lapse_pos.ne'))

theorem point_reg (ht : t ∈ h.clocks) : CAt ⊤ (point h) t :=
  CAt.chain (f := mid) (hh.lab_reg (mid_mem ht)) mid_reg

theorem L_reg (ht : t ∈ h.clocks) : CAt ⊤ (L h) t := by
  have m := CAt.chain (f := point h) (temp hh ht).smooth (point_reg hh ht)
  have hl := CAt.chain (f := fun t => h.G (point h t)) (temp hh ht).temporal.lapse_reg m
  exact CAt.clm ((hl.pow 2).inv (pow_ne_zero _ (temp hh ht).temporal.lapse_pos.ne'))
    Complex.ofRealCLM

theorem wire_reg (ht : t ∈ h.clocks) (i s) : CAt ⊤ (wire h i s) t :=
  (CAt.chain ((hh.toAxis_reg (mid_mem ht)).entry i s) mid_reg).clm Complex.ofRealCLM

theorem bulk_reg (ht : t ∈ h.clocks) (l : IdS) : CAt ⊤ (fun z => bulk h z l) t :=
  (CAt.chain (f := point h) (hh.bg_lab_reg (mid_mem ht) (.bulk l))
    (point_reg hh ht)).clm Complex.ofRealCLM

section
variable (n : ℕ) {c : ℂ} (hc : c ≠ 0)
include hc

theorem factor_ne (ht : t ∈ h.clocks) : Δ h t ^ n * c * L h t ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Δ_ne hh ht)) hc) (L_ne hh ht)

theorem knob_ne (ht : t ∈ h.clocks) : knob h n c t ≠ 0 :=
  inv_ne_zero (factor_ne hh n hc ht)

theorem knob_reg : COn ⊤ (knob h n c) h.clocks := fun _ ht =>
  ((((Δ_reg hh ht).pow _).mul contDiffAt_const).mul (L_reg hh ht)).inv (factor_ne hh n hc ht)

theorem allowed :
    Allowed G h f 0 0 (chop h (clock (knob h n c))) := by
  refine ⟨?_, by omega⟩
  apply Logs.pure _ ((clocked (knob_reg hh n hc)).restrict (fun _ p => p.1))
  exact Ev.all fun x _ => by simp [Face.power, clock]

theorem adjust (ht : t ∈ h.clocks) {u v : ℂ}
    (e : u = Δ h t ^ n * c * L h t * v) : u * knob h n c t = v := by
  rw [e, knob, mul_right_comm, mul_inv_cancel₀ (factor_ne hh n hc ht), one_mul]

end

/-! ## Normalization -/

theorem wire_time (ht : t ∈ h.times) (s : Fin 4) :
    wire h 0 s t = if s = 0 then 1 else 0 := by
  have hm : mid t ∈ h.dom := Hub.dom_axial ht
  simp [wire, hh.toAxis_clock hm, apply_ite Complex.ofReal]

theorem normalized_frame (ht : t ∈ h.clocks) (i j : Fin 4) :
    ∑ s, ∑ a, unpack (U h t) s a * (wire h i s t * wire h j a t) =
      if i = j then (if i = 0 then -L h t else L h t) else 0 := by
  have frame : h.toAxis (mid t) = (h.G (point h t)).skyFrame.inv := by
    unfold Hub.toAxis point mid
    rw [Axis.lab_zero]
    exact (hh.ax_clock ht).jac_localize
  have pull := congrArg Mat.inv (Oriented.skyFrame_pull (temp hh ht).temporal)
  rw [Mat.inv_pull, Mat.inv_smul, mink_inv, ← frame] at pull
  have e := congrFun (congrFun pull i) j
  have z := congrArg Complex.ofReal e
  simp only [Mat.pull, Mat.mm_apply, Mat.tp_apply, Finset.mul_sum,
    Complex.ofReal_sum, Complex.ofReal_mul] at z
  refine Eq.trans ?_ (z.trans ?_)
  · refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
    rw [mul_left_comm]
    change wire h i s t * (↑(unpack (invTen (h.g (point h t))) s a) * _) = _
    rw [invTen_unpack]
    rfl
  · simp [mink, L, apply_ite Complex.ofReal]

/-- Read an axis covector v in lab components. -/
def lab (h : Hub) (t : ℝ) (v : Four ℂ) : Four ℂ :=
  fun s => ∑ i, wire h i s t * v i

/-- Trace in lab metric. -/
def trc (h : Hub) (t : ℝ) (p : Four (Four ℂ)) : ℂ :=
  ∑ s, ∑ a, unpack (U h t) s a * p s a

theorem tr_lab (ht : t ∈ h.clocks) (p : Four (Four ℂ)) :
    trc h t (fun s a => lab h t (fun i => lab h t (p i) a) s) =
      L h t * (-p 0 0 + ∑ i : Fin 3, p i.succ i.succ) := by
  simp only [trc, lab, Finset.mul_sum]
  -- Pull the axis indices to the outside.
  conv_lhs =>
    rw [Finset.sum_comm_cycle]
    arg 2; ext; rw [Finset.sum_comm_cycle]
  simp only [← mul_assoc, ← Finset.sum_mul]
  simp only [mul_assoc, normalized_frame hh ht, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Fin.sum_univ_succ]
  simp [mul_add, Finset.mul_sum]

theorem bil_lab (ht : t ∈ h.clocks) (v w : Four ℂ) :
    Raw.bil (U h t) (lab h t v) (lab h t w) =
      L h t * (-(v 0 * w 0) + ∑ i : Fin 3, v i.succ * w i.succ) := by
  rw [← tr_lab hh ht (fun i j => v i * w j)]
  unfold trc Raw.bil
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_assoc]
  congr 1
  unfold lab
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_assoc, Finset.mul_sum (a := v _)]
  simp only [mul_left_comm]

/-! ## Frozen spatial differentiation, with a harmonic

`jet`: spatial derivatives, with temporal derivative just
multiplication by i k at harmonic k. In lab components this
operator is `Hub.light`. Since `wire` depends only on time, it
pulls through these derivatives (`jet_framed`). Thus we can trace
a differentiated axis covector by `tr_lab`. In particular, up to L factors:

* iterating on a scalar gives Helmholtz;
* k = 0 gives spatial Laplacian;
* at k = 0 with radial unit vector, get 2/r (see next file).
-/

omit hh

theorem clock_reg {u : ℝ → ℂ} (hu : CAt ⊤ u (x 0)) : CAt ⊤ (clock u) x :=
  hu.comp x (f := fun y : Pt => y 0) (by fun_prop)

theorem pd_clock {u : ℝ → ℂ} (hu : CAt ⊤ u (x 0)) (i : Fin 3) :
    pd i.succ (clock u) x = 0 := by
  unfold clock
  rw [pd_chain (f := fun y : Pt => y 0) i.succ (hu.diff le_top) (by fun_prop),
    pd_apply (f := fun y => y) i.succ differentiableAt_id, pd_id, axis_apply]
  rw [ite_eq_right (Ne.symm i.succ_ne_zero), map_zero]

def jet (k : ℤ) (u : W) : Four W :=
  Fin.cases (fun x => ik k * u x) (fun i => pd i.succ u)

theorem jet_reg {u : W} (hu : CAt ⊤ u x) (k : ℤ) (i : Fin 4) :
    CAt ⊤ (jet k u i) x := by
  cases i using Fin.cases
  · exact contDiffAt_const.mul hu
  · simpa [jet] using hu.pd _ le_top

def framed (h : Hub) (v : Four W) (s : Fin 4) : W :=
  fun x => lab h (x 0) (fun i => v i x) s

include hh

theorem jet_framed {v : Four W} {u : W} (hx : x ∈ h.cyl)
    (hv : ∀ i, CAt ⊤ (v i) x) {s : Fin 4} (e : u =ᶠ[𝓝 x] framed h v s)
    (k : ℤ) (i : Fin 4) :
    jet k u i x = lab h (x 0) (fun j => jet k (v j) i x) s := by
  cases i using Fin.cases with
  | zero =>
    simp [jet, e.eq_of_nhds, framed, lab, Finset.mul_sum, mul_left_comm]
  | succ i =>
    have d (j) := wire_reg hh (Hub.clocks_of_times hx) j s
    have dw (j) := (clock_reg (d j)).diff le_top
    simp only [jet, Fin.cases_succ]
    rw [pd_congr _ e]
    refine (pd_sum (s := Finset.univ) i.succ
      (fun j _ => (dw j).fun_mul ((hv j).diff le_top))).trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pd_mul i.succ (dw j) ((hv j).diff le_top), pd_clock (d j), zero_mul, zero_add]
    rfl

theorem light_framed (hx : x ∈ h.cyl) (k : ℤ) (u : W) (s : Fin 4) :
    h.light k s u x = framed h (jet k u) s x := by
  unfold framed lab Hub.light
  rw [Fin.sum_univ_succ (n := 3), wire_time hh hx]
  simp only [jet, Fin.cases_succ, Fin.cases_zero, Pi.add_apply, Finset.sum_apply]
  split <;> simp only [one_mul, zero_mul] <;> rfl

theorem tr_light (hx : x ∈ h.cyl) {v u : Four W}
    (hv : ∀ i, CAt ⊤ (v i) x) (e : ∀ s, u s =ᶠ[𝓝 x] framed h v s) (k : ℤ) :
    trc h (x 0) (fun s a => h.light k s (u a) x) =
      L h (x 0) * (-(ik k * v 0 x) + ∑ i : Fin 3, pd i.succ (v i.succ) x) := by
  have eqn := tr_lab hh (Hub.clocks_of_times hx) (fun i j => jet k (v j) i x)
  simp only [light_framed hh hx, framed, jet_framed hh hx hv (e _)]
  simpa only [jet, Fin.cases_succ, Fin.cases_zero] using eqn

theorem light_reg {u : W} (hx : x ∈ h.cyl) (hu : CAt ⊤ u x) (k : ℤ) (s : Fin 4) :
    CAt ⊤ (h.light k s u) x := by
  have eqn : h.light k s u =ᶠ[𝓝 x] framed h (jet k u) s :=
    (h.open_cyl.eventually_mem hx).mono fun _ hy => light_framed hh hy k u s
  exact (ContDiffAt.sum (s := Finset.univ) fun i _ =>
    (clock_reg (wire_reg hh (Hub.clocks_of_times hx) i s)).mul (jet_reg hu k i)
    ).congr_of_eventuallyEq eqn

theorem tr_light_light {u : W} (hx : x ∈ h.cyl) (hu : CAt ⊤ u x) (k : ℤ) :
    trc h (x 0) (fun s a => h.light k s (h.light k a u) x) =
      L h (x 0) * ((∑ i : Fin 3, pd i.succ (pd i.succ u) x) + (k : ℂ)^2 * u x) := by
  rw [tr_light hh hx (jet_reg hu k) (u := fun a => h.light k a u) (fun s =>
    (h.open_cyl.eventually_mem hx).mono fun _ hy => light_framed hh hy k u s)]
  simp only [jet, Fin.cases_succ, Fin.cases_zero, ik]
  congr 1
  linear_combination -(k : ℂ)^2 * u x * Complex.I_sq

omit hh

theorem light_zero_mode (s : Fin 4) (u : W) (x : Pt) :
    h.light 0 s u x = ∑ i : Fin 3, wire h i.succ s (x 0) * pd i.succ u x := by
  simp only [Hub.light, spinK, Int.cast_zero, mul_zero, zero_smul, ite_self,
    zero_add, Finset.sum_apply]
  rfl

theorem light_mul {u v : W} (hu : CAt ⊤ u x) (hv : CAt ⊤ v x) (s : Fin 4) :
    h.light 0 s (fun y => u y * v y) x =
      h.light 0 s u x * v x + u x * h.light 0 s v x := by
  simp only [light_zero_mode, pd_mul _ (hu.diff le_top) (hv.diff le_top), mul_add,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm]

theorem light_vanish {u : W} (he : u =ᶠ[𝓝 x] 0) (s : Fin 4) :
    h.light 0 s u x = 0 := by
  simp [light_zero_mode, pd_congr _ he, show ∀ i, pd i (0 : W) x = 0 from fun _ => pd_const ..]

include hh in
theorem light_base (hx : x ∈ h.cyl) (l : IdS) (s : Fin 4) :
    h.light 0 s (h.innerMetric l) x = 0 := by
  change h.light 0 s (clock (fun t => bulk h t l)) x = 0
  simp [light_zero_mode, pd_clock (bulk_reg hh (Hub.clocks_of_times hx) l)]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Pinion
