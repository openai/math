module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Temporal.Shear

/-!
# Deforming the generator and synthesis symbols

Consider a horizontal evolution `∂s Z = op F Z` and synthesis
`Y = op J Z`, with `s` the natural time. Replace both fields
`Z(s,x), Y(s,x)` by their values at `(s + u h(x), x)`; thus each
new family satisfies `D Z = D Y = 0` for `D = ∂u − h ∂s`.
To keep the evolution and synthesis laws, deform both symbols
`f = F,J` by

  D f = [h, f] # F

in composition calculus. This is only approximate to high order, but
here we can work at finite expansion depth throughout.

The order-one part of `F` is scalar skew; write `F = i p + b`. We
already know how the phase `p` deforms, solving the characteristic
equation. After accounting for this part we have an inhomogeneous
transport equation for the new order-zero part `b`, with leading
term explicitly calculated in `Geometry`. Here we solve for the rest
by successive approximation; `J` is similar.

Two important features of the calculus:

* A spatial derivative of `b` satisfies a better estimate in bulk than
  by just paying for the derivative uniformly at the rough frequency
  cutoff. Thus we allow an envelope `m`.
* We keep track of the self-adjoint part (see `balance`) through errors
  of size *one inverse nominal frequency*, times the same envelope.
  No loss at this order; this accuracy is important in covariance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Temporal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Ultra Micro Stat Set Filter
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Topology
sb_fix_matrix

local notation "X" => V 3
local notation "N" => Freq.N

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

/-- Generator `i p + b`. -/
def gen (p : Z → ℝ) (b : MS J J) : MS J J :=
  fun z => imaginary J p z + b z

/-- Defect in the deformation equation. -/
def flaw (L : ℕ) (h : X → ℝ) (F : MS J J) (f : MS J I) : MS J I :=
  fun z => tail 0 L 0 (comm L h f) F z - (du f z - space h z • ds f z)

/-- Source term transporting `J`. -/
def reply (L : ℕ) (h : X → ℝ) (p : Z → ℝ) (b : MS J J) (f : MS J I) : MS J I :=
  fun z => post L h f (gen p b) z + kick h f z * b z

/-- Source term transporting `b`. -/
def drive (L : ℕ) (h : X → ℝ) (p : Z → ℝ) (b : MS J J) : MS J J :=
  fun z => post L h (gen p b) (gen p b) z + kick h b z * b z

/-- First approximation for `b`. -/
def first (h : X → ℝ) (p₀ p : Z → ℝ) (b₀ : MS J J) : MS J J :=
  fun z => carry h p₀ p b₀ z + eye J (patch h p₀ p) z

/-- Discrepancy in the self-adjoint part `b + bᴴ` w.r.t. scalar target. -/
def balance (b : MS J J) (r : Z → ℝ) : MS J J :=
  fun z => (b z + (b z)ᴴ) - r z • 1

section
variable {p₀ p : Z → ℝ} {h : X → ℝ} {z : Z}

/-! ## Transport identities -/

theorem kick_imag_mul (hh : DifferentiableAt ℝ (space h) z)
    (f : MS J I) (p : Z → ℝ) :
    kick h f z * imaginary J p z = -(p z • normal h f z) := by
  rw [kick_eq hh, imaginary, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      ← mul_smul, Complex.I_mul_I, neg_one_smul, smul_neg]

theorem flaw_reply (hh : DifferentiableAt ℝ (space h) z) {f : MS J I}
    (hf : DifferentiableAt ℝ f z) (p : Z → ℝ) (b : MS J J) (L : ℕ) :
    flaw L h (gen p b) f z = reply L h p b f z - hor .plain h p f z := by
  rw [flaw, reply, post, hor, along_flow _ _ hf]
  have e : kick h f z * gen p b z = -(p z • normal h f z) + kick h f z * b z := by
    rw [gen, Matrix.mul_add, kick_imag_mul hh]
  rw [e]
  abel

theorem BendAt.flaw_drive (g : BendAt h p₀ p z) {b : MS J J}
    (hb : DifferentiableAt ℝ b z) (L : ℕ) :
    flaw L h (gen p b) (gen p b) z = drive L h p b z - hor .density h p b z := by
  have di : DifferentiableAt ℝ (imaginary J p) z := g.pd.smul_const _
  have dg : DifferentiableAt ℝ (gen p b) z := di.fun_add hb
  have flowG : along (flow h p) (gen p b) z = along (flow h p) b z := by
    have e : joint (flow h p z) p z = 0 := g.phase_stationary
    unfold along gen
    rw [joint_plus di hb]
    unfold imaginary
    rw [joint_out g.pd, e, zero_smul, zero_add]
  have kg : kick h (gen p b) z = kick h (imaginary J p) z + kick h b z := by
    rw [kick_eq g.hd, kick_eq g.hd, kick_eq g.hd,
      ← joint_nv _ dg, ← joint_nv _ di, ← joint_nv _ hb]
    unfold gen
    rw [joint_plus di hb, smul_add]
  rw [flaw_reply g.hd dg, reply, drive, hor, hor, flowG, kg,
    kick_imaginary g.hd g.pd, Matrix.add_mul, Matrix.smul_mul, Matrix.neg_mul,
    Matrix.one_mul, smul_neg]
  abel

theorem BendAt.first_source (g : BendAt h p₀ p z)
    {b₀ : MS J J} (hb : DifferentiableAt ℝ b₀ (back h p z)) :
    hor .density h p (first h p₀ p b₀) z = correction h p z • 1 := by
  have e : hor .density h p (carry h p₀ p b₀) z = 0 := g.carry_eq hb
  have de : DifferentiableAt ℝ (eye J (patch h p₀ p)) z := g.patch_diff.smul_const _
  unfold first
  rw [hor_add _ _ _ (g.diff_carry hb) de, e, zero_add, hor, along]
  unfold eye
  rw [joint_out g.patch_diff, ← mul_smul, ← add_smul, ← g.patch_eq]
  rfl

theorem Bend.first_start (g : Bend h p₀ p) (b₀ : MS J J)
    (z : Z) (hz : z.u = 0) : first h p₀ p b₀ z = b₀ z := by
  rw [first, eye, patch_start h g.start z hz, zero_smul, add_zero,
      carry_start _ _ _ _ hz]

/-- Required self-adjoint part on a deformed graph. -/
def tuning (h : X → ℝ) (p₀ p : Z → ℝ) : Z → ℝ :=
  fun z => div p z + twist h p₀ p z

theorem patch_double (h : X → ℝ) (p₀ p : Z → ℝ) (z : Z) :
    patch h p₀ p z + patch h p₀ p z = tuning h p₀ p z -
      jac h p₀ p z * div p₀ (back h p z) := by
  rw [patch, tuning, carry, smul_eq_mul]
  ring

/-- Exact matching at the first approximation. -/
theorem balance_first (h : X → ℝ) (p₀ p : Z → ℝ) (b₀ : MS J J) :
    balance (first h p₀ p b₀) (tuning h p₀ p) =
      carry h p₀ p (balance b₀ (div p₀)) := by
  funext z
  simp only [balance, first, eye, carry, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
  rw [add_add_add_comm, ← add_smul, patch_double, sub_smul, mul_smul, smul_sub, smul_add]
  abel

end

namespace Per
variable {p₀ p : Z → ℝ} {h : X → ℝ} {b : MS J J} {f : MS J I}

omit [Fintype J] in
theorem gen_per (hp : Per p) (hb : Per b) : Per (gen p b) :=
  hp.skew.add hb

theorem first_per (hb : Per b) (hp : Per p) (hp₀ : Per p₀) (hh : Per (space h)) :
    Per (first h p₀ p b) :=
  (hb.carry_per hp hp₀ hh).add (hp.patch_per hp₀ hh).eye

theorem reply_per (hp : Per p) (hb : Per b) (hf : Per f) (hh : Per (space h)) (L : ℕ) :
    Per (reply L h p b f) :=
  (hf.post (hp.gen_per hb) hh L).add ((hf.kick hh).mul hb)

theorem drive_per (hp : Per p) (hb : Per b) (hh : Per (space h)) (L : ℕ) :
    Per (drive L h p b) :=
  ((hp.gen_per hb).post (hp.gen_per hb) hh L).add ((hb.kick hh).mul hb)

theorem flaw_per (hb : Per b) (hf : Per f) (hh : Per (space h)) (L : ℕ) :
    Per (flaw L h b f) :=
  ((hf.comm hh L).tail hb _ _ _).sub ((hf.joint _).sub (hh.smul (hf.joint _)))

end Per

/-! ## Local bounds -/

variable [Freq]
variable {p₀ p : Hy (Z → ℝ)} {h : Hy (X → ℝ)} {b b₁ b₀ a : Hy (MS J J)}
variable {z : Hy Z} {β : Budget} {r l A B : Hy ℝ} {L : ℕ}

namespace Slot

omit [DecidableEq J]
variable {f g : Hy (MS J I)}

theorem add (hf : Slot β z r A f) (hg : Slot β z r A g) (hr : Ev (r ≠ 0)) :
    Slot β z r A (fun y => f y + g y) :=
  ⟨hf.jet.add hg.jet, fun i => hf.jet.x_add hg.jet hr (hf.x i) (hg.x i)⟩

theorem rate {s : Hy ℝ} (hf : Slot β z r A f) (hr : Ev (r ≠ 0)) (h : r ≲[β] s) :
    Slot β z s A f :=
  ⟨hf.jet.rate hr h, fun i => (hf.x i).rate hr h⟩

theorem eq (hf : Slot β z r A f) (he : Ev (g = f)) : Slot β z r A g :=
  ⟨hf.jet.eq he, fun i => (hf.x i).eq (he.mono fun h => by rw [h])⟩

end Slot

omit [DecidableEq J] in
theorem At.slow_slot {f : Hy (MS J I)} (hf : At β z 1 A f) (hr : 1 ≲[β] r) :
    Slot β z r A f := by
  simpa only [mul_one] using (hf.slot (.refl _)).rate oneNZ hr

theorem Local.gen_slot (m : Local β z r L h) (hp : At β z 1 N p)
    (hb : At β z r 1 b) : Slot β z r N (gen p b) :=
  (hp.skew.slow_slot m.slow).add ((hb.slot m.slow).mono (by ugrow [m.fast])) m.ne

namespace Local

variable (m : Local β z r L h)
include m

/-- Linearization of the quadratic `post` term at a generator:
one difference at a time costs `A/N` if the slot cost of the
difference is `A`. -/
theorem post_step (hb : Slot β z r N b) (hb₁ : Slot β z r N b₁)
    (ha : Slot β z r A a) (d : Delta z b b₁ a) :
    At β z r (A / N) (fun y => post L h b b y - post L h b₁ b₁ y) := by
  have x := hb.jet.post_left hb₁.jet m d b
  have y := (hb.jet.step hb₁.jet m.ne d).post_right h L b₁
  refine (((ha.jet.post_cost hb m).mono ?_).add
    ((hb₁.jet.post_cost ha m).mono ?_)).congr ?_
  · ugrow []
  · ugrow []
  unfold Delta at x y
  filter_upwards [x, y] with i x y
  filter_upwards [x, y] with u x y
  rw [← x, ← y, sub_add_sub_cancel]

theorem kick_step (hb : At β z r 1 b) (hb₁ : At β z r 1 b₁)
    (ha : At β z r A a) (d : Delta z b b₁ a) :
    At β z r (A / N) (fun y => kick h b y * b y - kick h b₁ y * b₁ y) := by
  have x := (hb.step hb₁ m.ne d).kick h
  refine ((((ha.kick_cost m).mat hb).mono ?_).add
    (((hb₁.kick_cost m).mat ha).mono ?_)).congr ?_
  · ugrow []
  · ugrow []
  unfold Delta at d x
  filter_upwards [x, d] with i x d
  filter_upwards [x, d] with u x d
  rw [← x, ← d, Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel]

theorem drive_diff (hp : At β z 1 N p)
    (hb : At β z r 1 b) (hb₁ : At β z r 1 b₁)
    (ha : Slot β z r A a) (d : Delta z b b₁ a) :
    At β z r (A / N) (fun y => drive L h p b y - drive L h p b₁ y) := by
  have d' : Delta z (gen p b) (gen p b₁) a := by
    simpa only [gen, Delta, add_sub_add_left_eq_sub] using d
  apply ((m.post_step (m.gen_slot hp hb) (m.gen_slot hp hb₁) ha d').add
    (m.kick_step hb hb₁ ha.jet d)).eq
  exact .of_forall (funext fun _ => add_sub_add_comm ..)

theorem drive_error (hp : At β z 1 (l * N) p)
    (hb : At β z r 1 b) (hbs : Slot β z r A b)
    (hl : l ≲[β] 1) (hl' : l ≲[β] A) :
    At β z r (A / N) (fun y => drive L h p b y - correction h p y • 1) := by
  have diff := m.drive_diff (hp.mono (by ugrow [hl])) hb .zero hbs
    (.of_forall (.of_forall fun _ => sub_zero _))
  have err := (hp.correction_error (J := J) m.one).rate oneNZ m.slow
  apply (diff.add (err.mono (by ugrow [hl, hl']))).eq
  refine .of_forall ?_
  intro
  have e : drive L h p (fun _ => (0 : Matrix J J ℂ)) =
      post L h (imaginary J p) (imaginary J p) := by
    unfold drive gen
    simp only [add_zero, Matrix.mul_zero]
  rw [e]
  exact funext fun _ => (sub_add_sub_cancel ..).symm

variable {f f' a : Hy (MS J I)}

theorem reply_cost (hp : At β z 1 N p)
    (hb : At β z r 1 b) (hf : At β z r A f) :
    At β z r (A / N) (reply L h p b f) :=
  ((hf.post_cost (m.gen_slot hp hb) m).mono (by ugrow [])).add
    (((hf.kick_cost m).mat hb).mono (by ugrow []))

theorem reply_diff (hp : At β z 1 N p)
    (hb : At β z r 1 b) (hf : At β z r 1 f) (hf' : At β z r 1 f')
    (ha : At β z r A a) (d : Delta z f f' a) :
    At β z r (A / N) (fun y => reply L h p b f y - reply L h p b f' y) := by
  have x := hf.post_left hf' m d (gen p b)
  have y := (hf.step hf' m.ne d).kick h
  unfold Delta at x y
  apply (m.reply_cost hp hb ha).congr
  filter_upwards [x, y] with i x y
  filter_upwards [x, y] with u x y
  rw [reply, reply, reply, ← x, ← y, Matrix.sub_mul, add_sub_add_comm]

end Local

/-! ## Scales and data -/

structure Scales (β : Budget) (r : Hy ℝ) (m : Hy (X → ℝ)) (L : ℕ) : Prop where
  slow : 1 ≲[β] r
  fast : r ≲[β] N
  low (x : Hy X) : 1 ≲[β] m x
  high (x : Hy X) : m x ≲[β] r
  depth : 2 ≤ L

variable {m : Hy (X → ℝ)}

namespace Scales

variable (c : Scales β r m L)
include c

theorem near (hh : Height β h) (z : Hy Z) : Local β z r L h :=
  ⟨c.slow, c.fast, c.depth, hh.base z⟩

theorem unit : 1 ≲[β] N := c.slow.trans c.fast
theorem ne : Ev (r ≠ 0) := c.slow.nz oneNZ
theorem gain : r / N ≲[β] 1 := by ugrow [c.fast]
theorem radius (x : Hy X) : m x / N ≲[β] 1 := by ugrow [c.high x, c.fast]

end Scales

/-- For the initial horizontal evolution we need symbolic data
only at `u=0`. `b₀` is the order-zero remainder of its generator. -/
structure Initial (β : Budget) (r : Hy ℝ) (m : Hy (X → ℝ))
    (p₀ : Hy (Z → ℝ)) (b₀ : Hy (MS J J)) : Prop where
  per : Ev (Per b₀)
  jet {z : Hy Z} {l : Hy ℝ} :
    Ev (z.u = 0) → Focus β z.ξ l → At β z r l b₀
  time {z : Hy Z} {l : Hy ℝ} :
    Ev (z.u = 0) → Focus β z.ξ l → At β z r (l * m z.x) (ds b₀)
  space {z : Hy Z} {l : Hy ℝ} :
    Ev (z.u = 0) → Focus β z.ξ l → ∀ i, At β z r (l * m z.x) (dx i b₀)
  balanced {z : Hy Z} {l : Hy ℝ} :
    Ev (z.u = 0) → Focus β z.ξ l →
    At β z r (l * (m z.x / N)) (balance b₀ (div p₀))

/-- Quality conditions for the deformed generator, even before the
last iterate. These will be used at the operator level. -/
structure Tuned (β : Budget) (r : Hy ℝ) (m : Hy (X → ℝ))
    (h : Hy (X → ℝ)) (p₀ p : Hy (Z → ℝ)) (b : Hy (MS J J)) : Prop where
  band : BandJet β r (fun _ => 1) b
  slot {z : Hy Z} {l : Hy ℝ} :
    Ev (Time z) → Focus β z.ξ l → Slot β z r (l * m z.x) b
  balanced {z : Hy Z} {l : Hy ℝ} :
    Ev (Time z) → Focus β z.ξ l →
    At β z r (l * (m z.x / N)) (balance b (tuning h p₀ p))

theorem Tuned.add (c : Scales β r m L) (t : Tuned β r m h p₀ p b)
    (ha : BandJet β r (fun x => m x / N) (fun y => b₁ y - b y)) :
    Tuned β r m h p₀ p b₁ := by
  constructor
  · simpa only [sub_add_cancel] using (ha.mono (m' := fun _ => 1) c.radius).add t.band
  · intro z l hz hl
    simpa only [sub_add_cancel] using (((ha.jet hz hl).slot c.slow).mono
      (by ugrow [c.fast])).add (t.slot hz hl) c.ne
  · intro z l hz hl
    have d := ha.jet hz hl
    refine ((d.add d.conjTranspose).add (t.balanced hz hl)).eq (.of_forall ?_)
    intro
    funext y
    rw [balance, balance, Matrix.conjTranspose_sub]
    abel

namespace Initial

variable (c : Scales β r m L) (s : Shear β h p₀ p) (i : Initial β r m p₀ b₀)
include c s i

theorem tuned : Tuned β r m h p₀ p (first h p₀ p b₀) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · filter_upwards [s.per, s.per₀, s.high.per, i.per] with j hp hp₀ hh hb
    exact hb.first_per hp hp₀ hh
  · intro z l hz hl
    simp only [mul_one]
    exact (s.carry_cost hz c.slow
      (i.jet (.of_forall back_u) (s.focus_back hz hl))).add
        (((s.patch_cost hz hl).rate oneNZ c.slow).eye_cost)
  · intro z l hz hl
    have fy := s.focus_back hz hl
    have hy : Ev ((back h p z).u = 0) := .of_forall back_u
    refine Slot.add ?_ (((s.patch_cost hz hl).eye_cost.slow_slot c.slow).mono
      (by ugrow [c.low z.x])) c.ne
    have sl : l ≲[β] l * m z.x := by ugrow [c.low z.x]
    refine ⟨(s.carry_cost hz c.slow (i.jet hy fy)).mono sl, ?_⟩
    intro j
    refine s.carry_dx hz c.slow j ((i.jet hy fy).mono sl) ?_ ?_
    · simpa only [back_x] using i.time hy fy
    · simpa only [back_x] using i.space hy fy j
  · intro z l hz hl
    simp only [balance_first]
    simpa only [back_x] using s.carry_cost hz c.slow
      (i.balanced (.of_forall back_u) (s.focus_back hz hl))

theorem first_error :
    BandJet β r (fun x => m x / N)
      (fun y => drive L h p (first h p₀ p b₀) y -
        hor .density h p (first h p₀ p b₀) y) := by
  have t := i.tuned c s
  constructor
  · filter_upwards [t.band.per, s.per, s.high.per] with j hb hp hh
    exact (hp.drive_per hb hh L).sub (hb.hor_per .density hp hh)
  intro z l hz hl
  have initdiff : Ev (∀ y : Z, y.u = 0 → DifferentiableAt ℝ b₀ y) :=
    ev_forall.mpr fun y => ev_imp.mpr fun hy => (i.jet hy .one).diff c.ne
  have e := (c.near s.high z).drive_error (s.jet hz hl) (t.band.atPoint hz)
    (t.slot hz hl) hl.le (by ugrow [c.low z.x])
  refine (e.mono (by ugrow [])).congr ?_
  filter_upwards [s.bend, initdiff, hz] with j hb hd hz
  filter_upwards [hz.mem] with y hy
  rw [(hb.good hy).first_source (hd _ back_u)]

end Initial

omit [DecidableEq J] in
theorem BandJet.offset {f g : Hy (MS J I)}
    {w : Hy (X → ℝ)}
    (hf : BandJet β r (fun _ => 1) f)
    (hg : BandJet β r w (fun y => g y - f y))
    (hw : ∀ x : Hy X, w x ≲[β] 1) :
    BandJet β r (fun _ => 1) g := by
  simpa only [sub_add_cancel] using
    (hg.mono (m' := fun _ => 1) hw).add hf

namespace Shear

variable (c : Scales β r m L) (s : Shear β h p₀ p)
include c s

theorem drive_lip {ρ : Hy ℝ} (hρ : ρ ≲[β] 1)
    (hf : BandJet β r (fun _ => 1) b)
    (ha : BandJet β r (fun x => ρ * (m x / N)) a) :
    BandJet β r (fun x => ρ * (r / N) * (m x / N))
      (fun y => drive L h p (fun z => b z + a z) y - drive L h p b y) := by
  have g := hf.add (ha.mono fun x => by ugrow [hρ, c.radius x])
  constructor
  · filter_upwards [g.per, hf.per, s.per, s.high.per] with j hg hf hp hh
    exact (hp.drive_per hg hh L).sub (hp.drive_per hf hh L)
  intro z l hz hl
  refine ((c.near s.high z).drive_diff (s.cost hz)
    (g.atPoint hz) (hf.atPoint hz) ((ha.jet hz hl).slot c.slow)
    (.of_forall (.of_forall fun _ => add_sub_cancel_left ..))).mono ?_
  ugrow []

end Shear

theorem Shear.gen_band (s : Shear β h p₀ p) (hr : 1 ≲[β] r) (hN : 1 ≲[β] N)
    (hb : BandJet β r (fun _ => 1) b) :
    BandJet β r (fun _ => N) (gen p b) := by
  constructor
  · filter_upwards [s.per, hb.per] with j hp hb
    exact hp.gen_per hb
  intro z l hz hl
  exact ((s.jet hz hl).skew.rate oneNZ hr).add
    ((hb.jet hz hl).mono (by ugrow [hN]))

/-- Construct the deformed generator from horizontal data. The
depth `L` is the symbolic expansion depth; `d` is an independent
number of improvements. -/
theorem Shear.deform_gen (c : Scales β r m L) (s : Shear β h p₀ p)
    (i : Initial β r m p₀ b₀) (d : ℕ) :
    ∃ b : Hy (MS J J),
      Tuned β r m h p₀ p b ∧
      Ev (∀ z : Z, z.u = 0 → b z = b₀ z) ∧
      BandJet β r (fun _ => (r / N) ^ d) (flaw L h (gen p b) (gen p b)) := by
  have per : Ev (∀ f : MS J J, Per f → Per (drive L h p f)) := by
    filter_upwards [s.per, s.high.per] with j hp hh
    exact fun _ hf => hp.drive_per hf hh L
  have start := i.tuned c s
  obtain ⟨b, eqn, small, err⟩ := s.improve c.slow .density _ per start.band
    (i.first_error c s) c.gain (fun _ _ _ hρ hg ha => s.drive_lip c hρ
      (start.band.offset hg c.radius) ha) d
  have t := start.add c small
  refine ⟨b, t, ?_, ?_⟩
  · filter_upwards [eqn, s.bend] with j he hb
    exact fun z hz => (he _ hz).trans (hb.first_start _ z hz)
  refine (err.mono (fun x => by ugrow [c.radius x])).congr ?_ ?_
  · filter_upwards [(s.gen_band c.slow c.unit t.band).per, s.high.per] with j hf hh
    exact hf.flaw_per hf hh L
  · filter_upwards [s.bend, t.band.diff c.ne] with j hb hd
    exact fun z hz => (hb.good hz).flaw_drive (hd z hz) L

/-! ## Synthesis -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (Z → E)}

/-- Like `BandJet`, on horizontal slices. -/
structure Before (β : Budget) (r A : Hy ℝ) (f : Hy (Z → E)) : Prop where
  per : Ev (Per f)
  jet {z : Hy Z} {l : Hy ℝ} :
    Ev (z.u = 0) → Focus β z.ξ l → At β z r (l * A) f

theorem Before.back_band (s : Shear β h p₀ p) (hf : Before β r A f)
    (hr : 1 ≲[β] r) :
    BandJet β r (fun _ => A) (fun y => f (back h p y)) := by
  constructor
  · filter_upwards [hf.per, s.per, s.high.per] with i hf hp hh
    exact hf.behind hp hh
  · intro z l hz hl
    exact s.behind hz hr (hf.jet (.of_forall back_u) (s.focus_back hz hl))

end

namespace Shear
variable (c : Scales β r m L) (s : Shear β h p₀ p)
variable (hb : BandJet β r (fun _ => 1) b)
include c s hb

variable {f₀ f a : Hy (MS J I)}

theorem reply_lip {ρ : Hy ℝ} (hρ : ρ ≲[β] 1)
    (hf : BandJet β r (fun _ => 1) f)
    (ha : BandJet β r (fun _ => ρ * N⁻¹) a) :
    BandJet β r (fun _ => ρ * (r / N) * N⁻¹)
      (fun y => reply L h p b (fun z => f z + a z) y - reply L h p b f y) := by
  have g := hf.add (ha.mono fun _ => by ugrow [hρ, c.unit])
  constructor
  · filter_upwards [g.per, hf.per, hb.per, s.per, s.high.per] with i hg hf hb hp hh
    exact (hp.reply_per hb hg hh L).sub (hp.reply_per hb hf hh L)
  intro z l hz hl
  refine ((c.near s.high z).reply_diff (s.cost hz) (hb.atPoint hz)
    (g.atPoint hz) (hf.atPoint hz) (ha.jet hz hl)
    (.of_forall (.of_forall fun _ => add_sub_cancel_left ..))).mono ?_
  ugrow [c.slow]

theorem reply_band (hf : BandJet β r (fun _ => 1) f) :
    BandJet β r (fun _ => N⁻¹) (reply L h p b f) := by
  constructor
  · filter_upwards [hf.per, hb.per, s.per, s.high.per] with i hf hb hp hh
    exact hp.reply_per hb hf hh L
  · intro z l hz hl
    exact ((c.near s.high z).reply_cost (s.cost hz) (hb.atPoint hz)
      (hf.jet hz hl)).mono (by ugrow [])

/-- Deform the synthesis symbol. Its approximation is simply the old
symbol expressed on the graph, at the corresponding phase point. -/
theorem deform_syn (hf₀ : Before β r 1 f₀) (d : ℕ) :
    ∃ f : Hy (MS J I),
      BandJet β r (fun _ => 1) f ∧
      Ev (∀ z : Z, z.u = 0 → f z = f₀ z) ∧
      BandJet β r (fun _ => N⁻¹) (fun y => f y - f₀ (back h p y)) ∧
      BandJet β r (fun _ => (r / N) ^ d) (flaw L h (gen p b) f) := by
  let q : Hy (MS J I) := fun y => f₀ (back h p y)
  have start : BandJet β r (fun _ => 1) q := hf₀.back_band s c.slow
  have per : Ev (∀ f : MS J I, Per f → Per (reply L h p b f)) := by
    filter_upwards [hb.per, s.per, s.high.per] with i hb hp hh
    exact fun _ hf => hp.reply_per hb hf hh L
  have er : BandJet β r (fun _ => N⁻¹)
      (fun y => reply L h p b q y - hor .plain h p q y) := by
    refine (s.reply_band c hb start).congr ?_ ?_
    · filter_upwards [per, start.per, s.per, s.high.per] with i hre hq hp hh
      exact (hre _ hq).sub (hq.hor_per .plain hp hh)
    · have hd : Ev (∀ z : Z, z.u = 0 → DifferentiableAt ℝ f₀ z) :=
        ev_forall.mpr fun _ => ev_imp.mpr fun hz => (hf₀.jet hz .one).diff c.ne
      filter_upwards [s.bend, hd] with i hb hd
      unfold q
      intro z hz
      rw [hor, (hb.good hz).flow_carry (hd _ back_u), sub_zero]
  have radius : N⁻¹ ≲[β] 1 := by ugrow [c.unit]
  obtain ⟨f, eqn, small, err⟩ := s.improve c.slow .plain _ per start er c.gain
    (fun _ _ _ hρ hg ha => s.reply_lip c hb hρ
      (start.offset hg (fun _ => radius)) ha) d
  have t := start.offset small (fun _ => radius)
  refine ⟨f, t, ?_, small, ?_⟩
  · filter_upwards [eqn] with i he
    exact fun z hz => (he z hz).trans (congrArg f₀ (back_start _ _ hz))
  refine (err.mono (fun _ => by ugrow [radius])).congr ?_ ?_
  · filter_upwards [(s.gen_band c.slow c.unit hb).per, t.per, s.high.per] with i hg hf hh
    exact hg.flaw_per hf hh L
  · filter_upwards [s.bend, t.diff c.ne] with i hb hd
    exact fun z hz => flaw_reply (hb.good hz).hd (hd z hz) _ _ _

end Shear

/-! ## The covariance source

Suppose columns evolve by a generator `i p + b` (here in the `u`
variable). To propagate scalar covariance with symbol `q`, the
operator expression to be calculated is

  op(i p + b) op(q) + op(q) op(i p + b)*.

This also includes the operator energy calculation (`q = 1`).
We use the calculus with the two parts expanded separately. The
covariance transport equation is the requirement for matching
through order zero; then, provided the correct tuning (balance)
is maintained, through errors with symbol bound `m/N`.
-/

def covTerms (L : ℕ) (p : Z → ℝ) (b : MS J J) (q : Z → ℝ) : MS J J :=
  fun z => (tail 0 L 0 (imaginary J p) (eye J q) z +
      tail 1 L 0 (eye J q) (fun y => (imaginary J p y)ᴴ) z) +
    (tail 0 L 0 b (eye J q) z + tail 1 L 0 (eye J q) (fun y => (b y)ᴴ) z)

def source (p g q : Z → ℝ) (z : Z) : ℝ :=
  poisson p q z + g z * q z

section
omit [Freq]
variable {p q : Z → ℝ} {z : Z}

omit [Fintype J] in
theorem imaginary_adjoint (p : Z → ℝ) (z : Z) :
    (imaginary J p z)ᴴ = p z • ((-Complex.I) • 1) := by
  simp [imaginary]

theorem cov_zero_high (p q : Z → ℝ) (z : Z) :
    imaginary J p z * eye J q z + eye J q z * (imaginary J p z)ᴴ = 0 := by
  rw [eye, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    imaginary_adjoint, neg_smul, smul_neg, smul_neg]
  exact add_neg_cancel _

theorem cov_one (hp : ContDiffAt ℝ 2 p z) (hq : DifferentiableAt ℝ q z) :
    term 0 1 (imaginary J p) (eye J q) z +
      term 1 1 (eye J q) (fun y => (imaginary J p y)ᴴ) z =
      (poisson p q z - q z * div p z) • 1 := by
  simp only [term_one, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
    zero_smul, add_zero, imaginary_adjoint]
  rw [← Finset.sum_add_distrib, poisson, div, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold imaginary eye dk dx
  rw [horiz_out (hp.differentiableAt (by decide)), horiz_out hq, horiz_out hq,
    horiz_out (hp.differentiableAt (by decide)), horiz_two_out hp]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_comm (_ : ℂ) (_ : ℝ)]
  simp only [← mul_smul, mul_neg, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
    neg_one_smul, smul_neg]
  module

omit [DecidableEq J] in
private theorem peel (L j : ℕ) (hj : j ≤ L) (f₁ g₁ f₂ g₂ : MS J J) (z : Z) :
    tail 0 L j f₁ g₁ z + tail 1 L j f₂ g₂ z =
    (term 0 j f₁ g₁ z + term 1 j f₂ g₂ z) +
    (tail 0 L (j + 1) f₁ g₁ z + tail 1 L (j + 1) f₂ g₂ z) := by
  rw [tail_eq _ _ _ hj, tail_eq 1 _ _ hj, add_add_add_comm]

theorem cov_difference (hp : ContDiffAt ℝ 2 p z) (hq : DifferentiableAt ℝ q z)
    (b : MS J J) (g : Z → ℝ) (hL : 1 ≤ L) :
    covTerms L p b q z - source p g q z • 1 =
      (tail 0 L 2 (imaginary J p) (eye J q) z +
        tail 1 L 2 (eye J q) (fun y => (imaginary J p y)ᴴ) z) +
      (tail 0 L 1 b (eye J q) z + tail 1 L 1 (eye J q) (fun y => (b y)ᴴ) z) +
      q z • balance b (fun y => div p y + g y) z := by
  rw [covTerms, peel _ _ (Nat.zero_le L), term_zero, term_zero, cov_zero_high,
    zero_add, peel _ _ hL, cov_one hp hq, peel _ _ (Nat.zero_le L), term_zero, term_zero]
  dsimp only [Nat.reduceAdd]
  rw [show eye J q z = q z • 1 from rfl, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, balance, source, smul_sub, smul_add,
    ← mul_smul, mul_add, sub_smul, add_smul, add_smul, mul_comm (g z)]
  abel

end

omit [DecidableEq J] in
theorem Slot.conjTranspose {f : Hy (MS J I)} (hf : Slot β z r A f) (hr : Ev (r ≠ 0)) :
    Slot β z r A (fun y => (f y)ᴴ) := by
  refine ⟨hf.jet.conjTranspose, ?_⟩
  intro i
  apply (hf.x i).conjTranspose.congr
  filter_upwards [hf.jet.diff_near hr] with _ hh
  filter_upwards [hh] with y hy
  let T : Matrix I J ℂ →L[ℝ] Matrix J I ℂ := At.starT
  change dx i (fun y => T (f y)) y = T (dx i f y)
  have dt : DifferentiableAt ℝ (fun y => T (f y)) y :=
    T.differentiableAt.comp y hy
  rw [dx_eq hy, dx_eq dt, joint_comp hy T.differentiableAt, T.fderiv]

/-- Symbol profile for covariance evolution. -/
structure Tempo (β : Budget) (r : Hy ℝ) (m : Hy (X → ℝ))
    (p : Hy (Z → ℝ)) (b : Hy (MS J J)) (g : Hy (Z → ℝ)) : Prop where
  phase : BandJet β 1 (fun _ => N) p
  bulk : BandJet β r (fun _ => 1) b
  drift : BandJet β 1 (fun _ => 1) g
  slot {z : Hy Z} {l : Hy ℝ} :
    Ev (Time z) → Focus β z.ξ l → Slot β z r (l * m z.x) b
  balanced {z : Hy Z} {l : Hy ℝ} :
    Ev (Time z) → Focus β z.ξ l →
    At β z r (l * (m z.x / N)) (balance b (fun y => div p y + g y))

theorem Tempo.cov_cost {g q : Hy (Z → ℝ)}
    (c : Scales β r m L) (t : Tempo β r m p b g)
    (hz : Ev (Time z)) (hl : Focus β z.ξ l)
    (hq : At β z 1 1 q) :
    At β z r (l * (m z.x / N))
      (fun y => covTerms L p b q y - source p g q y • 1) := by
  have hp := t.phase.jet hz hl
  have ip := hp.skew (J := J)
  have w := hq.eye_cost (J := J)
  have j := t.slot hz hl
  have j' := j.conjTranspose c.ne
  have l₁ := ip.tail_le w oneNZ (.refl _) c.unit 0 L 2
  have r₁ := w.tail_le ip.conjTranspose oneNZ (.refl _) c.unit 1 L 2
  have l₂ := j.jet.tail_le w oneNZ c.slow c.unit 0 L 1
  have r₂ := (w.rate oneNZ c.slow).tail_dx j'.jet j'.x c.ne c.fast 1 L
  have low := c.low z.x
  refine At.congr (.add (.add (.add ((l₁.rate oneNZ c.slow).mono (by ugrow [low]))
      ((r₁.rate oneNZ c.slow).mono (by ugrow [low])))
      (.add (l₂.mono (by ugrow [])) (r₂.mono (by ugrow []))))
      (((hq.rate oneNZ c.slow).smul (t.balanced hz hl)).mono (by ugrow []))) ?_
  filter_upwards [hp.cd oneNZ 2, hq.diff_near oneNZ] with i hp hq
  filter_upwards [hp.eventually (by decide), hq] with y hp hq
  exact cov_difference hp hq _ _ (Nat.le_trans (by decide) c.depth)

section
omit [Freq]

theorem Per.covTerms_per {p q : Z → ℝ} {b : MS J J}
    (hp : Per p) (hb : Per b) (hq : Per q) (L : ℕ) : Per (covTerms L p b q) :=
  ((hp.skew.tail hq.eye _ _ _).add
      (hq.eye.tail (hp.skew.map Matrix.conjTranspose) _ _ _)).add
    ((hb.tail hq.eye _ _ _).add
      (hq.eye.tail (hb.map Matrix.conjTranspose) _ _ _))

theorem Per.source_per {p g q : Z → ℝ}
    (hp : Per p) (hg : Per g) (hq : Per q) : Per (source p g q) :=
  (Per.sum (fun _ _ => ((hp.horiz _).mul (hq.horiz _)).sub
    ((hp.horiz _).mul (hq.horiz _)))).add (hg.mul hq)

theorem source_one (p g : Z → ℝ) (z : Z) :
    source p g (fun _ => 1) z = g z := by
  unfold source poisson dk dx horiz slice
  simp

end

/-! ## The angled tempo -/

def bias (h : X → ℝ) (p₀ p : Z → ℝ) (z : Z) : ℝ :=
  space h z * twist h p₀ p z - normal h p z

section
omit [Freq]
variable {p₀ p : Z → ℝ} {h : X → ℝ} {z : Z}

theorem BendAt.angled_target (q : BendAt h p₀ p z) :
    div (angled h p) z + bias h p₀ p z = space h z * tuning h p₀ p z := by
  rw [q.div_angled, bias, tuning]
  ring

/-- Multiplication by the height. -/
def tip (h : X → ℝ) (f : MS J I) : MS J I := fun z => space h z • f z

omit [Fintype J]
theorem BendAt.balance_angle (q : BendAt h p₀ p z) (b : MS J J) :
    balance (tip h b) (fun y => div (angled h p) y + bias h p₀ p y) z =
      space h z • balance b (tuning h p₀ p) z := by
  rw [balance, balance, q.angled_target, tip, Matrix.conjTranspose_smul, star_trivial,
    smul_sub, smul_add, mul_smul]

theorem tip_gen (h : X → ℝ) (p : Z → ℝ) (b : MS J J) :
    tip h (gen p b) = gen (angled h p) (tip h b) := by
  funext z
  simp only [tip, gen, angled, imaginary, smul_add, mul_smul]

theorem BendAt.source_eq (q : BendAt h p₀ p z) {q₀ : Z → ℝ}
    (hq : DifferentiableAt ℝ q₀ (back h p z)) (he : along (ray p₀) q₀ (back h p z) = 0) :
    du (carry h p₀ p q₀) z =
      source (angled h p) (bias h p₀ p) (carry h p₀ p q₀) z :=
  q.density hq he

end

omit [DecidableEq J] in
theorem BandJet.tip_band {f : Hy (MS J I)}
    (hf : BandJet β r m f) (hr : 1 ≲[β] r) (hh : Height β h) :
    BandJet β r m (tip h f) := by
  constructor
  · filter_upwards [hf.per, hh.per] with i hf hh
    exact hh.smul hf
  · intro z l hz hl
    exact (((hh.base z).rate oneNZ hr).smul (hf.jet hz hl)).mono (by ugrow [])

omit [DecidableEq J] in
theorem Slot.tip_slot {f : Hy (MS J I)}
    (hf : Slot β z r A f) (hr : 1 ≲[β] r) (hh : Height β h) :
    Slot β z r A (tip h f) := by
  have h := (hh.base z).rate oneNZ hr
  constructor
  · exact (h.smul hf.jet).mono (by ugrow [])
  · intro i
    exact (h.x_smul hf.jet (hr.nz oneNZ) ((hh.component z i).rate oneNZ hr)
      (hf.x i)).mono (by ugrow [])

theorem Shear.bias_band (s : Shear β h p₀ p) :
    BandJet β 1 (fun _ => 1) (bias h p₀ p) := by
  constructor
  · filter_upwards [s.per, s.per₀, s.high.per] with i hp hp₀ hh
    exact (hh.mul (hp.twist_per hp₀ hh)).sub (hp.normal_per hh)
  · intro z l hz hl
    simp only [mul_one]
    exact (((s.high.base z).mul (s.twist_cost hz hl)).mono (by ugrow [])).sub
      (s.k_cost hz hl)

/-- Because the deformation equation moves `s` with coefficient
`-h`, for the `u`-evolution we use generator `h F`. The corresponding
covariance equation is precisely the one solved by `carry`. -/
theorem Tuned.angled_tempo (t : Tuned β r m h p₀ p b)
    (s : Shear β h p₀ p) (hr : 1 ≲[β] r) :
    Tempo β r m (angled h p) (tip h b) (bias h p₀ p) := by
  refine ⟨⟨?_, ?_⟩, t.band.tip_band hr s.high, s.bias_band,
    fun hz hl => (t.slot hz hl).tip_slot hr s.high, ?_⟩
  · filter_upwards [s.per, s.high.per] with i hp hh
    exact hh.mul hp
  · intro z l hz hl
    exact ((s.high.base z).mul (s.jet hz hl)).mono (by ugrow [])
  · intro z l hz hl
    refine ((((s.high.base z).rate oneNZ hr).smul (t.balanced hz hl)).mono
      (by ugrow [])).congr ?_
    filter_upwards [s.good hz] with i g
    filter_upwards [g.eventually] with y hy
    exact hy.balance_angle _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Temporal
