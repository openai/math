module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Gate.Product
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Arithmetic.Statement


open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
open scoped FastVector

namespace VorticityPreparation.LocalizedVorticity.Arithmetic.Arrow
open Gate Lens Set
open scoped Gate.Pay

/-!
## Edge transfers for arithmetic

This interface gives the smooth computation **with cuts** for the
copy, addition, multiplication and restoration instructions, including
routing from input to output lane layouts. It includes the passive
coloring guarantee (see `Cable.Works`), for instance to observe a product
with a dark receiver. We may use unequal weights for addition; the two
terms go to the same lane but are tracked individually.

As throughout the cable layer there is one score for all admitted
inputs and weights.
-/

@[expose] public section

def Grid (p : Cell) : Prop := ∃ n : ℕ, p.P = n

abbrev cap (p : Cell) := p.E ^ (1e-20 : ℝ)

variable {α : Type}

/-- In multiplication the second item is the source with actual unit
weight. For restoration, actual weights are the prescribed levels
times the unit and ink bounds are in the same scaled units. -/
def current (p : Cell) (g : Op) : Wire (α × g.Input) → Prop :=
  match g with
  | .copy .. | .sum .. => fun _ => True
  | .product .. => fun x => ∀ a, x.c (a, Fin.succ 0) = p.unit
  | .restore _ κ => fun x =>
    (∀ a i, x.c (a, i) = ↑(κ i * p.unit : ℝ)) ∧
    ∀ b a i, ‖x.ink b (a, i)‖ ≤ cap p * (κ i * p.unit)

def spec (p : Cell) (g : Op) (k : Register) :
    WireSpec (α × g.Input) (α × g.Edge) where
  pre x := x.Valid p (p.N ^ (0.4 : ℝ)) (cap p) ∧ current p g x
  post x y :=
    Effect p k y
      (fun b i => x.ink b (i.1, g.src i.2))
      (fun i => g.sends (fun j => x.read k (i.1, j)) i.2)
      (p.E ^ (-0.015 : ℝ))

structure Library (p : Cell) (r : Rig) (R : ℝ) (k : Register) : Prop where
  good : k.Good p.N
  seats {α : Type} [Fintype α] {c : α → R3} {n : ℕ} {u : Fin n → R3} :
    p.lean = false → Grid p → Sites p.P p.h (p.E ^ 23) (R / 2) c → Lanes p.P u →
    Seated p R (place p.h c u)
  build {α : Type} [Fintype α] {c : α → R3} {g : Op}
      {u : g.Input → R3} {v : g.Output → R3} (A : ℝ) {a b : ℝ} :
    p.lean = false → Grid p → Sites p.P p.h (p.E ^ 23) (R / 2) c →
    Lanes p.P u → Lanes p.P v →
    A ∈ Icc 1 (Real.log p.V) → g.fits (cap p) (p.V ^ (-A)) →
    b - a ∈ Icc ((p.N * r.speed) ^ (-900 : ℝ)) 1 →
    Executable p r.pay r.work a b p.gateBudget
      (p.port ∘ place p.h c u) (p.port ∘ place p.h c (v ∘ g.dst))
      (spec p g k)

end

/-!
## Restoration

We apply `z ↦ (3 z - z³)/2`, the restoring cubic of Paper I
("Restoration of stored bits"). Short program using copies,
products and an addition. Faint wires are fine through all of this:
we only need to be able to raise each wire within the level range
to give a unit source.

Each gate is accurate on actual inputs; across this program we
propagate errors through short products.
-/

namespace Cubic

variable {α L : Type} {n : ℕ}
variable {p : Cell} {r : Rig} {R : ℝ} {k : WashKit}

def cubic (z : ℂ) := (3 * z - z ^ 3) / 2

structure Input (p : Cell) (F : α → ℝ) (x : Wire α) : Prop where
  valid : Valid p (cap p) x
  raised (b i) : ‖F i * x.ink b i‖ ≤ cap p * p.unit
  current (i) : F i * x.c i = p.unit

def spec (p : Cell) (k : WashKit) (F : α → ℝ) : WireSpec α α where
  pre := Input p F
  post x y := Effect p k.toRegister y x.ink (cubic ∘ x.read k.toRegister)
    (p.E ^ (-0.015 : ℝ))

/-!
### Invariant

Goal signal `z` in each column, except a power in the first column.
Just budget a factor `E ^ 0.001` in readout error at each step.
`j` counts copies and products so far.
-/

def err (p : Cell) (j : ℕ) := p.E ^ (-0.026 : ℝ) * (p.E ^ (0.001 : ℝ)) ^ j

/-- Row of copies of `z`, with a power in first column. -/
def row (z : α → ℂ) (d : ℕ) (i : α × Fin (n + 1)) :=
  ((z i.1 ^ d) +:: fun _ => z i.1) i.2

theorem row_one (z : α → ℂ) (i : α × Fin (n + 1)) : row z 1 i = z i.1 := by
  obtain ⟨a, i⟩ := i
  cases i using Fin.cases
  · exact pow_one _
  · rfl

structure State (p : Cell) (k : WashKit) (x : Wire α) (j d : ℕ)
    (y : Wire (α × Fin (n + 1))) : Prop where
  valid : Valid p (Product.cap p) y
  ink b i : y.ink b i = x.ink b i.1
  close i : ‖y.read k.toRegister i - row (x.read k.toRegister) d i‖ ≤ err p j

variable [Cash p] {F : α → ℝ} {x : Wire α} {j : ℕ}

theorem error (hj : j ≤ 5) :
    p.E ^ (-0.026 : ℝ) ≤ err p j ∧ err p j ≤ p.E ^ (-0.02 : ℝ) := by
  have one : 1 ≤ p.E ^ (0.001 : ℝ) := by pay
  unfold err
  constructor
  · pay [one_le_pow₀ (n := j) one]
  · pay [one_le_pow₀ (n := j) one, pow_le_pow_right₀ one hj]

variable (hr : k.toRegister.Good p.N) (hx : Input p F x)

include hx in
theorem start : State p k x 0 1 (x.rename Prod.fst : Wire (α × Fin 1)) where
  valid := (hx.valid.rename _).mono (by pay) le_rfl (by pay)
  ink _ _ := rfl
  close i := by
    rw [row_one]
    change ‖x.read k.toRegister i.1 - _‖ ≤ _
    rw [sub_self, norm_zero, err]
    pay

include hr hx

theorem small {d : ℕ} (hd : d ≤ 3) (a : α) :
    ‖x.read k.toRegister a ^ d‖ ≤ p.E ^ (1e-15 : ℝ) := by
  have hm : 1 ≤ p.E ^ (1e-17 : ℝ) := by pay
  rw [norm_pow]
  exact le_trans (pow_le_pow_left₀ (by positivity) (hx.valid.bound hr a) d) <|
    le_trans (pow_le_pow_left₀ (by pay) (by pay) d)
      ((pow_le_pow_right₀ hm hd).trans (by pay))

/-- Consume an effect to advance the invariant. -/
theorem advance (hj : j < 5) {d : ℕ} (hd : d ≤ 3)
    {y : Wire (α × Fin (n + 1))} {wt z}
    (hy : Effect p k.toRegister y wt z (p.E ^ (-0.026 : ℝ)))
    (ink : ∀ b i, wt b i = x.ink b i.1)
    (hz : ∀ i, ‖z i - row (x.read k.toRegister) d i‖ ≤ err p j * p.E ^ (0.0005 : ℝ)) :
    State p k x (j + 1) d y := by
  obtain ⟨lo, hi⟩ := error (p := p) hj.le
  refine ⟨hy.valid hr (by pay) ?_ ?_, fun b i => (hy.ink b i).trans (ink b i), ?_⟩
  · have hs (i : α × Fin (n + 1)) : ‖row (x.read k.toRegister) d i‖ ≤ p.E ^ (1e-15 : ℝ) := by
      obtain ⟨a, i⟩ := i
      cases i using Fin.cases
      · exact small hr hx hd a
      · exact (hx.valid.bound hr a).trans (by pay)
    intro i
    pay [norm_le_norm_sub_add (z i) (row (x.read k.toRegister) d i), hz i, hs i, lo, hi]
  · intro b i
    rw [ink]
    pay [hx.valid.coeff b i.1]
  · intro i
    rw [show err p (j + 1) = err p j * p.E ^ (0.001 : ℝ) by
      rw [err, err, pow_succ, mul_assoc]]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (z i) _).trans
      (by pay [hy.read hr i, hz i, lo])

theorem copy (hj : j < 5) {y : Wire (α × Fin (n + 1))}
    (hy : State p k x j 1 y) :
    (duplicator p k (across pinch)).wp y (State p k x (j + 1) 1) := by
  refine ⟨hy.valid.mono (by pay) le_rfl (by pay), fun w hw => ?_⟩
  change Effect .. at hw
  refine advance hr hx hj (by decide) (hw.mono (by pay)) (fun _ _ => hy.ink ..) ?_
  intro i
  have hi := hy.close (across pinch i)
  rw [row_one] at hi ⊢
  exact hi.trans (by pay [(error (p := p) hj.le).1])

theorem multiply (hj : j < 5) {d : ℕ} (hd : d < 3) {y : Wire (α × Fin (n + 2))}
    (hy : State p k x j d y) :
    (Product.spec p k F).wp y (State p k x (j + 1) (d + 1)) := by
  refine ⟨⟨hy.valid, ?_, ?_⟩,
    fun w hw => advance hr hx hj hd hw (fun _ _ => hy.ink ..) ?_⟩
  · intro b a
    rw [hy.ink]
    exact (hx.raised b a).trans (by pay)
  · intro a
    rw [Wire.c, hy.ink]
    exact hx.current a
  have he := (error (p := p) hj.le).1
  rintro ⟨a, i⟩
  cases i using Fin.cases with
  | zero =>
    let T := x.read k.toRegister a
    let u := y.read k.toRegister (a, 0)
    let v := y.read k.toRegister (a, Fin.succ 0)
    have hu : ‖u - T ^ d‖ ≤ _ := hy.close (a, 0)
    have hv : ‖v - T‖ ≤ _ := hy.close (a, Fin.succ 0)
    change ‖u * v - T ^ (d + 1)‖ ≤ _
    rw [pow_succ, ← sub_add_sub_cancel _ (T ^ d * v) _, ← sub_mul, ← mul_sub]
    pay [hy.valid.bound hr (a, Fin.succ 0), small hr hx hd.le a, hu, hv, he]
  | succ i => exact (hy.close (a, i.succ.succ)).trans (by pay [he])

/-! ### Closing addition -/

omit hr hx

def coeff : Fin 2 → ℝ := ![-(1 / 2), 3 / 2]

/-- Finishing accuracy in the top merge. -/
theorem finish {y : Wire (α × Fin 2)} (hy : State p k x 5 3 y) (a) :
    let z i := coeff i.2 * y.read k.toRegister i
    ‖addTop z (a, 0) - cubic (x.read k.toRegister a)‖ ≤ p.E ^ (-0.019 : ℝ) := by
  let T := x.read k.toRegister a
  let u := y.read k.toRegister (a, 0)
  let v := y.read k.toRegister (a, Fin.succ 0)
  have hu : ‖u - T ^ 3‖ ≤ _ := hy.close (a, 0)
  have hv : ‖v - T‖ ≤ _ := hy.close (a, Fin.succ 0)
  change ‖↑(-(1 / 2) : ℝ) * u + ↑(3 / 2 : ℝ) * v - cubic T‖ ≤ _
  push_cast
  rw [show -(1 / 2) * u + 3 / 2 * v - cubic T = (3 * (v - T) - (u - T ^ 3)) / 2 by
    unfold cubic; ring]
  pay [hu, hv, error (p := p) (j := 5) le_rfl]

/-- Build restoration as a short row program. -/
theorem build [p.Knob] [Fintype α] [Fintype L]
    (D : Parts p r R k) {s : α → R3} {l : α → L}
    (h : Rows p R s l 5)
    {u v : L → R3} (hu : Spacious p u) (hv : Spacious p v)
    {g : L → ℝ} (hg : ∀ a, g a ∈ p.levelRange) :
    Gate.BuildWithin p r p.chargeCap (atLane p s l u) (atLane p s l v)
      (spec p k (g ∘ l)) := by
  have inj : Function.Injective (Prod.fst : L × Fin 1 → L) :=
    (Equiv.prodUnique _ _).injective
  have two := (h.few 2 (by decide)).diagonal_wide
  have three := (h.few 3 (by decide)).diagonal_wide
  have four := (h.few 4 (by decide)).diagonal_wide
  have join := (topJoin (n := 0) l).build D (h.tray (by decide))
    (t := s ∘ Prod.fst) (fun _ => rfl) two.dry (hv.reindex inj)
    (f := fun i => coeff i.2) (by rintro ⟨_, i⟩; fin_cases i <;> norm_num [coeff])
  let col := (Equiv.prodUnique α (Fin 1)).symm
  have last T := ((join T).post (atLane p s l v ∘ Prod.fst) topFold.hol).post
    (atLane p s l v) (Wire.hol_rename col)

  -- Three copies, two products; then linear merge and collapse.
  have game T :=
    (h.copy D (by decide) (hu.reindex inj).dry two.dry T).seq <|
    (h.copy D (by decide) two.dry three.dry _).seq <|
    (h.copy D (by decide) three.dry four.dry _).seq <|
    (Product.build h D (by decide) four.dry three hg _).seq <|
    (Product.build h D (by decide) three.dry two hg _).seq <|
    last _
  refine ⟨_, ?_, fun T =>
    ((game T).pre _ (Wire.hol_rename Prod.fst)).verify ?_⟩
  · unfold Cell.chargeCap Product.cost
    constructor <;> omega

  -- Verify. Start by introducing a singleton column.
  intro x hx
  rw [Contract.wp_seq]
  refine repack_wp ?_ ?_
  · refine Wire.mass_rename ?_ _ (u := p.port ∘ atLane p s l u) ?_ x
    · exact (Equiv.prodUnique α (Fin 1)).bijective
    · exact rfl
  -- Copies and products get (z³, z) per row.
  refine Contract.chain (copy D.reg hx (by decide) (start hx)) fun _ s => ?_
  refine Contract.chain (copy D.reg hx (by decide) s) fun _ s => ?_
  refine Contract.chain (copy D.reg hx (by decide) s) fun _ s => ?_
  refine Contract.chain (multiply D.reg hx (by decide) (by decide) s) fun _ s => ?_
  refine Contract.chain (multiply D.reg hx (by decide) (by decide) s) fun _ s => ?_
  -- Closing join; collapse and forget the singleton column.
  rw [Contract.wp_seq]
  refine Contract.step (s.valid.mono (by pay) le_rfl (by pay)) fun y hy => ?_
  refine top_wp hy (by pay) (fun b a => (s.ink ..).trans (s.ink b (a, Fin.succ 0)).symm)
    fun z hz => ?_
  refine repack_wp ?_ ?_
  · refine Wire.mass_rename col.bijective _ ?_ _
    exact rfl
  refine (hz.rename col).change D.reg (fun b i => ?_) ?_
  · exact s.ink ..
  · intro i
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (finish s i) (by norm_num)) _).trans
      (by pay)

end Cubic

/-! ## Sites and lane layouts -/

section
variable {α : Type} {n : ℕ}
variable {p : Cell} [Cash p] {r : Rig} {R : ℝ} {k : WashKit}
variable {c : α → R3}

structure Parcel (p : Cell) (R : ℝ) (c : α → R3) : Prop extends Grounds p R c where
  inj : Function.Injective c

theorem parcel (D : Parts p r R k) (fat : p.lean = false)
    (grid : Grid p) (h : Sites p.P p.h (p.E ^ 23) (R / 2) c) :
    Parcel p R c where
  int := grid
  grid := h.grid
  gap _ _ he := h.sep _ _ (mt (congrArg c) he)
  lean := by simp [fat]
  lo := D.space.1
  hi := D.space.2
  lean_hi := by simp [fat]
  bound := h.bound
  inj i j he := by
    by_contra hn
    have g := h.sep i j hn
    rw [he, dist_self] at g
    exact g.not_gt (by pay)

variable {u : Fin n → R3}

theorem spacious (h : Lanes p.P u) : Spacious p u where
  grid := h.grid
  inj := h.inj
  edge i := (h.bound i).trans (by pay)

theorem plain (h : Lanes p.P u) :
    Spacious p (u ∘ Prod.snd (α := Unit)) :=
  (spacious h).reindex (fun _ _ he => Prod.ext (Subsingleton.elim ..) he)

/-- One row per site. -/
theorem Parcel.plainRows (h : Parcel p R c) (hu : Lanes p.P u) :
    Rows p R c (fun _ => ()) (n + 1) where
  toGrounds := h.toGrounds
  one _ _ es _ := h.inj es
  few m hm := by
    unfold Few
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    refine (Nat.cast_le.mpr hm).trans ?_
    push_cast
    pay [hu.count]

/-- Restore a row for each slot. -/
theorem Parcel.multiRows (h : Parcel p R c) (hu : Lanes p.P u) :
    Rows p R (c ∘ Prod.fst) (Prod.snd (β := Fin n)) 5 where
  toGrounds := h.reindex _
  one _ _ es el := Prod.ext (h.inj es) el
  few m hm := by
    unfold Few
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
    have : (m : ℝ) ≤ 5 := by exact_mod_cast hm
    pay [this, hu.count]

/-! ## Compile operations -/

section
variable [p.Knob] [Fintype α] (D : Parts p r R k) (h : Parcel p R c)

abbrev Program (p : Cell) [p.Knob] (r : Rig) (k : WashKit) (c : α → R3)
    (g : Op) (u : g.Input → R3) (v : g.Output → R3) :=
  Gate.BuildWithin p r p.chargeCap (place p.h c u)
    (place p.h c (v ∘ g.dst)) (spec p g k.toRegister)

include D h

theorem copy {u : Fin (n + 1) → R3} {v : Fin (n + 2) → R3}
    (hu : Lanes p.P u) (hv : Lanes p.P v) :
    Program p r k c (.copy n) u v := by
  refine ⟨6, by unfold Cell.chargeCap; constructor <;> omega, fun T =>
    ((h.plainRows hu).copy D le_rfl (plain hu).dry (plain hv).dry T).verify ?_⟩
  rintro x ⟨hx, _⟩
  refine ⟨hx.mono (by pay) (by pay) (by pay), fun y hy => ?_⟩
  change Effect .. at hy
  refine ⟨hy.packet, hy.ink, ?_⟩
  rintro ⟨a, i⟩
  cases i using Fin.cases
  · exact (hy.near (a, 0)).mono (by pay)
  · rename_i i
    exact (hy.near (a, i.succ)).mono (by pay)

theorem product {u : Fin (n + 2) → R3} {v : Fin (n + 1) → R3}
    (hu : Lanes p.P u) (hv : Lanes p.P v) :
    Program p r k c (.product n) u v := by
  refine ⟨Product.cost p, Product.cost_bounds p, fun T =>
    (Product.build (h.plainRows hu) D le_rfl (plain hu).dry (plain hv)
      (g := fun _ => 1) (fun _ => ⟨by pay, by pay⟩) T).verify ?_⟩
  rintro x ⟨hx, src⟩
  refine ⟨⟨hx.mono (by pay) (by pay) (by pay), ?_, ?_⟩, fun y hy => ?_⟩
  · intro b a
    simpa using (hx.coeff b (a, Fin.succ 0)).trans
      (by pay : cap p * p.unit ≤ Product.cap p * p.unit)
  · intro a
    simpa using src a
  · change Effect .. at hy
    exact hy.mono (by pay)

theorem restore {v : Fin n → R3} {κ : Fin n → ℝ}
    (hf : (Op.restore n κ).fits (cap p) p.reach⁻¹)
    (hu : Lanes p.P u) (hv : Lanes p.P v) :
    Program p r k c (.restore n κ) u v := by
  have pos i : 0 < κ i := (inv_pos.mpr p.reach_pos).trans_le (hf i).1
  have level i : (κ i)⁻¹ ∈ p.levelRange :=
    ⟨by pay [pos i, (hf i).2], by pay [pos i, (hf i).1]⟩
  refine (Cubic.build D (h.multiRows hu) (spacious hu) (spacious hv) level).verify ?_
  rintro x ⟨hx, src, bound⟩
  refine ⟨⟨hx.mono (by pay) (by pay) le_rfl, ?_, ?_⟩, fun _ => id⟩
  · rintro b ⟨a, i⟩
    change ‖Complex.ofReal ((κ i)⁻¹) * _‖ ≤ cap p * _
    pay [bound b a i, pos i]
  · rintro ⟨a, i⟩
    change Complex.ofReal ((κ i)⁻¹) * _ = _
    rw [src, ← Complex.ofReal_mul, inv_mul_cancel_left₀ (pos i).ne']

def factors (a b : ℝ) : Fin (n + 2) → ℝ := a +:: b +:: fun _ => 1

theorem add {a b : ℝ} {u : Fin (n + 2) → R3} {v : Fin (n + 1) → R3}
    (hf : (Op.sum n a b).fits (cap p) p.reach⁻¹)
    (hu : Lanes p.P u) (hv : Lanes p.P v) :
    Program p r k c (.sum n a b) u v := by
  have tr := (h.plainRows hu).tray (n := n + 2) (by omega)
  have lanes := (plain hu).dry
  have ready := tr.ready lanes
  have bound (i : Fin (n + 2)) : |factors a b i| ≤ Setter.G p := by
    cases i using topTwo
    · exact hf.1.trans (by pay)
    · exact hf.2.trans (by pay)
    · exact show |(1 : ℝ)| ≤ Setter.G p by pay

  have set := D.set ready ready (t := fun _ => 1)
    (s := fun (i : α × Fin (n + 2)) => factors a b i.2)
    (tr.routes lanes.toLayout lanes.toLayout (fun _ => 1) (fun i => factors a b i.2))
    (fun _ => ⟨by pay, by pay⟩) (fun _ => bound _)
  have join := (topJoin _).build D tr (t := c ∘ Prod.fst)
    (fun _ => rfl) lanes (plain hv) (f := fun _ => 1) (by norm_num)
  refine ⟨_, ?_, fun T => ((set T).seq (join _)).verify ?_⟩
  · unfold Cell.chargeCap
    constructor <;> omega

  rintro x ⟨hx, _⟩
  refine Contract.step ⟨hx.mono (by pay) (by pay) (by pay), ?_⟩ ?_
  · intro _ _
    rw [Complex.ofReal_one, one_mul]
    exact (hx.coeff ..).trans (by pay)
  intro y hy
  change Effect .. at hy
  simp only [Complex.ofReal_one, one_mul] at hy
  refine ⟨hy.valid D.reg (by pay) ?_ ?_, fun _ hz => ?_⟩
  · intro i
    pay [hx.bound D.reg i, bound i.2]
  · exact fun _ _ => (hx.coeff ..).trans (by pay)
  · change Effect .. at hz
    simp only [Function.comp_apply, id_eq, Complex.ofReal_one, one_mul] at hz
    refine hz.change D.reg hy.ink ?_
    rintro ⟨c, i⟩
    have eq : (Op.sum n a b).sends (fun j => x.read k.toRegister (c, j)) i =
        factors a b i * x.read k.toRegister (c, i) := by
      cases i using topTwo with
      | first | second => rfl
      | rest => exact ((congrArg (· * _) Complex.ofReal_one).trans (one_mul _)).symm
    rw [eq]
    pay [hy.read D.reg (c, i)]

theorem compile {g : Op} {u : g.Input → R3} {v : g.Output → R3}
    (hg : g.fits (cap p) p.reach⁻¹) (hu : Lanes p.P u) (hv : Lanes p.P v) :
    Program p r k c g u v := by
  cases g with
  | copy => exact copy D h hu hv
  | product => exact product D h hu hv
  | restore => exact restore D h hg hu hv
  | sum => exact add D h hg hu hv

end

theorem library (D : Parts p r R k) (speed : 1 ≤ r.speed) : Library p r R k.toRegister where
  good := D.reg
  seats fat grid hc hu :=
    (((parcel D fat grid hc).plainRows hu).tray (Nat.le_succ _)).seated
      (plain hu).dry.toLayout
  build A _ _ fat grid hc hu hv hA hg hd := by
    let : p.Knob := ⟨A, hA.1, hA.2.trans (by pay)⟩
    rw [Real.rpow_neg (by pay : 0 ≤ p.V)] at hg
    rw [← show p.reach = p.V ^ A from p.reach_eq (by pay)] at hg
    exact (compile D (parcel D fat grid hc) hg hu hv).execute
      speed p.affordable hd

end

open Analysis.AsymptoticField Filter

public theorem eventual [Wash.API] [SlotMove.API] [Quad.API] :
    ∃ k : ℝ → Register, ForPockets fun p r R => Library p r R (k p.N) := by
  obtain ⟨C, hC, build⟩ := build_parts
  refine ⟨fun x => (Wash.kit x).toRegister, C, hC, ?_⟩
  intro _ p r R a g s b h hsize
  filter_upwards [h.cash, h.speed, build h hsize] with i cash ht D
  exact library D ht.1

end VorticityPreparation.LocalizedVorticity.Arithmetic.Arrow

end

end OAI.MathematicalPhysics.NavierStokes
