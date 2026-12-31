module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Gate.Branch
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Solver
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Finance

/-!
# Deploying gate blocks for books

* Verify the layout and board budgets, in particular
  that sites with lanes along the diagonal make a bank. Cf. Paper I,
  "Arithmetic on a sparse array".
* `Winches`: stock of parts; paying and executing, especially for
  the full range of level changes. Compared to the arithmetic for
  restoration (`Arithmetic.Arrow`), for books a gate block can be much
  longer, but we have the budget.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open scoped FastVector

/-! ## Spacing within the arithmetic grid -/

namespace VorticityPreparation.LocalizedVorticity

open scoped Gate.Pay

open Gate

namespace Book.Sheet

variable {p : Cell} {R : ℝ} {ι L : Type}

theorem point_stripe (x : Place) :
    point p x = base p x.site + p.h • stripe p x.lane := by
  ext
  simp [point_apply, stripe_apply, mul_assoc, base_apply]

variable [Cash p]

theorem base_norm {x : Site} {w : ℕ} (hx : ∀ i, 0 ≤ x i ∧ x i < 2 ^ w) :
    ‖base p x‖ ≤ 3 * (p.pitch * 2 ^ w) := by
  refine norm_le_three_mul _ fun i => ?_
  have hx₀ : (0 : ℝ) ≤ x i := by exact_mod_cast (hx i).1
  have hx₁ : (x i : ℝ) ≤ 2 ^ w := by exact_mod_cast (hx i).2.le
  rw [base_apply]
  pay [hx₀, hx₁]

theorem point_norm {s : Place} {w : ℕ}
    (hx : ∀ i, 0 ≤ s.site i ∧ s.site i < 2 ^ w)
    (hl : (s.lane : ℝ) ≤ p.N) :
    ‖point p s‖ ≤ 4 * (p.pitch * 2 ^ w) := by
  rw [point_stripe]
  refine (norm_add_le ..).trans ?_
  have h : ‖p.h • stripe p s.lane‖ ≤ p.pitch * 2 ^ w := by
    rw [norm_smul]
    have hs := stripe_box (x := stripe p s.lane) (fun _ => rfl) (fun _ => hl)
    pay [hs, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := w)]
  linarith only [h, base_norm (p := p) hx]

omit [Cash p] in
theorem P_int {m} (q : p.Refinement m) :
    ∃ n : ℕ, p.P = n :=
  let ⟨n, hn⟩ := q.int
  ⟨128 * n, by simp [Cell.P, hn]⟩

theorem base_inj : Function.Injective (base p) := by
  intro x y he
  funext i
  have h := congrArg (fun z : R3 => z i) he
  exact Int.cast_injective (α := ℝ) <| mul_left_cancel₀ (by pay) h

theorem base_sites {m} (q : p.Refinement m) (s : ι → Site) :
    SiteGrid p (base p ∘ s) :=
  have g : Gap (base p ∘ s) p.pitch :=
    fun _ _ => grid_gap (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩)
  { int := P_int q
    grid i j := ⟨2 ^ m * s i j, by rw [Function.comp_apply, base_apply, q.eqn]; push_cast; ring⟩
    gap _ _ he := le_trans (by pay) (g _ _ he)
    lean _ := g }

variable [Fintype ι] [Fintype L]

theorem bank (hR : R ≤ p.L) {s : ι → R3} {l : ι → L}
    (h : SiteGrid p s) (hl : OnePer s l) (hf : (Fintype.card L : ℝ) ≤ p.N)
    {n : L → ℕ} (hinj : Function.Injective n) (hn : ∀ i, (n i : ℝ) ≤ p.N)
    (hb : ∀ i, ‖atLane p s l (stripe p ∘ n) i‖ ≤ R) :
    Bank p R (atLane p s l (stripe p ∘ n)) :=
  have layout := (stripe_wide hinj hn).dry.toLayout
  { inside := hb
    snapped i j := by
      obtain ⟨k, hk⟩ := h.snapped i j
      exact ⟨k + n (l i), by simp [atLane, hk, stripe_apply, Cell.P]; ring⟩
    seated := h.seated hl layout hf (hR.trans (by pay)) (fun _ => hR) hb }

theorem bank_point (hR : R ≤ p.L) {m} (q : p.Refinement m)
    {x : ι → Place} (hx : Function.Injective x)
    (hn : ∀ i, ((x i).lane : ℝ) ≤ p.N / 2) (hb : ∀ i, ‖point p (x i)‖ ≤ R) :
    Bank p R (point p ∘ x) := by
  obtain ⟨n, he⟩ := q.int
  have hi (i) : (x i).lane < n := by
    have : ((x i).lane : ℝ) < n :=
      (hn i).trans_lt (by rw [← he]; linarith only [show 0 < p.N by pay])
    exact_mod_cast this
  let s i := (x i).site
  let l i := (⟨_, hi i⟩ : Fin n)
  have heq : point p ∘ x = atLane p (base p ∘ s) l (stripe p ∘ Fin.val) :=
    funext fun i => point_stripe _
  have hb' (i) : ‖(point p ∘ x) i‖ ≤ R := hb i
  rw [heq] at hb' ⊢
  refine bank hR (base_sites q _) ?_ (by rw [Fintype.card_fin, ← he]) Fin.val_injective ?_ hb'
  · intro i j hs hl
    have hg : ∀ a b : Place, a.site = b.site → a.lane = b.lane → a = b :=
      by rintro ⟨_, _⟩ ⟨_, _⟩; simp +contextual
    exact hx (hg _ _ (base_inj hs) (congrArg Fin.val hl))
  · intro i
    rw [he]
    exact_mod_cast i.isLt.le

end Book.Sheet

namespace Bank
variable {p : Cell} [Cash p] {ι : Type} [Fintype ι] {R : ℝ} {x : ι → R3}

theorem ready (h : Bank p R x) : Ready p R x where
  toSeated := h.seated
  sink i := sink_snapped (h.snapped i)

/-- Uniform translation from a bank. -/
theorem route_add (h : Bank p R x) {v : R3} (hv : ‖v‖ ≤ p.N) {z : ℝ} (hz : |z| ≤ 1) :
    Routed p x (fun i => x i + p.h • v) (fun _ => z) := by
  have box {u : R3} (hu : ‖u‖ ≤ p.N) : LaneBox p (128 * p.N) (fun _ : Unit => u) := {
    edge i j := (PiLp.norm_apply_le u j).trans (by pay [hu])
    apart i j hij := (hij (Subsingleton.elim ..)).elim }
  refine ⟨_, fun _ => 0, _, fun _ => z, fun _ => (), x,
    ?_, ⟨?_, ?_⟩, box (by rw [norm_zero]; pay), box hv,
    fun _ => hz, h.snapped, fun _ => by simp, fun _ => rfl, fun _ => rfl⟩
  · simp
    pay
  · linarith only [show 0 < p.N by pay]
  · pay

theorem route (h : Bank p R x) {z : ℝ} (hz : |z| ≤ 1) :
    Routed p x x (fun _ => z) := by
  simpa using h.route_add (v := 0) (by rw [norm_zero]; pay) hz

end Bank
end VorticityPreparation.LocalizedVorticity

/-! ## License the physical layout -/

namespace VorticityPreparation.LocalizedVorticity.Book
open Set
open scoped Finance

variable {c : Caps} [c.Funds] {E : ℝ} {B : Set R3} {R : ℝ} {m : ℕ} {C : Type} [Fintype C]

theorem cash (he : c.Allows E) : Gate.Cash (c.cell E B) where
  toStrokeSize := by constructor <;> pay [he]
  big := by pay [he]
  logV := by pay [he]
  N_surplus := ⟨by pay, by pay, by pay [he]⟩
  log_sandwich := ⟨by pay, by pay⟩
  fee := by pay [c.read_fee]

/-- The physical slots given by a shelf layout make a gate bank. -/
theorem bank {s : C → Place} (he : c.Allows E)
    (hR : R ≤ c.L) (q : (c.cell E B).Refinement m)
    (hs : Function.Injective s) (hn : ∀ i, ((s i).lane : ℝ) ≤ c.N / 2)
    (hb : ∀ i, ‖point (c.cell E B) (s i)‖ ≤ R) :
    Bank (c.cell E B) R (point (c.cell E B) ∘ s) :=
  have := cash (B := B) he
  Sheet.bank_point (p := c.cell E B) hR q hs hn hb

/-- Licensing a board. -/
theorem board {x : C → R3} (he : c.Allows E) (h : Seated (c.cell E B) R x)
    {z : R3} {f r : ℝ} (hz : ∀ i, ‖z + x i‖ ≤ c.L / 8)
    (hf : f ∈ Icc (c.Q ^ (-2 : ℝ)) c.V) (hd : r ∈ Icc 1 (c.N ^ (0.9 : ℝ))) :
    let A := (c.cell E B).board (fun i => z + x i) f r
    A.OK c ∧ A.Apart := by
  refine ⟨⟨fun _ => ?_, fun _ => ?_, hz, fun _ => hf, ?_⟩, ?_⟩
  · dsimp [Cell.board, Cell.port]
    constructor <;> pay [he]
  · exact ⟨hd.1, hd.2.trans (by pay)⟩
  · rw [Nat.card_eq_fintype_card]
    exact h.card.trans (by pay)
  · intro i j hij
    dsimp [Cell.board, Cell.port]
    rw [dist_add_left]
    exact lt_of_lt_of_le (by pay [he, hd.2]) (h.sep i j hij)

theorem bit_bound {d : ℕ} (hd : 2 ^ d ≤ c.V) : (d : ℝ) ≤ c.M ^ (1e-12 : ℝ) := by
  have hlog := Real.log_le_log (by positivity) hd
  rw [Real.log_pow] at hlog
  have hl : 1 / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  pay [hlog, hl]

end VorticityPreparation.LocalizedVorticity.Book

/-! ## Pay a block

One knob setting works for levels across orders of `Q`. We will
use the same budget for each low instruction (e.g. one addition,
one product, one axis hop); within it, the group count scales
linearly in the number of ladder rungs.
-/

namespace VorticityPreparation.LocalizedVorticity

/-- Budget for a gate block. -/
def Caps.box (c : Caps) : Budget where
  amp := c.V ^ (200000 : ℝ)
  rough := c.u 25000
  gain := c.u 25000
  err := (c.j 8700)⁻¹

namespace Book
open Set
open scoped Finance

structure Winches (c : Caps) (l : Reel) : Prop where
  parts {z R E B} : l.Clears c z R E B →
    Gate.Parts (c.cell E B) (l.rig c z R) R c.kit

theorem winches [Wash.API] [SlotMove.API] [Quad.API] :
    ForReels Winches :=
  (ForReels.of_pockets Gate.build_parts).mono fun _ _ h => ⟨fun s => h s⟩

variable {c : Caps} [c.Funds] {E : ℝ} {B : Set R3}

@[implicit_reducible] def knob : (c.cell E B).Knob := ⟨4 * c.M, by pay, by pay⟩

variable [(c.cell E B).Knob]

def Wide (c : Caps) (E : ℝ) (B : Set R3) [(c.cell E B).Knob] :=
  Cell.Knob.width (c.cell E B) = 4 * c.M

abbrev rangeQ (c : Caps) :=
  Icc (c.Q ^ (-3 : ℝ)) (c.Q ^ (3 : ℝ))

theorem Wide.level (w : Wide c E B) :
    rangeQ c ⊆ (c.cell E B).levelRange := by
  have hq : c.Q = Real.exp c.M := by norm_num [Caps.Q, Caps.u]
  have hr : c.Q ^ (3 : ℝ) ≤ (c.cell E B).reach := by
    rw [hq, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, Cell.reach, Cell.span, w]
    exact Real.exp_le_exp.mpr (by pay)
  exact Icc_subset_Icc (by finance [hr]) hr

open Cell (chargeCap)

theorem Wide.count (w : Wide c E B) :
    (chargeCap (c.cell E B) : ℝ) ≤ c.M ^ (1.1 : ℝ) := by
  let x := 4 * (4 * c.M * Real.log c.V)
  have hx := (Nat.ceil_lt_add_one (by pay : 0 ≤ x)).le
  rw [chargeCap, Cell.rungs, Cell.span, w]; push_cast
  pay [hx]

theorem Wide.charges {n : ℕ} (w : Wide c E B) (hn : n ≤ chargeCap (c.cell E B)) :
    (c.cell E B).charges n ≤ c.box := by
  have hn' := (Nat.cast_le (α := ℝ)).mpr hn |>.trans w.count
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [Cell.charges, Cell.groupBudget, Caps.box]
  · pay
  · finance [hn']
  · rw [Real.rpow_def_of_pos (by pay), ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by pay [hn'])
  · have he : (c.cell E B).expTail 0.009 = (c.j 9000)⁻¹ := by
      rw [Cell.expTail, Real.exp_neg, Caps.j]
      norm_num [Caps.cell]
    rw [he]; finance [hn']

/-- License gate block execution. -/
theorem Wide.exec [Gate.Cash (c.cell E B)] {l : Reel} {z R a b}
    (w : Wide c E B) (hd : b - a ∈ Dial.times c) :
    let p := c.cell E B
    let r := l.rig c z R
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → R3} {y : κ → R3} {A},
      Gate.BuildWithin p r (chargeCap p) x y A →
      Executable p r.pay r.work a b c.box (p.port ∘ x) (p.port ∘ y) A := by
  intro p r _ _ _ _ _ _ _ h
  exact h.execute (by pay) (fun _ => w.charges) hd

/-- Set a uniform level ratio and readout gain, on a bank. -/
theorem Wide.setter
    {ι : Type} [Fintype ι] {x : ι → R3} {r : Lens.Rig} {R t g : ℝ}
    (w : Wide c E B) (D : Gate.Parts (c.cell E B) r R c.kit)
    (he : c.Allows E) (hx : Bank (c.cell E B) R x)
    (ht : t ∈ rangeQ c) (hg : |g| ≤ c.N) (T : Gate.Clock (c.cell E B) r) :
    let p := c.cell E B
    Gate.Build p r T (3 * (p.rungs + 1)) x x
      (Gate.setter p c.reg (fun _ => t) (fun _ => g)) :=
  have : Gate.Cash (c.cell E B) := cash he
  have u := hx.ready
  D.set u u (fun _ hf => hx.route (hf t g))
    (fun _ => w.level ht) (fun _ => hg.trans (by pay [he])) T

end Book
end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
