module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom.ThirdWedgeSetup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeDeskAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochSubpower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate

/-!
# Swatches (affine plot reserves)

Use a few levels of reserve `Body i` (parts per million exponents in H).
If we can estimate on all swatches at 1 ppm, then on smaller swatches
we also have control of the difference with station, gaining the
ratio of reserves. This lets us absorb fixed losses `R^C` easily.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom

set_option autoImplicit false

@[expose] public section
noncomputable section

open Wedge Cyl ER Gauge Set Topology Filter Function
open scoped Accelerate

variable [Epoch]

/-- Reserve. -/
def chip (i : ℝ) : ℋ ℝ := H.val ^ (-i / 1000000)

namespace chip
open scoped Price
variable {i j : ℝ}

theorem pos : Ev (0 < chip i) := Ev.all (Real.rpow_pos_of_pos H.pos _)

theorem mono (h : j ≤ i) : K.g.Dom (chip i) (chip j) :=
  H_dom.mp ((H.pow_mag _).bd.mono (by linarith : -i/1000000 ≤ -j/1000000)).dom

theorem add [Cur] (i j : ℝ) : chip i * chip j = chip (i+j) := by
  unfold chip
  rw [← Real.rpow_add H.pos]
  congr 1
  ring

theorem one (h : 0 ≤ i) : K.g.Dom (chip i) 1 := by
  simpa [chip] using mono h

theorem tiny (h : 0 < i) : ¬ K.g.Dom (1 : ℋ ℝ) (chip i) := by
  intro he
  have := (H.const_mag (one_ne_zero (α := ℝ))).lo.le (Scale.Bd.of_dom (H_dom.mpr he))
  linarith

theorem input [Cur] : trimSmall = chip 100 := by
  unfold trimSmall chip
  norm_num

theorem output [Cur] : trimOut = chip 50 := by
  unfold trimOut chip
  norm_num

variable {S : Spool} {n : ℕ}

/-- Pay for powers of R with just half a chip. -/
theorem pay [Ladder] (hs : S.Ok) (hn : n ≤ 10 * root) (h : j + 1/2 ≤ i) :
    K.g.Dom (chip i * S.R ^ n) (chip j) := by
  have hb : σSolver * ((10 * root : ℕ) : ℝ) ≤ 0.0000005 := by price
  have hc : σSolver * n ≤ 0.0000005 :=
    le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (Epoch.tiny_pos _).le) hb
  exact H_dom.mp (((H.pow_mag _).bd.mul ((Scale.Bd.of_dom
    (b := σSolver) (H_dom.mpr hs.rate)).pow n)).mono
    (by linarith : -i/1000000 + σSolver * n ≤ -j/1000000)).dom

theorem small [Ladder] (hs : S.Ok) (hn : n ≤ 10 * root) (h : 1 ≤ i) :
    ¬ K.g.Dom (1 : ℋ ℝ) (chip i * S.R ^ n) :=
  fun he ↦ tiny (by norm_num : (0 : ℝ) < 1/2) (he.trans (pay hs hn (by linarith)))

end chip

/-- A plot and base point. Like a swatch of fabric made with thread from a spool. -/
structure Swatch (S : Spool) where
  n : ℕ
  pc : ℋ (ℝ → X n)
  p : ℋ (X n)
  x : ℋ (X n → Draft)
  B : ℋ (X n → TenF)

namespace Swatch

variable {S : Spool} (P : Swatch S)

/-- Affine and small at reserve j ppm (`Spool.Plot` is for 100 ppm). -/
structure Body (j : ℝ) : Prop where
  ok : S.Ok
  weight (i : Fin P.n) : K.g.SoftEnv (fun t ↦ P.pc t i)
  base : S.Tiny (fun _ ↦ chip j) (P.x P.p - still) (P.B P.p - stillPart)
  affine : ∃ dx : ℋ (Fin P.n → Draft), ∃ dB : ℋ (Fin P.n → TenF),
    Ev (∀ q, P.x q = P.x P.p + ∑ i, (q i - P.p i) • dx i) ∧
    Ev (∀ q, P.B q = P.B P.p + ∑ i, (q i - P.p i) • dB i) ∧
    ∀ i, S.Tiny (fun t ↦ chip j * P.pc t i) (dx i) (dB i)

/-- Same parameter test, constant station plot, possibly even on a different spool (e.g. plain). -/
def dry (S' : Spool) : Swatch S' where
  n := P.n
  pc := P.pc
  p := P.p
  x := fun _ ↦ still
  B := fun _ ↦ stillPart

/-- Same plot at cheaper parameter prices. -/
def discount (b : ℝ) : Swatch S :=
  { P with pc := fun t k ↦ chip b * P.pc t k }

def single (S : Spool) (x : ℋ Draft) (B : ℋ TenF) : Swatch S :=
  ⟨0, 1, 0, fun _ ↦ x, fun _ ↦ B⟩

/-! ## Things to estimate on a swatch

`d` is the trimmed draft; `desk` uses its slots but the frozen background settings.
`B` was the witness; `part` is its trimmed version (serving for `rem` and even `host`).
-/

def d : ℋ (X P.n → Draft) := fun q ↦ (P.x q).trim

def desk : ℋ (X P.n → Desk cfg) := fun q ↦ ⟨deck.law.base, (P.d q).slots⟩

abbrev pose : ℋ (X P.n → ℝ → Source.Pose cfg) := fun q ↦ (P.desk q).pose
abbrev slots : ℋ (X P.n → ℝ → Source.Slots cfg) := fun q ↦ (P.d q).slots

def part : ℋ (X P.n → TenF) := fun q ↦ (P.x q).trimPart (P.B q)
def mail : ℋ (X P.n → Source.Profile) := fun q ↦ (P.d q).msg
def host : ℋ (X P.n → TenF) := fun q ↦ (P.d q).host
def lab : ℋ (X P.n → TenF) := fun q ↦ (P.d q).lab
def rem : ℋ (X P.n → TenF) := fun q ↦ (P.d q).rem

def acc : ℋ (X P.n → TenF) := fun q ↦ (P.d q).acc
def accPart : ℋ (X P.n → TenF) := fun q ↦ (P.desk q).F (P.part q)
def lin : ℋ (X P.n → TenF) := fun q ↦ (P.desk q).linF (P.part q) (P.rem q - P.part q)

/-! Tests for joint estimates at the base point of a swatch. -/

abbrev Spl {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ∞) (n : ℋ ℝ) (w : ℋ (ℝ → ℝ))
    (f g : ℋ (X P.n → X 4 → E)) :=
  SplitsPlot K.g S.slow k n w P.pc f g P.p ⊤

section

variable {E ι F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev cost (t : ℋ ℝ) : ℋ (Fin P.n ⊕ ι → ℝ) :=
  Sum.elim (P.pc t) (fun _ ↦ S.R)

/-- Symbol to all orders jointly; `At4`, `AtT` take spacetime or time cost R. -/
abbrev Joint (t : ℋ ℝ) (c : ℋ (ι → ℝ)) (f : ℋ (X P.n → E → F))
    (y : ℋ E) (s : ℋ ℝ) :=
  K.g.Sym ⊤ (uncurry f) (P.p, y) (Sum.elim (P.pc t) c) s

abbrev At4 (f : ℋ (X P.n → X 4 → F)) (y : ℋ (X 4)) (s : ℋ ℝ) :=
  P.Joint (y 0) (fun _ ↦ S.R) f y s

abbrev AtT (f : ℋ (X P.n → ℝ → F)) (t s : ℋ ℝ) :=
  P.Joint t (fun _ ↦ S.R) f t s

/-- Symbol to all orders in a comoving box (and jointly with plot parameters). -/
abbrev Box (f : ℋ (X P.n → X 4 → F)) (y : ℋ (X 4)) (s : ℋ ℝ) :=
  P.Joint (y 0) (S.slow.cap y)
    (fun q ↦ f q ∘ S.slow.boxMap y) (S.slow.boxPt y) s

/-- Trade cheaper parameter prices for a size gain on deviations from center.
Indeed their slice at center is zero; each positive-order parameter derivative
provides the gain directly. -/
theorem discount_dev {b : ℝ} (hb : 0 ≤ b)
    {t s : ℋ ℝ} {c : ℋ (ι → ℝ)} {f : ℋ (X P.n → E → F)} {y : ℋ E}
    (h : (P.discount b).Joint t c f y s) :
    P.Joint t c (fun q ↦ f q - f P.p) y (s * chip b) := by
  have hc := h.curryRight (n := ⊤) (fun _ _ ↦ trivial)
  have hd : (P.discount b).Joint t c (fun q ↦ f q - f P.p) y s :=
    h.sub hc.liftRight
  refine hd.trade_left (m := ⊤) (fun i ↦ ?_) (fun i ↦ ?_) ?_
  · simpa using! (chip.one hb).mul_right (P.pc t i)
  · simpa [discount, mul_assoc] using Dom.refl
  · exact Sym.zero.congr (Ev.all (Eventually.of_forall fun _ ↦ sub_self _))

end
variable {P}

namespace Body
variable {i j : ℝ}

theorem of_plot (hs : S.Ok) (h : S.Plot P.pc P.p P.x P.B) : P.Body 100 := by
  refine ⟨hs, h.weight, ?_, ?_⟩
  · simpa only [chip.input] using h.base
  · simpa only [chip.input] using h.affine

theorem lower (h : P.Body i) (hj : j ≤ i) : P.Body j := by
  obtain ⟨dx, dB, hx, hB, hstep⟩ := h.affine
  exact ⟨h.ok, h.weight, h.base.mono (fun _ ↦ chip.mono hj),
    dx, dB, hx, hB, fun k ↦ (hstep k).mono fun _ ↦ (chip.mono hj).mul_right _⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem dry (h : P.Body i) {T : Spool} (ht : T.Ok) :
    (P.dry T).Body j := by
  refine ⟨ht, h.weight, ?_, 0, 0, Ev.all ?_, Ev.all ?_, fun _ ↦ .zero⟩
  · simp only [Swatch.dry, sub_self]; exact .zero
  all_goals
    intro _ q
    simp only [Swatch.dry, Pi.zero_apply, smul_zero, Finset.sum_const_zero, add_zero]

theorem plain (h : P.Body i) (j : ℝ) : (P.dry .plain).Body j :=
  h.dry Spool.plain_ok

theorem single {x : ℋ Draft} {B : ℋ TenF} (hs : S.Ok)
    (hx : S.Tiny (fun _ ↦ chip i) (x - still) (B - stillPart)) :
    (single S x B).Body i := by
  refine ⟨hs, fun _ ↦ .one, hx, 0, 0, Ev.all ?_, Ev.all ?_, fun _ ↦ .zero⟩ <;>
    simp [Swatch.single]

/-! ## Sharpening by comparison -/

private def route (P : Swatch S) (b : ℝ) (p : ℋ (X 1)) : Swatch S where
  n := 1
  pc := fun _ _ ↦ chip b
  p := p
  x := fun q ↦ still + q 0 • (P.x P.p - still)
  B := fun q ↦ stillPart + q 0 • (P.B P.p - stillPart)

set_option backward.isDefEq.respectTransparency.types false in
private theorem route_body (h : P.Body j) (hi : i ≤ j) {p : ℋ (X 1)}
    (hp : K.g.Dom (p 0) 1) :
    (route P (j-i) p).Body i := by
  refine ⟨h.ok, fun _ ↦ .const chip.pos, ?_, fun _ ↦ P.x P.p - still,
    fun _ ↦ P.B P.p - stillPart, Ev.all ?_, Ev.all ?_, fun _ ↦ ?_⟩
  · simp only [route, add_sub_cancel_left]
    exact (h.base.const_smul (p 0)).mono fun _ ↦ by simpa using hp.mul (chip.mono hi)
  · simp [route, sub_smul, add_assoc]
  · simp [route, sub_smul, add_assoc]
  · simpa only [route, chip.add, add_sub_cancel] using h.base

section
open scoped EvRW
variable {E ι F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [Epoch] in
/-- Across a line at price b, difference gains factor b. -/
private theorem end_step [Fintype ι] {k : ℕ∞} {b s : ℋ ℝ} {y : ℋ E}
    {c : ℋ (ι → ℝ)} (g : ℋ (X 1 × E → F))
    (h : ∀ p : ℋ (X 1), K.g.Dom (p 0) 1 →
      K.g.Sym (k+1) g (p, y) (Sum.elim (fun _ ↦ b) c) s) :
    K.g.Sym k (fun z ↦ g (1, z) - g (0, z)) y c (s * b) := by
  refine sym_comp_sub (g := g) (d := Sum.elim (fun _ ↦ b) c)
    (e := Sum.elim 1 0) (s := s) ?_
    ((Fits.const 1).prodMk Fits.id) ((Fits.const 0).prodMk Fits.id) ?_ ?_
  · intro z hz
    have hh : Ev (z = (z.1, y) ∧ ‖z.1 0‖ ≤ |(1 : ℝ)|) := by
      evt [hz]
      rw [segment_eq_image] at hz
      obtain ⟨t, ⟨h₁, h₂⟩, he⟩ := hz
      rw [← he]
      simpa [sub_smul, abs_of_nonneg h₁] using h₂
    evrw [(hh.mono fun h ↦ h.1)]
    exact (h _ (Dom.of_le (hh.mono fun h ↦ h.2))).drift
  · rintro (_|_) <;> simp [Sym.const Dom.refl]
  · rintro (_|_) <;> simp [Dom.refl, Dom.zero]

/-- Improve the size estimate at the plot center (for the difference with station;
costs one derivative). Follow `route` from station; at each point along the way
treat it as a reserve-i swatch with line parameter priced at the size ratio. -/
theorem compare [Fintype ι] {k : ℕ∞} {t s : ℋ ℝ} {y : ℋ E} {c : ℋ (ι → ℝ)}
    (h : P.Body j) (hi : i ≤ j) (f : ℋ (Draft → TenF → E → F))
    (bound : ∀ {Q : Swatch S}, Q.Body i →
      K.g.Sym (k+1) (fun z ↦ f (Q.x z.1) (Q.B z.1) z.2) (Q.p, y)
        (Sum.elim (Q.pc t) c) s) :
    K.g.Sym k (f (P.x P.p) (P.B P.p) - f still stillPart)
      y c (s * chip (j-i)) := by
  let Q := route P (j-i) 0
  refine (end_step (fun z ↦ f (Q.x z.1) (Q.B z.1) z.2)
    (fun _ hp ↦ bound (h.route_body hi hp))).congr (Ev.all ?_)
  intro
  exact .of_forall fun _ ↦ by simp [Q, route]

/-- Smaller reserve accommodates the discount. -/
theorem discount (h : P.Body j) (hi : i ≤ j) : (P.discount (j-i)).Body i := by
  obtain ⟨dx, dB, hx, hB, hstep⟩ := h.affine
  refine ⟨h.ok, fun k ↦ (h.weight k).const_mul chip.pos, (h.lower hi).base,
    dx, dB, hx, hB, fun k ↦ ?_⟩
  simpa only [Swatch.discount, ← mul_assoc, chip.add, add_sub_cancel] using hstep k

/-- `compare` for joint estimates. For positive parameter orders, get the same gain
by `discount_dev`: directly estimating with cheaper prices (using less reserve). -/
theorem sharpen [Fintype ι] {t s : ℋ ℝ} {y : ℋ E} {c : ℋ (ι → ℝ)}
    (h : P.Body j) (hi : i ≤ j) (f : ℋ (Draft → TenF → E → F))
    (bound : ∀ {Q : Swatch S}, Q.Body i →
      Q.Joint t c (fun q ↦ f (Q.x q) (Q.B q)) y s) :
    P.Joint t c (fun q ↦ f (P.x q) (P.B q) - f still stillPart)
      y (s * chip (j-i)) := by
  have h₁ := P.discount_dev (sub_nonneg.mpr hi) (bound (h.discount hi))
  have h₂ := h.compare hi f (k := ⊤) (fun h ↦ (bound h).lower le_top)
  exact (h₁.add h₂.liftRight).congr
    (Ev.all (Eventually.of_forall fun _ ↦ (sub_add_sub_cancel ..).symm))

end

/-- Same for split estimates: sharpen each of the three quantitative estimates; the
qualitative conditions follow directly. -/
theorem sharpen_split {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞} {n : ℋ ℝ} {w : ℋ (ℝ → ℝ)}
    (h : P.Body j) (hi : i ≤ j) (f g : ℋ (Draft → TenF → X 4 → E))
    (bound : ∀ {Q : Swatch S}, Q.Body i →
      Q.Spl k n w (fun q ↦ f (Q.x q) (Q.B q)) (fun q ↦ g (Q.x q) (Q.B q))) :
    P.Spl k n (fun t ↦ w t * chip (j-i))
      (fun q ↦ f (P.x q) (P.B q) - f still stillPart)
      (fun q ↦ g (P.x q) (P.B q) - g still stillPart) := by
  intro x
  have r := (bound (h.lower hi) x).sub (bound (h.dry h.ok) x)
  refine ⟨r.uc, r.smooth, fun hx ↦ ?_, fun hx ↦ ?_, r.agrees, fun hx ↦ ?_⟩
  · exact h.sharpen hi f (fun q ↦ (bound q x).ordinary hx)
  · exact h.sharpen hi g (fun q ↦ (bound q x).regular hx)
  · have ht := h.sharpen hi (fun a b ↦ (f a b - g a b) ∘ S.slow.boxMap x)
      (fun q ↦ (bound q x).tail hx)
    refine (ht.mono ?_).congr (Ev.all (Eventually.of_forall fun _ ↦ sub_sub_sub_comm _ _ _ _))
    exact Dom.refl.congr_right (Ev.all (mul_right_comm _ _ _))

end Body
end Swatch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom
