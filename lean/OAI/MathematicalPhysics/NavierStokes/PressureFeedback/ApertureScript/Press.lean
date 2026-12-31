module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Renderer
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stamp
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Shell
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.AnalyticPadding
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Statement
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ActiveTimeNeighborhoods
import OAI.Analysis.AsymptoticField.ElemBasic
import OAI.Analysis.AsymptoticField.DifferentiatedBounds
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Schedule

/-!
# Billing a tilted island (Paper III §§RP, RQ)

After aperture play. We use a script through:

* its lane/beat/probe addresses;
* its bias and density charges at probe-slot scale;
* the local column payout formula (per unit launch square);
* an optional transmission, through earlier clearance.

We use a single press to print many lanes (and many waves).
Slot stress here is in units of squared wavelength;
to sell a stress increment at the probe slot for this desk, charge
the dial the inverse squared wavelength. Bias just uses the original
unit. Sales are additive (see `Portfolio`).
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ApertureScript

open Analysis.AsymptoticField Set Orr LeadingFrame NonlinearStack MovingDomain StressInverse Motor
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

structure Press {I : Type} [Fintype I] [DecidableEq I]
    (w : World I) (J n : ℕ) where
  c : Script n
  a : Angles I n
  B : Banner I J
  isle : Isle w J
  clock : Slot J
  slot : Slot J
  land : Fin n → Set AsymptoticVector3
  hot : Fin n → Set AsymptoticVector3
  seat : Fin n → AsymptoticVector3 → Seat
  send : AsymptoticVector3 → Route

namespace Press

variable {I : Type} [Fintype I] [DecidableEq I] {n J : ℕ}
  {w : World I} {p : Press w J n}

variable (p)

abbrev lane := p.c.lane
abbrev ell := p.B.ell p.slot.castSucc

/-- Static obligations with both slots playing. -/
structure Good : Prop where
  world : w.OK
  W : p.B.W = w.W
  op : OpenRep w.W
  inset : MovingDomain.Inset w.W p.B.core
  ell : 0 < p.ell
  plays : p.c.Plays p.a p.B p.isle p.clock p.slot
  subset (i) : p.land i ⊆ w.W
  market (i) : Market (p.land i) (p.hot i) (p.lane i).room
  facts : ∃ l t, p.isle.Facts p.B l t p.slot
  book : ∀ x ∈ w.W, p.isle.Book p.slot x p.B
  returns : Returns p.isle p.slot (p.c.heard p.a) p.c p.land p.seat p.send

variable {p}

/-! ## Billing formula -/

/-- Unit probe trace before the press's possible transmission step. -/
abbrev tone (p : Press w J n) (x : AsymptoticVector3) (i : Fin n) (b j : 𝓡) :=
  (p.seat i x).probe ((p.lane i).rate b x) (p.c.mesh.slope j)

/-- Payout before charging launch amplitude. -/
def tag (p : Press w J n) (x : AsymptoticVector3) (i : Fin n) (b j : 𝓡) :=
  (1 - p.c.α * p.c.mesh.slope j) ^ 2 • p.send x (p.tone x i b j)

def trail (p : Press w J n) (x : AsymptoticVector3) (i : Fin n) (weights : 𝓡 → 𝓡 → 𝓡) (t : 𝓡) :=
  isum 0 (p.lane i).top fun b => isum (-p.c.mesh.J) p.c.mesh.J fun j =>
    (p.c.mesh.width j * weights b j) • p.send x (p.tone x i b j) t

namespace Good

variable (h : p.Good)
include h

lemma mem {x} (hx : x ∈ w.W) (θ) : (x, θ) ∈ p.B.S :=
  ⟨h.W.symm ▸ hx, trivial⟩

theorem quote {x : AsymptoticVector3} (hx : x ∈ w.W) {q : Knurl I}
    {v : Fin n → 𝓡 → 𝓡 → 𝓡}
    (hq : p.B.Nice q)
    (hat : ∀ i b j (θ : I → 𝓡), (b, j) ∈ p.c.grid i →
      p.c.atom p.a (.probe i b j) 0 (x, θ) ≠ 0 →
      q (x, θ) = v i b j ∧ (v i b j ≠ 0 → x ∈ p.land i)) :
    ∀ t ∈ w.U,
      w.draw (p.isle.blast p.slot q) (t, x) = ∑ i, p.trail x i
        (fun b j => v i b j * p.c.ε * p.c.fog i b j x ^ 2) t := by
  have hp := h.plays
  obtain ⟨_, _, em⟩ := hp.sings
  have hc : p.c.Checks p.a p.isle p.slot x (fun θ => q (x, θ)) v (p.tag x) := by
    refine ⟨fun _ => congrFun hp.wave _,
      hq.reg.ni.comp ((NearlyInternalOn.const x).prod NearlyInternalOn.id)
        (fun θ _ => h.mem hx θ), ?_⟩
    intro i b j θ hbj hump hne
    obtain ⟨e, hl⟩ := hat i b j θ hbj hne
    refine ⟨e, fun hn => h.returns i b j x (hl hn) θ ⟨hbj, ?_⟩ hump⟩
    rw [((em.ward (h.mem hx θ)).fold hbj).higher (by decide : 0 < 7) (by decide) hne]
    exact one_ne_zero
  intro t ht
  rw [w.draw_apply _ hx]
  refine ((h.book x hx).collect hq
    (em.billing (h.W.symm ▸ hx) (h.book x hx) hc) 0 ht).trans ?_
  refine Finset.sum_congr rfl fun i _ => isum_congr fun b _ => isum_congr fun j hj => ?_
  rw [tag, Pi.smul_apply, smul_smul]
  congr 1
  have hn : 1 - p.c.α * p.c.mesh.slope j ≠ 0 :=
    sub_ne_zero.mpr fun e => (h.plays.legal.tilt j hj).ne (e ▸ norm_one)
  rw [mul_assoc, ← mul_pow, Script.mist, mul_right_comm (_ / _),
    div_mul_cancel₀ _ hn, mul_pow, sq_csqrt (mul_pos h.plays.legal.bias h.plays.legal.step).le]
  simp only [Mesh.width, h.plays.legal.linear]
  ring

/-- Unscaled probe bias, when apertures only on land. -/
theorem bias
    (hl : ∀ i, Confined (p.land i) (p.lane i).room)
    {x : AsymptoticVector3} (hx : x ∈ w.W) {t} (ht : t ∈ w.U) :
    w.draw (p.isle.offer p.slot 0) (t, x) =
      ∑ i, p.trail x i (fun b j => p.c.ε * p.c.fog i b j x ^ 2) t := by
  obtain ⟨_, _, f⟩ := h.facts
  rw [f.offer_zero]
  refine (h.quote (v := fun _ _ _ => 1) hx
    (Banner.Ratchet.one (i := p.slot)).toNice ?_ t ht).trans
      (by simp only [one_mul])
  intro i b j θ _ hn
  refine ⟨rfl, fun _ => hl i x ?_⟩
  rw [(h.plays.legal.lane i x).higher (by decide : 0 < 64) le_rfl]
  · exact one_ne_zero
  · intro he
    exact hn (by simp [Script.atom, Script.probe, Script.base, he])

end Good

/-! ## The desk -/

variable [Params] {d : ProbeBudget} {fee : Slot J → ℝ}

def deskCaps (d : ProbeBudget) := {v | ‖cap d.tier.H d.tier.payZ v‖ ≤ 1}

/-- Density allowance, all lanes. -/
abbrev tab (d : ProbeBudget) := d.tier.fee 354 354 701

/-- Ready to make sales at this desk. -/
structure Open (p : Press w J n) (d : ProbeBudget) (fee : Slot J → ℝ) : Prop extends p.Good where
  time : w.U = d.U
  caps : p.B.xdirs ⊆ deskCaps d
  speed : ‖p.c.ε‖⁻¹ * tab d / ‖p.ell‖ ^ 2 ≤ fee p.slot

private lemma tab_nn (d : ProbeBudget) : 0 ≤ tab d := (Real.exp_pos _).le

abbrev Sells [HarmonicTransfer.Return.Baseline]
    (p : Press w J n) (d : ProbeBudget) (fee : Slot J → ℝ) :=
  p.isle.Sells p.B {p.slot} d fee

namespace Open

variable (o : p.Open d fee)
include o

theorem portfolio : p.isle.Portfolio p.B {p.slot} fee where
  facts := by simpa using o.facts
  paid i hi := by
    have := tab_nn d
    rw [Finset.mem_singleton.mp hi]
    exact le_trans (by positivity) o.speed

variable [HarmonicTransfer.Return.Baseline] [StressInverse.Law] (hd : d.World)
include hd

/-- Selling the response, in probe-slot units. -/
private lemma response {η} (hr : p.B.Ratchet p.slot η)
    (hc : ∀ z ∈ p.B.S, ‖η z‖ ≤ fee p.slot) :
    p.Sells d fee (w.draw (p.ell ^ 2 • p.isle.reply p.slot η)) := by
  obtain ⟨_, _, f⟩ := o.facts
  have hs := (f.reply hr (fun z hz =>
    (hc z hz).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))).loc
  have hp := o.world.reg_padM (s := p.B.staff w) o.op o.inset (fun i j => (hs i j).2)
  have hv : RegularOn (w.draw (p.ell ^ 2 • p.isle.reply p.slot η)) d.D := by
    rw [map_smul]
    exact (RegularOn.const _).smul (hp.comp
      (RegularOn.id.fst.prod (RegularOn.id.snd.prod (.const 0)))
      fun _ hz => ⟨o.time.ge (hd.time hz), trivial⟩)
  refine ⟨hv, fun _ => η, ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_singleton.mp hi]
    exact ⟨hr, hc⟩
  rw [Isle.returnLot, Finset.sum_singleton]
  refine Carry.covered hd.office hv ?_
  rw [sub_self]
  exact .zero hd.office (by norm_num)

/-- Dial addressing, using the probe tag and cancelling the launch square. -/
private theorem print {f : Script.Density n}
    (hf : p.c.GridCost p.B (p.c.onGrid f) (tab d))
    (hl : ∀ x ∈ w.W, ∀ i b j, (b, j) ∈ p.c.grid i → p.c.onGrid f i b j x ≠ 0 →
      x ∈ p.land i ∧ p.c.fog i b j x = 1) :
    ∃ V, p.Sells d fee (w.draw V) ∧ ∀ x ∈ w.W, ∀ t ∈ w.U,
      w.draw V (t, x) =
        ∑ i, p.trail x i (fun b j => p.c.onGrid f i b j x) t := by
  obtain ⟨_, _, em⟩ := o.plays.sings
  have s := em.sends hf (tab_nn d) p.ell
  let η := fun z : Venue I => p.c.issue p.a f p.ell z.1 z.2
  have hr : p.B.Ratchet p.slot η := o.plays.slot ▸ s.ratchet
  refine ⟨_, o.response hd hr ?_, ?_⟩
  · intro z hz
    refine (s.price z hz).trans (le_trans ?_ o.speed)
    rw [norm_inv, norm_mul, norm_pow, mul_inv, mul_assoc, div_eq_inv_mul]
  intro x hx t ht
  obtain ⟨_, _, h⟩ := o.facts
  rw [← h.reply_smul hr, Isle.reply, ite_eq_left o.plays.weak]
  refine (o.quote (v := fun i b j => p.c.ε⁻¹ * p.c.onGrid f i b j x)
    hx (hr.smul _).toNice ?_ t ht).trans ?_
  · intro i b j θ hbj hn
    refine ⟨?_, fun ne => (hl x hx i b j hbj (right_ne_zero_of_mul ne)).1⟩
    unfold η
    rw [Pi.smul_apply, smul_eq_mul, s.tag (o.mem hx θ) hbj hn,
      mul_inv, mul_assoc, mul_inv_cancel_left₀ (pow_ne_zero _ o.ell.ne')]
  refine Finset.sum_congr rfl fun i _ => isum_congr fun b hb => isum_congr fun j hj => ?_
  dsimp only
  rw [mul_right_comm _ _ p.c.ε, inv_mul_cancel₀ o.plays.legal.bias.ne', one_mul]
  by_cases hz : p.c.onGrid f i b j x = 0
  · rw [hz, zero_mul]
  rw [(hl x hx i b j ⟨hb, hj⟩ hz).2, one_pow, mul_one]

end Open

/-! ## Supply -/

abbrev Liquid := AsymptoticVector3 → 𝓡 → 𝓡 → 𝓡

/-- Per-lane supply adapted for script printing. -/
structure Bottle (p : Press w J n) (d : ProbeBudget) (i : Fin n) (f : Liquid) : Prop where
  volume : ∃ licenses cost, Supply (lot d (p.land i)) (p.lane i).keys licenses f cost ∧ cost ≤ tab d
  ok : (lot d (p.land i)).OK
  silent : ∀ x ∈ p.land i, x ∉ p.hot i → f x = 0
  window : ∀ x ∈ p.land i, ∀ b ∈ (p.lane i).keys, ∀ r, f x b r ≠ 0 →
    (p.lane i).window 0 b r x = 1

structure Covers (p : Press w J n) (i : Fin n) (beats : AsymptoticVector3 → Beats)
    (licenses : AsymptoticVector3 → 𝓡 → Set 𝓡) : Prop where
  match_ : (p.lane i).beats = beats
  width : ∀ x ∈ p.land i, ∀ b ∈ (beats 0).keys, ∀ r ∈ licenses x b,
    |(r - (p.lane i).peak b x) / (p.lane i).width b x| ≤ 1 / 4

variable {i : Fin n} {f : Liquid}

theorem Covers.bottle {beats licenses cost}
    (h : p.Covers i beats licenses) (ok : (lot d (p.land i)).OK)
    (hv : Supply (lot d (p.land i)) (beats 0).keys licenses f cost) (hc : cost ≤ tab d)
    (silent : ∀ x ∈ p.land i, x ∉ p.hot i → f x = 0) :
    p.Bottle d i f := by
  obtain ⟨rfl, h⟩ := h
  exact ⟨⟨_, _, hv, hc⟩, ok, silent, fun x hx b hb r hr =>
    bell_one _ (h x hx b hb r (not_not.mp fun hn => hr (hv.license x hx b hb r hn)))⟩

open Classical in
private def parcel (p : Press w J n) (i : Fin n) (f : Liquid) : Script.Density n :=
  fun k b r x => if k = i ∧ x ∈ p.land i then f x b r else 0

omit [Params] in
private lemma parcel_eq {k : Fin n} {b r x} (hn : parcel p i f k b r x ≠ 0) :
    k = i ∧ x ∈ p.land i ∧ f x b r ≠ 0 := by
  unfold parcel at hn
  split at hn
  · rename_i h; exact ⟨h.1, h.2, hn⟩
  · contradiction

private lemma Bottle.cost (h : p.Open d fee) (hf : p.Bottle d i f) :
    p.c.GridCost p.B (p.c.onGrid (parcel p i f)) (tab d) := by
  have hc := tab_nn d
  obtain ⟨_, _, hv, hcost⟩ := hf.volume
  refine Script.seal_cost (land := p.land) (fun k => ?_) hc
  refine ⟨(h.market k).open_, ?_, ?_, ?_⟩
  · obtain ⟨U, ho, hu, hz⟩ := (h.market k).cover
    refine ⟨U, ho, eq_univ_of_forall hu, ?_⟩
    intro b _ j _ x hx
    by_contra hn
    obtain ⟨rfl, xl, ne⟩ := parcel_eq hn
    exact ne (by rw [hf.silent x xl (hz x hx)]; rfl)
  · by_cases he : k = i
    · subst k
      refine (hv.ni.comp (NearlyInternalOn.id.fst.prod
        (NearlyInternalOn.id.snd.fst.prod
          (p.c.mesh.ni_slope.comp NearlyInternalOn.id.snd.snd (fun _ hz => hz.2.2))))
        (fun _ hz => ⟨hz.1, hz.2.1, trivial⟩)).congr ?_
      exact fun _ hz => ite_eq_left ⟨rfl, hz.1⟩
    exact (NearlyInternalOn.const 0).congr fun _ _ => ite_eq_right (fun e => he e.1)
  intro b hb j _
  by_cases he : k = i
  · subst k
    have paid : MovingDomain.LineExtensionBound (lot d (p.land i))
      (p.c.onGrid (parcel p i f) i b j) (tab d) :=
      ((hv.lanes b hb _).mono hcost).congr fun _ hx => ite_eq_left ⟨rfl, hx⟩
    exact ⟨paid.reg hf.ok, fun x hx =>
      (paid.cjet_cap hf.ok (cap_linear ..) hx).mono_set h.caps⟩
  rw [show p.c.onGrid (parcel p i f) k b j = fun _ => 0 from
    funext fun _ => ite_eq_right (fun e => he e.1)]
  exact ⟨.const _, fun _ _ => (JetBound.const 0).mono (by simpa)⟩

omit [Params] in
@[simp] lemma trail_zero (p : Press w J n) (x i t) :
    p.trail x i (fun _ _ => 0) t = 0 := by
  simp [trail]

variable [HarmonicTransfer.Return.Baseline] [StressInverse.Law]

/-- Printing a lane. `Sells` promises its regularity and a transaction. -/
theorem Open.solo (h : p.Open d fee) (hd : d.World) (hf : p.Bottle d i f) :
    ∃ T, p.Sells d fee T ∧ ∀ x t, t ∈ d.U →
      (x ∈ p.land i →
        T (t, x) = p.trail x i (fun b j => f x b (p.c.mesh.slope j)) t) ∧
      (x ∉ p.hot i → T (t, x) = 0) := by
  have hl : ∀ x ∈ w.W, ∀ k b j, (b, j) ∈ p.c.grid k →
      p.c.onGrid (parcel p i f) k b j x ≠ 0 → x ∈ p.land k ∧ p.c.fog k b j x = 1 := by
    intro x _ k b j hbj hn
    obtain ⟨rfl, hx, ne⟩ := parcel_eq hn
    have hot : x ∈ p.hot k :=
      not_not.mp fun nh => ne (by rw [hf.silent x hx nh]; rfl)
    refine ⟨hx, ?_⟩
    rw [Script.fog, (h.market k).full x hot, one_mul, hf.window x hx b hbj.1 _ ne]
  obtain ⟨V, hv, ha⟩ := h.print hd (hf.cost h) hl
  refine ⟨_, hv, ?_⟩
  rw [← h.time]
  intro x t ht
  by_cases hx : x ∈ w.W
  · rw [ha x hx t ht, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · by_cases xl : x ∈ p.land i
      · simp only [Script.onGrid, parcel, xl, and_self, ↓reduceIte]
        exact ⟨fun _ => trivial, fun hn => by rw [hf.silent x xl hn]; exact trail_zero ..⟩
      simp [Script.onGrid, parcel, xl]
    intro k _ hki
    simp [Script.onGrid, parcel, hki]
  exact ⟨fun xl => (hx (h.subset i xl)).elim, fun _ => w.draw_of_notMem _ hx⟩

theorem Open.direct (h : p.Open d fee) (hd : d.World) (hf : p.Bottle d i f)
    (e : p.send = fun _ => id) {beats} (eb : (p.lane i).beats = beats) :
    ∃ T, p.Sells d fee T ∧ ∀ x t, t ∈ d.U →
      (x ∈ p.land i → T (t, x) = rise (p.seat i) p.c.mesh beats f (t, x)) ∧
      (x ∉ p.hot i → T (t, x) = 0) := by
  subst beats
  have q := h.solo hd hf
  simp only [trail, e] at q
  exact q

end Press
end PressureFeedback.ApertureScript

end

end OAI.MathematicalPhysics.NavierStokes
