module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitExecution
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotBall
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSaturation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotUniform

-- internal

/-!
# Priced tapes

Algebra; compare also the `Fit` bounds. Here:

* `TPays`, `TSimilar`, `TPlots` toolbox.
* Algebra for `TraceOK`, `TapeOK`; improve costs via `renew` (from
  better `TrPays`, `TPays`).
* `TraceOK.ball`, `TapeOK.ball`: power balls at a given cap, exponent
  = minus cost. With uniform bounds, power-ball plotting amounts to
  `TrPlots`, `TPlots`, respectively.
* `TapeOK.piBall`: family version, testing indices satisfying predicate
  D (use `fun _ => True` if no restriction). Requires D saturated
  to assemble plots, its complement saturated to infer saturation of
  `piBall`.
* Sync toolbox, including transport through a step (`SyncStep.give_tape`).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

section
namespace Scale
open Fifth

variable {K : Scale} {a c d : ℝ} {f g f' g' : ℋ Tape} {r : ℋ ℝ}
  {m : PlotKind}

namespace TPays

theorem mono (hf : K.TPays c f) (h : d ≤ c) : K.TPays d f := fun i => (hf i).mono h

theorem close (h : ∀ b < c, K.TPays b f) : K.TPays c f :=
  fun i => .close fun b hb => h b hb i

theorem congr (hf : K.TPays c f) (h : Ev (f = g)) : K.TPays c g :=
  fun i => (hf i).congr (h.mono fun e => congrFun e _)

theorem zero : K.TPays c 0 := fun _ => .zero

theorem add (hf : K.TPays c f) (hg : K.TPays c g) : K.TPays c (f + g) :=
  fun i => (hf i).add (hg i)

theorem sub (hf : K.TPays c f) (hg : K.TPays c g) : K.TPays c (f - g) :=
  fun i => (hf i).sub (hg i)

theorem neg (hf : K.TPays c f) : K.TPays c (-f) := fun i => (hf i).neg

-- Explicit `Pi.smul_apply` (also below) to avoid costly defeq.

theorem smul (hf : K.TPays c f) (hr : K.Bd a r) : K.TPays (c - a) (r • f) :=
  fun i => by simp only [Pi.smul_apply]; exact (hf i).smul hr

theorem smul_zero (hf : K.TPays c f) (hr : K.Bd 0 r) : K.TPays c (r • f) :=
  fun i => by simp only [Pi.smul_apply]; exact (hf i).smul_zero hr

theorem pcoeff {u : ℋ (ℝ → Tape)}
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → K.TPays c (u t)) (j : ℋ ℤ) :
    K.TPays c (K.pcoeff m u j) := fun i => by
  simp only [Scale.pcoeff, Finset.sum_apply, Pi.smul_apply]
  exact TrPays.pcoeff (u := fun t => u t i) (fun t ht => h t ht i) j

end TPays

namespace TSimilar

theorem refl : K.TSimilar f f := fun _ => .refl

theorem symm (h : K.TSimilar f g) : K.TSimilar g f := fun i => (h i).symm

theorem trans (h : K.TSimilar f g) (k : K.TSimilar g f') : K.TSimilar f f' :=
  fun i => (h i).trans (k i)

theorem of_eq (h : Ev (f = g)) : K.TSimilar f g :=
  fun _ => .of_eq (h.mono fun e => congrFun e _)

theorem congr (h : K.TSimilar f g) (hf : Ev (f = f')) (hg : Ev (g = g')) :
    K.TSimilar f' g' :=
  (of_eq hf).symm.trans (h.trans (of_eq hg))

theorem pays (h : K.TSimilar f g) (c : ℝ) : K.TPays c (f - g) :=
  fun i => (h i).vanish.pays _

theorem of_pays (h : ∀ c, K.TPays c (f - g)) : K.TSimilar f g :=
  fun i => TrVanish.of_pays fun c => h c i

theorem add (h : K.TSimilar f f') (k : K.TSimilar g g') :
    K.TSimilar (f + g) (f' + g') :=
  fun i => (h i).add (k i)

theorem sub (h : K.TSimilar f f') (k : K.TSimilar g g') :
    K.TSimilar (f - g) (f' - g') :=
  fun i => (h i).sub (k i)

theorem smul (h : K.TSimilar f g) (hr : K.Modt r) :
    K.TSimilar (r • f) (r • g) :=
  fun i => by simp only [Pi.smul_apply]; exact (h i).smul hr

theorem through (h : K.TSimilar f g) (n : ℋ ℤ) : K.TThrough n f g :=
  fun i _ => h i

theorem pcoeff {u v : ℋ (ℝ → Tape)}
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → K.TSimilar (u t) (v t)) (j : ℋ ℤ) :
    K.TSimilar (K.pcoeff m u j) (K.pcoeff m v j) := fun i => by
  simp only [Scale.pcoeff, Finset.sum_apply, Pi.smul_apply]
  exact TrSimilar.pcoeff (u := fun t => u t i) (v := fun t => v t i) (fun t ht => h t ht i) j

end TSimilar

theorem TPays.of_similar (hf : K.TPays c f) (h : K.TSimilar f g) :
    K.TPays c g := fun i => (hf i).of_similar (h i)

namespace TPlots

variable {u v : ℋ (ℝ → Tape)}

theorem of_similar (hu : K.TPlots m u)
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → K.TSimilar (u t) (v t)) :
    K.TPlots m v := fun i => (hu i).of_similar (fun t ht => h t ht i)

theorem congr (hu : K.TPlots m u) (h : ∀ t : ℋ ℝ, K.PlotDom m t → Ev (u t = v t)) :
    K.TPlots m v := hu.of_similar fun t ht => .of_eq (h t ht)

theorem const (hf : K.TPays c f) : K.TPlots m (fun _ => f) := fun i => .const (hf i)

theorem zero : K.TPlots m (fun _ => 0) := fun _ => .zero

theorem add (hu : K.TPlots m u) (hv : K.TPlots m v) :
    K.TPlots m (fun t => u t + v t) :=
  fun i => (hu i).add (hv i)

theorem sub (hu : K.TPlots m u) (hv : K.TPlots m v) :
    K.TPlots m (fun t => u t - v t) :=
  fun i => (hu i).sub (hv i)

theorem smul (hu : K.TPlots m u) {w : ℋ (ℝ → ℝ)} (hw : K.Plot m w) :
    K.TPlots m (fun t => w t • u t) :=
  fun i => by simp only [Pi.smul_apply]; exact (hu i).smul hw

end TPlots

theorem TPaysThrough.congr {n : ℋ ℤ} (hf : K.TPaysThrough n c f) (h : Ev (f = g)) :
    K.TPaysThrough n c g :=
  fun i hi => (hf i hi).congr (h.mono fun e => congrFun e _)

end Scale
end

section
namespace Fifth

open Ep (K)
variable [Epoch] {x x' c c' a : ℝ} {m : PlotKind} {r : ℋ ℝ}

namespace TraceOK

variable {f g : ℋ HTrace}

theorem mono (hf : TraceOK x c f) (hx : x ≤ x') (hc : c' ≤ c) : TraceOK x' c' f :=
  ⟨hf.safe.mono (sub_le_sub_right hx _) hc, hf.real⟩

theorem congr (hf : TraceOK x c f) (h : Ev (f = g)) : TraceOK x c g :=
  ⟨hf.safe.congr h, hf.real.congr h⟩

theorem pays (hf : TraceOK x c f) : K.TrPays c f := hf.safe.pays

theorem renew (hf : TraceOK x c f) (h : K.TrPays c' f) : TraceOK x c' f :=
  ⟨hf.safe.renew h, hf.real⟩

theorem of_similar (hf : TraceOK x c f) (hg : TraceOK x' c' g) (h : K.TrSimilar f g) :
    TraceOK x c g :=
  ⟨hf.safe.of_similar hg.safe h, hg.real⟩

theorem close (h : ∀ b < c, TraceOK x b f) : TraceOK x c f :=
  (h _ (sub_lt_self c one_pos)).renew (.close fun b hb => (h b hb).pays)

theorem zero : TraceOK x c 0 := ⟨.zero, .zero⟩

theorem add (hf : TraceOK x c f) (hg : TraceOK x c g) : TraceOK x c (f + g) :=
  ⟨hf.safe.add hg.safe, hf.real.add hg.real⟩

theorem sub (hf : TraceOK x c f) (hg : TraceOK x c g) : TraceOK x c (f - g) :=
  ⟨hf.safe.sub hg.safe, hf.real.sub hg.real⟩

theorem neg (hf : TraceOK x c f) : TraceOK x c (-f) := ⟨hf.safe.neg, hf.real.neg⟩

theorem smul (hf : TraceOK x c f) (hr : K.Bd a r) :
    TraceOK x (c - a) (r • f) :=
  ⟨hf.safe.smul hr, hf.real.smul hr.modt⟩

theorem smul_zero (hf : TraceOK x c f) (hr : K.Bd 0 r) :
    TraceOK x c (r • f) := by simpa only [sub_zero] using hf.smul hr

theorem pcoeff {u : ℋ (ℝ → HTrace)}
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → TraceOK x c (u t)) (j : ℋ ℤ) :
    TraceOK x c (K.pcoeff m u j) :=
  ⟨.pcoeff (fun t ht => (h t ht).safe) _, .pcoeff (fun t ht => (h t ht).real) _⟩

theorem sat (x c : ℝ) : Sat (TraceOK x c) :=
  ((Ep.sat_safe (x - Ep.a) c).and K.sat_trReal).iff fun _ =>
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.safe, h.real⟩⟩

@[expose]
def ball (x : ℝ) : PowerBall K HTrace where
  Bd a := TraceOK x (-a)
  zero := zero
  add := add
  smul hr hf := by rw [neg_add_rev, ← sub_eq_add_neg]; exact hf.smul hr
  mono hf h := hf.mono le_rfl (neg_le_neg h)
  congr := congr

theorem ball_sat : (ball x).IsSat := fun _ => sat _ _

theorem handles : (ball x).HandlesPCoeff := fun _ _ _ h j => pcoeff h j

theorem bd (hf : TraceOK x c f) : (ball x).Bd (-c) f := hf.mono le_rfl (neg_neg c).le

theorem of_bd (hf : (ball x).Bd (-c) f) : TraceOK x c f := mono hf le_rfl (neg_neg c).ge

theorem negl_iff (hf : TraceOK x c f) :
    (ball x).Negl f ↔ K.TrVanish f :=
  ⟨fun h => .of_pays fun b => (of_bd (h (-b))).pays,
   fun h _ => hf.renew (h.pays _)⟩

theorem negl_sub_iff (hf : TraceOK x c f) (hg : TraceOK x c g) :
    (ball x).Negl (f - g) ↔ K.TrSimilar f g := (hf.sub hg).negl_iff

variable {u : ℋ (ℝ → HTrace)}

theorem plots (h : (ball x).Plot m u) : K.TrPlots m u := /-impl-/ by
  intro j y
  let L : ℋ (HTrace →ₗ[ℝ] ER.Ten ℂ) :=
    ⟨⟨fun z => z j y, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact (h.map (b := -(-0)) (B' := K.ball _) L (fun _ hz => pays hz j y)).normed

theorem plot (hu : ∀ t : ℋ ℝ, K.PlotDom m t → TraceOK x c (u t))
    (h : K.TrPlots m u) : (ball x).Plot m u := /-impl-/ by
  let L : ℋ (ℤ × X 3 → HTrace →ₗ[ℝ] ER.Ten ℂ) :=
    fun p => ⟨⟨fun z => z p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine PowerBall.plot_of_observer (Sat.const True) L ?_
    (fun t ht => (hu t ht).bd.modt) (fun p _ => h p.1 p.2)
  intro b
  refine ⟨-(-b), ?_⟩
  rintro z ⟨_, hz⟩ h
  exact renew hz (fun j y => h (j, y) trivial)

end TraceOK

namespace TapeOK

variable {f g : ℋ Tape}

theorem mono (hf : TapeOK x c f) (hx : x ≤ x') (hc : c' ≤ c) : TapeOK x' c' f :=
  fun i => (hf i).mono hx hc

theorem pays (hf : TapeOK x c f) : K.TPays c f := fun i => (hf i).pays

theorem renew (hf : TapeOK x c f) (h : K.TPays c' f) : TapeOK x c' f :=
  fun i => (hf i).renew (h i)

theorem of_similar (hf : TapeOK x c f) (hg : TapeOK x' c' g) (h : K.TSimilar f g) :
    TapeOK x c g :=
  fun i => (hf i).of_similar (hg i) (h i)

theorem close (h : ∀ b < c, TapeOK x b f) : TapeOK x c f :=
  fun i => .close fun b hb => h b hb i

theorem congr (hf : TapeOK x c f) (h : Ev (f = g)) : TapeOK x c g :=
  fun i => (hf i).congr (h.mono fun e => congrFun e _)

theorem zero : TapeOK x c 0 := fun _ => .zero

theorem add (hf : TapeOK x c f) (hg : TapeOK x c g) : TapeOK x c (f + g) :=
  fun i => (hf i).add (hg i)

theorem sub (hf : TapeOK x c f) (hg : TapeOK x c g) : TapeOK x c (f - g) :=
  fun i => (hf i).sub (hg i)

theorem neg (hf : TapeOK x c f) : TapeOK x c (-f) := fun i => (hf i).neg

theorem smul (hf : TapeOK x c f) (hr : K.Bd a r) : TapeOK x (c - a) (r • f) :=
  fun i => by simp only [Pi.smul_apply]; exact (hf i).smul hr

theorem smul_zero (hf : TapeOK x c f) (hr : K.Bd 0 r) : TapeOK x c (r • f) :=
  fun i => by simp only [Pi.smul_apply]; exact (hf i).smul_zero hr

theorem pcoeff {u : ℋ (ℝ → Tape)}
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → TapeOK x c (u t)) (j : ℋ ℤ) :
    TapeOK x c (K.pcoeff m u j) := fun i => by
  simp only [Scale.pcoeff, Finset.sum_apply, Pi.smul_apply]
  exact TraceOK.pcoeff (u := fun t => u t i) (fun t ht => h t ht i) j

theorem sat (x c : ℝ) : Sat (TapeOK x c) :=
  Sat.all_seq (R := fun (z : ℋ Tape) (i : ℋ ℤ) => TraceOK x c (z i))
    ((TraceOK.sat x c).comp fun p : Tape × ℤ => p.1 p.2)

@[expose]
def ball (x : ℝ) : PowerBall K Tape where
  Bd a := TapeOK x (-a)
  zero := zero
  add := add
  smul hr hf := by rw [neg_add_rev, ← sub_eq_add_neg]; exact hf.smul hr
  mono hf h := hf.mono le_rfl (neg_le_neg h)
  congr := congr

theorem ball_sat : (ball x).IsSat := fun _ => sat _ _

theorem handles : (ball x).HandlesPCoeff := fun _ _ _ h j => pcoeff h j

theorem bd (hf : TapeOK x c f) : (ball x).Bd (-c) f := hf.mono le_rfl (neg_neg c).le

theorem of_bd (hf : (ball x).Bd (-c) f) : TapeOK x c f := mono hf le_rfl (neg_neg c).ge

theorem negl_sub_iff (hf : TapeOK x c f) (hg : TapeOK x c g) :
    (ball x).Negl (f - g) ↔ K.TSimilar f g :=
  ⟨fun h => .of_pays fun b => (of_bd (h (-b))).pays, fun h _ => (hf.sub hg).renew (h.pays _)⟩

variable {u : ℋ (ℝ → Tape)}

theorem plots (h : (ball x).Plot m u) : K.TPlots m u := /-impl-/
  fun i => TraceOK.plots (h.map (b := 0) (B' := TraceOK.ball x) (LinearMap.proj i)
    (fun _ hz => hz i))

variable {J : ℋ (Type*)} {D : (ℋ J) → Prop}

/-- Power ball of a family, observing only specified indices. -/
@[expose]
def piBall (x : ℝ) (D : (ℋ J) → Prop) : PowerBall K (J → Tape) where
  Bd b z := ∀ i : ℋ J, D i → TapeOK x (-b) (z i)
  zero _ _ := .zero
  add hf hg i hi := (hf i hi).add (hg i hi)
  smul hr hf i hi := by
    rw [neg_add_rev, ← sub_eq_add_neg]
    simp only [Pi.smul_apply]
    exact (hf i hi).smul hr
  mono hf h i hi := (hf i hi).mono le_rfl (neg_le_neg h)
  congr hf h i hi := (hf i hi).congr (h.mono fun e => congrFun e _)

theorem pi_sat (hD : Sat fun i : ℋ J => ¬ D i) : (piBall x D).IsSat := by
  intro a
  let R (z : ℋ (J → Tape)) (i : ℋ J) := D i → TapeOK x (-a) (z i)
  have h := (hD.comp fun p : (J → Tape) × J => p.2).or
    ((sat x (-a)).comp fun p : (J → Tape) × J => p.1 p.2)
  exact Sat.all_seq (R := R) (h.iff fun _ => imp_iff_not_or.symm)

theorem pi_handles : (piBall x D).HandlesPCoeff := by
  intro m a f h j i hi
  simp only [Scale.pcoeff, Finset.sum_apply, Pi.smul_apply]
  exact pcoeff (u := fun t => f t i) (fun t ht => h t ht i hi) j

variable {v : ℋ (ℝ → J → Tape)}

theorem pi_plots (h : (piBall x D).Plot m v) (i : ℋ J) (hi : D i) :
    K.TPlots m (fun t => v t i) := /-impl-/
  plots (h.map (b := 0) (B' := ball x) (LinearMap.proj i) (fun _ hz => hz i hi))

theorem pi_plot (hD : Sat D)
    (hb : ∀ t : ℋ ℝ, K.PlotDom m t → (piBall x D).Bd a (v t))
    (h : ∀ i : ℋ J, D i → K.TPlots m (fun t => v t i)) :
    (piBall x D).Plot m v := /-impl-/ by
  let L : ℋ (J × ℤ × ℤ × X 3 → (J → Tape) →ₗ[ℝ] ER.Ten ℂ) :=
    fun p => ⟨⟨fun z => z p.1 p.2.1 p.2.2.1 p.2.2.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine PowerBall.plot_of_observer (hD.comp Prod.fst) L ?_
    (fun t ht => (hb t ht).modt) (fun p hp => h p.1 hp p.2.1 p.2.2.1 p.2.2.2)
  intro b
  refine ⟨-(-b), ?_⟩
  rintro z ⟨_, hz⟩ h i hi
  exact (hz i hi).renew (fun k j y => h (i, k, j, y) hi)

theorem plot (hu : ∀ t : ℋ ℝ, K.PlotDom m t → TapeOK x c (u t))
    (h : K.TPlots m u) : (ball x).Plot m u := /-impl-/ by
  have h' : (piBall x (J := Unit) (fun _ => True)).Plot m (fun t _ => u t) :=
    pi_plot (Sat.const True) (a := -c)
      (fun t ht _ _ => (hu t ht).bd) (fun _ _ => h)
  exact h'.map (b := 0) (B' := ball x) (LinearMap.proj ()) (fun _ hz => hz _ trivial)

end TapeOK
end Fifth
end

/-! ## Tape sync -/

section
namespace Ep.RefTime.TSync

open Fifth

variable [Epoch] {τ : RefTime} {f g f' g' : ℋ Tape}

theorem of_similar (h : τ.TSync f g) (hf : K.TSimilar f f') (hg : K.TSimilar g g') :
    τ.TSync f' g' :=
  fun i hi => (hf i).symm.trans <| (h i hi).trans (hg _)

theorem congr (h : τ.TSync f g) (hf : Ev (f = f')) (hg : Ev (g = g')) :
    τ.TSync f' g' := h.of_similar (.of_eq hf) (.of_eq hg)

theorem here_iff : here.TSync f g ↔ K.TSimilar f g := by
  simp [TSync, Scale.TSimilar, here, has]

end Ep.RefTime.TSync
end

namespace Fifth
open Ep
variable [Epoch] [Designed] {τ : RefTime} {x y : ℝ} {r r' : ℋ Run} {g : ℋ Gate}

/-- Transport tape agreement through a step. -/
theorem SyncStep.give_tape (h : SyncStep τ g r.lf r'.lf)
    (e : Exec x r) (e' : Exec y r') (hg : OnBoard g)
    (t : ∀ a : ℋ Addr, Ev (a ∈ g.ins) → τ.TSync (r.take (g.consumes a)) (r'.take (g.consumes a)))
    {i : ℋ Addr} (hi : Ev (i ∈ g.links)) :
    τ.TSync (r.give (g.sends i)) (r'.give (g.sends i)) := by
  have output (n : ℋ ℤ) (hp : τ.has (mark (n + g.shift i))) :
      K.TrSimilar (r.output g n i) (r'.output g (n + τ.epochs) i) := by
    refine (e.eqn hg n hi).trans ((h _ _ _ ?_ i hi hp).trans (e'.eqn hg _ hi).symm)
    intro a ha
    have v := hg.consumes ha
    exact ⟨(e.take v _).mono e.cap.2 le_rfl, (e'.take v _).mono e'.cap.2 le_rfl, t a ha n⟩
  intro n hp
  have id (x y z : ℤ) : x-y+z+y = x+z := by rw [add_right_comm, sub_add_cancel]
  simpa only [Run.output, id, sub_add_cancel] using
    output (n - g.shift i) (by simpa only [sub_add_cancel])

end Fifth

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
