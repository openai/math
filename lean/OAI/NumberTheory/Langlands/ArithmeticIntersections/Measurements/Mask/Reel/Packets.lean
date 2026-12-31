module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Reel.Docked.Dock
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Reel.Fit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Canvas.Ready.Seals
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Run.Loads

/-!
The baskets correspond to the paint readings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Reel

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}
variable [Fintype I] [Fintype J] [Fintype W] [Finite L]
variable {r : Config I J W} {t : Tape I L (QpBar p)} {a : Apt N}
variable {rte : Wind.Route} {D : Stage p N (.fixed L)}
variable {X : Reel r t a rte D.c} {w : World D} {B : ℝ}

open World

lemma pulse_eq {c : ℕ → LocalScene p N} (X : Reel r t a rte c) (i k) :
    t.pulse X.page.V i k = (X.x k).G i := by
  unfold Tape.pulse Run.G
  induction t.gauge i using MvPolynomial.induction_on with
  | C _ => rw [MvPolynomial.aeval_C,MvPolynomial.aeval_C]; rfl
  | add _ _ h h' => simp [h,h']
  | mul_X _ _ h => simp [h,X.V_eq]

variable [Engine] [Nontrivial N] [ProfileAPI]

namespace Docked

omit [ProfileAPI] in
lemma fit_pulse (h : X.Docked w B) (hu : D.U = Wind.mix) (i) :
    w.Fit (t.pulse X.page.V i) :=
  fit_poly _ (h.fit_v hu)

lemma dye (h : X.Docked w B) (hu : D.U = Wind.mix) :
    w.Has (fun k => Set.range ((X.x k).dye B)) ↔ X.page.Dyes r a B w := by
  rw [has_range (f := fun k => (X.x k).dye B) (fun z =>
    D.varStep (a.site (Run.mark r z).1) (X.page.U z.1 z.2.1 z.2.2.1)
      ((Run.mark r z).2-B) rte.m) (fun _ _ => rfl)]
  constructor
  · exact fun hk i s j p =>
      ⟨read_step hu (h.ready.u ..) (hk (i,s,j,.inl p)),
       read_step hu (h.ready.u ..) (hk (i,s,j,.inr p))⟩
  · rintro hd ⟨i,s,j,p⟩
    have out : 0 < r.lo s ∨ r.hi s < 0 := by
      cases s <;> simp [Config.lo,Config.hi,X.hr.near_pos]
    refine (h.fit_u hu i s j).step_rails hu rte ?_ (h.rails_u ..) out
    cases p
    · exact (hd ..).1
    · exact (hd ..).2

omit [ProfileAPI] [Engine] [Nontrivial N] in
lemma heads_has :
    w.Has (fun k => Set.range ((X.x k).head B)) ↔
      ∀ i, w.Has (D.varStep (a.site r.point) (X.page.V i) (r.h i-B) rte.m) :=
  has_range _ fun i k => by rw [Stage.varStep,Stage.step,X.V_eq]; rfl

lemma heads (h : X.Docked w B) (hu : D.U = Wind.mix)
    (hk : w.Has (fun k => Set.range ((X.x k).head B))) :
    X.page.Heads r a B w :=
  fun i => read_step hu (h.ready.cv i) (heads_has.mp hk i)

lemma has_heads (h : X.Docked w 0) (hu : D.U = Wind.mix) (hh : X.page.Heads r a 0 w) :
    w.Has (fun k => Set.range ((X.x k).head 0)) :=
  heads_has.mpr fun i => (h.fit_v hu i).better_step hu rte (hh i)
    (by rw [sub_zero]; exact h.ready.better_center i)

lemma special (h : X.Docked w 0) (hu : D.U = Wind.mix) :
    w.Has (fun k => Set.range (X.x k).special) ↔ X.page.Heads r a 0 w := by
  rw [has_range (fun i => D.varStep (a.site r.point) (t.pulse X.page.V i)
    (t.degree i * r.h i) rte.m) (fun i k => by rw [Stage.varStep,Stage.step,X.pulse_eq]; rfl),
    ← h.ready.seals X.ht]
  exact forall_congr' fun i => ⟨read_step hu (h.ready.compact_pulse i),
    fun hp => (h.fit_pulse hu i).better_step hu rte hp (h.ready.seals_center X.ht i)⟩

lemma wet (h : X.Docked w B) (hu : D.U = Wind.mix)
    (hk : w.Has (fun k => (X.x k).wet B)) : X.page.Paint r a B w :=
  Canvas.paint h.ready ((h.dye hu).mp (hk.subset fun _ => Set.subset_union_left))
    (h.heads hu (hk.subset fun _ => Set.subset_union_right))

lemma dry (h : X.Docked w 0) (hu : D.U = Wind.mix) :
    w.Has (fun k => (X.x k).dry) ↔ X.page.Paint r a 0 w := by
  constructor
  · exact fun hk =>
      Canvas.paint h.ready ((h.dye hu).mp (hk.subset fun _ => Set.subset_union_left))
        ((h.special hu).mp (hk.subset fun _ => Set.subset_union_right))
  · exact fun hp => ((h.dye hu).mpr (hp.1.dyes h.ready)).union
      ((h.special hu).mpr (hp.heads h.ready le_rfl))

end Docked

end Reel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
