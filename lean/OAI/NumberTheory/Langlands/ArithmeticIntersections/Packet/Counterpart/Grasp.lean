module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Counterpart.Press
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Counterpart.Splits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Counterpart.SpanBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit.StabilizeBasic

/-!
# Soft height of a pullback to comparison cloth
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Counterpart
open scoped Ac ENNReal Topology
open Set _root_.Filter Station Duet

variable {K : WordKit} {M : Mill} {X Y H : Word}
variable {a : Mat}
variable (T : K.Stabilization)

namespace Arm
variable (u : Arm K M X Y H) (e : H.Placement) (D : M.α → (K.sys H).pred Mat.one)

/-- Numerator in the stabilization contains its base; it must be apart
from the passive wire. -/
structure Live (x : T.space.pred a) : Prop where
  base : rep a (T.put (e.pull u.f) u.base) ≤ x
  absent : Absent T x (e.pull u.g)

/-- Pullback as in `Sleeve.grab`, now in the stabilization. -/
def grasp (x : T.space.pred a) (i) :=
  rep a (T.put e (D i)) ⊓ (x ⊔ rep a (T.put (e.pull u.g) (u.aux i)))

theorem live_put (x : (K.sys X).pred a) (hx : rep a u.raw.base ≤ x) :
    u.Live T e (T.put (e.pull u.f) x) := by
  refine ⟨?_, _, (e.pull u.f).local_range, T.supports_put _ _, disjoint_left.mpr ?_⟩
  · rw [← hom_rep]
    exact (T.put _).mono hx
  · rintro _ ⟨i, rfl⟩ ⟨j, h⟩
    exact u.sep i j (e.injective h.symm)

theorem grasp_put (x : (K.sys X).pred a) (i) :
    u.grasp T e D (T.put (e.pull u.f) x) i = T.put e (u.raw.grab D x i) := by
  rw [grasp, Sleeve.grab, Sleeve.amp, RawPP.Hom.app_inf, hom_rep, RawPP.Hom.app_sup, hom_rep,
    ← T.put_cyl, ← T.put_cyl]
  rfl

structure Hush (g : K.Height) : Prop where
  flat : g X u.base = 0
  cap : ∀ᶠ i in M.l, ∃ C : Cap g Y, u.aux i = C.cell ∧ 1 - C.scale = u.rate * M.m i

end Arm

variable {T}

theorem Mill.Close.press_match {S : Space} (g : S.Gauge) {c : ℝ} (hc : 0 ≤ c)
    {f k : M.α → S.pred a} (h : M.Close f k) :
    M.pos.Match (fun i => press g c (f i)) (fun i => press g c (k i)) := by
  unfold Mill.Close at h
  constructor <;>
    refine (h.const_mul hc).transfer (Eventually.of_forall fun i => ?_) <;>
    linarith [(abs_le.mp (press_dist g hc (f i) (k i))).1, (abs_le.mp (press_dist g hc (f i) (k i))).2]

theorem Mill.Close.put {f k : M.α → (K.sys X).pred a}
    (h : M.Close f k) (T : K.Stabilization) (e : X.Placement) :
    M.Close (fun i => T.put e (f i)) (fun i => T.put e (k i)) := by
  simpa [Mill.Close, T.dist_put] using h

theorem put_flat {g : K.Height} {x : (K.sys X).pred a}
    (hx : g X x = 0) (T : K.Stabilization) (e : X.Placement) : T.gauge g (T.put e x) = 0 :=
  nonpos_iff_eq_zero.mp ((T.upper g e x).trans hx.le)

namespace Arm
variable {u : Arm K M X Y H} {g : K.Height} {e : H.Placement}
  {D : M.α → (K.sys H).pred Mat.one}

theorem Live.bill {x : T.space.pred a} (h : u.Live T e x)
    (q : u.Hush g) (p : u.raw.Fit D) (d : ∀ᶠ i in M.l, g H (D i) = 0)
    {c : ℝ} (hc : 0 ≤ c) :
    M.pos.Match (fun i => press (T.gauge g) c (u.grasp T e D x i))
      (fun i => (u.rate * press (T.gauge g) c x) * M.m i) := by
  let b := T.gauge g
  let amp i := x ⊔ rep a (T.put (e.pull u.g) (u.aux i))
  let den i := rep a (T.put e (u.raw.hem i))
  let cloth i := rep a (T.put e (D i))
  have da i : den i ≤ amp i := by
    unfold den amp
    rw [Sleeve.hem, RawPP.Hom.app_sup, rep_sup]
    exact sup_le_sup
      (by change rep a (T.put e (K.cyl u.f u.base)) ≤ _; rw [T.put_cyl]; exact h.base)
      (by rw [← T.put_cyl]; exact le_rfl)
  have covers : M.Close (fun i => cloth i ⊔ den i) (fun _ => ⊤) := by
    simpa [cloth, den, rep_sup, rep_top] using (p.dense.put T e).replicate a
  have restore : M.Close (fun i => u.grasp T e D x i ⊔ den i) amp := by
    change M.Close (fun i => cloth i ⊓ amp i ⊔ den i) amp
    have eq i : (cloth i ⊔ den i) ⊓ amp i = cloth i ⊓ amp i ⊔ den i :=
      by rw [sup_comm, sup_inf_assoc_of_le _ (da i), sup_comm]
    simpa [eq] using covers.inf (Mill.Close.refl (x := amp))
  have via : M.pos.Match (fun i => press b c (u.grasp T e D x i))
      (fun i => press b c (amp i)) := by
    constructor
    · refine M.pos.of_eventually ?_
      filter_upwards [d] with i z
      change press _ _ (cloth i ⊓ amp i) ≤ _
      rw [inf_comm]
      exact (press_vs_flat b hc _ (flat_rep b (put_flat z _ _) a)).2
    · refine (restore.press_match b hc).2.trans (M.pos.of_eventually ?_)
      filter_upwards [q.cap] with i z
      obtain ⟨C, ex, _⟩ := z
      have hx : g Y (u.aux i) = 0 := ex ▸ C.flat
      have hd : g H (u.raw.hem i) = 0 :=
        flat_add (flat_cyl q.flat _) (flat_cyl hx _)
      exact (press_vs_flat b hc _ (flat_rep b (put_flat hd _ _) a)).1
  refine via.trans (M.pos.of_eventuallyEq ?_)
  filter_upwards [q.cap] with i z
  obtain ⟨C, ex, r⟩ := z
  change press (T.gauge g) c (x ⊔ rep a (T.put _ (u.aux i))) = _
  rw [ex, passive T _ C hc h.absent, r]
  ring

end Arm
end Counterpart
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
