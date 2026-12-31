module

public import OAI.NumberTheory.Langlands.BlochKato.Sonar
public import OAI.NumberTheory.Langlands.BlochKato.Boiler.Applause
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Engine
import OAI.NumberTheory.Langlands.Mark.Exists

/-!
# Pulpit: stage cut response hypotheses for sonar

Three families of scalar observations at a Cart: visible,
audible and echoed. We assume stage energy source plus raw favored
observables reading these observations on the joint slope bands.

For an echoed reading, a fixed target y has prescribed placement q
in the raw space, serving as a spectator.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Kit

open EN Lab Section ArithmeticIntersections.Packet Mark _root_.MeasureTheory Boiler

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  (K : Kit F)

@[expose] section

/-- Raw observation of a stage ping, on fixed target placement. -/
def Reverb (p : Nat.Primes) (s : ℝ) {U : Lab finiteKit} (q : Place U) (y : State K.X U) : Prop :=
  ∃ w, Favor F w ∧
  ∀ {A : Lab finiteKit} {x : State K.X A} {a}, Still K.free x a →
    ∀ r : Place A, Disjoint r.wires q.wires →
      K.engine.darkPing p s Set.univ x + (K.ray p s).ping (legMeasure G p) x y = w (K.draw r x)

/-- Raw observation of an ordinary reading. -/
def Audible (f : {A : Lab finiteKit} → State K.X A → ℝ) : Prop :=
  ∃ w, Favor F w ∧
  ∀ {A : Lab finiteKit} {x : State K.X A} {a}, Still K.free x a →
    ∀ r : Place A, f x = w (K.draw r x)


structure Pulpit : Prop extends K.engine.Source where
  scan (A : Lab finiteKit) : HS.Trace (K.free A) (K.w 0) 0
  visible (v) : K.Audible (K.engine.spectralPing v)
  audible {p} (hp : p ∈ B.good) {s} (hs : 0 < s) {t} (ht : MeasurableSet t) :
    K.Audible (K.engine.darkPing p s t)
  law {p} (hp : p ∈ B.good) {s} (hs : 0 < s) : (K.ray p s).Law (legMeasure G p)
  relay {p} (hp : p ∈ B.good) {s} (hs : 0 < s)
      {U : Lab finiteKit} (q : Place U) (y) : K.Reverb p s q y

end

variable {K}
  [Cart.FreeAPI] [Fam.SweepAPI] [StabilizeAPI]
  [Fam.AxisAPI] [Fam.RRAPI] [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}]

theorem Pulpit.sonar (c : K.toCart.Valid) (h : K.Pulpit) : K.engine.Sonar := by
  have := c.sound
  have ec {f : {A : Lab finiteKit} → State K.X A → ℝ} (e : K.Audible f) :
      Echo K.free f :=
    let ⟨_,e,r⟩ := e
    echo c e r
  refine ⟨h.toSource, h.scan, sharp c, fun v => ec (h.visible v),
    fun hp _ hs _ ht => ec (h.audible hp hs ht), h.law, ?_⟩

  intro p hp s hs A U x a hx y
  obtain ⟨r⟩ : Nonempty (Place A) := inferInstance
  obtain ⟨t,d⟩ := Place.exists_disjoint A (Local.of_finite r.finite)
  obtain ⟨q,z⟩ := Place.exists_disjoint U (Local.of_finite (r.prod t d.symm).finite)
  obtain ⟨w,e,read⟩ := h.relay hp hs q y
  rw [two_mul]
  refine le_trans (le_of_eq (congrArg₂ (· + ·)
    (read hx r (z.symm.mono_left Set.subset_union_left))
    (read hx t (z.symm.mono_left Set.subset_union_right)))) ?_
  apply le_trans _ (read ((sharp c).double hx) _ z.symm).ge
  rw [c.draw_tens]
  exact e.plus ((still_draw c _).mp hx) ((still_draw c _).mp hx)
    (apart_draw c d.symm) c.sweep

end OAI.NumberTheory.Langlands.BlochKato.Kit
