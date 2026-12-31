module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Beamlet
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.Price.Comparison

/-!
# Shot implementation

Fire with **any** beamlet over a shot's stencil.
At ready shots the beamlet fits the shutter.
Given the fiscal clearing and beamlet existence hypotheses the
resulting hoop is good, for a feed using this heater.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

open LatticeModifications Pair Illum Emission Supply DG Aero

variable [Serre.Available.{0}]
    {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

namespace Air
variable {A : Air g K} {x : Swatch g} {i : A.Pad} (s : Droit) (c : ℚ)

/-- Shot price. -/
abbrev postage (A : Air g K) (i : A.Pad) (t : Shot x) :=
  (A.hub x i).P.price (t.rate s)

variable [Db.Law] {e : A.Spool}

/-- A beamlet of the required stencil, fitting the shutter. -/
structure Mantle (f : Fitment e x i) (t : Shot x) where
  beamlet : Beamlet (A.obj x i) s.d
  stencil : beamlet.s = t.ray.stencil t.n
  safe : beamlet.SafeOn (f.scope c) s.blade

/-! Grammar: `Mantle` parameters, `Mantle s c f t`. -/

variable {v : Vista g K} {slot : ℕ} {s c} {t : Shot x}

omit [Db.Law] in
lemma width {b : Beamlet (A.obj x i) s.d} (h : b.s = t.ray.stencil t.n) (j) :
    b.w (s.blade.grade j) = x.shape.extend (t.width s j) := by
  have eq : x.shape.pack (b.w (s.blade.grade j)) =
      b.s.label (Probe.pt (s.blade.grade j)) :=
    b.calibr.label _
  rw [h,t.ray.stop] at eq
  have k : x.shape.supports (b.w (s.blade.grade j)) :=
    (b.token (s.blade.grade j)).ok.approaches.supports
  rw [Shot.width,← eq,k.extend_pack]

def mantle (f : Fitment e x i) (r : t.Ready s v c slot)
    (b : Beamlet (A.obj x i) s.d) (h : b.s = t.ray.stencil t.n) :
    Mantle s c f t where
  beamlet := b
  stencil := h
  safe j := by
    rw [width h]
    have ok := allowed (A := A) (i := i) f.pin _ (r.light j) (r.fits j)
    exact ⟨ok.live,ok.sel⟩

namespace Mantle
variable {f : Fitment e x i} (m : Mantle s c f t)

abbrev tile := m.beamlet.tile m.safe

lemma tag (j) : (m.tile j).w = x.shape.extend (t.width s j) :=
  width m.stencil j

lemma eligible (r : t.Ready s v c slot) :
    m.beamlet.Eligible s.blade (A.postage s i t) := by
  refine ⟨_,s.high,s.ready,?_⟩
  rw [Beamlet.price,m.stencil,t.ray.route]
  exact ⟨r.paid,(Price.Close.refl _).mono (by norm_num)⟩

abbrev band := m.beamlet.band f.star.lens m.safe

@[instance_reducible]
def caliper : Caliper s.blade (f.hall c) :=
  ⟨(f.setup c).mosaic m.band, A.postage s i t⟩

end Mantle

/-- Issuance. -/
def Emits (A : Air g K) (s : Droit) (x : Swatch g) (i : A.Pad) :=
  ∀ t : Shot x, 0 < t.n → ∃ b : Beamlet (A.obj x i) s.d, b.s = t.ray.stencil t.n

lemma Emits.issues (h : A.Emits s x i) (f : Fitment e x i)
    (r : t.Ready s v c slot) : Nonempty (Mantle s c f t) :=
  let ⟨_,b⟩ := h t r.pos
  ⟨mantle f r _ b⟩

namespace Fitment
variable (f : Fitment e x i) (s : Droit) (c : ℚ)
    {X : Galaxy g K} (w : A.Feed X) (p : Pole g K)
    (v : Vista g K) (z : Swatch g) (j : A.Pad)

@[instance_reducible]
def hoop : Track.Hoop x s (f.track c w p v z j) where
  tag d k := Objective.Scope.Eye.w k = x.shape.extend d
  offers t cal := ∃ m : Mantle s c f t, cal = m.caliper

/-- Heated (fiscal clearance). -/
def Heated (slot : ℕ) : Prop :=
  ∀ (c : ℚ) ⦃t : Shot x⦄, t.Ready s v c slot → ∀ m : Mantle s c f t,
    (f.track c w p v z j).Honor A.bank s m.caliper ∧ ∀ u, ∃ L, 0 < L ∧
      (f.track c w p v z j).Cap (A.postage s i t) u L

variable {f s c w p v z j}

lemma round (h : A.Emits s x i) : (f.hoop s c w p v z j).Round v c slot where
  issues _ r := let ⟨m⟩ := h.issues f r; ⟨_,m,rfl⟩
  tagged _ _ _ b := by
    obtain ⟨m,rfl⟩ := b
    exact m.tag

lemma Heated.cleared (h : f.Heated s w p v z j slot) :
    (f.hoop s c w p v z j).Cleared A.bank v c slot := by
  intro _ r _ b
  obtain ⟨m,rfl⟩ := b
  exact h _ r m

variable [Theme.GrowLaw] {fuel : Fuel}
    (h : A.gov.Crosswind A.D fuel v)
    (paid : Trial A.gov v slot x z i j)
include h paid

omit [Theme.GrowLaw] in
lemma cap_iff (r : t.Ready s v c slot) (u L) :
    (f.track c w p v z j).Cap (A.postage s i t) u L ↔
      (A.hub x i).Funds (t.rate s) L (w.wide p v x z i j u) := by
  have bench := h.basic.base.bench ((paid.ground h.breeze).grown paid.apt)
  exact forall_congr' fun y => by erw [bench.fare_eq r.paid]; rfl

lemma protected_budget (fair : w.wages.Fair) :
    (f.hoop s c w p v z j).Protected (w.budget s) v c slot := by
  intro t r _ b u L _ funds
  obtain ⟨_,rfl⟩ := b
  refine (cap_iff h paid r u L).mpr ?_
  cases r.same
  exact h.cross fair paid r.le (spur r.area) t.ray s.fee_pos r.pos funds

lemma good (fire : A.Emits s x i) (heat : f.Heated s w p v z j slot) (fair : w.wages.Fair) :
    (f.hoop s c w p v z j).Good A.bank (w.budget s) v c slot :=
  ⟨round fire,heat.cleared,protected_budget h paid fair⟩

end Fitment
end Air
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
