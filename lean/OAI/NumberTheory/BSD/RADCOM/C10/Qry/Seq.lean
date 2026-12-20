module

public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Room
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Reached
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.CfgPulse
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Probe
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.FubiniOn

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet C09 Filter Topology OAI.NumberTheory.HeckeWeil.AR

/-- NW outer index, inner j. -/
abbrev NW.total (Uj : Ultrafilter ℕ) : Ultrafilter (NW × ℕ) :=
  fubiniOn NW.ul (fun _ => Uj) Prod.mk

namespace Room

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (r : Room W G a) (d : Desk)

/-- Queried core. -/
def zone (i : NW) (p : d.I → Pulse) : W.G.Cut :=
  r.query i d.shade d.atom p

/-- Actual column of a pulse query. -/
def pulseCol {I : Type} [Finite I] (p : I → Pulse) : QCol I :=
  .ofMatrix (Matrix.of fun k _ => (p k).q)

/-- Shift for the queried core: actual cost plus actual variance. -/
def shift (i : NW) (p : d.I → Pulse) : ℝ :=
  r.due i p + (r.kit i).M d.P.floor (pulseCol p)


variable (q : d.I → Cfg G NW) (ij : NW × ℕ)

/-- Queried core (for the configuration). -/
def zCut : W.G.Cut := r.zone d ij.1 fun k => (q k).pulse ij.1 ij.2

/-- Actual shift (for the configuration). -/
def zShift : ℝ := r.shift d ij.1 fun k => (q k).pulse ij.1 ij.2

/-- Degree shifted by the actual shift and restricted to the queried core
(times the exterior). -/
def zDeg (y : W.N.Ob) : Deg W.G.Cut ℝ :=
  ((W.D (d.board (r.kit ij.1) * y).widen).restrict
    (· ≤ r.zCut d q ij * (W.νη.ob y).full)).shift (r.zShift d q ij)

variable [UPTheory]

/-- Exterior cut representatives used as targets on board-times-exterior.

(Matrix notation suppressed: these are cuts on the whole board-times-exterior,
not necessarily pure tensors.) -/
structure RepCut (y : NW → W.N.Ob) (u : NW → W.N.Cut)
    (U : r.limit.N.Cut) : Prop where
  le : ∀ᶠ i in (NW.ul : Filter NW), u i ≤ (d.board (r.kit i) * y i).full
  eq : UP.cut NW.ul u = U

/-- Realized penalties. -/
def realPens {ι : Type} (w : ι → ℝ) (us : ι → NW → W.N.Cut) (i : NW) : Pens ι W.G.Cut :=
  ⟨w, fun k => W.νη.cut (us k i)⟩

class Seq : Prop where
  /-- Rank of queried core. -/
  zLen (Uj : Ultrafilter ℕ) [FreeUl Uj] (d : Desk) (q : d.I → Cfg G NW) :
    Tendsto (fun ij => len (r.zCut d q ij)) (NW.total Uj)
      (𝓝 (len (d.core r.limit)))
  /-- First absolute moment of shifted-degree slope law tends to zero. -/
  zDev (Uj : Ultrafilter ℕ) [FreeUl Uj] (d : Desk) (hd : d.P.base.PosDef)
      (q : d.I → Cfg G NW)
      {y : NW → W.N.Ob} (hy : UP.Fits NW.ul y) :
    Tendsto (fun ij => (r.zDeg d q ij (y ij.1)).slope.dev 0)
      (NW.total Uj) (𝓝 0)
  /-- Inner rank at H queries. -/
  zLen_H (Uj : Ultrafilter ℕ) [FreeUl Uj] (d : Desk)
      {q : d.I → Cfg G NW} (hq : ∀ k, (q k).IsH) (i : NW) :
    Tendsto (fun j => len (r.zCut d q (i,j))) Uj
      (𝓝 (len (d.core (r.kit i))))

  /-- Pressure at a fresh presentation, with targets representing old terms. -/
  zPressure (Uj : Ultrafilter ℕ) [FreeUl Uj]
      {I₀ I : Type} [Fintype I₀] [Fintype I]
      {P₀ : Pins I₀} {P : Pins I} {c : Ctx P} {X} (hx : P.Legal X) (hc : c.Weighs X)
      {q : c.I → Cfg G NW} {x : QCol I}
      (hq : Cfg.probe NW.ul q = (QMat.select c.incl.anc).adj * x)
      {e : PinEmb P₀ P} (he : Function.Surjective e.pin) (hz : QMat.select e.anc * x = 0)
      {Y : r.limit.N.Ob} {y : NW → W.N.Ob}
      (hy : UP.Fits NW.ul y) (hY : UP.ob NW.ul y = Y)
      {ι : Type} [Fintype ι] {p : Pens ι (Term r.limit P₀ Y)}
      (hp : p.Nonneg) (t : ℝ)
      {us : ι → NW → W.N.Cut}
      (hu : ∀ k, r.RepCut c.toDesk y (us k) ((p.tgt k).eval (c.restrict e))) :
    Tendsto (fun ij => (r.zDeg c.toDesk q ij (y ij.1)).P (realPens p.w us ij.1) t)
      (NW.total Uj) (𝓝 (len (c.core r.limit) *
        r.limit.W (X.select e.anc) (QMat.select e.anc * (X.mat * x)) p t))
  /-- Witnesses for BReached lower bounds.

  Degree liminf for the total index; rank agreement with some clear reps
  already for inner index. -/
  zWitness (Uj : Ultrafilter ℕ) [FreeUl Uj]
      {I₀ I : Type} [Fintype I₀] [Fintype I]
      {P₀ : Pins I₀} {P : Pins I} {c : Ctx P} {X} (hx : P.Legal X) (hc : c.Weighs X)
      {q : c.I → Cfg G NW} {x : QCol I}
      (hq : Cfg.probe NW.ul q = (QMat.select c.incl.anc).adj * x)
      {e : PinEmb P₀ P} (he : Function.Surjective e.pin) (hz : QMat.select e.anc * x = 0)
      {Y : r.limit.N.Ob} {y : NW → W.N.Ob}
      (hy : UP.Fits NW.ul y) (hY : UP.ob NW.ul y = Y)
      (hh : ∀ k, (q k).IsH)
      {U : Term r.limit P₀ Y} {g}
      (h : U.BReached (X.select e.anc) (QMat.select e.anc * (X.mat * x)) g) :
    ∃ (u : NW → W.N.Cut) (v : NW × ℕ → W.G.Cut),
      r.RepCut c.toDesk y u (U.eval (c.restrict e)) ∧
      (∀ᶠ i in (NW.ul : Filter NW), u i ≤ c.core (r.kit i) * (y i).full) ∧
      (∀ᶠ ij in (NW.total Uj : Filter _), (r.zDeg c.toDesk q ij (y ij.1)).Reg (v ij)) ∧
      (∀ᶠ i in (NW.ul : Filter NW),
        Tendsto (fun j => dist (v (i,j)) (W.νη.cut (u i))) Uj (𝓝 0)) ∧
      ∀ g' < len (c.core r.limit) * g,
        ∀ᶠ ij in (NW.total Uj : Filter _),
          g' < (r.zDeg c.toDesk q ij (y ij.1)).deg (v ij)

  /-- Star formula: pressure difference against an arbitrary extra target,
  via common window and test term at prescribed variance.

  Standard query pulses only. -/
  zStar {I : Type} [Fintype I] {P : Pins I}
      (x : QCol I) {Y : r.limit.N.Ob} {m : ℝ} (hm : 0 ≤ m)
      {ι : Type} [Fintype ι] {p : Pens ι (Term r.limit P Y)} (hp : p.Nonneg)
      {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : ℓ < t) :
    ∃ (L : r.limit.N.Ob) (Z : Term r.limit P (Y * L)), L.rk = ℓ ∧
      ∀ (Uj : Ultrafilter ℕ) [FreeUl Uj]
        {c : Ctx P} {X}, P.Legal X → c.Weighs X → r.limit.M X x = m →
        ∀ {q : c.I → Cfg G NW},
        Cfg.probe NW.ul q = (QMat.select c.incl.anc).adj * x →
        (∀ k i (j : ℕ), (q k).pulse i j = .make (Cfg.probe NW.ul q k ()) 0) →
        ∀ {y : NW → W.N.Ob}, UP.Fits NW.ul y → UP.ob NW.ul y = Y →
        ∀ {us : ι → NW → W.N.Cut},
        (∀ k, r.RepCut c.toDesk y (us k) ((p.tgt k).eval c)) →
        ∀ {v : NW → W.N.Cut} {V}, r.RepCut c.toDesk y v V →
        Tendsto (fun ij =>
          let D := r.zDeg c.toDesk q ij (y ij.1)
          let p' := realPens p.w us ij.1
          D.P (p'.push ℓ (W.νη.cut (v ij.1))) t - D.P (p'.push ℓ ⊥) t)
          (NW.total Uj) (𝓝 (len (Z.eval c ⊓ V * L.full)))

export Seq (zLen zDev zLen_H zPressure zWitness zStar)

end Room
end OAI.NumberTheory.BSD.RADCOM.C10
