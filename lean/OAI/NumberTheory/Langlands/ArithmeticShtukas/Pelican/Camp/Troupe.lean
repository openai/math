module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Muslin

/-!
# The two local stages and their cash requirements
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG LatticeModifications Supply PIT Emission Shuttle Galley Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {M : Type}

variable {F G H : Face}

variable {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
    {s : ℕ → ℕ} {d : ℕ} {x y : Panel} [GeneralizedBooleanAlgebra M]

variable {c : Course M s d x y} {p : Camp c a}

open Probe DG.Brand
open scoped Fuel
variable [Db.Law]


namespace Camp

open Cache

variable (p)

abbrev Log (_p : Camp c a) := Row M (depot a x.F y.F).D.Obj

abbrev Posted (l : p.Log) :=
  l.src = c.D.part p.key.tag ∧ ∃ t, Taps c.Ω l t

abbrev stopsX (_p : Camp c a) :=
  Stops.probe (x.deg s d) c.SX (home a y.F)

abbrev stopsOne (_p : Camp c a) :=
  Stops.one (home a x.F)

abbrev HarpS :=
  Harp p.buoyY p.stopsX (cabinet a x.F y.F) (c.D.Options a) (small r) c.D.B

abbrev HarpT :=
  Harp p.buoyX p.stopsOne (cabinet a x.F y.F) (c.D.Options a) (small r) c.D.B

abbrev stageS (l : p.HarpS) : Stage c.D a (cat ℚ (x.deg s d) (home a y.F)) y.F :=
  ⟨p.buoyY,p.stopsX,Deck.addressCases (fun v => p.designS v.1),l⟩

abbrev snap (t : c.X) :=
  (screen (x.deg s d) a.br.C t.1).comp (p.ax.lamp (arena a x.F) (squeeze r))

abbrev soul (t : c.X) := p.key.1.carry.comp (p.snap t)

omit [GeneralizedBooleanAlgebra M] in
lemma stop_lantern (j) (t : c.X) :
    (p.stopsX.test t).comp (p.designS j) =
      j.carry.comp ((screen (x.deg s d) a.br.C t.1).comp (p.lantern j)) := by
  rw [designS, ← DGCat.Obj.comp_assoc, ← DGCat.Obj.comp_assoc j.carry,
    screen, ← DGCat.Obj.vert_post, ← Strict.enh_comp]
  rfl

namespace Good

variable {p} (h : p.Good)

abbrev stageT (l : p.HarpT) : Stage c.D a (home a x.F) x.F :=
  ⟨p.buoyX,p.stopsOne,Deck.addressCases (fun v => h.designT v),l⟩

abbrev feeS (t) := Bill.skuS p.trolley (h.payX t)

abbrev feeT := Bill.skuT p.trolley (h.payY c.y₀)

abbrev raw (v : Bill.Cell a x.F) (hv : c.D.B.Core v.y.width) (t : c.X) : a.br.Spool :=
  ⟨_, (h.dx.opens .big).short v.X (h.visibleX _ hv t)⟩

variable [Fuel] [S.Pulls] [a.U.CI]

@[instance_reducible] def base (l : p.Log) : Base c.D a M :=
  ⟨(h.stock _).choose,(h.surplus _).choose,p.key.tag,l⟩

lemma valid {l : p.Log} (k : p.Posted l) : (h.base l).Valid c.Ω :=
  ⟨(h.stock _).choose_spec,(h.surplus _).choose_spec,k.1,k.2⟩

abbrev stampS {v : Bill.Cell a x.F} {t} (k : Bill.rentS p.trolley v (h.payX t)) :
    Brand (home a y.F).Obj := sig k.iso

structure Signed (t : c.X) (w : Brand (Enh (home a x.F) (home a y.F))) : Prop where
  soul : w.Fits (p.soul t) (h.feeS t).src
  root (v : Bill.Cell a x.F) (hv : c.D.B.Core v.y.width) :
    ∃ (k : Bill.rentS p.trolley v (h.payX t)) (word : Brand a.br.C.Obj),
    word.Fits ((p.snap t).ob (Bill.carrier v)) (Brine.wearing (h.raw v hv t)) ∧
    vertex (Bill.carrier v) w * h.stampS k =
      push p.key.1.carry word * sig ((h.carried p.key.1).grip (h.raw v hv t))

def TradedS (l : p.Log) (b : p.HarpS) : Prop :=
  ∀ t, ∃ w, h.Signed t w ∧
    (p.stageS b).Earns (h.base l) c.Ω (p.stopsX.test t) (h.feeS t) w

def TradedT (l : p.Log) (b : p.HarpT) : Prop :=
  ∃ w, (h.stageT b).Earns (h.base l) c.Ω (p.stopsOne.test ()) h.feeT w

end Good
end Camp
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
