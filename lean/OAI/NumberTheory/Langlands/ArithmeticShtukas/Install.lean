module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Music
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Reception
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Acoustic

/-!
# Install the receiver
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open scoped Ac
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Diagonal WireSys RX
variable {F : Type} [Field F] [NumberField F] {cfg : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

namespace Agora
variable (W : Agora cfg) (d : Donor W.T.K) (h : d.p ∉ cfg.S₀)
variable (S : Finset Nat.Primes) (hs : d.p ∉ S)

private abbrev winRX := Recording.window (W.plays d h S hs).good

private def cheap {X} (y : (W.T.atLevel d.joined).sys.pred X) : Prop :=
  (W.T.atLevel d.good).mem ((W.T.atLevel d.joined).incl y)

private theorem win_cheap {X} (x : (W.T.levelLock S).unary.pred X) :
    cheap W d (winRX W d h S hs x) :=
  W.T.atLevel_anti (W.plays d h S hs).good x.property

private theorem rotateRX [W.Musical] :
    RX.Rotates (k := W.rxKit) (d := W.act d h) (W.tunerRX d h S hs) := by
  intro n z orbit X x
  obtain ⟨a, ha⟩ := orbit
  obtain ⟨g, hg, rfl⟩ := (W.bravo d h).onto a
  let y := winRX W d h S hs x
  have hy : (W.T.atLevelAct d.joined).act (1,g⁻¹) y = y :=
    (W.T.atLevel d.joined).incl.injective
      ((W.T.incl_atLevelAct ..).trans (W.T.mem_atLevel.mp (win_cheap W d h S hs x)
        _ (d.good.inv_mem hg)))
  rw [← ha]
  exact ((W.bravo d h).chorus.spin n.z.1.2 g hg y).trans
    (congrArg ((W.cantata d h).genCut _) hy)

end Agora

variable [Serre.Available.{0}] [Brew] [Blend]

namespace Olympus
variable (W : Olympus cfg)

/-- A musical Olympus furnished with timbral validity and Cantata wind has
full receiver electronics. -/
theorem reception [W.Musical]
    (host : ∀ d h, (W.t d h).Valid)
    (wind : ∀ d h,
      (W.cantata d h).Wind (W.act d h).R (W.act d h).emb
        (W.t d h).pod (W.t d h).slots
        (fun y => (W.T.atLevel d.good).mem ((W.T.atLevel d.joined).incl y))) :
    W.Reception := by
  have mount : ∀ d h S hs,
      Mounted (k := W.rxKit) (d := W.act d h) (W.tunerRX d h S hs) (host d h) :=
    fun d h S hs => mounted_flutter _ (host d h) (wind d h)
      (fun x => ⟨_,Agora.win_cheap W.toAgora d h S hs x,rfl⟩)
  refine ⟨host, mount, fun d h S hs => Agora.rotateRX W.toAgora d h S hs, ?_⟩
  intro d h S hs J I _ _ y U n ls fee
  exact muffled_flutter _ (wind d h)
    (fun x => ⟨_,Agora.win_cheap W.toAgora d h S hs x,rfl⟩)
    (mount d h S hs) y U n ls (Agora.rotateRX W.toAgora d h S hs) fee

end Olympus
end OAI.NumberTheory.Langlands.ArithmeticShtukas
