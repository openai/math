module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dispatch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.SendStrict
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneTender
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Ramp

/-! # Climbing and back, for the polar express -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory _root_.Filter DG
open scoped Ac
open LatticeModifications Place Supply PIT Alps

set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {s : g.Shop}
variable {Flt : Fleet B.rates p} [JacketKit]

variable {μ : Mist l y t} {c : t.DayRights s l y Flt} {f : Face}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Cart Rise
namespace Tyrol.Dispatch
variable (pact : Dispatch μ c f)

variable {x : Rise l y I} {d d' d'' : Deck U} {r r' r'' : x.Forms t}
variable (rd : x.RawD s r) (rd' : x.RawD s r')

include pact

lemma seat (h : x.Stay t f d r) (α : x.Reads) :
    (center (rd.summit c U f α)).P.Bench (f.light (dims S)) :=
  pact.hearth.bench h (.thin h) α

lemma perfume (h : x.Stay t f d r) :
    rd.Scented c.amber.valid U f x.W₀ x.W₀ False :=
  pact.hearth.thyme h (.thin h)

lemma neat (h : x.Stay t f d r) (α : x.Reads) :
    Trim (rd.summit c U f α) :=
  (pact.perfume rd h).trim α

lemma cactus [CanvasLaw] [CastLaw] (h : x.Stay t f d r) (α : x.Reads) :
    rd.Cactus c.amber.valid U f x.W₀ α := by
  obtain ⟨_,act⟩ := pact.plays h α
  exact act.plants .direct

lemma climb (h : x.Shift t f d r d' r') (α : x.Reads) :
    (rd.stair rd' c U f α).Ray :=
  pact.cornice.climb h.src h.tgt α (.thin h.src) (.thin h.tgt) h.sub h.agree

lemma climbs (h : x.Shift t f d r d' r') :
    rd.climbs rd' c.amber.valid U f x.W₀ :=
  (pact.cornice.incl rd rd' _ h.src.toStatus h.tgt.toStatus h.sub h.agree).1

lemma joint (h : x.Shift t f d r d' r') (co : Cofinal d d') :
    JointCrop (rd'.vista c U f) ((pact.climbs rd rd' h).seeds _) := by
  have like := (pact.cornice.incl rd rd' x.W₀ h.src.toStatus h.tgt.toStatus h.sub h.agree).2
  exact (pact.perfume rd' h.tgt).retains (pact.climbs rd rd' h)
    (RawD.retains_of_cofinal rd rd' c.amber.valid h.src.toStatus h.tgt.toStatus h.sub co like)
    (pact.perfume rd h.src).soil.role

lemma forward (h : x.Shift t f d r d' r') :
    Wedge.Picture.Pass (rd.ridgePod c U f).pic (rd'.ridgePod c U f).pic
      (rd.liftUp rd' c U f) := by
  intro a
  refine ⟨Wedge.sendTicket ((pact.climbs rd rd' h).seeds _) a, fun α => ?_⟩
  exact Wedge.sends_strict _ (pact.climb rd rd' h α).direct.gen a

variable [SealLaw]

lemma ascend_iso (h : x.Shift t f d r d' r') (co : Cofinal d d') (α : x.Reads) :
    IsIso (rd.liftUp rd' c U f α) :=
  (pact.climb rd rd' h α).direct.isIso
    (pact.neat rd h.src α) (pact.neat rd' h.tgt α) ((pact.joint rd rd' h co).dense α)

lemma reverse (h : x.Shift t f d r d' r') (co : Cofinal d d') :
    letI := pact.ascend_iso rd rd' h co
    Wedge.Picture.Pass (rd'.ridgePod c U f).pic (rd.ridgePod c U f).pic
      (fun α => inv (rd.liftUp rd' c U f α)) := by
  exact @JointCrop.inverse _ _ _ _ _ (rd'.vista c U f) _ (rd.vista c U f)
    (rd.liftUp rd' c U f) (pact.joint rd rd' h co) (pact.ascend_iso rd rd' h co)
    (fun α => (pact.climb rd rd' h α).direct)

variable [CanvasLaw] [CastLaw]

lemma hop_chain (rd'' : x.RawD s r'')
    (h : x.Shift t f d r d' r') (h' : x.Shift t f d' r' d'' r'') (α : x.Reads) :
    rd.liftUp rd' c U f α ≫ rd'.liftUp rd'' c U f α = rd.liftUp rd'' c U f α :=
  RawD.climb_comp (pact.climb rd rd' h α) (pact.climb rd' rd'' h' α)
    (pact.neat rd h.src α) (pact.neat rd'' h'.tgt α) (pact.cactus rd'' h'.tgt α)

end Tyrol.Dispatch
end OAI.NumberTheory.Langlands.ArithmeticShtukas
