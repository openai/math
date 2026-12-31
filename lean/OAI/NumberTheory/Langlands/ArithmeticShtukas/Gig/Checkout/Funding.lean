module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Live
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Policy
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Funds

/-!
# Era policy buyer

Angle approved terrain supplies placement authority (“funded”
appointment) and fee calibration for buyers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open LatticeModifications Supply Theme Oasis Filter _root_.Topology Anchor Almanac Stereo

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}

variable {D : Daylight S} {g : Dial l a} {d : Deck U}
  {f : Face} {s : I → Schedule S.clock}
  {b : U.Branch V} {T : J → Terrain l fun _ => a}
  {t : Terrain l fun _ => a} {q : ℝ}
  {G : Foundry B S} {L : G.Shop} {W Y : I → WireSys B.N}
  {A : (B.theme S W).Patch} {K : Career L U W}

omit [VelocityKit] [Serre.Available] in
/-- The booking site for calibration. Takes a general branch, not
necessarily a mission. The face for this lemma can be smaller (useful
for single-slot campaigns). -/
lemma Checkout.calibrate [SprintKit]
    (h : Checkout D g d f s b T t q)
    (u : d.Under f) (fuel : A.Fueled U (B.fuel S) s)
    (ok : A.OK d K.m) (face : K.f ⊆ f)
    {a : Sticker I} (focal : a.Focal K.st) :
    Tendsto (fun j => K.stipend a (b.base j) /
      (T j).unit B.gears (K.word a (b.base j))) V.f (𝓝 (q ^ K.f.slots.card)) := by
  apply (h.cordial.peg rfl h.totalDim fuel ok u face focal.toOrdMark focal.forMark).congr'
  filter_upwards [b.tendsto.eventually focal.plain] with j p
  dsimp only [Career.stipend, Career.word, Sticker.word]
  rw [p.base,Terrain.unit_withZoom]
  rfl

lemma Checkout.funds [GrowLaw] [SprintKit] {r : Mission.Run Y o l (fun _ => a)}
    (h : Checkout D g d f s (pitch U r) r.site t q)
    {S' : Script} {ask : Terrain l (fun _ => a) → S'.Request}
    (policy : Policy o D ask)
    (u : d.Under f) (c : d.Covers g.pair.face) (fuel : A.Fueled U (B.fuel S) s)
    (ok : A.OK d K.m) (face : K.f = g.pair.face) :
    K.Funded ⟨o,l,a,r,g.b⟩ D d.epoch g.n g.High (g.price t) := by
  rintro z ⟨hi,focal⟩
  obtain ⟨m,e,lic⟩ := h.licence policy.login u c ok
  have fo : z.Focal (K.m.station U g.pair.face) := face ▸ focal
  have hp := policy.sell lic h.slack (z.reindex (r.down U))
    (clip fo (r.down U) (.of_forall e)) hi
  dsimp only at hp
  have trays : m.tray = fun j => K.m.tray j.1 := (funext e).symm
  rw [trays,proceed_epoch u] at hp
  refine ⟨h.approval.cradle,hp.1,⟨_,pow_pos h.pos K.f.slots.card,?_⟩,?_⟩
  · exact h.calibrate u fuel ok (face.symm ▸ h.subset) focal
  rw [face]
  exact hp.2

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
