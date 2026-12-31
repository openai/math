module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Relay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Listen
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Repeat
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Calibration
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.FareChit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Regrade
import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.ReflectionMoves

/-!
# Motion of unary Era receipts on the KH channels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open _root_.Filter Supply Stereo Cuisine Tide Emission PIT Anchor Almanac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {g : Foundry B S} {s : g.Shop}
variable {I J : Type} {W : I → WireSys B.N} {Y : J → WireSys B.N}
variable {U : UFrame I} {V : UFrame J} {b : U.Branch V}
variable [Serre.Available.{0}]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
variable {r : Mission.Run W o l (fun _ => a)}
variable {K : Career s U W} {L : Career s V Y}
variable {k : Calendar K.years b L.years} {D : Face}
variable {c : Tracks W Y}

/-- Fee coverage on valid unary stickers at the appointment. -/
def Chime (r : Mission.Run W o l (fun _ => a)) (K : Career s U W) (D : Face) :=
  ∀ t : Buoy I B.N.op, t.Valid (quay K D) →
    ∃ w c, Calibrated r U (K.word t.toSticker) w c

omit [GenericKit] [VelocityKit] in
lemma Channel.word (h : Channel K L k c D) (t : Buoy I B.N.op) :
    ∀ᶠ j in V.f, K.word t.toSticker (b.base j) = L.word (t.reindex b.base).toSticker j := by
  obtain ⟨_,_,_,_,_,z,_⟩ := h.deep
  filter_upwards [z.tray] with j hj
  have e : K.tray (b.base j) = L.tray j := hj.symm
  rw [Career.word, Sticker.word, e]
  rfl

omit [GenericKit] [VelocityKit] [Serre.Available] in
lemma word_support {t : Buoy I B.N.op} (v : t.Valid (quay K D)) :
    ∀ᶠ i in U.f, (K.word t.toSticker i).forget.face ⊆ D := by
  filter_upwards [v.focal.plain, v.focal.allowed.fits, v.focal.width.current] with i p a b
  rw [Career.word, Sticker.word, Badges.forget_withZoom, p.base]
  exact p.face a b

lemma Channel.listen
    {L : Career s V (fun _ => o.sys)}
    {k : Calendar K.years b L.years} {c : Tracks W (fun _ : J => o.sys)}
    {T : J → Terrain l (fun _ => a)}
    (h : Channel K L k c D) (e : Escrow D b c r T) (works : r.Works U) :
    Listen r K L T D b c := by
  obtain ⟨φ, base, mir, move⟩ := e.reflect works
  intro z x f t v p paid
  obtain ⟨y, fl, eq⟩ := move _ _ (h.word t) p
  refine ⟨y, fl, (Tendsto.comp paid φ.tendsto).congr' ?_⟩
  filter_upwards [mir, eq, h.word t,
    φ.tendsto.eventually ((r.down U).tendsto.eventually (word_support v))] with j m q w s
  exact z.miss_congr f x (by rw [base, w]) (m.mono s).colors (m.mono s).side m.venue q

lemma Channel.relay {r' : Mission.Run Y o l (fun _ => a)}
    (h : Channel K L k c D) (e : Pact D b c r r') (works : r.Works U)
    (works' : r'.Works V) (bell : Chime r K D) :
    Relay r r' K L D b c := by
  obtain ⟨φ, base, mir, move⟩ := e.reflect works works'
  intro z x f t v p paid
  obtain ⟨_,_,cal⟩ := bell t v
  obtain ⟨y, z, fl, eq, err⟩ := (move _ _ (h.word t) (word_support v) _ _ cal).2 p
  simp only [dist_eq_rdist] at err
  refine ⟨y, Origin.Grade.reindex paid φ z ?_ err, fl⟩
  filter_upwards [mir, eq, (r'.down V).tendsto.eventually (h.word t),
    φ.tendsto.eventually ((r.down U).tendsto.eventually (word_support v))] with j m q w s
  exact ⟨by rw [base]; exact w, (m.mono s).colors, (m.mono s).side, m.venue, q⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
