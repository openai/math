module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.ExhibitAPI.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Gear
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.FilmAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.PunctAPI.LocalAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.BridgeAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spray
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Compose
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Spine.Live.Libretto
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Landfall
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Strum
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.PlayChord

/-!
# Assemble the compact comparison
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio Clutch

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [GalCompact K] [Stabilizers K] [HasContact K]
  [HaveSpray] [Fabric.ForestTheorem] {S : Stage K}

private lemma wheel (a : Pixel.ReceiptAPI K) (h : S.Ready) (M : Coef) :
    Wheel (S.F M) S.P S.b (logCard M) where
  nonneg := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Nat.card M from Nat.card_pos))
  pos := h.pos
  loom := h.loom M
  bounds := (h.loom M).bounds
  boost := h.boost M
  finite {l} hl d :=
    (h.perfect M l.cuts_finite ((h.loom M).reg ⟨l,hl,rfl⟩) d).toEulerFinite
  invoice := h.invoice M
  strum L l := by
    obtain ⟨_,n,g⟩ := strum (h.loom M) ((h.weft M).chord a) L (zero_le_one.trans l)
    exact ⟨_,n,fun _ _ ij _ b c _ _ d _ e => g ij b c d e⟩

public theorem combine [Gear] [BridgeAPI] [PunctAPI] [FilmAPI]
    [StabProjection K] (R : Rates K) [R.Valid]
    (a : Pixel.ReceiptAPI K) (h : S.Ready) : S.Exhibits := by
  have rates : ∃ r : Rates K, r.Valid := ⟨R, inferInstance⟩
  have w := wheel a h
  have p M := Gear.power (w M)
  obtain ⟨J,t⟩ := live R a h (fun M => (p M).1)
  have cred := t.illustrated.toCredible
  have lit M := BridgeAPI.light J.affix M S.b _ cred h.pos (w M).nonneg
    (h.loom M).pos (h.elite M) (h.triangles M) (fun _ => (h.loom M).reg) a rates
    (p M).2.2 (p M).2.1
  have book : t.library.Book := by
    refine t.book fun {_ _ M _} c g => ?_
    obtain ⟨x,y,z⟩ := (lit M).localize t.library c g
    exact t.chapter c g x y z
  have cubes := Gear.cubes cred book (fun M => ⟨_,_,w M⟩)
  have sc := t.r.scale
  have pc := PunctAPI.punctual J.affix t.library h t.illustrated sc book rates a
  refine ⟨_,_,t.illustrated,t.sky, FilmAPI.checked _ _ _ sc t.sky h.pos book cubes, ?_⟩
  intro p hp
  refine FilmAPI.benchmark _ _ _ _ sc t.sky h.pos book cubes h.rendered
    (t.recovery h a book) hp (pc p hp) ?_
  exact fun {_ _} c {M _} g _ => (lit M).borrow _ book cubes t.brokers c g

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
