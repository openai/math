module

public import OAI.NumberTheory.BSD.C11.H.W.Limit
public import OAI.NumberTheory.BSD.C11.E.Init.Garden
public import OAI.NumberTheory.BSD.C11.C.Lift.Matched
public import OAI.NumberTheory.BSD.C11.F.Spec
public import OAI.NumberTheory.BSD.C11.G.SurfaceMoment
public import OAI.NumberTheory.BSD.C11.H.Final.Folios
import OAI.NumberTheory.BSD.C11.C.Lift.TagPassage
import OAI.NumberTheory.BSD.C11.C.Lift.WinShift
import OAI.NumberTheory.BSD.C06.Split.LabelAction

namespace OAI.NumberTheory.BSD.C11.RawW.Print

open ShaFiniteness Stage Stage.Obj
open scoped TapeFast

variable {C : ℕ → Stage}
  [∀ n, (C n).Full] [∀ n, (C n).Tensor] [∀ n, (C n).TensorFlat] [∀ n, (C n).TensorVol]
  {B : Stage} [B.Full] [B.Tensor] [B.TensorFlat] [B.TensorVol]
  {k₀ : ∀ n, (C n).KLin Kalg} {k : B.KLin Kalg}
  {tr : Transport C B} [tr.Exact] [tr.Monoidal] {hu : tr.Ultra wFilter}
  {R : RawW C} {g : R.Garden} {p : R.Print tr}
  {a : ℕ} {β : Set.Ioc (0 : ℝ) 1}

variable [_root_.OAI.NumberTheory.BSD.C11.RawW.Print.MatchedLift]
  [_root_.OAI.NumberTheory.BSD.C11.PureResolution] [_root_.OAI.NumberTheory.BSD.C11.SlopeLaw]
  [_root_.OAI.NumberTheory.BSD.C11.G.SurfaceMoment]

/-- Construct one folio leaf over a given interpolating power. -/
private theorem leaf
    (hp : p.Limit hu (a : ℝ) β) (hg : g.Good k₀)
    (hk : tr.Linear (fun n => (k₀ n).toScalars) k.toScalars)
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {G : Gauge (tapeObj p.Y J) (J × Fin 2)}
    (hi : p.Interpolates k₀ k g G) :
    ∃ t : TapeLeaf (p.ctr.col (.of _ _ J)),
      t.g = G ∧ t.Good k.toScalars ∧ Tape.Quality a t.page.mass ∧
      ∀ i, t.page.map (fun z => z.2 i) = (Slot.single (fun _ => p.Y) i).label p.tag := by
  -- Lift to transverse window family for centered degrees
  obtain ⟨A, ht, hf⟩ := MatchedLift.lift hp hg hk hi
  have hv : FValid β (p.ctr.col (.of _ _ J)) A :=
    ⟨hp.pale _, ht, G.gaugeBase, fun z => (hf z).base⟩
  -- Extend joint row tags by resolving scores
  have : StandardBorelSpace Tag := inferInstance
  have hs := hp.uncenters J
  obtain ⟨x, he, hx⟩ := PureResolution.exists_resolved hv _
    (hs.act hf.valid) (fun z => ((hs.wd A.base).probe z).splits)
  -- Theta tests via slope law; package leaf
  refine ⟨⟨G, A, x⟩, rfl,
    ⟨hi.good, hf, hx.act, fun z => hx.splits_base (col1 z), hx.score_ae, ?_, ?_⟩, ?_, ?_⟩
  · intro t z
    rw [← one_smul ℤ (frontLine t)]
    simpa only [Int.cast_one, Pi.single_eq_same, one_pow, one_mul] using!
      SlopeLaw.theta hv hx t 1 (Pi.single 0 1) z
  · intro t z
    rw [← neg_one_smul ℤ (frontLine t)]
    simpa only [Int.cast_neg, Int.cast_one, Pi.single_eq_same, one_pow, neg_one_mul] using!
      SlopeLaw.theta hv hx t (-1) (Pi.single 0 1) z
  · -- Rank and moment bounds, transferred to the carrier via gauge iso
    obtain ⟨hl, hm⟩ := BSD.C11.G.SurfaceMoment.moment hp hg hi hf hv hx he
    have hr := SlopeLaw.rank hv hx a (by exact_mod_cast hp.good.pos) hp.good.beta
    rw [TapeLeaf.page, Label.mass_iso]
    rw [hp.good.beta] at hm
    exact ⟨hx.score_ae, hr, hl, hm⟩
  · -- Page tag is the original joint tag
    have he' : (x.iso G.gaugeBase).map Prod.snd = p.tagWord J := by
      have hsnd := (Label.iso_eq_iff_intertwines ..).mpr
        ((x.intertwines_iso G.gaugeBase).map measurable_snd)
      rw [← hsnd, he, Label.iso_eq_iff_intertwines]
      exact hs.base_intertwines hf
    intro i
    rw [← p.tagWord_eval, ← he', Label.map_map _ (measurable_pi_apply i) measurable_snd]
    rfl

/-- Gauged and scored families (with common letter gauge and common tag),
with rank and moment bounds, for all finite nonempty row sets. -/
public theorem exists_folios [Interpolation]
    (hp : p.Limit hu (a : ℝ) β) (hg : g.Good k₀)
    (hk : tr.Linear (fun n => (k₀ n).toScalars) k.toScalars) :
    ∃ F : Folios p.ctr, F.Good k.toScalars ∧ F.Bright a := by
  obtain ⟨L, hL, hall⟩ := Interpolation.obtain_gauge p hu hk hp.good.tag hg
  have each (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] :
      ∃ t : TapeLeaf (p.ctr.col (.of _ _ J)),
        Nonempty (L.Power t.g) ∧ t.Good k.toScalars ∧ Tape.Quality a t.page.mass ∧
        ∀ i, t.page.map (fun z => z.2 i) = (Slot.single (fun _ => p.Y) i).label p.tag := by
    obtain ⟨G, hw, hi⟩ := hall J
    obtain ⟨t, rfl, ht⟩ := leaf hp hg hk hi
    exact ⟨t, hw, ht⟩
  choose t pow good qual tags using each
  exact ⟨⟨L, t⟩, ⟨hL, good, pow⟩, ⟨qual, p.tag, tags⟩⟩

end OAI.NumberTheory.BSD.C11.RawW.Print
