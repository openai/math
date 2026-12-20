module
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.RealService
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareTheory
public import OAI.NumberTheory.BSD.RADCOM.C11.Compare.SheetSig
import OAI.NumberTheory.BSD.RADCOM.C11.Power.Compare
import OAI.NumberTheory.BSD.RADCOM.C11.Power.Prefixes

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet Diag
universe u

section

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
  {W T D : Coh} [W.Here] [T.Here] [D.Here]
  {F : W.Strong T} {L : Joint U T D} [Shifted L]
  {G : QGroup} {P γ : Type} [Zero P] [Finite γ] {f : D.G.Fil γ}
  {t : P → Z G → P} {σ : P → γ → ℝ} {r r' : Realize G F L P}
  {w : Words f.base P} {w' : Words f.gr P}
  [FreeUl U] [F.Here]
  {Φ : CoreAction W G} [Φ.Optimal] {M : Rig F L Φ} [BareTheory.{u}]

private lemma RealStep.splitReady (h : RealStep f t σ w w' r r')
    (hs : ∀ p z, σ (t p z) = z.R • σ p) (hr : r.Ready M) :
    r'.SplitReady M f.stack (fun _ => (w'.chart 0).Reg) where
  h m _ := let ⟨_, _, e⟩ := (h.letter m).bundle.slicing; ⟨_, e⟩
  v p := by
    have hp : PackGrade f (σ 0) r.blank r'.blank := (h.letter .blank).pack trivial
    choose a ha hb using fun z => (h.letter (.V p z)).bundle.slicing
    obtain ⟨c, hc⟩ := hr.ready p
    refine ⟨fun i => r.blank.slice (f.cell i),
      fun i z => (D.place none).shift ((z.lim U).R * σ p i) (a z i), c, σ p, ?_, ?_, ?_⟩
    · simpa only [h.zero, Pi.zero_apply, Pack.shift_zero] using hp.stable
    · intro z
      have e := hb z
      rw [WaveCfg.effective_V, hs] at e
      exact e
    · intro i
      exact (hc.sliced (C := fun z => a z i) ((hp.ok i).nl h.old.blank)
        (hp.ok i).sliced (fun z => ha z i)).shift _
  split I _ _ _ B x hx := (((h.grade.toCol_same 0 B).iff x).mp hx).1

end

public theorem powerRealProvider [UPTheory] [BareTheory.{u}]
    [Deg.CompareSheet] [Coh.ChartTheory] : PowerRealService.{u} where
  grade {ι} _ {U} _ {W T D} _ _ _ {F} _ {L} _ {G Φ} _ {M P γ} _ _ _
      {β t X f σ w w' c c' r v} hb ht hz hs law hf hg hc sim ready := by
    have e := hg.base
    subst X
    obtain ⟨r', h⟩ := RealStep.exists_step sim.valid sim.agrees law hg hz
    exact ⟨r', v.grade f, {
        valid := h.valid
        vis := sim.vis.grade hg
        agrees := h.agreement
        prefixes := h.prefixes ht sim.prefixes
        compared := h.compared hf.chainable hb sim.vis hc sim.compared
      }, h.splitReady hs ready⟩

end OAI.NumberTheory.BSD.RADCOM.C11
