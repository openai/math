module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights.ReadTable
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights.Daylight
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spread
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fold
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Transfer.PairRead
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.OK.Glaze

/-!
# The table gauge matches the fold balls
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

namespace Aura.StageLights

open Analysis.Langlands

variable {A : Aura K} {R : Rates K} (h : A.StageLights R)
include h

variable {I : ℕ → Type} {d : HD I K} {f : ∀ n, I n → Paint K}

variable (q : QBatch I) (t : A.Tableau d f)
variable (x : (A.ink.F I).W d)

lemma pairRead {z : A.ink.ambient I} (e : Lens.eta _ _ z = x.val) :
    A.T.PairRead (A.cloud f) (A.plate f) z (h.readTable q t.draw x) := by
  filter_upwards [h.readTable_eta q t.draw x e.symm] with ω k a r _
  apply forall_congr'
  intro i
  change a • A.T.rep z ω i ∈ _ ↔ a • (A.T.rep (h.readTable q t.draw x) ω i).val ∈ _
  rw [← A.mem_flare, map_zsmul,k]

lemma readTable_b [Grid.Theory] (c : A.ink.Clear I) (r : HR) :
    x.val ∈ (A.ink.fold I (A.veil r)).space ↔
      h.readTable q t.draw x ∈ (h.gauge_plate (t.sheet c)).b A.T r := by
  obtain ⟨z,hz,e⟩ := ((h.ink_ok.cast I).w_high d t.high).ge x.property
  rw [← e]
  refine (c.eta_fold_rect (h.veilRect r) t.high t.draw
    (t.quarto.mono fun _ g i => (g i).1) hz).trans ?_
  rw [A.ink.w_eq t.draw] at hz
  exact (h.pairRead q t x e).lobe_b (h.gauge (t.sheet c)) (h.gauge_plate (t.sheet c)) hz r

lemma readTable_hz {y : (A.ink.F I).W d}
    (a : HZ) (hy : y.val = (A.ink.spindle I a).f x.val) :
    h.readTable q t.draw y = A.T.hz _ a (h.readTable q t.draw x) := by
  obtain ⟨z,hz,e⟩ := ((h.ink_ok.cast I).w_high d t.high).ge x.property
  rw [← e,A.ink.spindle_val,Lens.map_eta] at hy
  change y.val = Lens.eta _ _ (A.T.hz _ a z) at hy
  apply A.T.ext
  filter_upwards [h.readTable_eta q t.draw x e.symm,h.readTable_eta q t.draw y hy,
    A.T.rep_hz a.cls_rep z,A.T.rep_hz a.cls_rep (h.readTable q t.draw x)] with ω c k m b
  rw [b]; funext i; apply Subtype.ext
  change _ = (_ : ℤ) • (A.T.rep (h.readTable q t.draw x) ω i).val
  rw [k,c,m,← map_zsmul]
  rfl


section

omit h
private lemma map_plumb {R V V' : Type} [Ring R] [AddCommGroup V] [AddCommGroup V']
    [Module R V] [Module R V']
    {hz : HZ →+* Module.End R V} {hz' : HZ →+* Module.End R V'}
    {W : Submodule R V} {b : HR → Submodule R V}
    {W' : Submodule R V'} {b' : HR → Submodule R V'}
    (p : Plumb hz W b) (le : ∀ r, b r ≤ W)
    (f : V →ₗ[R] V') (im : W.map f = W') (comm : ∀ a x, hz' a (f x) = f (hz a x))
    (mem : ∀ r x, x ∈ W → (f x ∈ b' r ↔ x ∈ b r)) :
    Plumb hz' W' (fun r => W' ⊓ b' r) := by
  subst W'
  constructor
  · rintro _ hp _ ⟨⟨x,hx,rfl⟩,hy⟩
    obtain ⟨z,hz,rfl⟩ := p.low hp ((mem _ _ hx).mp hy)
    exact ⟨_, ⟨_,hz,rfl⟩, comm _ _⟩
  · rintro _ hp _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,_,⟨z,hz,rfl⟩,rfl⟩ := Submodule.mem_sup.mp (p.high hp hx)
    rw [map_add]
    exact Submodule.add_mem_sup
      ⟨⟨_,le _ hy,rfl⟩,(mem _ _ (le _ hy)).mpr hy⟩
      ⟨_,⟨_,hz,rfl⟩,comm _ _⟩

end

include t in
lemma plumb_fold [Grid.Theory] (c : A.ink.Clear I)
    (hl : Limited (uf.cls (sheetMass A.P A.b f))) :
    Plumb ((DC.End.fRing _).comp (A.ink.spindle I)) ((A.ink.F I).W d)
      (fun r => (A.ink.F I).W d ⊓ (A.ink.fold I (A.veil r)).space) := by
  have e : A.ink.w d = A.ink.system.w f := A.ink.w_eq t.draw
  refine map_plumb (h.plumb (t.sheet c) hl) (h.ruler (t.sheet c)).le
    (Lens.eta _ _) ?_ ?_ ?_
  · rw [← e]
    exact (h.ink_ok.cast I).w_high d t.high
  · exact fun a _ => Lens.map_eta (A.ink.number I a) _
  · exact fun r _ hz => c.eta_fold_rect (h.veilRect r) t.high t.draw
      (t.quarto.mono fun _ g i => (g i).1) (e.ge hz)

end Aura.StageLights

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
