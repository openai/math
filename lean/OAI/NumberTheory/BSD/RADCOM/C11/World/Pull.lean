module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Sim
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Ready
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Operations

/-!
# Pulling back simultaneous realizations

A change of probes respecting zero and translation, with induced
world and correction coefficient, also pulls a simultaneous realization
back. The visibility need not change.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Diag C11

variable {ι : Type*} {U : Ultrafilter ι} {G : QGroup}
variable {P P' : Type}

namespace WaveCfg
variable [Zero P] [Zero P'] {t : P → Z G → P} {t' : P' → Z G → P'}
  (f : P' → P)
  (hz : f 0 = 0) (ht : ∀ p z, f (t' p z) = t (f p) z)
include hz ht

theorem effective_map_probe (m : WaveMode G ι P') :
    effective U t (m.map id f) = f (effective U t' m) := by
  cases m <;> simp [hz, ht]

theorem probes_map_probe {I : Type*} (m : I → WaveMode G ι P') :
    probes U t (map id f ∘ m) = f ∘ probes U t' m :=
  funext fun _ => effective_map_probe f hz ht _

end WaveCfg

namespace Realize

variable [UPTheory] [Small.{1} ι]
variable {W T D : Coh}

section
variable [W.Strict] [T.Strict]
variable {F : W.Strong T} {L : Joint U T D}
variable {X : D.G.Ob}
variable (r : Realize G F L P) (f : P' → P)

def pull : Realize G F L P' where
  blank := r.blank
  H := r.H ∘ f
  V := r.V ∘ f

theorem pull_obj (m) :
    (r.pull f).obj m = r.obj (m.map id f) := by cases m <;> rfl

theorem pull_pack (m) :
    (r.pull f).pack m = r.pack (m.map id f) := by cases m <;> rfl

section
variable {I : Type} [Fintype I]
variable (A : (X.word I).Col) (m : I → WaveMode G ι P')

theorem pull_wordObj :
    (r.pull f).wordObj m = r.wordObj (WaveCfg.map id f ∘ m) :=
  congrArg (Finset.univ.ten ·) (funext fun i => r.pull_obj f (m i))

theorem pull_wordPack :
    (r.pull f).wordPack m = r.wordPack (WaveCfg.map id f ∘ m) :=
  congrArg (Finset.univ.ten ·) (funext fun i => r.pull_pack f (m i))

theorem pull_ampObj :
    (r.pull f).ampObj A m = r.ampObj A (WaveCfg.map id f ∘ m) :=
  congrArg _ (r.pull_wordObj f m)

theorem pull_ampPack :
    (r.pull f).ampPack A m = r.ampPack A (WaveCfg.map id f ∘ m) :=
  congrArg _ (r.pull_wordPack f m)

theorem pull_horizontal :
    (r.pull f).horizontal A m = r.horizontal A (WaveCfg.map id f ∘ m) :=
  congrArg D.D (r.pull_ampObj f A m)

end

variable {r}
variable {w : Words X P} {v : Vis X}

theorem Valid.pull (h : r.Valid X) : (r.pull f).Valid X where
  blank := h.blank
  form m := r.pull_obj f m ▸ h.form _

-- H/V words, blanks definitionally.
theorem Prefixes.pull (h : r.Prefixes w v) : (r.pull f).Prefixes (w.pull f) v where
  prefixDistance p := h.prefixDistance (f ∘ p)

variable [Zero P] [Zero P'] {t : P → Z G → P} {t' : P' → Z G → P'}
  (hz : f 0 = 0) (ht : ∀ p z, f (t' p z) = t (f p) z)
include hz ht

theorem Agrees.pull (h : r.Agrees w t) : (r.pull f).Agrees (w.pull f) t' where
  reg A m _ hx := by
    rw [pull_horizontal]
    apply h.reg
    rw [WaveCfg.probes_map_probe f hz ht]
    exact hx
  eq A m x := by
    simpa only [pull_horizontal, WaveCfg.probes_map_probe f hz ht] using!
      h.eq A (WaveCfg.map id f ∘ m) (x := x)
  wit A m _ hm hx := by
    rw [pull_ampPack]
    apply h.wit _ (WaveCfg.map id f ∘ m) (fun i => (WaveCfg.isH_map ..).mpr (hm i))
    rw [WaveCfg.probes_map_probe f hz ht]
    exact hx

theorem Final.pull (h : r.Final w t) : (r.pull f).Final (w.pull f) t' where
  valid := h.valid.pull f
  agrees := h.agrees.pull f hz ht
  neutral m := r.pull_obj f m ▸ h.neutral _
  prefixCall p := h.prefixCall (f ∘ p)

variable [D.G.Complete] {β : ℝ} {c : Corr P}

theorem Compared.pull (h : r.Compared w t β c v) :
    (r.pull f).Compared (w.pull f) t' β (c.pull f) v where
  cmp A m := by
    let m' := WaveCfg.map id f ∘ m
    have hc : ((w.chart (WaveCfg.probes U t m')).lat A).Compare
        (r.horizontalLat A m') (v.lat A) β (c.on (WaveCfg.probes U t m') A) :=
      h.cmp A m'
    rw [WaveCfg.probes_map_probe f hz ht] at hc
    rw [horizontalLat, pull_horizontal]
    exact @hc

theorem Sim.pull (h : r.Sim w t β c v) :
    (r.pull f).Sim (w.pull f) t' β (c.pull f) v where
  valid := h.valid.pull f
  vis := h.vis.pull f
  agrees := h.agrees.pull f hz ht
  prefixes := h.prefixes.pull f
  compared := h.compared.pull f hz ht

end

variable [W.Here] [T.Strict]
variable {Φ : CoreAction W G} {F : W.Strong T} {L : Joint U T D} {M : Rig F L Φ}
variable {r : Realize G F L P}

theorem Ready.pull (h : r.Ready M) (f : P' → P) : (r.pull f).Ready M :=
  ⟨fun p => h.ready (f p)⟩

end Realize
end OAI.NumberTheory.BSD.RADCOM
