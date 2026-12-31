module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spin
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Wand.WandSlot

/-!
# Mixing the dust

A `Stir` permits transporting the spin across the dust bridge, including the
compatibility with window representatives.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Function Studio DC

namespace DC.Hom
variable {A R : Type} [Ring A] [Ring R] {X Y : DC R}

/-- Inherit an action along an injection. -/
def comapAction (f : X ⟶d Y) (hf : Injective f.f) (p : A →+* Y.End)
    (q : A → X.End) (h : ∀ a x, f.f ((q a).f x) = (p a).f (f.f x)) :
    A →+* X.End where
  toFun := q
  map_zero' := by ext; apply hf; simp [h]
  map_one' := by ext; apply hf; simp [h]
  map_add' _ _ := by ext; apply hf; simp [h]
  map_mul' _ _ := by ext; apply hf; simp [h]

/-- Inherit an action along a surjection. -/
def mapAction (f : X ⟶d Y) (hf : Surjective f.f) (p : A →+* X.End)
    (q : A → Y.End) (h : ∀ a x, f.f ((p a).f x) = (q a).f (f.f x)) :
    A →+* Y.End where
  toFun := q
  map_zero' := by ext x; obtain ⟨y,rfl⟩ := hf x; simp [← h]
  map_one' := by ext x; obtain ⟨y,rfl⟩ := hf x; simp [← h]
  map_add' _ _ := by ext x; obtain ⟨y,rfl⟩ := hf x; simp [← h]
  map_mul' _ _ := by ext x; obtain ⟨y,rfl⟩ := hf x; simp [← h]

end DC.Hom

namespace Scale.Dust
variable {R : Type} [Ring R]
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : Batch} {F : Fabric R (HD I K)}
variable {a : Dust F} {s : F.Spin}
variable {c : Set (HD I K)} {t : HD I K}

/-- The dust is compatible with the mixing action. -/
structure Stir (a : Dust F) (s : F.Spin) : Prop extends a.OK where
  wand (m : I.Mix) : a.Wand (s.mix m)


theorem OK.pass_surj {D : Type} [PartialOrder D] {G : Fabric R D} {d : Dust G}
    (h : d.OK) : Surjective h.pass.f := by
  intro x
  obtain ⟨y,rfl⟩ := (d.b 1).cut_surj (d.b topCut) x
  exact ⟨_, h.pass_cut y⟩

namespace Stir
variable (h : a.Stir s)

/-- Induced action on the post. -/
def spinPost : a.post.Spin where
  mix := a.prior.comapAction Subtype.val_injective s.mix (fun m => (h.wand m).liftPost)
    (fun m => (h.wand m).prior)
  stay {m _} hd _ hx := (h.wand m).liftPost_w (fun x => s.stay hd x) hx

/-- Induced action on the bridge. -/
def spinBridge : a.bridge.Spin where
  mix := a.gate.mapAction a.gate_surj h.spinPost.mix (fun m => (h.wand m).liftBridge)
    (fun m => (h.wand m).gate)
  stay {m _} hd _ hx := (h.wand m).liftBridge_w (fun x => s.stay hd x) hx

/-- Induced action on X. -/
def spinX : a.X.Spin where
  mix := h.toOK.pass.mapAction h.toOK.pass_surj h.spinBridge.mix
    (fun m => (h.wand m).liftX) (fun m => (h.wand m).pass)
  stay {m _} hd _ hx := (h.wand m).liftX_w (fun x => s.stay hd x) hx

theorem prior (m x) :
    a.prior.f ((h.spinPost.mix m).f x) = (s.mix m).f (a.prior.f x) :=
  (h.wand m).prior x

theorem gate (m x) :
    a.gate.f ((h.spinPost.mix m).f x) = (h.spinBridge.mix m).f (a.gate.f x) :=
  (h.wand m).gate x

theorem pass (m x) :
    h.toOK.pass.f ((h.spinBridge.mix m).f x) =
      (h.spinX.mix m).f (h.toOK.pass.f x) :=
  (h.wand m).pass x

/-- Transport a dust representative on a good slot by the mixing action. -/
theorem act_rep {m : I.Mix} (hc : Spread m c) (ht : Laid m t) (g : a.Good c)
    {d v x} (hd : Den d) (hv : (g.win t).Rep d v x) :
    (g.win t).Rep d ((s.act m c t).f v) ((h.spinX.act m c t).f x) :=
  (h.wand m).rep_slot g g (fun y => s.stay ht y) (s.act_rf hc ht)
    (h.spinX.act_rf hc ht) hd hv

theorem act_ball {m : I.Mix} (hc : Spread m c) (ht : Laid m t)
    {r v} (hv : v ∈ (h.toOK.ball c t).b r) :
    (s.act m c t).f v ∈ (h.toOK.ball c t).b r := by
  obtain ⟨y,hy,rfl⟩ := h.toOK.mem_ball.mp hv
  rw [s.act_rf hc ht]
  exact h.toOK.rf_mem_ball ((h.wand m).low r hy)

theorem act_hz {m : I.Mix} (hc : Spread m c) (ht : Laid m t) (d v) :
    (s.act m c t).f ((h.toOK.ball c t).hz d v) =
      (h.toOK.ball c t).hz d ((s.act m c t).f v) := by
  obtain ⟨x,rfl⟩ := F.rf_surj c t v
  rw [h.toOK.ball_hz_rf, s.act_rf hc ht, s.act_rf hc ht, h.toOK.ball_hz_rf]
  congr 1
  exact Subtype.ext ((h.wand m).comm d (h.cover t x.2))

section
variable {f : F.A.End} (w : a.Wand f) {m : I.Mix}
  (comm : ∀ x, (s.mix m).f (f.f x) = f.f ((s.mix m).f x))
include comm

theorem commPost (x) :
    (h.spinPost.mix m).f (w.liftPost.f x) = w.liftPost.f ((h.spinPost.mix m).f x) :=
  Subtype.ext (comm _)

theorem commBridge (x) :
    (h.spinBridge.mix m).f (w.liftBridge.f x) = w.liftBridge.f ((h.spinBridge.mix m).f x) := by
  obtain ⟨y,rfl⟩ := a.gate_surj x
  rw [← w.gate, ← h.gate, ← h.gate, ← w.gate, h.commPost w comm]

theorem commX (x) :
    (h.spinX.mix m).f (w.liftX.f x) = w.liftX.f ((h.spinX.mix m).f x) := by
  obtain ⟨y,rfl⟩ := h.toOK.pass_surj x
  rw [← w.pass, ← h.pass, ← h.pass, ← w.pass, h.commBridge w comm]

end

theorem fixed_rep (g : a.Good c) {d v x} (hd : Den d) (hv : (g.win t).Rep d v x)
    (e : (s.act I.e c t).f v = v) :
    (h.spinX.act I.e c t).f x = x := by
  have hh := h.act_rep .e .e g hd hv
  rw [e] at hh
  exact hh.unique hv hd

end Stir
end Scale.Dust
end OAI.NumberTheory.Langlands.BlochKato.TP
