module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Relations
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldDisc

/-!
# Recutting packets

Suppose a packet on tile `b` is read on a tile `a` under a point map `φ`.
This does not require that *every* packet can be read that way
with proper control of jets on the new tile. We just need the
coefficients of the particular packet, at each label, to fit after
the change. This gives a new packet, called the recut.
We define it for all packets and state the evaluation rule
for packets that admit the new reading (`Adapts`).

This also respects discs, since analyticity with values in the new
packet space can be checked pointwise.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace HarmonicTransfer.Packet
open Analysis.AsymptoticField Filter Set
open scoped FastPack

variable [Scale] {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  (a : Tile X) {b : Tile Y} (φ : X → Y)

/-- The reading has a packet representative on the new tile. -/
@[expose]
def Adapts (f : Packet b) : Prop :=
  ∃ g : Packet a, ∀ x ∈ a.dom, ev x g = ev (φ x) f

/-- The packet recut; see `Adapts.ev` for its guarantee. -/
def recut (f : Packet b) : Packet a :=
  sealImpl (Classical.epsilon fun g => ∀ x ∈ a.dom, ev x g = ev (φ x) f)

variable {a φ} {f : Packet b}

theorem Adapts.ev (h : Adapts a φ f) {x} (hx : x ∈ a.dom) :
    ev x (recut a φ f) = ev (φ x) f := by
  rw [recut, sealImpl_eq]
  exact Classical.epsilon_spec h x hx

theorem Adapts.coeff (h : Adapts a φ f) (i) {x} (hx : x ∈ a.dom) :
    recut a φ f i x = f i (φ x) :=
  DFunLike.congr_fun (h.ev hx) i

theorem Adapts.of_fits (h : ∀ i, a.Fits (fun x => f i (φ x))) :
    Adapts a φ f := by
  let g i := TrigonometricField.of _ (h i)
  refine ⟨⟨g, ?_⟩, fun x hx => Pack.ext fun i => TrigonometricField.of_apply _ (h i) hx⟩
  refine squeeze_zero_norm (a := fun i => ‖f i‖) (fun i => TrigonometricField.norm_le ?_) ?_
  · intro x hx
    rw [show g i x = _ from TrigonometricField.of_apply _ (h i) hx]
    exact TrigonometricField.norm_apply_le ..
  · simpa using f.tendsto.norm

theorem Adapts.real (h : Adapts a φ f) (hr : star f = f) :
    star (recut a φ f) = recut a φ f :=
  ext_ev fun x hx => by rw [ev_star, h.ev hx, ← ev_star, hr]

theorem Adapts.periodic (h : Adapts a φ f) {u : X} {v : Y}
    (hm : MapsTo φ a.dom b.dom) (hu : ∀ x, φ (x + u) = φ x + v) (hp : f.Periodic v) :
    (recut a φ f).Periodic u := by
  intro i x hx hxu
  rw [h.coeff _ hxu, h.coeff _ hx, hu, hp _ (hm hx) (hu x ▸ hm hxu)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝓡 E] {s : Set E} {w : E → Packet b}

theorem rigOn_coeff :
    RigOn w s ↔ ∀ i, ∀ x ∈ b.dom, RigOn (fun e => w e i x) s := by
  simp only [Pack.rigOn_iff, TrigonometricField.rigOn_iff]

theorem Adapts.rigOn (hm : MapsTo φ a.dom b.dom) (hw : RigOn w s)
    (h : ∀ e ∈ s, Adapts a φ (w e)) :
    RigOn (fun e => recut a φ (w e)) s :=
  rigOn_coeff.mpr fun i _ hx _ hp hm' => (rigOn_coeff.mp hw i _ (hm hx) hp hm').congr
    fun e he => ((h _ (hm' e he)).coeff _ hx).symm

end HarmonicTransfer.Packet

end

end OAI.MathematicalPhysics.NavierStokes
