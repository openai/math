module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Camera
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Slate.Runs.Action
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Camera.Snip
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Padding

/-!
# Site range formula
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis First OrdFrame
open Filter _root_.Topology OrderDual MPoly _root_.NumberField

variable {g : ℕ} {μ : Type} [Finite μ]

namespace Camera

variable (c : Camera g μ)

variable [SceneAPI] (V : (frame g).Width) {i : μ} {x : Option K} {t : ℝ}

lemma site_square (A : Mat c.F (axes c.a) (axes c.a)) (hb : Bound A (V.w - c.W.w))
    (hx : (Dial.site i x).Over c.F) (hk : TayKernel c.e A i x t) :
    ofDual ((c.cartridge.site i x).ge t) =
      (c.device.gen.map (First.row V c.W A)).range := by
  let p := c.R.playMat c.R A
  have hp : c.R.Runs c.R c.W V A p := ⟨hb,c.R.plays ..⟩
  obtain ⟨k, hk, he⟩ := hk
  rw [hp.range c.device]
  change ofDual (c.slide (.site i x) t) = ofDual (c.still _)
  symm
  refine congrArg ofDual (c.site_snips hx hk p.null_le (fun f hf => ?_))
  change ((↑f : Raw μ U.ultra) ∈ c.box ∧ p.act f = 0) ↔ _
  rw [and_iff_right hf,p.act_coe,show (0 : Raw μ U.ultra) = ↑(0 : ℕ → Poly μ) from rfl,
    Germ.coe_eq]
  apply eventually_congr
  filter_upwards [mem_over.mp (book_over hf), (c.R.mem_rect_iff _).mp (book_rect hf),
    he,hp.play.field] with n ho hr he' hp'
  obtain ⟨v,hv⟩ := c.R.over_lift ho hr
  change p.hom n (f n) = 0 ↔ _
  rw [← hv, hp', map_eq_zero_iff _ (c.R.pack_inj n)]
  refine Iff.trans ?_ (he' v)
  suffices ∀ w : c.R.m.ι n → c.F, c.F.emb ∘ w = 0 ↔ w = 0 from this _
  intro w
  simp [funext_iff]

lemma site {m : (frame g).Axes}
    (h : ∀ᶠ n in U.f, Nat.card (m.ι n) ≤ Nat.card (Slot c.a n))
    (A : Mat c.F m (axes c.a)) (hb : Bound A (V.w - c.W.w))
    (hx : (Dial.site i x).Over c.F) (hk : TayKernel c.e A i x t) :
    ofDual ((c.cartridge.site i x).ge t) =
      (c.device.gen.map (First.row V c.W A)).range := by
  obtain ⟨Q,hq,hk',e⟩ := padding_square V c.W c.device h hb hk
  exact (c.site_square _ _ hq hx hk').trans e

end Camera

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
