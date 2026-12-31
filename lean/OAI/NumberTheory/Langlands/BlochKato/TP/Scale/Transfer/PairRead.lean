module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Transfer.LobeCongr

/-!
# Paired reading of radius systems
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Function

open Filter

variable {src : ℕ → Point} {κ : ℕ → Cardinal.{0}} {T : Transfer src κ}
variable {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (src i).R (V i)]
variable {W : ℕ → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (src i).R (W i)]

variable {P : ∀ i, ℝ → Set (V i)} {Q : ∀ i, ℝ → Set (W i)}

variable (T P Q) in
def Transfer.PairRead (x : T.Obj V) (y : T.Obj W) : Prop :=
  ∀ᶠ ω in T.env, ∀ (a : ℤ) {t : ℝ}, 1 ≤ t →
    (a • T.rep x ω ∈ P _ t ↔ a • T.rep y ω ∈ Q _ t)

namespace Transfer.PairRead

variable {x : T.Obj V} {y : T.Obj W}

lemma symm (h : T.PairRead P Q x y) : T.PairRead Q P y x :=
  h.mono fun _ e a _ ht => (e a ht).symm

lemma imp (h : T.PairRead P Q x y) (r : HR) :
    T.Smudge P r x → T.Smudge Q r y := by
  rintro ⟨d,hd,s,c,hs,hc,hq,hle,hx⟩
  refine ⟨d,hd,s,c,hs,hc,hq,hle,?_⟩
  rw [T.mem_set] at hx ⊢
  filter_upwards [h, hx, T.eventually hs, T.rep_hz d.cls_rep x, T.rep_hz d.cls_rep y]
    with ω e hx' hs' a b
  rw [b]
  exact (e _ hs').mp (a ▸ hx')

lemma smudge (h : T.PairRead P Q x y) (r : HR) :
    T.Smudge P r x ↔ T.Smudge Q r y := ⟨h.imp r,h.symm.imp r⟩

lemma b (h : T.PairRead P Q x y) (g : Gauge src P) (f : Gauge src Q) (r : HR) :
    x ∈ g.b T r ↔ y ∈ f.b T r := h.smudge _

lemma lobe_b (h : T.PairRead P Q x y)
    {A : ∀ i, Submodule (src i).R (V i)} (g : Gauge src (restricted A P))
    (f : Gauge src Q) (hx : x ∈ T.submodule A) (r : HR) :
    x ∈ T.lobe A P r ↔ y ∈ f.b T r := by
  rw [← T.lobe_clip,T.lobe_mem g (le_max_right ..), and_iff_right hx]
  exact h.smudge _

end Transfer.PairRead
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
