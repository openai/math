module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.ApiCompare

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.SliceImpl

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Clipping: finite laws and convergence
-/

open EquivLike CAT _root_.Filter Filter Topology Labels RS

namespace World

variable {S : World} {I J : Span}

namespace Sky

variable {X Y : Type} [Finite X] [Finite Y] [AddCommGroup X] [AddCommGroup Y]

lemma perm_clip : ∀ (J : Span) (e : X ≃+ Y) (x : S.Sky X),
    (x.clip J).perm (toEquiv e) = (x.perm (toEquiv e)).clip J := by
  exact perm_clip_impl

lemma clip_ten : ∀ (J : Span) (x : S.Sky X) (y : S.Sky Y),
    (x.ten y).clip J = (x.clip J).ten (y.clip J) := by
  exact clip_ten_impl

lemma lipschitz_clip : ∀ (J : Span), LipschitzWith 1 (clip (S:=S) (X:=X) J) := by
  exact lipschitz_clip_impl

lemma caps_clip : J ≤ I → ∀ {x : S.Sky X}, x.BoundedBy I → (x.clip J).BoundedBy J := by
  exact caps_clip_impl

lemma clip_eq_self : ∀ {x : S.Sky X}, x.BoundedBy J → x.clip J = x := by
  exact clip_eq_self_impl

lemma clip_rate : ∀ (α : Type) [Finite α] (K : ℝ),
    ∃ K', ∀ {I J}, J ≤ I →
    ∀ {S : World} {b : α → Band} {x : S.Sky (Labels b)}, x.BoundedBy I →
    ∀ {t},
    (x.Cool I.lo K t → (x.clip J).Cool J.lo K' t) ∧
    (x.Warm I.hi K t → (x.clip J).Warm J.hi K' t) := by
  exact clip_rate_impl

variable {R : Type} [MetricSpace R] [Surface R] [GoodMetric R]
    [CompactSpace R] [ConnectedSpace R] {ι : Type} [Finite ι] [Nonempty ι]

lemma j_clip : ∀ (H : Config R ι) (J : Span) (x : ι → S.Sky X),
    W.j H (fun i => (x i).clip J) ≤ W.j H x := by
  exact j_clip_impl

end Sky

namespace Pad

variable {α : Type} [Finite α]

lemma clip_ready : J ≤ I → ∀ (x : S.Pad I α),
    ∃ y : S.Pad J α, ∀ {b : ℕ → α → Band} {X : ∀ n, S.Sky (Labels (b n))},
      x.Approx X → y.Approx (fun n => (X n).clip J) := by
  exact clip_ready_impl

lemma clip_exists_Impl : ∀ (_ : J ≤ I) (x : S.Pad I α),
    ∃ y : S.Pad J α, y.val.Conv (fun n => (x.view (window α n)).clip J) := by
  intro le x
  obtain ⟨y,h⟩ := clip_ready le x
  exact ⟨y,(h x.approx_window).toConv⟩

end Pad
end World
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
