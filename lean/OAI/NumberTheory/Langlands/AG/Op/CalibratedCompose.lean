module

public import OAI.NumberTheory.Langlands.AG.Op.Calibrated
import OAI.NumberTheory.Langlands.AG.Op.CalibrateCompose

/-! # Combining two calibrated kernels -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Op
open Space

variable {k : Type} [CommRing k] {B L N M T : Space k}

private lemma split {u : T ⟶ L} {v : T ⟶ M} (h₀ : IsPullback u v (toPt _) (toPt _))
    {X X'' : Space k} {a : X'' ⟶ X} {t : X'' ⟶ T}
    (h : IsPullback a t (toPt _) (toPt _)) :
    IsPullback (prod.lift a (t ≫ u)) (t ≫ v) (toPt _) (toPt _) := by
  have hx : IsPullback (prod.lift a (t ≫ u)) t prod.snd u := by
    refine .of_right ?_ rfl (prod.isPullback ..)
    rw [prod.lift_fst, show u ≫ toPt _ = toPt _ from Subsingleton.elim ..]
    exact h
  rw [show toPt (X ×ₛ L) = prod.snd ≫ toPt _ from Subsingleton.elim ..]
  exact hx.paste_vert h₀


variable [BM (Space k)] [Biv (Space k)] {A D N₂ K : Space k}
  {J : N ⟶ B ×ₛ L} {I : N₂ ⟶ D ×ₛ M}
  {θ : Op J} {κ : Op I} {d d₂ : ℤ}

/-- Combine calibrated kernels by first adding `L`, then (using a map from
the first kernel space `N` to `D`) adding `M`. -/
lemma Calibrated.combine (H : θ.Calibrated d) (H₂ : κ.Calibrated d₂)
    {u : T ⟶ L} {v : T ⟶ M} (h₀ : IsPullback u v (toPt _) (toPt _))
    {r : A ⟶ B ×ₛ T} {b : A ⟶ N}
    (hr : IsPullback b r J (prod.map (𝟙 _) u)) (g : N ⟶ D)
    {m : K ⟶ A} {n : K ⟶ N₂}
    (hm : IsPullback n m I (prod.lift (b ≫ g) (r ≫ prod.snd ≫ v)))
    {j : K ⟶ B ×ₛ T} (e : m ≫ r = j) :
    ((θ.base hr).thenAs (κ.base hm) e).Calibrated (d + d₂) := by

  subst j
  have Dr := H.toStrong.base hr
  have Dm := H₂.toStrong.base hm
  refine ⟨Dr.thenAs Dm rfl, ?_⟩
  intro X X'' Y R W f hf a t h c q s i w k hk f'' e''
  let x := prod.lift a (t ≫ u)
  obtain ⟨P,c₁,p,s₁⟩ := obtain_pb f (prod.fst : X ×ₛ L ⟶ X)
  obtain ⟨z,hz,ez⟩ := map_pb s s₁ (show x ≫ prod.fst = a from rfl)
  subst c
  obtain ⟨W₁,b₁,j₁,h₁⟩ := obtain_pb J (prod.lift (c₁ ≫ i) (p ≫ prod.snd))
  have i₁ := H.iso hf (prod.isPullback ..) s₁ i h₁ rfl
  obtain ⟨Q,c₂,j₂,h₂⟩ := obtain_pb r (prod.lift ((z ≫ c₁) ≫ i) (q ≫ t))
  obtain ⟨k₂,h₃,e₂⟩ := split_pb hk h₂
  have el : z ≫ prod.lift (c₁ ≫ i) (p ≫ prod.snd) =
      prod.lift ((z ≫ c₁) ≫ i) (q ≫ t) ≫ prod.map (𝟙 _) u := by
    apply prod.hom_ext
    · rfl
    · change z ≫ p ≫ prod.snd = q ≫ t ≫ u
      rw [← Category.assoc, hz.w]; rfl
  obtain ⟨y,hy,ey⟩ := map_pb (h₂.paste_horiz hr) h₁ el

  have ec :
      prod.lift (y ≫ b₁ ≫ g) ((j₂ ≫ q) ≫ (t ≫ v)) =
      c₂ ≫ prod.lift (b ≫ g) (r ≫ prod.snd ≫ v) := by
    apply prod.hom_ext
    · exact congrArg (· ≫ g) ey
    · exact congrArg (· ≫ prod.snd ≫ v) h₂.w.symm
  have ek : IsPullback (w ≫ n) k₂ I
      (prod.lift (y ≫ b₁ ≫ g) ((j₂ ≫ q) ≫ (t ≫ v))) := by
    rw [ec]
    exact h₃.paste_horiz hm
  have e₃ : k₂ ≫ j₂ ≫ q = f'' := by rw [← Category.assoc, e₂, e'']
  have i₂ := H₂.iso ((H.rep.base h₁).comp (hf.base s₁)) (split h₀ h) (hy.paste_vert hz)
    (b₁ ≫ g) ek e₃
  apply i₂.comp i₁
  intro α
  rw [calibrate_calibrate _ _ _ hf (H.rep.base h₁) (H₂.rep.base ek)
      hz hy rfl _ _ _ e₂ e'',
    thenAs_base _ _ Dr.rep Dm.rep h₂ h₃ e₂]

  simp only [base_base, ey, ec, el]
  rfl

end OAI.NumberTheory.Langlands.AG.Op
