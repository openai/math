module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Jacket

/-!
# Rectangle kernels survive inking
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  {E : Point} {X Y : Rectangular K E}
  {d : ℕ →₀ Pole K} {i j : ℕ} {te : Pole K → Pole K → Prop}

lemma ink_J_rect {f : X.A → Y.A} (iso : RR.DrawsIso X.W Y.W f) (rect : X.Rect)
    {a : X.A} (ha : a ∈ X.W d) :
    f a ∈ Y.J i j te d ↔ a ∈ X.J i j te d := by
  simp only [Rectangular.J, Submodule.mem_inf, Submodule.mem_iInf, ha, (iso.draws d).mem ha,
    true_and]
  refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun _ => ?_
  generalize d - Finsupp.single i x = p, d - Finsupp.single j y = q
  let t := d ⊔ (p ⊔ q)
  have hp : X.W p ≤ X.W t := rect.mono (le_sup_left.trans le_sup_right)
  have hq : X.W q ≤ X.W t := rect.mono (le_sup_right.trans le_sup_right)
  rw [Submodule.mem_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨b, hb, c, hc, e⟩
    obtain ⟨u, hu, rfl⟩ := iso.surj p hb
    obtain ⟨v, hv, rfl⟩ := iso.surj q hc
    exact ⟨u, hu, v, hv, iso.inj t (add_mem (hp hu) (hq hv)) (rect.mono le_sup_left ha)
      (((iso.draws t).add (hp hu) (hq hv)).trans e)⟩
  · rintro ⟨b, hb, c, hc, rfl⟩
    exact ⟨f b, (iso.draws p).mem hb, f c, (iso.draws q).mem hc,
      ((iso.draws t).add (hp hb) (hq hc)).symm⟩

lemma ink_J {P : Packets K} {J : Jacket P X} {c : Catalog (Profile K) (Pole K)}
    (h : J.OK c) {a : X.A} (ha : a ∈ X.W d) :
    J.ink a ∈ J.S.J i j te (rect d) ↔ a ∈ X.J i j te d := by
  suffices J.S.J i j te (rect d) = J.S.bare.J i j te d by
    rw [this]
    exact ink_J_rect h.iso h.rect.toRect ha
  unfold Signed.J Rectangular.J Signed.bare
  simp only [map_sub, rect_single]

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
