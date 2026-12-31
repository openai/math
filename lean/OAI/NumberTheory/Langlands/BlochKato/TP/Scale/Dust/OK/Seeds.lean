module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.OK.Warp

/-!
# Slot balls

Scale algebra for the TP lower bound.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Studio DC Function

variable {R T : Type} [Ring R] [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
  {F : Fabric R T} {a : Dust F} {K : Set T} {t : T}

namespace Dust

namespace OK

variable (h : a.OK)

lemma den_pure (K t) : (h.weft t).Pure ((F.den K t).inside (F.w t)).space where
  hz_mem s {v} hv := by
    have i : F.den K t ≤ (F.den K t).comap (a.act s) :=
      F.den_le fun _ hc hn _ hy => F.le_den hc hn t (h.goes s _ hy)
    exact i hv
  cover {d} hd {v} hv := by
    have i : F.den K t ≤ a.b d.intReal ⊔ (F.den K t).map (a.act d) := by
      refine F.den_le ?_
      intro c hc hn x hx
      obtain ⟨y,hy,k⟩ := h.w_cover hd hx
      rw [Sub.sup_space]
      exact Submodule.mem_sup.mpr ⟨_,k,_,⟨_, F.le_den hc hn t hy, rfl⟩,sub_add_cancel ..⟩
    have j := i hv
    rw [Sub.sup_space] at j
    obtain ⟨x,hx,_,⟨y,hy,rfl⟩,e⟩ := Submodule.mem_sup.mp j
    refine ⟨⟨y,F.den_le_w _ _ hy⟩,hy,?_⟩
    change v.val - (a.act d).f y ∈ (a.b d.intReal).space
    exact (sub_eq_of_eq_add e.symm).symm ▸ hx

/-- Ball on any slot. -/
def ball (K t) : Ball R (F.slot K t) :=
  (h.weft t).mod _ (h.den_pure K t)

lemma mem_ball {r} {v} : v ∈ (h.ball K t).b r ↔
    ∃ y ∈ (h.weft t).b r, (F.rf K t).f y = v := Iff.rfl

lemma rf_mem_ball {r v} (hv : v ∈ (h.weft t).b r) :
    (F.rf K t).f v ∈ (h.ball K t).b r :=
  h.mem_ball.mpr ⟨_,hv,rfl⟩

lemma ball_hz_rf (d v) :
    (h.ball K t).hz d ((F.rf K t).f v) = (F.rf K t).f ((h.weft t).hz d v) := rfl

lemma ball_drift (K t) : (h.ball K t).Drift (F.slot K t) :=
  (h.weft_drift _).mod _ _

lemma mem_ball_piece {r v} : v ∈ (h.ball K t).b r ↔
    ∃ y, ((F.pieceIncl (a.b r)).map K t).f y = v := by
  constructor
  · intro hv
    obtain ⟨y,hy,rfl⟩ := h.mem_ball.mp hv
    exact ⟨((F.piece _).rf K t).f ⟨⟨y.val,hy⟩,y.2⟩,rfl⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := (F.piece _).rf_surj K t y
    exact h.rf_mem_ball (v := ⟨_,z.2⟩) z.val.2

lemma ball_to {L u} (m : F.To K t L u) {r v}
    (hv : v ∈ (h.ball K t).b r) : m.map.f v ∈ (h.ball L u).b r := by
  obtain ⟨y,hy,rfl⟩ := h.mem_ball.mp hv
  exact h.rf_mem_ball (v := ⟨_,m.w y.2⟩) hy

lemma ball_hz_to {L u} (m : F.To K t L u) (d v) :
    m.map.f ((h.ball K t).hz d v) = (h.ball L u).hz d (m.map.f v) := by
  obtain ⟨v,rfl⟩ := F.rf_surj K t v
  rfl

lemma ball_change {L} (m : F.To K t L t) {r v}
    (hv : v ∈ (h.ball L t).b r) : ∃ u ∈ (h.ball K t).b r, m.map.f u = v := by
  obtain ⟨y,hy,rfl⟩ := h.mem_ball.mp hv
  exact ⟨_,h.rf_mem_ball hy,rfl⟩

end OK

end Dust
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
