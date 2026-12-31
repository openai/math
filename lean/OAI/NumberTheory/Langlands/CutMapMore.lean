module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutMap
public import OAI.NumberTheory.Langlands.RawPP.Hom.PPFactor

/-! Injectivity, surjectivity and rank formulas for maps on cuts. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
variable {P S T : PP Mat}

theorem Cut.map_comp_eq (F : P.Hom S) (G : S.Hom T) (H : P.Hom T)
    (h : ∀ {a} (p : P.pred a), G (F p) = H p) (X : Cut P) :
    (X.map F).map G = X.map H := by
  obtain ⟨a, e, p, rfl⟩ := X.exists_place
  simp [h]

theorem Ivl.map_comp_eq (F : P.Hom S) (G : S.Hom T) (H : P.Hom T)
    (h : ∀ {a} (p : P.pred a), G (F p) = H p) (I : Ivl P) :
    (I.map F).map G = I.map H :=
  Ivl.ext (Cut.map_comp_eq F G H h _) (Cut.map_comp_eq F G H h _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace OAI.NumberTheory.Langlands.RawPP.Hom
open ArithmeticIntersections.Packet
variable {S T : PP Mat} {F : S.Hom T}

namespace Injective
variable (h : F.Injective) {X Y : Cut S} {I J : Ivl S}
include h

theorem cut_le_iff :
    X.map F ≤ Y.map F ↔ X ≤ Y := by
  obtain ⟨a, e, p, q, rfl, rfl⟩ := X.exists_joint Y
  simp [h.le_iff]

theorem cut_inj : Function.Injective (Cut.map F) :=
  fun _ _ e => le_antisymm (h.cut_le_iff.mp e.le) (h.cut_le_iff.mp e.ge)

theorem ivl_inj : Function.Injective (Ivl.map F) :=
  fun _ _ e => Ivl.ext (h.cut_inj (congrArg Ivl.lo e)) (h.cut_inj (congrArg Ivl.hi e))

theorem cut_in_iff {s} : (X.map F).In s ↔ X.In s := by
  constructor
  · intro hx
    suffices X.In (X.map F).keys from this.mono (Cut.in_iff.mp hx)
    rw [← Cut.le_axis, ← h.cut_le_iff, Cut.map_axis, Cut.le_axis]
    exact Cut.in_keys _
  · exact fun hx => hx.map _

theorem keys_map (X : Cut S) : (X.map F).keys = X.keys := by
  rw [← Finset.coe_inj]
  exact Set.Subset.antisymm (Cut.in_iff.mp (X.in_keys.map F))
    (Cut.in_iff.mp (h.cut_in_iff.mp (Cut.in_keys _)))

theorem cut_bare_iff : (X.map F).Bare ↔ X.Bare := h.cut_in_iff

theorem ivl_in_iff {s} : (I.map F).In s ↔ I.In s := h.cut_in_iff

theorem ivl_bare_iff : (I.map F).Bare ↔ I.Bare := h.cut_bare_iff

theorem has_iff : (I.map F).Has (X.map F) ↔ I.Has X := by
  simp [Ivl.Has, h.cut_le_iff]

theorem rel_iff : (X.map F).Rel (I.map F) (J.map F) ↔ X.Rel I J := by
  rw [Cut.Rel, ← Ivl.map_prod, h.has_iff]; rfl

theorem hom_iff : (X.map F).Hom (I.map F) (J.map F) ↔ X.Hom I J :=
  ⟨fun e =>
    ⟨h.rel_iff.mp e.rel, h.cut_inj (by simpa using e.dom),
      h.cut_inj (by simpa using e.mulVal)⟩, fun e => e.map _⟩

theorem iso_iff : (X.map F).Iso (I.map F) (J.map F) ↔ X.Iso I J :=
  ⟨fun e => ⟨h.hom_iff.mp e.hom, h.hom_iff.mp (by simpa using e.rev_hom)⟩, fun e => e.map _⟩

end Injective
namespace Surjective
variable (h : F.Surjective)
include h

theorem cut_surj : Function.Surjective (Cut.map F) := by
  intro Y
  obtain ⟨a, e, q, rfl⟩ := Y.exists_place
  obtain ⟨p, rfl⟩ := h q
  exact ⟨Cut.place e p, by simp⟩

theorem cut_surj_has {I : Ivl S} {Y : Cut T} (hy : (I.map F).Has Y) :
    ∃ X, I.Has X ∧ X.map F = Y := by
  obtain ⟨X, rfl⟩ := h.cut_surj Y
  exact ⟨I.clamp X, I.has_clamp _, by rw [Cut.map_clamp, hy.clamp_eq]⟩

theorem ivl_surj : Function.Surjective (Ivl.map F) := by
  rintro ⟨x, y, hxy⟩
  obtain ⟨X, rfl⟩ := h.cut_surj x
  obtain ⟨Y, rfl⟩ := h.cut_surj y
  exact ⟨⟨X, X ⊔ Y, le_sup_left⟩, Ivl.ext rfl ((Cut.map_sup ..).trans (sup_eq_right.mpr hxy))⟩

end Surjective
end OAI.NumberTheory.Langlands.RawPP.Hom

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
variable {A B : Type} [AddCommGroup A] [PartialOrder A] [AddCommGroup B] [PartialOrder B]
    {S : RankPP Mat A} {T : RankPP Mat B}
    {F : S.Hom T}

theorem Cut.rk_map_of {φ : A → B}
    (h : ∀ {a} (p : S.pred a), T.len (F p) = φ (S.len p)) (X : Cut S) :
    (X.map F).rk = φ X.rk := by
  obtain ⟨a, e, p, rfl⟩ := X.exists_place
  simp [h]

theorem injective_of_rk_map {φ : A → B}
    (h : ∀ {a} (p : S.pred a), T.len (F p) = φ (S.len p)) (hh : Function.Injective φ) :
    F.Injective := by
  have le {a} (p q : S.pred a) (hp : F p ≤ F q) : p ≤ q := by
    by_contra hc
    have lt := S.strict (lt_of_le_of_ne inf_le_left (mt inf_eq_left.mp hc))
    refine lt.ne (hh ?_)
    rw [← h, ← h, F.app_inf, inf_eq_left.mpr hp]
  exact fun _ _ _ e => le_antisymm (le _ _ e.le) (le _ _ e.ge)

section
variable {φ : A →+ B}
    (h : ∀ {a} (p : S.pred a), T.len (F p) = φ (S.len p))
include h

theorem Cut.gap_map_of (X Y : Cut S) :
    (X.map F).gap (Y.map F) = φ (X.gap Y) := by
  simp only [Cut.gap, ← Cut.map_inf, Cut.rk_map_of h, map_sub]

theorem Ivl.rk_map_of (I : Ivl S) : (I.map F).rk = φ I.rk := by
  simp [Ivl.rk, Cut.rk_map_of h]

theorem Ivl.size_map_of (I : Ivl S) (X : Cut S) :
    (I.map F).size (X.map F) = φ (I.size X) := by
  simp [Ivl.size, Cut.rk_map_of h]

end

theorem Cut.dist_map_of {P Q : RankPP Mat ℝ} {G : P.Hom Q} {φ : ℝ →+ ℝ}
    (h : ∀ {a} (p : P.pred a), Q.len (G p) = φ (P.len p)) (X Y : Cut P) :
    dist (X.map G) (Y.map G) = φ (dist X Y) := by
  change (X.map G).gap _ + (Y.map G).gap _ = φ (X.gap Y + Y.gap X)
  rw [Cut.gap_map_of h, Cut.gap_map_of h, map_add]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
