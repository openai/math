module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Riser.Rail
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Riser.Cylinder
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Joint.Pair
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Pack a tier onto a wire

The procedure moves arbitrary interval data onto a mass-one wire, provided the
data first allow extension by cylinders. It chooses a complement, then projects it,
using two transverse projections after amplifying. Scores can be "dropped" onto that
wire by slicing and transporting. Mixed pairings with cuts are preserved on the nose
as *differences*, not needing any distributivity hypothesis on high-low overlaps.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Riser

open NumberTheory.Langlands

section Slices

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {a b : L}

theorem slice_pair {F : Score L} (h : F.L1) (hab : a ≤ b) (x : RankIcc hab) :
    (F.slice hab).pair (.ind x) = F.pair (.ind x.val) - F.pair (.ind a) := by
  rw [← Score.mean_slice h x.lower, Score.pair_ind]
  have e : (F.slice hab).cutLaw x = (F.slice x.lower).law := by
    refine Score.cutLaw_eq _ _ fun t => ?_
    rw [Score.law_real_Ici, Score.ge_slice, Score.ge_slice,
        RankIcc.rk_eq, RankIcc.rk_eq, RankIcc.val_inf, RankIcc.val_cut, RankIcc.val_cut,
        inf_comm (_ ⊔ a) x.val, ← inf_sup_assoc_of_le _ x.lower,
        inf_comm x.val, inf_assoc, inf_eq_right.mpr x.upper]
  rw [e]
  rfl

private theorem sliceBound {F : Score L} (h : F.Bounded) (hab : a ≤ b) :
    (F.slice hab).Bounded := by
  obtain ⟨v, w, h⟩ := h
  refine ⟨v, w, ?_⟩
  rw [Score.InRange, ← Score.ge_eq_top, ← Score.gt_eq_bot] at h ⊢
  constructor
  · apply RankIcc.val_injective
    simp [h.1, sup_eq_left.mpr hab]
  · apply RankIcc.val_injective
    simp [h.2]

/-- A single positive weighted cut. -/
def Pin (F : Score L) : Prop :=
  ∃ (x : L) (k : ℝ), 0 < k ∧ F = (Score.ind x).scale k

theorem Pin.slice {F : Score L} (h : Pin F) (hab : a ≤ b) : Pin (F.slice hab) := by
  obtain ⟨x, k, hk, rfl⟩ := h
  use RankIcc.cut hab x, k, hk
  rw [← Score.slice_ind]
  exact Score.ext (funext fun t => by simp only [Score.ge_scale _ hk, Score.ge_slice])

theorem Pin.map {F : Score L} (h : Pin F)
    {M : Type} [CompleteLattice M] [Ranked M] [CutOK M] (i : RankHom L M) :
    Pin (i.mapScore F) := by
  obtain ⟨x, k, hk, rfl⟩ := h
  exact ⟨i x, k, hk, by simp⟩

end Slices

open WireSys

variable {W : Ac.{0}} [Tensor W] {S H L : WireSys W} {X Y : W}

namespace Rail

variable {a b : S.pred X} (r : Rail a b Y) [S.Complete] [H.Complete]

def drop (F : Score (S.pred X)) : Score (S.pred Y) :=
  r.rankHom.mapScore (F.slice _)

theorem bounded {F : Score (S.pred X)} (h : F.Bounded) : (r.drop F).Bounded :=
  (sliceBound h _).mapScore _

theorem pin {F : Score (S.pred X)} (h : Pin F) : Pin (r.drop F) :=
  (h.slice _).map _

theorem ge (F : Score (S.pred X)) (t : ℝ) :
    (r.drop F).ge t = r.pack (F.ge t ⊓ b ⊔ a) := rfl

theorem drop_emb (i : S.Emb H) (F : Score (S.pred X)) :
    (i.rankHom Y).mapScore (r.drop F) = (r.rebase i).drop ((i.rankHom X).mapScore F) :=
  Score.ext (funext fun t => by simp [ge, pack_emb])

theorem pair {F : Score (S.pred X)} (h : F.L1) (x : S.pred X) (h₁ : a ≤ x) (h₂ : x ≤ b) :
    (r.drop F).pair (.ind (r.pack x)) = F.pair (.ind x) - F.pair (.ind a) := by
  have pack : r.pack x = r.rankHom ⟨x, h₁, h₂⟩ := rfl
  rw [drop, pack, ← RankHom.mapScore_ind, RankHom.pair_mapScore,
      show r.rankHom.scale = 1 from rfl, one_mul, slice_pair h]

theorem thin {i : S.Emb H} {F : Score (H.pred X)} (h : F.L1) {t : ℝ}
    (ha : Bearing.Best (i.rankHom X) F t a) :
    Thin i ((r.rebase i).drop F) t := by
  intro y
  rw [← r.pack_unpack y, pack_emb,
      pair _ h _ (i.app_le_app.mpr (r.unpack_lower _)) (i.app_le_app.mpr (r.unpack_upper _)),
      r.rk_pack (r.unpack_lower _) (r.unpack_upper _)]
  simp only [Bearing.Best, Emb.rankHom_apply] at ha
  linear_combination ha (r.unpack y)

omit [S.Complete] in
theorem mixed [L.Complete] {Ω : Type} [TopologicalSpace Ω] {J : Joint H L Ω}
    {i : S.Emb H} {j : S.Emb L} (ha : J.Agree i j)
    {F : Score (H.pred X)} (h : F.L1) {x : L.pred X}
    (h₁ : j a ≤ x) (h₂ : x ≤ j b) (ω : Ω) :
    J.pair ω ((r.rebase i).drop F) (.ind ((r.rebase j).pack x)) =
      J.pair ω F (.ind x) - J.pair ω F (.ind (j a)) := by
  have eq : (J.right ω) ((r.rebase j).pack x) =
      ((r.rebase i).rebase (J.left ω)).pack (J.right ω x) := by
    simp [pack, rebase, ha ω]
  simp only [Joint.pair, drop_emb, RankHom.mapScore_ind, Emb.rankHom_apply]
  rw [eq, pair _ (h.mapScore _), ha ω]
  · rw [ha ω]; exact (J.right ω).app_le_app.mpr h₁
  · rw [ha ω]; exact (J.right ω).app_le_app.mpr h₂

end Rail

section Build

open scoped Ac

variable [S.HasTransverse]

/-- After a mass-one spectator, this cut projects isomorphically in rank. -/
private theorem onto (x : S.pred X) :
    ∃ (Y Z : W) (f : Mor (X ⊗ₒ Y) Z),
      S.mass Y = 1 ∧ S.mass Z = rk (S.ten.cyl Y x) ∧ S.map f (S.ten.cyl Y x) = ⊤ := by
  obtain ⟨Z, hZ⟩ := S.exists_mass _ (S.rk_nonneg x)
  obtain ⟨Y, f, hY, hf⟩ := S.transverse X Z
  use Y, Z ⊗ₒ Y, f, hY
  constructor
  · rw [mass_tensor, hZ, rk_cyl]
  · apply eq_of_le_of_rk_ge le_top
    rw [hf, S.rk_top, mass_tensor, hZ, hY, mul_one, min_self]

omit [S.HasTransverse] in
private theorem gap_cyl (x y : S.pred X) (Y : W) :
    rk (S.ten.cyl Y y) - rk (S.ten.cyl Y x) = (rk y - rk x) * S.mass Y := by
  rw [rk_cyl, rk_cyl, sub_mul]

theorem amplify (P : {X : W} → S.pred X → S.pred X → Prop)
    (amp : ∀ {X} {a b : S.pred X}, P a b → ∀ Y, 0 < S.mass Y →
      P (S.ten.cyl Y a) (S.ten.cyl Y b))
    {a b : S.pred X} (h : P a b) (hab : a < b) :
    ∃ (X Y : W) (x y : S.pred X),
      P x y ∧ rk y - rk x = 1 ∧ Nonempty (Rail x y Y) := by
  obtain ⟨X, a, b, h, hab, width⟩ : ∃ (X : W) (a b : S.pred X),
      P a b ∧ a ≤ b ∧ rk b - rk a = 1 := by
    have hd := sub_pos.mpr (rk_strictMono hab)
    obtain ⟨Y, hY⟩ := S.exists_mass _ (inv_pos.mpr hd).le
    exact ⟨_, _, _, amp h Y (by rw [hY]; positivity), (S.rankCyl Y).monotone hab.le,
      by rw [gap_cyl, hY, mul_inv_cancel₀ hd.ne']⟩
  obtain ⟨X, a, b, u, h, g, width⟩ : ∃ (X : W) (a b u : S.pred X),
      P a b ∧ GapCut a b u ∧ rk b - rk a = 1 := by
    obtain ⟨Y, Z, f, hY, hm, hf⟩ := onto a
    exact ⟨_, _, _, _, amp h Y (by rw [hY]; norm_num),
      GapCut.of_projection f ((S.rankCyl Y).monotone hab) hm (by rw [hf, S.rk_top, hm]),
      by rw [gap_cyl, width, hY, one_mul]⟩
  obtain ⟨Y, Z, f, hY, hm, hf⟩ := onto u
  exact ⟨_, Z, _, _, amp h Y (by rw [hY]; norm_num),
    by rw [gap_cyl, width, hY, one_mul], ⟨⟨_, g.cyl Y, f, hm, hf⟩⟩⟩

end Build
end OAI.ArithmeticGeometry.Langlands.Viaduct.Riser
