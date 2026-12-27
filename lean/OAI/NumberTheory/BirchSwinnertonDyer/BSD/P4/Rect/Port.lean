module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.Projection
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.PortExposure

/-!
# Floor comparison on ports
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

open _root_.CategoryTheory CategoryTheory Limits Category SharedCat

universe v
variable {p : Cfg} {C D : Type*} [Category.{v} C] [Abelian C] [Category.{v} D] [Abelian D]
  {X : Raw p C} {Y : Raw p D} {x : Valid X} {y : Valid Y}
  {f g : Flooring p} (h : f ≤ g)

namespace Valid
variable (x)

/-- In particular any comparison on ports is already determined by L. -/
lemma LV_epi [fl : Flooring p] (i) : Epi (x.LV.app i) := by
  have := x.GR_epi i
  constructor
  intro _ a b e
  refine (x.V_app i).port_ext e ?_
  rw [← cancel_epi (x.GR.app i), ← assoc, ← assoc,
    eq_neg_of_add_eq_zero_right (x.V_app i).port_balance,
    Preadditive.neg_comp, Preadditive.neg_comp, assoc, assoc, e]

lemma exists_raiseV :
    ∃ q : x.V (fl := f) ⟶ x.V (fl := g),
      x.LV (fl := f) ≫ q = x.LV (fl := g) ∧
      x.RV (fl := f) ≫ q = x.raiseR h ≫ x.RV (fl := g) :=
  (x.V_ses (fl := f)).port_desc _ _ (by
    rw [GR_raiseR_assoc]
    exact (x.V_ses (fl := g)).port_balance)

def raiseV (h : f ≤ g) : x.V (fl := f) ⟶ x.V (fl := g) :=
  (x.exists_raiseV h).choose

lemma LV_raiseV :
    x.LV (fl := f) ≫ x.raiseV h = x.LV (fl := g) :=
  (x.exists_raiseV h).choose_spec.1

@[reassoc] lemma LV_raiseV_app (i) :
    (x.LV (fl := f)).app i ≫ (x.raiseV h).app i = (x.LV (fl := g)).app i :=
  NatTrans.congr_app (x.LV_raiseV h) i

lemma RV_raiseV :
    x.RV (fl := f) ≫ x.raiseV h = x.raiseR h ≫ x.RV (fl := g) :=
  (x.exists_raiseV h).choose_spec.2

lemma raiseV_self (i) : (x.raiseV (le_refl f)).app i = 𝟙 _ := by
  have := x.LV_epi (fl := f) i
  rw [← cancel_epi ((x.LV (fl := f)).app i), LV_raiseV_app, comp_id]

lemma raiseV_trans {l : Flooring p} (k : g ≤ l) (i) :
    (x.raiseV h).app i ≫ (x.raiseV k).app i = (x.raiseV (h.trans k)).app i := by
  have := x.LV_epi (fl := f) i
  rw [← cancel_epi ((x.LV (fl := f)).app i), LV_raiseV_app_assoc, LV_raiseV_app, LV_raiseV_app]

lemma raiseV_iso (i : Finset ℝ) (e : Set.EqOn f.level g.level i) :
    IsIso ((x.raiseV h).app i) := by
  have := x.raiseR_iso h e
  refine (x.V_app (fl := f) i).port_iso (x.V_app (fl := g) i)
    (𝟙 _) (𝟙 _) ((x.raiseR h).app i)
    ?_ ?_ ?_ (NatTrans.congr_app (x.RV_raiseV h) i)
  · rw [comp_id, id_comp]
  · rw [GR_raiseR_app, id_comp]
  · rw [LV_raiseV_app, id_comp]

attribute [local instance] coH_additive

variable {r : Rate p} {J : Finset ℝ}

lemma raiseV_quasi (s : StableOn X r ↑J) (m : 3 ≤ J.card)
    (n : ℤ) (hn : n + 3 ≤ J.card) :
    QuasiIsoAt ((co J).map (x.raiseV h)) n := by
  let S := x.lr (fl := f)
  let T := x.lr (fl := g)
  have w := (co_ses (x.V_ses (fl := f) S) J).ladder
    (co_ses (x.V_ses (fl := g) T) J)
    (𝟙 _) ((co J).map (S.map T (𝟙 _) (x.raiseR h))) ((co J).map (x.raiseV h))
    (by rw [id_comp, ← Functor.map_comp, BinSum.lift_map, comp_id, GR_raiseR])
    (by rw [← Functor.map_comp, ← Functor.map_comp, BinSum.map_desc,
      BinSum.desc_comp, LV_raiseV, RV_raiseV, id_comp])
  have q (i : ℤ) (hi : i + 2 ≤ J.card) :
      QuasiIsoAt ((co J).map (S.map T (𝟙 _) (x.raiseR h))) i := by
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have : IsIso ((coH J i).map (x.raiseR h)) :=
      (quasiIsoAt_iff_isIso_homologyMap _ _).mp (x.raiseR_quasi h s m i hi)
    change IsIso ((coH J i).map _)
    rw [BinSum.image_map]
    infer_instance
  exact w.quasiIsoAt₃ n inferInstance (q n (by omega)) inferInstance (q _ (by omega))

end Valid

lemma Between.VMap_raiseV (m : Between x y) (i) :
    m.t.pip.map ((x.raiseV h).app i) ≫ (m.VMap (fl := g)).app i =
      (m.VMap (fl := f)).app i ≫ (y.raiseV h).app i := by
  have := x.LV_epi (fl := f) i
  rw [← cancel_epi (m.t.pip.map ((x.LV (fl := f)).app i)),
    ← assoc, ← Functor.map_comp, Valid.LV_raiseV_app, m.LV_VMap (fl := g),
    m.LV_VMap_assoc (fl := f), Valid.LV_raiseV_app]

variable (x y)

lemma Valid.raiseV_vmap (F : Tunnel C D) (m : X.post F.base ⟶ Y) (i) :
    F.pip.map ((x.raiseV h).app i) ≫ (x.vmap (fl := g) y F m).app i =
      (x.vmap (fl := f) y F m).app i ≫ (y.raiseV h).app i :=
  (show Between x y from ⟨F,m⟩).VMap_raiseV h i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
