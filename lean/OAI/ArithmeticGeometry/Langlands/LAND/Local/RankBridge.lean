module

public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
import OAI.NumberTheory.Langlands.CutsShear
import OAI.NumberTheory.Langlands.PP.Prod

/-! # Matching wire predicates via ranks of arrows -/

public section
namespace OAI.ArithmeticGeometry.Langlands.LAND.Local

open NumberTheory.Langlands

open scoped Ac

variable {C : Ac.{0}} [Tensor C] (S T : WireSys C)

theorem rankBridge
    (h : ∀ {X Y : C} (f : Mor X Y), rk (T.map f ⊤) = rk (S.map f ⊤))
    (d : ∀ {X} (p : S.pred X), ∃ (Y : C) (f : Mor Y X), p = S.map f ⊤) :
    Nonempty (S.Emb T) := by
  have desc (U : WireSys C) {X Y Z} (f : Mor X Z) (g : Mor Y Z) :
      U.map (bip.desc f g) ⊤ = U.map f ⊤ ⊔ U.map g ⊤ := by
    rw [← U.prod_top_top, PP.map_desc_prod]
  have mono {X Y Z} (f : Mor X Z) (g : Mor Y Z)
      (k : S.map f ⊤ ≤ S.map g ⊤) : T.map f ⊤ ≤ T.map g ⊤ := by
    have t := h (bip.desc f g)
    rw [desc, desc, sup_eq_right.mpr k, ← h] at t
    rw [← sup_eq_right]
    exact (eq_of_le_of_rk_ge le_sup_right t.le).symm
  have m {X} (p : S.pred X) :
      ∃ q, ∀ {Y} (f : Mor Y X), p = S.map f ⊤ → q = T.map f ⊤ := by
    obtain ⟨Y, g, rfl⟩ := d p
    exact ⟨T.map g ⊤, fun _ k => le_antisymm (mono _ _ k.le) (mono _ _ k.ge)⟩
  choose e eq using @m
  have act {X Y : C} (f : Mor X Y) : e (S.map f ⊤) = T.map f ⊤ := by
    exact eq (S.map f ⊤) f rfl
  have top {X} : e (⊤ : S.pred X) = ⊤ := by simpa using act (aid X)
  have map {X Y : C} (f : Mor X Y) (p) : e (S.map f p) = T.map f (e p) := by
    obtain ⟨_, g, rfl⟩ := d p
    rw [act, ← PP.map_seq, ← PP.map_seq, act]
  have r {X} (p : S.pred X) : rk (e p) = rk p := by
    obtain ⟨_, f, rfl⟩ := d p
    rw [act, h]
  have join {X} (p q : S.pred X) : e (p ⊔ q) = e p ⊔ e q := by
    obtain ⟨_, f, rfl⟩ := d p
    obtain ⟨_, g, rfl⟩ := d q
    rw [act, act, ← desc, ← desc, act]
  have meet {X} (p q : S.pred X) : e (p ⊓ q) = e p ⊓ e q := by
    apply eq_of_le_of_rk_ge
    · rw [le_inf_iff, ← sup_eq_right, ← sup_eq_right (a := e _) (b := e q), ← join, ← join]
      simp
    · have t := rk_sup_add_rk_inf (e p) (e q)
      rw [← join, r, r, r, ← rk_sup_add_rk_inf p q] at t
      exact le_of_eq ((add_left_cancel t).trans (r _).symm)
  have prod {X Y : C} (p : S.pred X) (q : S.pred Y) :
      e (S.prod p q) = T.prod (e p) (e q) := by
    rw [PP.prod_eq_sup, PP.prod_eq_sup, join, map, map]
  refine ⟨{
    app := e
    app_top := top
    app_bot := by
      intro X
      simpa using act (0 : Mor X X)
    app_sup := join
    app_inf := meet
    app_map := map
    app_pre := fun f =>
      PP.pre_nat_of_shear _ _ f f e e e prod (map _) top meet
    rk_app := r
    app_cyl := ?_ }⟩
  intro Y X p
  obtain ⟨_, f, rfl⟩ := d p
  rw [act, S.ten.cyl_map, T.ten.cyl_map, map, S.ten.cyl_top, T.ten.cyl_top, top]

end OAI.ArithmeticGeometry.Langlands.LAND.Local
