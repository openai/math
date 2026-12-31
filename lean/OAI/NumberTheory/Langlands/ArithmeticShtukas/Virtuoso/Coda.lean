module

public import OAI.NumberTheory.Langlands.WireTransverse
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.PP.CutsBasic
import Mathlib.Tactic.Linarith

/-!
# Disjoint graph compression

Horizontal-patch separation device: two distinct actions on a transverse wire system
can be separated by a *square graph*, disjoint from the other translate, made with
a universally transverse first coordinate. See `coda`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso

open scoped Ac

variable {C : Ac} [Tensor C] {S : WireSys C}
variable {g h : S.Emb S} {A Y : C}

/-- Universally charted square graph. -/
structure Coda (S : WireSys C) where
  A : C
  x : S.pred A
  W : C
  Y : C
  f : Mor (A ⊗ₒ W) (bip Y Y)
  massW : S.mass W = 1
  massY : S.mass Y = rk x
  pos : 0 < S.mass Y
  fst (T : WireSys C) (e : T.mass = S.mass)
    (x' : T.pred A) (hr : rk x' = S.mass Y) (hf : T.Flat x') :
    T.map bip.fst (T.map f (T.ten.cyl W x')) = ⊤

def Coda.rel (c : Coda S) : S.pred (bip c.Y c.Y) :=
  S.map c.f (S.ten.cyl c.W c.x)

theorem rk_map_le (f : Mor A Y) (x : S.pred A) : rk (S.map f x) ≤ rk x := by
  rw [S.rk_map_eq_sub]
  exact sub_le_self _ (S.rk_nonneg _)

theorem Coda.rk_rel [S.Independent] (c : Coda S) : rk c.rel = S.mass c.Y := by
  apply le_antisymm
  · rw [c.massY]
    refine (rk_map_le _ _).trans ?_
    rw [S.rk_cyl, c.massW, mul_one]
  · have hf : S.map bip.fst c.rel = ⊤ :=
      c.fst _ rfl _ c.massY.symm (WireSys.flat_of_independent _)
    simpa only [hf, S.rk_top] using rk_map_le bip.fst c.rel

private theorem bot_of_full (f : Mor A Y) (x : S.pred A)
    (hf : rk (S.map f x) = rk x) : x ⊓ S.pre f ⊥ = ⊥ := by
  rw [S.rk_map_eq_sub] at hf
  exact (eq_of_le_of_rk_ge bot_le (by rw [S.rk_bot]; linarith)).symm

/-- Keep only the unmatched rank by transverse slicing at the overlap. -/
private theorem slice [S.HasTransverse] (hne : g ≠ h) :
    ∃ (A : C) (x : S.pred A), 0 < rk x ∧ g x ⊓ h x = ⊥ := by
  obtain ⟨A, x, hx⟩ : ∃ (A : C) (x : S.pred A), g x ≠ h x := by
    by_contra! e
    exact hne (WireSys.Emb.ext (fun x => e _ x))
  let z := g x ⊓ h x
  have hlt : rk z < rk x := by
    by_contra! hi
    have hg : z = g x := eq_of_le_of_rk_ge inf_le_left (by rwa [g.rk_app])
    have hh : z = h x := eq_of_le_of_rk_ge inf_le_right (by rwa [h.rk_app])
    exact hx (hg.symm.trans hh)
  obtain ⟨Y, hY⟩ := S.exists_mass _ (S.rk_nonneg z)
  obtain ⟨W, p, hW, hp⟩ := S.transverse A Y
  refine ⟨_, S.ten.cyl W x ⊓ S.pre p ⊥, ?_, ?_⟩
  · have e := hp x
    rw [hY, min_eq_right hlt.le, S.rk_map_eq_sub, S.rk_cyl, hW, mul_one] at e
    linarith
  · rw [g.app_inf, h.app_inf, g.app_cyl, h.app_cyl, g.app_pre, h.app_pre, g.app_bot,
      h.app_bot, inf_inf_inf_comm, inf_idem, ← S.ten.cyl_inf]
    apply bot_of_full _ (S.ten.cyl W z)
    rw [hp, S.rk_cyl, hW, mul_one, hY, min_self]

/-- Second coordinate transverse on the two translated cuts' sum. -/
private theorem second [S.HasTransverse] (hne : g ≠ h) :
    ∃ (A : C) (x : S.pred A) (Y : C) (q : Mor A Y),
      S.mass Y = rk x ∧ 0 < rk x ∧ rk (g x ⊔ h x) = rk x + rk x ∧
      rk ((g x ⊔ h x) ⊓ S.pre q ⊥) = rk x := by
  obtain ⟨A, x, hx, hx'⟩ := slice hne
  have hm : rk (g x ⊔ h x) = rk x + rk x := by
    simpa only [hx', S.rk_bot, add_zero, g.rk_app, h.rk_app] using rk_sup_add_rk_inf (g x) (h x)
  obtain ⟨Y, hY⟩ := S.exists_mass _ hx.le
  obtain ⟨W, q, hW, hq⟩ := S.transverse A Y
  have e := hq (g x ⊔ h x)
  rw [hY, S.rk_map_eq_sub, S.rk_cyl, hW, mul_one, hm, min_eq_right (by linarith)] at e
  refine ⟨_, S.ten.cyl W x, _, q, ?_⟩
  rw [S.mass_tensor, S.rk_cyl, g.app_cyl, h.app_cyl, ← S.ten.cyl_sup,
    S.rk_cyl, hW, hY, hm, mul_one, mul_one]
  exact ⟨rfl, hx, rfl, by linarith⟩

private theorem ker_le {Z : C} (f : Mor A Y) (p : Mor Y Z) :
    S.pre f ⊥ ≤ S.pre (f ≫ₐ p) ⊥ := by
  rw [S.pre_seq]
  exact S.pre_mono _ bot_le

/-- Two-coordinate map injective on a cut if the first tests the second's kernel. -/
private theorem rk_pair (J : S.pred A) (q : Mor A Y) {W : C} (hW : S.mass W = 1)
    (p : Mor (A ⊗ₒ W) (Y ⊗ₒ W))
    (hp : rk (S.map p (S.ten.cyl W (J ⊓ S.pre q ⊥))) = rk (J ⊓ S.pre q ⊥)) :
    rk (S.map (bip.lift p (q ▷ₐ W)) (S.ten.cyl W J)) = rk J := by
  let f := bip.lift p (q ▷ₐ W)
  have hp0 : S.ten.cyl W (J ⊓ S.pre q ⊥) ⊓ S.pre p ⊥ = ⊥ := by
    apply bot_of_full
    rw [hp, S.rk_cyl, hW, mul_one]
  rw [S.ten.cyl_inf, S.ten.cyl_pre, S.ten.cyl_bot] at hp0
  have hf0 : S.ten.cyl W J ⊓ S.pre f ⊥ = ⊥ := by
    apply le_bot_iff.mp
    refine le_trans ?_ hp0.le
    have h1 := ker_le (S := S) (bip.lift p (q ▷ₐ W)) bip.fst
    have h2 := ker_le (S := S) (bip.lift p (q ▷ₐ W)) bip.snd
    rw [bip.lift_fst] at h1
    rw [bip.lift_snd] at h2
    exact le_inf (inf_le_inf le_rfl h2) (inf_le_right.trans h1)
  rw [S.rk_map_eq_sub, hf0, S.rk_bot, sub_zero, S.rk_cyl, hW, mul_one]

theorem coda [S.Independent] (tr : UniversalTransverse S.mass) (hne : g ≠ h) :
    ∃ c : Coda S, g c.rel ⊓ h c.rel = ⊥ := by
  have := tr.hasTransverse S rfl
  obtain ⟨A, x, Y, q, hY, hx, hj, hk⟩ := second hne
  obtain ⟨W, p, hW, hp⟩ := tr.projection A Y
  have hym : S.mass (Y ⊗ₒ W) = S.mass Y := by rw [S.mass_tensor, hW, mul_one]
  let c : Coda S := ⟨A, x, W, Y ⊗ₒ W, bip.lift p (q ▷ₐ W), hW, hym.trans hY,
    by rwa [hym, hY], fun T e x' hr hf => by
      apply eq_of_le_of_rk_ge le_top
      rw [T.rk_top, ← T.map_seq, bip.lift_fst, hp T e x' hf, hr, e, hym, min_self]⟩
  refine ⟨c, ?_⟩
  have hj' : rk (g c.rel ⊔ h c.rel) = S.mass c.Y + S.mass c.Y := by
    change rk (g (S.map (bip.lift p (q ▷ₐ W)) (S.ten.cyl W x)) ⊔
      h (S.map (bip.lift p (q ▷ₐ W)) (S.ten.cyl W x))) = S.mass (Y ⊗ₒ W) + _
    rw [g.app_map, h.app_map, g.app_cyl, h.app_cyl, ← S.map_sup, ← S.ten.cyl_sup,
      rk_pair _ q hW p, hj, hym, hY]
    rw [hp S rfl _ (WireSys.flat_of_independent _), hk, hY, min_self]
  symm
  apply eq_of_le_of_rk_ge bot_le
  have e := rk_sup_add_rk_inf (g c.rel) (h c.rel)
  rw [hj', g.rk_app, h.rk_app, c.rk_rel] at e
  rw [S.rk_bot]
  exact (add_left_cancel (e.trans (add_zero _).symm)).le

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso
