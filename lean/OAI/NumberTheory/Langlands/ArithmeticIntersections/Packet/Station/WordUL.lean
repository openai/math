module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Run
import OAI.NumberTheory.Langlands.RankUL.ArrayUL
import OAI.NumberTheory.Langlands.RawPP.Height.TensorBound
import OAI.NumberTheory.Langlands.RankUL.HeightULExists
import OAI.NumberTheory.Langlands.HeightULBasic
import OAI.NumberTheory.Langlands.RankUL.WindowULExists
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.RankUL.ULArr
import OAI.NumberTheory.Langlands.ULExist

/-!
# WordUL and height/window ultraproducts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup
open scoped Topology


namespace Station.WordUL

variable {I : Type}

private theorem unitUL (U : UFrame I) (S : UnitPP ℝ) :
    ∃ T : UnitPP ℝ, Nonempty (RankPP.UL U (fun _ => S.toRankPP) T.toRankPP) := by
  have b : RankPP.Bdd U (fun _ => S.toRankPP) :=
    fun _ => ⟨_, .of_forall fun _ => le_rfl⟩
  obtain ⟨A, ⟨Q⟩⟩ := b.exists_ul
  refine ⟨⟨A, ?_⟩, ⟨Q⟩⟩
  rw [← Q.cls_top]
  exact tendsto_nhds_unique (Q.tendsto_len _) (tendsto_const_nhds.congr fun _ => S.len_one.symm)

theorem exists_kit (U : UFrame I) (K : WordKit) :
    ∃ L : WordKit, Nonempty (WordUL U K L) := by
  choose T Q0 using fun X => unitUL U (K.sys X)
  let Q X := (Q0 X).some
  let F {X Y : Word} (f : X.Ar Y) :=
    (Q X).mapEmb (Q Y) (fun _ => ⟨K.cyl f, K.len_cyl f⟩)
  have c {X Y : Word} (f : X.Ar Y) {a} (p : I → (K.sys X).pred a) :
      (Q Y).cls (fun i => K.cyl f (p i)) = (F f).toHom ((Q X).cls p) :=
    ((Q X).mapEmb_cls (Q Y) (fun _ => ⟨K.cyl f,K.len_cyl f⟩) p).symm
  refine ⟨{ sys := T
            cyl := fun f => (F f).toHom
            cyl_refl := ?_
            cyl_seq := ?_
            len_cyl := fun f => (F f).len_app
            len_rect := ?_ }, ⟨⟨Q, c⟩⟩⟩
  · intro X a x
    obtain ⟨p, rfl⟩ := (Q X).surj x
    rw [← c]
    exact (Q X).cls_congr (.of_forall fun i => K.cyl_refl _)
  · intro X Y Z f g a x
    obtain ⟨p, rfl⟩ := (Q X).surj x
    rw [← c, ← c f, ← c g]
    exact (Q Z).cls_congr (.of_forall fun i => K.cyl_seq ..)
  · intro X Y a b x y
    obtain ⟨p, rfl⟩ := (Q X).surj x
    obtain ⟨q, rfl⟩ := (Q Y).surj y
    rw [← c, ← c, ← (Q _).cls_rect]
    exact tendsto_nhds_unique ((Q _).tendsto_len _)
      ((((Q X).tendsto_len p).mul ((Q Y).tendsto_len q)).congr fun i => (K.len_rect ..).symm)

variable {U : UFrame I} {K L : WordKit} (Q : WordUL U K L)

private theorem len_full {X Y : Word} (f : X.Ar Y) (a) :
    (K.sys Y).len (⊤ : (K.sys Y).pred a) = (K.sys X).len (⊤ : (K.sys X).pred a) := by
  simpa using (K.len_cyl f (⊤ : (K.sys X).pred a))

private theorem bound (h : K.Height) {X Y : Word} {a b}
    (p : (K.sys X).pred a) (q : (K.sys Y).pred b) :
    (h (X.pair Y)).TensorBound (K.cyl (X.inl Y) p) (K.cyl (X.inr Y) q)
      (h X p) (h Y q) := by
  constructor
  · rw [K.len_cyl, K.len_cyl]; exact h.rect_le p q
  · rw [K.len_cyl, K.len_cyl, len_full (X.inl Y) a, len_full (X.inr Y) b]
    exact h.corect_le p q

theorem exists_height [U.CI] (h : I → K.Height) :
    ∃ k : L.Height, ∀ X, (Q.atWord X).IsHeightUL (fun i => h i X) (k X) := by
  choose k hk using fun X => (Q.atWord X).exists_height (fun i => h i X)
  have t {X Y : Word} {a b} (x : (L.sys X).pred a) (y : (L.sys Y).pred b) :
      (k (X.pair Y)).TensorBound (L.cyl (X.inl Y) x) (L.cyl (X.inr Y) y) (k X x) (k Y y) := by
    obtain ⟨p, rfl, tp⟩ := (hk X).recover x
    obtain ⟨q, rfl, tq⟩ := (hk Y).recover y
    rw [← Q.cyl, ← Q.cyl]
    refine .of_limit (k := fun i => h i (X.pair Y)) tp tq
      ((Q.atWord _).tendsto_len _) ((Q.atWord _).tendsto_len _) ?_
      (.of_forall fun i => bound (h i) _ _) ?_ ?_
    · intro c; rw [← (Q.atWord _).cls_top]; exact (Q.atWord _).tendsto_len _
    · rw [← (Q.atWord _).cls_rect]
      exact fun t => (hk _).le_of_le _ t
    · rw [← (Q.atWord _).cls_corect]
      exact fun t => (hk _).le_of_le _ t
  refine ⟨⟨k, ?_, ?_, ?_⟩, hk⟩
  · intro X Y f a x
    obtain ⟨p, rfl, tp⟩ := (hk X).recover x
    rw [← Q.cyl]
    exact (hk Y).le_of_le _ tp (.of_forall fun i => (h i).cyl_le f _)
  · intro X Y a b x y
    simpa only [L.len_cyl] using (t x y).rect
  · intro X Y a b x y
    simpa only [L.len_cyl, len_full (X.inl Y) a, len_full (X.inr Y) b] using (t x y).corect

theorem exists_window (W : I → K.Window) {s : ℝ}
    (t : Tendsto (fun i => (W i).scale) U.f (𝓝 s)) :
    ∃ V : L.Window, V.scale = s ∧ ∀ X,
      Nonempty ((Q.atWord X).WindowUL (fun i => W i X) (V X)) := by
  have t' (X) : Tendsto (fun i => (W i X).scale) U.f (𝓝 s) := by simpa
  choose V R0 using fun X => (Q.atWord X).exists_window (fun i => W i X) (t' X)
  let R X := (R0 X).some
  refine ⟨⟨V, s, fun X => tendsto_nhds_unique (R X).tendsto_scale (t' X), ?_⟩, rfl, R0⟩
  intro X Y f
  choose F l c using fun i => (W i).compat f
  let e := (R X).toRankUL.mapEmb (R Y).toRankUL (fun i => ⟨F i, l i⟩)
  refine ⟨e.toHom, e.len_app, ?_⟩
  intro a x
  obtain ⟨p, rfl⟩ := (Q.atWord X).surj x
  rw [← Q.cyl, ← (R X).cls_sp, ← (R Y).cls_sp]
  exact ((R X).toRankUL.mapEmb_cls (R Y).toRankUL (fun i => ⟨F i, l i⟩) _).trans
    ((R Y).toRankUL.cls_congr (.of_forall fun i => c i _))

theorem rect (W : I → K.Window) (V : L.Window)
    (R : ∀ X, (Q.atWord X).WindowUL (fun i => W i X) (V X))
    (r : ∀ᶠ i in U.f, (W i).Rect) :
    V.Rect := by
  intro X Y a b x y
  obtain ⟨p, rfl⟩ := (Q.atWord X).surj x
  obtain ⟨q, rfl⟩ := (Q.atWord Y).surj y
  dsimp only
  rw [← Q.cyl, ← Q.cyl, ← (Q.atWord _).cls_rect, ← (R _).cls_sp,
      ← (R _).cls_sp, ← (R _).cls_sp, ← (R _).toRankUL.cls_rect]
  exact (R _).toRankUL.cls_congr (r.mono fun i hi => hi _ _)

end Station.WordUL
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
