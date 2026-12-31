module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Carrying
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceMove
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.WinMove

/-!
# Spooling along a diagonal
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open Arith Filter

variable {I : Type} {U : UFrame I} {R S : Arith}
  {d : Passage U (fun _ => R) S} {m : Map R S} {v : R.Place} {w : S.Place}

private theorem via_grow (a b : ℝ) (A B : R.Bundle)
    (e : IsoA A.obj B.obj) (X : Sb (v.reduce a b A.obj)) :
    (v.grow a b A X).via B e = v.grow a b B (((v.reduce a b).map e.hom).push X) := by
  apply Place.Lat.ext
  rw [Place.Lat.form_via, Form.reframe_eq_iff]
  exact ⟨(v.integral_grow_iff _ _ _ _ e.hom _ _).mpr le_rfl,
    (v.integral_grow_iff _ _ _ _ e.inv _ _).mpr (by rw [← Mor.seq_push, ← AF.map_seq]; simp)⟩

variable [GoodModelAPI]

theorem win_diagonal_grow (diag : Diagonal d m) (h : m.place v = w)
    (br : PlaceBridge d (fun _ => v) w) (A : R.Bundle) (a b : ℝ)
    (X : Sb (v.reduce a b A.obj)) :
    w.grow a b (m.bundle A) (br.win (diag.bridge A) a b (fun _ => X)) =
      m.lat h (v.grow a b A X) := by
  have scalar (A : R.Bundle) (c : ℝ) :
      m.lat h (v.scalarLat A c) = w.scalarLat (m.bundle A) c := by
    simp [Place.Lat.scalarLat_eq]
  have mem : m.lat h (v.grow a b A X) ∈
      Set.Icc (w.scalarLat _ (min a b)) (w.scalarLat _ b) := by
    rw [← scalar, ← scalar]
    exact ⟨m.form_mono (v.grow_lower a b A X), m.form_mono (v.grow_upper a b A X)⟩
  obtain ⟨Y, e⟩ := (w.growEquiv a b (m.bundle A)).surjective ⟨_, mem⟩
  have ye : w.grow a b _ Y = m.lat h (v.grow a b A X) := congrArg Subtype.val e
  refine eq_of_le_of_rk_ge ?_ (ge_of_eq ?_)
  · obtain ⟨B, f, rfl⟩ := v.exists_range_reduce A a b X
    rw [← ye, Place.grow_le_grow, br.win_reduce_range _ _ _ (diag.bridge B),
      diag.mor, ← Mor.push_top]
    apply (w.integral_grow_iff a b (m.bundle B) (m.bundle A) (m.c.map f) ⊤ Y).mp
    rw [ye, Place.grow_top,
      ← scalar, ← v.grow_top a, AddMap.bundle_map]
    apply m.integral_form_map
    rw [Place.integral_grow_iff, Mor.push_top]
  · rw [Map.rank_lat, Place.rank_grow, Place.rank_grow]
    exact congrArg₂ _ (congrArg (· * min a b) (tendsto_nhds_unique
      (diag.bridge A).tendsto_rank tendsto_const_nhds))
      (tendsto_nhds_unique (br.tendsto_len_win _ _) tendsto_const_nhds)

namespace ReelCase

variable {p : ℕ} [Fact p.Prime] (diag : Diagonal d m) (h : m.place v = w)
  (br : PlaceBridge d (fun _ => v) w) (f : ReelCase p v) (g : ReelCase p w)

theorem spools_diagonal (a : PosReal) (X : Block)
    (e : IsoA (m.bundle (f.bundle a X)).obj (g.bundle a X).obj) :
    Spools br (fun _ => f) g a X ((diag.bridge (f.bundle a X)).via e) ↔
      ∀ (F : Twist p X X) (c : ℝ), F.Good → 0 ≤ c → F.Bound c →
        (m.lat h (f.imprint a F c)).via (g.bundle a X) e = g.imprint a F c := by
  refine forall_congr' fun F => forall_congr' fun c => forall_congr' fun _ =>
    forall_congr' fun hc => forall_congr' fun _ => ?_
  rw [br.win_via, ← grow_chip _ _ _ hc, ← grow_chip g _ _ hc,
    ← win_diagonal_grow diag h br, via_grow]
  simp only [le_antisymm_iff, Place.grow_le_grow]

include diag in
theorem diagonal : Along br (fun _ => f) g ↔ Across h f g := by
  refine forall_congr' fun a => forall_congr' fun X => ⟨?_, ?_⟩
  · rintro ⟨q, hq⟩
    refine ⟨(diag.bridge _).comp q, (spools_diagonal diag h br f g a X _).mp ?_⟩
    rwa [Bridge.via_comp]
  · rintro ⟨e, he⟩
    exact ⟨_, (spools_diagonal diag h br f g a X e).mpr he⟩

end ReelCase

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
