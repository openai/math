module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Gear
public import OAI.NumberTheory.BSD.RADCOM.Cat.Saturation.Embed
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Valid
import OAI.NumberTheory.BSD.RADCOM.C07.C.Link.Test

/-!
# Choosing the common spectator
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot

open Sheet Pen Filter Topology
open scoped Quaternion

set_option maxHeartbeats 60000

open Eul

variable {T : Tower} {C : Sheet} [T.Laws] [C.Tensor] [C.Length] [C.Rectangle]
  [C.ProductLength] [C.Linear KB] [C.Biexact] {Y : Tests T C} (hy : Y.Good)
  (r : Recipe)
include hy

theorem exists_gears [UPTheory] [C.Reg] [C.Sat]
    (supply : ∀ x : ℝ, 0 < x → ∃ X : C.Ob, X.rk = x) :
    ∃ U : C.Ob, U.rk = 1 ∧ ∀ q : ℍ, ‖q‖ = 1 →
      ∃ g : Gear T C r, g.Valid ∧ g.Y = Y ∧ g.U = U ∧ g.e.q = q := by
  classical
  choose M hM using fun n => supply _ (Geo.normalize_pos n)
  let edge (q : {q : ℍ // ‖q‖ = 1}) : Edge := ⟨r.a, r.b, q.val, r.ab, q.property⟩
  let A q c n := (Y {edge q}).obj (r.slot c n).part
  have price q c n (hs : (r.slot c n).Good) :
      (A q c n).rk = (r.slot c n).plan.price := by
    have hm : (r.slot c n).part ∈ (Y {edge q}).dom :=
      LinkRay.test_mem hy.toValid rfl rfl hs.price_pos
    have h := hy.tuned.scale (X := 1) trivial (.singleton _) hm
    rw [one_mul, Ob.rk_one, one_mul, Slot.part,
      LinkRay.test_moment hy.test.toMoments rfl rfl] at h
    exact h
  let X q c n := (A q c n * M n).cols (Fin (r.slot c n).count)
  have small q c n (hs : (r.slot c n).Good) : (X q c n).rk ≤ 1 := by
    unfold X
    rw [Ob.rk_cols, Ob.rk_mul, price q c n hs, hM, Nat.card_fin, ← mul_assoc]
    exact hs.cheap
  let I := {q : ℍ // ‖q‖ = 1} × {p : ℚ × ℕ // (r.slot p.1 p.2).Good}
  obtain ⟨U,hr,hU⟩ := Sat.embed_small supply (fun i : I => X i.1 i.2.val.1 i.2.val.2)
    (fun i => small _ _ _ i.2.property)
  refine ⟨U, hr, fun q0 hq => ?_⟩
  let q : {q : ℍ // ‖q‖ = 1} := ⟨q0,hq⟩
  have he c n : ∃ e : Fin (r.slot c n).count → C.Arr, (r.slot c n).Good →
      SubRow (A q c n * (M n * U)) U e := by
    by_cases hs : (r.slot c n).Good
    · obtain ⟨f,hf,hm⟩ := hU ⟨q,(c,n),hs⟩
      rw [← mul_assoc]
      exact ⟨_, fun _ => ((StackRow.cols _).mul_right U).comp hf hm⟩
    · exact ⟨fun _ => U.id, fun h => (hs h).elim⟩
  choose e he' using he
  refine ⟨⟨Y, edge q, U, fun n => M n * U, e⟩,
    ⟨hy, rfl, rfl, hr, ?_, he' _ _⟩, rfl, rfl, rfl⟩
  intro n
  change (M n * U).rk = _
  rw [Ob.rk_mul,hM,hr,mul_one]

end OAI.NumberTheory.BSD.RADCOM.Rot
