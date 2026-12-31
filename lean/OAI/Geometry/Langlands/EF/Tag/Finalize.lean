module

public import OAI.Geometry.Langlands.EF.Tag.Ladder
public import OAI.Geometry.Langlands.EF.UniversalAPI
import OAI.Geometry.Langlands.EF.Tag.Render
import OAI.Geometry.Langlands.EF.Tag.Iterate
import OAI.Geometry.Langlands.EF.BatchVolume
import OAI.Geometry.Langlands.EF.XorOps
import OAI.Geometry.Langlands.EF.Rewire.Repack
import OAI.Tactic.Langlands.Grows
import OAI.Tactic.Langlands.Evas

/-!
# Finalizing the reduction from tag removal to the cell and one-step lemmas

* Direct trivalent tensor identities for small tags.
* The one-bit XV lemma needed in rendering.
* Size estimates.
-/

noncomputable section
namespace OAI.Geometry.Langlands.EF.Tag

open Filter

/-- Cost for checking that reads from an `N`-slot table give
the specified values (of width `w`). -/
def cost (N w : ℕ) :=
  126 * (N + N) * (w + Nat.clog 2 (N + N) + 1) * (Nat.clog 2 (N + N) + 1)^2 + N * w

lemma check {A B I : Type} [Bits A] [Bits B] [Finite I]
    (hi : Nat.card I = Nat.card A) :
    TV (cost (Nat.card A) (width B))
      (fun t : ((A → B) × (I → A)) × (I → B) =>
        iv (∀ i, t.1.1 (t.1.2 i) = t.2 i)) := by
  simp only [← show ∀ t : ((A → B) × (I → A)) × (I → B),
    batch t.1.1 t.1.2 = t.2 ↔ ∀ i, t.1.1 (t.1.2 i) = t.2 i from fun _ => funext_iff]
  refine TC.batch.graph.mono ?_
  rw [cost, width_fun, hi]

/-- Sum over would-be inverses picks out bijections. -/
lemma inverse {A : Type} [Finite A] (f : A → A) (P : Prop) :
    ∑ᶠ g, iv (Function.LeftInverse g f ∧ P) =
      iv (Function.Bijective f ∧ P) := by
  by_cases h : Function.Bijective f
  · let e := Equiv.ofBijective _ h
    have he : Function.LeftInverse e.symm f := e.left_inv
    rw [finsum_eq_single _ (⇑e.symm)]
    · simp [he, h]
    · intro g ne
      have hn : ¬ Function.LeftInverse g f := fun hg =>
        ne (funext <| h.surjective.forall.mpr (fun x => (hg x).trans (he x).symm))
      simp [hn]
  · have hn (g) : ¬ Function.LeftInverse g f :=
      fun hg => h (Finite.injective_iff_bijective.mp hg.injective)
    simp [hn, h]

lemma direct {g w : ℕ} :
    TV (cost (2 ^ g) (g + w) + 2 ^ g * g) (tag (g := g) (w := w)) := by
  -- Via one read-check. Read (at each target)
  -- the inverse address and incoming payload.
  let r (t : TagPins g w × (BitVec g → BitVec g)) :=
    ((fun i => (t.2 i, (t.1 i).2.2), fun i => (t.1 i).1), fun i => (i, (t.1 i).2.1))
  have rr : Rewire r := by
    apply Rewire.of_zero
    unfold r
    tvolume
    simp
  refine ((((check rfl).rewire rr).trace).congr ?_).mono ?_
  · intro t
    simp only [r, Prod.mk.injEq, forall_and, tag]
    exact (inverse _ _).trans (congrArg iv (by simp [eq_comm]))
  · rw [width_prod, width_fun, Bits.card]
    simp

lemma raw : RawTags := by
  intro W
  evas g =>
    refine direct.mono ?_
    evprove =>
      grows unfold [cost, weight]

namespace Render

variable {s : Scale} {I : Type} [Finite I]

lemma valTV (e : Addr s ≃ Workers s) (hi : Nat.card I = groupSize s) :
    TV (cost s.T 1) (routeVal (I := I) (α := Bool) e) := by
  let r (x : s.Lane → Row s I Bool) :=
    ((fun a => (x (e a).1).2.1 (e a).2, fun a : s.Lane × I => (x a.1).1 a.2),
      fun a : s.Lane × I => (x a.1).2.2 a.2)
  have rr : Rewire r := by
    apply Rewire.of_zero
    unfold r
    tvolume
    simp
  have hc : Nat.card (s.Lane × I) = Nat.card (Addr s) := by
    rw [Nat.card_congr e, Workers, Scale.Core, Nat.card_prod, Nat.card_prod, hi, Nat.card_fin]
    rfl
  refine (((check hc).rewire rr).congr ?_).mono ?_
  · intro x
    simp only [r, Prod.forall, routeVal]
  · rw [width_bool, Bits.card, s.T_eq]
    simp [Addr]

lemma lane_double (x : s.Lane) : x + x = 0 := by
  funext i
  change x i + x i = 0
  rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]

lemma routes (U : UniversalTheorem) (L : ℕ) :
    ∀ᶠ n in atTop, Route ⟨L, n⟩ := by
  evas n =>
    let s : Scale := ⟨L, n⟩
    let w := groupSize s * s.n ^ 100
    have wp : 0 < w := by evprove => grows unfold [groupSize]
    have uv : universalVolume (s.n ^ 6) w ≤ groupSize s * s.t := by
      evprove => grows unfold [universalVolume, groupSize]
    have cost' : cost s.T 1 ≤ w * 2 ^ s.n ^ 6 := by
      evprove => grows unfold [cost, groupSize]
    change Route s
    intro e I _ hi
    have hw : width (Row s I Bool) ≤ w := by
      simp only [Row, Addr, Scale.Core, width_prod, width_fun, hi, width_bool, Nat.card_fin,
        width_bitVec]
      evprove => grows unfold [groupSize]
    obtain ⟨T, xv, call⟩ := U s.Lane (Row s I Bool) (Code s) _ _
      lane_double (s.card_lane.trans s.H_eq) wp hw (by simpa [Code] using uv)
    obtain ⟨d, hd⟩ := call _ ((valTV e hi).mono cost')
    exact ⟨T, d, xv.mono uv, hd⟩

lemma all (U : UniversalTheorem) : Renders := by
  intro L k H hL
  evas n =>
    refine atScale (by evuse routes U L) ?_
    constructor <;> evprove => grows unfold [groupSize] [hL]

end Render

lemma margins : Margins := by
  intro L k hL η hη c
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * k / η)
  have h : 2 * (k : ℝ) ≤ η * N := by
    rw [mul_comm η]
    exact ((div_lt_iff₀ hη).mp hN).le
  change ∀ᶠ n in atTop, Margin ⟨L, n⟩ k η c
  evas n =>
    let s : Scale := ⟨L, n⟩
    constructor
    · have hn : N * s.n ≤ s.e := by evprove => grows [hL]
      calc
        _ ≤ η * N * s.n := mul_le_mul_of_nonneg_right h (by positivity)
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hη.le
    · evprove => grows [hL]
    · evprove => grows [hL]

variable {k : ℕ}

lemma schedules (hk : 1 ≤ k) (cell : CellTheorem k) : Schedules k := by
  intro L hL
  obtain ⟨W, a, c, d, hw, h, hd, hc⟩ := cell L (Ladder.S L) hL Ladder.S_pos
  obtain ⟨M, hm⟩ := eventually_atTop.mp (raw W)
  refine ⟨2 ^ c, 100 * k, d, by positivity, le_rfl, hd, ?_⟩
  evas n =>
    let s : Scale := ⟨L, n⟩
    have hM : M ≤ s.t := by evprove => grows
    refine Ladder.schedule (s := s) hL h hw (by omega) (by evuse hc)
      (fun g hg => hm g (hM.trans hg)) ?_ ?_ ?_ ?_ ?_
    all_goals evprove => grows unfold [weight, Ladder.S] [hL]

public theorem from_cells (hk : 1 ≤ k) (cell : CellTheorem k)
    (step : StepTheorem) (u : UniversalTheorem) : Theorem k :=
  iterate margins step (Render.all u) hk (schedules hk cell)

end OAI.Geometry.Langlands.EF.Tag
