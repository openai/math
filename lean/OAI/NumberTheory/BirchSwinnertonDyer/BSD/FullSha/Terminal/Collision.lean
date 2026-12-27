module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MarkerPlay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Hull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Spend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Tags.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Edge.Collision

/-!
# Collision of vertical blends for marker tags

Bridge from the thermal edge collision (`Thermal.Edge.collision`) to
collision in binary hulls of vertical flags (`Tags.exists_collide`).
The local tag rules are established in `Shift`. This file packages
them at all places, proves the global unit condition by split cancellation
also for averaged HN, and handles cylinders and rounding for the conclusion
on these rather specific hulls.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal

open P2 H Obs Filter

universe u

variable {k : Knob} {A : Arith.{u}} {ι : Type*} [Fintype ι] {V : A.C}

/-- There are two close hull witnesses for the respective rounds of vertical HN flags. -/
@[expose] public def Collide (s : Stage k) (R : Region A ι)
    (Q Q₀ : ι → SimpleScore (Cut V)) : Prop :=
  ∃ φ φ₀,
    Hull (fun x => ∃ z > 0, x = spend R Q s.qWidth (s.P ^ (-20 : ℝ)) z) φ ∧
    Hull (fun x => ∃ z > 0, x = spend R Q₀ s.qWidth (s.P ^ (-20 : ℝ)) z) φ₀ ∧
    φ.d₁ φ₀ ≤ s.P ^ (-6 : ℝ)

namespace Tags
section Proof

open Thermal.Edge Score _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory
open scoped SimpleScore

variable {s : Stage k}

/-! Root unit test. Same split for blank and root except stripe. -/

variable [TensorSlope A]
variable (D : BitDeck A) (R : Region A ι)
variable (hw : ∑ i, R.weight i = 1)
variable {Γ : Type} [AddCommGroup Γ] [BitSpace Γ]
variable (q : ι → Offset s →+ Γ)

include hw

private theorem loft_Z (g : SimpleScore (Cut (D.obj (digit s)))) (hg : g.Clear) :
    Z s R (fun i => D.pair (Plane s Γ) (digit s) ▶ₐ (base D (q i) ⊠ₐ g)) =
      D.pair (Plane s Γ) (digit s) ▶ₛ
        (Z s R (fun i => base D (q i)) ⊠ₛ g.toScore) := by
  have hf (i) := (base_clear D (q i)).rational
  rw [Z_slideIso s R _ (fun i => (hf i).tensor hg.rational),
    Z_tensor s R hf (fun _ => hg.rational), Z_diag s R hw hg]

private theorem packet {B : ℝ} (h : Air s Γ B) :
    Thermal.Edge.Good s R (fun e i => glyph D (q i) e) (fun i => loft D (q i)) where
  tag_clean e := by
    have f (i) := glyph_clean D h (q i) e
    exact ⟨fun i => (f i).1.rational, fun i => (f i).2.2.1,
      fun i => (f i).2.2.2, fun i => (f i).2.1⟩
  root_clean := by
    have f (i) := loft_clean D h (q i)
    exact ⟨fun i => (f i).1.rational, fun i => (f i).2.2.1,
      fun i => (f i).2.2.2, fun i => (f i).2.1⟩
  distinct i := glyph_count D h (q i)
  gate d hd := ⟨wind D Γ d, fun e i => wind_glyph D h (q i) d hd e,
    fun i => wind_loft D h (q i) d hd⟩
  unit_local i := loft_unit D h (q i)
  unit_Z := by
    simp only [blank_split, loft]
    rw [loft_Z D R hw q 0 SimpleScore.clear_zero, SimpleScore.toScore_zero,
      loft_Z D R hw q _ (stripe_clear D s)]
    exact split_unit D h (bounded_Z s R (fun i => (base_clear D (q i)).rational)).l2

/-! Return to actual labels (cylinder with dummy X, common shift). -/

variable (X : A.C) [Neutral X]

private theorem label_Z (e : Offset s) :
    Z s R (fun i => D.label X (q i) e) =
      ((Z s R (fun i => glyph D (q i) e)).shift (-3 * s.tint)).rightCy X := by
  have hf (i) : (glyph D (q i) e).Rational := (D.clear_dye _ _).rational
  change Z s R (fun i => ((glyph D (q i) e).shift (-3 * s.tint)).cylR X) = _
  simp only [← SimpleScore.zero_tensor]
  rw [Z_tensor s R (fun _ => SimpleScore.rational_zero) (fun i => (hf i).shift _),
    Z_shift s R hw hf, Z_diag s R hw SimpleScore.clear_zero, SimpleScore.toScore_zero,
    zero_boxtimes]

private theorem label_dist (hm : mass X = 1) (e : Offset s) :
    (Z s R (fun i => D.label X (q i) e)).d₁ (Z s R (fun i => D.label X (q i) 0)) =
      (Z s R (fun i => glyph D (q i) e)).d₁ (Z s R (fun i => glyph D (q i) 0)) := by
  have hf (e : Offset s) (i) : (glyph D (q i) e).Rational := (D.clear_dye _ _).rational
  rw [label_Z D R hw, label_Z D R hw, d₁_rightCy, hm, one_mul,
    d₁_shift (bounded_Z s R (hf _)).l1 (bounded_Z s R (hf _)).l1]

/-! Replace averaged flags by blends of rounded vertical HN. -/

omit [TensorSlope A] in
private theorem label_shadow (hm : mass X = 1) (e : Offset s) :
    let Q := fun i => D.label X (q i) e
    (Z s R Q).L1 ∧ ∃ φ,
      Hull (fun x => ∃ z > 0, x = spend R Q s.qWidth (s.P ^ (-20 : ℝ)) z) φ ∧
      (Z s R Q).d₁ φ.toScore ≤ s.P ^ (-20 : ℝ) := by
  intro Q
  have hf (i) : (Q i).Rational := (D.clear_label X _ _).rational
  refine ⟨(bounded_Z s R hf).l1, Z_shadow s R hf _ ?_ ?_⟩
  · exact fun hx hy _ _ ha hb hab => Hull.branch hx hy ha.le hb.le hab
  · intro t ht
    refine ⟨_, Hull.leaf ⟨t, ht, rfl⟩, ?_⟩
    rw [d₁_comm]
    refine (d₁_spend_le R Q hw hf (fun i => D.label_lower X _ _) ?_ (by positivity) ht).trans ?_
    · exact fun i => (D.label_upper X _ _).trans
        (SimpleScore.const_mono (neg_nonpos.mpr s.tint_pos.le))
    · simp [hm]

private theorem hit_collide (hm : mass X = 1) {B : ℝ} (h : Air s Γ B)
    (e : Offset s)
    (hit : (Z s R (fun i => glyph D (q i) e)).d₁
      (Z s R (fun i => glyph D (q i) 0)) ≤ s.P ^ (-7 : ℝ)) :
    Collide s R (fun i => D.label X (q i) e) (fun i => D.label X (q i) 0) := by
  rw [← label_dist D R hw q X hm] at hit
  obtain ⟨hf, φ, hφ, hf'⟩ := label_shadow D R hw q X hm e
  obtain ⟨hg, φ₀, hφ₀, hg'⟩ := label_shadow D R hw q X hm 0
  refine ⟨φ, φ₀, hφ, hφ₀, ?_⟩
  rw [d₁_comm] at hf'
  have hp := φ.bounded_toScore.l1
  have hp₀ := φ₀.bounded_toScore.l1
  refine (d₁_triangle hp hf hp₀).trans ((add_le_add hf'
    ((d₁_triangle hf hg hp₀).trans (add_le_add hit hg'))).trans ?_)
  rw [add_left_comm, ← two_mul]
  exact h.shadow

end Proof

/-- Given a weighted region of unit mass, one label homomorphism at each place
(no relation needed), and even with a neutral dummy factor `Z`, find a signed
edge supporting collisions **simultaneously** for all natural multiples up to
`P`. The stage cutoff is uniform given a bound `b` on scaled label entropy. -/
public theorem exists_collide (k : Knob) (b : ℝ) :
    ∀ᶠ s in k.life,
      ∀ (A : Arith.{u}) [TensorSlope A] (D : BitDeck A) (Z : A.C) [Neutral Z], mass Z = 1 →
      ∀ (ι : Type) [Fintype ι] (R : Region A ι), (∑ i, R.weight i) = 1 →
      ∀ (Γ : Type) [AddCommGroup Γ] [BitSpace Γ], s.vol ^ 2 * Real.log (Nat.card Γ) ≤ b →
      ∀ q : ι → (Fin s.m → ℤ) →+ Γ,
        ∃ e : Fin s.m → ℤ, e ≠ 0 ∧ (∀ i, |e i| ≤ 1) ∧ ∀ c : ℕ, (c : ℝ) ≤ s.P →
          Collide s R (fun i => D.label Z (q i) (c • e)) (fun i => D.label Z (q i) 0) := by
  filter_upwards [fresh_air k (max b 1) (le_max_right ..)] with
    s hs A _ D Z _ hm ι _ R hw Γ _ _ hΓ q
  have h := hs Γ (hΓ.trans (le_max_left ..))
  obtain ⟨e, ne, he, hit⟩ := Thermal.Edge.collision (D.mass_obj _) hw (packet D R hw q h)
  exact ⟨e, ne, he, fun c hc => hit_collide D R hw q Z hm h _ (hit c hc)⟩

end Tags
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal
