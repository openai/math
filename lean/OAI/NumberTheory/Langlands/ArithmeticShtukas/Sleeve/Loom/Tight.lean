module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Loom
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.RankBand
import OAI.NumberTheory.Langlands.PriceCost
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.MassSplit

/-! Algebra of tightness. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open CategoryTheory
open Limits

namespace Loom

variable {C : TriCat.{0}} {P : Price C} {t : Loom P} {d : Depth} {k l : ℕ} {X Y Z : C}

lemma fee_K (t : Loom P) (d : Depth) : P.Fee (t.K d) := t.fee d

lemma Tight.mono (x : t.Tight d k X) (h : k ≤ l) : t.Tight d l X where
  bound δ := (x.bound δ).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) δ.property.le)
  nil := power_eq_zero x.nil h
  phase := x.phase.widen (by gcongr) (by gcongr)

lemma Tight.ext (x : t.Tight d k X) (z : t.Tight d l Z) (e : C.ext X Y Z) :
    t.Tight d (k + l) Y where
  bound δ := by
    rw [Nat.cast_add, add_mul]
    exact ((t.fee_K δ).ext e).trans (add_le_add (x.bound δ) (z.bound δ))
  nil := by
    obtain ⟨f, g, h⟩ := e
    obtain ⟨a, r⟩ := ((t.display d).exact h).desc (k := power ((t.g d).app Y) k)
      (by rw [power_naturality, x.nil, zero_comp])
    rw [Nat.add_comm, power_add, ← r, ← Category.assoc, ← power_naturality, z.nil,
      comp_zero, zero_comp]
  phase := by
    have p := (x.mono (Nat.le_add_right k l)).phase
    have q := (z.mono (Nat.le_add_left l k)).phase
    exact ⟨P.ge_ext e p.1 q.1, P.low_ext e p.2 q.2⟩

lemma Tight.cut {p : ℝ} (y : t.Tight d k Y) (e : P.IsCut p X Y Z) :
    t.Tight d k X ∧ t.Tight d k Z := by
  obtain ⟨gx, gz⟩ := e.ge_of_ge y.phase.1
  obtain ⟨lx, lz⟩ := e.low_of_low y.phase.2
  obtain ⟨f, g, h⟩ := e.ext
  have e' := (t.display d).exact h
  have hx := (t.display d).high e.high
  have hz := P.low_mono ((t.display d).low e.low) (show p ≤ p + 1 by linarith)
  refine ⟨⟨fun δ => ((t.fee_K δ).cut e).1.trans (y.bound δ), ?_, gx, lx⟩,
    ⟨fun δ => ((t.fee_K δ).cut e).2.trans (y.bound δ), ?_, gz, lz⟩⟩
  · exact P.lift_ext e' hz hx (by rw [← power_naturality, y.nil, comp_zero, zero_comp])
  · exact P.desc_ext e' hx hz (by rw [power_naturality, y.nil, zero_comp, comp_zero])

lemma Tight.susp (x : t.Tight d k X) (s : C.susp X Y) :
    t.Tight d (k + 1) Y where
  bound δ := by
    rw [(t.fee_K δ).susp s]
    exact (x.mono k.le_succ).bound δ
  nil := (t.nil_susp _ _ s).mpr (x.mono k.le_succ).nil
  phase := by
    push_cast
    refine ⟨?_, (P.low_susp s).mpr x.phase.2⟩
    intro p hp
    exact P.high_shift (p := p) s (x.phase.1 (by linarith)) (by linarith)

lemma Tight.unsusp (y : t.Tight d k Y) (s : C.susp X Y) :
    t.Tight d (k + 1) X where
  bound δ := by
    rw [← (t.fee_K δ).susp s]
    exact (y.mono k.le_succ).bound δ
  nil := (t.nil_susp _ _ s).mp (y.mono k.le_succ).nil
  phase := by
    push_cast
    refine ⟨?_, P.low_shift s y.phase.2 (by linarith)⟩
    intro p hp
    exact (P.high_susp s).mp (y.phase.1 (by linarith))

lemma Tight.thd (x : t.Tight d k X) (y : t.Tight d l Y) (e : C.ext X Y Z) :
    t.Tight d (l + (k + 1)) Z := by
  obtain ⟨_, s⟩ := C.exists_susp X
  exact y.ext (x.susp s) (e.rot s)

lemma Tight.fst (y : t.Tight d k Y) (z : t.Tight d l Z) (e : C.ext X Y Z) :
    t.Tight d (l + 1 + k) X := by
  obtain ⟨_, s⟩ := C.exists_loop Z
  exact (z.unsusp s).ext y (e.rot' s)

lemma mass_le_cost_zero (P : Price C) (X : C) :
    P.mass X ≤ P.cost (0 : X ⟶ X) := by
  obtain ⟨Y, f, h⟩ := C.cone (0 : X ⟶ X)
  obtain ⟨r, e⟩ := h.desc (k := 𝟙 X) (by simp)
  rw [P.cost_eq h]
  exact P.mass_le_of_retract ⟨f, r, e⟩

lemma cost_power (P : Price C) (f : X ⟶ X) (n : ℕ) :
    P.cost (power f n) ≤ n * P.cost f := by
  induction n with
  | zero => rw [power_zero, P.cost_id, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [power_succ, Nat.cast_succ, add_mul, one_mul]
    exact (P.cost_comp_le _ _).trans (add_le_add_left ih _)

lemma Tight.mass (x : t.Tight d k X) :
    P.mass X ≤ (k : ℝ) ^ 2 * d := by
  rw [← (t.display d).mass X]
  refine (mass_le_cost_zero _ _).trans ?_
  rw [← x.nil, sq, mul_assoc]
  exact (cost_power _ _ k).trans (mul_le_mul_of_nonneg_left (x.bound d) (by positivity))

end Loom

/-! Transfer of tightness via a narrow-band criterion. -/

namespace Loom

variable {C D : TriCat.{0}} {P : Price C} {Q : Price D}
  {t : Loom P} {u : Loom Q} {F : C ⥤ D}

lemma passes_of_narrow {r : ℝ} (rpos : 0 < r) (ex : TriCat.Exact F)
    (h : ∀ k (p : ℝ), ∃ l, ∀ ⦃d X⦄, t.Tight d k X → P.Icc p (p + r) X →
      u.Tight d l (F.obj X)) :
    t.Passes u F := by
  intro k
  let R (a b : ℝ) := ∃ l, ∀ ⦃d X⦄, t.Tight d k X → P.Icc a b X → u.Tight d l (F.obj X)
  suffices R (-k) (k + 1) by
    obtain ⟨l, hl⟩ := this
    exact ⟨l, fun _ _ x => hl x (x.phase.widen le_rfl (by linarith))⟩
  refine Cuts.subdivide (R := R) (by linarith) rpos ?_ ?_
  · intro a b _ _ _ short
    obtain ⟨l, hl⟩ := h k a
    exact ⟨l, fun _ _ x ph => hl x (ph.widen le_rfl short)⟩
  · rintro a p b _ _ _ _ ⟨l, hl⟩ ⟨m, hm⟩
    refine ⟨l + m, ?_⟩
    intro d X x ph
    have e := P.cut p X
    obtain ⟨gt, lt⟩ := x.cut e
    exact (hl gt ⟨P.high_ge e.high, (e.low_of_low ph.2).1⟩).ext
      (hm lt ⟨(e.ge_of_ge ph.1).2, e.low⟩) (e.ext.map ex)

lemma passes_of_nil {r e c : ℝ} (rpos : 0 < r) (ex : TriCat.Exact F)
    (s : P.Sends Q F e) (c₀ : 0 ≤ c)
    (cost : ∀ d X, u.K d (F.obj X) ≤ c * t.K d X)
    (nil : ∀ d k ⦃p X⦄, P.Icc p (p + r) X → power ((t.g d).app X) k = 0 →
      power ((u.g d).app (F.obj X)) k = 0) :
    t.Passes u F := by
  refine passes_of_narrow rpos ex ?_
  intro k p
  obtain ⟨m, hm⟩ := exists_nat_ge (max (c * k) e)
  have hc : c * k ≤ (m : ℝ) := (le_max_left _ _).trans hm
  have he : e ≤ (m : ℝ) := (le_max_right _ _).trans hm
  refine ⟨k + m, ?_⟩
  intro d X x ph
  refine ⟨?_, power_eq_zero (nil d k ph x.nil) (by omega), ?_⟩
  · intro δ
    push_cast
    calc
      _ ≤ _ := cost δ X
      _ ≤ c * k * δ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (x.bound δ) c₀
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) δ.property.le
  · push_cast
    have y : Q.Icc (-k - e) (k + e) (F.obj X) :=
      ⟨s.ge x.phase.1, s.low x.phase.2⟩
    exact y.widen (by linarith) (by linarith)

lemma Passes.comp {E : TriCat.{0}} {R : Price E} {v : Loom R} {G : D ⥤ E}
    (h : t.Passes u F) (h' : u.Passes v G) : t.Passes v (F ⋙ G) := by
  intro k
  obtain ⟨l, hl⟩ := h k
  obtain ⟨n, hn⟩ := h' l
  exact ⟨n, fun _ _ x => hn (hl x)⟩

lemma passes_id (t : Loom P) : t.Passes t (𝟭 C) :=
  fun k => ⟨k, fun _ _ x => x⟩

end Loom

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve
