module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict.Returns
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReflectionAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict.Profile
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict.Reflection
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSlice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful

/-!
# Restriction preserves arithmetic properties
-/


noncomputable section

open Set Function Filter Cardinal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict

open scoped Ac
open Token

variable {R S : Arith}

def cost (s : Side) {X : s.cat R} (U V : Sb X) :=
  (mass s U - mass s (U ⊓ V)) + (mass s V - mass s (V ⊓ U))

theorem sameCost {s : Side} {X : s.cat R} {U : ℕ → Sb X} {V W : Sb X}
    (e : prof s U V = prof s U W) (n) :
    cost s (U n) V = cost s (U n) W := by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  unfold cost
  rw [inf_comm V, inf_comm W, e₁, congrFun e₂ n]

section

variable {m : Map S R} (inj : Injective m.token)
include inj

theorem isComplete (h : CompleteProfiles (range m.token))
    (s : Side) (X : s.cat S)
    [MetricSpace (Sb X)] [MetricSpace (Sb (s.functor m X))]
    [CompleteSpace (Sb (s.functor m X))]
    (d : @dist (Sb (s.functor m X)) _ = cost s)
    (iso : Isometry ((s.functor m).toAF.sub (X := X))) :
    CompleteSpace (Sb X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun U c => ?_
  obtain ⟨V, hv⟩ := cauchySeq_tendsto_of_complete (iso.uniformContinuous.comp_cauchySeq c)
  obtain ⟨Z, e⟩ := h.realize inj s U V
  refine ⟨Z, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  refine (tendsto_iff_dist_tendsto_zero.mp hv).congr fun n => ?_
  rw [← iso.dist_eq (U n) Z, d]
  exact (sameCost ((prof_map m s U Z).trans e) n).symm

theorem completeness [Full R] (h : CompleteProfiles (range m.token)) :
    Complete S ∧ LengthComplete S.G := by
  refine ⟨⟨fun X _ => ?_⟩, lengthComplete_iff.mpr fun P => ?_⟩
  · have : IsTorsion (m.c X) := ⟨(m.g.map_isZero (IsTorsion.zero (X := X))).of_iso
      (m.fiber.app X)⟩
    exact isComplete inj h .c X rfl (m.isometry_subC X)
  · exact @isComplete _ _ _ inj h .g P (inferInstanceAs (MetricSpace (Sb P)))
      (inferInstanceAs (MetricSpace (Sb (m.g P)))) (inferInstanceAs (CompleteSpace (Sb (m.g P))))
      rfl (m.isometry_subG P)

variable (h : CompleteRecords (range m.token))
include h

theorem preserves (A : S.Bundle) (X : A.Cut) : (m.bundle A).d (m.g.sub X) = A.d X := by
  refine le_antisymm (iSup₂_le fun V hv => ?_) (iSup₂_le fun V hv => ?_)
  · obtain ⟨Z, e⟩ := h.realize inj A (fun _ => X) V
    obtain ⟨dz, p⟩ := Prod.mk.inj e
    have eq := sameCost ((prof_map m .g _ _).trans p) 0
    change dist (m.g.sub X) (m.g.sub (A.fiber Z)) =
      dist (m.g.sub X) ((m.bundle A).fiber V) at eq
    rw [hv, dist_self, (m.isometry_subG _).dist_eq] at eq
    rw [← dz, dist_eq_zero.mp eq]
    exact A.deg_le_d_fiber Z
  · rw [← m.deg_subC V, ← hv, ← m.fiber_sub_eq]
    exact (m.bundle A).deg_le_d_fiber _

end

open scoped NNReal

def value (A : R.Bundle) (t : List (ℝ≥0 × A.Cut)) (x : ℝ) (V : Sb A.obj) : EReal :=
  (R.deg V.obj : EReal) + A.bonus t x (A.fiber V)

theorem tilts (A : R.Bundle) (t : List (ℝ≥0 × A.Cut)) (x : ℝ) :
    A.tiltSup t x = ⨆ V, value A t x V := by
  rw [Bundle.tiltSup_eq_bonus]
  refine le_antisymm (iSup_le fun X => ?_) (iSup_le fun V =>
    le_iSup_of_le (A.fiber V) (add_le_add (A.deg_le_d_fiber _) le_rfl))
  apply EReal.add_le_of_le_sub
  apply iSup₂_le
  rintro V rfl
  rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
  exact le_iSup (value A t x) V

theorem value_of_record (m : Map S R) (A : S.Bundle) (U : ℕ → A.Cut)
    (t : List (ℝ≥0 × A.Cut)) (r : ∀ p ∈ t, p.2 ∈ range U) (x : ℝ)
    {V : Sb (m.bundle A).obj} {Z : Sb A.obj}
    (e : record A U Z = record (m.bundle A) (fun n => m.g.sub (U n)) V) :
    value A t x Z =
      value (m.bundle A) (t.map fun p => (p.1, m.g.sub p.2)) x V := by
  obtain ⟨d, p⟩ := Prod.mk.inj e
  obtain ⟨g, a⟩ := Prod.mk.inj p
  unfold value
  refine congrArg₂ _ (congrArg _ d) (congrArg _ ?_)
  induction t with
  | nil =>
    simp only [List.map_nil, Bundle.bonus_nil]
    exact congrArg (fun y => -(x * y)) g
  | cons q t ih =>
    rw [List.map_cons, Bundle.bonus_cons, Bundle.bonus_cons, ih
      (fun _ h => r _ (List.mem_cons_of_mem _ h))]
    obtain ⟨n, hn⟩ := r q List.mem_cons_self
    rw [← hn]
    congr 2
    exact congrFun a n

theorem strong {m : Map S R} (inj : Injective m.token)
    (h : CompleteRecords (range m.token)) : m.Strong := by
  intro A t x
  let U (n : ℕ) : A.Cut := if h : n < t.length then t[n].2 else ⊥
  have r (p) (hp : p ∈ t) : p.2 ∈ range U := by
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hp
    exact ⟨n, dite_eq_left hn⟩
  rw [tilts, tilts]
  refine le_antisymm (iSup_le fun V => ?_) (iSup_le fun Z => ?_)
  · obtain ⟨Z, e⟩ := h.realize inj A U V
    exact le_iSup_of_le Z (value_of_record m A U t r x e).ge
  · exact le_iSup_of_le (m.c.sub Z)
      (value_of_record m A U t r x (record_map m _ _ Z).symm).le

public theorem fullness [Full R] [ReflectionAPI] :
    ∀ᶠ D in test R, ∀ {S : Arith} (m : Map S R), Injective m.token → range m.token = D →
      m.Strong ∧ Full S := by
  filter_upwards [profiles, records]
  rintro _ h k S m inj rfl
  have g := strong inj k
  obtain ⟨c, l⟩ := completeness inj h
  have e : Coherent S := {
    bounded A := by
      obtain ⟨b, w⟩ := Coherent.bounded (m.bundle A)
      exact ⟨b, fun X => (preserves inj k A X).ge.trans (w _)⟩
    usc A := by
      rw [show A.d = (m.bundle A).d ∘ m.g.sub from (funext (preserves inj k A)).symm]
      exact (Coherent.usc _).comp (m.isometry_subG _).continuous
  }

  exact ⟨g, {
    toCompatible := g.compatible
    toIsDense := ⟨fun A X => (g.visible_iff A X).mp (Bundle.visible_of_dense _ _)⟩
  }⟩

def Spans (D : Set R.Token) (P : R.G) : Prop :=
  ∃ (A : R.Bundle) (X : R.G) (f : Mor X A.gen) (g : Mor X P),
    A.token ∈ D ∧ Token.obj .g X ∈ D ∧ Token.arr .g f ∈ D ∧ Token.arr .g g ∈ D ∧
    f.Monic ∧ g.Epic

theorem spans [Trimmed R] :
    ∀ᶠ D in test R, ∀ P, Token.obj .g P ∈ D → Spans D P := by
  refine test_of ?_ ?_
  · unfold Spans
    ec_reflect
  · intro D w P hp
    obtain ⟨A, X, g, h⟩ := Trimmed.generated P
    obtain ⟨i, e⟩ := (w.stationary_obj.mp hp).exists
    rw [← e]
    let m := w.f i
    exact ⟨m.bundle A, m.g X.obj, m.g.map X.incl, m.g.map g, w.lands i A.token,
      w.lands i (.obj .g X.obj), w.lands i (.arr .g X.incl), w.lands i (.arr .g g),
      m.exactG.map_monic X.incl_monic, m.exactG.map_epic h⟩

public theorem trimming [Trimmed R] :
    ∀ᶠ D in test R, ∀ {S : Arith} (m : Map S R), Injective m.token → range m.token = D →
      Trimmed S := by
  filter_upwards [spans]
  rintro _ k S m inj rfl
  constructor
  intro P
  obtain ⟨B, Y, f, g, b, y, i, j, hf, hg⟩ := k (m.g P) ⟨.obj .g P, rfl⟩
  obtain ⟨A, rfl⟩ := (m.bundle_mem_range_iff B).mpr b
  obtain ⟨X, rfl⟩ := (m.obj_mem_range_iff .g Y).mp y
  obtain ⟨f, rfl⟩ := (m.arr_mem_range_iff inj .g (Y := A.gen) f).mp i
  obtain ⟨g, rfl⟩ := (m.arr_mem_range_iff inj .g (Y := P) g).mp j
  let e := f.range.incl_monic.iso (m.faithfulG.of_map_monic hf) f.range.range_incl
  exact ⟨A, f.range, e.hom ≫ₐ g, e.hom_epic.seq (m.faithfulG.of_map_epic hg)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict
