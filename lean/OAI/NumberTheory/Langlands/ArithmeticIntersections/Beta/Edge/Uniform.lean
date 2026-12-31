module

public import OAI.NumberTheory.Langlands.Rack.CellSigned
import OAI.NumberTheory.Langlands.MeanBasic

/-!
# Uniform closure on a Jensen test

Used on a boundary test in mixed:samples and mixed:join,
for the optional d₁ limits clause in calculus:jensen.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Edge

open CategoryTheory.Langlands

open Rack LForm

open scoped Ac

variable {Ω : Type} {J : JensenTest Ω}

private lemma uniform_le {f : Ω → ℝ} (h : ∀ ε > 0, ∃ g : Ω → ℝ,
    g J.center ≤ J.source g ∧ ∀ z, |f z - g z| ≤ ε) :
    f J.center ≤ J.source f := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, hg, d⟩ := h _ (half_pos hε)
  linarith [(abs_le.mp (d J.center)).2, (abs_le.mp (J.source.abs_sub_le d)).1]

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C] [FBComplement C]
  [LMS.CompletionTheory.{0}]
  {P Q R : FG C} {A : LForm P} {B : LForm Q} {D : LForm R}
  {x : Ω → Cell A} {y : Ω → Cell B} {i j s : Side}
  {g : Gens (FB.system C) Ω}

def Soft (J : JensenTest Ω) (g : Gens (FB.system C) Ω) (i : Side)
    (x : Ω → Cell A) : Prop :=
  ∀ ε > 0, ∃ u, CellSigned J g i u ∧ ∀ z, rdist (x z) (u z) ≤ ε

lemma Soft.of_signed (h : CellSigned J g i x) : Soft J g i x :=
  fun _ he => ⟨x, h, fun _ => by simpa using he.le⟩

lemma Soft.uniform (h : ∀ ε > 0, ∃ u, Soft J g i u ∧ ∀ z, rdist (x z) (u z) ≤ ε) :
    Soft J g i x := by
  intro ε he
  obtain ⟨u, hu, dx⟩ := h _ (half_pos he)
  obtain ⟨v, hv, du⟩ := hu _ (half_pos he)
  exact ⟨v, hv, fun z => (rdist_triangle ..).trans
    ((add_le_add (dx z) (du z)).trans_eq (add_halves _))⟩

/-- Lipschitz operations. For unary, use the lemma with both inputs
the same and the function ignoring its second argument. -/
lemma Soft.map (hx : Soft J g i x) (hy : Soft J g j y) {L : ℝ} (hL : 0 < L)
    (f : Ω → Cell A → Cell B → Cell D)
    (map : ∀ {u v}, CellSigned J g i u → CellSigned J g j v →
      CellSigned J g s (fun z => f z (u z) (v z)))
    (lip : ∀ z a b c d, rdist (f z a c) (f z b d) ≤ L * (rdist a b + rdist c d)) :
    Soft J g s (fun z => f z (x z) (y z)) := by
  intro ε he
  obtain ⟨u, hu, dx⟩ := hx _ (half_pos (div_pos he hL))
  obtain ⟨v, hv, dy⟩ := hy _ (half_pos (div_pos he hL))
  refine ⟨_, map hu hv, fun z => (lip ..).trans ((le_div_iff₀' hL).mp ?_)⟩
  exact (add_le_add (dx z) (dy z)).trans_eq (add_halves _)

variable [NatTransferWorks.{0, 0}]

lemma Soft.rank (hx : Soft J g .pos x) (h : Joint J (FB.system C) g) :
    rk (x J.center) ≤ J.source (fun z => rk (x z)) := by
  refine uniform_le (J := J) (f := (fun z => rk (x z))) ?_
  intro ε he
  obtain ⟨u, hu, dx⟩ := hx _ he
  exact ⟨_, hu.rank_le h, fun z => (abs_rk_sub_le_rdist ..).trans (dx z)⟩

lemma Soft.neg_rank (hx : Soft J g .neg x) (h : Joint J (FB.system C) g) :
    -rk (x J.center) ≤ J.source (fun z => -rk (x z)) := by
  refine uniform_le (J := J) (f := (fun z => -rk (x z))) ?_
  intro ε he
  obtain ⟨u, hu, dx⟩ := hx _ he
  refine ⟨fun z => -rk (u z), by rw [Mean.neg]; exact neg_le_neg (hu.le_rank h), fun z => ?_⟩
  rw [neg_sub_neg, abs_sub_comm]
  exact (abs_rk_sub_le_rdist ..).trans (dx z)

lemma Soft.gap_le (hx : Soft J g .pos x) {w : Ω → Cell A} (hw : Soft J g .neg w)
    (h : Joint J (FB.system C) g) :
    gap (x J.center) (w J.center) ≤ J.source (fun z => gap (x z) (w z)) := by
  refine uniform_le (J := J) (f := (fun z => gap (x z) (w z))) ?_
  intro ε he
  obtain ⟨u, hu, dx⟩ := hx _ (half_pos he)
  obtain ⟨v, hv, dw⟩ := hw _ (half_pos he)
  refine ⟨fun z => gap (u z) (v z), hu.gap hv h, fun z => ?_⟩
  have t (a b c d : Cell A) : gap a c - gap b d ≤ rdist a b + rdist c d := by
    rw [rdist_comm c]
    linarith [gap_triangle a b c, gap_triangle b d c, gap_le_rdist a b, gap_le_rdist d c]
  apply le_trans _ ((add_le_add (dx z) (dw z)).trans_eq (add_halves _))
  exact abs_sub_le_iff.mpr ⟨t .., by rw [rdist_comm (x z), rdist_comm (w z)]; exact t ..⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Edge
