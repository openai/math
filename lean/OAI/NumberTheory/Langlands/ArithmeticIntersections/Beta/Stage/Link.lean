module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Stage
public import OAI.NumberTheory.Langlands.Jensen.Curve
import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-!
# Collar principle for joint Jensen tests

Synchronize families on a boundary stage with interior families:
joint tests on collars and joint tests in the interior combine to give
the **source** joint test. No regularity of the interior data up to
vertices is needed except the distance link through the trunk.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Stage

open BLine Rack Filter Topology

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {b : Box K} {Ω : Type} (s : Stage b Ω)
variable {C : Ac} [Tensor C] [Rows C] {S : LMS C}

def germs (g : Gens S Ω) (x : BLine K) : Gens S K :=
  fun A ↦ (s.germ · x) '' g A

variable [IsAlgClosed K]

/-- Collar tests. In the scalar test, words are allowed the shifts
of the stage. -/
structure Vertices (g : Gens S Ω) : Prop where
  rank {A} {y} : y ∈ g A → ∀ x ∈ b.bd, HarmAt x (s.germ (fun i ↦ rk (y i)) x)
  test {A} {y : Ω → S A} : Rack.Word s.Shifts S g y → ∀ (z : S A) (x), x ∈ b.bd →
    WPSHAt x (s.germ (fun i ↦ gap (y i) z) x)

variable {s} {g : Gens S Ω}

theorem germ_word {A} {y : Ω → S A} {x} (hx : x ∈ b.bd)
    (hy : Rack.Word s.Shifts S g y) :
    Rack.Word (HarmAt x) S (s.germs g x) (s.germ y x) := by
  induction hy with
  | var h => exact .var ⟨_, h, rfl⟩
  | const z => exact .const z
  | act e _ ih => exact .act e ih
  | sum h _ _ ih jh => exact .sum h ih jh
  | mul _ _ ih jh => exact .mul ih jh
  | shift h _ ih => exact .shift (h.harm _ hx) ih

theorem vertices_of_on
    (hg : ∀ x ∈ b.bd, Jensen.On S {x} (s.germs g x)) :
    s.Vertices g where
  rank h x hx :=
    (hg x hx).rank (x := s.germ _ x) ⟨_,h,rfl⟩ x rfl
  test h z x hx :=
    (hg x hx).test (p := x) rfl (germ_word hx h) z

theorem place_vertices {c : K} (h : pt c ∈ b.trunk) (g : Gens S (Places b)) :
    (placeStage h).Vertices g where
  rank _ x hx := by rw [place_germ _ _ _ hx]; exact harmAt_const _
  test _ z x hx := by rw [place_germ _ _ _ hx]; exact (harmAt_const _).wpshAt

private theorem bound_lip {α β : Type*} [MetricSpace α] [MetricSpace β] {φ : α → β}
    {L} (hφ : LipschitzWith L φ) {f : Ω → α} (hf : HasBound f) :
    HasBound (fun i ↦ φ (f i)) :=
  HasBound.of_mem (hφ.isBounded_image hf) (fun _ ↦ ⟨_, Set.mem_range_self _, rfl⟩)

open BTMetric

private theorem gap_lip {A} (z : S A) : ∃ L, LipschitzWith L (fun x ↦ gap x z) :=
  ⟨_, lipschitz_rk.sub (lipschitz_rk.comp (lipschitz_inf.comp (LipschitzWith.prodMk_right z)))⟩

private theorem link_word {g' : Gens S K}
    (link : ∀ {A} {y}, y ∈ g A → HasBound y ∧ ∃ Y ∈ g' A, s.Link y Y)
    {A} {y : Ω → S A} (hy : Rack.Word s.Shifts S g y) :
    HasBound y ∧ ∃ Y, s.Link y Y ∧ ∀ x ∈ b.trunk, Rack.Word (HarmAt x) S g' Y := by
  induction hy with
  | var h =>
    obtain ⟨hb,Y,hY,l⟩ := link h
    exact ⟨hb,Y,l,fun _ _ ↦ .var hY⟩
  | const z =>
    exact ⟨.const z, _, s.link_const z, fun _ _ ↦ .const z⟩
  | act e _ ih =>
    obtain ⟨hb,Y,l,w⟩ := ih
    have hl := (S.isometry_act e).lipschitzWith
    exact ⟨bound_lip hl hb, _, l.map hl.uniformContinuous, fun x hx ↦ .act e (w x hx)⟩
  | sum h _ _ ih jh =>
    obtain ⟨hb,Y,l,w⟩ := ih
    obtain ⟨hb',Y',l',w'⟩ := jh
    have hl := S.lipschitz_sum h
    exact ⟨bound_lip hl (hb.prodMk hb'), _, (l.pair l').map hl.uniformContinuous,
      fun x hx ↦ .sum h (w x hx) (w' x hx)⟩
  | @mul A B _ _ _ _ ih jh =>
    obtain ⟨hb,Y,l,w⟩ := ih
    obtain ⟨hb',Y',l',w'⟩ := jh
    have hl := S.lipschitz_mul A B
    exact ⟨bound_lip hl (hb.prodMk hb'), _, (l.pair l').map hl.uniformContinuous,
      fun x hx ↦ .mul (w x hx) (w' x hx)⟩
  | shift h _ ih =>
    obtain ⟨hb,Y,l,w⟩ := ih
    obtain ⟨F,hF,lF⟩ := h.solve
    exact ⟨bound_lip lipschitz_shift (hb.prodMk h.bounded), _,
      (l.pair lF).map lipschitz_shift.uniformContinuous,
      fun x hx ↦ .shift (hF _ hx) (w x hx)⟩

variable [CompleteSpace K]

theorem Source.compare {μ} (src : s.Source μ)
    {f : Ω → ℝ} {F : K → ℝ} (l : s.Link f F) (hb : HasBound f)
    (hf : ∀ x ∈ b.bd, WPSHAt x (s.germ f x)) (hF : WPSHOn b.trunk F) :
    f s.o ≤ μ f := by
  rw [src f hb hf]
  exact l.compare hf hF

theorem Source.harm {μ} (src : s.Source μ)
    {f : Ω → ℝ} {F : K → ℝ} (l : s.Link f F) (hb : HasBound f)
    (hf : ∀ x ∈ b.bd, HarmAt x (s.germ f x)) (hF : HarmOn b.trunk F) :
    μ f = f s.o := by
  apply le_antisymm
  · rw [← neg_le_neg_iff, ← μ.neg]
    exact src.compare (l.map uniformContinuous_neg) hb.neg (fun x hx ↦ (hf x hx).neg.wpshAt)
      hF.neg.wpshOn
  · exact src.compare l hb (fun x hx ↦ (hf x hx).wpshAt) hF.wpshOn

/-- Collar principle. Interior data on the trunk, matching the stage on
the center, asymptotically matching at boundary vertices. -/
theorem Source.joint {μ} (src : s.Source μ) (hg : s.Vertices g)
    {g' : Gens S K} (int : Jensen.On S b.trunk g')
    (link : ∀ {A} {y}, y ∈ g A → HasBound y ∧ ∃ Y ∈ g' A, s.Link y Y) :
    Joint src.test S g where
  bounded h := (link h).1
  rank h := by
    obtain ⟨hb,Y,hY,l⟩ := link h
    exact src.harm (l.map lipschitz_rk.uniformContinuous) (bound_lip lipschitz_rk hb)
      (hg.rank h) (int.rank hY)
  test h z := by
    obtain ⟨hb,Y,l,w⟩ := link_word link h
    obtain ⟨_,hl⟩ := gap_lip z
    exact src.compare (l.map hl.uniformContinuous) (bound_lip hl hb)
      (hg.test h z) (fun x hx ↦ int.test hx (w x hx) z)

/-- Finite case. No collar hypotheses on the stage data. -/
theorem place_joint {c : K} (h : pt c ∈ b.trunk)
    {g : Gens S (Places b)} {g' : Gens S K} (int : Jensen.On S b.trunk g')
    (link : ∀ {A} {y}, y ∈ g A → ∃ Y ∈ g' A, (placeStage h).Link y Y) :
    Joint (placeTest h) S g :=
  (place_source h).joint (place_vertices h g) int
    (fun hy ↦ ⟨HasBound.of_finite _, link hy⟩)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Stage
