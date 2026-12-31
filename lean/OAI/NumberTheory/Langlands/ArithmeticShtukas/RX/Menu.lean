module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Assay
import Mathlib.Topology.Instances.Real.Lemmas

/-! A full assortment of tests, indexed by arms. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
open scoped Ac
open Filter Topology WireSys Diagonal

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {J : ChartBook S} {M : PackOn J K}
variable {P H : WireSys K} {A : Stock K.op S}

/-- Menu of tests on a given year. Can be large, e.g. listening across
all CI refinements. On two input notes, there is always an endpoint test
with no greater gap. -/
structure Menu (g : Console M.op P.op A) (D : Desk M) where
  Arm : Type 1
  ep : Arm → Prop
  [has_ep : Nonempty {b // ep b}]
  test : Arm → Test g D
  near (b) {X} (x y : P.pred X) :
    ∃ z, ep z ∧
      dist ((test z).note.sp x) ((test z).note.sp y)
        ≤ dist ((test b).note.sp x) ((test b).note.sp y)

attribute [instance] Menu.has_ep

variable {g : Console M.op P.op A}
instance {D : Desk M} (m : Menu g D) : Nonempty m.Arm :=
  m.has_ep.map Subtype.val

variable {I : Type} (U : UFrame I) {D : I → Desk M}
variable (inc : H.Emb P)
variable (s : ∀ i, Seal P A (D i)) (m : ∀ i, Menu g (D i))
variable {X : K}

/-- Month-level results. -/
structure Encore : Prop where
  hear (z : ∀ i, (m i).Arm) (hz : ∀ i, (m i).ep (z i))
    {Y} (x : H.pred Y) :
    Hears U s (fun i => (m i).test (z i)) (inc x)
  gain (b : ∀ i, (m i).Arm) :
    Gain U inc (fun i => (m i).test (b i))

/-- Year-level quote result. -/
structure QuoteOK (tip : P.Spec P) : Prop where
  quotes (b : ∀ i, (m i).Arm) {Y} (x : P.pred Y) :
    Quotes U (fun i => (m i).test (b i)) x (tip.sp x)

theorem quoteOK_refl : QuoteOK U m (.id _) where
  quotes b _ x := by simp [Quotes]

variable {U inc s m}

theorem Carries.encore [RankQuotients.{0}]
    {B : Type} {N : WireSys K} (a : B → N.Emb H)
    (gen : (⨆ j, (a j).range).attain = ⊤)
    (hc : Carries U g inc s)
    (onGrid : ∀ (z : ∀ i, (m i).Arm), (∀ i, (m i).ep (z i)) →
      ∀ j {Y} (x : N.pred Y),
        Hears U s (fun i => (m i).test (z i)) (inc (a j x))) :
    Encore U inc s m where
  hear z hz := (hc.detect a gen (onGrid z hz)).2
  gain b := by
    intro Y x y
    choose z hz h using fun i => (m i).near (b i) (inc x) (inc y)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      ((hc.detect a gen (onGrid z hz)).1 x y) tendsto_const_nhds h (fun i => ?_)
    exact (((m i).test (b i)).note.dist_sp_le ..).trans_eq (inc.dist_app ..)

/-! Uniform forms for downstream use. -/

omit [Tensor K] in
theorem uniform {B : I → Sort*} [∀ i, Nonempty (B i)]
    {f : ∀ i, B i → ℝ} {c : ℝ}
    (h : ∀ b : ∀ i, B i, Tendsto (fun i => f i (b i)) U.f (𝓝 c))
    (p : ℝ → Prop) (hp : ∀ᶠ x in 𝓝 c, p x) :
    ∀ᶠ i in U.f, ∀ b, p (f i b) := by
  have aux (i) : ∃ b, p (f i b) → ∀ b, p (f i b) := by
    by_cases hs : ∀ b, p (f i b)
    · exact ⟨Classical.ofNonempty, fun _ => hs⟩
    push Not at hs
    exact ⟨hs.choose, fun h => (hs.choose_spec h).elim⟩
  choose b hb using aux
  exact ((h b).eventually hp).mono hb

theorem uniform_comp {B : I → Sort*} [∀ i, Nonempty (B i)]
    {f : ∀ i, B i → ℝ} {c : ℝ}
    (h : ∀ b : ∀ i, B i, Tendsto (fun i => f i (b i)) U.f (𝓝 c))
    {L : Type*} {F : Filter L} {e : L → I} (he : Tendsto e F U.f) (b : ∀ j, B (e j)) :
    Tendsto (fun j => f (e j) (b j)) F (𝓝 c) :=
  tendsto_def.mpr fun _ hp =>
    (he.eventually (uniform h _ hp)).mono (fun _ hj => hj _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
