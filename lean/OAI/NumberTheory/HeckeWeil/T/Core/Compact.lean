module
public import OAI.NumberTheory.HeckeWeil.T.Core.Direct
public import OAI.NumberTheory.HeckeWeil.T.Width.Hub

/-!
# Pointwise price spaces

Book space, and compactness of books satisfying `Rules` or the full
price specification. Continuous evaluation (tensor fixed).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter Topology
open scoped Classical

variable {E K X : Type} [Finite X]

namespace Book

/-- Raw books as quote vectors. -/
def coordinates : Book E K ≃ (Price.Coord E K → WithBot ℝ) where
  toFun p x := p.val x.L x.T
  invFun f := ⟨fun L T => f ⟨_, L, T⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : TopologicalSpace (Book E K) := .induced coordinates inferInstance

/-- Coordinate homeomorphism. -/
def homeo : Book E K ≃ₜ (Price.Coord E K → WithBot ℝ) :=
  coordinates.toHomeomorphOfIsInducing ⟨rfl⟩

instance : T2Space (Book E K) := homeo.isEmbedding.t2Space

lemma continuous_val (L : Layout E X) (T : X → K) :
    Continuous (fun p : Book E K => p.val L T) :=
  (continuous_apply (⟨X, L, T⟩ : Price.Coord E K)).comp homeo.continuous

lemma continuous_of_val {A : Type*} [TopologicalSpace A] {f : A → Book E K}
    (h : ∀ {X : Type} [Finite X] (L : Layout E X) (T),
      Continuous (fun a => (f a).val L T)) :
    Continuous f :=
  homeo.isInducing.continuous_iff.mpr (continuous_pi fun x => h x.L x.T)

lemma continuous_map {F : Type} (f : F → E) :
    Continuous (fun p : Book E K => p.map f) :=
  continuous_of_val fun L T => continuous_val (L.map f) T

lemma tendsto_val {A : Type*} {f : A → Book E K} {l : Filter A} {p : Book E K}
    (h : Tendsto f l (𝓝 p)) (L : Layout E X) (T) :
    Tendsto (fun a => (f a).val L T) l (𝓝 (p.val L T)) :=
  ((continuous_val L T).tendsto p).comp h

lemma compact_upper (b : Price.Coord E K → WithBot ℝ) :
    IsCompact {p : Book E K | ∀ x : Price.Coord E K, p.val x.L x.T ≤ b x} :=
  homeo.isCompact_preimage.mpr
    (isCompact_pi_infinite (s := fun x => Set.Iic (b x)) fun _ => by
      rw [← Set.Icc_bot]; exact isCompact_Icc)

lemma continuous_vval [Field K] (V : View E X) (T) :
    Continuous (fun p : Book E K => p.vval V T) :=
  continuous_val V.layout _

end Book

open scoped OAI.NumberTheory.ExtendedRiemannHypothesis

variable [NormedAddCommGroup E] [Field K] (C : Tariff K)

lemma Rules.of_limit {A : Type*} {f : A → Book E K} {l : Filter A} [NeBot l] {p}
    (h : Tendsto f l (𝓝 p)) (hf : ∀ᶠ a in l, Rules C (f a)) : Rules C p where
  val_eq_bot {X} _ {L T} := by
    constructor
    · intro e; ext x
      have ht := le_of_tendsto_of_tendsto tendsto_const_nhds (Book.tendsto_val h L T)
        (hf.mono fun a hr => hr.entry L T x)
      simpa [e] using ht
    · rintro rfl
      exact tendsto_nhds_unique_of_eventuallyEq (Book.tendsto_val h ..) tendsto_const_nhds
        (hf.mono fun a hr => hr.val_zero _)
  val_tmul L M T U := tendsto_nhds_unique_of_eventuallyEq
    (Book.tendsto_val h ..) ((Book.tendsto_val h ..).add (Book.tendsto_val h ..))
    (hf.mono fun a hr => hr.val_tmul L M T U)
  val_smul L b T := tendsto_nhds_unique_of_eventuallyEq
    (Book.tendsto_val h ..) (tendsto_const_nhds.add (Book.tendsto_val h ..))
    (hf.mono fun a hr => hr.val_smul L b T)
  val_mv ha T := le_of_tendsto_of_tendsto
    (Book.tendsto_val h ..) ((Book.tendsto_val h ..).add tendsto_const_nhds)
    (hf.mono fun a hr => hr.val_mv ha T)
  move L x y T := le_of_tendsto_of_tendsto
    (Book.tendsto_val h ..) ((Book.tendsto_val h ..).add tendsto_const_nhds)
    (hf.mono fun a hr => hr.move L x y T)

lemma isClosed_rules : IsClosed {p : Book E K | Rules C p} :=
  isClosed_iff_forall_filter.mpr fun _ _ _ hs h =>
    Rules.of_limit C (tendsto_id'.mpr h) (le_principal_iff.mp hs)

lemma compact_rules : IsCompact {p : Book E K | Rules C p} :=
  (Book.compact_upper fun x =>
    C.mass x.T + ↑(freight x.L.view (fun _ => 0) id)).of_isClosed_subset
      (isClosed_rules _) fun _ hp x => Rules.upper hp x.L x.T

lemma continuous_real {A : Type*} [TopologicalSpace A] {f : A → Book E K}
    (hf : Continuous f) (hr : ∀ a, Rules C (f a)) (L : Layout E X) (T) :
    Continuous (fun a => (f a).real L T) := by
  by_cases h : T = 0
  · subst T
    exact continuous_const.congr (fun a => ((hr a).real_zero L).symm)
  exact WithBot.isEmbedding_coe.continuous_iff.mpr
    (((Book.continuous_val L T).comp hf).congr fun a => ((hr a).coe_real L h).symm)

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma isClosed_direct : IsClosed {p : Book E K | Direct C p} := by
  refine isClosed_iff_forall_filter.mpr fun p F _ hs h => ⟨?_⟩
  intro X I _ _ s L T hsn hL hT
  have hv (U) := Book.tendsto_val (tendsto_id'.mpr h) L U
  have hd : ∀ᶠ q in F, Direct C q := le_principal_iff.mp hs
  exact tendsto_nhds_unique_of_eventuallyEq (hv _)
    (((OAI.NumberTheory.ExtendedRiemannHypothesis.continuous_soft (add_nonneg (width_nonneg s) C.c_nonneg)).tendsto _).comp
      (tendsto_pi_nhds.mpr fun i => hv (T i)))
    (hd.mono fun _ r => r.rule hsn hL hT)

namespace Price

lemma continuous_real (L : Layout E X) (T) :
    Continuous (fun P : Price E C => P.real L T) :=
  (continuous_apply (⟨_, L, T⟩ : Coord E K)).comp
    (show Continuous (coords : Price E C → _) from continuous_induced_dom)

lemma continuous_val (L : Layout E X) (T) :
    Continuous (fun P : Price E C => P.val L T) := by
  by_cases h : T = 0
  · subst T
    exact continuous_const.congr (fun P => (P.rules.val_zero L).symm)
  exact (WithBot.isEmbedding_coe.continuous.comp (continuous_real C L T)).congr
    fun P => P.rules.coe_real L h

lemma continuous_book : Continuous (book : Price E C → _) :=
  Book.continuous_of_val (fun L T => continuous_val C L T)

lemma continuous_of_book {A : Type*} [TopologicalSpace A] {f : A → Price E C}
    (h : Continuous fun a => (f a).book) : Continuous f :=
  continuous_induced_rng.mpr (continuous_pi fun x =>
    OAI.NumberTheory.HeckeWeil.T.continuous_real C h (fun a => (f a).rules) x.L x.T)

/-- Price space as a compact subset of books. -/
def homeo : Price E C ≃ₜ {p : Book E K | Rules C p ∧ Direct C p} where
  toFun P := ⟨P.book, P.rules, P.direct_book⟩
  invFun p := p.2.1.price p.2.2
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_book C).subtype_mk _
  continuous_invFun := continuous_of_book C continuous_subtype_val

lemma injective_book : Function.Injective (book : Price E C → _) :=
  fun _ _ h => (homeo C).injective (Subtype.ext h)

instance : T2Space (Price E C) := (homeo C).isEmbedding.t2Space

instance : CompactSpace (Price E C) := by
  have : CompactSpace {p : Book E K | Rules C p ∧ Direct C p} :=
    isCompact_iff_compactSpace.mp ((compact_rules C).inter_right (isClosed_direct C))
  exact (homeo C).symm.compactSpace

end Price

end OAI.NumberTheory.HeckeWeil.T
