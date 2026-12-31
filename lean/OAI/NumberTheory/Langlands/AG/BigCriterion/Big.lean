module

public import OAI.NumberTheory.Langlands.AG.Length
public import OAI.NumberTheory.Langlands.AG.SerreAPI
public import OAI.NumberTheory.Langlands.AG.HigherAPI
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.Positive
import OAI.NumberTheory.Langlands.AG.LES.DimensionShift
import OAI.NumberTheory.Langlands.AG.QC.Vanish
import OAI.NumberTheory.Langlands.AG.Devissage
import OAI.NumberTheory.Langlands.AG.QC.FiniteSES
import OAI.NumberTheory.Langlands.AG.QC.Abelian
import OAI.NumberTheory.Langlands.AG.QC.SmallSupport
import OAI.NumberTheory.Langlands.AG.QC.TensorExact
import OAI.NumberTheory.Langlands.PushExact
import OAI.NumberTheory.Langlands.AG.FTSepTools
import OAI.NumberTheory.Langlands.AG.ExactPair.Image
import OAI.NumberTheory.Langlands.AG.G.Dev.Clear
import OAI.NumberTheory.Langlands.AG.G.Dev.Lens
import OAI.NumberTheory.Langlands.AG.QC.QCLocus
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Affine
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Data.Int.Interval

/-!
# A criterion of ampleness by bigness on all subspaces

Let N a line on a projective k-scheme (k a field), A an ample line.
Suppose that at each point, on the reduced closure,
u N − v A has a generically nonvanishing section for
some positive u, v. Then N is ample.

We prove simultaneous Serre vanishing and global generation
for any coherent module twisted by a N + b A (nonnegative
coefficients with high sum), by dévissage on the support.
On modules supported on a reduced irreducible closed subspace
we can propagate from high b to arbitrary b via multiplication
by the section above.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG.BigCriterion

open Space QC Filter

variable {k : Type} [Field k] {X : Space k} {A N : Line X} {M Q R : QC X}

section
variable [HigherAPI] [FTSep X]

def Good (M : QC X) : Prop := M.Acyclic ∧ M.Generated

omit [HigherAPI] [FTSep X] in
lemma Good.iso (h : Good M) (e : M ≅ Q) : Good Q :=
  ⟨h.1.of_iso e.symm, h.2.of_iso e⟩

variable {i : M ⟶ Q} {p : Q ⟶ R}

lemma Good.right (h : SEPair i p) (hm : Good M) (hq : Good Q) : Good R :=
  ⟨(HigherAPI.les_coh X).acyclic_right h hm.1 hq.1,
    hq.2.quot ((QC.epi_iff p).mp h.epi_g)⟩

lemma sec_surj (h : SEPair i p) (hm : Good M) :
    Function.Surjective (Sec.map p) := by
  have e := ((HigherAPI.les_coh X).sePair_zero h (hm.1 0)).epi_g
  rw [coh_zero, ModuleCat.epi_iff_surjective] at e
  intro t
  obtain ⟨x, rfl⟩ := (secsEquiv R).surjective t
  obtain ⟨y, rfl⟩ := e x
  exact ⟨_, (secsEquiv_naturality ..).symm⟩

lemma Good.mid (h : SEPair i p) (hm : Good M) (hr : Good R) : Good Q := by
  refine ⟨(HigherAPI.les_coh X).acyclic_mid h hm.1 hr.1, ?_⟩
  intro B x
  let S := Submodule.span B (Set.range fun t : Q.Sec ↦ t.eval x)
  have sub (t : Q.Sec) : t.eval x ∈ S := Submodule.subset_span ⟨_, rfl⟩
  have hl : ⊤ ≤ S.comap (i.appL x) :=
    (hm.2 x).ge.trans (Submodule.span_le.mpr (by
      rintro _ ⟨t, rfl⟩
      exact sub (t.map i)))
  have hu : ⊤ ≤ S.map (p.appL x) :=
    (hr.2 x).ge.trans (Submodule.span_le.mpr (by
      rintro _ ⟨t, rfl⟩
      obtain ⟨s, rfl⟩ := sec_surj h hm t
      exact ⟨_, sub s, rfl⟩))
  apply top_unique
  rintro q -
  change q ∈ S
  obtain ⟨w, hw, e⟩ := hu (Submodule.mem_top (x := p.app x q))
  have := h.epi_g
  obtain ⟨m, em⟩ := (exact_cokernel_app i x (q - w)).mp (by
    rw [← h.g_desc _ (cokernel.condition i), QC.comp_app, p.app_sub,
      show p.app x w = p.app x q from e, sub_self, QC.Hom.app_zero])
  exact (S.sub_mem_iff_left hw).mp (em ▸ (show i.app x m ∈ S from hl Submodule.mem_top))

end

-- Arithmetic form of the two-twist argument.
def High (P : ℤ → ℤ → Prop) : Prop :=
  ∃ d : ℤ, ∀ a b, 0 ≤ a → 0 ≤ b → (d ≤ a ∨ d ≤ b) → P a b

lemma propagate {P : ℤ → ℤ → Prop} {u v : ℤ} (hu : 0 < u) (hv : 0 < v)
    (start : ∀ a, ∀ᶠ b in atTop, P a b)
    (step : High fun a b ↦ P a (b + v) → P (a + u) b) : High P := by
  obtain ⟨d, step⟩ := step
  obtain ⟨c, hc⟩ := eventually_atTop.mp
    ((Set.finite_Ico 0 u).eventually_all.mpr (fun a _ ↦ start a))
  let T := max 0 (max d c)
  have large (a : ℤ) (ha : 0 ≤ a) (b : ℤ) (hb : T ≤ b) : P a b := by
    induction a using (measure Int.toNat).wf.induction generalizing b with
    | h a ih =>
      by_cases h : a < u
      · exact hc b (by omega) a ⟨ha, h⟩
      rw [← sub_add_cancel a u]
      exact step _ _ (by omega) (by omega) (Or.inr (by omega))
        (ih _ (show (a-u).toNat < a.toNat by omega) (by omega) _ (by omega))
  have more (n : ℕ) : ∃ m : ℤ, ∀ a b, m ≤ a → 0 ≤ b → T ≤ b + n → P a b := by
    induction n with
    | zero => exact ⟨0, fun a b ha _ h ↦ large a ha b (by omega)⟩
    | succ n ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨max T m + u, fun a b ha hb h ↦ ?_⟩
      rw [← sub_add_cancel a u]
      exact step _ _ (by omega) hb (Or.inl (by omega)) (hm _ _ (by omega) (by omega) (by omega))
  obtain ⟨m, hm⟩ := more T.toNat
  exact ⟨max m T, fun a b ha hb h ↦ h.elim
    (fun _ ↦ hm a b (by omega) hb (by omega))
    (fun _ ↦ large a ha b (by omega))⟩

lemma High.zip {P Q R : ℤ → ℤ → Prop} (hp : High P) (hq : High Q)
    (h : ∀ a b, P a b → Q a b → R a b) : High R := by
  obtain ⟨d, p⟩ := hp
  obtain ⟨e, q⟩ := hq
  exact ⟨max d e, fun a b ha hb _ ↦ h a b (p a b ha hb (by omega)) (q a b ha hb (by omega))⟩

lemma High.shift {P : ℤ → ℤ → Prop} {v : ℤ} (hp : High P) (hv : 0 < v) :
    High fun a b ↦ P a (b + v) := by
  obtain ⟨d, p⟩ := hp
  exact ⟨d, fun a b ha _ _ ↦ p a _ ha (by omega) (by omega)⟩

abbrev stripe (N A : Line X) (a b : ℤ) := (N.pow a).mul (A.pow b)

abbrev T (N A : Line X) (a b : ℤ) := tensorRight (stripe N A a b).sheaf

lemma mapT [FTSep X] {i : M ⟶ Q} {p : Q ⟶ R} (s : SEPair i p) (N A : Line X) (a b : ℤ) :
    SEPair ((T N A a b).map i) ((T N A a b).map p) := by
  have := (stripe N A a b).isLine.isBundle.isFlat.tensorRight_leftExact
  exact s.map _

lemma addT (M : QC X) (N A : Line X) (u v a b : ℤ) :
    Nonempty ((T N A a (b + v)).obj ((T N A u (-v)).obj M) ≅ (T N A (a + u) b).obj M) := by
  obtain ⟨e⟩ := (Line.cls_eq_iff
    ((stripe N A u (-v)).mul (stripe N A a (b + v))) (stripe N A (a + u) b)).mp (by
      simp only [stripe, Line.cls_mul, Line.cls_pow, add_smul, neg_smul]
      abel)
  exact ⟨tensorAssoc M _ _ ≪≫ tensorIso (Iso.refl _) e⟩

def Bloom (N A : Line X) (M : QC X) : Prop :=
  High fun a b ↦ Good ((T N A a b).obj M)

section
variable [HigherAPI] [SerreAPI] [AmpleAPI] [FTSep X]

lemma start (prop : Proper (toPt X)) (hA : Ample A)
    (N : Line X) (hm : M.IsFinite) (a : ℤ) :
    ∀ᶠ b in atTop, Good ((T N A a b).obj M) := by
  have hm' : (M.twist N a).IsFinite := hm.tensor (N.pow a).isLine.isBundle.isFinite
  filter_upwards [hA.eventually_generated hm',
    SerreAPI.vanishing prop hm' (hA.relAmple (QcSepScheme.sep _))] with b hg hv
  have good : Good ((M.twist N a).twist A b) := ⟨(HigherAPI.acyclic_iff _).mpr hv, hg⟩
  exact good.iso (tensorAssoc ..)

lemma extensions (prop : Proper (toPt X)) (hA : Ample A) (N : Line X) :
    Devissage.Extensions Set.univ (Bloom N A) where
  zero M h := by
    refine ⟨0, fun a b _ _ _ ↦ ?_⟩
    obtain ⟨c, g⟩ := (start prop hA N (IsFinite.zero h) a).exists
    exact g.iso (((T N A a c).map_isZero h).iso ((T N A a b).map_isZero h))
  middle _ _ _ _ _ s _ p q := High.zip p q fun _ _ ↦ Good.mid (mapT s ..)

/-- Given a map to a twist, if the kernel and cokernel are blooming, so is M. -/
lemma via (prop : Proper (toPt X)) (hA : Ample A) (hm : M.IsFinite)
    {u v : ℤ} (hu : 0 < u) (hv : 0 < v)
    {K I D C : QC X} {i : K ⟶ M} {p : M ⟶ I} {j : I ⟶ D} {q : D ⟶ C}
    (h : SEPair i p) (h' : SEPair j q) (e : D ≅ (T N A u (-v)).obj M)
    (hk : Bloom N A K) (hc : Bloom N A C) : Bloom N A M := by
  refine propagate hu hv (start prop hA N hm) ?_
  apply High.zip (High.shift hk hv) (High.shift hc hv)
  intro a b gk gc gm
  have gi := Good.right (mapT h ..) gk gm
  have gd := Good.mid (mapT h' ..) gi gc
  exact gd.iso ((T _ _ _ _).mapIso e ≪≫ (addT ..).some)

end

open G.Dev

lemma miss [FTSep X] (hm : M.IsFinite) (x : X.Pt)
    (h : IsZero ((St x).obj M)) : x ∉ M.smallSupport := by
  have := (hm.subsingleton_iff (stalkPoint x)).mp
    (ModuleCat.isZero_iff_subsingleton.mp h)
  exact point_stalkPoint_closed x ▸ this _

lemma warp_exists [FTSep X] (M : QC X) {L : Line X} (s : L.sheaf.Sec) {x : X.Pt}
    (hx : x ∈ s.nonvanishing) :
    ∃ w : M ⟶ M.tensor L.sheaf, IsIso ((St x).map w) := by
  refine ⟨((tensorRightUnit X).app M).inv ≫ (tensorLeft M).map s.hom, ?_⟩
  rw [Functor.map_comp]
  have := iso_section s hx
  have : IsIso ((St x).map ((tensorLeft M).map s.hom)) :=
    show IsIso ((MonoidalCategory.tensorLeft ((St x).obj M)).map ((St x).map s.hom)) from
      inferInstance
  infer_instance

/-- Modules pushed from Y, where we have a section giving such a map. -/
lemma along [HigherAPI] [SerreAPI] [AmpleAPI] [FTSep X]
    (prop : Proper (toPt X)) (hA : Ample A)
    {Y : Space k} [FTSep Y] {f : Y ⟶ X} (hf : ClosedImm f)
    (y : Y.Pt)
    (ih : ∀ M : QC Y, M.IsFinite → y ∉ M.smallSupport → Bloom N A ((push f).obj M))
    {u v : ℤ} (hu : 0 < u) (hv : 0 < v)
    (s : ((stripe N A u (-v)).pull f).sheaf.Sec) (hy : y ∈ s.nonvanishing)
    {M : QC Y} (hm : M.IsFinite) : Bloom N A ((push f).obj M) := by
  obtain ⟨w, hw⟩ := warp_exists M s hy
  have := hf.affine.hasPush
  have := hf.affine.preservesFiniteColimits_push
  have := hf.affine.isIso_projectionMap M (stripe N A u (-v)).sheaf
  apply via prop hA (hm.push hf.finiteMap) hu hv
    ((ExactPair.kernel w).image_right.map (push f))
    ((ExactPair.cokernel w).image_left.map (push f)) (asIso (projectionMap ..)).symm
  · have hy := noethCharts_of_finiteType (FTSep.finiteType Y).1
    have hk := hm.subobject hy (kernel.ι w)
    have := skyAPI k
    have := SkyAPI.left y
    exact ih _ hk (miss hk _ ((isZero_kernel_of_mono _).of_iso (PreservesKernel.iso (St y) w)))
  · have hc := (hm.tensor
      ((stripe N A u (-v)).pull f).isLine.isBundle.isFinite).quotient (cokernel.π w)
    exact ih _ hc (miss hc _ ((isZero_cokernel_of_epi _).of_iso (PreservesCokernel.iso (St y) w)))

/-- Sections on the reduced closure of every point. -/
@[expose] public def Big (N A : Line X) : Prop :=
  ∀ (x : X.Pt) (z : (redPt x).space.Pt), ptMap (redPt x).ι z = x →
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧
      ∃ U, (Pic.pull (redPt x).ι (u • N.cls - v • A.cls)).Cut U ∧ z ∈ U

variable [HigherAPI] [SerreAPI] [AmpleAPI] [FTSep X] [GLengthAPI k] [GBasic k]

/-- All coherent modules, by dévissage using quotients on redPt. -/
lemma bloom (prop : Proper (toPt X)) (hA : Ample A)
    (big : Big N A) (hm : M.IsFinite) : Bloom N A M := by
  refine (extensions prop hA N).of_quotients ?_ ⟨hm, Set.subset_univ _⟩
  intro P hp ih x hx
  obtain ⟨z, ez, _⟩ := red_gen x
  have hf := red_closed x
  have := hf.affine.hasPush
  have := hf.ftSep
  refine ⟨_, _, (surjective_pushUnit hf P).epi, ?_, ?_⟩
  · rw [Functor.comp_obj, support_closed hf, smallSupport_pull]
    exact ⟨z, Set.mem_preimage.mpr (by rwa [ez]), ez⟩
  obtain ⟨u, v, hu, hv, U, hU, hz⟩ := big x z ez
  have e : (stripe N A u (-v)).cls = u • N.cls - v • A.cls := by
    rw [stripe, Line.cls_mul, Line.cls_pow, Line.cls_pow, neg_smul, sub_eq_add_neg]
  rw [← e, Pic.pull_cls] at hU
  obtain ⟨s, rfl⟩ := Pic.cut_cls.mp hU
  refine along prop hA hf z ?_ hu hv s hz (hp.finite.pull _)
  intro S hS miss
  refine ih _ ⟨hS.push hf.finiteMap, Set.subset_univ _⟩ ?_
  rw [support_closed hf]
  constructor
  · have sub := closure_minimal (Set.singleton_subset_iff.mpr hx) hp.finite.isClosed_smallSupport
    rintro _ ⟨w, -, rfl⟩
    exact sub ((red_range x).le ⟨_, rfl⟩)
  · intro h
    obtain ⟨w, hw, ew⟩ := h hx
    exact miss (hf.pt.injective (ew.trans ez.symm) ▸ hw)

/-- Bigness on all reduced subspaces implies ampleness. -/
public theorem ample (prop : Proper (toPt X)) (hA : Ample A)
    (big : Big N A) : Ample N := by
  obtain ⟨d, h⟩ := bloom prop hA big (A.pow (-1)).isLine.isBundle.isFinite
  let n := max d 1
  have gen : ((A.pow (-1)).mul (stripe N A n 0)).sheaf.Generated :=
    (h n 0 (by omega) le_rfl (Or.inl (le_max_left ..))).2
  have := Pic.isAmple_cls.mpr (hA.mul_generated gen)
  rw [Line.cls_mul, Line.cls_mul, stripe, Line.cls_mul, Line.cls_pow, Line.cls_pow,
    Line.cls_pow, zero_smul, add_zero, neg_smul, one_smul, add_neg_cancel_left,
    Pic.isAmple_pos_iff (by omega : 0 < n), Pic.isAmple_cls] at this
  exact this

end OAI.NumberTheory.Langlands.AG.BigCriterion
