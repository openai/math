module
public import OAI.NumberTheory.Langlands.AG.Extra

public import OAI.NumberTheory.Langlands.AG.Ideal
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.QIdeal.Span
import OAI.NumberTheory.Langlands.AG.Ops
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # From lists to ideals -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open _root_.CategoryTheory Space QC

variable {k : Type} [Field k]
variable {X : Space k} {ι : Type}

lemma QIdeal.FG.affine_list {A : CommAlgCat.{0} k} {I : QIdeal (Spec A)} (fg : I.FG) :
    ∃ (ι : Type) (_ : Finite ι) (s : ι → (unit (Spec A)).Sec), span s = I := by
  obtain ⟨S, e⟩ := fg (𝟙 A)
  let s (x : S) : (unit (Spec A)).Sec := ⟨fun y => y.hom x, by rintro A B y _ φ rfl; rfl⟩
  refine ⟨_, inferInstance, s, QIdeal.ext fun {B} y => ?_⟩
  have ey := I.naturality y (𝟙 A)
  change Ideal.span _ = _ at e
  rw [← e, Ideal.map_span] at ey
  rw [val_span]
  refine Eq.trans ?_ ey.symm; apply congrArg; ext b; constructor
  · rintro ⟨⟨x, h⟩, rfl⟩; exact ⟨x, h, rfl⟩
  · rintro ⟨x, h, rfl⟩; exact ⟨⟨x, h⟩, rfl⟩

lemma Charted.piece [ChartedAPI k] (hx : Charted X) (x : X.Pt) :
    ∃ (A : CommAlgCat.{0} k) (f : Spec A ⟶ X), PQPChart f ∧ x ∈ Set.range (ptMap f) := by
  obtain ⟨Y, g, h, hs⟩ := hx.atlas
  obtain ⟨y, rfl⟩ := hs x
  have := h.domain.qcSepScheme
  obtain ⟨A, z, hz, r⟩ := IsScheme.exists_chart y
  refine ⟨_, ofPoint z ≫ g, ⟨h.domain.openImm hz, hz.etale.comp h.etale⟩, ?_⟩
  rw [ptMap_comp', Set.range_comp, range_ptMap_ofPoint]; exact ⟨_, r, rfl⟩

namespace ValEnv

def trivialField (K : Type) [Field K] [Algebra k K] : ValEnv k where
  R := .of k K
  K := .of k K
  ι := 𝟙 _
  field := Field.toIsField K
  inj := Function.injective_id
  val _ := 0
  val_mul _ _ := (zero_add _).symm
  mem _ := ⟨fun _ => ⟨_, rfl⟩, fun _ => le_rfl⟩

lemma dvd_of_val_le (A : ValEnv k) {x y : A.R} (hx : x ≠ 0)
    (h : y ≠ 0 → A.val (A.ι x) ≤ A.val (A.ι y)) : x ∣ y := by
  by_cases hy : y = 0
  · rw [hy]; exact dvd_zero _
  have hx' := A.ι_eq_zero.not.mpr hx
  have hy' := A.ι_eq_zero.not.mpr hy
  obtain ⟨b, e⟩ := (A.mem (mul_ne_zero (inv_ne_zero hx') hy')).mp (by
    rw [A.val_mul (inv_ne_zero hx') hy', A.val_inv hx', add_comm, ← sub_eq_add_neg]; exact sub_nonneg.mpr (h hy))
  exact ⟨b, A.inj (by rw [A.ι_mul, e, mul_inv_cancel_left₀ hx'])⟩

end ValEnv

namespace VHeight

variable {A : ValEnv k} {g : ι → A.R} {z : ℝ}

lemma MinVal.ideal (h : MinVal A g z) :
    z = A.vIdeal (Ideal.span (Set.range g)) := by
  obtain ⟨le, i, hi, rfl⟩ := h
  rw [← A.vIdeal_span hi]
  apply congrArg; refine le_antisymm (Ideal.span_mono (Set.singleton_subset_iff.mpr ⟨_, rfl⟩)) ?_
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩; exact Ideal.mem_span_singleton.mpr (A.dvd_of_val_le hi (le j))

lemma MinVal.of_ideal [Finite ι] {I : Ideal A.R}
    (h : I = Ideal.span (Set.range g)) (hi : I ≠ ⊥) :
    MinVal A g (A.vIdeal I) := by
  subst I
  have : {i | g i ≠ 0}.Nonempty := by
    by_contra hn
    refine hi (bot_unique (Ideal.span_le.mpr ?_))
    rintro _ ⟨i, rfl⟩; exact not_not.mp fun e => hn ⟨i, e⟩
  obtain ⟨i, hi, m⟩ := Set.exists_min_image _ (fun j => A.val (A.ι (g j))) (Set.toFinite _) this
  have mv : MinVal A g (A.val (A.ι (g i))) := ⟨m, i, hi, rfl⟩
  rw [← mv.ideal]; exact mv

variable {G : GD X} {t : Parameter G}

lemma ByList.ideal {h : VHeight t} (b : ByList h) :
    ∃ I : QIdeal X, I.FG ∧ I.vanishing ⊆ t.sec.zeroSet ∧ ofIdeal t I = h := by
  obtain ⟨ι, _, s, mv⟩ := b
  refine ⟨_, QIdeal.fg_span s, ?_, ?_⟩
  · intro x
    induction x using Pt.inductionField with | point K x =>
      rw [QIdeal.mem_vanishing, Sec.zeroSet_field]
      intro e
      by_contra hn
      obtain ⟨i, h', -⟩ := (mv (ValEnv.trivialField K) x hn).2
      exact h' (e (QIdeal.mem_span s x i))
  · funext A ⟨x, hx⟩
    change A.vIdeal _ = _
    rw [QIdeal.val_span]
    exact (mv A x hx).ideal.symm

lemma ideal_verdant [ChartedAPI k] {I : QIdeal X} (hx : Charted X)
    (fg : I.FG) (h : I.vanishing ⊆ t.sec.zeroSet) :
    Verdant (ofIdeal t I) where
  regular := ofIdeal_regular fg h
  loc x := by
    obtain ⟨A, f, hf, x'⟩ := hx.piece x
    obtain ⟨ι, _, s, e⟩ := (fg.pull f).affine_list
    exact ⟨_, f, hf.etale, x', ByList.listed ⟨ι, inferInstance, s, fun V y hy =>
      MinVal.of_ideal (I := (I.pull f).val y) (by rw [← e, QIdeal.val_span])
        (ofIdeal_ne h V (f.app y) hy)⟩⟩

end VHeight

lemma Locally.etOpenMap {Y : Space k} {a : X ⟶ Y} (ha : Etale a) :
    IsOpenMap (ptMap a) :=
  ha.smooth.flat.isOpenMap ha.smooth.locallyFinitePresentation

variable [ChartedAPI k]

lemma Charted.ptCompact (hx : Charted X) : IsCompact (Set.univ : Set X.Pt) := by
  obtain ⟨Y, g, h, s⟩ := hx.atlas
  have := h.domain.qcSepScheme
  rw [← s.range_eq]
  exact isCompact_range (continuous_ptMap _)

variable [ChartedExtra k]

lemma Charted.etale_piece (hx : Charted X) {Y} {f : Y ⟶ X} (hf : Etale f) (y : Y.Pt) :
    ∃ (A : CommAlgCat.{0} k) (a : Spec A ⟶ Y), PQPChart a ∧ y ∈ Set.range (ptMap a) := by
  obtain ⟨Z, g, h, s⟩ := hx.atlas
  obtain ⟨z, e⟩ := s (ptMap f y)
  obtain ⟨v, rfl, -⟩ := (pb.isPullback f g).exists_pt y z e.symm
  have e₂ := hf.base (pb.isPullback f g)
  have := h.domain.qcSepScheme
  have := e₂.representable.scheme
  obtain ⟨A, x, o, r⟩ := IsScheme.exists_chart v
  refine ⟨A, _, ⟨h.domain.etale_affine (o.etale.comp e₂) (.spec A),
    o.etale.comp (h.etale.base (pb.isPullback f g).flip)⟩, ?_⟩
  rw [ptMap_comp', Set.range_comp, range_ptMap_ofPoint]; exact ⟨_, r, rfl⟩

lemma VHeight.Verdant.piece {G : GD X} {t : Parameter G} {h : VHeight t}
    (hv : h.Verdant) (hx : Charted X) (x : X.Pt) :
    ∃ (A : CommAlgCat.{0} k) (a : Spec A ⟶ X), PQPChart a ∧
      x ∈ Set.range (ptMap a) ∧ Listed (h.over a) := by
  obtain ⟨Y, f, hf, ⟨y, rfl⟩, l⟩ := hv.loc x
  obtain ⟨A, a, ha, r⟩ := hx.etale_piece hf y
  refine ⟨_, _, ha.comp hf, ?_, l.over _⟩
  rw [ptMap_comp', Set.range_comp]; exact ⟨_, r, rfl⟩

end OAI.NumberTheory.Langlands.AG
