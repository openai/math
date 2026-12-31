module

public import OAI.NumberTheory.Langlands.AG.QcqsMap
public import OAI.NumberTheory.Langlands.AG.ChartedDefs
public import OAI.NumberTheory.Langlands.AG.PerfectionScheme
public import OAI.NumberTheory.Langlands.AG.Immersion
public import OAI.NumberTheory.Langlands.AG.ClosedReduced
public import OAI.NumberTheory.Langlands.AG.Noetherian
public import OAI.NumberTheory.Langlands.AG.Projective

/-! # Permanence properties of perfect-QP schemes -/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.ChartBuild

open Langlands

open Space

variable (k : Type) [Field k]

class Basics : Prop where
  red {X : Space k} [IsScheme X] {S : Set X.Pt} (h : IsLocallyClosed S) :
    Immersion (X.red S).ι
  affine (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (X : Space k) [QcqsScheme X] : Affine (perfection.proj p X)
  closed (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {X Y : Space k} {f : X ⟶ Y} (h : ClosedImm f) : ClosedImm (f.perfection p)

variable {k} {X Y Z W : Space k}

lemma noetherian_pt : NoetherianScheme (pt k) :=
  (OpenImm.of_isIso (ptIso k).hom).noetherian

lemma qp_immersion [AmpleAPI] [QP Y] {f : X ⟶ Y} (hf : Immersion f) : QP X := by
  have := hf.representable.scheme
  have := noetherian_pt (k := k)
  have := (QP.finiteType Y).noetherian
  have := hf.pt.isInducing.noetherianSpace
  exact (hf.quasiProjMap (quasiCompact_of_noetherian _)).qp_of_target

lemma range {f : X ⟶ Y} (hf : Immersion f) : IsLocallyClosed (Set.range (ptMap f)) := by
  obtain ⟨_, i, j, hi, hj, rfl⟩ := hf
  rw [ptMap_comp', Set.range_comp]
  exact hi.pt.isClosed_range.isLocallyClosed.image hj.pt.isInducing hj.isOpen.isLocallyClosed

section
variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

omit [PerfectRing k p] in
private lemma perfect_reduced (A : CommAlgCat.{0} k) [PerfectRing A p] : IsReduced A where
  eq_zero x := by
    rintro ⟨n, hn⟩
    have hp := (Fact.out : p.Prime).one_lt
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt n hp
    have h : x ^ p ^ m = 0 := pow_eq_zero_of_le hm.le hn
    clear hm
    induction m with
    | zero => simpa using h
    | succ m ih =>
      apply ih
      apply (pfrobEquiv A p).injective
      rw [map_zero]
      rw [pow_succ, pow_mul] at h
      exact h

lemma reduced [PerfectLocal p X] : Reduced X := by
  intro A x
  rw [mem_red]
  refine ((PerfectLocal.zarEquiv (p := p)).surj x).fpqc.mono ?_
  rintro B φ ⟨y, hy⟩
  exact ⟨_, perfect_reduced p (core p B), y, fun _ => trivial, _, hy⟩

lemma perfect_pt : IsPerfect p (pt k) :=
  ⟨fun _ => Function.bijective_iff_has_inverse.mpr ⟨fun _ => (), fun _ => rfl, fun _ => rfl⟩⟩

lemma perfect (h : PerfectQP X) : IsPerfect p X := by
  obtain ⟨_, -, ⟨e⟩⟩ := h.exists_model p
  exact (OpenImm.of_isIso e.hom).isPerfect p

include p in
lemma ptP [AmpleAPI] : PerfectQP (pt k) := by
  have := perfect_pt p (k := k)
  have h : QP (pt k) := (ProjMap.of_isIso (𝟙 (pt k))).qp
  exact PerfectQP.of_iso (asIso (perfection.proj p _)).symm (h.perfection p)

lemma perf_prod (X Y : Space k) : IsPullback ((prod.fst (X := X) (Y := Y)).perfection p)
    (prod.snd.perfection p) (toPt _) (toPt _) := by
  have := perfect_pt p (k := k)
  exact ((prod.isPullback X Y).perfection p).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso (perfection.proj p _)) rfl rfl rfl rfl

lemma immersion_perfection [Basics k] {f : X ⟶ Y} (hf : Immersion f) :
    Immersion (f.perfection p) := by
  obtain ⟨_, i, j, hi, hj, rfl⟩ := hf
  rw [Hom.perfection_comp]
  exact (Basics.closed p hi).immersion.comp (hj.perfection p).immersion

end

lemma char (h : PerfectQP X) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (_ : CharP k p), PerfectRing k p :=
  let ⟨p, hp, hc, hk, _⟩ := h
  ⟨p, hp, hc, hk⟩

lemma charC (h : Charted X) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (_ : CharP k p), PerfectRing k p :=
  let ⟨_, _, hu, _⟩ := h.atlas
  char hu.domain

variable [AmpleAPI]

lemma prodPB (hx : PerfectQP X) (hy : PerfectQP Y)
    {a : Z ⟶ X} {b : Z ⟶ Y} (sq : IsPullback a b (toPt X) (toPt Y)) :
    PerfectQP Z := by
  obtain ⟨p, hp, hc, hk, X', _, ⟨e⟩⟩ := hx
  obtain ⟨Y', _, ⟨i⟩⟩ := hy.exists_model p
  have t : IsPullback (a ≫ e.hom) (b ≫ i.hom) (toPt _) (toPt _) :=
    sq.of_iso (Iso.refl _) e i (Iso.refl _) rfl rfl rfl rfl
  have h := QP.pullback (prod.isPullback X' Y') (Separated.of_mono (𝟙 _))
  exact PerfectQP.of_iso (t.isoIsPullback _ _ (perf_prod p X' Y')) (h.perfection p)

lemma prodP (hx : PerfectQP X) (hy : PerfectQP Y) :
    PerfectQP (X ×ₛ Y) :=
  prodPB hx hy (prod.isPullback ..)

variable [Basics k]

lemma ample (h : PerfectQP X) : ∃ L : QC.Line X, Ample L := by
  obtain ⟨p, _, _, _, Y, _, ⟨e⟩⟩ := h
  obtain ⟨_, ha⟩ := QP.exists_ample Y
  exact ⟨_, (ha.pull_affine (Basics.affine p Y)).pull_affine (Affine.of_isIso e.hom)⟩

lemma scheme (h : PerfectQP X) : QcSepScheme X :=
  let ⟨_, ha⟩ := ample h
  ha.qcSepScheme

lemma reducedP (h : PerfectQP X) : Reduced X :=
  let ⟨p, _, _, _⟩ := char h
  have := scheme h
  have := perfect p h
  reduced p

/-- The locus of a locally closed subset in a perfect-QP scheme
can likewise be modeled by perfection of a QP scheme. -/
lemma locus (hx : PerfectQP X) {S : Set X.Pt} (h : IsLocallyClosed S) :
    ∃ (U : Space k) (i : U ⟶ X), PerfectQP U ∧ Immersion i ∧ Set.range (ptMap i) = S := by
  obtain ⟨p, hp, hc, hk, Y, hy, ⟨e⟩⟩ := hx
  let f := e.hom ≫ perfection.proj p Y
  have tf := ((PerfectEquiv.of_isIso p e.hom).comp (.proj p Y)).isHomeomorph
  let R := Y.red (ptMap f '' S)
  have hR : Immersion R.ι := Basics.red (h.image tf.isInducing
    (by rw [tf.surjective.range_eq]; exact isOpen_univ.isLocallyClosed))
  refine ⟨_, R.ι.perfection p ≫ e.inv, (qp_immersion hR).perfection p,
    (immersion_perfection p hR).comp (.of_isIso e.inv), ?_⟩
  apply Set.image_injective.mpr tf.injective
  rw [← Set.range_comp, ← ptMap_comp', Category.assoc, Iso.inv_hom_id_assoc,
      Hom.perfection_proj, ptMap_comp', Set.range_comp,
      (PerfectEquiv.proj p _).isHomeomorph.surjective.range_eq, Set.image_univ]
  exact range_red _

lemma of_reduced_immersion (hy : PerfectQP Y) {f : X ⟶ Y} (hf : Immersion f)
    (hr : Reduced X) : PerfectQP X := by
  obtain ⟨U, i, hu, hi, e⟩ := locus hy (range hf)
  obtain ⟨g, hg⟩ := hi.exists_lift hr f e.ge
  obtain ⟨a, ha⟩ := hf.exists_lift (reducedP hu) i e.le
  have := hf.mono
  have := hi.mono
  exact PerfectQP.of_iso ⟨g, a, by simp [← cancel_mono f, ha, hg],
    by simp [← cancel_mono i, ha, hg]⟩ hu

lemma of_immersion (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    [IsPerfect p X] (hy : PerfectQP Y) {f : X ⟶ Y} (hf : Immersion f) : PerfectQP X :=
  have := scheme hy
  have := hf.representable.scheme
  of_reduced_immersion hy hf (reduced p)

lemma openP (hy : PerfectQP Y) {f : X ⟶ Y} (hf : OpenImm f) : PerfectQP X :=
  let ⟨p, _, _, _⟩ := char hy
  have := perfect p hy
  have := hf.isPerfect p
  of_immersion p hy hf.immersion

lemma redP (hx : PerfectQP X) {S : Set X.Pt} (h : IsLocallyClosed S) :
    PerfectQP (X.red S).space :=
  have := scheme hx
  of_reduced_immersion hx (Basics.red h) (reduced_red S)

end OAI.NumberTheory.Langlands.AG.ChartBuild
