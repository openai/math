module

public import OAI.AlgebraicGeometry.ZilberPink.AG.CPChart

/-!
# Maps to projective space in representatives
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open PSpace

variable {I : Type} [Finite I]
variable {X : Type} [Var X]

open Filter
variable {x : X} {f : X → CP I} {v : X → I → ℂ}

@[fun_prop] lemma qmorphAt_cp_proj [Nonempty I] {w : I → ℂ} (h : w ≠ 0) :
    QMorphAt CP.proj w := by
  obtain ⟨i,hi⟩ := (CP.unimod_iff_ne_zero.mpr h).exists_isUnit
  have g : QMorphAt (fun u (j : {j // j ≠ i}) => u j / u i) w :=
    QMorphAt.pi (fun _ => .div (.apply .id _) (.apply .id _) hi.ne_zero)
  refine (((qmorph_ofChart i).qmorphAt _).comp g).congr ?_
  have ev : ∀ᶠ u in qnhds w, u i ≠ 0 :=
    ((qmorph_apply i).qmorphAt w).tendsto (zc_singleton.compl.mem_qnhds
      (defined_singleton.mpr (show QPt (0 : ℂ) by intro; simp)).compl hi.ne_zero)
  filter_upwards [ev] with u hu
  have hr := CP.rep_proj (show u ≠ 0 from by rintro rfl; exact hu rfl)
  have hc := (rep_inChart hr).mpr hu
  exact (congrArg (ofChart i) (funext fun j => (rep_normVec hr hc j).symm)).trans hc.ofChart_normVec

@[fun_prop] lemma morphAt_cp_proj [Nonempty I] {w : I → ℂ} (h : w ≠ 0) :
    MorphAt CP.proj w := (qmorphAt_cp_proj h).morphAt

lemma MorphAt.of_rep (hv : MorphAt v x) (h : ∀ᶠ y in znhds x, Rep (f y) (v y)) :
    MorphAt f x := by
  have : Nonempty I := CP.nonempty_iff.mp ⟨f x⟩
  have h₀ := self_of_znhds h
  exact ((morphAt_cp_proj (CP.rep_ne_zero h₀)).comp hv).congr
    (h.mono fun _ => CP.proj_of_rep)

lemma MorphAt.exists_rep (hf : MorphAt f x) :
    ∃ v, MorphAt v x ∧ ∀ᶠ y in znhds x, Rep (f y) (v y) := by
  obtain ⟨i,hi⟩ := exists_inChart (f x)
  refine ⟨_,(morphAt_normVec hi).comp hf, ?_⟩
  filter_upwards [hf.tendsto ((zo_inChart i).mem_znhds hi)] with _ hy
  exact InChart.rep hy

lemma Morph.of_rep (hv : Morph v) (h : ∀ y, Rep (f y) (v y)) : Morph f :=
  .of_morphAt (fun _ => .of_rep (hv.morphAt _) (.of_forall h))

variable [QForm X]

lemma QMorphAt.of_rep (hv : QMorphAt v x) (h : ∀ᶠ y in qnhds x, Rep (f y) (v y)) :
    QMorphAt f x := by
  have : Nonempty I := CP.nonempty_iff.mp ⟨f x⟩
  have h₀ := self_of_znhds (h.filter_mono znhds_le_qnhds)
  exact ((qmorphAt_cp_proj (CP.rep_ne_zero h₀)).comp hv).congr (h.mono fun _ => CP.proj_of_rep)

lemma QMorphAt.exists_rep (hf : QMorphAt f x) :
    ∃ v, QMorphAt v x ∧ ∀ᶠ y in qnhds x, Rep (f y) (v y) := by
  obtain ⟨i,hi⟩ := exists_inChart (f x)
  refine ⟨_,(qmorphAt_normVec hi).comp hf, ?_⟩
  filter_upwards [hf.tendsto ((zo_inChart i).mem_qnhds (defined_inChart i) hi)] with _ hy
  exact InChart.rep hy

lemma QMorph.of_rep (hv : QMorph v) (h : ∀ y, Rep (f y) (v y)) : QMorph f :=
  .of_qmorphAt (fun _ => .of_rep (hv.qmorphAt _) (.of_forall h))

lemma qconj_rep (σ : QGal) {p : CP I} {w : I → ℂ} (h : Rep p w) :
    Rep (qconj σ p) (qconj σ w) := by
  rw [qconj_cp, show qconj σ w = _ from funext fun i => (qconj_pi_apply σ w i).trans (qconj_complex ..)]
  exact h.map _

lemma qpt_cp {p : CP I} : QPt p ↔ ∃ w, Rep p w ∧ QPt w := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := exists_inChart p
    exact ⟨_,hi.rep,(qmorphAt_normVec hi).map_qpt h⟩
  · rintro ⟨w,hw,h⟩ σ
    exact (qconj_rep σ hw).unique (by rw [h]; exact hw)

end OAI.AlgebraicGeometry.ZilberPink.AG
