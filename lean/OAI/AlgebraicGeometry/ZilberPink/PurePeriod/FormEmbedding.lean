module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.SimultaneousDescent
import OAI.AlgebraicGeometry.ZilberPink.AG.QBasics
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.SeparatingLine
import OAI.AlgebraicGeometry.ZilberPink.AG.CPRep
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Compactify

/-!
# Synchronized projective embedding of points
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG _root_.AlgebraicGeometry.PSpace
variable {s : PureDomain} {V : PeriodQuotient s}

structure FormEmbedding (V : PeriodQuotient s) where
  bright : HasHeckeForms V
  L : FlagLine s
  ι : Type
  [fin : Fintype ι]
  f : ι → s.D → (L.m → ℂ)
  form (i) : L.Form V.Γ (f i)
  sync : L.CommonScalar V f
  φ : V.X → CP ι
  morph : Morph φ
  injective : Function.Injective φ
  rep (d) : ∃ c, Rep (φ (V.p d)) c ∧
    ∃ v ∈ L.line d, v ≠ 0 ∧ ∀ i, f i d = c i • v

attribute [instance] FormEmbedding.fin

lemma HasHeckeForms.beacon (B : HasHeckeForms V) : Nonempty (FormEmbedding V) := by
  obtain ⟨C⟩ := SNCModel.compactify V
  obtain ⟨L,h,k⟩ := C.focal B
  obtain ⟨ι,_,b,sync⟩ := L.sync_basis V C
  let p x i := C.evalSection L x (b i)
  have nz (x) : p x ≠ 0 := by
    intro eq
    have e : C.evalSection L x = 0 := b.ext fun i => congrFun eq i
    obtain ⟨d,rfl⟩ := V.surj x
    obtain ⟨q,hq,n⟩ := h d
    exact n ((C.evalSection_zero L d ⟨q,hq⟩).mp (by rw [e]; rfl))
  choose m hm using fun x => (CP.unimod_iff_ne_zero.mpr (nz x)).exists_pt
  refine ⟨B,L,ι,_,fun i => L.form (b i),sync,m,Morph.of_morphAt (fun x => ?_),?_,?_⟩
  · obtain ⟨t,ht,a⟩ := C.local_evalSection L B x
    refine MorphAt.of_rep (MorphAt.pi (fun i => a (b i))) ?_
    filter_upwards [ht] with y hy
    convert CP.rep_smul (hm y) hy using 1
    funext; exact mul_comm ..
  · intro x y eq
    by_contra ne
    obtain ⟨d,rfl⟩ := V.surj x
    obtain ⟨e,rfl⟩ := V.surj y
    obtain ⟨u,ue⟩ := ((hm _).eq_iff (hm _)).mp eq.symm
    have r : u.val • C.evalSection L (V.p e) = C.evalSection L (V.p d) := b.ext fun i => congrFun ue i
    obtain ⟨q,hq,n,z⟩ := k d e ne
    refine n ((C.evalSection_zero L d ⟨q,hq⟩).mp ?_)
    rw [← r,LinearMap.smul_apply,(C.evalSection_zero ..).mpr z,smul_zero]
  · intro d
    refine ⟨_,hm _,_,C.beam_mem L 1 d,mt (C.beam_zero_iff ..).mp one_ne_zero,fun i =>
      (congrFun (C.beam_extendSection (L.form (b i))) d).symm.trans (C.beam_mul L ?_)⟩
    rw [Pi.one_apply,mul_one]; rfl

lemma is_qpt {c : ℂ} (h : ∀ δ : CDer, δ c = 0) : QPt c :=
  qpt_complex.mpr (mem_algebraicClosure_iff.mpr
   (FieldDerivation.isAlgebraic_iff_deriv_zero.mpr h))

lemma Slot.proportion {δ : CDer} {E : Type} [AddCommGroup E] [Module ℂ E]
    (u : Slot δ E) {v : E} {a c : ℂ} (hv : v ≠ 0)
    (h : u.act v = a • v) (k : u.act (c • v) = a • c • v) :
    δ c = 0 := by
  rw [Slot.rule,h,smul_comm c,add_eq_left,smul_eq_zero] at k
  exact k.resolve_right hv

namespace FormEmbedding
variable (P : FormEmbedding V) {d : s.D}

lemma nonvanishing (d) : ∃ i, P.f i d ≠ 0 := by
  obtain ⟨c,hc,_,_,n,e⟩ := P.rep d
  by_contra! h
  exact CP.rep_ne_zero hc (funext fun i => (smul_eq_zero.mp ((e i).symm.trans (h i))).resolve_right n)

lemma reps {v} (hv : v ∈ P.L.line d) (hn : v ≠ 0)
    {w : P.ι → ℂ} (hw : ∀ i, P.f i d = w i • v) :
    Rep (P.φ (V.p d)) w := by
  obtain ⟨c,hc,u,hu,n,e⟩ := P.rep d
  obtain ⟨a,rfl⟩ := P.L.line_mul hv hn hu
  convert CP.rep_smul hc (left_ne_zero_of_smul n)
  funext i
  apply smul_left_injective ℂ hn
  dsimp
  rw [← hw,e,mul_comm,mul_smul]

lemma cm (hd : d ∈ s.cm) : QPt (P.φ (V.p d)) := by
  obtain ⟨i,hi⟩ := P.nonvanishing d
  have fi := (P.form i).mem d
  choose w hw using fun j => P.L.line_mul fi hi ((P.form j).mem d)
  obtain ⟨C⟩ := SNCModel.compactify V
  refine qpt_cp.mpr ⟨w,P.reps fi hi (fun j => (hw j).symm),qpt_pi_iff.mpr
    (fun j => is_qpt (fun δ => ?_))⟩
  obtain ⟨W⟩ := C.vane P.bright δ
  obtain ⟨a,h⟩ := P.sync _ _ W
  have s := W.cm_steady P.L hd
  exact Slot.proportion _ hi (h i d s) (by rw [hw]; exact h j d s)

end FormEmbedding
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
