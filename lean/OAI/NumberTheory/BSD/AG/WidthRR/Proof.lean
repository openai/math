module

public import OAI.NumberTheory.BSD.AG.WidthRR.API
public import OAI.NumberTheory.BSD.AG.Coh.GammaKunneth
public import OAI.NumberTheory.BSD.AG.Curve.Acyclic
public import OAI.NumberTheory.BSD.AG.Curve.Geometry
public import OAI.NumberTheory.BSD.AG.End.Isogeny
public import OAI.NumberTheory.BSD.AG.End.Turn
public import OAI.NumberTheory.BSD.AG.Grade.API
public import OAI.NumberTheory.BSD.AG.Stage.Geo

import OAI.NumberTheory.BSD.AG.Coh.CBC
import OAI.NumberTheory.BSD.AG.Grade.Mul
import OAI.NumberTheory.BSD.AG.Pos.Diag
import OAI.NumberTheory.BSD.AG.Pos.Koszul
import OAI.NumberTheory.BSD.AG.Pos.PencilTheta
import OAI.NumberTheory.BSD.AG.Pos.Serre
import OAI.NumberTheory.BSD.AG.QC.Vanish
import OAI.NumberTheory.BSD.AG.Stage.Basic
import OAI.NumberTheory.BSD.AG.Stage.Clean
import OAI.NumberTheory.BSD.AG.Stage.FLF
import OAI.NumberTheory.BSD.AG.Stage.Split
import OAI.NumberTheory.BSD.AG.Stage.SubComp
import OAI.NumberTheory.BSD.AG.WidthRR.Characterize
import OAI.NumberTheory.BSD.AG.Widths.Restrict
import OAI.NumberTheory.BSD.AG.Widths.Row
import OAI.NumberTheory.BSD.AG.Widths.Signed
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Cohomology of positive definite widths on ordinary stages

Start with Serre vanishing for the diagonal; strong enough to persist
after adding any fixed pencil. Apply a width decomposition. Then descend
from large powers by trace of doubling.

On geometric fibres deduce the dimension formula by applying the
characterization. For the midpoint rule use the short exact sequence
of a pencil.

Conclude by cohomology and base change.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.AG.WidthRR
attribute [local instance high] Module.Free.of_divisionRing

section Vanishing

open scoped ComplexOrder
open Filter stage
open RankCircuits.EC (Geo)

private def Serre {X : Space} (L : Line X) : Prop :=
  ∀ M, ∀ᶠ n : ℕ in atTop, Line.Acyclic (M + n • L)

private theorem trace {X : Space} [QCS X] (L M : Line X) (f : Hom X X) (d : ℕ)
    (hf : f.FLF d) (hu : IsUnit (d : O X)) (i : (L.pull f).Iso M) (h : M.Acyclic) : L.Acyclic :=
  fun n => hf.vanish hu L _ ((i.acyclic_iff.mpr h) n)

section

variable {X : Space} {L : Line X}

private theorem serre_nsmul {m : ℕ} (hm : 0 < m) :
    Serre (m • L) ↔ Serre L := by
  constructor
  · intro h M
    apply Eventually.atTop_of_arithmetic hm.ne'
    intro k _
    filter_upwards [h (M + k • L)] with a ha
    rwa [add_comm (m*a), add_smul, mul_comm m, mul_smul, ← add_assoc]
  · intro h M
    have t : Tendsto (fun n => n * m) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hm) tendsto_id
    filter_upwards [t.eventually (h M)] with n hn
    rwa [← mul_smul]

private theorem forward (A B : Line X) (p : B.Pencil)
    (h : A.Acyclic) (h' : (A+B).Acyclic) (n : ℕ) :
    (A + n • B).Acyclic := by
  have he : VB.ExtensionClosed (VB.Acyclic (X := X)) := fun _ _ _ _ _ ses => ses.acyclic₂
  have hc : VB.CokernelClosed (VB.Acyclic (X := X)) := fun _ _ _ _ _ ses => ses.acyclic₃
  change (A + n • B).vb.Acyclic
  rw [← VB.line_twist]
  exact hc.progression he p h (by rw [VB.line_twist]; exact h') n

private theorem serre_add (h : Serre L) {B : Line X}
    (p : B.Pencil) : Serre (L+B) := by
  intro M
  filter_upwards [h M, h (M+B)] with n hn hn'
  rw [smul_add, ← add_assoc]
  apply forward _ _ p hn
  rwa [add_right_comm]

private theorem serre_add_sum (h : Serre L)
    {ι : Type} (B : ι → Line X) (pen : ∀ i, Nonempty (B i).Pencil)
    (s : Finset ι) : Serre (L + ∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, add_comm (B _), ← add_assoc]
    exact serre_add ih (pen _).some

private theorem descend (h : Serre L)
    (step : ∀ n : ℕ, Line.Acyclic ((4:ℕ) • n • L) → Line.Acyclic (n • L)) :
    L.Acyclic := by
  obtain ⟨i, hi⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (show 1 < (4:ℕ) by decide)).eventually (h 0)).exists
  rw [zero_add] at hi
  induction i with
  | zero => simpa using hi
  | succ i ih =>
    rw [pow_succ', mul_smul] at hi
    exact ih (step _ hi)

end

variable [GradeAPI] {A : Type} [CommRing A] (E : Geo) (u : A)

private def total (E : Geo) (A : Type) [CommRing A] (J : Scope) : Line (stage E A false J) :=
  ∑ i, (setup E A false J).d i

private theorem diag (J : Scope) :
    (2:ℕ) • line E u false J (projW J) = total E A J := by
  rw [← sum_sq, line_sum _ _ _ _ (fun i _ => i.rawWidth), Finset.smul_sum,
    ← Finset.sum_attach, total]
  apply Finset.sum_congr rfl
  intro i _
  rw [setup_d, line_axis]

private theorem decomp (hu : u ^ 2 = -1) {W : Width} (hw : RawWidth false W)
    {J : Scope} (hp : W.PD J)
    (h : Serre (total E A J)) :
    Serre (line E u false J W) := by
  obtain ⟨m,hm,d,hd,n,x,hx,he⟩ := hw.toRatBlock.exists_pd_multiple hp
  have hrow (k) : RawWidth false (2 • FMat.outer (x k)) := by
    obtain ⟨_,hk⟩ := (hx k).1
    exact hk.outer.nsmul _
  apply (serre_nsmul hm).mp
  rw [← line_nsmul _ _ _ _ hw, he, smul_add,
    line_add_left _ _ _ _ ((RawWidth.proj.nsmul _).nsmul _),
    line_nsmul _ _ _ _ (RawWidth.proj.nsmul _), line_nsmul _ _ _ _ RawWidth.proj,
    smul_comm (2:ℕ) d, diag, Finset.smul_sum,
    line_sum _ _ _ _ (fun k _ => hrow k)]
  apply serre_add_sum ((serre_nsmul hd).mpr h)
  intro k
  obtain ⟨_,hk⟩ := (hx k).1
  exact ⟨pencil_two_outer _ _ _ hk (.inl hu)⟩

private theorem acyc [Curve.IsogenyAPI] [Smooth E A] [Curve.RRAPI]
    [Curve.AcyclicAPI] [GeoAPI]
    (hu : u ^ 2 = -1) {J : Scope} {W : Width}
    (hw : RawWidth false W) (hp : W.PD J) :
    Line.Acyclic (line E u false J W) := by
  have h : Serre (total E A J) :=
    (ample_setup_false E A J).acyclic_add ((eventually_gt_atTop 0).mono
      (fun n hn => (clean_setup E A J n hn).acyclic))
  have := qcs E A false J
  apply descend (decomp E u hu hw hp h)
  intro n hn
  apply trace _ _ _ _ (flf_mul E A J 2 (by decide)) _ _ hn
  · have h6 : IsUnit (6:A) := isUnit_of_mul_isUnit_left (Smooth.isUnit (E := E))
    rw [show (6:A) = 2 * 3 by norm_num] at h6
    have h2 := (isUnit_of_mul_isUnit_left h6).map (algebraMap A (O (stage E A false J)))
    rw [map_ofNat] at h2
    push_cast
    convert! (h2.pow 2).pow J.card using 2
    norm_num
  · rw [Line.nsmul_pull, smul_comm (4:ℕ)]
    exact (rel_pull_line_mul E u false J W 2).iso.nsmul n

end Vanishing

section Dimension

open RankCircuits.EC (Geo)
open stage
open Module (finrank)
open scoped ComplexOrder TensorProduct

variable {K : Type} [Field K]

/-- Invariance under pullback by an isomorphism. -/
private theorem iso {X Y : Space} [Over K X] [Over K Y]
    (f : Hom X Y) (g : Hom Y X) (hf : f.IsOver K)
    (hfg : f.comp g = Hom.id Y) (hgf : g.comp f = Hom.id X)
    (L : Line Y) :
    finrank K L.Γ = finrank K (L.pull f).Γ := by
  refine (LinearEquiv.ofBijective (L.ΓpullOver hf) ?_).finrank_eq
  have hp (t : (L.pull f).Γ) : L.Section (g.val t.val) := by
    have h := t.isSection.pull g
    rw [← Line.pull_comp, hfg] at h
    exact h
  refine Function.bijective_iff_has_inverse.mpr ⟨fun t => ⟨_, hp t⟩, ?_, ?_⟩
  · intro s
    apply Subtype.ext
    change (f.comp g).val s.val = s.val
    rw [hfg]
    rfl
  · intro t
    apply Subtype.ext
    change (g.comp f).val t.val = t.val
    rw [hgf]
    rfl

private def dim (E : Geo) (u : K) (J : Scope) (W : Width) : ℂ :=
  finrank K (line E u false J W).Γ

variable (E : Geo) (u : K) [GradeAPI] {J : Scope} {W : Width}

private theorem empty : dim E u ∅ 0 = 1 := by
  let L : Line (Spec K) := 0
  have h := iso (stage.base E K false ∅) (origin _ _ _ _) base_isOver
    base_comp_origin origin_comp_base_empty L
  have h₀ := ((Line.zeroΓ (Spec K)).restrictScalars K).finrank_eq
  have h₁ := (LinearEquiv.ofBijective (Algebra.linearMap K (O (Spec K)))
    (Spec.equiv K).bijective).finrank_eq
  unfold L at h
  rw [Line.zero_pull] at h
  rw [dim, line_zero, ← h, h₀, ← h₁, Module.finrank_self, Nat.cast_one]

private theorem block [Curve.RRAPI] [Curve.GeometryAPI] [GeoAPI] [GammaKunneth] [Smooth E K]
    (hw : RawWidth false W) (hp : W.PD J)
    {i : Axis} (hi : i ∉ J) {n : ℕ} (hn : 0 < n) :
    dim E u (insert i J) (W + n • i.sq) = dim E u J W * n := by
  have := Smooth.color E K i.color
  have := qcs E K false J
  have : QCS ((Spec K).prod (Curve (i.color.geo E))) := Curve.GeometryAPI.qcs_spec _ _
  let M := n • Curve.θOver (i.color.geo E) (Spec K)
  have hdeg : Curve.degree M = n := by simp [M]
  have hm : finrank K M.Γ = n := by
    have h := (Curve.RRAPI.rank (show 0 < Curve.degree M by rw [hdeg]; positivity)).trans hdeg
    exact Int.ofNat_inj.mp h
  have hc := cart_coordBase (E := E) (A := K) (Finset.mem_insert_self i J)
  rw [Finset.erase_insert hi] at hc
  obtain ⟨e,_⟩ := GammaKunneth.line K resize_isOver coordBase_isOver hc
    (line E u false J W) M
  have h := e.symm.finrank_eq
  rw [Module.finrank_tensorProduct, hm, pull_line_resize _ _ _ _ hp.supp,
    Line.nsmul_pull] at h
  rw [dim, dim, line_add_left _ _ _ _ hw, line_axis_nsmul]
  rw [← Nat.cast_mul]
  exact congrArg Nat.cast h

private theorem shear [Curve.TurnAPI] (hu : u ^ 2 = -1)
    {M N : Width} (hw : RawWidth false W) (hj : W.In J)
    (hm : AGSubst false false M) (hn : AGSubst false false N)
    (hmj : M.In J) (hnj : N.In J) (hmn : M * N = projW J) (hnm : N * M = projW J) :
    dim E u J (pullW M (2 • W)) = dim E u J (2 • W) := by
  have e := rel_pull_line_sub E u J hm (hw.nsmul 2) (hj.smul _)
    (.inl hu) hw.two_smul.pullOK
  rw [dim, dim, ← (e.iso.Γ.restrictScalars K).finrank_eq,
    ← iso _ (sub E u false J false J N) sub_isOver]
  · rw [sub_comp_sub hm hn (.inl hmj.2) (.inl hu), hmn, sub_projW_self]
  · rw [sub_comp_sub hn hm (.inl hnj.2) (.inl hu), hnm, sub_projW_self]

private theorem has_pencil (hu : u ^ 2 = -1) {c : Color} {x : MarkRow} (hx : AGRow false c x)
    {n : ℕ} (hn : n = 2 ∨ n = 3 ∧ PureRow false x) :
    Nonempty (Line.Pencil (line E u false J (n • FMat.outer x))) := by
  rcases hn with rfl|⟨rfl,hp⟩
  · exact ⟨pencil_two_outer E u J hx (.inl hu)⟩
  · have hpencil : Nonempty (Line.Pencil _) :=
      ⟨(Curve.pencilThree _).pull (row E u false J c x)⟩
    rw [Line.nsmul_pull] at hpencil
    obtain ⟨p⟩ := hpencil
    rw [line_nsmul E u false J hx.outer]
    exact ⟨p.iso ((rel_line_outer E u J hx (.inl hu) hp).iso.symm.nsmul 3)⟩

omit [GradeAPI] in
private theorem ses_dim {X : Space} [Over K X]
    (A B C : Line X) {f : A.vb ⟶ᵥ B.vb.prod B.vb} {g : B.vb.prod B.vb ⟶ᵥ C.vb}
    (ses : VB.SES f g) (acyc : A.Acyclic) (finite : ∀ L : Line X, Module.Finite K L.Γ) :
    finrank K A.Γ + finrank K C.Γ = 2 * finrank K B.Γ := by
  have (L : Line X) : Module.Finite K L.vb.Γ := by
    have := finite L
    exact Module.Finite.equiv (L.ΓEquiv.symm.restrictScalars K)
  have ex : LinSES (f.Γ.restrictScalars K) (g.Γ.restrictScalars K) :=
    ⟨ses.inj.Γ, ses.Γ_exact, ses.surj_Γ_of_van (acyc 0)⟩
  have eq := ex.finrank_eq
  rw [((VB.prodΓEquiv ..).restrictScalars K).finrank_eq, Module.finrank_prod] at eq
  simp only [← (Line.ΓEquiv _ |>.restrictScalars K).finrank_eq]
  rw [← eq, two_mul]

variable [Curve.RRAPI] [Curve.GeometryAPI] [GeoAPI] [GammaKunneth] [Smooth E K]
  [Curve.TurnAPI] [Curve.IsogenyAPI] [Curve.AcyclicAPI]

private theorem rules (hu : u ^ 2 = -1) :
    DimensionRules (dim E u) where
  empty := empty E u
  block := block E u
  shear := shear E u hu
  mid := by
    intro J W hw hp c x hx _ n hn V
    obtain ⟨p⟩ := has_pencil (J := J) E u hu hx hn
    have hv : RawWidth false V := hx.outer.nsmul n
    rw [dim, dim, dim, line_add_right _ _ _ _ _ hv, line_add_right _ _ _ _ _ hv]
    have h := ses_dim _ _ _ (p.ses_link (VB.isoLineTwist _ _) (VB.isoLineTwist _ _))
      (acyc E u hu hw hp) finite_line
    exact_mod_cast h

private theorem finrank_eq_det (hu : u ^ 2 = -1)
    (hw : RawWidth false W) (hp : W.PD J) :
    (finrank K (line E u false J W).Γ : ℂ) = W.det J :=
  (rules E u hu).eq_det hw hp

end Dimension

/-! ### Reduction to geometric fibres -/

open scoped ComplexOrder

open RankCircuits.EC (Geo)
open stage
open Module (finrank rankAtStalk)

variable {A : Type} [CommRing A]

private theorem rank_finrank {K : Type} [Field K] [Algebra A K]
    {M N : Type 1} [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.Projective A M]
    [AddCommGroup N] [Module K N]
    {f : M →ₛₗ[algebraMap A K] N} (hf : BC f) (q : PrimeSpectrum K) :
    rankAtStalk M (q.comap (algebraMap A K)) = finrank K N := by
  let := Module.compHom N (algebraMap A K)
  have : IsScalarTower A K N := ⟨fun a b x => by rw [Algebra.smul_def]; exact mul_smul _ _ _⟩
  rw [← Module.rankAtStalk_isBaseChange hf.isBaseChange, Module.rankAtStalk_eq_finrank_of_free]
  rfl

private theorem prime_induction (P : PrimeSpectrum A → Prop)
    (h : ∀ (K : Type) [Field K] [Algebra A K] [IsAlgClosed K] (q : PrimeSpectrum K),
      P (q.comap (algebraMap A K))) (p : PrimeSpectrum A) : P p := by
  let k := p.asIdeal.ResidueField
  let K := AlgebraicClosure k
  let q : PrimeSpectrum K := default
  have he : q.comap (algebraMap A K) = p := by
    ext x
    change algebraMap A K x = 0 ↔ _
    rw [IsScalarTower.algebraMap_apply A k K, map_eq_zero_iff _ (algebraMap k K).injective]
    exact Ideal.algebraMap_residueField_eq_zero
  exact he ▸ h K q

private theorem fiber [GradeAPI] (E : Geo) (u : A) {W : Width} (J : Scope)
    (hu : u ^ 2 = -1 ∨ RealMatrix W)
    {K : Type} [Field K] [IsAlgClosed K] (φ : A →+* K) :
    ∃ v : K, v ^ 2 = -1 ∧
      (line E u false J W).pull (stage.change E φ false J) = line E v false J W := by
  rcases hu with h|h
  · refine ⟨φ u, ?_, pull_line_change _ _ _ _ _ (.inl h)⟩
    rw [← map_pow, h, map_neg, map_one]
  · obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (n := 2) (by decide)
    exact ⟨v,hv,pull_line_change_real _ _ _ _ _ _ h⟩

variable [GradeAPI] [GeoAPI] [Curve.IsogenyAPI] [Curve.AcyclicAPI] [Curve.RRAPI]
  [Curve.GeometryAPI] [GammaKunneth] [Curve.TurnAPI]

private theorem finish (E : Geo) [Smooth E A] (u : A)
    {J : Scope} {W : Width} (hw : RawWidth false W) (hp : W.PD J)
    (hu : u^2 = -1 ∨ RealMatrix W) :
    (line E u false J W).Clean A ∧ ∀ p : PrimeSpectrum A,
      (rankAtStalk (line E u false J W).Γ p : ℂ) = W.det J := by
  have := qcs E A false J
  have clean := (cbc E A J).clean_line (L := line E u false J W) (fun i =>
    VB.FiberZero.of_exists (by
      intro K _ _ φ
      have := Smooth.map E φ
      refine ⟨_, _, stage.change E φ false J, change_cart φ, ?_⟩
      obtain ⟨v,hv,h⟩ := fiber E u J hu φ
      have ha := acyc E v hv hw hp
      rw [← h] at ha
      exact ha i))
  have := clean.finite
  have := clean.proj
  refine ⟨clean, prime_induction _ ?_⟩
  intro K _ _ _ q
  have := Smooth.map E (algebraMap A K)
  obtain ⟨v,hv,h⟩ := fiber E u J hu (algebraMap A K)
  rw [rank_finrank (clean.bc (change_cart _)), h]
  exact finrank_eq_det E v hv hw hp

public theorem widthRR : stage.WidthRR where
  line_clean E _ _ _ u _ _ hw hp hu := (finish E u hw hp hu).1
  rank_line E _ _ _ u _ _ hw hp hu := (finish E u hw hp hu).2

end OAI.NumberTheory.BSD.AG.WidthRR
