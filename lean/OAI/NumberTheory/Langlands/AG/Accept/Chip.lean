module

public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.Accept.API
public import OAI.NumberTheory.Langlands.AG.EQC.Preadditive
public import OAI.NumberTheory.Langlands.AG.Accept.Lens
import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic
import OAI.NumberTheory.Langlands.AG.QC.DualIso
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Acceptance proof tools
-/

@[expose] public section

noncomputable section

/-!
## Bundle detectors by ample lines
-/

namespace OAI.NumberTheory.Langlands.AG.Accept

open _root_.CategoryTheory QC
open scoped TensorProduct

variable {k : Type} [Field k] {X : Space k} {A : CommAlgCat k}

private def bySec {V : Bund X} {F : QC X} (s : (homObj V F).Sec) : V.obj ⟶ F :=
  QC.Hom.mk' (fun x => happL (s.eval x)) fun φ h v => by
    rw [← s.naturality φ h]
    exact happ_map ..

private lemma scalar_zero (L : Line X) (x : X A) (a : A)
    (h : ∀ u : L.sheaf.obj x, a • u = 0) : a = 0 := by
  have all : ∀ t : (L.dual.sheaf.tensor L.sheaf).obj x, a • t = 0 := by
    intro t
    induction t using tensor_induction with
    | zero => simp
    | tmul m n =>
        change a • (m ⊗ₜ[A] n) = 0
        rw [← TensorProduct.tmul_smul, h, TensorProduct.tmul_zero]
    | add _ _ hx hy => rw [smul_add, hx, hy, add_zero]
  obtain ⟨t,e⟩ := (L.evalIso.hom.app_bijective x).2 (1 : A)
  have ha : a • L.evalIso.hom.app x t = 0 := by
    rw [← Hom.app_smul, all, Hom.app_zero]
  rw [e] at ha
  exact (mul_one a).symm.trans ha


section
variable [AmpleAPI] [QP X]

theorem spot {L : Line X} (ample : Ample L) (V : Bund X) :
    ∃ (d : ℕ) (n : ℤ) (p : Fin d → (V.obj ⟶ (L.pow n).sheaf)),
      ∀ {A} (x : X A) (v : V.obj.obj x), (∀ i, (p i).app x v = 0) → v = 0 := by
  obtain ⟨n,gn⟩ := (ample.eventually_generated V.dual.property.isFinite).exists
  let H := L.pow n
  obtain ⟨d,s,gen⟩ := (gn.of_iso (dualTensorIso V H.sheaf)).finite
    (IsBundle.homObj V H.isLine.isBundle).isFinite
  refine ⟨d,n, fun i => bySec (s i), ?_⟩
  intro A x v z
  have h (t : (homObj V H.sheaf).obj x) : happ t v = 0 := by
    induction t using gen.induction with
    | mem i => exact z i
    | zero => simp
    | add _ _ hu hv => simp [hu,hv]
    | smul _ _ hu => simp [hu]
  apply ((bidualIso V).hom.app_bijective x).1
  rw [Hom.app_zero]
  apply happ_ext
  intro φ
  rw [happ_bidualIso, zero_happ]
  apply scalar_zero H x
  intro u
  rw [← happ_dualTensorIso]
  exact h _
end

open Tangent

variable {Y : Space k} {G : GD X} {H : GD Y}

def Spots (M : Span G) (V : EQC G) (d : ℕ) : Prop :=
  ∃ L : ELine G, wt L ∈ M ∧ ∃ p : Fin d → (V ⟶ L.sheaf),
    ∀ {A} (x : X A) (v : V.val.obj x), (∀ i, (p i).hom.app x v = 0) → v = 0

variable {M : Span G} {N : Span H} {V : EQC G} {d : ℕ}

lemma Spacious.spots [AmpleAPI] [QP X] {β : Type} {L : β → Line X} (s : Spacious L)
    {F : QC X} (b : F.IsBundle) :
    ∃ d, Spots (gauge L) F.mute d := by
  obtain ⟨E,h,m⟩ := s
  obtain ⟨d,n,p,hp⟩ := spot h ⟨F,b⟩
  refine ⟨d,(E.pow n).quiet,?_,fun i => (EQC.fromMute X).map (p i),hp⟩
  rw [wt_quiet, Line.cls_pow, map_zsmul, map_zsmul, ← wt_quiet]
  exact zsmul_mem m _

lemma Spots.pull (s : Spots M V d) (t : Tangent.Test M N) :
    Spots N ((EQC.pull t.g).obj V) d := by
  obtain ⟨L,m,p,h⟩ := s
  exact ⟨_,t.measured m,fun i => (EQC.pull t.g).map (p i),fun x => h (t.f.app x)⟩

lemma Spots.rank_zero (s : Spots M V 0) : V.val.HasRank 0 := by
  obtain ⟨L,m,p,h⟩ := s
  intro A x
  have : Subsingleton (V.val.obj x) :=
    ⟨fun v w => (h x v (fun i => i.elim0)).trans (h x w (fun i => i.elim0)).symm⟩
  simpa using (HasRank.of_basis (Module.Basis.empty (ι := Fin 0) (M := V.val.obj x) (R := A)))

lemma Spots.next (s : Spots M V (d+1)) :
    ∃ L : ELine G, wt L ∈ M ∧ ∃ u : V ⟶ L.sheaf,
    ∀ {Y : Space k} {H : GD Y} {N : Span H} (t : Tangent.Test M N) {W : EQC H}
      (a : W ⟶ (EQC.pull t.g).obj V),
      a ≫ (EQC.pull t.g).map u = 0 →
      (∀ {A} (y : Y A), Function.Injective (a.hom.app y)) →
      Spots N W d := by
  obtain ⟨L,m,p,h⟩ := s
  refine ⟨L,m,p 0,?_⟩
  intro Y H N t W a z inj
  refine ⟨_,t.measured m,fun i => a ≫ (EQC.pull t.g).map (p i.succ),?_⟩
  intro A y w hw
  apply inj y
  rw [Hom.app_zero]
  apply h (t.f.app y)
  intro i
  cases i using Fin.cases with
  | zero => exact congrArg (fun q => q.hom.app y w) z
  | succ i => exact hw i

end OAI.NumberTheory.Langlands.AG.Accept

/-!
## Acceptance by finite coupons
-/

namespace OAI.NumberTheory.Langlands.AG.Accept

open _root_.CategoryTheory

universe u

section

variable {C : Type*} [Category* C] [Limits.HasZeroMorphisms C]
  {V : Type u} [AddCommGroup V] [Module ℝ V]
  (P : C → Prop) (bill : C → V → Prop)

/-- A valuation, additive among the objects it covers, accrediting specified bills. -/
structure Coupon where
  E : Type u
  [add : AddCommGroup E]
  [mod : Module ℝ E]
  read : V →ₗ[ℝ] E
  cover : C → Prop
  wt : C → E
  additive : K0.IsAdditive (fun X => P X ∧ cover X) wt
  pay {X x} : bill X x → wt X = read x

attribute [instance] Coupon.add Coupon.mod

/-- There are separating coupons covering any finite list. -/
def Deals : Prop :=
  ∀ (l : List C) (x : V), x ≠ 0 → ∃ c : Coupon P bill,
    c.read x ≠ 0 ∧ ∀ X ∈ l, P X → c.cover X

variable {P bill}

lemma Deals.additive (d : Deals P bill) :
    ∃ w, K0.IsAdditive P w ∧ ∀ ⦃X x⦄, bill X x → w X = x := by
  let M := (c : Coupon P bill) → c.E
  let N : Submodule ℝ M :=
    { carrier := { f | ∃ l : List C, ∀ c : Coupon P bill,
        (∀ X ∈ l, P X → c.cover X) → f c = 0 }
      zero_mem' := ⟨[], fun _ _ => rfl⟩
      smul_mem' := by
        rintro a f ⟨l,h⟩
        exact ⟨l, fun c hc => by rw [Pi.smul_apply, h _ hc, smul_zero]⟩

      add_mem' := by
        rintro f g ⟨l,h⟩ ⟨l',h'⟩
        refine ⟨l++l', fun c hc => ?_⟩
        rw [Pi.add_apply, h, h', add_zero]
        · exact fun X m => hc _ (List.mem_append_right _ m)
        · exact fun X m => hc _ (List.mem_append_left _ m) }
  let i := N.mkQ ∘ₗ LinearMap.pi Coupon.read
  have k : i.ker = ⊥ := by
    refine le_bot_iff.mp fun x h => ?_
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at h
    obtain ⟨l,h⟩ := h
    by_contra hx
    obtain ⟨c,n,hc⟩ := d l x hx
    exact n (h c hc)
  obtain ⟨j,hj⟩ := i.exists_leftInverse_of_injective k
  refine ⟨fun X => j (N.mkQ fun c => c.wt X), ⟨?_,?_⟩,?_⟩
  · intro X Y x y e
    apply congrArg j
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨[X,Y], fun c h => sub_eq_zero.mpr <|
      c.additive.iso ⟨x,h _ (by simp) x⟩ ⟨y,h _ (by simp) y⟩ e⟩
  · intro S s x y z
    rw [← map_add, ← map_add]
    apply congrArg j
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨[S.X₁,S.X₂,S.X₃], fun c h => sub_eq_zero.mpr <|
      c.additive.rel s ⟨x,h _ (by simp) x⟩ ⟨y,h _ (by simp) y⟩ ⟨z,h _ (by simp) z⟩⟩
  · intro X x e
    have aux : j (i x) = x := LinearMap.congr_fun hj x
    exact Eq.trans (congrArg (fun f => j (N.mkQ f)) (funext fun c => c.pay e)) aux
end

open Tangent

variable {k : Type} [Field k] {X : Space k}
  {M : Span (GD.discrete X)}
  {B : Type*} [CommRing B] [Algebra ℝ B]
  (q : Chars M →ₐ[ℝ] B)

def burst (d : ℕ) (b : B) := ∑ i ∈ Finset.range d, (i.factorial : ℝ)⁻¹ • b ^ i

inductive Bills (d : ℕ) : QC X → B → Prop
  | line (E : QC.Line X) (m : wt E.quiet ∈ M) :
      Bills d E.sheaf (burst d (q (charLine _ m)))

variable [ChowBM k] [Biv (Space k)] [Orientation k] [Good X] [ChernAPI k]

omit [Good X] in
private lemma neutral : c1 (QC.Line.one X) = 0 := by
  let E := QC.Line.one X
  have h : c1 (E.mul E) = c1 E := c1_iso (QC.tensorRid _)
  rw [ChernAPI.c1_mul] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

private def tokens : AddSubmonoid (RA X × B) where
  carrier := { x | ∃ E : QC.Line X, ∃ m : wt E.quiet ∈ M,
    RA.of (c1 E) = x.1 ∧ q (charLine _ m) = x.2 }
  zero_mem' := by
    let E := QC.Line.one X
    have z : wt E.quiet = 0 := by simp [wt_quiet, E]
    have m : wt E.quiet ∈ M := by rw [z]; exact M.zero_mem
    refine ⟨E,m,?_,?_⟩
    · rw [neutral, map_zero]
      rfl
    · rw [charLine, show (⟨_,m⟩ : M) = 0 from Subtype.ext z, map_zero, map_zero]
      rfl
  add_mem' := by
    rintro x y ⟨E,mx,ex,hx⟩ ⟨F,my,ey,hy⟩
    have z : wt (E.mul F).quiet = wt E.quiet + wt F.quiet := by simp [wt_quiet]
    have m : wt (E.mul F).quiet ∈ M := by rw [z]; exact M.add_mem mx my
    refine ⟨E.mul F,m,?_,?_⟩
    · rw [ChernAPI.c1_mul, map_add, ex, ey]
      rfl
    · rw [Prod.snd_add, ← hx, ← hy, charLine,
        show (⟨_,m⟩ : M) = ⟨_,mx⟩ + ⟨_,my⟩ from Subtype.ext z, map_add, map_add]
      rfl

variable [QP X] [GComparison k] [Algebra ℚ B]

private lemma deals_shows (r : SmoothBlocks X) (exp : Exposes X)
    (deals : ∀ d, Deals QC.IsBundle (Bills q d)) : Shows ℝ (tokens q) := by
  refine r.shows exp _ .id (fun _ _ => id) ?_
  intro d
  obtain ⟨w,h,g⟩ := (deals d).additive
  refine ⟨w,h,?_⟩
  rintro x ⟨E,m,e,hx⟩
  rw [← hx]
  exact ⟨E,e,g (.line E m)⟩

variable {β : Type} {L : β → QC.Line X}

open MvPolynomial in
lemma deals_relation (r : SmoothBlocks X) (exp : Exposes X)
    (f : Chars (gauge L) →ₐ[ℝ] B) (sound : ∀ x, f x = 0 → Dzero _ x)
    (deals : ∀ d, Deals QC.IsBundle (Bills f d))
    {p : MvPolynomial β ℚ}
    (rel : aeval (fun j => c1 (L j)) p = 0) :
    Relation L p := by
  apply sound
  apply deals_shows f r exp deals
  rw [← map_zero (RA.of (X := X)), ← rel]
  clear rel
  induction p using MvPolynomial.induction_on with
  | C a =>
      rw [aeval_C, aeval_C]
      convert (Algebra.adjoin ℝ _).algebraMap_mem (a:ℝ) using 1
      ext
      · simp
      · simp
        rw [show algebraMap ℚ B = (algebraMap ℝ B).comp (algebraMap ℚ ℝ) from Subsingleton.elim ..]
        simp
  | add _ _ hx hy =>
      rw [map_add, map_add, map_add, map_add]
      exact add_mem hx hy
  | mul_X _ j hx =>
      rw [map_mul, map_mul, map_mul, map_mul, aeval_X, aeval_X]
      have h : (RA.of (c1 (L j)), f (charLine _ (gauge_axis L j))) ∈ tokens f :=
        ⟨_,gauge_axis L j,rfl,rfl⟩
      exact mul_mem hx (Algebra.subset_adjoin h)

end OAI.NumberTheory.Langlands.AG.Accept
