module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade.Edge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade.Abelian
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Partial
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Bichain.Quasi
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite
open BSD.Common BSD.SharedCat _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex
open Replay

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes}

variable {E D : Type*} [Category* E] [Abelian E] [Category* D] [Abelian D]

attribute [local instance] Abelian.hasFiniteBiproducts

section Wide

variable [PartialLength D] {X Y Z T : D}

/-- Has finite quotients of unbounded length. -/
def Wide (X : D) : Prop :=
  ∀ R : ℝ, ∃ Q : D, FinLen Q ∧ R < flen Q ∧ ∃ q : X ⟶ Q, Epi q

namespace Wide

lemma of_epi (f : X ⟶ Y) [Epi f] (y : Wide Y) : Wide X := by
  intro R
  obtain ⟨Q,F,h,q,_⟩ := y R
  exact ⟨Q,F,h,f ≫ q, inferInstance⟩

lemma loss {f : X ⟶ Y} {g : Y ⟶ Z} [Epi g] (a : ExactPair f g)
    (x : FinLen X) (y : Wide Y) : Wide Z := by
  intro R
  obtain ⟨Q,F,h,q,_⟩ := y (R + flen X)
  refine ⟨_,x.cokernel (f ≫ q) F, ?_, a.desc (q ≫ cokernel.π _) ?_, epi_of_epi_fac (a.g_desc ..)⟩
  · linarith [flen_add_cokernel (f ≫ q) x F, flen_nonneg (kernel (f ≫ q))]
  · rw [← Category.assoc, cokernel.condition]

lemma extension {f : X ⟶ Y} {g : Y ⟶ Z} (s : IsSES f g)
    (x : Wide X) (z : FinLen Z) : Wide Y := by
  intro R
  obtain ⟨Q,F,h,q,_⟩ := x R
  have := s.mono
  have c : FinLen (cokernel (pushout.inr f q)) :=
    z.iso (s.isCokernel.coconePointUniqueUpToIso (cokernelIsCokernel f) ≪≫
      @asIso _ _ _ _ _ (isIso_cokernel_map_of_isPushout (.of_hasPushout f q)))
  have p : FinLen (pushout f q) :=
    FinLen.X₂ (IsSES.cokernel (pushout.inr f q)).shortExact F c
  exact ⟨_,p,h.trans_le (flen_le_of_mono (pushout.inr f q) F p),pushout.inl f q,inferInstance⟩

lemma across {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ T}
    (a : ExactPair f g) (b : ExactPair g h) (e : Epi h)
    (x : FinLen X) (y : Wide Y) (t : FinLen T) :
    Wide Z := by
  have a' : ExactPair f (factorThruImage g) :=
    (exactPair_comp_mono_iff (image.ι g)).mp (by rw [image.fac]; exact a)
  have b' : ExactPair (image.ι g) h :=
    (exactPair_epi_comp_iff (factorThruImage g)).mp (by rw [image.fac]; exact b)
  exact extension ⟨b',inferInstance,e⟩ (loss a' x y) t

end Wide
end Wide

lemma run_quasi (A : Engine E D)
    (h : ∀ ⦃X Y Z⦄ ⦃f : X ⟶ Y⦄ ⦃g : Y ⟶ Z⦄,
      IsSES f g → IsSES (A.F.map f) (A.F.map g))
    {x y : Bd E} (f : x ⟶ y) (q : QuasiIso f.hom) :
    QuasiIso (A.run.map f) := by
  have : A.F.PreservesHomology :=
    (A.F.exact_tfae.out 1 3).mp fun (Z : ShortComplex E) (s : Z.ShortExact) ↦ (h s.ses).shortExact
  exact Bichain.quasiIso_horizontal (A.bi.map f.hom)
    (inferInstanceAs (QuasiIso ((A.F.mapHomologicalComplex _).map f.hom)))

lemma runFin_quasi (A : Engine (Domain K S ℤ) (Modules ℤ)) (a : Firm A)
    {x y : FiniteBd K S ℤ} (f : x ⟶ y) (q : QuasiIso f.hom) :
    QuasiIso ((runFin A).map f) := by
  rw [runFin, ← run_pre]
  exact run_quasi _ (fun {_ _ _ _ _} s ↦ a (EFin.strict s)) f q

section Bottom
variable {x : Bd E} {s : ℤ}

lemma raised (h : x.obj.IsGE s) :
    ∃ (b : ℤ) (y : Bd E), Scope y s b ∧ ∃ f : x ⟶ y, QuasiIso f.hom := by
  obtain ⟨_,b,_,_⟩ := x.bounded
  let Y := x.obj.truncGE s
  have : Y.IsStrictlyLE (max b s) :=
    (isStrictlyLE_iff _ _).mpr fun i hi ↦
      (x.obj.isZero_of_isStrictlyLE b i (by omega)).of_iso (x.obj.truncGEXIso s i (by omega))
  exact ⟨max b s,⟨Y,s,max b s,inferInstance,this⟩,
    fun i hi ↦ hi.elim (Y.isZero_of_isStrictlyGE s i ·)
      (Y.isZero_of_isStrictlyLE _ i ·), ⟨x.obj.πTruncGE s⟩,
    inferInstanceAs (QuasiIso (x.obj.πTruncGE s))⟩

lemma bottom (h : x.obj.IsStrictlyGE s) (ne : ¬ IsZero (x.obj.homology s)) :
    ∃ (m z : Bd E), Scope m s s ∧ ¬ IsZero (m.obj.X s) ∧ z.obj.IsGE (s+1) ∧
      ∃ (f : m ⟶ x) (g : x ⟶ z), IsSES f.hom g.hom := by
  obtain ⟨_,b,_,_⟩ := x.bounded
  let M := x.obj.truncLE s
  have : M.IsStrictlyGE s :=
    (isStrictlyGE_iff _ _).mpr fun i hi ↦
      (x.obj.isZero_of_isStrictlyGE s i hi).of_iso (x.obj.truncLEXIso s i hi)
  let t := x.obj.shortComplexTruncLE s
  have a : t.ShortExact := x.obj.shortComplexTruncLE_shortExact s
  have := a.epi_g
  refine ⟨⟨M,s,s,inferInstance,inferInstance⟩, ⟨t.X₃,s,b,
    (isStrictlyGE_iff _ _).mpr (fun i hi ↦ .of_epi (t.g.f i) (x.obj.isZero_of_isStrictlyGE s i hi)),
    (isStrictlyLE_iff _ _).mpr (fun i hi ↦ .of_epi (t.g.f i) (x.obj.isZero_of_isStrictlyLE b i hi))⟩,
    fun i hi ↦ hi.elim (M.isZero_of_isStrictlyGE s i ·) (M.isZero_of_isStrictlyLE s i ·),
    ?_, ?_, ⟨t.f⟩, ⟨t.g⟩, a.ses⟩
  · exact fun e ↦ ne (.of_epi (homologyMap (x.obj.ιTruncLE s) s)
      ((show M.ExactAt s from .of_isZero e).isZero_homology))
  · apply (isGE_iff _ _).mpr
    intro i hi
    exact (exactAt_iff_isZero_homology _ _).mpr
      (.of_mono (homologyMap (x.obj.shortComplexTruncLEX₃ToTruncGE s (s+1)) i)
        ((x.obj.truncGE (s+1)).isZero_of_isGE _ i hi))

end Bottom

/-- Projecting to an isolated column gives an iso on cohomology. -/
def isolate {x : Bd E} {s : ℤ} (t : Scope x s s) (A : Engine E D) (i : ℤ) :
    (A.run.obj x).homology i ≅ (A.F.obj (x.obj.X s)).homology (i-s) :=
  let c := t.hull A
  have h : IsIso c.proj := c.ses.isIso_g_iff.mpr (c.tailHull.tiny (by omega))
  (homologyFunctor _ _ i).mapIso (@asIso _ _ _ _ _ h) ≪≫ columnH _ s i

/-! ## Sharpness on a surface -/

variable {r : Ref K} {W : Modules ℤ ⥤ D} [W.Additive]
  {d s : ℤ} {x : FiniteBd K S ℤ}

namespace Surface

variable (T : Surface S r W d)

lemma quasi {x y : FiniteBd K S ℤ} (f : x ⟶ y) (q : QuasiIso f.hom) :
    QuasiIso (T.pages.run.map f) :=
  run_quasi _ (fun {_ _ _ _ _} h ↦ T.ses (EFin.strict h)) f q

variable [PreservesFiniteLimits W] [PreservesFiniteColimits W]

/-- Comparison range with a cohomological bottom bound. -/
lemma sharp_range (h : x.obj.IsGE s) (i : ℤ) :
    (i ≤ s+d → Mono (T.alpha x i)) ∧ (i < s+d → IsIso (T.alpha x i)) := by
  obtain ⟨_,y,t,f,q⟩ := raised h
  have := T.quasi f q
  have := runFin_quasi _ (compact_firm _ _ r) f q
  rw [(asIso (homologyMap (T.pages.run.map f) i)).eq_comp_inv.mpr (T.natural f i).symm]
  constructor
  · intro hi
    have := T.edge t i hi
    infer_instance
  · intro hi
    have := T.iso t i hi
    infer_instance

variable [PartialLength D]

/-- Sharpness input for the single-column case.
For each nonzero module we ask for quotient abundance at the edge;
also vanishing in the one degree immediately above. -/
structure Verge : Prop where
  finite (M : Modules ℤ) (h : Finite M) : FinLen (W.obj M)
  wide (M : EFin K S ℤ) (h : ¬ IsZero M) : Wide ((T.pages.F.obj M).homology d)
  above (M : EFin K S ℤ) : IsZero ((T.pages.F.obj M).homology (d+1))

namespace Verge

variable {T} (v : T.Verge)

include v

lemma small (h : x.obj.IsGE s) (i : ℤ) (hi : i < s+d) :
    FinLen ((T.pages.run.obj x).homology i) :=
  have := (T.sharp_range h i).2 hi
  (v.finite _ (compact_finite _ _ r x i)).iso (asIso (T.alpha x i))

private lemma lifted (h : x.obj.IsStrictlyGE s) (ne : ¬ IsZero (x.obj.homology s)) :
    Wide ((T.pages.run.obj x).homology (s+d)) := by
  obtain ⟨m,z,t,n,hz,f,g,u⟩ := bottom h ne
  let l := (T.sesRun (show FinSES f g from fun i ↦ EFin.short (u.f i))).les
  have zero : IsZero ((T.pages.run.obj m).homology (s+d+1)) := by
    apply IsZero.of_iso _ (isolate t T.pages (s+d+1))
    rw [show s+d+1-s = d+1 by omega]
    exact v.above _
  refine Wide.across (l.exact₁' (s+d-1) _ (sub_add_cancel ..)) (l.exact₂ _)
    ((l.exact₃ _).epi_iff.mpr (zero.eq_of_tgt ..))
    (v.small hz _ (by omega)) ?_ (v.small hz _ (by omega))
  apply Wide.of_epi (isolate t T.pages (s+d)).hom
  rw [add_sub_cancel_left]
  exact v.wide _ n

/-- At the first degree outside the comparison isomorphism
range, even the cokernel has arbitrarily large finite quotients. -/
theorem sharp (h : x.obj.IsGE s) (ne : ¬ IsZero (x.obj.homology s)) :
    Wide (cokernel (T.alpha x (s+d))) := by
  apply Wide.loss (ExactPair.cokernel _) (v.finite _ (compact_finite _ _ r x _))
  obtain ⟨_,y,t,f,q⟩ := raised h
  have := T.quasi f q
  exact Wide.of_epi (homologyMap (T.pages.run.map f) _)
    (v.lifted t.ge (fun e ↦ ne (e.of_iso (asIso (homologyMap f.hom s)))))

end Verge
end Surface
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade
