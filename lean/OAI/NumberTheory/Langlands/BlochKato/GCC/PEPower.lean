module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.PEPin
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.MotionIndex
import OAI.NumberTheory.Langlands.FRep.InductionCharacter
import OAI.NumberTheory.Langlands.FRep.Continuity
import OAI.NumberTheory.Langlands.FRep.FRepFactors
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import OAI.NumberTheory.Langlands.ExteriorSpectra
import Mathlib.RingTheory.Polynomial.Vieta
import OAI.NumberTheory.Langlands.ClosureHom.Factor

/-! # Powers of pairs -/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

open Langlands RepresentationTheory.Langlands

variable {p : ℕ} [Fact p.Prime]
open Function Langlands.FRep Langlands.GalCompact

section char
variable {H L : Type} [Group H] [Group L]

lemma hom_test [TopologicalSpace H] [CompactSpace H]
    {X Y : FRep ℂ H} (x : X.IsContinuous) (y : Y.IsContinuous)
    (h : ∀ Z : FRep ℂ H, Z.IsContinuous → Z.homDim X = Z.homDim Y) : X.Iso Y := by
  classical
  have xs := x.unitary.semisimple
  have ys := y.unitary.semisimple
  apply (xs.factors_inj ys).mp
  apply Multiset.ext.mpr
  intro i
  rw [xs.count_eq_homDim,ys.count_eq_homDim]
  by_cases c : i.out.IsContinuous
  · exact h _ c
  have s : i.out.Simple := i.simple.out
  have v (Z : FRep ℂ H) (z : Z.IsContinuous) : i.out.homDim Z = 0 := by
    by_contra n
    exact c (z.of_embeds (s.embeds_iff.mpr (Nat.pos_of_ne_zero n)))
  rw [v _ x,v _ y]

lemma char_esymm (X : FRep ℂ H) (g : H) (n : ℕ) :
    (X.charpoly g).roots.esymm n = (X.exterior n).char g := by
  rw [← sum_roots,roots_exterior]; rfl

lemma char_pow {X : FRep ℂ H} {Y : FRep ℂ L} {g k}
    (d : X.dim = Y.dim)
    (e : ∀ n, (X.exterior n).char g = (Y.exterior n).char k) (n : ℕ) :
    X.char (g^n) = Y.char (k^n) := by
  rw [← powerSum_roots,← powerSum_roots]
  have deg : (X.charpoly g).natDegree = (Y.charpoly k).natDegree := by
    rw [natDegree_charpoly,natDegree_charpoly,d]
  have eq : X.charpoly g = Y.charpoly k := by
    apply Polynomial.ext
    intro i
    rcases lt_or_ge (X.charpoly g).natDegree i with h|h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h,
        Polynomial.coeff_eq_zero_of_natDegree_lt (deg.symm.trans_lt h)]
    rw [Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits _) h,
      Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits _) (h.trans_eq deg),
      (X.charpoly_monic g).leadingCoeff,(Y.charpoly_monic k).leadingCoeff,
      deg,char_esymm,char_esymm,e]
  unfold FRep.roots; rw [eq]

lemma trace_cycle {f : L →* H} [f.range.FiniteIndex] (i : Injective f)
    (x : L) (g : H) (n : ℕ) (e : f x = g^n)
    (cyc : ∀ h, ∃ z : ℤ, (g^z)⁻¹ * h ∈ f.range) (Y : FRep ℂ L) :
    (Y.ind f).char (g^n) = (f.range.index : ℂ) * (Y.char x) := by
  classical
  let := Fintype.ofFinite (H ⧸ f.range)
  have has (t : H ⧸ f.range) : ∃ z : ℤ, (↑(g^z) : H ⧸ f.range) = t := by
    obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective t
    simpa only [QuotientGroup.eq] using cyc h
  choose j hj using has
  let s : CosetSection f := ⟨_,hj⟩
  have r t : (g^n) * s t = s t * f x := by
    rw [e]
    exact (((Commute.refl g).pow_left n).zpow_right (j t)).eq
  have fix (t : H ⧸ f.range) : (g^n) • t = t := by
    rw [← s.mk_mul_apply, r,coset_mul_apply,s.property]
  have val t : s.cocycle (g^n) t = x := by
    have h := s.mul_cocycle (g^n) t
    rw [fix,r] at h
    exact i (mul_left_cancel h)
  rw [Y.char_ind i s]
  simp [fix,val,Subgroup.index_eq_card,Nat.card_eq_fintype_card]

end char

variable {K G : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Group G] [TopologicalSpace G] [GalCompact G]
variable {F : Type} [Field F] [NumberField F]
variable [PeriodRings] {ι : QpBar p ≃+* ℂ}
variable {A : Label p G} {B : Label p K}
variable [GeoAPI] [IndGeomAPI]
variable {L : Type} [Field L] [NumberField L]
variable {e : ClosureHom ℚ F} {d : ClosureHom ℚ L}
variable (a : Play ι A)

include a
lemma ind_compat (i : MotionArc G e d) {X} (x : Eligible X) :
    (A.row e (X.galInd i.f)).Iso
      ((A.row d X).ind i.mapK.toMonoidHom) := by
  apply hom_test (a.continuous e (x.galInd i.f))
    ((a.continuous d x).ind i.mapK_isOpenEmbedding)
  intro V v
  obtain ⟨Y,y,j⟩ := a.onto e V v
  rw [← j.homDim (.refl _),← j.homDim (.refl _),
    homDim_ind,a.homDim e y (x.galInd i.f),
    ← (a.arc y i).homDim (.refl _),a.homDim d (y.galRes _) x]
  exact homDim_ind X Y _

lemma circle_ind (u : ClosureHom F L) (q : u.comp e = d)
    (g : G) (mg : g ∈ KF G e) (n : ℕ) (mn : g^n ∈ KF G d)
    (cyc : ∀ τ ∈ e.range, ∃ z : ℤ, (gal G g ^ z)⁻¹ * τ ∈ d.range)
    {X} (x : Eligible X) :
    (A.row e (X.galInd u)).char (⟨g,mg⟩ ^ n : KF G e) =
      (u.base.degree : ℂ) * (A.row d X).char ⟨g^n,mn⟩ := by
  let i := MotionArc.incl G u q
  change (A.row e (X.galInd i.f)).char _ = (i.f.base.degree : ℂ) * _
  have coe y : (i.mapK y : G) = y := by simp [i]
  rw [(ind_compat a i x).char, ← i.index_mapK]
  apply trace_cycle i.mapK_injective
  · exact Subtype.ext (coe _)
  · intro h
    obtain ⟨z,hz⟩ := cyc _ ((mem_tab ..).mp h.prop)
    have mem : (g^z)⁻¹ * (h:G) ∈ KF G d := by
      rwa [mem_tab,map_mul,map_inv,map_zpow]
    exact ⟨z,⟨_,mem⟩,Subtype.ext (coe _)⟩

variable (b : Play ι B) {g : G} {k : K}
include b

lemma circle_pow (de : d.range ≤ e.range)
    (h : EscPair A B g k) (mg : g ∈ KF G e)
    (cyc : ∀ τ ∈ e.range, ∃ z : ℤ, (gal G g ^ z)⁻¹ * τ ∈ d.range)
    (n : ℕ) : Echo A B d (g^n) (k^n) := by
  intro ng nk X x
  obtain ⟨u,q⟩ := e.exists_factor e.finite d de
  have mk : k ∈ KF K e := by rwa [mem_tab, ← h.gal_eq, ← mem_tab]
  let i := MotionArc.incl G u q
  have pos : 0 < u.base.degree := by
    change 0 < i.f.base.degree
    rw [← i.index_mapK,Subgroup.index_eq_card]
    exact Nat.card_pos
  apply mul_left_cancel₀ (show (u.base.degree : ℂ) ≠ 0 by exact_mod_cast pos.ne')
  rw [← circle_ind a u q g mg n ng cyc x,
    ← circle_ind b u q k mk n nk (h.gal_eq ▸ cyc) x]
  have y := x.galInd u
  apply char_pow ((a.dim e y).trans (b.dim e y).symm)
  intro m
  rw [← (a.exterior e y m).char, ← (b.exterior e y m).char]
  exact h.echo _ mg mk _ (y.exterior m)

public lemma EscPair.pow (h : EscPair A B g k) (n : ℕ) :
    EscPair A B (g^n) (k^n) := by
  have q : gal G (g^n) = gal K (k^n) := by simp [h.gal_eq]
  refine ⟨q,?_⟩
  intro F _ _ f gf kf
  obtain ⟨_,_,_,e,me,cyc,-⟩ := spinning ι (gal G g) (f.isOpen_range f.finite)
    f.range.one_mem
  obtain ⟨_,_,_,d,hd⟩ := fieldTab (e.range ⊓ f.range)
    ((e.isOpen_range e.finite).inter (f.isOpen_range f.finite))
  have t := circle_pow a b (hd.le.trans inf_le_left) h
    ((mem_tab ..).mpr me)
    (fun τ m => by
      obtain ⟨z,zf⟩ := cyc τ m
      exact ⟨z,hd.ge ⟨e.range.mul_mem (e.range.inv_mem (e.range.zpow_mem me _)) m,zf⟩⟩)
    n
  have mg : g^n ∈ KF G d := by
    rw [mem_tab,hd]
    exact ⟨by rw [map_pow]; exact pow_mem me _, (mem_tab ..).mp gf⟩
  have mk : k^n ∈ KF K d := by rwa [mem_tab, ← q, ← mem_tab]
  exact t.larger a.toAccurate b.toAccurate (hd.le.trans inf_le_right) mg mk gf kf
