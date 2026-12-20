module

public import OAI.NumberTheory.BSD.AG.End.Isogeny
public import OAI.NumberTheory.BSD.AG.End.Frob
public import OAI.NumberTheory.BSD.AG.Curve.Acyclic
import OAI.NumberTheory.BSD.AG.End.Torsion
import OAI.NumberTheory.BSD.AG.End.TurnLine
import OAI.NumberTheory.BSD.AG.End.FLFMapMore
import OAI.NumberTheory.BSD.AG.End.Zeros
import OAI.NumberTheory.BSD.AG.Pos.Serre

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG

open Function

namespace Curve.IsogenyProof

open RankCircuits.EC (Geo)

/-- Inputs from the geometric degree theory. -/
def PositiveDegree : Prop :=
  ∀ {E : Geo} {A : Type} [CommRing A] [Smooth E A]
    {L : Line (Curve.over E (Spec A))} {d : ℕ}, 0 < d → HasDegree L d →
      L.Patches ∧ FLF A L.Γ d ∧ L.StableSections A ∧
      ∀ {s} (hs : L.Section s), Affine hs.basic.space

theorem positiveDegree [RRAPI] [AcyclicAPI] : PositiveDegree := by
  intro E A _ _ L d hd h
  have hd' := Int.natCast_pos.mpr hd
  refine ⟨Line.patches_of_H (h.acyclic hd' 0), h.flf_nat hd, (h.clean hd').stableSections,
    fun hs => (h.ample hd').affine_basic ?_ hs⟩
  exact (Filter.eventually_gt_atTop 0).mono fun n hn =>
    (h.nsmul n).acyclic (mul_pos (Int.natCast_pos.mpr hn) hd')

variable {E : Geo} {A : Type} [CommRing A] {K : Type} [Field K]
  {S T : Space} {d : ℕ} [CoordAPI]

theorem eq_zero (f : Hom S (Curve E)) (h : f.val (Z E) = 0) : f = 0 :=
  Hom.ext _ _ fun p => Z_eq_zero.mp (congrArg (Val.eval p) h)

theorem nonzero (f : Hom (Curve.over E (Spec K)) (Curve E))
    (hf : 0 < degree ((θ E).pull f)) :
    f.val (Z E) ≠ 0 := by
  intro h
  rw [eq_zero f h, θ_pull_zero, degree_zero] at hf
  exact lt_irrefl _ hf

variable [ThetaAPI]

section
variable [RRAPI] [Smooth E A] {f : Hom (Curve.over E (Spec A)) (Curve E)}

theorem inj (hd : 0 < d) (hf : HasDegree ((θ E).pull f) d)
    (hs : ((θ E).pull f).StableSections A)
    [IsAlgClosed K] [Algebra A K] :
    Injective (((section_pull_Z f).mul2 A).baseChange K) := by
  let g := Spec.map (algebraMap A K)
  have := Smooth.baseChange E A K
  have c : (bc E g).CartOver (algebraMap A K) := (cart_bc E g).flip
  have h : 0 < degree ((θ E).pull (f.comp (bc E g))) := by
    rw [Line.pull_comp, hf g]
    exact Int.natCast_pos.mpr hd
  exact Line.Section.injective_mul2_baseChange _ hs c
    (mul_cancel (section_pull_Z (f.comp (bc E g))) (nonzero _ h))

theorem zeros (pd : PositiveDegree) (hd : 0 < d) (hf : HasDegree ((θ E).pull f) d) :
    Affine (section_pull_Z f).zeros.space ∧ FLF A (O (section_pull_Z f).zeros.space) d := by
  obtain ⟨hp,h1,hs,-⟩ := pd hd hf
  have hd2 : HasDegree ((2 : ℕ) • (θ E).pull f) (2*d : ℕ) := by
    rw [Int.natCast_mul]
    exact hf.nsmul 2
  refine (section_pull_Z f).zeros_flf A hp (section_pull_X f) (section_pull_Y f)
    ?_ ?_ d h1 (pd (mul_pos (by decide) hd) hd2).2.1 (fun _ _ _ _ => inj hd hf hs)
  · have hd5 : HasDegree ((2 : ℕ) • (θ E).pull f + (3 : ℕ) • (θ E).pull f) (5*d : ℕ) := by
      rw [← add_nsmul, Int.natCast_mul]
      exact hf.nsmul 5
    exact (pd (mul_pos (by decide) hd) hd5).2.2.2 _
  · intro p
    rw [or_iff_not_imp_left]
    intro hz
    have c := coord (f p.x)
    exact ((c.nonunit hz).1).mul (c.raw.isUnit_y hz)

end

theorem cart (f : Hom (Curve.over E S) (Curve E))
    (i : Hom T S) (y : Hom T (Curve E)) :
    let j := (section_pull_Z (f.comp (bc E i) - y.comp (Hom.fst _ _))).zeros.incl
    Cart ((Hom.fst _ _).comp j) ((bc E i).comp j) (i.pair y) ((Hom.fst _ _).pair f) := by
  refine Cart.of_point ?_ ?_ ?_ ?_
  · exact Hom.ext _ _ fun x => Prod.ext rfl
      (sub_eq_zero.mp (Z_eq_zero.mp x.property)).symm
  · intro R p q h
    have hi : i p = q.1 := congrArg Prod.fst h
    have hy : y p = f q := congrArg Prod.snd h
    refine ⟨⟨(p,q.2), ?_⟩, rfl, Prod.ext hi rfl⟩
    change Z E (f (i p,q.2) - y p) = 0
    rw [Z_eq_zero, sub_eq_zero, hi, hy]
    rfl
  · intro R p q h h'
    have e := congrArg Prod.snd h'
    exact Subtype.ext (Prod.ext h e)
  · intro A _ p h h'
    exact ⟨h,h'.2⟩

variable [RRAPI]

theorem isogeny (pd : PositiveDegree) (hs : GoodOn E S)
    (f : Hom (Curve.over E S) (Curve E))
    (hd : 0 < d) (hf : HasDegree ((θ E).pull f) d) :
    ((Hom.fst _ _).pair f).FLF d := by
  apply Hom.FLF.of_tests
  intro A _ c
  let i := (Hom.fst _ _).comp c
  let y := (Hom.snd _ _).comp c
  have := hs.smooth i
  have hf' : HasDegree ((θ E).pull (f.comp (bc E i))) d := hf.pull i
  obtain ⟨ha,hm⟩ := zeros pd hd (hf'.theta_sub_const (hs.pull i) y)
  exact ⟨_, _, _, cart f i y, ha, RingHom.flf_algebraMap_iff.mpr hm⟩

theorem mul_flf (pd : PositiveDegree) (hs : GoodOn E S) (n : ℤ) (hn : n ≠ 0) :
    (mul E S n).FLF (n.natAbs ^ 2) :=
  isogeny pd hs (n • Hom.snd S (Curve E)) (pow_pos (Int.natAbs_pos.mpr hn) _) (by
    rw [Int.natCast_pow, Int.natCast_natAbs, sq_abs]
    exact HasDegree.theta_mul ..)

theorem multiplication (pd : PositiveDegree) : IsogenyAPI where
  flf_mul := mul_flf pd
  surjective_nsmul E K _ _ n hn y := by
    by_cases hs : Smooth E K
    · have hn' : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn
      have hm := mul_flf pd (good_spec E K) n hn'
      obtain ⟨x,hx⟩ := hm.surjective (pow_pos (Int.natAbs_pos.mpr hn') _) K (atPt y)
      exact ⟨x.2, (natCast_zsmul _ n).symm.trans (congrArg Prod.snd hx)⟩
    · exact ⟨0, (smul_zero _).trans (eq_zero_of_bad hs y).symm⟩

/-! ## Frobenius -/

theorem degree_card (pd : PositiveDegree) [Smooth E K]
    (f : Hom (Curve.over E (Spec K)) (Curve E))
    (hd : 0 < degree ((θ E).pull f))
    (hc : ∀ {R : LR} (i : K →+* R) (p : Curve E R), f (i,p) = 0 →
      ∃ q : Curve E (.of K), f (.id _,q) = 0 ∧ (Curve E).map i q = p) :
    degree ((θ E).pull f) = Nat.card {q : Curve E (.of K) // f (.id _,q) = 0} := by
  have hf := isogeny pd (good_spec E K) f (Int.pos_iff_toNat_pos.mp hd)
    (by rw [Int.toNat_of_nonneg hd.le]; exact HasDegree.field _)
  have c := FP.cart (origin E (Spec K)) ((Hom.fst _ _).pair f)
  have h := c.flf hf
  have := h.affine
  rw [card_kernel c h.fromSpec hc, Int.toNat_of_nonneg hd.le]

section

variable (E K) [Smooth E K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

local notation "φ" => frob E K p
local notation "ι" => Hom.snd (Spec K) (Curve E)

theorem degree_frob : degree ((θ E).pull φ) = p := by
  obtain ⟨e,-⟩ := exists_frob_iso E K p
  rw [degree_iso e, degree_nsmul, degree_theta, mul_one]

theorem degree_frob_sub_pos : 0 < degree ((θ E).pull (φ - ι)) := by
  refine degree_pos_of_zero (section_pull_Z _) ?_ (atPt (R := .of K) 0) ?_
  · intro h
    have e := degree_frob E K p
    rw [sub_eq_zero.mp (eq_zero _ h), show degree ((θ E).pull ι) = 1 from degree_theta] at e
    exact hp.out.ne_one (by exact_mod_cast e.symm)
  · change ¬IsUnit (Z E (φ (_,0) - 0))
    rw [frob_zero, sub_zero, CoordAPI.Z_zero]
    exact not_isUnit_zero

theorem degree_frob_sub (pd : PositiveDegree) :
    degree ((θ E).pull (φ - ι)) = Nat.card (Curve E (.of (ZMod p))) := by
  let j : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  let f (x : Curve E (.of (ZMod p))) : Curve E (.of K) := (Curve E).map j x
  have hf (x) : (φ - ι) (R := .of K) (.id _, f x) = 0 :=
    sub_eq_zero.mpr ((frob_fixed E K p _ _ j).mpr ⟨x,rfl⟩)
  rw [degree_card pd _ (degree_frob_sub_pos E K p)]
  · refine congrArg (Nat.cast (R := ℤ)) (Nat.card_congr ?_)
    refine (Equiv.ofBijective (fun x => ⟨f x,hf x⟩) ⟨?_,?_⟩).symm
    · intro x y e
      have : f x = f y := congrArg Subtype.val e
      exact map_injective E j.injective this
    · rintro ⟨x,hx⟩
      obtain ⟨y,hy⟩ := (frob_fixed (R := .of K) E K p (RingHom.id K) x j).mp (sub_eq_zero.mp hx)
      exact ⟨y,Subtype.ext hy⟩
  · intro R i x hx
    obtain ⟨y,hy⟩ := (frob_fixed E K p i x (i.comp j)).mp (sub_eq_zero.mp hx)
    exact ⟨_,hf y,(Space.map_comp (S := .of K) (Curve E) i j y).symm.trans hy⟩

theorem degree_frob_add [CubeAPI] (pd : PositiveDegree) :
    degree ((θ E).pull (φ + ι)) =
      2 * ((p : ℤ) + 1) - Nat.card (Curve E (.of (ZMod p))) := by
  obtain ⟨c⟩ := CubeAPI.cube φ ι (-ι)
  obtain ⟨e⟩ := CubeAPI.even ι
  have h := degree_iso c
  rw [add_neg_cancel_right, add_neg_cancel, ← sub_eq_add_neg] at h
  simp only [RRAPI.degree_add,
    degree_frob_sub E K p pd, θ_pull_zero, degree_zero, degree_frob,
    degree_iso e, show degree ((θ E).pull ι) = 1 from degree_theta] at h
  rw [eq_sub_iff_add_eq, ← add_zero (degree _ + _), ← h]
  ring

end

variable [CubeAPI]

omit [CoordAPI] [ThetaAPI] in
theorem center_invert [Smooth E K] (L : Line (Curve.over E (Spec K))) :
    center (L.pull ((Hom.fst _ _).pair (-Hom.snd _ _))) = -center L := by
  let i := (Hom.fst _ _).pair (-Hom.snd (Spec K) (Curve E))
  have hp (f : Hom (Spec K) (Curve E)) :
      center ((pointLine f).pull i) = center (pointLine (-f)) := by
    change center ((θ E).pull (-Hom.snd _ _ - f.comp (Hom.fst _ _))) =
      center ((θ E).pull (Hom.snd _ _ - -f.comp (Hom.fst _ _)))
    rw [sub_neg_eq_add, sub_eq_add_neg, ← neg_add]
    obtain ⟨e⟩ := CubeAPI.even (Hom.snd _ _ + f.comp (Hom.fst _ _))
    exact center_iso e
  obtain ⟨e⟩ := iso_point_center L
  rw [center_iso (e.pull i), ← pointLine_zero, Line.add_pull, Line.zsmul_pull,
    RRAPI.center_add, center_zsmul, hp, hp, neg_zero, RRAPI.center_point, RRAPI.center_point,
    Hom.zero_apply, smul_zero, add_zero, Hom.neg_apply, test_id]

omit [CoordAPI] [ThetaAPI] in
theorem twice [Smooth E K] (f : Hom (Curve.over E (Spec K)) (Curve E))
    (hf : ∀ {R : LR} (i : Spec K R) (x : Curve E R), f (i,-x) = -f (i,x)) :
    Nonempty (Line.Iso (((2:ℕ) • θ E).pull f)
      (degree ((θ E).pull f) • ((2:ℕ) • θOver E (Spec K)))) := by
  rw [RRAPI.iso_iff, Line.nsmul_pull, degree_nsmul, degree_zsmul, degree_nsmul, degree_theta,
    center_nsmul, center_zsmul, center_nsmul, center_theta, smul_zero, smul_zero, mul_one]
  refine ⟨mul_comm .., ?_⟩
  have e : f.comp ((Hom.fst _ _).pair (-Hom.snd _ _)) = -f :=
    Hom.ext _ _ fun x => hf x.1 x.2
  obtain ⟨g⟩ := CubeAPI.even f
  have h := center_invert ((θ E).pull f)
  rw [← Line.pull_comp, e, center_iso g] at h
  rw [two_nsmul]
  exact eq_neg_iff_add_eq_zero.mp h

theorem frobenius (pd : PositiveDegree) : FrobLineAPI where
  frob_iso E K _ p _ _ := exists_frob_iso E K p
  frob_sub_iso E K _ _ _ p _ _ := by
    rw [← natCast_zsmul _ (Nat.card _), ← degree_frob_sub E K p pd]
    refine twice _ fun i x => ?_
    change frob E K p (i,-x) - -x = -(frob E K p (i,x) - x)
    rw [frob_neg, neg_sub_neg, neg_sub]
  frob_add_iso E K _ _ _ p _ _ := by
    rw [← degree_frob_add E K p pd]
    refine twice _ fun i x => ?_
    change frob E K p (i,-x) + -x = -(frob E K p (i,x) + x)
    rw [frob_neg, neg_add]

end Curve.IsogenyProof

namespace Curve.IsogenyProof

variable [CoordAPI] [ThetaAPI] [RRAPI] [AcyclicAPI]

public theorem isogenyAPI : IsogenyAPI :=
  multiplication positiveDegree

public theorem frobLineAPI [CubeAPI] : FrobLineAPI :=
  frobenius positiveDegree

end Curve.IsogenyProof
end OAI.NumberTheory.BSD.AG
