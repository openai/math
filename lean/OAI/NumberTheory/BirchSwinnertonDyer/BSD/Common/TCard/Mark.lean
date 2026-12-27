module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TCard.Family
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Laurent.Pole
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap

/-!
# Rigidity of marked Tate-normal curves
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TCard

variable {R S : Type} [CommRing R] [CommRing S]
variable {k : Type} [Field k]

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic hiding Point Point.mk
open CategoryTheory
variable (s : TCard)

/-- Canonical point. -/
def mark (a : s.B →+* R) : s.E.pt a :=
  aff _ _ 0 0 (by
    rw [map_W, WeierstrassCurve.Affine.equation_iff]
    simp [W])

lemma map_mark {a : s.B →+* R} {b : s.B →+* S}
    (i : R →+* S) (h : i.comp a = b) :
    s.E.map i h (s.mark a) = s.mark b := by
  unfold mark E
  rw [map_aff, aff_eq_aff]; simp

/-- Minus the canonical point. -/
def M (a : s.B →+* R) : s.E.pt a :=
  aff _ _ 0 (a s.T) (by
    rw [map_W, WeierstrassCurve.Affine.equation_iff]
    simp [W]
    ring)

/-- Minus twice the canonical point. -/
def D (a : s.B →+* R) : s.E.pt a :=
  aff _ _ (a s.T) 0 (by
    rw [map_W, WeierstrassCurve.Affine.equation_iff]
    simp [W]
    ring)

private def Laws (a : s.B →+* R) : Prop :=
  -s.mark a = s.M a ∧ -(s.mark a + s.mark a) = s.D a ∧ s.r • s.mark a = 0

open WeierstrassCurve.Affine in
private lemma laws_field (a : s.B →+* k) : s.Laws a := by
  classical
  have hx := (s.isUnit_of_δ _ (s.unit_δ a)).ne_zero
  let f := (ofPt (s.W s.T) a).symm
  have hm : -s.mark a = s.M a := by
    unfold mark M E
    apply f.injective
    simp only [map_neg,f,ofPt_symm_aff,Point.mk,Point.neg_some,Point.some.injEq]
    simp [negY,W]
  have hd : -(s.mark a + s.mark a) = s.D a := by
    unfold mark D E
    apply f.injective
    have k : 0 ≠ ((s.W s.T).map a).toAffine.negY 0 0 := by simpa [W, negY] using hx.symm
    simp only [map_neg,map_add,f,ofPt_symm_aff,Point.mk, Point.add_self_of_Y_ne' k,
      neg_neg,Point.some.injEq, slope_of_Y_ne rfl k]
    simp [addX, negAddY,W]
  refine ⟨hm,hd,?_⟩
  by_cases h : s.r = 4
  · have : -s.D a = s.D a := by
      unfold D E
      apply f.injective
      simp only [map_neg,f,ofPt_symm_aff,Point.mk,Point.neg_some,Point.some.injEq]
      simp [negY,W,c,h]
    rw [h]; grind
  · have : -(s.M a + s.D a) = s.D a := by
      unfold M D E
      apply f.injective
      simp only [map_neg,map_add,f,ofPt_symm_aff,Point.mk, Point.add_of_X_ne' hx.symm,
        neg_neg,Point.some.injEq,slope_of_X_ne hx.symm]
      simp [negAddY,addX,W,c,h,hx]
    rw [s.ok.resolve_left h]; grind

lemma map_M {a : s.B →+* R} {b : s.B →+* S}
    (i : R →+* S) (h : i.comp a = b) :
    s.E.map i h (s.M a) = s.M b := by
  subst b; unfold M E; rw [map_aff,aff_eq_aff]; simp

lemma map_D {a : s.B →+* R} {b : s.B →+* S}
    (i : R →+* S) (h : i.comp a = b) :
    s.E.map i h (s.D a) = s.D b := by
  subst b; unfold D E; rw [map_aff,aff_eq_aff]; simp

private lemma laws_id : s.Laws (.id _) := by
  let i := algebraMap s.B (FractionRing s.B)
  have := s.abDim.proper
  have : s.E.Separated := ⟨_, (inferInstance : AlgebraicGeometry.IsSeparated s.E.scheme.hom)⟩
  have hi := s.E.map_injective_sep (IsFractionRing.injective s.B (FractionRing s.B))
    (show i.comp (.id _) = i from rfl)
  obtain ⟨hm,hd,hr⟩ := laws_field s i
  refine ⟨hi ?_, hi ?_, hi ?_⟩
  · simpa only [map_neg,map_mark,map_M]
  · simpa only [map_neg,map_add,map_mark,map_D]
  · simpa only [map_nsmul,map_zero,map_mark]

private lemma laws (a : s.B →+* R) : s.Laws a := by
  obtain ⟨hm,hd,hr⟩ := laws_id s
  let f := s.E.map a (show a.comp (.id _) = a from rfl)
  refine ⟨?_,?_,?_⟩
  · simpa [f,map_mark,map_M] using congrArg f hm
  · simpa [f,map_mark,map_D] using congrArg f hd
  · simpa [f,map_mark] using congrArg f hr

lemma tors_mark (a : s.B →+* R) : s.r • s.mark a = 0 := (laws s a).2.2

variable {a b : s.B →+* R} (g : s.E.bc a ⟶ s.E.bc b)
  (inj : ∀ {S : Type} [CommRing S] (f : R →+* S), Function.Injective (g.app f))
  (fix : g.app (.id R) (s.mark a) = s.mark b)

include inj fix in
private lemma affine_rigid [IsLocalRing R] :
    a = b ∧ ∀ (x y : R) (h),
      ∃ k, g.app (.id R) (aff (s.W s.T) a x y h) = aff (s.W s.T) b x y k := by
  have fm : g.app (.id R) (s.M a) = s.M b := by
    rw [← (laws s a).1,← (laws s b).1]
    exact (map_neg (g.app _) _).trans (congrArg Neg.neg fix)
  have fd : g.app (.id R) (s.D a) = s.D b := by
    rw [← (laws s a).2.1,← (laws s b).2.1]
    simpa using congrArg (fun x => -(x+x)) fix
  obtain ⟨r,l,t,d,F⟩ := Laurent.affine_formula
    (V := (s.W s.T).map a) (W := (s.W s.T).map b) g inj

  have F' : ∀ x y h, ∃ k, g.app (.id R) (aff (s.W s.T) a x y h) =
      aff (s.W s.T) b (r+d^2*x) (t+l*x+d^3*y) k := F (.id R)
  have eq {x y u v h k}
      (e : g.app (.id R) (aff (s.W s.T) a x y h) = aff (s.W s.T) b u v k) :
      r+d^2*x = u ∧ t+l*x+d^3*y = v :=
    (aff_eq_aff _).mp ((F' x y h).choose_spec.symm.trans e)
  unfold mark at fix
  unfold M at fm
  unfold D at fd
  obtain ⟨rfl,rfl⟩ : r = 0 ∧ t = 0 := by simpa using eq fix
  obtain ⟨u,v⟩ := eq fd
  have w := (eq fm).2
  simp only [zero_add,mul_zero,add_zero] at u v w
  have da := s.isUnit_of_δ _ (s.unit_δ a)
  have db := s.isUnit_of_δ _ (s.unit_δ b)
  obtain rfl : l = 0 := da.mul_left_inj.mp (by simp [v])
  obtain rfl : d = 1 := db.mul_left_inj.mp (by linear_combination w - d*u)
  refine ⟨s.B_ext _ _ (by simpa using u),?_⟩
  simpa using F'

include inj fix in
lemma rigid [IsLocalRing R] : a = b := (s.affine_rigid g inj fix).1

lemma rigid_field {a : s.B →+* k} (g : s.E.bc a ⟶ s.E.bc a)
    (inj : ∀ {S : Type} [CommRing S] (f : k →+* S), Function.Injective (g.app f))
    (fix : g.app (.id k) (s.mark a) = s.mark a)
    (p : s.E.pt a) :
    g.app (.id k) p = p := by
  rcases aff_or_zero _ a p with ⟨_,_,_,rfl⟩|rfl
  · exact ((s.affine_rigid g inj fix).2 ..).choose_spec
  · exact map_zero _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TCard
