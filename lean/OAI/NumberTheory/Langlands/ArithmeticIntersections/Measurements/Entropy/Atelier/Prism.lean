module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Atelier.Audience
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Atelier.Issue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Mesa
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Glass.Faces
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ProfileTools

/-!
# A test theatre on each audience

Use the Audience Witt algebra itself.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Atelier

open Kaleid Kaleid.Air Film Plan Filter
open Real (log exp)
set_option autoImplicit false

variable {lens : Unit} [Observer lens]

open Desk Thin
open scoped RealInnerProductSpace ENNReal Topology

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L]


open Zoom

variable {s : Raster V L} (G : Audience s)

abbrev Witt := DigitRing G.p (G.test.A 0)

section
open Glass

def part : Cup (Witt G) ℤ →+ Witt G := Cup.part frame ()

lemma part_inj : Function.Injective (part G) :=
  fun _ _ e => Cup.ext frame (fun _ => e)

lemma part_sap (x) : part G (sap ℤ x) = x := by
  have e := Cup.part_pair frame x 1 ()
  rw [map_one,mul_one,show frame.coord 1 () = 1 from rfl,one_smul] at e
  exact e

lemma cuts_part (a d z) :
    (G.test.digitCuts 0 a).proj d (part G z) =
      part G ((cuts G.test 0 a frame).proj d z) :=
  (Glass.cuts_part ..).symm

lemma margin_part (a v b z) :
    Margin (G.test.digitCuts 0 a) v b (part G z) ↔
      Margin (cuts G.test 0 a frame) v b z := by
  simp only [Margin,CellCuts.On,cuts_part,(part_inj G).eq_iff]

lemma tight [DigitLaws] (a) : Tight (G.test.digitCuts 0 a) := by
  intro v b x
  rw [← part_sap G x,margin_part]
  intro h d _ k
  rw [cuts_part,h.tight (Glass.tight ..) d k,map_zero]

end


def value (y : L → ℤ) : Witt G :=
  G.test.evalDigit 0 (Set.rangeFactorization y) (fun i => i.val)

variable {G} [ProfileAPI] [DigitLaws]
variable {B : Type} {z : L → B}

omit [DigitLaws] in
lemma value_eq (h : G.Home (info z)) (x : B → ℤ) :
    value G (x ∘ z) =
      G.test.evalDigit 0 (Set.rangeFactorization z) (fun i => x i.val) := by
  let f (i : Set.range z) : Set.range (x ∘ z) :=
    ⟨x i.val, by obtain ⟨_,l,rfl⟩ := i; exact ⟨l,rfl⟩⟩
  exact G.test.evalDigit_comp h.range.held f (fun i => i.val)

def dab (h : G.Home (info z)) : (B → ℤ) →+* Witt G where
  toFun x := value G (x ∘ z)
  map_zero' := by rw [value_eq h]; simp; exact map_zero _
  map_one' := by
    rw [value_eq h]; simp [G.test.evalDigit_const h.range.held]
  map_add' := fun _ _ => by
    rw [value_eq h,value_eq h,value_eq h,← map_add]
    congr 1; ext; simp
  map_mul' := fun _ _ => by
    rw [value_eq h,value_eq h,value_eq h,← G.test.evalDigit_mul h.range.held]
    congr 1; ext; simp


lemma value_margin (h : G.Home (info z)) (a v x) :
    Margin (G.test.digitCuts 0 a) v 0 (value G (x ∘ z)) ↔
      G.Face a v (info (x ∘ z)) := by
  have eq : value G (x ∘ z) = part G
      (Glass.paint G.test 0 (Set.rangeFactorization z) (fun i => x i.val)) := by
    erw [value_eq h,part,Glass.paint_part]; rfl
  rw [eq,margin_part,Glass.paint_margin]
  constructor
  · intro b r hr
    rw [← atZero]
    refine Audience.recover (fun k =>
      G.copy_mod h.range.held one_ne_zero (zero_lt_one' ℝ) (y := fun i => x i.val)
      (fun q _ => ?_))
    by_cases p : 0 < ⟪v,q⟫
    · exact (b q p () k).ge.trans' le_top
    rw [real_inner_smul_left,ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hr (not_lt.mp p))]
    exact bot_le
  · intro b q p i k
    refine ENNReal.eq_top_of_forall_nnreal_le fun d => ?_
    have t := Audience.record_depth (a := a) (v := ((d:ℝ)/⟪v,q⟫) • v)
      (y := x ∘ Subtype.val) h.range
      (by rw [atZero]; exact b _ (by positivity)) (fun i => i) k q
    rw [real_inner_smul_left,div_mul_cancel₀ _ p.ne',ENNReal.ofReal_coe_nnreal] at t
    exact t


omit [DigitLaws] in
lemma value_depth (h : G.Home (info z)) {a v} {x : B → ℤ}
    (hx : G.Sees ((a : Apt V.N).site v) (info (x ∘ z))) (k q) :
    ENNReal.ofReal ⟪v,q⟫ ≤ G.test.digitProfile a k (dab h x) q := by
  change _ ≤ G.test.digitProfile _ _ (value _ _) _
  rw [value_eq h,← G.test.profile_digit]
  apply Audience.record_depth (y := x ∘ Subtype.val) h.range _ (fun i => i)
  rw [atZero]
  exact hx

omit [DigitLaws] in
lemma deep (h : G.Home (info z)) {a u} {x : B → ℤ}
    (hx : G.Face a u (info (x ∘ z))) (k) {q} (hq : 0 < ⟪u,q⟫) (d : ℝ) :
    ENNReal.ofReal d ≤ G.test.digitProfile a k (dab h x) q := by
  refine le_trans ?_ (value_depth h (hx (max d 0 / ⟪u,q⟫) (by positivity)) k q)
  rw [real_inner_smul_left,div_mul_cancel₀ _ hq.ne']
  exact ENNReal.ofReal_le_ofReal (le_max_left ..)

lemma bisect (h : G.Home (info z)) {x y : B → ℤ} {a : Apt V.N} {u v : Plane} (hu : u ≠ 0)
    (hx : G.Sees (a.site v) (info (x ∘ z)))
    (l : G.Face a u (info (y ∘ z)))
    (r : G.Face a (-u) (info ((x-y) ∘ z))) :
    G.Sees (a.site v) (info (y ∘ z)) := by

  have copies (k : ℕ) :
      Bits G.holds (a.site v) (fun i => (y (z i) : ZMod (G.p.val^k))) := by
    rw [← atZero]
    refine G.copy_mod h.range.held hu (zero_lt_one' ℝ) (y := fun i => y i.val)
      (fun q hq => ?_)
    rw [G.test.profile_digit, ← value_eq h]
    change _ ≤ G.test.digitProfile _ _ (dab h y) _
    rcases lt_abs.mp hq.1 with p|p
    · exact deep h l _ (zero_lt_one.trans p) _
    have a' := deep h r k (q := q) (by rw [inner_neg_left]; exact zero_lt_one.trans p) ⟪v,q⟫
    have b := (G.test.cutData 0 a).digitProfile_sub k (dab h x) (dab h (x-y)) q
    rw [← map_sub, sub_sub_cancel] at b
    exact (le_min (value_depth h hx ..) a').trans b
  exact Audience.recover copies


structure Angle (V : Venue) where
  o : Pole
  M : ℝ
  big : 1 ≤ M
  c : V.N
  ac : V.ap.neg ≠ c
  bc : V.ap.pos ≠ c

structure Micro where
  ul : Ultrafilter ℕ
  free : (ul : Filter ℕ) ≤ atTop

namespace Angle

variable (A : Angle V)
def ap : Chart → Apt V.N
  | .ab => V.ap
  | .ac => ⟨_,_,A.ac⟩
  | .bc => ⟨_,_,A.bc⟩

def axis := A.o.axis
def horiz : Plane := ⟨A.M⁻¹,0⟩
def slant (a : ℝ) := A.horiz - a • A.o.axis

omit [DigitLaws] [ProfileAPI] in
lemma mpos : 0 < A.M := zero_lt_one.trans_le A.big

omit [DigitLaws] [ProfileAPI] in
@[simp] lemma slant_re (a) : (A.slant a).re = A.M⁻¹ := by simp [slant,horiz]
omit [DigitLaws] [ProfileAPI] in
@[simp] lemma slant_im (a) : (A.slant a).im = -(a*A.o.sign) := by simp [slant,horiz]

variable (G)
def tube (m : Micro) : Tube where
  R := Witt G
  cuts i := G.test.digitCuts 0 (A.ap i)
  v := A.o.axis
  h := A.horiz
  apart a e := (inv_pos.mpr A.mpos).ne' (by rw [← A.slant_re a,slant,e]; rfl)

  tight i := tight ..
  shared i c := by
    ext
    apply G.test.digitProj_half_eq c.ne <;> simp [Apt.site]
  ul := m.ul
  free := m.free

def img (m : Micro) (x : L → ℤ) : Air (A.tube G m) := const _ (value G x)


variable {G}

/-- A facing-back signal. -/
def Root {s : Raster V L} (G : Audience s) (x : Code L) :=
  G.Face V.ap (-A.o.axis) x

def dir (r : ℝ) (b : Bool) := -sg b • A.slant r

def Bound {s : Raster V L} (G : Audience s) (i a b) :=
  G.Face (A.ap i) (A.dir a b)

variable (m : Micro) (back : A.Root G (info z))
include back

lemma rises (x) : Rises _ (A.img G m (x ∘ z)) :=
  Under.const'.mpr ((value_margin back.home ..).mpr (back.mono (info_map_le ..)))

lemma palm (x i a b) :
    Palm _ i a b (A.img G m (x ∘ z)) ↔ A.Bound G i a b (info (x ∘ z)) :=
  ((and_iff_right (A.rises m back x)).trans Under.const').trans (value_margin back.home ..)


lemma hand {μ : ℝ} (pos : 0 < μ) (x) : Hand μ _ (A.img G m (x ∘ z)) where
  switch := by
    rintro (_|_)
    · rw [High,A.palm m back,A.palm m back]
      refine forall₂_congr fun t ht => ?_
      rcases ht.eq_or_lt with e|ht
      · simp [← e]
      simp [Apt.site,Apt.star,dir,sg,mul_pos ht (inv_pos.mpr A.mpos),aisle,ap]
    · exact Iff.rfl
  low := by
    intro b
    rw [A.palm m back,A.palm m back]
    cases b
    · intro h t ht
      simpa [Apt.site,Apt.star,dir,sg,(mul_nonneg ht (inv_pos.mpr A.mpos).le).not_gt,aisle,ap]
        using h t ht
    · simp only [Bound,aisle,dir,sg,ap,neg_neg,one_smul]
      intro h
      have k : G.Face V.ap (A.slant (-(μ/2))) (info (x ∘ z)) := by
        intro t ht
        convert! h t ht using 1
        rcases ht.eq_or_lt with e|ht
        · simp [← e]
        have p := mul_pos ht (inv_pos.mpr A.mpos)
        simp [Apt.site,Apt.star,p,p.not_gt]
      rw [show A.slant (μ/2) = A.slant (-(μ/2)) + μ • (-A.o.axis) by
        simp only [slant,neg_smul,smul_neg]
        module]
      exact k.plus ((back.mono (info_map_le ..)).mul pos.le)


omit back

def atCopy {s : Raster V L} (G : Audience s) (z : L → B) (d : ℝ) : Subring (B → ℤ) where
  carrier := {x | G.Sees (0,d) (info (x ∘ z))}
  zero_mem' := (G.sees_bot _).mono (info_const _).le
  one_mem' := (G.sees_bot _).mono (info_const _).le
  add_mem' hx hy := (Audience.Sees.sup hx hy).mono
    ((info_le_sup ..).mpr fun _ _ e f => congrArg₂ (·+·) e f)
  mul_mem' hx hy := (Audience.Sees.sup hx hy).mono
    ((info_le_sup ..).mpr fun _ _ e f => congrArg₂ (·*·) e f)
  neg_mem' {x} hx := Audience.Sees.mono hx (info_map_le (x ∘ z) (-·))

def theatre {X : Type} {z : L → Domain X} (back : A.Root G (info z))
    (j : Job keying) (d : ℝ) : Theatre j X where
  tube := A.tube G m
  ev := (const _).comp (dab back.home)
  rises x := A.rises m back x
  hand x := A.hand m back j.pos x
  quiet := atCopy G z d
  bisect {x y i a b} h l r := by
    have e : (A.ap i).site ⟨0,d⟩ = (0,d) := by simp [Apt.site]
    change G.Sees (0,d) _ at h ⊢
    rw [← e] at h ⊢
    refine Atelier.bisect back.home ?_ h ((A.palm m back ..).mp l) ?_
    · exact smul_ne_zero (by cases b <;> simp [sg]) ((A.tube G m).apart a)
    · have k := (A.palm m back (x-y) ..).mp r
      simpa [Bound,dir] using k


omit [ProfileAPI] [DigitLaws] in
lemma side_vec (c : Cut) :
    (c.edge A.M).vec A.o = A.M • A.dir c.r (keep c) := by
  rcases c with ⟨_,_|_,_⟩ <;> apply Complex.ext <;>
    simp [Cut.edge,dir,keep,sg,mul_assoc,A.mpos.ne']

end Angle

end Atelier

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
