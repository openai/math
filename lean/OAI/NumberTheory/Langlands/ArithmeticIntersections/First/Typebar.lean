module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Disk.DiskTest
public import OAI.NumberTheory.Langlands.FirstInk
import OAI.NumberTheory.Langlands.Digit.LocBasic

/-!
# Typebars on tape sheets

General shearing over AinfOrder from additive literal operations
on integral sheets. These are used to treat all of: change of width
at exponent zero; radices; medium matrices; vertical flags;
extension-of-field comparison.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands

open _root_.NumberField OrdFrame Digit Filter

variable {o : OrdFrame} {m l : Axes o} {F K : GField} {p : Nat.Primes}

abbrev blot (p : Nat.Primes) (F : GField) (m : Axes o) (n : ℕ) :=
  m.ι n → AinfOrder p F

def blotCoe (n : ℕ) (x : sheet F m n) : blot p F m n :=
  algebraMap (𝓞 F) _ ∘ x

/-- A statement of extension of scalars. -/
structure Typebar (p : Nat.Primes) (f : Op F m K l) where
  map (i : ℕ) : blot p F m i →ₗ[AinfC p] blot p K l i
  coe (i) (x) : map i (blotCoe i x) = blotCoe i (f i x)

def Divides (U V : Width o) : Prop := ∀ n, (U.L n : ℕ) ∣ (V.L n : ℕ)

lemma Divides.refl (U : Width o) : Divides U U := fun _ => dvd_refl _

namespace Typebar

variable {U V : Width o}

section push

variable (f : Op F m K l) (hd : Divides V U) (i : ℕ)

private lemma div_zero {x : sheet F m i} :
    printSheet U i x = 0 ↔ ∃ y, x = (U.L i : ℕ) • y := by
  constructor
  · intro hx
    choose y hy using fun j => (OKMod.mk_eq_zero ..).mp
      (show OKMod.mk _ _ (x j) = 0 from congrFun hx j)
    exact ⟨y, funext fun j => by rw [hy j, Pi.smul_apply,nsmul_eq_mul]⟩
  · rintro ⟨y,rfl⟩
    ext j
    refine (OKMod.mk_eq_zero ..).mpr ⟨y j, ?_⟩
    rw [Pi.smul_apply, nsmul_eq_mul]

include hd

lemma act_print (x : sheet F m i) :
    operate U V f i (printSheet U i x) = printSheet V i (f i x) := by
  obtain ⟨y,hy⟩ := (div_zero (U:=U) i (x := writeSheet i (printSheet U i x) - x)).mp
    (by rw [map_sub, print_write, sub_self])
  obtain ⟨k,hk⟩ := hd i
  rw [operate, ← sub_eq_zero, ← map_sub, ← map_sub, hy, map_nsmul, div_zero]
  exact ⟨k • f i y, by rw [hk,mul_smul]⟩

def act : vec F m U i →+ vec K l V i :=
  AddMonoidHom.mk' (operate U V f i) (by
    intro x y
    rw [← print_write i x, ← print_write i y, ← map_add, act_print f hd,
      act_print f hd, act_print f hd, map_add,map_add])

lemma reps :
    (vecLab F m U).lab.Reps (vecLab K l V).lab (step U V f).toMap
      (fun i => act f hd i) :=
  fun _ => rfl

end push

variable {f : Op F m K l}
  (r : Typebar p f) (hd : Divides V U)

lemma act_write (i : ℕ) (x : blot p F m i) :
    DA.loc p (act f hd i) (write p F _ (U.L i) x) =
      write p K _ (V.L i) (r.map i x) := by
  induction x using orderPage_induction with
  | coe x =>
    rw [write, DA.loc, LinearMap.comp_apply, locMap_inc, page_coe, DA.map_ι]
    change inc p _ (DA.ι p (operate U V f i (printSheet U i x))) =
      write p K _ _ (r.map i (blotCoe i x))
    rw [act_print f hd, r.coe, write, LinearMap.comp_apply, blotCoe,page_coe]
    rfl
  | smul a x hx => rw [map_smul,map_smul,hx,map_smul,map_smul]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]

variable [Fire] {L : Disk o p} {a b : ℝ}
  {I : ℕ → ℝ → Ideal (AinfOrder p F)}
  {J : ℕ → ℝ → Ideal (AinfOrder p K)}
  {x : Sb (L.seg a b (tape F m U))}
  {y : Sb (L.seg a b (tape K l V))}

include hd

/-- Literal inclusion implies transport between ink tags. -/
lemma sends
    (hx : L.Tag (vecRep F m U) x (readInk m U I))
    (hy : L.Tag (vecRep K l V) y (readInk l V J))
    (h : ∀ᶠ i in o.U.f, ∀ u ∈ slit p, ∀ z : blot p F m i,
      (∀ j, z j ∈ I i u) → ∀ k, r.map i z k ∈ J i u) :
    ((L.seg a b).map (arrow U V f)).push y ≤ x := by
  refine Disk.Tag.test _ _ (reps f hd) hx hy ?_
  filter_upwards [h] with i hi u hu
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  change DA.loc _ _ (write _ _ _ _ z) ∈ ink _ _ _ _ _
  rw [r.act_write]
  exact write_mem _ _ _ (hi u hu _ ((mem_plate ..).mp hz))

/-- Including a vertical factor range bounds the kernel by any tag of
the corresponding sum shell. -/
lemma ker_le
    (hw : U.Pure p) (hab : a ≤ b)
    (hy : L.Tag (vecRep K l V) y (readInk l V J))
    {y' J'} (hy' : L.Tag (vecRep K l V) y' (readInk l V J'))
    (h : ∀ᶠ i in o.U.f, ∀ u ∈ slit p, ∀ z : blot p K l i,
      (∀ k, z k ∈ J' i u) → ∃ x : blot p F m i, ∀ k, z k - r.map i x k ∈ J i u) :
    y ⊓ ((L.seg a b).map (arrow U V f)).ker ≤ y' := by
  refine ((Disk.Tag.ker _ _ (reps f hd) hy (hw.vec F m) hab).le_iff hy').mpr ?_
  apply ord_gap_zero
  filter_upwards [h] with i hi u hu
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨x,hx⟩ := hi u hu z ((mem_plate ..).mp hz)
  refine Submodule.mem_sup.mpr
    ⟨_,write_mem _ _ (z - r.map i x) hx,
      _,⟨write _ _ _ _ x, ⟨_,rfl⟩, r.act_write hd i x⟩,?_⟩
  rw [map_sub,sub_add_cancel]
  rfl

end Typebar

lemma Disk.tag_empty [Fire] (L : Disk o p) {a b : ℝ} {U : o.Width}
    (h : L.Valid) (hw : U.Pure p) :
    L.Tag (vecRep F m U) (a:=a) (b:=b) ⊥ (readInk m U fun _ _ => ⊤) := by
  have e : readInk m U (fun _ _ => ⊤) = (o.digit p (vecRep F m U)).std :=
    funext fun _ => funext fun _ => ink_top ..
  rw [e]
  exact L.tag_bot _ h (hw.vec F m)

def key (p : Nat.Primes) (F : GField) (m : o.Axes) :
    Typebar (F:=F) (K:=F) (m:=m) (l:=m) p (fun _ => .id _) where
  map _ := .id
  coe _ _ := rfl

def weightBar (p : Nat.Primes) (F : GField) (m : o.Axes) (c : ℕ → ℕ) :
    Typebar (F:=F) (K:=F) (m:=m) (l:=m) p (scaleOp c) where
  map i := (c i) • LinearMap.id
  coe i x := by
    ext j
    rw [LinearMap.smul_apply, scaleOp_apply, Pi.smul_apply]
    simp [blotCoe]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
