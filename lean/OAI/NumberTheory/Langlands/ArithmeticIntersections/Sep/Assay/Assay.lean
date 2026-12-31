module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Rat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.Small
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Restricting arrows of the shuffle category to subexponential height
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Assay

open CategoryTheory.Langlands

open scoped Ac
set_option autoImplicit false

variable {F : Type} [Field F] {B : Type} (s : Assay F B)
variable {A D E H : Row s.C}

def Thin (f : Mor A.obj D.obj) : Prop := s.Small f ∧ (¬ A.Same D → f = 0)

theorem thin (h : A.Same D) {f : Mor A.obj D.obj} (hf : s.Small f) : s.Thin f :=
  ⟨hf, fun k => (k h).elim⟩

theorem thin_zero : s.Thin (0 : Mor A.obj D.obj) := ⟨s.small_zero, fun _ => rfl⟩

variable {s} in
theorem Thin.seq {f : Mor A.obj D.obj} {g : Mor D.obj E.obj}
    (hf : s.Thin f) (hg : s.Thin g) : s.Thin (f ≫ₐ g) := by
  refine ⟨hf.1.seq hg.1, fun h => ?_⟩
  by_cases k : A.Same D
  · rw [hg.2 (fun l => h (k.trans l)), Mor.seq_zero]
  · rw [hf.2 k, Mor.zero_seq]

variable {s} in
theorem Thin.tensor {f : Mor A.obj D.obj} {g : Mor E.obj H.obj}
    (hf : s.Thin f) (hg : s.Thin g) :
    s.Thin (A := A * E) (D := D * H) (f ⊗ₐ g) := by
  by_cases k : A.Same D
  · by_cases l : E.Same H
    · exact s.thin (k.mul l) (hf.1.tensor k l hg.1)
    · rw [hg.2 l, tMap_zero]; exact thin_zero _
  · rw [hf.2 k, zero_tMap]; exact thin_zero _

theorem thin_iso (e : A.Iso D) (h : s.SmallIso e.toIsoA) :
    s.Thin e.hom ∧ s.Thin e.inv :=
  ⟨s.thin e.same h.1, s.thin e.same.symm h.2⟩

/-- Restrict arrows; no decoration yet. -/
@[instance_reducible] def fabric : Fabric s.C where
  State _ := Unit
  unit := ()
  mul _ _ := ()
  sum _ _ _ := ()
  permit _ f _ := s.Thin f
  orthog h := h.2
  id _ := s.thin .rfl s.small_aid
  negId _ := s.thin .rfl s.small_aid.neg
  zero _ _ := thin_zero s
  add h k := ⟨h.1.add k.1, fun u => by rw [h.2 u, k.2 u, zero_add]⟩
  seq := Thin.seq
  tensor := Thin.tensor
  inl h _ _ := s.thin h.left s.small_inl
  inr h _ _ := s.thin h.right s.small_inr
  fst h _ _ := s.thin h.left.symm s.small_fst
  snd h _ _ := s.thin h.right.symm s.small_snd
  assoc {A D E} _ _ _ := s.thin_iso (.mulAssoc A D E) (s.small_tAssoc ..)
  braid {A D} _ _ := (s.thin_iso (.mulComm A D) (s.small_tBraid ..)).1
  lUnit {A} _ := s.thin_iso (.oneMul A) (s.small_tLUnit ..)
  rUnit {A} _ := s.thin_iso (.mulOne A) (s.small_tRUnit ..)

@[instance_reducible] def wrap (A : Row s.C) : Row s.fabric.C := s.fabric.pack (A := A) ()

@[simp] theorem drop_wrap (A : Row s.C) : s.fabric.drop (s.wrap A) = A := rfl

section
variable {A D : Row s.fabric.C}

@[simp] theorem wrap_drop (A : Row s.fabric.C) : s.wrap (s.fabric.drop A) = A :=
  s.fabric.pack_state _

theorem small_arrow (f : Mor A.obj D.obj) : s.Small (s.fabric.arrow f) :=
  (s.fabric.permit_arrow f).1

theorem small_dropIso (e : A.Iso D) : s.SmallIso (s.fabric.dropIso e).toIsoA :=
  ⟨s.small_arrow e.hom, s.small_arrow e.inv⟩

def mkSmall (h : A.Same D) (f : Mor (s.fabric.drop A).obj (s.fabric.drop D).obj)
    (hf : s.Small f) : Mor A.obj D.obj :=
  s.fabric.mkArrow f (s.thin (s.fabric.same h) hf)

def mkSmallIso (e : (s.fabric.drop A).Iso (s.fabric.drop D)) (h : s.SmallIso e.toIsoA) :
    A.Iso D :=
  s.fabric.mkIso e (s.thin e.same h.1) (s.thin e.same.symm h.2)

end

instance [NumberField F] : s.fabric.Rational where
  exists_div n hn := by
    classical
    let A : Row s.C := 1
    let M (K) : Matrix (s.I A.obj K) (s.I A.obj K) F :=
      Matrix.of fun _ _ => (n : F)⁻¹
    have h : MatBD .slow M :=
      MatBD.of_finite (Set.finite_singleton (n : F)⁻¹) (fun _ _ _ => rfl)
    refine ⟨_, s.thin (.refl A) (s.small_mark (.refl A) h), s.inj ?_⟩
    change s.ev (n • s.mark (.refl A) M h.fast) = s.ev (aid A.obj)
    funext K
    rw [ev_nsmul, ev_mark, ev_aid]
    let : Unique (s.I A.obj K) := s.oneI K
    ext i j
    obtain rfl := Subsingleton.elim i j
    simp [M, nsmul_eq_mul, Nat.ne_of_gt hn]

end Assay
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
