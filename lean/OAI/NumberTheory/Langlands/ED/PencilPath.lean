module

public import OAI.NumberTheory.Langlands.ED.Upper.UpperPath
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.ED.Width.WidthCone
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Propagation of monos and epis

In pencil modules, one may propagate epimorphy of a transformation
upwards along positive semidefinite increments by walking along a
path of small twice-square steps. Monomorphy propagates downwards.

This works in the image by any exact functor (e.g., forget bundle
hypothesis, or passage to generic fiber). We use an induced `ShortExactA`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED

universe u

/-- A functor sends short sequences to short exact sequences. -/
def SendsShort {C : Ac} {C' : Ac} [Abel C'] (T : Target C) (F : AF C C') : Prop :=
  ∀ ⦃X Y Z⦄ ⦃i : Mor X Y⦄ ⦃p : Mor Y Z⦄,
    T.short i p → ShortExactA (F.map i) (F.map p)

open scoped Ac

variable [Division] {d : Type} [Fintype d]
variable {D : Set (Width d)}
variable {C : Ac.{u}} {C' : Ac} [Abel C'] {T : Target C} {A B : Diagram d C}
variable {F : AF C C'}
variable [PencilExtension.{u}]

namespace IsPencil

open Division (sqS sqT)

variable {W V : Width d} {x : d → GaussRat}

theorem sq_short (ha : IsPencil T D A) (ht : T.Effective) (hd : Upper D)
    (hf : SendsShort T F) (hw : W ∈ D) (x : d → GaussRat) :
    ShortExactA
      (bip.lift (F.map (A.map (sqS W x))) (F.map (A.map (sqT W x))))
      (bip.desc (-F.map (A.map (sqT (W + twice x) x)))
        (F.map (A.map (sqS (W + twice x) x)))) := by
  have hp : Width.Nonneg (twice x) := (Width.nonneg_sq x).smul (by norm_num)
  apply (hf (ha.pencil_sq ht hw x (hd.add hw hp) (hd.add (hd.add hw hp) hp))).of_iso
    (.refl _) (F.bipIso _ _) (.refl _)
  · simp [F.bipIso_lift]
  · rw [← F.map_neg, ← F.bipIso_desc]; simp

theorem sq_epic (ha : IsPencil T D A) (ht : T.Effective) (hd : Upper D)
    (hf : SendsShort T F) (hw : W - twice x ∈ D) :
    (bip.desc (-F.map (A.map (sqT W x))) (F.map (A.map (sqS W x)))).Epic := by
  have := (ha.sq_short ht hd hf hw x).epic
  rwa [sub_add_cancel] at this

variable {a : ∀ W, Mor (A W) (B W)}

theorem epic_up (hb : IsPencil T D B) (ht : T.Effective) (hd : Upper D)
    (hf : SendsShort T F) (hn : A.Natural B D a)
    (hw : W ∈ D) (hp : Width.Nonneg (V-W)) :
    (F.map (a W)).Epic → (F.map (a V)).Epic := by
  apply hd.path_induction hw hp (fun X => (F.map (a X)).Epic)
  intro X hX y hy hy' h
  have e (f) : F.map (A.map f) ≫ₐ F.map (a (X + twice y)) =
      F.map (a X) ≫ₐ F.map (B.map f) := by rw [← F.map_seq, ← F.map_seq, hn hX hy']
  apply Mor.Epic.of_seq
    (f := bip.desc (-F.map (A.map (sqT X y))) (F.map (A.map (sqS X y))))
  convert (bip.epic_map h h).seq (hb.sq_epic ht hd hf hy) using 1
  apply bip.ext_out <;> simp [e]

theorem monic_down (ha : IsPencil T D A) (ht : T.Effective) (hd : Upper D)
    (hf : SendsShort T F) (hn : A.Natural B D a)
    (hw : W ∈ D) (hp : Width.Nonneg (V-W)) :
    (F.map (a V)).Monic → (F.map (a W)).Monic := by
  apply hd.path_down hw hp (fun X => (F.map (a X)).Monic)
  intro X hX y hy hy' h
  have e (f) : F.map (A.map f) ≫ₐ F.map (a (X + twice y)) =
      F.map (a X) ≫ₐ F.map (B.map f) := by rw [← F.map_seq, ← F.map_seq, hn hX hy']
  apply Mor.Monic.of_seq
    (g := bip.lift (F.map (B.map (sqS X y))) (F.map (B.map (sqT X y))))
  convert (ha.sq_short ht hd hf hX y).monic.seq (bip.monic_map h h) using 1
  apply bip.ext_in <;> simp [e]

end IsPencil

namespace IsPencil

variable {e : Type} [Fintype e] {E : Set (Width e)}
variable {A B : Diagram (d ⊕ e) C} {a : ∀ W, Mor (A W) (B W)}
variable {X : Width (d ⊕ e)}

/-- Epic on split widths implies epic. -/
theorem epic_joint (hb : IsPencil T (joint D E) B) (ht : T.Effective)
    (hd : Upper D) (he : Upper E) (hf : SendsShort T F)
    (hn : A.Natural B (joint D E) a)
    (h : ∀ W ∈ D, ∀ V ∈ E, (F.map (a (W.sum V))).Epic)
    (hx : X ∈ joint D E) :
    (F.map (a X)).Epic := by
  obtain ⟨W,hW,V,hV,h'⟩ := (hd.mem_joint he _).mp hx
  exact hb.epic_up ht (hd.joint he) hf hn (sum_mem_joint hW hV) h' (h W hW V hV)

/-- Monic on split widths implies monic. -/
theorem monic_joint (ha : IsPencil T (joint D E) A) (ht : T.Effective)
    (hd : Upper D) (he : Upper E) (hf : SendsShort T F)
    (hn : A.Natural B (joint D E) a)
    (h : ∀ W ∈ D, ∀ V ∈ E, (F.map (a (W.sum V))).Monic)
    (hx : X ∈ joint D E) :
    (F.map (a X)).Monic := by
  obtain ⟨W,hW,V,hV,h'⟩ := hd.exists_split_larger he X
  exact ha.monic_down ht (hd.joint he) hf hn hx h' (h W hW V hV)

end IsPencil
end OAI.NumberTheory.Langlands.ED
