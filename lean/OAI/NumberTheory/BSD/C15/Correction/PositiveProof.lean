module

public import OAI.NumberTheory.BSD.C15.Correction.Positive
public import OAI.NumberTheory.BSD.C06.Lex.Site
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Grade.API
public import OAI.NumberTheory.BSD.AG.Pos.Diag
import OAI.NumberTheory.BSD.C06.Lex.WidthGrid
import OAI.NumberTheory.BSD.C06.Lex.WidthJoint
import OAI.NumberTheory.BSD.AG.Widths.Induction
import OAI.NumberTheory.BSD.AG.Widths.Sq
import OAI.NumberTheory.BSD.AG.Widths.Scale
import OAI.NumberTheory.BSD.AG.FMat.Order

/-!
# Proof of PSD section comparison

The target increment is split into a chain of small positive rational
multiples of row squares (`induct_nonneg`). Each step has a basepoint-free
pencil. It acts jointly monically and epically, using for epicity that
the step preserves positivity reserve and thus we have exactness starting
even one step back. Compose these families.
-/

namespace OAI.NumberTheory.BSD
open RankCircuits.EC (Geo)
open ShaFiniteness ShaFiniteness.Stage AG
open scoped ComplexOrder

private def HasWit (E : Geo) (J : Scope) (W U X : Width) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (s : ι → MarkVal),
    (∀ i, s i ∈ marks E X) ∧
    ∀ (C : Stage) (F : LexMod (widthChart E J) C),
      JointMono (fun i => F.act U (U+X) (s i)) ∧
      (F.Good W → JointEpi (fun i => F.act U (U+X) (s i)))

private lemma wit_zero [EncodeAPI] [MarkAPI] (E : Geo) (J : Scope) (W U : Width) :
    HasWit E J W U 0 := by
  refine ⟨Unit, inferInstance, inferInstance, fun _ => 1, fun _ => one_mem_sections ..,
    fun C F => ?_⟩
  rw [add_zero]
  simp only [LexMod.act_one]
  exact ⟨.of_injective () (fun _ _ h => h), fun _ => .of_surjective () (fun x => ⟨x, rfl⟩)⟩

variable [EncodeAPI] [MarkAPI] [stage.GradeAPI]

private lemma wit_add {E : Geo} {J : Scope} {W U X Y : Width}
    (gx : GoodWidthIn J X) (gy : GoodWidthIn J Y)
    (hx : HasWit E J W U X) (hy : HasWit E J W (U+X) Y) :
    HasWit E J W U (X+Y) := by
  obtain ⟨ι, _, _, s, hs, h⟩ := hx
  obtain ⟨κ, _, _, t, ht, k⟩ := hy
  refine ⟨ι × κ, inferInstance, inferInstance, fun i => t i.2 * s i.1, ?_, fun C F => ?_⟩
  · rw [add_comm]
    exact fun _ => mul_mem_sections (ht _) (hs _)
  rw [← add_assoc]
  have he : (fun i : ι × κ => F.act U (U+X+Y) (t i.2 * s i.1)) =
      (fun i => (F.act (U+X) (U+X+Y) (t i.2)).comp (F.act U (U+X) (s i.1))) :=
    funext (fun i => F.act_mul_add U gx gy (ht i.2) (hs i.1))
  rw [he]
  -- Infer comp families bottom-up to avoid higher-order unification here.
  constructor
  · have H := (k C F).1.comp (h C F).1
    exact H
  · intro g
    have H := ((k C F).2 g).comp ((h C F).2 g)
    exact H

open FMat
variable [stage.PDDAPI] [LexSiteAPI]

private lemma wit_sq (E : Geo) {J : Scope} {W V : Width} (hJ : AllDiv J)
    (gv : GoodWidthIn J V) {c : Color} {x : MarkRow}
    (gx : GoodRowIn J c x) {a : ℚ} (ha : 0 < a)
    (hp : (V - a • outer x - W).PD J) :
    HasWit E J W V (a • outer x) := by
  have g := gx.outer.qsmul hJ a
  obtain ⟨s, hs, t, ht, hn⟩ := exists_row_pencil E gx.1 ha
  refine ⟨Bool, inferInstance, inferInstance, fun i => cond i s t, ?_, fun C F => ?_⟩
  · rintro (_ | _)
    · exact ht
    · exact hs
  exact ⟨F.jointMono_act_add V g hs ht hn, fun h =>
    F.jointEpi_act_add g hs ht hn (h.of_pd (gv.sub g) hp).isAcyclic⟩

public theorem lexPSD : LexPSD where
  witness E {J} hJ {W U V} _ hu hv hp hle := by
    suffices h : HasWit E J W U (V-U) by
      unfold HasWit at h
      rwa [add_sub_cancel] at h
    apply (hv.sub hu).induct_nonneg (sub_nonneg.mpr hle) hp hJ (wit_zero ..)
    intro X gX hX c x gx a ha hpd _ ih
    apply wit_add gX (gx.outer.qsmul hJ _) ih
    apply wit_sq E hJ (hu.add gX) gx ha
    rw [show U + X - a • outer x - W = U - W - a • outer x + X by abel]
    exact hpd.add_psd gX.2 (FMat.nonneg_iff.mp hX)

end OAI.NumberTheory.BSD
