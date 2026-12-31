module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireLiftAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lift
public import OAI.NumberTheory.Langlands.WireRealization
import OAI.NumberTheory.Langlands.PairDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Lifting priced wire embeddings
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac NNReal

variable {R S : Arith}

private theorem Bundle.tiltSup_isoAux {A B : R.B} (e : IsoA A B)
    (J : List (ℝ≥0 × Sb (R.gen A))) (t : ℝ) :
    tiltSup B (J.map fun p => (p.1, (R.gen.iso e).hom.push p.2)) t =
      tiltSup A J t := by
  let g := R.gen.iso e
  have r (U) : R.rank (g.hom.push U).obj = R.rank U.obj :=
    (len R.G).sb_push_monic g.hom_monic U
  have d (U) : Bundle.d B (g.hom.push U) = Bundle.d A U := by
    erw [← Bundle.d_form, ← Bundle.d_form]
    change (R.genForm B).d _ = _
    rw [← R.reframe_gen_iso e, Form.d_reframe_push]
    rfl
  have surj : Function.Surjective g.hom.push := fun _ => ⟨_, g.hom_epic.push_pull _⟩
  unfold tiltSup
  erw [← surj.iSup_comp]
  apply iSup_congr
  intro U
  erw [d, r, List.map_map]
  congr 4
  apply List.map_congr_left
  intro p _
  dsimp only [Function.comp_apply]
  erw [← g.hom_monic.push_inf, r]

variable {C : Ac.{0}} [Tensor C] {F : TFun C R.B} {G : TFun C S.B}
  {e : (R.wireOver F).Emb (S.wireOver G)}

namespace WireLift

variable (s : WireLift e)

theorem tilt_outer {X : C} (J : List (ℝ≥0 × Sb (R.gen (F X)))) (t : ℝ) :
    Bundle.tiltSup (G X) (J.map fun p => (p.1, e (X := X) p.2)) t =
    Bundle.tiltSup (s.m.bundle (F X)) (J.map fun p => (p.1, s.m.g.sub p.2)) t := by
  erw [← Bundle.tiltSup_isoAux (s.cmp.app X), List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  exact Prod.ext rfl (s.app_eq p.2)

theorem tilt_iso {A : R.B} {X : C} (i : IsoA A (F X)) (J : List (ℝ≥0 × Sb (R.gen A))) (t : ℝ) :
    Bundle.tiltSup (G X)
        ((J.map fun p => (p.1, (R.gen.iso i).hom.push p.2)).map
          fun p => (p.1, e (X := X) p.2)) t =
    Bundle.tiltSup (s.m.bundle A) (J.map fun p => (p.1, s.m.g.sub p.2)) t := by
  erw [s.tilt_outer, ← Bundle.tiltSup_isoAux (s.m.bundleT.iso i), List.map_map,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  dsimp only [Function.comp_apply]
  erw [s.m.bundleT_gen_iso, s.m.g.sub_push_of_monic (R.gen.iso i).hom_monic]
  rfl

end WireLift

theorem wireLiftAPI_of [LiftAPI] [HasWireExtensions.{0}]
    (interval : ∀ {R : Arith} {X : R.G} (L : Form X), L.Interval L) :
    WireLiftAPI where
  lift {C} _ {R S} _ F G e hF hd := by
    obtain ⟨g,i,scale,hi⟩ := HasWireExtensions.exists_wire_extension
      (F := F.seq R.genT) (G := G.seq S.genT) hF.seq_gen e
    let P := pairAlong F.toAF G.toAF g.toAF i.toAI
    have spans : P.Spans := by
      intro X L
      exact ⟨X, L, pairAlong_dom_all _ _ _ _ hF L, interval L⟩
    have deg : P.SameDegree := by
      refine pairAlong_sameDegree _ _ _ _ fun X U hu => ?_
      erw [hi]; exact hd U hu
    obtain ⟨m,hm⟩ := LiftAPI.map g P scale.exact scale.len_eq
      (pairAlong_additive ..) deg spans (pairAlong_monoidal ..)
    obtain ⟨j,hj⟩ := m.toTOver.liftTI F G g i hm
    refine ⟨⟨m.map, j, fun {X} p => ?_⟩⟩
    erw [hj]
    exact (hi p).symm
  strong_iff s hF := by
    constructor
    · intro h X J t
      erw [s.tilt_outer]
      exact h _ _ _
    · intro h A J t
      obtain ⟨X,⟨i⟩⟩ := hF A
      erw [← s.tilt_iso i.symm, h]
      exact Bundle.tiltSup_isoAux _ _ _
  zero_iff {C} _ {R S} {F G} _ s hF := by
    constructor
    · intro h X t
      exact (s.tilt_outer [] t).trans (h (F X) t)
    · intro h A t
      obtain ⟨X,⟨i⟩⟩ := hF A
      exact (s.tilt_iso i.symm [] t).symm.trans ((h X t).trans
        (Bundle.tiltSup_isoAux i.symm [] t))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
