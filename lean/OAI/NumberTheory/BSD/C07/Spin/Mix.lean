module

public import OAI.NumberTheory.BSD.C07.Spin.Hear
public import OAI.NumberTheory.BSD.C12.Test.API
public import OAI.NumberTheory.BSD.C12.Test.Short
import OAI.NumberTheory.BSD.C12.Test.SumBase
import OAI.NumberTheory.BSD.C06.Lex.Scalars

/-!
# Mixed measurement

`mix` on a valid Duet can be measured using any LexMod realizing
its actions on the grid. Also its compatibility with pushforwards
and its additivity.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function
open scoped Quaternion
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin
open C07

variable {C D : Stage} [C.Tensor] [D.Tensor] {E : Geo}
variable {X Y Z : ℚ → ℚ → C.Obj} {u : Duet X} {v : Duet Y} {w : Duet Z}
variable {p r : Set ℚ}

def mix (P : Probes E C) (K : C.KLin Kalg) (p r : Set ℚ) (u : Duet X) : ℍ :=
  (P.H (u.build E K.toScalars x z p r) 0).entry x z

variable {P : Probes E C} {Q : Probes E D} {K : C.KLin Kalg} {L : D.KLin Kalg}
variable [VoiceBuildAPI]

theorem regular_build (hu : u.Valid E K.toScalars x z p r) :
    (u.build E K.toScalars x z p r).Regular K :=
  ⟨hu.build_linear ne_xz, (hu.build_good ne_xz hu.pne.choose_spec hu.qne.choose_spec).hasGood⟩

variable [Probes.API] [C.TensorFlat] [C.TensorVol]

/-- Read off `mix` using any realizing module. -/
theorem mix_of_hear (hP : P.Good K) (hu : u.Valid E K.toScalars x z p r)
    {M : LexMod (widthChart E {x,z}) C} (h : Hear E p r (M.duet x z) u) :
    mix P K p r u = (P.H M 0).entry x z := by
  obtain ⟨i⟩ := ((Hear.of_valid hu).trans h.symm).iso (hu.detector ne_xz)
  rw [mix, hP.api.H_iso i (regular_build hu)]

theorem Hear.mix_eq [MarkAPI] (h : Hear E p r u v)
    (hP : P.Good K) (hu : u.Valid E K.toScalars x z p r) :
    mix P K p r u = mix P K p r v := by
  have hv := h.elim fun _ hf => hu.of_intertwines hf.1 hf.2
  exact (mix_of_hear hP hv ((Hear.of_valid hu).trans h)).symm

theorem mix_add [Probes.ShortAPI] (hP : P.Good K)
    (hu : u.Valid E K.toScalars x z p r)
    (hv : v.Valid E K.toScalars x z p r)
    (hw : w.Valid E K.toScalars x z p r)
    {f g} (hf : u.Intertwines w E x z p r f) (hg : v.Intertwines w E x z p r g)
    (split : ∀ d ∈ p, ∀ e ∈ r,
      Injective (f d e) ∧ Injective (g d e) ∧
      Disjoint (f d e).range (g d e).range ∧
      (f d e).range ⊔ (g d e).range = ⊤) :
    mix P K p r w = mix P K p r u + mix P K p r v := by
  obtain ⟨d,hd⟩ := hu.pne
  obtain ⟨e,he⟩ := hu.qne
  rw [mix_of_hear hP hw ((Hear.of_valid hu).prod (Hear.of_valid hv) hf hg split),
    hP.H_prod ⟨(hu.build_linear ne_xz).prod (hv.build_linear ne_xz),
      ((hu.build_good ne_xz hd he).prod (hv.build_good ne_xz hd he)).hasGood⟩]
  simp only [Pi.add_apply, QPair.entry, QPair.add_apply, mix]

variable [D.TensorFlat] [D.TensorVol]
variable {f g : AddFun C D} [f.LExact] [f.RExact] [g.LExact]

omit [VoiceBuildAPI] in
theorem scored_push (hP : P.Good K) (hQ : Q.Good L)
    {M : LexMod (widthChart E {x,z}) C} (hM : M.Regular K)
    (pair : f.Pairing f g) (lin : f.Linear K.toScalars L.toScalars)
    (vol : ∀ X, (f.obj X).vol = X.vol)
    (l : P.Link g Q) :
    (Q.H (M.push f) 0).entry x z = (P.H M 0).entry x z := by
  rw [hP.api.H_pairing hQ hM ⟨hM.1.push lin, hM.2.push f⟩
    pair l (M.rootLink f) (c := 1) (fun X => (vol X).trans (one_mul _).symm), one_smul]

theorem mix_push (hP : P.Good K) (hQ : Q.Good L)
    (hu : u.Valid E K.toScalars x z p r)
    (pair : f.Pairing f g) (lin : f.Linear K.toScalars L.toScalars)
    (vol : ∀ X, (f.obj X).vol = X.vol)
    (l : P.Link g Q) :
    mix Q L p r (u.push f) = mix P K p r u :=
  (mix_of_hear hQ (hu.push lin) (M := (u.build E K.toScalars x z p r).push f)
     ((Hear.of_valid hu).push f)).trans
    (scored_push hP hQ (regular_build hu) pair lin vol l)

end OAI.NumberTheory.BSD.Spin
