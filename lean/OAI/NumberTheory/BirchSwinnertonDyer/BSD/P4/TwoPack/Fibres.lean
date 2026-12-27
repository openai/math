module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.JetLaws
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack.Weave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.JetPack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Complex

/-!
# Arithmetic strands and their jet and Betti threads
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack
open _root_.CategoryTheory CategoryTheory Log Pack

variable (C : Context)

abbrev rack : Rack C C.R.W.AQ :=
  ⟨_,_,_,Pool.armedRational C⟩

abbrev S : Strand (rack C) :=
  ⟨_,_,_,(Pool.alignS C).rational⟩

abbrev D (V : Primary) : Strand (rack C) :=
  ⟨_,_,_,(Pool.alignD C V).rational⟩

abbrev vertical (p : Nat.Primes) : Change (rack C) (C.R.F p) :=
  ⟨_,_,C.R.afHom p,
    fun _ _ h => C.R.le_paletteFPlus_live p _ ((C.R.af_mem_paletteF p _).mpr h),
    Pool.armedFinite C p⟩

abbrev arch : Change (rack C) (End C.R.W.arch) :=
  ⟨_,_,C.R.W.archAQHom,fun _ _ => C.R.mem_aqSupport.mp,Pool.armedReal C⟩

variable {C} (P : Pool C) (V : Primary)

lemma jet (p : Nat.Primes) (x : V.dR p) :
    Thread P ((vertical C p).out (S C)) ((vertical C p).out (D C V))
      (fun i => ((P.trial i).jetD V p).col x) ((P.jetD V p).col x) where
  has := (P.has_jetD V p).col x
  glob := (P.jetD_over V p).col x
  loc i := fun _ _ => (C.R.paletteFPlus p).live.mono (P.root_subset i)
    (((P.trial i).jetD_over V p).col x _ _)

lemma period (x : V.obj.ι → ℂ) :
    Thread P ((arch C).out (S C)) ((arch C).out (D C V))
      (fun i => (P.trial i).cCol V x) (P.cCol V x) where
  has := P.has_cCol V x
  glob := P.cCol_over V x
  loc i := fun _ _ => C.R.paletteReal.live.mono (P.root_subset i)
    ((P.trial i).cCol_over V x (.inl rfl) _ _)

lemma simple : Knot.Simple ((S C).X P) :=
  Knot.simple_unit.push _

lemma full {R : Type*} [Ring R] (z : Duo C) (g : Change (rack C) R) :
    mkron ((g.out (S C)).X z.P).proj ((g.out (S C)).X z.Q).proj = 1 := by
  have h (P) : Knot.Simple ((g.out (S C)).X P) := (simple P).push _
  ext i j
  have e : i = j := by cases i; cases j; rfl
  rw [mkron_apply, (h _).one, (h _).one, mul_one, e, Matrix.one_apply_eq]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack
