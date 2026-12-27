module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Tape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Dock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Sand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound.Drum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpenPortLit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound.Scale

/-!
# Realization of integral streams and matrices

For any arithmetic depth sequence (`RCat ... .L`) we realize
a `Reel`. Slots are lattice realizations of raw objects. Its
archimedean realization is exactly the static complexification
of the `OpenPort.lit` image. Its reduction is exactly the
`Sound.tape` of the sequence pushed along finite evaluation.

For any arrow *simultaneously* in the arithmetic and literal
depth categories we realize a `Roll`. Its archimedean realization
is again given by visibility and its reduction is exactly
`Sound.drum` on the literal arrow, pushed along finite evaluation.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSDSpec.Ports
open BSD Depth P3 P4

namespace BSD.P4.Spec

/-! ### Laws of tapes -/

namespace TapeInternal

open SharedCat DSeq Sound

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]
  {X Y : DSeq C}

public lemma write (k : ℤ) {U} (x : ∀ i, U ⟶ X.obj i)
    (hx : ∀ i, X.d i < k → x i = 0) :
    ∃ y, ∀ i, y ≫ outPin X i = x i := by
  refine ⟨combLift X k x ≫ combι X k, fun i => ?_⟩
  rw [Category.assoc, combι_pin]
  rcases le_or_gt k (X.d i) with h|h
  · exact combLift_tooth X x i h
  · rw [tooth_zero X h, comp_zero, hx _ h]

public lemma above_out (k : ℤ) (i : X.ι) :
    above X k ≫ outPin X i = if k ≤ X.d i then outPin X i else 0 := by
  split
  · exact above_pin_ge X ‹_›
  · exact above_pin_lt X (not_le.mp ‹_›)

open scoped ERankMetric

variable [SubobjectComplete C] [LengthInf C] [LengthInf.Continuous C] [AB5OfSize.{0,0} C]

public lemma row (f : X ⟶ Y) (k : ℤ) {U} (x : U ⟶ tape X) (j)
    (hx : ∀ i, X.d i < k → x ≫ outPin X i = 0) :
    ∃ s : Finset X.ι,
      (∀ i ∉ s, x ≫ outPin X i ≫ f j i = 0) ∧
        x ≫ drum f ≫ outPin Y j =
          ∑ i ∈ s, x ≫ outPin X i ≫ f j i := by
  let v : core U ⟶ X :=
    X.col (fun i => x ≫ outPin X i)
      ⟨k, fun i h => le_of_not_gt fun h' => h (hx i h')⟩
  have hv : beat v = x := pin_ext _ fun i => beat_pin v i
  obtain ⟨s, hz⟩ := v.literal.vanish f.literal j ()
  simp only [← Category.assoc]
  refine ⟨s, hz, ?_⟩
  conv_lhs => rw [← hv, beat_drum, beat_pin]
  exact (v.hasSum f j ()).unique (hasSum_sum_of_ne_finset_zero hz)

end TapeInternal

@[expose] public section
open TapeInternal SharedCat
open scoped ERankMetric

variable (C : Context)

abbrev Pool := RCat C.R.W.tameA .L

/-- Static archimedean realization functor. -/
abbrev archScope : Pool C ⥤ (dock C).Obj :=
  OpenPort.lit C.R.W ⋙ PropCat.complexify _ ⋙ EntCat.static _

abbrev tapeEval (p : Nat.Primes) (n : ℕ) :=
  C.R.eval.obj (CoeffMod.cyc (p.val ^ n))

abbrev tapeSeq (X : Pool C) (p n) :=
  X.seq.map (tapeEval C p n).obj

/-- Integral stream of a raw sequence. -/
def rawReel (X : Pool C) : Reel (chamber C) (dock C) where
  room := (archScope C).obj X
  slot i := sand C (X.seq.obj i)
  fits _ := rfl
  tape p n := Sound.tape (tapeSeq C X p n)
  read p n i := Sound.outPin (tapeSeq C X p n) i
  separates p n _ _ _ := Sound.pin_ext (tapeSeq C X p n)
  writes p n := write (X := tapeSeq C X p n)
  above p n := Sound.above (tapeSeq C X p n)
  above_read p n := above_out (X := tapeSeq C X p n)
  exhaust p n _ _ _ := Sound.above_ext (tapeSeq C X p n)
  reduce p _ _ h := Sound.scale (S := X.seq.toShape) (fun i => (sand C (X.seq.obj i)).cut p h)
  reduce_read _ _ _ _ := Sound.scale_pin _

lemma rawReel_nice (X : Pool C) : (rawReel C X).Nice (sandstone C) := by
  refine ⟨sand_layered C X.seq.obj X.seq.d ?_, sand_gentle C X.seq.obj X.seq.d ?_⟩ <;>
    simpa only [abs_zero,zero_add] using! X.rseq.obj.comp (fun i => ⟨(), i⟩)

variable {X Y : Pool C}

/-- Literal matrix, starting with simultaneous arrows g and f
in the literal and tame categories respectively. -/
def rawRoll (g : X.seq ⟶ Y.seq) (f : X ⟶ Y) (h : f.mat = g.mat) :
    Roll (rawReel C X) (rawReel C Y) where
  entry j i := dust C (g j i)
  lower k := by
    obtain ⟨l,hg⟩ := (g.map (Vol.Ban.evalRaw C.R.W.actArchA)).literal.fwd k
    exact ⟨l, fun _ _ => hg.eq_zero⟩
  higher l := by
    obtain ⟨k,hg⟩ := (g.map (Vol.Ban.evalRaw C.R.W.actArchA)).literal.bwd l
    exact ⟨k, fun _ _ => hg.eq_zero⟩
  map p n := Sound.drum (g.map (tapeEval C p n))
  literal p n := row (g.map (tapeEval C p n))
  arch := (archScope C).map f
  arch_entry j i := by
    have H : f.mat j i = g j i := by rw [h]
    rw [← H]
    change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    rfl
  arch_const _ _ _ := rfl

end
end BSD.P4.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
