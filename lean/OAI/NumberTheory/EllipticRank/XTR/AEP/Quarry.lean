module
public import OAI.NumberTheory.EllipticRank.XTR.AEP.Chord

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp.Quartz
open NSA Growth ScaleSeq Igneous Leaf Radio XTR.AEP
open scoped Rack
set_option synthInstance.maxSize 4096

variable {A : Arena topS} {V : A.Obj} {E : EC.Env}

variable {I B C : Obj.{0}} [HFinite I]
variable {X : Source E ⟶ᵢ I ⟶ᵢ B} {Y : Source E ⟶ᵢ C}
variable (h : Horn E V)

private lemma wide_pred (i : Broad I) (n : (hcard I : ℝˢ) ≤ Q 1160000) (s : IPred I) :
    Broad s := by
  apply broad_info (by brief)
  rw [info_array]
  have : info (fixed Prop) = hlog 2 := by standardize; simp
  have : 0 ≤ (hcard I : ℝˢ) := by standardize; positivity
  trop [hlog_two]

/-- Temperature sheet in a frame jointly matching X-coordinates and Y. -/
lemma wick (n : (hcard I : ℝˢ) ≤ Q 1160000) (i : Broad I)
    (f : hIndep X Y) (m : hMutual X)
    (x : WideArrow X) (y : WideArrow Y) (b : Broad B) :
    Nonempty (Wick (fruit h) X Y) := by
  obtain ⟨p,a,k⟩ := together n i b x y m f
  let g := isnd (isnd p)
  refine ⟨{
    run := fun v => note h g (dial p v)
    legal_run := by legal
    small := n
    i := i
    key := b
    x := x
    y := y
    ind := f
    pair := fun u v =>
      (note_pair h g (k.bounded u) (k.bounded v)).trans (k.dot_eq n u v)
    tail := fun u v => note_tail h g (k.bounded u) (k.bounded v)
    bulb := ?_
    ortho := ?_
  }⟩
  · intro s
    have := wide_pred i n s
    rw [k.light]
    exact (frame_note h (k.plays_face s) (by brief) (by brief)).1.symm
  · intro s D Z w z
    have := wide_pred i n s
    have e : note h g (shade (ifst (isnd p))) = (fruit h).neg Y :=
      (frame_note h k.plays_y y (by brief)).2.symm
    rw [k.dark, chord h (k.apart s), e]
    refine le_trans ?_ (((fruit h).neg Y).pair_superadd _ _)
    rw [((fruit h).neg Y).pair_comm,(nested h w z y).2,zero_add]
    apply sun_pair_nonneg h (d:=mold Z) (by brief) (by brief)

end OAI.NumberTheory.RankCircuits.Ramp.Quartz

namespace OAI.NumberTheory.RankCircuits.Ramp
open Quartz Igneous

/-- Entropy geometry from bit geometry. -/
theorem Horn.gold {A : Arena topS} {V : A.Obj} {E : EC.Env}
    (h : Horn E V) : ∃ g, Golden h g :=
  ⟨fruit h, {
    flash := fun _ => flashed h
    smoke := fun _ => smoked h
    blank := blanked h
    transport := transported h
    nested := nested h
    indep := fun f x y => (duet h f x y).1
    opposite := opposite h
    wick := fun n i _ _ f m x y b => wick h n i f m x y b
  }⟩

end OAI.NumberTheory.RankCircuits.Ramp
