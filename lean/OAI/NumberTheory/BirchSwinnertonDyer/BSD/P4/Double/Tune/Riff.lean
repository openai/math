module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune.Tone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Response.Chord
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.MacroAPI

/-!
# Tone-compatible arrows across the chord
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat
open Real Common LegTwist

variable {p : Nat.Primes}

section
variable {I : Type}

namespace Note
variable {x y : Note I} {k : WKey I}

lemma Grants.rev {d : STw p I} (h : x.Grants y k d) :
    x.Grants y k.rev d := by
  obtain ⟨_,⟨s,a,b⟩,c⟩ := h
  exact ⟨_,⟨s.rev,a,b⟩,fun _ hg => c _ (by simpa using hg)⟩


variable (k)

lemma Plays.cutoff (i : I) {a b : ℝ} (h : a ≤ b) :
    Plays (majors i a) (majors i b) k (0 : STw p I) (WOp.cutoff plus i a b) := by
  have hp := (WOp.fair_cutoff (a := plus) i h).paid (p := p)
  refine ⟨⟨hp.single.any _,hp.avail,hp.fee⟩,fun _ _ u v => ?_⟩
  change _ * (WOp.cutoff plus i a b).mat p _ u v = _
  rw [WOp.mat_cutoff]
  exact mul_one _

lemma Grants.lower (i : I) {a b : ℝ} (h : a ≤ b) :
    (majors i b).Grants (majors i a) k (oneLeg i (Leg.band a b) : STw p I) := by
  obtain ⟨g,s,inv,_⟩ := (WOp.sharp_cutoff (p := p) i h).rebate
  refine ⟨_,⟨s.single.any _,s.avail,s.fee⟩,fun l _ u v => ?_⟩
  have e := inv l trivial
  rw [WOp.mat_cutoff,Matrix.mul_one] at e
  rw [e]
  exact mul_one _


lemma Grants.tran {i j : I} (ij : i ≠ j)
    {a b : ℝ} {e : Cut Seam}
    (h : Forward e.val b a) (pay : Pays .tate e.val true 0)
    (green : ∀ z, 0 < e.val z → gaussChar z.g = 1) :
    (majors j a).Grants (majors i b) (.edge i j e) (0 : STw p I) := by
  refine ⟨_,⟨?_,WOp.tran_avail ij h pay,?_⟩,fun g hg u v => ?_⟩
  · simp [WOp.Single]
  · simp
  obtain ⟨t,ht⟩ := WKey.labels_edge .. |>.mp hg
  have l := WAtom.bettiOut_tran i j 0 .tate b a e true 0 p (g i) (g j) 0
  rw [ite_eq_left (green _ ht),Matrix.castInt_one,Matrix.one_mul] at l
  have l := congrArg (fun M => M () ()) l
  rw [Matrix.mul_apply,Fintype.sum_unique] at l
  exact l


end Note

/-- Thickness and time after scaling. -/
structure Narrow (c : ℝ) (e : Cut Seam) : Prop where
  height (z) : e.val z ≤ exp c * 0.01
  time (z) : 0 < e.val z → |z.t| ≤ 0.01
  green (z) : 0 < e.val z → gaussChar z.g = 1

namespace Narrow

variable {c : ℝ} {e : Cut Seam} (h : Narrow c e)
include h

lemma span : HasSpan e.val (1/2) := by
  intro t u ht hu
  linarith [(abs_le.mp (h.time t ht)).2,(abs_le.mp (h.time u hu)).1]

lemma compact : e.val.Compact :=
  h.span.compact e.property

lemma pay : Pays .tate e.val true 0 := by
  refine ⟨1/2,_,le_rfl,.zero,by norm_num,?_,h.span,h.height,
    .inl (fun t u ht hu => (h.green _ ht).trans (h.green _ hu).symm),
    fun p => .inl ⟨Coeff.GoodAt.tate _, h.span.singleWinding ?_⟩⟩
  · positivity
  refine le_trans ?_ (Real.log_le_log (by norm_num) (show (2:ℝ) ≤ (p : ℕ) by
    exact_mod_cast p.prop.two_le))
  linarith [Real.one_sub_inv_le_log_of_pos (show 0 < (2:ℝ) by norm_num)]


open Note

lemma riff {i j : I} (ij : i ≠ j) {a b : ℝ}
    (hb : exp c * 0.01 ≤ exp b) (ab : exp a ≤ exp b * 0.99) :
    (majors j a).Grants (majors i b) (.edge i j e) (0 : STw p I) := by
  refine .tran ij (fun z hz => ⟨(h.height z).trans hb,?_⟩) h.pay h.green
  rw [← exp_le_exp,exp_add]
  refine ab.trans (mul_le_mul_of_nonneg_left (le_trans ?_ (add_one_le_exp _)) (exp_pos _).le)
  linarith [(abs_le.mp (h.time z hz)).1]

end Narrow

def chordI (p : Nat.Primes) (i : I) (c : ℝ) : Cut (STw p I) :=
  legCut i ⟨legI c,legI_nonneg c⟩

def chordJ (p : Nat.Primes) (i : I) (c : ℝ) : Cut (STw p I) :=
  legCut i ⟨legJ c,legJ_nonneg c⟩

end

open Response Note

abbrev bell (c : ℝ) : Note Ax := majors y (cb c)
abbrev chime (c : ℝ) : Note Ax := 1 * majors x c
abbrev drum (c : ℝ) : Note Ax := majors y (cd c)
abbrev echo (c : ℝ) : Note Ax := 1 * majors x (ce c)
abbrev mix (c : ℝ) : Note Ax := bell c * drum c * minors x c

namespace Riff
variable (s : Chord) (c : ℝ)

def seam : Cut Seam := ⟨exp c • s.E,smul_nonneg (exp_pos _).le s.nonneg⟩

def key : WKey Ax := .edge x y (seam s c)


lemma narrow : Narrow c (seam s c) where
  height z := mul_le_mul_of_nonneg_left (s.thick z) (exp_pos _).le
  time z hz := s.time z (right_ne_zero_of_mul hz.ne')
  green z hz := s.green z (right_ne_zero_of_mul hz.ne')

lemma narrow' : Narrow c (revCut (seam s c)) := by
  have eq : (revCut (seam s c)).val = exp c • rev s.E := by simp [seam]
  constructor <;> intro z <;> rw [eq]
  · exact mul_le_mul_of_nonneg_left (s.thick' _) (exp_pos _).le
  · exact fun hz => s.rev_time z (right_ne_zero_of_mul hz.ne')
  · intro hz
    have H : rev s.E z ≠ 0 := right_ne_zero_of_mul hz.ne'
    simpa using s.green z⁻¹ (right_ne_zero_of_mul H)

lemma wf : (key s c).WFAt p :=
  (WKey.wfAt_edge ..).mpr ⟨x_ne_y,(narrow s c).compact⟩

lemma rev {x y : Note Ax} {d : STw p Ax} (h : x.Grants y (key s c).rev d) :
    x.Grants y (key s c) d := by simpa using h.rev

lemma a_b : (majors x (ca c)).Grants (bell c) (key s c) (0 : STw p Ax) := by
  refine rev s c ((narrow' s c).riff y_ne_x ?_ ?_) <;>
    simp <;> linarith [exp_pos c]


lemma b_c : (bell c).Grants (majors x c) (key s c) (0 : STw p Ax) := by
  refine (narrow s c).riff x_ne_y ?_ ?_
  · linarith [exp_pos c]
  · rw [exp_cb]; linarith [exp_pos c]

lemma c_d : (majors x c).Grants (drum c) (key s c) (0 : STw p Ax) := by
  refine rev s c ((narrow' s c).riff y_ne_x ?_ ?_) <;>
    simp <;> linarith [exp_pos c]

lemma d_e : (drum c).Grants (majors x (ce c)) (key s c) (0 : STw p Ax) := by
  refine (narrow s c).riff x_ne_y ?_ ?_ <;>
    simp <;> linarith [exp_pos c]

lemma c_b : (majors x c).Grants (bell c) (key s c) (chordI p x c).val :=
  (Grants.lower _ _ (ca_lt c).le).post (a_b ..)

lemma e_c : (majors x (ce c)).Grants (majors x c) (key s c) (chordJ p x c).val :=
  Grants.lower _ _ (lt_ce c).le


lemma BC : (bell c).Grants (chime c) (key s c) (0 : STw p Ax) :=
  (b_c ..).post (.weave (WW.Weave.lUnit _).symm)

lemma CD : (chime c).Grants (drum c) (key s c) (0 : STw p Ax) :=
  (c_d ..).pre (.weave (WW.Weave.lUnit _))

lemma DE : (drum c).Grants (echo c) (key s c) (0 : STw p Ax) :=
  (d_e ..).post (.weave (WW.Weave.lUnit _).symm)

lemma CE : (chime c).Grants (echo c) (key s c) (0 : STw p Ax) :=
  (CD ..).post (DE ..)

lemma CB : (chime c).Grants (bell c) (key s c) (chordI p x c).val :=
  (c_b ..).pre (.weave (WW.Weave.lUnit _))

lemma EC : (echo c).Grants (chime c) (key s c) (chordJ p x c).val :=
  (e_c ..).left 1

lemma DC : (drum c).Grants (chime c) (key s c) (chordJ p x c).val :=
  (EC ..).pre (DE ..)

lemma ED : (echo c).Grants (drum c) (key s c) (chordJ p x c).val :=
  (EC ..).post (CD ..)

lemma BM : (bell c).Grants (mix c) (key s c) (0 : STw p Ax) :=
  (c_d ..).augment _

lemma MD : (mix c).Grants (drum c) (key s c) (0 : STw p Ax) :=
  (b_c ..).drop' _

lemma MB : (mix c).Grants (bell c) (key s c) (chordJ p x c).val :=
  ((e_c ..).pre (d_e ..)).drop _

lemma DM : (drum c).Grants (mix c) (key s c) (chordI p x c).val :=
  (c_b ..).augment' _

end Riff
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune
