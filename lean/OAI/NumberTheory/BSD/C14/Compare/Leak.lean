module

public import OAI.NumberTheory.BSD.C14.Dual.PlaceDefs
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Tails in the local calculation

Consider an abstract fork (prefix and suffix projections). We also
consider an arithmetic fork, giving such forks in generic and special
fibers.

We give lemmas used to control leakage in the slot tests:

* Tail specializes exactly when the prefix image specializes exactly.
* On adding another cut which maps to corresponding prefix/suffix
  cuts and samples all pieces with a fixed fraction, the tail of the
  sum lies in the sum of tail and the additional cut (on the suffix).
  Used for two samplers: the first piece of the reduction interval,
  and the marker.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C14.Compare

variable {C : Stage}

/-- Extracting tails. Maps are used in the dual direction. -/
structure Fork (B P S : C.Obj) where
  pre : P ⟶ₒ B
  suf : S ⟶ₒ B

namespace Fork
variable {B P S : C.Obj} (F : Fork B P S)

def Joint : Prop :=
  F.pre.dker ⊓ F.suf.dker = ⊥

def tail (U : B.DCut) : S.DCut :=
  F.suf.dmap (U ⊓ F.pre.dker)

lemma tail_mono : Monotone F.tail :=
  fun _ _ h => Hom.dmap_mono _ (inf_le_inf h le_rfl)

variable {F}

lemma Joint.len_suf {U : B.DCut} (j : F.Joint) (h : U ≤ F.pre.dker) :
    len (F.suf.dmap U) = len U := by
  have h0 : U ⊓ F.suf.dker = ⊥ :=
    le_bot_iff.mp ((inf_le_inf h le_rfl).trans_eq j)
  rw [Hom.len_dmap, gap_eq, h0, DCut.len_bot, sub_zero]

lemma Joint.len_tail (j : F.Joint) (U : B.DCut) :
    len (F.tail U) = len U - len (F.pre.dmap U) := by
  rw [tail, j.len_suf inf_le_right, Hom.len_dmap, gap_eq]
  ring

lemma Joint.tail_sampler [C.Strict] (j : F.Joint)
    {U M : B.DCut} {Mp : P.DCut} {Ms : S.DCut} {θ : ℝ}
    (hp : F.pre.dmap M ≤ Mp) (hs : F.suf.dmap M ≤ Ms)
    (m : len (U ⊓ M) = θ * len U)
    (p : len (F.pre.dmap U ⊓ Mp) = θ * len (F.pre.dmap U))
    (s : len (F.tail U ⊓ Ms) = θ * len (F.tail U)) :
    F.tail (U ⊔ M) ≤ F.tail U ⊔ Ms := by
  have t : F.tail M ≤ Ms :=
    (F.suf.dmap_mono inf_le_left).trans hs

  suffices F.tail U ⊔ F.tail M = F.tail (U ⊔ M) by
    rw [← this]
    exact sup_le_sup le_rfl t
  refine eq_of_len (sup_le (F.tail_mono le_sup_left) (F.tail_mono le_sup_right)) ?_
  have hl := (len_mono (inf_le_inf le_rfl t)).trans_eq s
  have hd := (len_mono (inf_le_inf le_rfl hp)).trans_eq p
  rw [j.len_tail, Hom.dmap_sup]
  cash only [hl, hd, j.len_tail U, j.len_tail M,
    m, len_val U M, len_val (F.tail U) (F.tail M),
    len_val (F.pre.dmap U) (F.pre.dmap M)]

end Fork

variable {A : AC} [A.Tensor] {B P S : A.Bundle}

/-- Arrow on reduction. -/
abbrev tint (v : A.Place) (t : ℝ) (f : P ⟶ᵦ B) :
    v.RL t P ⟶ₒ v.RL t B :=
  (v.redL t).map f.obj

/-- Specialization equality on an image. -/
def Onto (v : A.Place) (t : ℝ) (f : P ⟶ᵦ B) (U : B.DCut) : Prop :=
  (tint v t f).dmap (v.dspec t B U) = v.dspec t P (f.fiber.dmap U)

lemma dmap_le (v : A.Place) (t : ℝ) (f : P ⟶ᵦ B) (U : B.DCut) :
    (tint v t f).dmap (v.dspec t B U) ≤ v.dspec t P (f.fiber.dmap U) :=
  v.dmap_dspec_le t f le_rfl

variable {v : A.Place} {t : ℝ} {f : P ⟶ᵦ B} {U : B.DCut}

lemma Onto.mono (o : Onto v t f U) {U' : B.DCut}
    (h : U ≤ U') (e : f.fiber.dmap U' = f.fiber.dmap U) :
    Onto v t f U' := by
  unfold Onto at *
  refine le_antisymm (dmap_le ..) ?_
  rw [e, ← o]
  exact Hom.dmap_mono _ (v.dspec_mono t B h)

lemma Onto.ker (o : Onto v t f U) :
    v.dspec t B (U ⊓ f.fiber.dker) = v.dspec t B U ⊓ (tint v t f).dker := by
  refine eq_of_len_eq ?_ ?_
  · refine le_inf (v.dspec_mono t B inf_le_left) ((Hom.dmap_eq_bot _ _).mp ?_)
    apply le_bot_iff.mp
    rw [← v.dspec_bot t P]
    exact v.dmap_dspec_le t f ((Hom.dmap_eq_bot _ _).mpr inf_le_right).le
  · unfold Onto at o
    have h := congrArg len o
    rw [Hom.len_dmap, gap_eq, v.len_dspec, v.len_dspec, Hom.len_dmap, gap_eq] at h
    rw [v.len_dspec]
    linarith only [h]

/-- An arithmetic fork. -/
structure ForkPair (B P S : A.Bundle) where
  pre : P ⟶ᵦ B
  suf : S ⟶ᵦ B

namespace ForkPair

variable (F : ForkPair B P S)

abbrev fiber : Fork B.fiber P.fiber S.fiber :=
  ⟨F.pre.fiber, F.suf.fiber⟩

abbrev red (v : A.Place) (t : ℝ) : Fork (v.RL t B) (v.RL t P) (v.RL t S) :=
  ⟨tint v t F.pre, tint v t F.suf⟩

variable {F}

/-- Tails specialize exactly. -/
lemma tail_dspec (j : (F.red v t).Joint) (h : Onto v t F.pre U) :
    (F.red v t).tail (v.dspec t B U) = v.dspec t S (F.fiber.tail U) := by
  change (tint v t F.suf).dmap (_ ⊓ (tint v t F.pre).dker) = _
  rw [← h.ker]
  refine eq_of_len (dmap_le v t F.suf _) ?_
  have l : v.dspec t B (U ⊓ F.pre.fiber.dker) ≤ (F.red v t).pre.dker := by
    rw [h.ker]
    exact inf_le_right
  rw [show tint v t F.suf = (F.red v t).suf from rfl,
      j.len_suf l, v.len_dspec, v.len_dspec]
  exact mul_le_mul_of_nonneg_left (Hom.len_dmap_le ..) (le_max_right ..)

end ForkPair

/-- M samples U with the same fraction generically and on every positive
duration at v. -/
structure Samples (v : A.Place) (θ : ℝ) (B : A.Bundle) (U M : B.DCut) : Prop where
  len_eq : len (U ⊓ M) = θ * len U
  red {t : ℝ} (ht : 0 < t) :
    len (v.dspec t B U ⊓ v.dspec t B M) = θ * len (v.dspec t B U)

namespace Samples
variable {θ : ℝ} {M : B.DCut} (h : Samples v θ B U M)
include h

lemma meet_eq (ht : 0 < t) : v.dspec t B (U ⊓ M) = v.dspec t B U ⊓ v.dspec t B M := by
  refine eq_of_len_eq (le_inf (v.dspec_mono t B inf_le_left) (v.dspec_mono t B inf_le_right)) ?_
  rw [v.len_dspec, h.red ht, v.len_dspec, h.len_eq]
  ring

lemma join_eq (ht : 0 < t) : v.dspec t B (U ⊔ M) = v.dspec t B U ⊔ v.dspec t B M := by
  symm
  refine eq_of_len_eq (sup_le (v.dspec_mono t B le_sup_left) (v.dspec_mono t B le_sup_right)) ?_
  have a := len_val (v.dspec t B U) (v.dspec t B M)
  rw [← h.meet_eq ht, v.len_dspec, v.len_dspec, v.len_dspec] at a
  rw [v.len_dspec]
  cash only [a, len_val U M]

lemma tail (F : ForkPair B P S) (ht : 0 < t)
    {Mp : P.DCut} {Ms : S.DCut} (hp : F.pre.fiber.dmap M ≤ Mp) (hs : F.suf.fiber.dmap M ≤ Ms)
    (p : Samples v θ P (F.pre.fiber.dmap U) Mp) (s : Samples v θ S (F.fiber.tail U) Ms)
    (j : (F.red v t).Joint) (o : Onto v t F.pre U) :
    (F.red v t).tail (v.dspec t B U ⊔ v.dspec t B M) ≤
      (F.red v t).tail (v.dspec t B U) ⊔ v.dspec t S Ms := by
  refine j.tail_sampler (v.dmap_dspec_le t F.pre hp) (v.dmap_dspec_le t F.suf hs) (h.red ht) ?_ ?_
  · unfold Onto at o
    rw [show (F.red v t).pre = tint v t F.pre from rfl, o]
    exact p.red ht
  · rw [ForkPair.tail_dspec j o]
    exact s.red ht

end Samples
end OAI.NumberTheory.BSD.C14.Compare

namespace OAI.NumberTheory.BSD.C14.Compare

variable {A : AC} [A.Tensor] (v : A.Place) {T t : ℝ}

/-- Initial piece through duration T. -/
abbrev init (h : T ≤ t) (B : A.Bundle) : (v.RL t B).DCut :=
  (v.shorterL h B.obj).drange

variable {B P S E : A.Bundle}

lemma dmap_init (h : T ≤ t) (f : P ⟶ᵦ B) :
    (tint v t f).dmap (init v h B) ≤ init v h P := by
  rw [init, ← Hom.dmap_top, ← Hom.comp_dmap, tint, v.shorterL_natural, Hom.comp_dmap]
  exact Hom.dmap_le_drange ..

lemma init_len (h : T ≤ t) (U : (v.RL t B).DCut) :
    len (U ⊓ init v h B) = len ((v.shorterL h B.obj).dcomap U) := by
  rw [inf_comm, init, ← Hom.dmap_dcomap]
  exact Hom.len_dmap_of_injective (Hom.injective_dapply.mpr (v.shorterL_surjective h B.obj)) _

lemma sample_init (hT : 0 < T) (h : T ≤ t) (U : B.DCut) :
    len (v.dspec t B U ⊓ init v h B) = (T / t) * len (v.dspec t B U) := by
  have ht := hT.trans_le h
  rw [init_len, v.dcomap_shorterL_dspec, v.len_dspec, v.len_dspec,
      max_eq_left hT.le, max_eq_left ht.le]
  field_simp

variable {v}

lemma ForkPair.tail_init {F : ForkPair B P S} {H : B.DCut} (hT : 0 < T) (h : T ≤ t)
    (j : (F.red v t).Joint) (o : Onto v t F.pre H) :
    (F.red v t).tail (v.dspec t B H ⊔ init v h B) ≤
      (F.red v t).tail (v.dspec t B H) ⊔ init v h S := by
  refine j.tail_sampler (dmap_init v h F.pre) (dmap_init v h F.suf)
    (sample_init _ hT h _) ?_ ?_
  · unfold Onto at o
    rw [show (F.red v t).pre = tint v t F.pre from rfl, o]
    exact sample_init _ hT h _
  · rw [tail_dspec j o]
    exact sample_init _ hT h _

/-- Relative length available in the initial piece, deducting leakage. -/
lemma credit {L Y D : S.DCut} {Q : (v.RL t S).DCut}
    (hT : 0 < T) (h : T ≤ t)
    (hl : v.dspec t S L ≤ Q)
    (h₁ : Q ≤ v.dspec t S L ⊔ init v h S)
    (hy : Q ≤ v.dspec t S Y)
    (hd : Q ≤ v.dspec t S D) :
    len Q - len (v.dspec t S L) ≤
      T * (len Y - len L) - gap (v.dspec T S Y) (v.dspec T S D) := by
  have hr : len Q - len (v.dspec t S L) =
      len (Q ⊓ init v h S) - len (v.dspec t S L ⊓ init v h S) := by
    have e : v.dspec t S L ⊔ init v h S = Q ⊔ init v h S :=
      le_antisymm (sup_le_sup hl le_rfl) (sup_le h₁ le_sup_right)
    have m := len_val (v.dspec t S L) (init v h S)
    rw [e] at m
    linarith only [m, len_val Q (init v h S)]
  rw [hr, init_len, init_len]
  apply le_trans (sub_le_sub_right (len_mono (Hom.dcomap_mono _ (le_inf hy hd))) _)
  rw [Hom.dcomap_inf, v.dcomap_shorterL_dspec, v.dcomap_shorterL_dspec,
      v.dcomap_shorterL_dspec, gap_eq, v.len_dspec, v.len_dspec, max_eq_left hT.le]
  exact le_of_eq (by ring)

private lemma grow {C : Stage} {X Y : C.Obj} (f : X ⟶ₒ Y)
    (H : X.DCut) (U K W : Y.DCut)
    (h : K ≤ U ⊓ f.dcomap H) :
    len (W ⊓ U) - len (W ⊓ K) ≤
      (len (U ⊓ f.dcomap H) - len K) +
      (len (H ⊔ f.dmap (W ⊓ U)) - len H) := by
  rw [sup_comm H, ← gap_eq_sup, Hom.gap_dmap, gap_eq, inf_assoc]
  have m := len_val (W ⊓ (U ⊓ f.dcomap H)) K
  rw [inf_assoc, inf_eq_right.mpr h] at m
  have b := len_mono (sup_le (inf_le_right (a:=W)) h)
  linarith only [m, b]

private lemma increase {C : Stage} {B P S : C.Obj} {F : Fork B P S} {H Z Z' : B.DCut}
    (j : F.Joint) (hyp : F.pre.dmap Z = F.pre.dmap H)
    (lo : H ≤ Z') (hi : Z' ≤ Z) :
    len Z' - len H = len (F.tail Z') - len (F.tail H) := by
  have e : F.pre.dmap Z' = F.pre.dmap H :=
    le_antisymm ((F.pre.dmap_mono hi).trans_eq hyp) (F.pre.dmap_mono lo)
  rw [j.len_tail, j.len_tail, e]
  ring

/-- Local leakage estimate.

f is the evaluation, U the live cut and K what survives the test
(any subcut suffices). Z is H augmented by f(U) (or an upper bound).
D is target, D' a relaxed control: only need this sampled cut containing
the tail lift and meeting the marker inside D.
-/
lemma leak_bound
    {F : ForkPair B P S} {H Z M : B.DCut} {Mp : P.DCut} {Ms D D' : S.DCut} {θ : ℝ}
    {f : B ⟶ᵦ E} {U K : E.DCut} {W : (v.RL t E).DCut}
    (hT : 0 < T) (h : T ≤ t)
    (joint : (F.red v t).Joint) (onto : Onto v t F.pre H)
    (survive : K ≤ U ⊓ f.fiber.dcomap H)
    (aug : H ⊔ f.fiber.dmap U ≤ Z)
    (pref : F.pre.fiber.dmap Z = F.pre.fiber.dmap H)
    (pmark : F.pre.fiber.dmap M ≤ Mp) (smark : F.suf.fiber.dmap M ≤ Ms)
    (sample : Samples v θ B H M)
    (psample : Samples v θ P (F.pre.fiber.dmap H) Mp)
    (ssample : Samples v θ S (F.fiber.tail H) Ms)
    (dsample : Samples v θ S D' Ms)
    (lower : F.fiber.tail H ≤ D) (upper : F.fiber.tail Z ≤ D')
    (meet : D' ⊓ Ms ≤ D)
    (eval_init : (tint v t f).dmap W ≤ v.dspec t B H ⊔ init v h B)
    (eval_mark : (tint v t f).dmap W ≤ v.dspec t B H ⊔ v.dspec t B M) :
    len (W ⊓ v.dspec t E U) - len (W ⊓ v.dspec t E K) ≤
      (len (v.dspec t E U ⊓ (tint v t f).dcomap (v.dspec t B H)) - len (v.dspec t E K)) +
      (T * (len (F.fiber.tail Z) - len (F.fiber.tail H)) -
        gap (v.dspec T S (F.fiber.tail Z)) (v.dspec T S D)) := by
  have ht := hT.trans_le h
  obtain ⟨k₁,k₂⟩ := le_inf_iff.mp survive
  refine (grow _ _ _ _ _ (le_inf (v.dspec_mono t E k₁)
    (v.le_dcomap_dspec t f k₂))).trans (add_le_add le_rfl ?_)
  obtain ⟨a₁,a₂⟩ := sup_le_iff.mp aug
  let N := v.dspec t B H ⊔ (tint v t f).dmap (W ⊓ v.dspec t E U)
  change len N - _ ≤ _
  have lo : v.dspec t B H ≤ N := le_sup_left
  have hi : N ≤ v.dspec t B Z :=
    sup_le (v.dspec_mono t B a₁)
      ((Hom.dmap_mono _ inf_le_right).trans (v.dmap_dspec_le t f a₂))
  have ph : (F.red v t).pre.dmap (v.dspec t B Z) =
      (F.red v t).pre.dmap (v.dspec t B H) := by
    have l := onto.mono a₁ pref
    unfold Onto at l onto
    rw [show (F.red v t).pre = tint v t F.pre from rfl, l, pref, onto]
  have et := ForkPair.tail_dspec joint onto
  have el := (F.red v t).tail_mono lo
  rw [et] at el
  have eu := (F.red v t).tail_mono hi
  rw [ForkPair.tail_dspec joint (onto.mono a₁ pref)] at eu
  have en (q : (v.RL t B).DCut) (hq : (tint v t f).dmap W ≤ v.dspec t B H ⊔ q) :
      (F.red v t).tail N ≤ (F.red v t).tail (v.dspec t B H ⊔ q) :=
    Fork.tail_mono _ (sup_le le_sup_left ((Hom.dmap_mono _ inf_le_left).trans hq))
  rw [increase joint ph lo hi, et]
  refine credit hT h el ?_ eu ?_
  · rw [← et]
    exact (en _ eval_init).trans (ForkPair.tail_init hT h joint onto)
  · have em := (en _ eval_mark).trans (sample.tail F ht pmark smark psample ssample joint onto)
    rw [et] at em
    have ed := eu.trans (v.dspec_mono t S upper)
    apply (le_inf em ed).trans
    rw [sup_inf_assoc_of_le _ (el.trans ed), inf_comm, ← dsample.meet_eq ht]
    exact sup_le (v.dspec_mono t S lower) (v.dspec_mono t S meet)

end OAI.NumberTheory.BSD.C14.Compare
