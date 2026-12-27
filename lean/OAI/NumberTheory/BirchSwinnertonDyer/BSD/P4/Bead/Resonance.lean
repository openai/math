module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BetaPage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Shoal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.Op
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.MacroAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual

/-!
# Betti expansion for a word, at fixed duration

As for a positive primary. Keep duration fixed to have
integral, uniformly tame Betti rows and columns at once.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Bead.Day
open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Scroll

variable (C : Context) (j : ℕ) (w : Wrd Unit)

abbrev chime := Gate.arch () (run C j).t

abbrev out (a) := (WAtom.bettiOut w () ((run C j).t.atIndex a)).op
abbrev enter (a) := (WAtom.bettiIn w () ((run C j).t.atIndex a)).op

abbrev Rings {x y : Wrd Unit} (f : (hub C).α → WOp x y) :=
  (hub C).station.Works (chime C j) 0 f

lemma rings_scalar (x y : Wrd Unit) (hx : x.length = 0) (hy : y.length = 0) (F) :
    Rings C j (fun _ => (WAtom.coeff x y F).op) :=
  haveI := (hub C).basic
  haveI := (hub C).standard
  (Station.Basic.uniform (S := (hub C).station) ((master C).valid x) ((master C).valid y)
    (fun _ => F) (fun _ => .scalar hx hy F) (by
      obtain ⟨K,hK⟩ := Finite.exists_le (fun ij : y.ι × x.ι => |F ij.1 ij.2|)
      exact ⟨K, fun _ k l => hK (k,l)⟩)).of_glob (Gate.wf_arch ..)

lemma rings_betti : Rings C j (out C j w) ∧ Rings C j (enter C j w) := by
  have := (hub C).standard
  have := (hub C).ports
  induction w using Wrd.ind with
  | base s =>
    have h := (hub C).station.id (Gate.wf_arch () (run C j).t) ((master C).valid (.base s))
    refine ⟨h.replace ?_ (fun _ => WOp.bettiOut_avail (fun _ _ => rfl) _) ?_ ?_,
      h.replace ?_ (fun _ => WOp.bettiIn_avail (fun _ _ => rfl) _) ?_ ?_⟩
    all_goals simp [out, enter]
  | ins a i c =>
    cases i
    have v := (master C).valid (.ins a () c)
    exact ⟨Station.Ports.bettiOut _ _ _ _ v (fun _ => .const _ ((j : ℝ)/Real.exp c)),
      Station.Ports.bettiIn _ _ _ _ v (fun _ => .const _ ((j : ℝ)/Real.exp c))⟩
  | mul x y hx hy =>
    let b : Wrd Unit := WW.base x.ι * WW.base y.ι
    let c : Wrd Unit := WW.base (x*y).ι
    have k := hx.1.tensor hy.1
    have l := hx.2.tensor hy.2
    rw [add_zero] at k l
    refine ⟨(k.comp0 (rings_scalar C j b c rfl rfl 1)).replace ?_
      (fun _ => WOp.bettiOut_avail (fun _ _ => rfl) _) ?_ ?_,
      ((rings_scalar C j c b rfl rfl 1).comp0 l).replace ?_
        (fun _ => WOp.bettiIn_avail (fun _ _ => rfl) _) ?_ ?_⟩
    all_goals simp [out, enter, chime]

abbrev noteOp (i) (a) := WOp.readRow w i ((run C j).t.atIndex a)
abbrev insertOp (i) (a) := WOp.readCol w i ((run C j).t.atIndex a)

lemma note_rings (i : w.ι) : Rings C j (noteOp C j w i) :=
  (rings_betti C j w).1.comp0 (rings_scalar C j _ _ rfl rfl _)

lemma insert_rings (i : w.ι) : Rings C j (insertOp C j w i) :=
  (rings_scalar C j _ _ rfl rfl _).comp0 (rings_betti C j w).2

abbrev note (i : w.ι) : ((run C j).paneTray w).slot ⟶ ((run C j).paneTray 1).slot :=
  (hub C).station.eval0 _ (noteOp C j w i)

abbrev chordIn (i : w.ι) : ((run C j).paneTray 1).slot ⟶ ((run C j).paneTray w).slot :=
  (hub C).station.eval0 _ (insertOp C j w i)

section
variable (k : (hub C).Probe)

abbrev tone (i : w.ι) : (run C j).pad k w ⟶ (run C j).pad k 1 :=
  ((note_rings C j w i).has.listened k).nat
abbrev undertone (i : w.ι) : (run C j).pad k 1 ⟶ (run C j).pad k w :=
  ((insert_rings C j w i).has.listened k).nat

lemma tone_notates (i : w.ι) :
    k.sense.Notates ((run C j).palette k).Fits (tone C j w k i)
      ((noteOp C j w i k.i).testMat k.p k.n) :=
  ((note_rings C j w i).has.listenedShows k
    (((note_rings C j w i).single _).fits (WZone.fits_zone _))).notates

lemma undertone_notates (i : w.ι) :
    k.sense.Notates ((run C j).palette k).Fits (undertone C j w k i)
      ((insertOp C j w i k.i).testMat k.p k.n) :=
  ((insert_rings C j w i).has.listenedShows k
    (((insert_rings C j w i).single _).fits (WZone.fits_zone _))).notates

lemma tone_split :
    ∑ i, (tone C j w k i ≫ undertone C j w k i) = 𝟙 _ := by
  refine ((run C j).palette_accurate k).equal (Sense.notates_sum (fun i =>
    (tone_notates C j w k i).comp (undertone_notates C j w k i))) Sense.notates_id (fun g _ => ?_)
  rw [Finset.sum_apply]
  simp_rw [← WOp.testMat_comp, WOp.testMat, WOp.mat_comp]
  ext a b
  simp only [Matrix.sum_apply, Matrix.map_apply, ← map_sum]
  rw [← Matrix.sum_apply]
  erw [WOp.mat_col_row]
  simp [Matrix.one_apply]
end

lemma note_split :
    ∑ i, (note C j w i ≫ chordIn C j w i) = 𝟙 _ := by
  let s := ((run C j).paneSolid w).scan
  refine s.ext_natRel s (fun k => 𝟙 ((run C j).pad k w)) (fun k => ?_) (fun _ => Txn.self_natRel _)
  rw [← tone_split C j w k]
  exact Txn.total_natRel fun i =>
    ((note_rings C j w i).has.listenedRel k).horiz ((insert_rings C j w i).has.listenedRel k)

end BSD.P4.Bead.Day

namespace BSD.P4.Bead
open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Scroll Day

/-- Choice of gauges for word sections. -/
def songBook (C : Context) (s : Spec) (w : Wrd Unit) : Book C s w :=
  Classical.choice (exists_book ..)

variable {C : Context} {P : Width}

section
variable (s : Spec) (w : Wrd Unit) (hp : eaves C s w ≤ P)

abbrev sung (j i) :=
  (Γmap (((run C j).paneTray w).π ≫ note C j w i)).app ((master C).twist P)

def sings (j : ℕ) (i : w.ι) :
    (songBook C s w).vp P ⟶ (run C j).paneVP (P infinity) :=
  ((songBook C s w).rep hp).send ((run C j).paneRep rfl) (sung w j i)

lemma rel_sings (j : ℕ) (i : w.ι) :
    ((songBook C s w).rep hp).Rel ((run C j).paneRep rfl) (sung w j i) (sings s w hp j i) :=
  RepBy.rel_send ..

/-- Integral splitting for expansion at one duration, uniform in axis. -/
structure Echo (hp : eaves C s w ≤ P) where
  j : ℕ
  back : w.ι → ((run C j).paneVP (P infinity) ⟶ (songBook C s w).vp P)
  split : ∑ i, (sings s w hp j i ≫ back i) = 𝟙 _

lemma echo_exists : Nonempty (Echo s w hp) := by
  obtain ⟨j,hj⟩ := ((master C).days_injective (hub_bounded C) w P).exists
  let n := run C j
  let d := (master C).twist P
  let r := (songBook C s w).rep hp
  have m : IsSplitMono ((Γmap (n.paneTray w).π).app d) :=
    @IsPMat.splitMono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (n.paneSolid w).scan.pm
      _ _ _ r.represented ((Γmap (n.paneTray w).π).app d) hj
  have h : ∃ b : w.ι → ((run C j).paneVP (P infinity) ⟶ (songBook C s w).vp P),
       ∑ i, (sings s w hp j i ≫ b i) = 𝟙 _ := by
    refine r.split_rows (n.paneRep rfl) m
      (fun i => (Γmap (note C j w i)).app d)
      (fun i => (Γmap (chordIn C j w i)).app d) ?_ (fun i => ?_)
    · have e := congrArg (fun f => (Γmap f).app d) (note_split C j w)
      rw [Γmap_app_sum, Γmap_id] at e
      simp only [Γmap_comp, NatTrans.comp_app] at e
      exact e
    · have e := rel_sings s w hp j i
      rw [sung, Γmap_comp, NatTrans.comp_app] at e
      exact e
  obtain ⟨b,hb⟩ := h
  exact ⟨j,b,hb⟩

def echo : Echo s w hp := Classical.choice (echo_exists s w hp)

end

variable (B : Bead C) (w : Wrd Unit)

abbrev score := songBook C B.toSpec w

abbrev verse (P) := B.page (B.score w) P

/-- Expand on a fixed-duration arch pane. -/
abbrev sing (hp : B.top w ≤ P) (j) (i : w.ι) :
    B.verse w P ⟶ B.paneObj (P infinity) j :=
  (sings B.toSpec w hp j i).raw B.x

abbrev hearBack (hp : B.top w ≤ P) := echo B.toSpec w hp

abbrev again (hp : B.top w ≤ P) (i) := ((B.hearBack w hp).back i).raw B.x

lemma again_split (hp : B.top w ≤ P) :
    ∑ i, (B.sing w hp (B.hearBack w hp).j i ≫ B.again w hp i) = 𝟙 _ := by
  have t := congrArg (VP.eval B.x).map (B.hearBack w hp).split
  rw [CategoryTheory.Functor.map_sum, CategoryTheory.Functor.map_id] at t
  simp_rw [CategoryTheory.Functor.map_comp] at t
  exact t

lemma sing_ext (hp : B.top w ≤ P) {Z} {a b : Z ⟶ B.verse w P}
    (eq : ∀ j i, a ≫ B.sing w hp j i = b ≫ B.sing w hp j i) :
    a = b := by
  rw [← Category.comp_id a, ← Category.comp_id b, ← B.again_split w hp,
    Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Category.assoc, eq, Category.assoc]

variable (V : Primary) (c : ℝ)

lemma sing_primary (hp : B.top (plus V c) ≤ P) (j) (i : V.obj.ι) :
    B.sing (plus V c) hp j i =
      flash V c i (B.score (plus V c)) B.x P (P infinity) j := by
  let n := run C j
  have e := n.rel_sweep V c i (B.score (plus V c)) hp rfl
  rewrite [pageRep_master] at e
  have t := (rel_sings _ _ hp j i).unique e
  rw [sing, t]
  exact n.sweep_raw V c i _ hp rfl B.x

end BSD.P4.Bead

end OAI.NumberTheory.BirchSwinnertonDyer
