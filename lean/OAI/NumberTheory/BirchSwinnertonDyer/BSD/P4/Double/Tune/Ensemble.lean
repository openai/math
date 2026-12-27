module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune.Riff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune.Mute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SensorFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Leg
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.LegBezout

/-!
# The sensor chase on the chord slot
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat

open Response Note QSlot
open scoped Cut

variable {R : Realization} [R.World] {p : Nat.Primes}

section
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable (w : Wrd I) (i : I) (c : ℝ)


private lemma coprime (n : ℕ) :
    IsCoprime (Leg.xiA p n (legJ c)) (Leg.xiA p n (legI c)) := by
  have l := ca_lt c
  have r := lt_ce c
  refine Leg.xiA_coprime (a := ca c) (D := ce c - ca c) ?_ ?_ ?_ ?_ n
  · intro t h
    rw [legJ,Leg.band_apply]
    simp at h
    split_ifs <;> grind
  · intro t h
    rw [legI,Leg.band_apply]
    simp at h
    split_ifs <;> grind
  · intro t
    rw [legI,legJ,Leg.band_apply,Leg.band_apply]
    split_ifs <;> grind
  · exact (ce_sub_ca_lt c).le.trans (Real.log_le_log (by norm_num)
      (by exact_mod_cast p.prop.two_le))

private lemma clear (ps : List (Cut (STw p I)))
    (h : LegTwist.Forest true (fun q => q.val.Capped) (chordI p i c :: ps)) :
    Clean (S.slot w ps) (chordI p i c) (chordJ p i c) where
  reg := (S.regular_forest w h).head
  clear t := by
    have : IsIso (increase (S.slot w (chordI p i c :: ps)) (chordJ p i c)) :=
      S.isIso_leg w i _ _ (killed _ List.mem_cons_self) (coprime ..)
    exact inferInstanceAs (IsIso ((increase (S.slot w (chordI p i c :: ps))
      (chordJ p i c)).app t))


lemma clean_nil : Clean (S.slot w []) (chordI p i c) (chordJ p i c) :=
  clear S w i c [] ⟨[i], 0, .cons (.mark (.leg _ rfl)) (by simp) .nil⟩

end

open Riff

/-- Sensor with the edge key. -/
structure Ensemble (R : Realization) [R.World] (p : Nat.Primes) where
  S : Sense R p Ax
  s : Chord
  c : ℝ
  ps : List (Cut (STw p Ax))
  panel : ps = (key s c).scuts p


namespace Ensemble
variable (e : Ensemble R p)

lemma covers : (key e.s e.c).Covers e.S e.ps := ⟨wf .., by simp [e.panel]⟩

abbrev song (u : Note Ax) := Γ (e.S.slot u.word e.ps)
abbrev mute (u : Note Ax) {t : STw p Ax} {Z} (f : Z ⟶ (e.song u).obj t) :=
  Quiet (e.song u) (chordI p x e.c) f

lemma clean (u : Note Ax) :
    Clean (e.S.slot u.word e.ps) (chordI p x e.c) (chordJ p x e.c) := by
  apply clear
  rw [e.panel,← WKey.scuts_rev]
  refine ⟨[x,y],fun z => if z = x then 0 else 1, .cons (.mark (.leg _ rfl))
    (by simp) (.cons (.edge x (by simp) (.seam _ ?_)) (by simp) .nil)⟩
  exact ⟨_,fun z h => le_of_abs_le ((narrow' e.s e.c).time z
    (lt_of_le_of_ne ((revCut (seam e.s e.c)).property z) (Ne.symm h)))⟩


variable {u v w : Note Ax} (t : STw p Ax)

abbrev line (a : u.Grants v (key e.s e.c) (0 : STw p Ax)) :
    (e.song u).obj t ⟶ (e.song v).obj t :=
  a.arrow e.covers (add_zero t).le

abbrev slide (a : u.Grants v (key e.s e.c) (chordI p x e.c).val) :=
  a.arrow e.covers (t := t) le_rfl

lemma via (a : u.Grants v (key e.s e.c) (0 : STw p Ax))
    (b : v.Grants u (key e.s e.c) (chordI p x e.c).val)
    {Z} (f : Z ⟶ (e.song v).obj t) :
    (∃ g, g ≫ e.line t a = f) ↔ e.mute u (f ≫ e.slide t b) :=
  Quiet.via_shift ((a.inverted e.covers b (by simpa using (chordI p x e.c).2)).map _)
    (e.clean v).reg.sections

lemma reflect (a : u.Grants v (key e.s e.c) (0 : STw p Ax))
    (b : v.Grants u (key e.s e.c) (chordJ p x e.c).val)
    {Z} {f : Z ⟶ (e.song u).obj t} (h : e.mute v (f ≫ e.line t a)) :
    e.mute u f :=
  (e.clean u).reflect (e.clean v)
    (a.inverted e.covers b (by simpa using (chordJ p x e.c).2)) h


abbrev bc := e.line t (BC ..)
abbrev bm := e.line t (BM ..)
abbrev md := e.line t (MD ..)
abbrev cd := e.line t (CD ..)
abbrev de := e.line t (DE ..)
abbrev ce := e.line t (CE ..)

lemma square : e.bm t ≫ e.md t = e.bc t ≫ e.cd t :=
  Grants.square ..

lemma through : e.cd t ≫ e.de t = e.ce t :=
  Grants.chain _ _ _ _ _ _ (add_zero _).le _

lemma mono : Mono (e.md t) := by
  let a := (MD e.s e.c).sat e.covers
  let b := (DM e.s e.c).sat e.covers
  have i : a.Γ.InvertedBy b.Γ :=
    (Grants.inverted _ _ _ (by simpa using (chordI p x e.c).2)).map _
  refine i.mono_app ?_ (add_zero _).le (add_zero _).ge
  rw [show i.cost = chordI p x e.c from Subtype.ext (zero_add _)]
  exact (e.clean _).reg.sections

variable {t} {Z} {c : Z ⟶ (e.song (chime e.c)).obj t}

lemma difference {d : Z ⟶ (e.song (drum e.c)).obj t}
    (h : e.mute (echo e.c) (d ≫ e.de t - c ≫ e.ce t)) :
    ∃ m, m ≫ e.md t = d - c ≫ e.cd t := by
  have n : e.mute (drum e.c) (d - c ≫ e.cd t) := by
    apply e.reflect _ (DE ..) (ED ..)
    change e.mute _ (_ ≫ e.de t)
    rwa [Preadditive.sub_comp,Category.assoc,e.through]
  exact (e.via _ _ (DM ..) _).mpr (Quiet.post n _ _)



/-- If the image of a chime note in drum belongs to mix, the
original note belongs to bell. -/
lemma pull (h : ∃ m, m ≫ e.md t = c ≫ e.cd t) :
    ∃ b, b ≫ e.bc t = c := by
  refine (e.via _ _ (CB ..) _).mpr (e.reflect _ (BM ..) (MB ..) ?_)
  have n := (e.via _ _ (DM ..) _).mp h
  have eq : e.slide t (CB ..) ≫ e.line _ (BM ..) = e.cd t ≫ e.slide t (DM ..) :=
    Grants.square ..
  rwa [Category.assoc, eq, ← Category.assoc]

end Ensemble
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune
