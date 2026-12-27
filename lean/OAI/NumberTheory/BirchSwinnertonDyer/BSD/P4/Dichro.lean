module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul.Trip.Quick
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Replace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.CRT
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingCover
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plateau
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual

/-!
# Splitting colors

To lift along an edge it is enough to lift along each of two
separated parts. We use Gaussian colors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat BSD.Bound Log Filter

variable {α β I : Type} {b : Budget α}

namespace Station.Pledge

open scoped Cut

variable {R : Realization} [R.World] {B : α → AxBlock ℝ I}
variable [Finite I] [LinearOrder I]
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable {D : Dial b I T} {S : Station R B D} {x y : α → Wrd I}
variable {p q r : Cut T} {d : T} {f : ∀ i, WOp (x i) (y i)}


private lemma split {P : Type*} [Category* P] [Preadditive P] [HasFiniteBiproducts P]
    {A B C D : Obj P} {u : A ⟶ B} {v : A ⟶ C} {g : B ⟶ D} {h : C ⟶ D}
    (pb : IsPullback u v g h)
    (a : (reps P).essImage A) (b : (reps P).essImage B) (c : (reps P).essImage C) :
    IsSplitMono (biprod.lift u v) := by
  have : Mono (biprod.lift u v) :=
    ⟨fun _ _ e => pb.hom_ext (by simpa using e =≫ biprod.fst) (by simpa using e =≫ biprod.snd)⟩
  exact Obj.splitMono a (Obj.repr_biprod b c) _

lemma add_of_reg (h : S.Pledge [r] d f) (hr : r = p + q)
    (reg : QSlot.Regular (S.X y) [q,p]) (a : S.Has [p] d f) (b : S.Has [q] d f) :
    S.Has [r] d f := by
  subst r
  apply h.pair_high (restr_shrink le_self_add) (restr_shrink le_add_self) a b
  filter_upwards [h.tgt.scan.pm.repr_high, a.tgt.scan.pm.repr_high, b.tgt.scan.pm.repr_high]
    with c ho ha hb
  exact split ((QSlot.isPullback_shrink _ reg.head).map ((evaluation T _).obj c ⋙ sections I _))
    ho ha hb

end Station.Pledge

namespace Haul

open scoped Cut

namespace Track

variable (t : Track b I)
variable (F : Level) (u v : F.G)

/-- Restrict the track to a color. -/
def paint : Track b I where
  x := t.x
  y := t.y
  ne := t.ne
  e := ⟨⟨_, t.e.val.controlled.seam_color F (fun _ => u)⟩,
    fun i => Seam.color_nonneg (t.e.property i) F u⟩
  short := t.short.color ..

lemma e_paint_le : (t.paint F u).e ≤ t.e := by
  intro i z
  change (Seam.color (t.e.val i) F u) z ≤ _
  rw [Seam.color_apply]
  split
  · exact le_rfl
  · exact t.e.property i z

lemma cut_paint_le : (t.paint F u).cut ≤ t.cut :=
  Twist.pair_mono _ _ (t.e_paint_le F u)

lemma paint_fits (i : α) :
    ((t.paint F u).gate.key i).zone.Fits (t.gate.key i) :=
  WZone.fits_of_le (WZone.Under.edge (t.e_paint_le F u i))

lemma contact_paint (ne : u ≠ v) :
    Contact (t.paint F u).cut (t.paint F v).cut := by
  apply Contact.separated t.ne
  apply Seam.separated_of_short (t.paint F u).short (t.paint F v).short
  intro i z
  change (Seam.color (t.e.val i) F u) z = 0 ∨ (Seam.color (t.e.val i) F v) z = 0
  rw [Seam.color_apply,Seam.color_apply]
  split
  · next h => right; rw [ite_eq_right (h.trans_ne ne)]
  · left; rfl

lemma cut_paint_add (ne : u ≠ v) (both : ∀ g : F.G, g = u ∨ g = v) :
    (t.paint F u).cut + (t.paint F v).cut = t.cut := by
  have e : (t.paint F u).e.val + (t.paint F v).e.val = t.e.val := by
    ext i z
    change (Seam.color (t.e.val i) F u) z + (Seam.color (t.e.val i) F v) z = _
    rw [Seam.color_apply,Seam.color_apply]
    rcases both (F.res z.g) with h|h
    · rw [ite_eq_left h, ite_eq_right (h.trans_ne ne), add_zero]
    · rw [ite_eq_right (h.trans_ne ne.symm), ite_eq_left h, zero_add]
  apply Subtype.ext
  exact (Twist.pair_add ..).symm.trans (congrArg (Twist.pair t.x t.y) e)

end Track

section
open Common
-- Construct the Gaussian level as in [`Beacon`](../P3/Odd/Trip/Tuning/Beacon.lean).

open NumberField in
private def gaussianLevel : Level where
  field := {
    toIntermediateField := gaussian
    finiteDimensional := inferInstanceAs (FiniteDimensional ℚ gaussian)
    isGalois := inferInstanceAs (IsGalois ℚ gaussian) }
  isTotallyComplex := by
    -- As for Level.exists_mem
    change IsTotallyComplex gaussian
    let j : gaussian := ⟨iQbar, iQbar_mem_gaussian⟩
    have hj : j ^ 2 = -1 := Subtype.ext iQbar_sq
    constructor
    intro w
    rw [← InfinitePlace.not_isReal_iff_isComplex]
    intro hw
    let f := InfinitePlace.embedding_of_isReal hw
    have hx : f j ^ 2 = -1 := by rw [← map_pow, hj, map_neg, map_one]
    exact not_le.mpr (by norm_num : (-1 : ℝ) < 0) (hx ▸ sq_nonneg (f j))

private lemma gaussianDegree : gaussianLevel.degree = 2 := gaussian_finrank

private lemma lit_res {g : GQ} (h : gaussianLevel.res g = 1) : gaussChar g = 1 := by
  rw [gaussChar_eq_one, mem_gaussSub]
  have e := Level.coe_res g (⟨iQbar, iQbar_mem_gaussian⟩ : gaussianLevel)
  rw [h] at e
  exact e.symm



lemma exists_level_two :
    ∃ F : Level, Function.FactorsThrough gaussChar F.res ∧
      ∃ u v : F.G, u ≠ v ∧ ∀ g, g = u ∨ g = v := by
  obtain ⟨u,v,n,a⟩ := Nat.card_eq_two_iff.mp (gaussianLevel.card_G.trans gaussianDegree)
  refine ⟨gaussianLevel,fun x y h => ?_,u,v,n,fun g => show g ∈ ({u,v} : Set _) from
    a.symm ▸ Set.mem_univ _⟩
  rw [← div_eq_one, ← map_div]
  exact lit_res (by rw [map_div,h,div_self'])

end

namespace Track

lemma hue_paint (t : Track b I) {F : Level}
    (h : Function.FactorsThrough Common.gaussChar F.res) (u : F.G) :
    (t.paint F u).Hue := by
  obtain ⟨g,rfl⟩ := F.surjective_res u
  exact ⟨_, fun _ _ hz => h (Seam.color_support hz.ne').1⟩

private lemma zoom_color (x y : ℝ) (φ : Seam) (F : Level) (u : F.G) :
    (zoom x y φ).color F u = zoom x y (φ.color F u) := by
  apply Seam.ext
  intro z
  rw [Seam.color_apply,zoom_apply,zoom_apply,Seam.color_apply]
  dsimp only
  split_ifs
  · rfl
  · rw [mul_zero]

lemma Stunt.paint {t : Track b I} {s} (h : t.Stunt s) (F : Level) (u : F.G) :
    (t.paint F u).Stunt s := by
  obtain ⟨φ,_,p,c,l,n,e⟩ := h.display
  exact ⟨h.lin,φ.color F u,_,Seam.color_nonneg p F u,Seam.compact_color c F u,l,n,fun i => by
    change Seam.color (t.e.val i) F u = _
    rw [e,zoom_color]
    rfl⟩

end Track

namespace Trip

variable (t : Trip b I) (F : Level) (u v : F.G)

/-- Restrict the trip to a color. -/
def paint : Trip b I where
  toTrack := t.toTrack.paint F u
  A := t.A
  c := t.c
  d := t.d
  lc := t.lc
  ld := t.ld
  forward i := (t.forward i).restrict (t.e_paint_le F u i)
  atX := t.atX
  P := t.P
  pays i := (t.pays i).restrict (t.e_paint_le F u i)

lemma Quick.paint {t : Trip b I} {s} (h : t.Quick s) :
    (t.paint F u).Quick s :=
  ⟨h.stunt.paint F u,h.cheap,h.dest,h.start⟩

variable [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {M : Model R} [M.Full] {B : α → AxBlock ℝ I}
variable {w : α → Wrd I}

private lemma strip (l : Load M b B w) (h : (t.paint F u).Carries M B w) :
    (M.station b B).Has (t.paint F u).cuts t.fee (t.opW w) := by
  have p := (l.pledge t).res h.src h.tgt (Station.restr_shrink (t.cut_paint_le F u))
  refine ⟨p.src,p.tgt,p.cost,p.admits,
    (M.station b B).eval _ _ ((t.paint F u).opW w), fun s => ?_⟩
  exact (Station.Has.shows_gate h (fun i => ((t.paint F u).single i).right _) s).rel_eval
    (s.accurate_gate (.ord b I) (t.paint F u).wf) (p.cost _) (p.admits s).heard
    (((t.single _).right _).fits (t.paint_fits F u _)) (fun _ _ => rfl)

lemma carries_pair (l : Load M b B w)
    (ne : u ≠ v) (both : ∀ g : F.G, g = u ∨ g = v)
    (hu : (t.paint F u).Carries M B w) (hv : (t.paint F v).Carries M B w) :
    t.Carries M B w :=
  (l.pledge t).add_of_reg (t.cut_paint_add F u v ne both).symm
    ((M.frame (l.tgtW t)).regular_contact (M.isPMat (l.tgtW t)).toIsSheaf
      (t.contact_paint F v u ne.symm)) (strip t F u l hu) (strip t F v l hv)

/-- It suffices to handle single-color pieces. -/
lemma carries_of_hue (l : Load M b B w)
    (h : ∀ F u, (t.paint F u).Hue → (t.paint F u).Carries M B w) :
    t.Carries M B w :=
  let ⟨F,g,u,v,n,e⟩ := exists_level_two
  t.carries_pair F u v l n e (h F u (t.hue_paint g u)) (h F v (t.hue_paint g v))

lemma Quick.carries {t : Trip b I} {s} (h : t.Quick s) (l : Load M b B w) :
    t.Carries M B w :=
  t.carries_of_hue l (fun F u c => (h.paint F u).carries_hue c l)

theorem Quick.good {t : Trip b I} {s} (h : t.Quick s) (g : Permit M b B) :
    t.Good M B :=
  t.good g fun _ => h.carries

end Trip
end Haul
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
