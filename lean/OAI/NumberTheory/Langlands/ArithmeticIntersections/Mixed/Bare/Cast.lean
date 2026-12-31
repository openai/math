module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Bare.Pad.Foam
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Powered
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Belt.Fits.StaticLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.StepBound
import OAI.ArithmeticGeometry.Langlands.ArithmeticIntersections.SatMonoSp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LayerRamp.Good.RampPush
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request.Shape

/-!
# Pairing bare belts with their pads
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Bare
open Arith
open scoped Ac

open Beta

variable {R : Arith} {p : Nat.Primes} {a : Params p}
  {x : Hub R} {s : Spindle R} {w : ℝ} {A : Palettes R} {K : Set GField}

/-- Place the bare tape in a spindle for using Belt definitions.
No validity intended; use only this tape-width. -/
def still (x : Hub R) : Spindle R where
  node _ := x.toNode
  slot _ := x.slot
  rad _ _ _ := aid _

/-- Bare setting: powered match into s at this width w. -/
structure Cast (A : Palettes R) (K : Set GField) (w : ℝ) (x : Hub R) (s : Spindle R) where
  works : x.Works A K 1 w
  valid : s.Valid A Set.univ 1
  Z : R.Bundle
  one : Z.rank = 1
  iso : Hub.SlotIso (x.amp Z) (s.hub w) K

/-- A fitting bare blade here. -/
structure Runs (a : Params p) (K : Set GField) (w : ℝ) (b : Blade p) : Prop where
  width : b.width = w
  field : b.F ∈ K
  fits : b.Fits a

structure Ready (a : Params p) (K : Set GField) (w : ℝ) (L : Belt p (still x)) : Prop where
  runs : Runs a K w L.b
  fits : L.Fits a

namespace Cast

variable (c : Cast A K w x s) {b : Blade p} (h : Runs a K w b)
include c

lemma unit_pos : 0 < c.Z.rank := by rw [c.one]; exact one_pos

lemma step {F} (hF : F ∈ K) {f : Profile F.G} (hf : f.Step) :
    x.X.Rational (x.slot F f) :=
  let t := c.works.active hF
  t.step_rational t.cheap.weakCheap hf

include h

lemma slot : ((still x).X b.width).Rational (b.slot (still x)) :=
  c.step h.field h.fits.fits.step

lemma level_rat (k u) : (b.Q (still x)).Rational (b.level (still x) k u) :=
  (c.step h.field (h.fits.fits.step_level _ _ _)).push _ _

lemma span_rat : (b.Q (still x)).Rational (b.span (still x) a) := by
  unfold Blade.span
  generalize insert a.j a.K = S
  induction S using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact Bundle.rational_bot _
  | insert _ _ _ ih => rw [Finset.sup_insert]; exact (c.level_rat h _ _).sup ih

lemma witness :
    ∃ d : Pad c.Z (b.Q (still x)) (b.Q s),
      ∀ k u, d.cut (b.level (still x) k u) = b.level s k u := by
  obtain rfl := h.width
  let e : Pad c.Z ((still x).X b.width) (s.X b.width) := ⟨c.iso.iso⟩
  have read (f) : e.cut ((still x).slot b.width b.F f) = s.slot b.width b.F f :=
    c.iso.push h.field f
  have ker : e.cut (b.drop (still x)).ker = (b.drop s).ker := by
    rw [Blade.drop_ker c.valid h.fits]
    have hk : (b.drop (still x)).ker = _ := (c.slot h).ker_dropGen
    rw [hk]
    exact read _

  obtain ⟨d,hd⟩ := e.exit (f := b.proj (still x)) (g := b.proj s)
    (Bundle.dropProj_epic _ _) (Bundle.dropProj_epic _ _) ker
  refine ⟨d,fun k u => ?_⟩
  unfold Blade.level Blade.drop
  rw [hd.push, read]

def pad : Pad c.Z (b.Q (still x)) (b.Q s) := (c.witness h).choose

lemma level (k u) : (c.pad h).cut (b.level (still x) k u) = b.level s k u :=
  (c.witness h).choose_spec k u

lemma level_anti (k) : AntitoneOn (b.level (still x) k) (.Icc 0 1) := by
  intro u hu v hv huv
  apply (c.pad h).reflect c.one
  rw [c.level h, c.level h]
  exact Blade.level_anti c.valid h.fits k hu hv huv

lemma span : (c.pad h).cut (b.span (still x) a) = b.span s a := by
  simp only [Blade.span, Pad.cut_finset_sup, c.level h]

lemma span_bound :
    R.rank (b.span (still x) a).obj ≤ (a.m + 1 : ℝ) * (b.r.a * b.r.area) := by
  rw [← (c.pad h).rank c.one, c.span h]
  exact Blade.span_rank_le c.valid h.fits

lemma level_rank (k) {u} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    R.rank (b.level (still x) k u).obj = (b.r.a - b.r.b * u) * b.r.area := by
  rw [← (c.pad h).rank c.one, c.level h]
  exact Blade.level_rank c.valid h.fits k hu

omit h
variable {L : Belt p (still x)} (r : Ready a K w L)
include r

def belt : Belt p s where
  b := L.b
  X := c.Z.tensor L.X
  inc := (c.pad r.runs).mount L.inc

/-- Padded belt still fits s. -/
lemma fits : (c.belt r).Fits a where
  blade := r.runs.fits
  monic := ((c.pad r.runs).sat_mount r.fits.sat).monic
  saturated := ((c.pad r.runs).sat_mount r.fits.sat).bundle
  cover := by
    have hr : (c.pad r.runs).cut L.arrow.range = (c.belt r).arrow.range :=
      ((c.pad r.runs).square_mount L.inc).range
    change L.b.span s a ≤ _
    rw [← c.span r.runs, ← hr]
    exact (c.pad r.runs).mono r.fits.cover

lemma level_pad (k u) :
    (Pad.refl c.Z L.X).cut (L.level k u) = (c.belt r).level k u := by
  have he := ((c.pad r.runs).square_mount L.inc).pull (L.b.level (still x) k u)
  rw [c.level r.runs] at he
  exact he

lemma pos_pad : 0 < (c.belt r).X.rank := (c.fits r).pos c.valid

lemma pos : 0 < L.X.rank := by
  have ha : (c.belt r).X.rank = c.Z.rank * L.X.rank := R.rank_tensor _ _
  have hp := c.pos_pad r
  rwa [ha, c.one, one_mul] at hp

lemma profile {k} (hk : a.Allowed k) : (L.profile k).Good where
  anti _ hu _ hv huv := L.arrow.pull_mono (c.level_anti r.runs _ hu hv huv)
  affine := by
    obtain ⟨d,hd⟩ := ((c.fits r).profile_good c.valid hk).affine
    refine ⟨d, fun u hu => ?_⟩
    change R.rank (L.level k u).obj = _
    rw [← (Pad.refl c.Z L.X).rank c.one, c.level_pad r]
    exact hd _ hu

/-- Specialization on the belt is also restriction of the one on
the whole quotient. Compare StaticLaw. -/
lemma restriction [Full R] [HaveCanSpec] (v : R.Place)
    {k} (hk : a.Allowed k) {t} (ht : 0 ≤ t) :
    ((v.reduce 0 t).map L.inc).pull (((L.b.full (still x)).profile k).win v t) =
      (L.profile k).win v t := by
  have wide : Ready a K w (L.b.full (still x)) :=
    ⟨r.runs, Blade.full_fits r.runs.fits⟩
  have hw : ((v.reduce 0 t).map L.inc).push ((L.profile k).win v t) =
      ((L.b.full (still x)).profile k).win v t := by
    apply (c.profile r hk).push_win (c.profile wide hk) L.inc ht
    intro u hu
    change ((v.reduce _ _).map L.inc).push _ = v.canSpec.sp _ _ (L.b.Q (still x)) _
    rw [v.canSpec.push_sp_sat _ _ L.X (L.b.Q (still x)) r.fits.sat]
    refine congrArg _ ?_
    change L.arrow.push (L.arrow.pull (L.b.level (still x) k u)) =
      (L.b.full (still x)).level k u
    rw [Blade.full_level, Mor.push_pull]
    apply inf_eq_left.mpr
    have hl := c.level_anti r.runs k (Set.left_mem_Icc.mpr zero_le_one)
      (show u ∈ _ from ⟨hu.1.le, hu.2⟩) hu.1.le
    exact hl.trans ((Blade.level_zero_span hk).trans r.fits.cover)
  rw [← hw, (r.fits.sat.reduce_monic ..).pull_push]

end Cast

end Bare

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
