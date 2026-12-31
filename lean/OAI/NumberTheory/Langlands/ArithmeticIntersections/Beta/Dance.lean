module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Ramps
public import OAI.NumberTheory.Langlands.Returns
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Motion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Increment

/-!
# Incorporating the motion laws

Reduction steps before restriction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open ArithmeticGeometry.Langlands
open Arith Mixed

variable {p : Nat.Primes} {a : Params p} {D : Chamber a}

def Chamber.cue (D : Chamber a) (δ : ℝ) : Cue p where
  y := cpTeich
  t := D.lift δ

def Params.scope (a : Params p) : Scope where
  δ := a.d / 2
  pos := half_pos a.d_pos
  H := a.peak + 2 * a.margin
  high := add_pos a.peak_pos (mul_pos zero_lt_two a.margin_pos)
  ks := insert a.j a.K

lemma Chamber.cue_good [IsAlgClosed (C p)] {S : Study (C p)}
    {U} {δ} (sub : U ⊆ D.pad δ) (reg : S.WRegOn U cpTeich) :
    (D.cue δ).Good S U a.scope where
  reg := reg
  harm := (D.harm_pad δ).mono sub
  thick hz := thick (D.loose_pad (sub hz))
  height hz := by
    have h := (D.pad_bounds (sub hz)).2
    rw [(D.harm_pad δ _ (sub hz)).extend_pt] at h
    exact ⟨h.1.le,h.2.le⟩

variable {B : Base} {s : Spindle B.R}

def Blade.stream (b : Blade p) (d : Flow B s) (ι : b.F →+* Cp p) : Stream p (B.prime p) (b.Q s) :=
  (d.stream b.width p ι b.r).push _ (b.proj s)

namespace Belt.Allows

variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval]
  {T : PlaceTower} {L : Belt p s} {e : (B.prime p).Eval} {ι : L.b.F →+* Cp p}

lemma of_picks (T : PlaceTower) (h : L.Fits a)
    (hv : e.Picks (B.place L.b.F (.finite L.b.v))) :
    L.Allows T a e ((B.path p e T).choice L.b.F) :=
  ⟨h,hv,B.matches_choice ..⟩

variable (h : L.Allows T a e ι)
include h

lemma place : PlaceNorm L.b.v ι :=
  B.sector_eq_iff.mpr h.picks ▸ h.matches'.normPlace

lemma allowed : Flow.Allowed B T L.b.width e ι L.b.r :=
  ⟨h.matches', h.fits.blade.fits, h.fits.blade.uniform h.place⟩

variable [LMS.RevalueAPI.{0}] {d : Flow B s}

lemma returns [BoxBranchAPI] (D : Chamber a)
    {hx} {r : ℤ → ℝ → e.system (L.X.row hx)}
    (hr : ∀ {k y t d'}, a.Allowed k → IsRoot y → 0 ≤ t →
      L.b.r.Hits ι k (L.b.color k) y d' → t ≤ L.b.r.rate p * d' →
      (L.stream d ι).act e hx y t = r k t) :
    D.Returns (L.ramp d e ι hx) r :=
  D.returns_of_motion (Y := (L.stream d ι).act e hx)
    (fun k _ ↦ Blade.color_return h.place k)
    h.allowed.uniform h.fits.blade.letter h.fits.blade.low
    (fun _ hy _ hk _ _ hi _ ht ↦ hr hk hy ht.1 hi ht.2.le)

variable (hs : s.Valid B.pal Set.univ 1)
include hs

lemma qfulfills (hd : d.QuotLaw T p) :
    (L.b.stream d ι).Fulfills e ι L.b.r (L.b.target s) :=
  hd.fulfills h.allowed (Blade.exit hs h.fits.blade)

variable [IsAlgClosed (C p)]

lemma qplay_mem (d : Flow B s) (hx : 0 < (L.b.Q s).rank) {S : Study (C p)} {U} (hU : S.Domain U)
    {δ} (sub : U ⊆ D.pad δ) (reg : S.WRegOn U cpTeich) :
    (L.b.stream d ι).play e hx (D.cue δ) ∈ d.quotients T p e S U ((L.b.Q s).row hx) :=
  d.quot_visible h.allowed (Blade.exit hs h.fits.blade) hx _ hU (D.cue_good sub reg)

omit [B.Regular] [B.R.Grouping] [B.R.GroupingEval] hs in
lemma ramp_pad_mem (d : Flow B s) (D : Chamber a) (hx) {δ} (hδ : δ ∈ Set.Icc 0 a.margin) :
    (fun z ↦ L.ramp d e ι hx z (D.lift δ z)) ∈
      ramps d T p e (Study.line (C p)) (D.pad δ) (L.X.row hx) :=
  h.ramp_mem d D hx hδ (Set.Subset.refl _) (D.reg_pad δ)

omit [B.Regular] [B.R.Grouping] [B.R.GroupingEval] hs in
lemma ramp_trunk_mem (d : Flow B s) (D : Chamber a) (hx) :
    (fun z ↦ L.ramp d e ι hx z (D.H z)) ∈
      ramps d T p e (Study.line (C p)) D.box.trunk (L.X.row hx) := by
  simpa only [Chamber.lift, add_zero, D.pad_zero] using
    h.ramp_pad_mem d D hx ⟨le_rfl, a.margin_pos.le⟩

end Belt.Allows
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
