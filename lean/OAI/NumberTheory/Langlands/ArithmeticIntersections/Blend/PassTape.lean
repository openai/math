module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp
public import OAI.NumberTheory.Langlands.Mor.SatMono
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Tape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Pass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Anchor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.API
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.SatArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.WarpBasic

/-!
# Descending saturation through a pair of sharp squares
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
open Arith
open scoped Ac

variable {R : Arith} {X Y : R.C}


lemma sat_factor [IsBundle Y] (f : Mor X Y) (hf : (R.η.map f).Monic) :
    ∃ (Z : R.Bundle) (g : Mor X Z.obj) (j : Mor Z.obj Y),
      g ≫ₐ j = f ∧ (R.η.map g).IsIso ∧ j.SatMono := by
  let B : R.Bundle := ⟨Y, _, .refl _, inferInstance⟩
  let U := B.fiber f.range
  let S := B.sat U
  have h := B.rational_fiber f.range
  have hle : f.range ≤ S := h.le_sat_iff.mpr le_rfl
  let g := S.lift f hle
  refine ⟨h.subbundle, g, S.incl, S.lift_incl f hle, ?_, S.satMono_incl h.isSat.2⟩
  have sq : R.η.map g ≫ₐ R.η.map S.incl = R.η.map f := by rw [← R.η.map_seq, S.lift_incl]
  have e : R.η.sub S = R.η.sub f.range := by simpa [S,U,B,Bundle.fiber] using h.fiber_sat
  change (R.η.map g).IsIso
  refine Mor.isIso_iff.mpr ⟨?_, ?_⟩
  · rw [← sq] at hf
    exact hf.of_seq
  · rw [Mor.epic_iff_range]
    apply (R.exact.map_monic S.incl_monic).push_injective
    rw [← Mor.range_seq, Mor.push_top, sq, ← R.exact.sub_range, ← e]
    rfl

def SatSquare (v : R.Place) (f : Mor X Y) : Prop :=
  ∃ (A B : R.Bundle) (i : Mor A.obj B.obj)
    (s : Mor A.obj X) (t : Mor B.obj Y),
    i.SatMono ∧ v.Sharp s ∧ v.Sharp t ∧ i ≫ₐ t = s ≫ₐ f

variable {v w : R.Place} {f : Mor X Y}

lemma SatSquare.generic (h : SatSquare v f) : (R.η.map f).Monic := by
  obtain ⟨A,B,i,s,t,hi,hs,ht,e⟩ := h
  have m := (R.exact.map_monic hi.monic).seq ht.generic.monic
  rw [← R.η.map_seq, e, R.η.map_seq] at m
  let u := hs.generic.iso
  change (u.hom ≫ₐ _).Monic at m
  simpa using u.inv_monic.seq m

variable [IsBundle X] [IsBundle Y]

lemma SatSquare.sharp (h : SatSquare v f) {Z : R.C} [IsBundle Z]
    {g : Mor X Z} {j : Mor Z Y} (e : g ≫ₐ j = f)
    (hg : (R.η.map g).IsIso) (hj : j.Monic) :
    v.Sharp g := by
  obtain ⟨A,B,i,s,t,hi,hs,ht,he⟩ := h
  have hsg : (R.η.map (s ≫ₐ g)).IsIso := by
    rw [R.η.map_seq]; exact hs.generic.seq hg
  let := hi.bundle
  have htail := v.tailLE_mono ht.generic hsg hj i.exact_range
    (by rw [Mor.seq_assoc, e, he])
  exact ((htail.sharp ht).factors hs.generic hg).2

lemma SatSquare.sat (cp : v.Coprime w) (h : SatSquare v f) (k : SatSquare w f) :
    f.SatMono := by
  obtain ⟨Z,g,j,e,hg,hj⟩ := sat_factor f h.generic
  have iso := (h.sharp e hg hj.monic).isIso (k.sharp e hg hj.monic) cp
  rw [← e]
  exact iso.satMono.seq hj

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend

/-!
# Passing emitter tapes: saturation reduced to broad windows
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Loom.Route
open scoped Ac

variable {ι : Type} {R : ι → Arith} {S : Arith} {P : ∀ i, PrimePlaces (R i)} {Q : PrimePlaces S}
  {M : Loom P Q} {L : ℝ} {t : ∀ i, ETape (P i) L} {s : ETape Q L}

theorem valid [Nonempty ι] (e : M.Route t s) (h : M.Laws)
    (ht : ∀ i, (t i).Laws) (hv : Q.Valid)
    (hp : 0 < s.mult) (hs : SharpUniform t) (hc : ∃ c, ∀ i, (t i).Cheap c)
    (he : ∀ {B : Box L} {w}, B.mass < w → (s.ev B w).SatMono) :
    s.Valid := by
  refine ⟨e.laws h ht hp hs hc ?_ he, hv⟩
  intro B C u hb
  obtain ⟨w,hw⟩ := exists_gt (max u (max B.mass C.mass))
  simp only [max_lt_iff] at hw
  obtain ⟨hu,hB,hC⟩ := hw
  have hw := B.mass_pos.le.trans hB.le
  have er : s.res B C w ≫ₐ s.ev B w = s.ev C w := by
    simp only [e.res, e.ev _ hw, h.seq]
    exact send_congr fun i => (ht i).res_ev (M.lens.box_mono hb) (M.lens.width_nonneg hw)
  have sat : (s.res B C w).SatMono :=
    Mor.SatMono.of_seq (er.symm ▸ he hC) (he hB).monic
  have sq (p) : SatSquare (Q.place p) (s.res B C u) := by
    have shar (D) : (Q.place p).Sharp (s.radS p D u w) := by
      rw [e.radS]
      exact h.sharp p _ _ _ (fun i => ((ht i).sharp p _ (M.lens.width_mono hu.le)).generic)
        (hs p _ (M.lens.width_mono hu.le))
    refine ⟨_,_,_,_,_,sat,shar C,shar B,?_⟩
    simp only [e.res, e.radS, h.seq]
    exact send_congr fun i => (ht i).res_radS p (M.lens.box_mono hb) (M.lens.width_mono hu.le)
  obtain ⟨p,q,hne⟩ := exists_pair_ne Nat.Primes
  exact SatSquare.sat (hv.coprime trivial trivial hne) (sq p) (sq q)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Loom.Route

/-!
# Passing smooth families of emitter tapes
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
open Arith Filter
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {π : Passage U R S}
  {P : ∀ i, PrimePlaces (R i)} {Q : PrimePlaces S}


variable {L : ℝ} {t : ∀ i, ETape (P i) L} {s : ETape Q L}
  {g : Gates π P Q} {q : Pass g}

lemma sharpUniform_valid [∀ i, Full (R i)] [ETape.DepthAPI]
    (h : ∀ i, (t i).Valid) : SharpUniform t := by
  intro p B u w huw ε hε
  have hd : 0 ≤ B.upperDepth p (w-u) :=
    mul_nonneg (add_nonneg (sub_nonneg.mpr huw)
      (mul_nonneg B.pos.le (logPrime_pos _).le)) B.band.upper_pos.le
  refine ⟨0, _, hd, fun i => ?_⟩
  rw [((h i).depthLaws.capture p B huw).eq ((h i).sharp p B huw).generic hd
    (by rw [sub_zero])]
  exact lt_add_of_pos_right _ hε

namespace Pass.Sound

variable (hs : q.Sound)
include hs

lemma tape_ui (h : Smooth U t) {w} (hw : 0 ≤ w) :
    UI U (fun i => (t i).T w) :=
  hs.ui_neutral ⟨w, Eventually.of_forall fun i => by rw [(h.valid i).rank hw,h.one,one_mul]⟩
    (Eventually.of_forall fun i => (h.valid i).neutral hw)

lemma coda (h : Smooth U t) (e : q.loom.Route t s)
    {B : Box L} {w} (hw : B.mass < w) :
    ∃ (Z : S.Bundle) (_ : q.loom.ticket (fun i => (h.valid i).coda hw) Z),
    ∃ f : Mor (s.T w).obj Z.obj, ShortExactA (s.ev B w) f := by
  obtain ⟨Z,⟨z⟩⟩ := q.can.mpr (h.coda hw)
  have hw' := (B.mass_pos.trans hw).le
  rw [e.ev B hw']
  exact ⟨Z,z,_,hs.short _ _ z (Eventually.of_forall fun i => (h.valid i).coda_short hw)⟩

theorem tape [∀ i, Full (R i)] [ETape.DepthAPI] (h : Smooth U t) (hv : Q.Valid) :
    ∃ s : ETape Q L, s.Valid ∧ s.mult = 1 ∧ Nonempty (q.loom.Route t s) := by
  have hr : q.loom.mix.has (fun i => (t i).mult * q.loom.lens.b) 1 := by
    simp_rw [h.one, one_mul]
    exact tendsto_const_nhds
  obtain ⟨s,h1,⟨e⟩⟩ := q.loom.can_route t hr
    (fun _ hw => q.can.mpr (hs.tape_ui h hw)) (fun B w => q.can.mpr (h.slot B w))
  have : Nonempty I := (eventually_true (f := U.f)).exists.nonempty
  refine ⟨s, ?_, h1, ⟨e⟩⟩
  refine e.valid hs.good.toExact.laws (fun i => (h.valid i).toLaws) hv
    (h1.symm ▸ zero_lt_one) (sharpUniform_valid h.valid) h.price ?_
  intro B w hw
  obtain ⟨_,_,_,hf⟩ := hs.coda h e hw
  exact hf.satMono

theorem anchor [∀ i, Full (R i)] [ETape.DepthAPI] {a : Program L}
    (h : Smooth U t) (ha : ∀ i, Anchor a (t i)) (hv : Q.Valid) :
    ∃ s : ETape Q L, Anchor a s := by
  obtain ⟨s,hv,h1,⟨e⟩⟩ := hs.tape h hv
  refine ⟨s, hv, h1, e.cheap hs.good.toExact.laws (fun i => (ha i).cheap), ?_, ?_⟩
  · intro B w hw x
    refine tendsto_nhds_unique (hs.tilt (e.slot B w) x) ?_
    exact tendsto_const_nhds.congr (fun i => ((ha i).slot hw x).symm)
  · intro B w hw x
    obtain ⟨Z,z,f,hf⟩ := hs.coda h e hw
    have hc := hv.coda_short hw
    let r := hf.epic.iso hc.epic (hf.exact.range.symm.trans hc.exact.range)
    obtain ⟨z',_⟩ := hs.spins.vary z r
    refine tendsto_nhds_unique (hs.tilt z' x) ?_
    exact tendsto_const_nhds.congr (fun i => ((ha i).coda hw x).symm)

end Pass.Sound

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
