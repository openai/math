module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PointClearAPI
public import OAI.NumberTheory.Langlands.PointInterval
import OAI.NumberTheory.Langlands.FundamentalCurve.ClearSpec.ClearCover
import OAI.NumberTheory.Langlands.FundamentalCurve.Sp
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation

/-!
# Clarity implies joint lifting

Take an interval cover of X (a cover with a saturated embedding into a wire).
Combine its embedding and desired maps as a single graph d. It is monic on
specialization; thus its specialized image agrees with specializing the generic image.
By clarity this specialized image coincides with that of an inclusion from H.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ClearSpec

open ArithmeticIntersections Arith bip
open scoped Ac Tensor

variable {R : Arith} {H : Ac.{0}} [Abel H] [Tensor H] [Measured H]
  (i : TFun H R.B) (x : Point R)
  {X Y Z T : R.C}
  {W : Ac.{0}} [Tensor W] (w : TFun W H)

variable {i x w}

theorem model (h : ClearTarget i) (B) (hc : x.ClearAt (i.bundle B))
    (d : Mor X (j i B)) (m : d.Monic) (n : SeenMono x d) :
    ∃ C, Here C (std i x B) d := by
  let A := i.bundle B
  obtain ⟨V, k⟩ := hc _ (A.rational_fiber d.range)
  obtain ⟨U, hU⟩ := h.closed _ _ k.1
  let f := (j i).map U.incl
  have v : A.fiber f.range = V :=
    (Bundle.fiber_range (i.bundle U.obj) A f).trans hU
  have m' := h.exact.map_monic U.incl_monic
  have n' (r : Rep x) := (exact_leg h r).map_monic U.incl_monic
  have e (r : Rep x) : ((leg i r).map U.incl).range = (r.1.F.map d).range :=
    calc
      _ = r.1.sp A (A.fiber f.range) := (r.1.sp_range (A := A) m' (n' r)).symm
      _ = r.1.sp A (A.fiber d.range) := by
        rw [v]
        exact (r.1.sp_eq_iff x.rep (r.2.trans x.rep_point.symm)).mpr k.2.symm
      _ = _ := r.1.sp_range m (n r)
  refine ⟨fromIso U.obj (fun r => (n' r).iso (n r) (e r)), U.incl, fun r => ?_⟩
  rw [AF.Carries, cmp_std, Mor.seq_aid, cmp_from]
  exact ((n' r).iso_hom (n r) (e r)).symm

/-- Pairing with legs from the wire category. -/
theorem pair {D : Ac} (F : AF D R.C) {A B} (a : Mor X (F A)) (b : Mor X (F B)) :
    ∃ f : Mor X (F (bip A B)), f ≫ₐ F.map fst = a ∧ f ≫ₐ F.map snd = b := by
  exact ⟨lift a b ≫ₐ (F.bipIso ..).inv, by simp, by simp⟩

public theorem api [IntervalAPI] : ClearAPI := by
  constructor
  intro R W H _ _ _ _ i w F θ x h dense gen clear
  let L := w.seq (j i)
  apply Joint.universal (w := w)
  refine ⟨h, dense, ?_⟩
  intro X A B f g
  obtain ⟨Z, q, nz, eq⟩ := R.cover' X
  have : IsBundle Z := ⟨nz⟩
  obtain ⟨C, Y, _, b, b', v, _, p, short, ep⟩ := gen.interval_bundle Z
  let s := p ≫ₐ q
  let τ (D) := R.objT.iso (θ D).symm
  let u : Mor Y (L C) := v ≫ₐ (τ C).hom
  have m : u.Monic := short.monic.seq (τ C).hom_monic
  have n : SeenMono x u :=
    SeenMono.seq (fun r => (r.1.short short).monic) (seen_iso _)
  obtain ⟨a, ha, hb⟩ := pair L.toAF (A := A) (B := B) (s ≫ₐ f) (s ≫ₐ g)
  obtain ⟨d, hd, hd'⟩ := pair L.toAF u a
  have md : d.Monic := Mor.Monic.of_seq (hd.symm ▸ m)
  have nd : SeenMono x d := by
    intro r
    have nr := n r
    rw [← hd, AF.map_seq] at nr
    exact Mor.Monic.of_seq nr
  let D := bip C (bip A B)
  obtain ⟨M, hm⟩ := model h (w D) ((clear D).iso (τ D)) d md nd
  have via {A B} (f : Mor A B) : Here (std i x (w A)) (std i x (w B)) (L.map f) :=
    ⟨_, std_map i x (w.map f)⟩
  have k : Here M (std i x (w (bip A B))) a := hd' ▸ hm.seq (via snd)
  exact ⟨_, M, ⟨D, d, hm, nd⟩, s, ep.seq eq, ha ▸ k.seq (via fst), hb ▸ k.seq (via snd)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.ClearSpec
