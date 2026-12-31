module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp.LensProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp.Voice
public import OAI.NumberTheory.Langlands.BTMetric

/-!
# Spreading old lattices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {p : Nat.Primes} {N : Type}
open Patchwork

namespace Harp

open Geometry.Langlands

variable [Full B.R] {D : Type} (h : Harp B p N)
variable (L : LabelCat B.R.Bs (Shelf D)) [L.Law]
variable {A A' : Row B.R.Bs}

variable (k : (h.film L).price.Recovery)

omit [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] in
private lemma bounds (x : (B.prime p).Lat A.asB.bdl) :
    ∃ M, shift 0 (-M) ≤ x ∧ x ≤ shift 0 M := by
  obtain ⟨a,b,lo,hi⟩ := x.near
  refine ⟨max (-a) b, (shift_mono_right _ (neg_le.mpr (le_max_left ..))).trans lo,
    le_trans hi (shift_mono_right _ (le_max_right ..))⟩

lemma sound_chord (x : (B.prime p).Lat A.asB.bdl) :
    h.Sound (chord x) :=
  let ⟨M,hM⟩ := bounds x
  ⟨M,.of_forall fun _ => ⟨x.rep_bounded A.boundedSlopes_asB, hM⟩⟩

variable [Nontrivial N] [HaveSys] [BFSingAPI (B.prime p).Tors] (cal : h.Harmonious)
include cal

private lemma rank_voice (x : (B.prime p).Lat A.asB.bdl) :
    rk (h.spread L k x.pt) = rk (h.pitch.pt x) := by
  rw [h.spread_pt]
  exact tendsto_nhds_unique ((h.sound_chord x).song.rank L cal k)
    ((show Continuous (fun e : (B.prime p).Eval => rk (e.pt x)) from by
      simp_rw [Place.Eval.rank_pt]
      exact (Place.Eval.continuous_value _).div_const _
    ).continuousAt.tendsto.comp h.pitch_lim)

private lemma dist_sq_voice (x y : (B.prime p).Lat A.asB.bdl) :
    dist (h.spread L k x.pt) (h.spread L k y.pt)^2 =
      dist (h.pitch.pt x) (h.pitch.pt y)^2 := by
  have c : Continuous (fun e : (B.prime p).Eval => dist (e.pt x) (e.pt y)) := by
    simpa only [Place.Lat.rep_pt] using
      (B.prime p).sections.continuous_dist x.good_pt y.good_pt
  rw [h.spread_pt, h.spread_pt]
  exact tendsto_nhds_unique ((h.sound_chord x).song.limits L cal k (h.sound_chord y).song).2
    ((c.continuousAt.tendsto.comp h.pitch_lim).pow 2)

private lemma shift_voice (x : (B.prime p).Lat A.asB.bdl) (t : ℝ) :
    h.spread L k (shift (show GroundOld p B A from x.pt) t) =
      BT.shift (h.spread L k x.pt) t := by
  erw [← Place.Lat.pt_shift]
  rw [← dist_eq_zero, ← sq_eq_zero_iff, BTMetric.dist_shift_right_sq, h.dist_sq_voice L k cal,
    h.rank_voice L k cal, h.rank_voice L k cal,
    (k.S.pull L.inclR).mass, ← h.pitch.system.mass A.asB, ← BTMetric.dist_shift_right_sq,
    h.pitch.pt_shift, dist_self, zero_pow (by decide : 2 ≠ 0)]


private lemma lift_voice {x : (B.prime p).Lat A.asB.bdl} {r} (hc : h.Close x r) :
    ∃ a, a.strip = h.string L r ∧ k.map a = h.spread L k x.pt := by
  obtain ⟨c,δ,tδ,hc⟩ := hc
  have br : h.Ballad c r := by
    refine ⟨?_, hc.mono fun _ hi => hi.2.1⟩
    obtain ⟨M,lo,hi⟩ := bounds x
    refine ⟨M+1, ?_⟩
    filter_upwards [hc, tδ.eventually (ge_mem_nhds zero_lt_one)] with s hs hδ
    refine ⟨hs.1, le_trans ?_ hs.2.2.1, hs.2.2.2.trans ?_⟩
    · rw [neg_add, ← shift_shift]
      exact shift_mono lo (neg_le_neg hδ)
    · rw [← shift_shift]
      exact shift_mono hi hδ
  refine ⟨_,br.strip L cal,?_⟩
  rw [h.spread_pt, ← dist_eq_zero, ← sq_eq_zero_iff]
  apply le_antisymm _ (sq_nonneg _)
  apply le_of_tendsto_of_tendsto
    (br.limits L cal k (h.sound_chord x).song).2
    (show Tendsto (fun s => δ s^2) haze.f (𝓝 0) by simpa using tδ.pow 2)
  filter_upwards [hc] with s hs
  rw [dist_comm, BTMetric.dist_eq_d₂, ← integral_sq_displacement]
  exact (breath_boxed (h.sample s) hs.2.2.1 hs.2.2.2).square.2


theorem voice (res : (h.film L).Results) :
    h.Voice L k := by
  have m : h.Matches L k := ⟨res,h.old_lens L k cal res⟩
  have repr {A : Row B.R.Bs} {x : GroundOld p B A}
      (hx : IsScalarBound 0 x) : ∃ y : (B.prime p).Lat A.asB.bdl, y.pt = x :=
    (Place.exists_pt_iff _).mpr hx
  exact {
    lens := m.lens
    lift := fun hc => h.lift_voice L k cal hc
    sample_dist := fun x y =>
      (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (h.dist_sq_voice L k cal x y)
    zero := by
      intro A
      let x : (B.prime p).Lat A.asB.bdl := 0
      have hc := h.sound_chord x
      have hd := (h.ballad_silent A).sound
      have e : h.pluck L k (chord x) = h.pluck L k (silent p A) :=
        le_antisymm (m.le hc hd (.of_forall fun _ => le_rfl))
          (m.le hd hc (.of_forall fun _ => le_rfl))
      have e' : h.strum L (silent p A) = _ := h.staff_zero L A
      unfold pluck at e
      rw [e', k.map_origin] at e
      have hx : x.pt = 0 := Place.Lat.pt_zero
      exact ((congrArg (h.spread L k) hx).symm.trans (h.spread_pt L k x)).trans e
    shift := by
      intro A x hx t
      obtain ⟨x,rfl⟩ := repr hx
      exact h.shift_voice L k cal x t
    act := by
      intro A C g x hx
      obtain ⟨x,rfl⟩ := repr hx
      let y := Place.Lat.act (B.R.bs.inclR.iso g.toIsoA) x
      have z : (GroundOld p B).act g x.pt = y.pt := x.act_pt (B.R.bs.inclR.rowIso g)
      rw [z, h.spread_pt L k y, h.spread_pt]
      exact (m.act g (h.sound_chord x) (h.sound_chord y) (.of_forall fun _ => rfl)).symm
    sum := by
      intro A C g x y hx hy
      obtain ⟨x,rfl⟩ := repr hx
      obtain ⟨y,rfl⟩ := repr hy
      let z : (B.prime p).Lat g.sum.asB.bdl := x.bip y
      have e : (GroundOld p B).sum g x.pt y.pt = z.pt := by
        unfold GroundOld
        rw [LMS.pull_sum, B.R.bs.inclR_sumIso, LMS.act_refl]
        exact x.sum_pt y _
      rw [e, h.spread_pt L k z, h.spread_pt, h.spread_pt]
      exact (m.sum g (h.sound_chord x) (h.sound_chord y) (h.sound_chord z)
        (.of_forall fun _ => rfl)).symm
    mul := by
      intro A C x y hx hy
      obtain ⟨x,rfl⟩ := repr hx
      obtain ⟨y,rfl⟩ := repr hy
      let z : (B.prime p).Lat (A*C).asB.bdl := x.tensor y
      have e : (GroundOld p B).mul x.pt y.pt = z.pt := by
        unfold GroundOld
        rw [LMS.pull_mul, B.R.bs.inclR_mulIso, LMS.act_refl]
        exact x.mul_pt y
      rw [e, h.spread_pt L k z, h.spread_pt, h.spread_pt]
      exact (m.mul (h.sound_chord x) (h.sound_chord y) (h.sound_chord z)
        (.of_forall fun _ => rfl)).symm
  }

end Harp
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
