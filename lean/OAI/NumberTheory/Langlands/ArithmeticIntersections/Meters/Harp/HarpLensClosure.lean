module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp.StringLight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp.HarpPack

/-! # Literal requests are camera atoms

Choose decreasing blur radii; uniformly in stations, d(evaluated imprint,
evaluated painted lattice) stays within tolerance tending to zero.
The light family for the stroked motion accepts these choices. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp

open Arith Measurements Patchwork Reel BLine CameraEye
open Filter
open scoped Ac PF.PrimeCentral Topology

section

variable {rawFog : UFrame ℕ} [RawFree rawFog]

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] [Full B.R]
variable {p : Nat.Primes} {N D : Type}
variable (h : Harp B p N) (L : LabelCat B.R.Bs (Meters.Shelf D)) [L.Law]

section
variable {S : StudyOf p} {V : Region p} {r : Request p}
variable {d : ReelCase p (B.prime p)}
variable [PaintAPI] [LMS.RevalueAPI.{0}]

lemma even_stroke (hv : IsOpen V) (hd : d.Valid) (hr : r.Good S V) :
    h.Even (A := reelRow hd hr) (d.stroke r) V (r.a * r.blurCost) r.mean where
  bound hz := by
    have le : r.fee ≤ r.a * r.blurCost := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Request.gain_nonneg hr.info.toClean)) r.a.prop.le
    have q := hd.stroke_bound hr hz
    exact ⟨(shift_mono le_rfl (neg_le_neg le)).trans q.1,
      q.2.trans (shift_mono le_rfl le)⟩
  rank hz s := hd.trace_rank hr (hd.rank_pos hr) (h.sample s) hz
  equi hz δ hδ := (hr.equicontinuous hv hz δ hδ).mono fun _ q s =>
    (q hd).eval (hd.rank_pos hr) (h.sample s)

variable {h L}
variable {cash : h.Bank} (c : (h.camera L cash).Good)
variable {k : (h.film L).price.Recovery} (l : h.OldLens L k)
variable (hv : IsOpen V) (m : h.Mounted d) (hd : d.Valid)

include c l hv m hd

lemma atom_stroke (hr : r.Good S V) :
    (h.camera L cash).IsAtom k S V
      (fun z => k.map (h.strum L (A := reelRow hd hr) fun _ => Crate.canonical (d.stroke r z))) := by
  let A := reelRow hd hr
  let M : ℝ := r.a * r.blurCost
  choose δ pos close using fun s : ℕ => hr.uniform (1 / (s+1:ℝ)) (by positivity)
  let t := fun s => min (δ s) r.f.radius
  choose kit active valid crates using fun s =>
    pack h L cash hd hr s (m s) (t s) (lt_min (pos s) hr.info.pos) (min_le_right ..)
  refine ⟨_, kit, h.stringLight L (A := A) (d.stroke r) M,
    ⟨c.eyes.mono valid, (even_stroke h hv hd hr).light l hv, ?_⟩,
    .of_forall active, fun _ _ => rfl⟩
  intro v a hv
  let : Nonempty (Crate (B.prime p) (d.base r)) := ⟨Crate.origin ..⟩
  obtain ⟨b, hb⟩ := Film.evChoice (hv.mono fun s hs => crates s _ _ hs.2)
  have tight : h.Tight M (A := A) b := by
    filter_upwards [hb] with s hs
    obtain ⟨good,_,F,_,eq⟩ := hs
    rw [eq]
    exact ⟨good, ReelCase.imprint_mem _ F (blurCost_nonneg hr)⟩
  refine ⟨h.strum L b, ⟨b, ⟨tight,?_⟩, rfl⟩, ?_⟩
  · refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left haze_free)
    filter_upwards [hv,hb] with s hs gs
    obtain ⟨_,_,F,hf,eq⟩ := gs
    rw [eq]
    exact ((close s hd).blur (hr.info.valid hs.1) (min_le_left ..) hf).eval
      (hd.rank_pos hr) (h.sample s)
  · apply Film.Matches.exact
    rw [l.lyre ⟨M,tight⟩]
    exact hb.mono fun _ hs => hs.2.1

lemma atom_mark {A : Row B.R.B} (ha : A.bdl.BoundedSlopes) {y} (hy : d.Mark S V A y) :
    (h.camera L cash).IsAtom k S V
      (fun z => k.map (h.strum L (A := A.asBs ha) fun _ => Crate.canonical (y z))) := by
  cases hy with
  | of_request hr => exact atom_stroke c l hv m hd hr

end

end

theorem harpAtomAPI : HarpAtomAPI where
  mounted_atom c _ l _ _ hv _ m hd _ _ hy :=
    atom_mark c l hv m hd (Row.boundedSlopes_asB _) hy

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp
