module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Song.SongGuests
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Understudy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Sill
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Along
public import OAI.NumberTheory.Langlands.JensenMarks
public import OAI.NumberTheory.Langlands.Jensen.DebtBasic

/-!
# Admit the old shear requests across node samples
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


private lemma embed_tame
    {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {V : Set (BLine K)}
    {C D : Ac.{0}} [Tensor C] [Rows C] [Tensor D] [Rows D] {F : RowFun C D}
    {S : LMS C} {T : LMS D} (e : S.Embedding (T.pull F)) {A} {x : K → S A}
    (hx : Jensen.TameOn V x) :
    Jensen.TameOn (S := T) (A := F.row A) V (fun z => e (x z)) := by
  suffices h : Jensen.TameOn (A := A) V (fun z => e (x z)) from ⟨h.tail,h.small⟩
  constructor
  · simp_rw [← e.map_zero A, understudy_displacement]
    exact hx.tail
  · simp_rw [understudy_displacement]
    exact hx.small

open Arith Measurements _root_.Filter Node Node.Raw BLine Reel Jensen
open scoped Ac PF.PrimeCentral _root_.Topology

variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable [Full B.R] [HaveSun] [VerticalSystem]
variable {E : Finset Nat.Primes} {p : E} {d : Press B} {T : PlaceTower} {a : Archive B}
variable {S : StudyOf p} {V : Region p}

namespace Press.Song

variable (q : d.Song T a p S V)
variable {L : LabelCat B.R.Bs (d.raw E).stack} [L.Law]

variable {X : Node.Station (d.raw E) L} {H : (X.D p).Playback}

open Conservatory

include q in
/-- Old spectator with any required dimension (also for rank normalization). -/
lemma patron (w : PosReal) : ∃ A : Row B.R.Bs, (L.inclR.row A).dim = w.val := by
  have v := q.host.valid p
  let b := (a p).bundle w (Block.length w)
  have k : b.rank = w.val := v.law.rank_eq w (Block.length w)
  let A := (b.row (k.symm ▸ w.prop)).asBs (v.neutral _ _).boundedSlopes
  exact ⟨A,(L.inclR.row_dim A).trans k⟩

theorem shear [PaintAPI] (b : BalconySeat H) {r : Request p} (h : r.Good S V) :
    let val := q.host.valid p
    let pos := val.rank_pos h
    let A := ((a p).row r pos).asBs (val.neutral _ _).boundedSlopes
    let y : Ground p → (B.prime p).Lat A.asB.bdl := (a p).stroke r
    q.Sings H (A := L.inclR.row A)
      (fun z => X.old p (A := A) (y z).pt)
      (fun e z => b.g e (A := A) ((a p).trace r pos (d.spot e) z)) := by
  intro val pos A y
  let w (e) : Ground p → fiber (d.spot e) A := (a p).trace r pos (d.spot e)
  let u (e) z := b.g e (w e z)
  have recv (z) : H.receiver.Rx (X.reg.old A) ((d.raw E).report (A := A) (y z).pt)
        (fun e => u e z) ∧
      (X.D p).d.Rel (X.old p (A := A) (y z).pt) (fun e => u e z) := by
    have eq e : (hall B p).rep (A := A) (y z).pt (d.spot e) = w e z := (y z).rep_pt _
    unfold u
    simp_rw [← eq]
    exact b.listen _ (y z).isScalarBound_pt
  refine ⟨?_, ?_, ?_, fun z => (recv z).2⟩
  · intro e
    refine ⟨embed_tame (b.g e) (x := w e) ?_, ?_, ?_⟩
    · have hw := val.trace_tame h pos (d.spot e) q.hv.isOpen
      exact ⟨hw.tail,hw.small⟩
    · change HarmOn V (fun z => rk (b.g e (w e z)))
      simp_rw [LMS.Embedding.rk_map]
      exact val.trace_harm h pos (d.spot e) q.hv.isOpen
    let x (j) (z : Ground p) := (d.raw E).report (A := A) (y z).pt (seed e j)
    refine ⟨_, ⟨(), X.reg.old A⟩, x, ?_, fun z _ => (recv z).1 e⟩
    apply Jensen.Funded.mark
    · have mark : (a p).Mark S V A.asB y := .of_request h pos
      exact .of_forall fun j =>
        (q.cue (seed e j)).joint.markOn ((q.cue (seed e j)).old A mark)
    let ev j := (d.c.harp (seed e j).ω).pitch
    have δ j z z' : dist (x j z) (x j z') =
        dist ((a p).trace r pos (ev j) z) ((a p).trace r pos (ev j) z') :=
      (q.hr.voice j.2 (seed e j).ω).sample_dist (A := A) _ _
    constructor
    · exact fun _ hz => ⟨V, q.hv.isOpen.mem_nhds hz, |-r.fee - r.fee|,
        .of_forall fun j _ hu _ hv => by
          rw [δ]
          refine (BTMetric.dist_le_of_mem_Icc (val.trace_bound h pos _ hv)
            (val.trace_bound h pos _ hu)).trans ?_
          rw [BTMetric.dist_shift_shift_self, LMS.mass, Real.sqrt_one, one_mul]⟩
    · intro z hz ε hε
      filter_upwards [buds_fronds (h.equicontinuous q.hv.isOpen hz ε hε)] with _ hw
      exact .of_forall fun j => hw.mono fun y hy => by rw [δ]; exact (hy val).eval pos (ev j)
  · refine ⟨|-r.fee - r.fee|, fun e z hz => ?_⟩
    change dist (b.g e (w e z)) 0 ≤ _
    rw [← (b.g e).map_zero A, (b.g e).dist_map]
    have hp := r.fee_nonneg h.info.toClean
    refine (BTMetric.dist_le_of_mem_Icc (val.trace_bound h pos (d.spot e) hz)
      (y := 0) ⟨shift_le _ (neg_nonpos.mpr hp), le_shift _ hp⟩).trans ?_
    rw [BTMetric.dist_shift_shift_self, LMS.mass, Real.sqrt_one, one_mul]
  · intro z hz ε hε
    filter_upwards [h.equicontinuous q.hv.isOpen hz ε hε] with z' hz'
    intro e
    change dist (b.g e (w e z')) (b.g e (w e z)) ≤ _
    rw [(b.g e).dist_map]
    exact (hz' val).eval pos (d.spot e)

end Press.Song
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
