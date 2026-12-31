module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Wise
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Step
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Sash
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.ReadOn
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Snip
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fees

/-!
# Affordable rides as meromorphic steps; joint detection on overlapping subcards
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Scale Studio CX CX.Stream

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {R : Type} [Ring R] {J : Type}
  {F : Fabric R (HD I K)}
  {S : Finset (Place ℚ)} {d : Shift (HD I K)}

def pureFees : AddSubmonoid (HD I K) where
  carrier := {r | r.2 = 0}
  zero_mem' := rfl
  add_mem' {a b} (ha : a.2 = 0) (hb : b.2 = 0) := by
    change a.2 + b.2 = 0; rw [ha,hb,zero_add]

@[simp] lemma pure_iff {r : HD I K} : r ∈ pureFees ↔ r.2 = 0 := Iff.rfl

abbrev bus (S : Finset (Place ℚ)) (M : Roll F J) (x y : ℕ) (e : Seam K) :=
  M.move x y (HS.const I e) (toll S x)

structure Seats (S : Finset (Place ℚ)) (F : Fabric R (HD I K))
    (x y : ℕ) (e : Seam K) : Prop where
  strong : Strong pureFees F (edge x y e)
  book (d : Shift (HD I K)) (m) :
    ∃ n r, ∃ f : F.Op F (edge x y e) r,
      f.Relay (depth S y n) ∧ r.2 = 0 ∧ nest S d x n ≤ nest S d x m ∧
      nest S d y n + (r + toll S x) ≤ nest S d x m

variable {M : Roll F J} {x y : ℕ} {e : Seam K}
  (a : Leaf S F J d x) (b : Leaf S F J d y)

open Fabric.Op Path

private lemma lands {n m} (h : nest S d x n ≤ nest S d x m) :
    Lands ((Path.cut F (Set.empty_subset (edge x y e)) 1).pow J)
      (a.val n) ((inc F _ a).val m) := by
  rw [← seq_unit (pow _ _)]
  refine (((cut_runs ..).pow _).lands _).seq ?_
  rw [← funext ((inc F _ a).property h)]
  exact Lands.slot _ h

variable [Fintype J]

abbrev Match (S : Finset (Place ℚ)) (M : Roll F J) (e : Seam K)
    (a : Leaf S F J d x) (b : Leaf S F J d y) :=
  Step pureFees (bus S M x y e) (inc F _ b) (inc F _ a)

section
variable [DecidableEq J]

private lemma leg_iff {r} (n m) (f : F.Op F (edge x y e) r) :
    Leg S M x y e (nest S d x m) f (a.val n) (b.val n) ↔
    ∀ (_ : nest S d x n ≤ nest S d x m)
      (p : nest S d y n + (r + toll S x) ≤ nest S d x m),
      mh (mcomp (bus S M x y e) (diagMatrix J f)) 1 p ((inc F _ b).val n) =
        (inc F (edge x y e) a).val m := by
  unfold Leg
  rw [← mat_diagMatrix, ← mat_mcomp]
  constructor
  · intro leg h p
    exact (leg.eq (lands a h)
      ((((cut_runs ..).pow _).seq (mat_runs _ _ p)).lands _)).symm
  · intro leg _ _ i j
    have h : _ := (add_zero _).symm.le.trans i.le
    have p : nest S d y n + (r + toll S x) ≤ nest S d x m :=
      (add_le_add le_rfl (zero_add _).symm.le).trans j.le
    refine WouldMeet.of (lands a h) ?_ i j
    rw [← leg h p]
    exact ((((cut_runs ..).pow _).seq (mat_runs _ _ p)).lands _)

private lemma same_bus {r n} {f : F.Op F (edge x y e) r}
    (hf : f.Relay (depth S y n)) (flat : r.2 = 0) :
    Same pureFees (bus S M x y e) (mcomp (bus S M x y e) (diagMatrix J f)) :=
  Same.relay_comp _ _ hf rfl (by simp [depth, pike, flat])

end

lemma ride_iff (seats : Seats S F x y e) :
    Ride S M d x y e a.val b.val ↔ Match S M e a b := by
  classical
  constructor
  · intro h m
    obtain ⟨n,_,f,hf,flat,le,p⟩ := seats.book d m
    exact ⟨n,_,_,p,same_bus hf flat,
      (leg_iff ..).mp (h n m f hf flat) le p⟩
  · intro h n m _ f hf flat
    exact (leg_iff ..).mpr fun _ p =>
      Step.eval (nest_anti ..) seats.strong h (same_bus hf flat) p

lemma Seats.feasible (seats : Seats S F x y e) :
    Feasible pureFees (bus S M x y e) (nest S d y) (nest S d x) := by
  classical
  intro m
  obtain ⟨n,_,f,hf,flat,-,p⟩ := seats.book d m
  exact ⟨n,_,_,same_bus hf flat,p⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.REC

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Scale Studio CX CX.Stream
open HB (natScale)

variable {I : Batch}

lemma fee_pico {m n : ℕ} (h : m < n) :
    (natScale : HB I)^m ≪ₚ natScale^n := by
  apply Pico.mono_right _ (pow_le_pow_right₀ HB.natScale_ge_one (show m+1 ≤ n from h))
  rw [pow_succ']
  simpa using HB.one_pico_natScale.mul_right
    (pow_nonneg (HB.natScale_nonneg (I:=I)) m)

section

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R] {J : Type}
  {F : Fabric R (HD I K)}
  {S : Finset (Place ℚ)} {d : Shift (HD I K)}

lemma nest_toll (x m) : nest S d x (m+4) + toll S x ≤ nest S d x m := by
  rw [nest, d.plus]
  apply d.mono
  have h : depth S x m + toll S x ≤ (depth S x (m+4) : HD I K) := by
    rw [depth, toll, ← pike_add]
    exact pike_mono _ _ ((fee_pico (by omega)).add_left (fee_pico (by omega))).le
  simpa using add_le_add_left (neg_le_neg h) (toll S x)

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Type} [Ring R] {J : Type}
  {F : Fabric R (HD I K)}
  {S : Finset (Place ℚ)} {d : Shift (HD I K)}

variable [PaletteAPI K] {p : Panel K} {x y : ℕ} {e : Seam K}

lemma get_seats (h : p.Use F) (xy : x ≠ y) (he : Postcard e) : Seats S F x y e where
  strong _ flat pos := (cardWise (S:=S) h).monic xy he pos flat
  book d m := by
    have monic := (cardWise (S:=S) h).monic xy he (d:=depth S x (m+4))
      (pike_nonneg _ _ (pow_nonneg HB.natScale_nonneg _)) rfl
    have guard : F.Guard (insert (depth S x (m+4)) (edge x y e)) (depth S y (m+5)) := by
      obtain ⟨c,_,_,t,hb,hf⟩ := (he.turn.trial I p.P).familiar
      rw [edge, Set.pair_comm, ← seam_turn, HS.turn_const]
      refine t.dab.spray _ xy.symm (pow_nonneg HB.natScale_nonneg _) ?_ h
      apply Pico.add_left
      · apply (t.dab.share_left hb hf).trans_pico
        simpa using fee_pico (I:=I) (show 0 < m+5+1 by omega)
      · exact (hb.mul_right_one (pow_nonneg HB.natScale_nonneg _)).trans_pico
          (fee_pico (by omega))
    refine ⟨_,_,_,monic.relay_ok guard,by simp [depth, pike],
      nest_anti _ _ _ (by omega),?_⟩
    rw [← add_assoc, nest, d.plus]
    simpa [sub_eq_add_neg] using nest_toll (d:=d) (S:=S) x m

end OAI.NumberTheory.Langlands.BlochKato.TP.REC

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Scale Studio CX CX.Stream

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {R : Type} [Ring R] {J : Type}
  {F : Fabric R (HD I K)}
  {S : Finset (Place ℚ)} {d : Shift (HD I K)}

variable {e f a b : Seam K} {x y : ℕ}

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
lemma hsc_mono : Monotone (HS.const I (K:=K)) :=
  fun _ _ h => ((HS.draw_const ..).le (HS.draw_const ..)).mpr
    (Filter.Eventually.of_forall fun _ _ => h)

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
lemma hsc_pos (he : 0 ≤ e) : 0 ≤ HS.const I e := by simpa using hsc_mono (I:=I) he

abbrev arc (x y : ℕ) (e : Seam K) : HD I K :=
  seam x y (HS.const I e)

lemma arc_pos (he : 0 ≤ e) : 0 ≤ (arc x y e : HD I K) :=
  seam_nonneg (hsc_pos he)

lemma cover_edge (hf : 0 ≤ f) (h : f ≤ e) :
    F.Covers (edge x y e) (edge x y f) :=
  Roll.cover_smaller F _ _ (hsc_mono h) (hsc_pos hf)

lemma arc_guard (he : 0 ≤ e) (a : Seam K) :
    F.Guard (edge x y e) (arc x y (e-a) + arc x y a) := by
  unfold arc
  rw [map_sub, map_sub, sub_add_cancel]
  exact F.guard_mem rfl (arc_pos he)

abbrev Pad (S : Finset (Place ℚ)) (F : Fabric R (HD I K)) (J : Type)
    (d : Shift (HD I K)) (x y : ℕ) (e : Seam K) :=
  Port F J (edge x y e) (nest S d x)

lemma detect_edges (snip : F.Snip S)
    (env : Envoy S x y (HS.const I e) (toll S x))
    (ha : 0 ≤ a) (ae : a ≤ e) (hb : 0 ≤ b) (be : b ≤ e) (gap : Gap a b)
    (ca : F.Covers (edge x y e) (edge x y (e-a)))
    (cb : F.Covers (edge x y e) (edge x y (e-b)))
    {u v : Pad S F J d x y e}
    (h : restrict ca u = restrict ca v) (k : restrict cb u = restrict cb v) : u = v := by
  obtain ⟨_,_,lt,ga,gb⟩ := gap
  obtain ⟨f,hf⟩ := snip _ _ _ _ env _ _ lt
  have he := ha.trans ae
  apply sub_eq_zero.mp
  refine detect (arc_pos (sub_nonneg.mpr be)) (arc_pos (sub_nonneg.mpr ae))
    (arc_pos ha) (arc_pos hb) cb ca (cover_edge ha ae) (cover_edge hb be)
    (arc_guard he _) (arc_guard he _) env.fee_nonneg f ?_ ?_
    (fun m => ⟨_,nest_toll x m⟩) (by rw [map_sub,k,sub_self]) (by rw [map_sub,h,sub_self])
  · apply (hf _ (hsc_pos ha) (hsc_mono ae) _).1
    filter_upwards [(HS.draw_const (I:=I.idx) a).eventually] with n hn i z
    rw [hn]; exact fun h => ga z h.ne'
  · apply (hf _ (hsc_pos hb) (hsc_mono be) _).2
    filter_upwards [(HS.draw_const (I:=I.idx) b).eventually] with n hn i z
    rw [hn]; exact fun h => gb z h.ne'

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
