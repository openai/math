module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Runway

/-!
# Assembling flights: pulse

Make local choices to reproduce each basis vector by flying.
Play through a seat for each piece, combine and trim.

This establishes the pulse and its landing; cost estimates for
the same choices to follow.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns
open P2 P3 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open _root_.CategoryTheory CategoryTheory Limits
open scoped _root_.Matrix



variable {R : Realization} [R.World] {C : SectorRep} {K : Runway}
  (A : Fleet R C K) (L : Launch K) (b : C.ι)

namespace Fleet

abbrev field (y : PlaceOver arch) (a : C.ι) : Notes R L.trial :=
  A.u b L.trial y a

lemma paid (y a) : Paid L.α (A.field L b y a) := (A.flying b).paid _ _ _

def δ (b a : C.ι) : Local arch ℤ := if a = b then 1 else 0

def Quiet (U : Zone arch) (y : PlaceOver arch) : Prop :=
  ∀ a, Silent L.trial.h L.α (scalar _ (flag U) * (A.field L b y a - scalar _ (δ b a)))

lemma quiet (y) : ∃ U, y ∈ U ∧ A.Quiet L b U y := by
  have h (a) : Hush y L.α (A.field L b y a - scalar _ (δ b a)) := by
    have he := (A.flying b).echo L.trial y a
    rw [δ]
    split <;> simp_all only [map_one,map_zero,ite_true,ite_false,Int.cast_one,Int.cast_zero]
  choose U hy e using h
  refine ⟨Finset.univ.inf U, ?_, fun a => (e a).flag_le (Finset.inf_le (Finset.mem_univ a))⟩
  suffices ∀ s : Finset C.ι, y ∈ s.inf U from this _
  intro s
  induction s using Finset.induction with
  | empty => rw [Finset.inf_empty]; trivial
  | insert i s _ ih => rw [Finset.inf_insert]; exact ⟨hy i,ih⟩

structure Routes where
  I : Log.Shape
  U : I → Zone arch
  part : Partition U
  y : I → PlaceOver arch
  quiet (i) : A.Quiet L b (U i) (y i)

lemma exists_routes : Nonempty (Routes A L b) := by
  choose V hv he using A.quiet L b
  obtain ⟨I,U,y,part,hy⟩ := exists_partition (fun y x => x ∈ V y)
    (fun x => ⟨V x,hv x,x,fun _ h => h⟩)
  exact ⟨⟨I,U,part,y,fun i a => (he (y i) a).flag_le (fun _ h => hy i _ h)⟩⟩

def routes := (A.exists_routes L b).some

namespace Routes

variable {A L b} (T : Routes A L b)

def wide : Stream C (R.sWire L.x) ((archBand L.s L.t).obj (R.sWire L.x)) L.pre :=
  Stream.combine (fun i => (L.seat (T.U i)).column
    (A.field L b (T.y i)) (L.funds _) (A.paid _ _ _))

lemma entry (a z) :
    T.wide.entry a z =
      ∑ i, (L.seat (T.U i)).play (R.binary_sWire _) L.pre z (A.field L b (T.y i) a) := rfl

lemma entry_t (a) :
    T.wide.entry a L.t = (if a = b then 𝟙 _ else 0) ≫
      (archBand L.s L.t).move (archBand L.pre L.t) (R.sWire L.x) := by
  rw [T.entry]
  have he (i) :
      (L.seat (T.U i)).play (R.binary_sWire L.x) L.pre L.t (A.field L b (T.y i) a) =
        emit (R.binary_sWire L.x) (archBand L.s L.t) (flag (T.U i) * δ b a) ≫
          (archBand L.s L.t).move (archBand L.pre L.t) (R.sWire L.x) :=
    (L.seat _).play_focus _ (L.funds _) (L.trial.α_nonneg K.nonneg) (A.paid _ _ _ _) _ (T.quiet i a)
  rw [Finset.sum_congr rfl (fun i _ => he i), ← Preadditive.sum_comp, ← map_sum,
    ← Finset.sum_mul, T.part.sum, one_mul, δ]
  split
  · rw [emit_one]
  · rw [map_zero]

lemma lift (p n) (h : pp p n ∣ L.trial.N) :
    ∃ w, (T.wide.trim (R.binary_sWire _) L.s).Lift (L.narrow (pp p n)) p n w := by
  choose w hw using (fun i => (L.seat (T.U i)).column_lift (C := C)
    (A.field L b (T.y i)) (L.funds _) (A.paid _ _ _)
    (L.α_le _) ((A.flying b).files _ _ p n h) (L.wide_high _) (L.β_le _))
  have l : T.wide.Lift (L.wide (pp p n)) p n (fun a => ∑ i, w i a) :=
    Stream.combine_lift _ hw
  have hd := T.wide.delayed_of (R.binary_sWire _) L.pre_le L.valid.le T.entry_t
  exact l.taper (R.binary_sWire _) hd L.pre_le (L.narrow_high _) (L.wide_high _)
    (L.wide_eq _) (L.narrow_width _)

end Routes

def pulse : RawPulse C (R.sWire L.x) L.s L.t where
  col b := (A.routes L b).wide.trim (R.binary_sWire _) L.s
  prefix_id a b := (A.routes L b).wide.trim_entry _ L.pre_le ((A.routes L b).entry_t a)

lemma lands (p : Nat.Primes) (n : ℕ) (h : p.val ^ n ∣ L.N) :
    (A.pulse L).Lands (L.Z + fee K.d L.w p n) p n := by
  rw [← L.narrow_pp]
  exact fun b => (A.routes L b).lift p n (PNat.dvd_iff.mpr h)

end Fleet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns
