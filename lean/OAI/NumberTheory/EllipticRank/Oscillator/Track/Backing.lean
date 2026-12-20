module
public import OAI.NumberTheory.EllipticRank.Oscillator.Track.Dil
public import OAI.NumberTheory.EllipticRank.Oscillator.Track.Decouple

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Ramp.Track

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}

variable (j : Marker)

@[internal] def Omit : Obj := ★({i // i ≠ j})
instance : HFinite (Omit j) := by standardize; infer_instance

abbrev Others (E : EC.Env) := Omit j ⟶ᵢ Tone E

open Classical in
@[internal] def isolate : HEquiv (Marks E) (Tone E ×ᵢ Others j E) :=
  ★(Equiv.funSplitAt j _)

private theorem info_mod : tiny.Mod (info (Others j E)) := by
  have e : info (Marks E) = info (Tone E) + info (Others j E) := by
    rw [← info_prod]
    standardize
    classical
    rw [Nat.card_congr (Equiv.funSplitAt j _)]
  trop [info_marks_mod E, tone_info E, info_nonneg (Tone E)]

instance : Testable (Others j E) :=
  info_testable (by trop [info_mod (E:=E) j])

@[internal] def incl (i : Omit j) : Marker := ★(i.val)

/-- Thermal cost on remaining lead wires. -/
@[internal] def othersCost (L : Line) (n : ℕˢ) (x : Packet E) (y : Others j E) :=
  hsum fun i : Omit j => pitchCost (L (incl j i)) n (marks x (incl j i)) (y i)

@[local legal] private theorem other_legal (L : Line) (n : ℕˢ) :
    Legal (othersCost (E:=E) j L n) := by
  let f := opack fun p => opack (othersCost (E:=E) j L n p)
  rw [show othersCost (E:=E) j L n = (fun p y => f p y) by funext; standardize; rfl]
  legal

/-- Key reading the remaining leads. -/
@[internal] def backing (L : Line) : Keys E :=
  opack fun n => boil (othersCost j L n)

theorem backing_val (L : Line) (n) :
    backing (E:=E) j L n = boil (othersCost j L n) := by standardize; rfl

theorem backing_ok (L : Line) : Cheap (backing (E:=E) j L) :=
  ⟨by brief,fun n => by rw [rate,backing_val,boil_out]; exact info_mod ..⟩

private theorem shred (i) : incl j i ≠ j := by standardize; exact i.prop

theorem backing_zone (L : Line) :
    Uses (range j 0) (backing (E:=E) j L) := by
  intro n; rw [backing_val]
  refine boil_keyed _ (by legal) fun p q e => ?_
  funext y; apply congrArg hsum; funext i
  rw [← wire_lead, ← wire_lead, (listens _).mp e _ (stays_lead _ _ (shred j i))]

theorem backing_same {L K : Line} (h : ∀ i, i ≠ j → L i = K i) :
    backing (E:=E) j L = backing j K := by
  apply arr_ext; intro n; rw [backing_val,backing_val]
  apply congrArg boil; funext p y; apply congrArg hsum; funext i
  rw [h _ (shred j i)]

theorem backing_relates (L : Line) (n) :
    Relates snipS (front (E:=E) (timing L) n)
      ((voice (lead j) (L j) ⋈ backing j L) n) := by
  rw [front_val,jointKeys_val,voice_val,backing_val,boil_prod _ _ (by legal) (by legal)]
  refine boil_equiv _ _ (by legal) (by legal) (isolate j) (fun p y => ?_)
  rw [timing_cost,othersCost]
  standardize
  classical
  rw [FMeasure.eval_count,FMeasure.eval_count]
  rw [show forall (m : ℕ), Fintype.ofFinite (Fin m) = Fin.fintype m from
    fun m => Subsingleton.elim .., show Fintype.ofFinite {i // i ≠ j} =
      (inferInstance : Fintype {i // i ≠ j}) from Subsingleton.elim ..]
  exact Fintype.sum_eq_add_sum_subtype_ne _ j
