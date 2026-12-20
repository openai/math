module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Split

/-!
# Hidden-pin independence

`PinEmb.Free` says the new columns are linearly independent on
extra coordinates. We characterize this as existence of a reader
for each new pin; i.e. a row on extra coordinates extracting its
coefficient.

We prove preservation and reflection of independence when installing
some displayed pins: for an installation square
(`PinSplit.Square.free_iff`) and for an installation pair
(`PinSplit.Pair.free_iff`). Both are special cases of commuting
squares preserving display anchors and hidden pins.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10

variable {I I' J J' : Type} [Finite I]

theorem row_off (f : I ↪ J) (j : J) (hj : j ∉ Set.range f) :
    QMat.unitRow j * (QMat.select f).adj = 0 := by
  classical
  apply QMat.ext
  intro _ i
  rw [QMat.mul_adj_select_apply, QMat.unitRow_apply, ite_eq_right (fun e => hj ⟨i,e⟩)]
  rfl

theorem row_at (f : I ↪ J) (i : I) :
    QMat.unitRow (f i) * (QMat.select f).adj = QMat.unitRow i := by
  classical
  apply QMat.ext
  intro _ k
  simp [QMat.unitRow_apply]

theorem row_select (f : I ↪ J) (i : I) :
    QMat.unitRow i * QMat.select f = QMat.unitRow (f i) := by
  classical
  apply QMat.ext
  intro _ j
  simp [QMat.select_apply, QMat.unitRow_apply, eq_comm]

namespace PinEmb
variable {P : Pins I} {Q : Pins J} {e : PinEmb P Q}

theorem Free.reads (h : e.Free) (j) (hj : j ∉ Set.range e.pin) :
    ∃ R : QRow J, R * (QMat.select e.anc).adj = 0 ∧ R * Q.mat = QMat.unitRow j := by
  obtain ⟨R, ha,hp⟩ := h
  refine ⟨QMat.unitRow j * R, by rw [QMat.mul_assoc, ha, QMat.mul_zero], ?_⟩
  rw [QMat.mul_assoc, hp, QMat.mul_sub, QMat.mul_one, ← QMat.mul_assoc,
    row_off e.pin j hj, QMat.zero_mul, sub_zero]

theorem free_of_reads (e : PinEmb P Q)
    (h : ∀ j, j ∉ Set.range e.pin →
      ∃ R : QRow J, R * (QMat.select e.anc).adj = 0 ∧ R * Q.mat = QMat.unitRow j) :
    e.Free := by
  have aux : ∀ j : Q.J, ∃ R : QRow J, R * (QMat.select e.anc).adj = 0 ∧
      R * Q.mat = QMat.unitRow j *
        (1 - (QMat.select e.pin).adj * QMat.select e.pin) := by
    intro j
    by_cases hj : j ∈ Set.range e.pin
    · obtain ⟨i,rfl⟩ := hj
      exact ⟨0, QMat.zero_mul _, by
        rw [QMat.zero_mul, QMat.mul_sub, QMat.mul_one, ← QMat.mul_assoc, row_at,
          row_select, sub_self]⟩
    · obtain ⟨R, ha,hp⟩ := h j hj
      exact ⟨R, ha, by
        rw [hp, QMat.mul_sub, QMat.mul_one, ← QMat.mul_assoc, row_off e.pin j hj,
          QMat.zero_mul, sub_zero]⟩
  choose R ha hp using aux
  let T := ∑ j, QMat.unitCol j * R j
  have hT (j : Q.J) : QMat.unitRow j * T = R j := by
    classical
    unfold T
    rw [QMat.mul_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [← QMat.mul_assoc, QMat.unitRow_mul_unitCol_self, QMat.one_mul]
    · intro k _ hk
      rw [← QMat.mul_assoc, QMat.unitRow_mul_unitCol, ite_eq_right hk.symm, QMat.zero_mul]
  refine ⟨T, QMat.ext_row (fun j => ?_), QMat.ext_row (fun j => ?_)⟩
  · rw [← QMat.mul_assoc, hT, ha, QMat.mul_zero]
  · rw [← QMat.mul_assoc, hT, hp]

variable [Finite I'] [Finite J] {P' : Pins I'} {Q' : Pins J'} {e' : PinEmb P' Q'}

/-- Pull back independence, provided hidden pins stay hidden. -/
theorem free_of_square (v : PinEmb P P') (w : PinEmb Q Q')
    (h : e.trans w = v.trans e')
    (out : ∀ j, j ∉ Set.range e.pin → w.pin j ∉ Set.range e'.pin)
    (hf : e'.Free) : e.Free := by
  apply free_of_reads
  intro j hj
  obtain ⟨R, ha, hp⟩ := hf.reads _ (out j hj)
  have hc : w.anc ∘ e.anc = e'.anc ∘ v.anc :=
    congrArg (fun x => (x.anc : I → J')) h
  refine ⟨R * (QMat.select w.anc).adj, ?_, ?_⟩
  · rw [QMat.mul_assoc, ← QMat.adj_mul, QMat.select_mul, hc, ← QMat.select_mul, QMat.adj_mul,
      ← QMat.mul_assoc, ha, QMat.zero_mul]
  · rw [QMat.mul_assoc, ← w.compat, ← QMat.mul_assoc, hp, row_at]

/-- When display anchors and hidden pins match, independence agrees. -/
theorem free_iff_of_square (v : PinEmb P P') (w : PinEmb Q Q')
    (h : e.trans w = v.trans e')
    (ha : Function.Surjective v.anc)
    (out : ∀ j, j ∉ Set.range e.pin → w.pin j ∉ Set.range e'.pin)
    (cv : ∀ j', j' ∈ Set.range w.pin ∨ j' ∈ Set.range e'.pin) :
    e.Free ↔ e'.Free := by
  refine ⟨fun hf => ?_, free_of_square v w h out⟩
  apply free_of_reads
  intro j' hj'
  obtain ⟨j,rfl⟩ := (cv j').resolve_right hj'
  have hj : j ∉ Set.range e.pin := by
    rintro ⟨i,rfl⟩
    exact hj' ⟨_, congrArg (fun x => x.pin i) h.symm⟩
  obtain ⟨R, hr, hp⟩ := hf.reads j hj
  let S := R * QMat.select w.anc
  have hs : S * (QMat.select w.anc).adj = R := by
    rw [show S = R * QMat.select w.anc from rfl, QMat.mul_assoc,
      QMat.select_mul_adj w.anc.injective, QMat.mul_one]
  have hr' : S * (QMat.select e'.anc).adj = 0 := by
    apply QMat.ext
    intro _ i'
    obtain ⟨i,rfl⟩ := ha i'
    rw [QMat.mul_adj_select_apply,
      show e'.anc (v.anc i) = w.anc (e.anc i) from congrArg (fun x => x.anc i) h.symm,
      ← QMat.mul_adj_select_apply, hs, ← QMat.mul_adj_select_apply, hr]
    rfl
  refine ⟨S, hr', QMat.ext fun _ k => ?_⟩
  rcases cv k with ⟨k,rfl⟩ | ⟨i,rfl⟩
  · rw [← QMat.mul_adj_select_apply, ← QMat.mul_adj_select_apply (QMat.unitRow _),
      QMat.mul_assoc, w.compat, ← QMat.mul_assoc, hs, hp, row_at]
  · rw [← QMat.mul_adj_select_apply, ← QMat.mul_adj_select_apply (QMat.unitRow _),
      QMat.mul_assoc, e'.compat, ← QMat.mul_assoc, hr', QMat.zero_mul, row_off _ _ hj']

end PinEmb

namespace PinSplit

variable {P R Q : Pins I}

/-- Install the same extra displayed pins at source and target:
hidden independence is unchanged. -/
theorem free_iff_install (t : PinSplit P R Q)
    [Finite J] {P' : Pins J} {Q' : Pins J'}
    {e : PinEmb P P'} {f : PinEmb Q Q'} (w : PinEmb P' Q')
    (h : e.trans w = t.left.trans f) (hs : Split w.pin (t.right.pin.trans f.pin)) :
    e.Free ↔ f.Free := by
  apply PinEmb.free_iff_of_square t.left w h
  · rw [t.left_anc]
    exact Function.surjective_id
  · rintro j hj ⟨k,hk⟩
    induction k using t.pin.eliminate with
    | left i =>
      have := (congrArg (fun x => x.pin i) h).trans hk
      exact hj ⟨i, w.pin.injective this⟩
    | right i => exact hs.disj j i hk.symm
  · intro k
    rcases hs.cover k with hk | ⟨i,rfl⟩
    · exact .inl hk
    · exact .inr ⟨_,rfl⟩

theorem Pair.free_iff {t : PinSplit P R Q} {α : R.J ↪ ℕ} {c : Ctx P} {d : Ctx Q}
    (j : t.Pair α c d) :
    c.incl.Free ↔ d.incl.Free :=
  t.free_iff_install j.toPinEmb j.comm j.split

namespace Square

variable [Finite J] {P' R' Q' : Pins J} {t : PinSplit P R Q} {t' : PinSplit P' R' Q'}
    {e : PinEmb P P'} {f : PinEmb Q Q'} (p : t.Square t' e f)
include p

theorem split : Split t'.left.pin (t.right.pin.trans f.pin) := by
  constructor
  · intro j i
    change _ ≠ f.pin (t.right.pin i)
    rw [p.full_pin_right]
    exact t'.pin.disj _ _
  · intro k
    rcases t'.pin.cover k with hk | ⟨i',rfl⟩
    · exact .inl hk
    obtain ⟨i,rfl⟩ := p.surj i'
    exact .inr ⟨i,p.full_pin_right i⟩

theorem free_iff : e.Free ↔ f.Free :=
  t.free_iff_install t'.left p.left_full.symm p.split

end Square
end PinSplit
end OAI.NumberTheory.BSD.RADCOM.C10
