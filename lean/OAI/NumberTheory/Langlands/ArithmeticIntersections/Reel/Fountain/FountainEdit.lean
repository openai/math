module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Fountain

/-!
# Editing output coordinates in literal matrices

A bounded sequence of changes over a fixed finite extension
is allowed on any of the recognized matrix outputs (including
zero-padding, change of jet coordinates).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Fountain

open Filter
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {X Y Z : Block} {F : Fountain p X Y}
    {S : StudyOf p} {U : Region p} {M : Ink Y Z (Cp p)} {b : ℝ}

/-- Coordinate change on the output. Observation (including blueness)
is unchanged. Entries left-multiplied by M. -/
def edit (F : Fountain p X Y) (M : Ink Y Z (Cp p)) (b : ℝ) : Fountain p X Z where
  toPool := F.toPool
  entry x := (F.entry x).seq M
  cost := b + F.cost

private lemma over {A : Ink X Y (Cp p)} {E} (ha : A.Over E) (hm : M.Over E) :
    (A.seq M).Over E := by
  intro n i j
  rw [Ink.seq,Matrix.mul_apply]
  exact sum_mem fun _ _ => E.mul_mem (hm ..) (ha ..)

private lemma blueSeq {A : Ink X Y (Cp p)} (ha : A.Blue) (hm : M.Blue) :
    (A.seq M).Blue :=
  (ha.and hm).mono fun _ h => over h.1 h.2

private lemma thinEdit (h : F.Thins)
    (hm : M.Blue) (hb : ∀ᶠ n in atTop, Tally n (M n) b) : (F.edit M b).Thins := by
  intro c ε hε
  obtain ⟨δ,pos,hδ⟩ := h (c-b) ε hε
  refine ⟨δ,pos,fun x hx => ?_⟩
  obtain ⟨W,A,small,blue,ha⟩ := hδ x hx
  refine ⟨W,A.seq M,small,blueSeq blue hm,?_⟩
  filter_upwards [ha,hb] with n ha hb y hy d
  obtain ⟨H,hH⟩ := ha y hy d
  refine ⟨H,?_⟩
  simpa only [edit,Ink.seq,Matrix.mul_sub,Matrix.mul_assoc,add_sub_cancel]
    using hb.mul hH

private lemma thinEdit' (h : F.transpose.Thins)
    (hb : ∀ᶠ n in atTop, Tally n (M n) b) : (F.edit M b).transpose.Thins := by
  intro c ε hε
  obtain ⟨δ,pos,hδ⟩ := h (c-b) ε hε
  refine ⟨δ,pos,fun x hx => ?_⟩
  obtain ⟨W,A,small,blue,ha⟩ := hδ x hx
  refine ⟨W,A,small,blue,?_⟩
  filter_upwards [ha,hb] with n ha hb y hy d
  obtain ⟨H,hH⟩ := ha y hy d
  refine ⟨H * (M n)ᵀ,?_⟩
  simpa only [transpose,edit,Ink.seq,Ink.transpose,Matrix.transpose_mul,
    Matrix.sub_mul,Matrix.mul_assoc,sub_add_cancel] using hH.mul hb.transpose

private lemma realizeEdit (h : F.Realizable S U) (hm : M.Blue) :
    (F.edit M b).Realizable S U := by
  intro A sub ha x δ d₀ d₁ y yb yd η he
  filter_upwards [h A sub ha x δ d₀ d₁ y yb yd η he] with n hn L hL
  obtain ⟨t,ht,hr⟩ := hn L hL
  refine ⟨t,ht,fun k i j => ?_,?_⟩
  · simp only [edit,Ink.seq,Matrix.mul_apply]
    exact L.arena.sum fun _ _ => L.arena.mul (L.arena.const _) (hr.reg ..)
  · filter_upwards [hr.over,hm] with E hr hm v hv
    exact ⟨(hr v hv).1,over (hr v hv).2 hm⟩

private lemma turned (h : F.Good S U) : F.transpose.Good S U where
  toClear := h.toClear
  toOn := h.toOn
  nonneg := h.nonneg
  bound := h.bound.mono (fun _ hn x hx => (hn x hx).transpose)
  blue x hx := (h.blue x hx).mono (fun _ hn k i j => hn k j i)
  thins := h.thins_t
  thins_t := h.thins
  realizable A sub ha x δ d₀ d₁ y yb yd η he := by
    filter_upwards [h.realizable A sub ha x δ d₀ d₁ y yb yd η he] with n hn L hL
    obtain ⟨t,ht,hr⟩ := hn L hL
    exact ⟨t,ht,fun k i j => hr.reg k j i,
      hr.over.mono fun _ hr v hv => ⟨(hr v hv).1,fun k i j => (hr v hv).2 k j i⟩⟩

lemma Good.edit (h : F.Good S U) (hm : M.Blue) (hb : ∀ᶠ n in atTop, Tally n (M n) b) (pos : 0 ≤ b) :
    (F.edit M b).Good S U ∧ (F.edit M b).transpose.Good S U :=
  let h' : (F.edit M b).Good S U :=
    ⟨⟨h.toClear,add_nonneg pos h.nonneg,
      (hb.and h.bound).mono (fun _ hn x hx => hn.1.mul (hn.2 x hx)),
      fun x hx => blueSeq (h.blue x hx) hm,
      thinEdit h.thins hm hb,thinEdit' h.thins_t hb⟩,
      h.toOn,realizeEdit h.realizable hm⟩
  ⟨h',turned h'⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Fountain
