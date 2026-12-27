module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Payload
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Typecheck
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Algebra

/-!
# Emitting a plate mixture

From the certificate on histories with the public payload fields, derive an
Easy coefficient tensor for plate outputs that, after contraction with the
plate semantics, gives exactly the sum of payloads over histories.

This is the interface whereby our test-count logic becomes an algebraic
description-cost statement. The tests may admit spurious worlds but when a
summand of plate semantics is nonzero the log certificate recovers an
actual history with matching memory, and gives test agreement, needed
for correctness including multiplicities.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical

/-- A function of input exponent and pins is an easy plate mixture. -/
def AsMixture {p : Params} {P : Type} [Fintype P]
    (f : p.InExp → (P → p.Bundle) → ℚ) : Prop :=
  ∃ (A V : Type) (_ : Fintype A) (_ : Fintype V)
    (lut : Plate.LUT p)
    (cf : p.InExp × p.OutExp × Plate.Typed p A V P → ℚ),
    Fintype.card A * p.q * hpow p.n (15/100) ≤ p.T * p.P ∧
    Fintype.card V ≤ Fintype.card A * p.portCount ∧
    Easy p.compressCost cf ∧
    ∀ (j : p.InExp) (y : P → p.Bundle),
      f j y = ∑ j' : p.OutExp, ∑ pl, cf (j,j',pl) * 2^j'.1 * pl.1.eval lut y

namespace Payload
variable {p : Params} {b : Board} {Ω : Type} {m : Log p Ω} {A B P : Type}
variable {c : ℕ}

def rank {I : Type} [Fintype I] (v : I) := (Fintype.equivFin _ v).val

lemma rank_inj {I : Type} [Fintype I] : Function.Injective (rank (I := I)) :=
  Fin.val_injective.comp (Fintype.equivFin _).injective

variable [Fintype A] [Fintype B] [Fintype P] [Fintype m.V]


variable (g : Payload m A B P)

/-- Fields needed from payload publicly. -/
def visible (ω : Ω) :=
  (g.width ω,
   (fun a i => rank (g.ref ω a i)),
   (fun a i => rank (g.shift ω a i)))

def typed (v : g.Valid) (ω : Ω) : Plate.Typed p (m.V ⊕ A) (m.V ⊕ B) P :=
  ⟨g.plate ω,g.valid ω v⟩

variable {g}

/-- Board and budget feasibility, including variable count
(even in case there are no histories). -/
structure Ready (g : Payload m A B P) (b : Board) (c : ℕ) : Prop where
  valid : g.Valid
  room : PlateRoom p b
  size : PlateSize b (m.V ⊕ A) (m.V ⊕ B) P
  cost : 4 * (c + b.tier 103) ≤ p.compressCost
  vars : Nat.card (m.V ⊕ B) ≤ Nat.card (m.V ⊕ A) * p.portCount

namespace Ready
variable (r : g.Ready b c)

def enc : m.Enc b where
  hdr := logTag m
  var v := rank (some (.inl (.inl v)) : Option ((m.V ⊕ B) ⊕ P))
  lane := rank
  hdr_le h := (Nat.succ_le_of_lt (num_lt h)).trans (r.valid.tags.le.trans r.room.header)
  var_le _ := (Fin.isLt _).le.trans (by obtain ⟨_,_,_⟩ := r.size; board_size)
  lane_le _ := (Fin.isLt _).le.trans (by have := r.room.low; board_size)


/-- Seeing a plate with nonzero weight implies its memory is allowed. -/
lemma allows (f : Fake Ω) (pl : Plate.Typed p (m.V ⊕ A) (m.V ⊕ B) P)
    (h : f.Sees (g.typed r.valid) pl) (y) (x : pl.1.Vars)
    (hn : (∏ a, pl.1.factor g.lut y x a) ≠ 0) :
    m.Allows r.enc f (left pl.1 x) := by
  have fields : f.Sees (fun ω => (g.plate ω).code) pl.1.code :=
    fun q hq => h _ ⟨_,⟨q,hq,rfl⟩,rfl⟩
  simp only [Fake.sees_prod] at fields
  intro v s hs
  obtain ⟨_,hdr,total,addr,shift⟩ := fields
  simp only [Fake.sees_prod] at hs
  have h₁ : pl.1.header (.inl v) = logTag m s.tag :=
    (hdr.app _).unique hs.1
  have h₂ (i) : pl.1.ref (.inl v) i = some (.inl (.inl (s.addr i))) :=
    rank_inj (((addr.app _).app i).unique (hs.2.1.app i))
  have h₃ : pl.1.shift (.inl v) = s.shift :=
    funext fun i => rank_inj (((shift.app _).app i).unique (hs.2.2.app i))
  have nz := Finset.prod_ne_zero_iff.mp hn (.inl v) (Finset.mem_univ _)
  rw [factor_log _ _ _ _ _ s h₁ h₂ h₃] at nz
  obtain ⟨good,sum⟩ := of_not_not (mt (fun h => _root_.ite_eq_right h) nz)
  rw [sum]
  exact ⟨good,total.app (.inl v)⟩


lemma sees_typed (f : Fake Ω) (ω : Ω)
    (ha : m.Allows r.enc f (m.mem ω)) (hs : m.Shows r.enc f ω)
    (h : f.Sees g.visible (g.visible ω)) :
    f.Sees (g.typed r.valid) (g.typed r.valid ω) := by
  suffices fields : f.Sees (fun w => (g.plate w).code) (g.plate ω).code by
    rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩
    exact fields _ hq
  have ht := m.totals_seen r.enc ha hs
  unfold Log.Shows at hs
  simp only [Fake.sees_prod] at h hs ⊢
  refine ⟨(Fake.sees_pi ..).mpr ?_, (Fake.sees_pi ..).mpr ?_, (Fake.sees_pi ..).mpr ?_,
    (Fake.sees_pi ..).mpr ?_, (Fake.sees_pi ..).mpr ?_⟩
  · rintro (v|k)
    · exact f.sees_const (bw p)
    · exact h.1.app k
  · rintro (v|a)
    · exact (hs v).1
    · exact f.sees_const 0
  · rintro (v|a)
    · exact ht v
    · exact f.sees_const (fun _ => 0)
  · rintro (v|a)
    · exact (hs v).2.1
    · exact h.2.1.app a
  · rintro (v|a)
    · exact (hs v).2.2
    · exact h.2.2.app a


omit [Fintype B] [Fintype P] in
include r in
lemma tasks : Fintype.card (m.V ⊕ A) * p.q * hpow p.n (15/100) ≤ p.T * p.P := by
  rw [← Nat.card_eq_fintype_card]
  exact r.valid.tasks

variable {j : Ω → p.InExp} {e : Ω → p.OutExp}

abbrev Output (m : Log p Ω) (A B P : Type) [Fintype A] [Fintype m.V] :=
  p.InExp × p.OutExp × Plate.Typed p (m.V ⊕ A) (m.V ⊕ B) P

private theorem plays
    (h : m.Cert b c j (fun ω => (e ω,g.visible ω))) :
    ∃ (Z : Type) (_ : Fintype Z) (out : Z → Output m A B P) (act : Ω → Z),
      Easy p.compressCost (fun k => ∑ z, if out z = k then 1 else 0) ∧
      (∀ ω, out (act ω) = (j ω,e ω,g.typed r.valid ω)) ∧
      ∀ z y (x : (out z).2.2.val.Vars),
        (∏ a, (out z).2.2.val.factor g.lut y x a) ≠ 0 →
        ∃! ω, act ω = z ∧ left _ x = m.mem ω := by
  obtain ⟨W,hW⟩ := h.tests r.enc
  let key ω : Output m A B P := (j ω,e ω,g.typed r.valid ω)
  have chk := Typecheck.output_check r.room r.size r.tasks
  obtain ⟨Z,fz,out,easy,act,keys,hz⟩ :=
    (hW.and (chk.check key)).complete key (fun _ hf => hf.2)
      (by rw [← Nat.card_eq_fintype_card]; exact chk.card)
  refine ⟨Z, fz,out,act,easy.mono ((by omega : _ ≤ 4 * (c + b.tier 103)).trans r.cost),keys,?_⟩
  intro z y x hn
  obtain ⟨f,⟨sound,_⟩,see,wit⟩ := hz z
  obtain ⟨si,rest⟩ := (Fake.sees_prod ..).mp see
  obtain ⟨se,pl⟩ := (Fake.sees_prod ..).mp rest
  have ha := r.allows f _ pl y x hn
  obtain ⟨ω,hw,mem,shows,both,w⟩ := sound _ si _ ha
  obtain ⟨se',payload⟩ := (Fake.sees_prod ..).mp both
  rw [← mem] at ha
  have pl' := r.sees_typed f ω ha shows payload
  have ho : key ω = out z :=
    Prod.ext hw (Prod.ext (se'.unique se) (pl'.unique pl))
  refine ⟨ω,⟨wit ω ho ⟨w, (show f.Sees key (key ω) by rw [ho]; exact see)⟩,mem.symm⟩,?_⟩
  rintro ω' ⟨ac,me⟩
  exact h.unique (congrArg Prod.fst (show key ω' = key ω by rw [ho,←keys,ac]))
    (me.symm.trans mem.symm)

private theorem distribute {Z : Type} [Fintype Z] [Fintype Ω] (act : Ω → Z)
    {X : Z → Type} [∀ z, Fintype (X z)]
    (s : (z : Z) → X z → ℚ)
    (ok : Ω → (z : Z) → X z → Prop) [∀ ω z, DecidablePred (ok ω z)]
    (uniq : ∀ z x, s z x ≠ 0 → ∃! ω, act ω = z ∧ ok ω z x)
    (w : Z → ℚ) :
    (∑ z, w z * ∑ x, s z x) =
    ∑ ω, w (act ω) * ∑ x, if ok ω (act ω) x then s (act ω) x else 0 := by
  let t ω z x := if act ω = z ∧ ok ω z x then s z x else 0
  have split z x : s z x = ∑ ω, t ω z x := by
    by_cases hs : s z x = 0
    · simp [t,hs]
    obtain ⟨ω,h,u⟩ := uniq z x hs
    rw [Finset.sum_eq_single ω]
    · exact (_root_.ite_eq_left h).symm
    · intro ω' _ ne
      exact _root_.ite_eq_right (mt (u ω') ne)
    · simp
  have st z : w z * (∑ x, s z x) = ∑ ω, w z * ∑ x, t ω z x := by
    simp_rw [split]
    rw [Finset.sum_comm, Finset.mul_sum]
  simp_rw [st]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (act ω)]
  · simp [t]
  · intro z _ ne
    simp [t,Ne.symm ne]
  · simp


private theorem collect {I J K Z : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
    [Fintype J] [Fintype K] [Fintype Z]
    (out : Z → I × J × K) (i : I) (g : J → ℚ) (p : K → ℚ) :
    (∑ j, ∑ k, (∑ z, if out z = (i,j,k) then 1 else 0 : ℚ) * g j * p k) =
      ∑ z, (if (out z).1 = i then g (out z).2.1 else 0) * p (out z).2.2 := by
  simp_rw [Finset.sum_mul]
  conv_lhs =>
    arg 2; ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  obtain ⟨i',j,k⟩ := out z
  by_cases h : i' = i
  · simp [h, ite_mul, ite_and]
  · simp [h]


private lemma eval_fintype {A V P : Type} [Fintype A] [Fintype V]
    (pl : Plate p A V P) (u : Plate.LUT p) (y : P → p.Bundle)
    [Fintype pl.Vars] :
    pl.eval u y = ∑ x, ∏ a, pl.factor u y x a := by
  unfold Plate.eval
  exact congrArg (fun ft : Fintype pl.Vars =>
    Finset.sum ft.elems (fun x => ∏ a, pl.factor u y x a)) (Subsingleton.elim ..)

include r in
theorem emit [Fintype Ω] (h : m.Cert b c j (fun ω => (e ω,g.visible ω))) :
    AsMixture (fun i y => ∑ ω, if j ω = i then 2^(e ω).1 * g.eval ω y else 0) := by
  obtain ⟨Z,fz,out,act,easy,keys,hz⟩ := r.plays h
  refine ⟨_,_,inferInstance,inferInstance,g.lut,_,r.tasks,?_,easy,?_⟩
  · rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
    exact r.vars
  intro i y
  symm
  refine (collect out i (fun j => 2^j.1) (fun k => k.1.eval g.lut y)).trans ?_
  simp_rw [fun z => eval_fintype (out z).2.2.val g.lut y]
  refine (distribute act
    (fun z x => ∏ a, (out z).2.2.val.factor g.lut y x a)
    (fun ω z x => left (out z).2.2.val x = m.mem ω)
    (fun z => hz z y)
    (fun z => if (out z).1 = i then 2^(out z).2.1.val else 0)).trans ?_
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [keys,g.eval_eq ω r.valid.cap,ite_mul,zero_mul]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Payload.Ready
