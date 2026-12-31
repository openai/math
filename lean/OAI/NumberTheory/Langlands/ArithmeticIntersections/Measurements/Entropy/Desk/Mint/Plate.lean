module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Stamp

/-!
# Marker caps

Launching and cashing out marker lanes.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter MeasureTheory NumberField Thin
open scoped Topology ENNReal RealInnerProductSpace
open Real (log exp)

set_option autoImplicit false

namespace Mint

variable {I : Type} (m : Mint I)

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

def mark : Mark I :=
  ⟨two,m.n,m.a,m.root,m.hn,m.ha,m.lt⟩

lemma mark_z (i : I) : m.mark.Z i = m.Z i := by
  rw [Mark.Z,Z,show m.mark.p.val = 2 from rfl,Nat.cast_ofNat];rfl

lemma mark_symbol (i) : m.mark.symbol i = m.slug i := by
  funext
  simp [Mark.symbol,slug,show m.mark.p.val = 2 from rfl,bit,noise,show m.mark.n = m.n from rfl]

def ScaleOK (G : ℝ) := m.mark.Gap (max 1 G)

variable [Fintype I]

def pad (G : ℝ) := ∑ i, m.C.arch * (1/m.a i * (100 * exp (-G)))

variable [VerticalSystem] [SaveAPI] {V : Venue}

section
omit [Fintype I]

variable {L : Type} [Finite L] [Nonempty L]

def ticket (e : ℝ) : Ticket where
  o := m.o
  energy := e
  C := m.C
  X := Coin I
  allowed := Set.univ
  P := m.P
  Test := I
  code := m.slug
  a := m.a
  b i := 2*m.a i
  m _ := 1

omit [SaveAPI]

variable {m} {A : Stack V L} {d : Clock} {n : ℕ}

lemma Stamp.on {y} (h : m.Stamp (focus A d) y) (e) :
    (m.ticket e).On A 1 ⟨⟨d,m.o⟩,info y,e⟩ :=
  ⟨one_pos,d,fun _ => y,fun _ => ⟨Set.mem_univ _,h.typed,h.tag⟩,
    by rw [iSup_unique,Nat.cast_one,one_mul]; rfl⟩

lemma Stamps.on (pos : 0 < n) {y : L → Fin n → Coin I} (h : m.Stamps (focus A d) y) (e) :
    (m.ticket e).On A n ⟨⟨d,m.o⟩,info y,n*e⟩ :=
  ⟨pos,d,col y,fun i => ⟨Set.mem_univ _,(h i).typed,(h i).tag⟩, by rw [info_col]; rfl⟩

lemma peel {e a} (h : (m.ticket e).On A n a) (k : a.b.clock = d) :
    ∃ y : L → Fin n → Coin I, m.Stamps (focus A d) y ∧ a = ⟨⟨d,m.o⟩,info y,n*e⟩ := by
  obtain ⟨_,_,y,g,rfl⟩ := h
  cases k
  exact ⟨col y,fun i => ⟨(g i).typed,(g i).tag⟩,by rw [← info_pi]; rfl⟩
end


lemma bounds (T : Teller V) {e} (h : (m.ticket e).Available T) :
    e ≤ m.cap ∧ m.floor e ≤ T.credit (m.ticket e) := by
  have key {ε : ℝ} (he : 0 < ε) :
      e ≤ m.cap ∧ m.floor e ≤ T.credit (m.ticket e) + ε := by
    obtain ⟨_,_,_,_,n,_,p,_,o⟩ := T.open_one h he
    obtain ⟨_,s,k⟩ := peel o rfl
    rw [k] at p
    have pos : 0 < (n:ℝ) := by exact_mod_cast o.1
    exact ⟨le_of_mul_le_mul_left (p.singleton_energy.ge.trans (ceiling s p.till)) pos,
      le_of_mul_le_mul_left (floor_le s p.till p.singleton_energy) pos⟩
  exact ⟨(key one_pos).1, le_of_forall_pos_le_add fun _ he => (key he).2⟩

lemma mint (T : Teller V) (land : m.P.F ∈ V.fields) (acc : T.Access m.P)
    {G} (h : m.ScaleOK G) :
    (m.ticket m.cap).Available T ∧
      T.credit (m.ticket m.cap) ≤ m.base + m.pad G := by
  obtain ⟨r,ha⟩ := acc.marker land m.o m.C m.mark _ h
  let g : Hilt V := ⟨V.ap,m.o,m.C.hood r,m.P,land⟩
  obtain ⟨A,e,p,he,ty,tg⟩ := (m.mark.approved g h).ignite T m.C r ha rfl rfl
  have st : m.Stamp (focus A 0) id := by
    refine ⟨ty,fun w i => ?_⟩
    rw [← m.mark_symbol i]
    exact tg i w
  have eq : e = m.cap := by
    refine le_antisymm (m.bounds T (p.available (st.on _))).1 (le_trans (le_of_eq ?_) he)
    rw [cap,← m.C.hood_arch r]
    exact (m.mark.gain m.P m.o (m.C.hood r)).symm
  subst e
  have h := p.bill (st.on _)
  rw [Nat.cast_one,one_mul] at h
  refine ⟨p.available (st.on _), h.trans ?_⟩
  simp [Hilt.marker,g,m.C.hood_arch,m.mark_z,base,pad,finsum_eq_sum_of_fintype]
  rw [mul_add,← mul_div_assoc]
  refine add_le_add le_rfl ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_comm (100*_)]
  have := m.C.arch_pos
  have := m.ha i
  change _ * ((m.a i)⁻¹ * _) ≤ _
  gcongr
  exact le_max_right _ _

lemma punch {m : Mint I} {L : Type} [Finite L] [Nonempty L] {A : Stack V L}
    {T : Teller V} {d : Clock} {x} {c}
    (p : Till T A ⟨d,m.o⟩ x c)
    {n : ℕ} (pos : 0 < n)
    {f : L → Fin n → Coin I} (s : m.Stamps (focus A d) f) (le : info f ≤ x) {e : ℝ}
    (he : energy A ⟨d,m.o⟩ (info f) = n * e) :
    e ≤ m.cap ∧ ∃ B, Tail A B ⟨d,m.o⟩ x (info f) ∧ Till T B ⟨d,m.o⟩ x (c - n * m.floor e) := by
  obtain ⟨B,u,t,k,q⟩ := p.peel le
  have s' : m.Stamps (focus B u) f := s.keeps k
  rw [he] at q
  obtain ⟨a,b⟩ := m.bounds T (q.head.available (s'.on pos e))
  exact ⟨a,_,t,(q.redeem (s'.on pos e)).till.cost (by gcongr)⟩

end Mint

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
