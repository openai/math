module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Leaf
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Launch

/-!
# Single till

A till contains one actor; the energy number needn't be specified
as readiness determines it. Allows sequential peeling, cashing in
a ticket for the peeled actor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter Multiset
open scoped Topology
open Thin

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L] [Nonempty L]
  {T : Teller V} {A B : Stack V L} {x y z : Code L} {b : Post} {e c : ℝ}

lemma Budget.reveal (k : Budget A c) (p : Pin A b x) {n} (f : Fresh A b n) :
    Budget (reveal A b x n) c := by
  simpa [Desk.reveal, append] using ((postage_copy b x).afford p f k.sound).budget k

section
variable {m} {l : Load T} {p : Past l m} {r : Root p L}

omit [Nonempty L] in
lemma ink_copy (ok : r.Allows b.clock x) {n} (hn : m ≤ n) :
    Ink (V:=V) m r.code (fun σ => deliver b (copy b x) (σ,σ n)) 0 := by
  convert Ink.post (ok.1.next hn) ok.2 (V := V) using 1
  funext σ
  simp [Post.send]
  rfl

lemma Paid.reveal (k : Paid r A c) (px : Pin A b x) {n} (f : Fresh A b n)
    (ok : r.Allows b.clock x) (hn : m ≤ n) :
    Paid r (reveal A b x n) c := by
  rw [← add_zero c]
  exact k.attach ((postage_copy b x).afford px f k.sound) (ink_copy ok hn)

end

lemma Purse.disclose [SaveAPI] {a : Actor L} {R}
    (p : Purse T A (a ::ₘ R) c) (le : y ≤ a.x) :
    ∀ᶠ n in atTop, Purse T (reveal A a.b y n)
      (launched A a.b y n ::ₘ rest A a y ::ₘ R) c := by
  obtain ⟨m,_,_,_,U,_,k,h,u,g⟩ := p
  rw [cons_add] at h u
  filter_upwards [h.disclose le,h.sound.fresh a.b,eventually_ge_atTop m] with n r f hn
  have hy := le.trans u.head.2
  refine ⟨_,_,_,_,U,_,k.reveal (h.pin.mono le) f ⟨u.head.1,hy⟩ hn,by rwa [cons_add,cons_add],?_,g.more le_append⟩
  rw [cons_add,cons_add]
  exact (u.tail.cons (a := rest A a y) u.head).cons (a := launched A a.b y n) ⟨u.head.1.next hn,hy⟩

lemma Purse.singleton_energy (p : Purse T A {⟨b,x,e⟩} c) : energy A b x = e :=
  Ready.energy (a := ⟨b,x,e⟩) (R := 0) p.ready

def Till (T : Teller V) (A : Stack V L) (b : Post) (x : Code L) (c : ℝ) :=
  Purse T A {⟨b,x,energy A b x⟩} c


lemma Purse.till (p : Purse T A {⟨b,x,e⟩} c) : Till T A b x c := by
  rwa [Till,p.singleton_energy]

structure Tail (A B : Stack V L) (b : Post) (x y : Code L) : Prop where
  le : A ≤ B
  split : energy B b x + energy A b y = energy A b x
  spent (w : View V) : w.Silent (focus B b.clock) b.pole y
  down {z : Code L} : z ≤ x → energy B b z ≤ energy A b z

omit [Nonempty L] in
lemma Tail.focus (k : Tail A B b x y) : focus A b.clock ≤ focus B b.clock :=
  focus_mono k.le _

namespace Till
variable (p : Till T A b x c)
include p

lemma purse : Purse T A {⟨b,x,energy A b x⟩} c := p

lemma nonneg : 0 ≤ c := p.purse.nonneg

lemma cost {c'} (le : c ≤ c') : Till T A b x c' := p.purse.cost le

lemma ready : Ready A (⟨b,x,energy A b x⟩ ::ₘ 0) := p.purse.ready

lemma budget : ∃ k, Budget A k := p.purse.budget

lemma sound : Sound A := p.ready.sound

lemma pin : Pin A b x := p.ready.pin

lemma energy_nonneg : 0 ≤ energy A b x := p.ready.nonneg

lemma back (w : View V) : w.Silent (focus A b.clock) b.pole.rev x := p.ready.back w

lemma exhaust (q) (h : ∀ i, (View.mk q i).Quiet (focus A b.clock) b.pole x) :
    energy A b x = 0 :=
  p.ready.exhaust p.budget.choose_spec q h


lemma peel [SaveAPI] (le : y ≤ x) :
    ∃ (B : Stack V L) (d : Clock), Tail A B b x y ∧
      Keeps (focus A b.clock) (focus B d) id y ∧
      Purse T B (⟨⟨d,b.pole⟩,y,energy A b y⟩ ::ₘ ⟨b,x,energy B b x⟩ ::ₘ 0) c := by
  obtain ⟨n,f,k⟩ := ((p.sound.fresh b).and (p.purse.disclose (R := 0) le)).exists
  let B := reveal A b y n
  have r : Purse T B {⟨b,x,energy A b x - energy A b y⟩} c := k.retire
  refine ⟨B,(b.next n).clock, ⟨le_append,by rw [r.singleton_energy,sub_add_cancel],
    fun _ => (p.pin.mono le).silent,?_⟩, keeps_next f,by rw [r.singleton_energy]; exact k⟩
  intro z lz
  exact (postage_copy b y).reduce p.sound (p.pin.mono le) (p.pin.mono lz) f f


variable [SaveAPI]

lemma reveal (le : y ≤ x) :
    ∃ B, Tail A B b x y ∧ Till T B b x c :=
  let ⟨_,_,r,_,k⟩ := p.peel le
  ⟨_,r,k.retire⟩

lemma sub (le : y ≤ x) :
    ∃ (B : Stack V L) (d : Clock), Keeps (focus A b.clock) (focus B d) id y ∧
      Purse T B {⟨⟨d,b.pole⟩,y,energy A b y⟩} c :=
  let ⟨_,_,_,r,k⟩ := p.peel le
  ⟨_,_,r,k.head⟩

lemma subadd (eq : x = y ⊔ z) :
    energy A b x ≤ energy A b y + energy A b z := by
  obtain ⟨B,r,k⟩ := p.reveal (le_sup_left.trans_eq eq.symm)
  obtain ⟨D,t,g⟩ := k.reveal (le_sup_right.trans_eq eq.symm)
  have exhausted := g.exhaust two (fun i =>
    (((r.spent _).more ((View.mk two i).free t.focus)).sup (t.spent _)).quiet.mono eq.le)
  rw [← r.split,← t.split,exhausted,zero_add,add_comm]
  exact add_le_add le_rfl (r.down (le_sup_right.trans_eq eq.symm))

end Till


open Ridge NumberField

variable [SaveAPI] {r : Leaf} {d : Clock}

variable {n : ℕ}

lemma Till.send (p : Till T A ⟨d,r.o⟩ x c) (hn : 0 < n) {y : L → Fin n → 𝓞 r.P.F}
    (h : r.Written (focus A d) y) (le : info y ≤ x) :
    ∃ (Y : Report) (B : Stack V L),
      r.Has T Y ∧ n * (Y.entropy * r.C.arch) = energy A ⟨d,r.o⟩ (info y) ∧
      Tail A B ⟨d,r.o⟩ x (info y) ∧ Till T B ⟨d,r.o⟩ x (c-n * (Y.height * r.C.arch)) := by
  obtain ⟨B,j,t,k,q⟩ := p.peel le
  have h' : r.Written (focus B j) y := h.keep k
  let e := energy A ⟨d,r.o⟩ (info y) / n
  have eq : ↑n * e = _ := mul_div_cancel₀ _ (by positivity)
  rw [← eq] at q
  have o := h'.on hn e
  refine ⟨r.report T e,B,(Leaf.earned q.head o).1,by rw [r.entropy,eq],t,?_⟩
  rw [r.height]
  exact q.redeem o

lemma Till.one (p : Till T A ⟨d,r.o⟩ x c) (hn : 0 < n) {y : L → Fin n → 𝓞 r.P.F}
    (h : r.Written (focus A d) y) (le : info y ≤ x) :
    ∃ Y : Report, r.Has T Y ∧ n * (Y.entropy * r.C.arch) = energy A ⟨d,r.o⟩ (info y) ∧
      n * (Y.height * r.C.arch) ≤ c := by
  obtain ⟨_,_,g,k,_,q⟩ := p.send hn h le
  exact ⟨_,g,k,sub_nonneg.mp q.nonneg⟩



lemma Leaf.Has.open_till {Y} (h : r.Has T Y) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ (L : Type) (_ : Finite L) (_ : Nonempty L) (A : Stack V L) (d : Clock) (y : L → Fin n → 𝓞 r.P.F),
      r.Written (focus A d) y ∧
      Till T A ⟨d,r.o⟩ (info y) (n * (Y.height * r.C.arch + ε)) ∧
      energy A ⟨d,r.o⟩ (info y) = n * (Y.entropy * r.C.arch) :=
  let ⟨_,hn,_,_,_,_,_,hy,p⟩ := h.unpack he
  ⟨_,hn,_,inferInstance,inferInstance,_,_,_,hy,p.till,p.singleton_energy⟩

lemma Leaf.Has.pair {s : Leaf} {Y Z} (hy : r.Has T Y) (hz : s.Has T Z)
    (eq : s.o = r.o) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ (L : Type) (_ : Finite L) (_ : Nonempty L) (A : Stack V L) (d : Clock)
      (y : L → Fin n → 𝓞 r.P.F) (z : L → Fin n → 𝓞 s.P.F),
      r.Written (focus A d) y ∧ s.Written (focus A d) z ∧
      Till T A ⟨d,r.o⟩ (info y ⊔ info z) (n * (Y.height * r.C.arch + Z.height * s.C.arch + ε)) ∧
      energy A ⟨d,r.o⟩ (info y ⊔ info z) = n * (Y.entropy * r.C.arch) + n * (Z.entropy * s.C.arch) := by
  obtain ⟨_,hn,_,_,_,_,_,p,k⟩ := T.roll_out (t := fun i : Option Unit => i.elim _ (fun _ => _))
    (by rintro (_|_); exact hy.1; exact hz.1) he
  rw [roll_option,roll_single,finsum_eq_sum_of_fintype,Fintype.sum_option,Fintype.sum_unique] at p
  obtain ⟨_,a,h⟩ := r.peel (k none).2 (k none).1
  obtain ⟨_,b,l⟩ := s.peel (k (some ())).2 (k _).1
  rw [eq] at l
  rw [l,h] at p
  have q := p.merge.cost (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add hy.2 hz.2) _) (Nat.cast_nonneg _))
  exact ⟨_,hn,_,inferInstance,inferInstance,_,_,_,_,a,b,q.till,q.singleton_energy⟩

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
