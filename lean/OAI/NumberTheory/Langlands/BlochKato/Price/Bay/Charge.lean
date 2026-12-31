module
public import OAI.NumberTheory.Langlands.BlochKato.Price.Bay.Sale
public import OAI.NumberTheory.Langlands.BlochKato.Price.Bay.Line
public import OAI.NumberTheory.Langlands.BlochKato.Price.Kiosk

/-!
# From bids to charges
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Bay

open scoped Ac

variable {O : Type} [CommRing O] {A : Site O}
variable {D : Deck A} {M : Dock D}

open scoped NNReal

/-- Endpoint triangle inequality. -/
structure Weight.Sound (w : Weight A) : Prop where
  zero : w.r 0 = 0
  add (a b) : w.r (a+b) ≤ w.r a + w.r b

lemma Weight.Sound.sum {w : Weight A} (h : w.Sound) {I : Type} (p : Finset I) (f : I → A.R) :
    (w.r (∑ i ∈ p, f i) : ℝ) ≤ ∑ i ∈ p, (w.r (f i) : ℝ) := by
  classical
  induction p using Finset.induction_on with
  | empty => simp [h.zero]
  | @insert i p hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    refine le_trans ?_ (add_le_add le_rfl ih)
    exact_mod_cast h.add _ _

private lemma softs_one {I : Type} [Fintype I] (f : I → ℝ) :
    softs 1 f = ∑ i, f i := by simp [softs]

namespace Track.Sale

variable {T : Track D} (m : Mirror A) (h : T.Coherent)
variable {w : Weight A} {f : Table w} (S : T.Sale f)

def Show (x : T.V) (a : ℝ) := ∃ c : ℝ≥0, S.bid x c ∧ (c : ℝ) = a

def Keep (T : Track D) (w : Weight A) (x : T.V) (a : ℝ) :=
  ∃ b, T.ticket 0 T.last b = x ∧ (w.r b : ℝ) = a

lemma show_nn {x a} (e : S.Show x a) : 0 ≤ a := by
  obtain ⟨_,_,rfl⟩ := e
  exact NNReal.coe_nonneg _

lemma show_t {x y a b} (e : S.Show x a) (f : S.Show y b) : S.Show (T.t x y) (a*b) := by
  obtain ⟨_,e,rfl⟩ := e
  obtain ⟨_,f,rfl⟩ := f
  exact ⟨_,S.t e f,rfl⟩

lemma show_act {x a} (e : S.Show x a) (i : T.land) :
    ∀ b, S.Show ((T.pre m h).act i b x) a := by
  obtain ⟨c,e,rfl⟩ := e
  change ∀ b, S.Show ((T.chair m i).act b x) _
  refine T.cases_chair m ?_ ?_ ?_ i.2
  · exact fun b => ⟨_,S.start e (m.back b),rfl⟩
  · exact fun b => ⟨_,S.act e b,rfl⟩
  · exact fun _ hi b => ⟨_,S.mid e _ hi b,rfl⟩

lemma show_op {x a} (e : S.Show x a) (p) (b) : S.Show ((T.base m h).op p b x) a := by
  induction p using Finset.induction_on with
  | empty => rw [Base.op_empty]; exact e
  | @insert i p hi ih =>
    rw [Base.op_insert _ hi]
    exact S.show_act m h ih i (b i)

lemma show_tag {x a} (e : S.Show x a) (p) (n) : S.Show ((T.pre m h).tag p n x) a := by
  rw [← one_mul a]
  exact S.show_t (S.show_op m h ⟨_,S.one,rfl⟩ _ _) e

include h in
lemma show_ticket {i j} (e : T.Edge i j) (a) :
    S.Show (T.ticket i j a) ((w.r a : ℝ) ^ (j-i)) :=
  ⟨_,S.ticket h e a,NNReal.coe_rpow _ _⟩

lemma show_test (last : T.last = 1) {x a} (e : S.Show x a) :
    (w.r (T.test x) : ℝ) ≤ a := by
  obtain ⟨c,e,rfl⟩ := e
  exact_mod_cast (show w.r _ ≤ c by simpa [last, f.full] using S.bound e)

include h in
lemma show_keep (last : T.last = 1) {x a} (e : Keep T w x a) : S.Show x a := by
  obtain ⟨b,rfl,rfl⟩ := e
  have := S.show_ticket h T.end_edge b
  rwa [sub_zero, show (w.r b : ℝ) ^ T.last = (w.r b : ℝ) by rw [last,Real.rpow_one]] at this

lemma test_bound (last : T.last = 1) (sound : w.Sound) {p x a}
    (e : Offers (T.pre m h) p 1 S.Show x a) :
    (w.r (T.test x) : ℝ) ≤ a := by
  obtain ⟨n,v,c,hv,⟨t,_,b,f⟩,rfl⟩ := e
  have eq : (T.base m h).op t b (∑ i, (T.pre m h).tag p i.val (v i)) = x := f ()
  rw [← eq,map_sum,map_sum,softs_one]
  refine le_trans (sound.sum _ _) (Finset.sum_le_sum fun i _ => ?_)
  exact S.show_test last (S.show_op m h (S.show_tag m h (hv i) p i) t b)

private lemma same (x) : (T.pre m h).Supply T.land x x :=
  ⟨∅,fun _ e => (Finset.notMem_empty _ e).elim,fun _ => 0,fun _ => by rw [Base.op_empty]; rfl⟩

private lemma tag_zero (p x) : (T.pre m h).tag p 0 x = T.t T.u x := by
  have e : Mark.tag p 0 = 0 := by ext; simp [Mark.tag]
  simp only [Pre.tag,e,Pre.label,Pre.mark,Finsupp.support_zero]
  rfl

private lemma offer (p) {x a} (e : S.Show x a) : Offers (T.pre m h) p 1 S.Show x a := by
  refine ⟨1,fun _ => x,fun _ => a,fun _ => e,?_,by simp [softs_one]⟩
  simp only [Fin.sum_univ_one,Fin.val_zero,tag_zero]
  let := T.finite.fintype
  obtain ⟨_,_,l⟩ := (T.tests m h).left x
  exact ⟨_,fun i _ => i.2,_,fun _ => l⟩

lemma kiosk (last : T.last = 1) (sound : w.Sound) :
    Kiosk (T.pre m h) T.finite.toFinset 1 S.Show (Keep T w) where
  full := T.finite.coe_toFinset
  active := ⟨0,T.finite.mem_toFinset.mpr T.gate.2⟩
  width := zero_le_one
  nn := S.show_nn
  times e f := ⟨_,S.show_t e f,same m h _⟩
  cover x := by
    obtain ⟨_,e⟩ := S.all x
    exact ⟨_,S.offer m h _ ⟨_,e,rfl⟩⟩
  unit := ⟨_,(h.sells T.end_edge).unit, by rw [w.e];rfl⟩
  join e f := by
    obtain ⟨x,rfl,rfl⟩ := e
    obtain ⟨y,rfl,rfl⟩ := f
    exact ⟨_,⟨_,(h.sells T.end_edge).t x y,by rw [w.t];rfl⟩,same m h _⟩
  upper e := S.offer m h _ (S.show_keep h last e)
  lower e f := by
    obtain ⟨_,rfl,rfl⟩ := e
    have := S.test_bound m h last sound f
    rwa [h.test_ticket] at this

end Track.Sale

variable {K : Type} [CommRing K] [Algebra O K]
variable {s : Set ℝ} {P : Pre O K s} {m : Mirror A}

/-- The set of labels. -/
structure Stops (s : Set ℝ) : Prop where
  zero : 0 ∈ s
  one : 1 ∈ s
  bounds {i} : i ∈ s → 0 ≤ i ∧ i ≤ 1

namespace Line

variable {L : Line m P} {i j k : s}

lemma Trio.price_le (h : L.Trio i j k) (q : Charge P) {p} (hp : A.Obj p) :
    q.h (L.ticket i k p) ≤ q.h (L.ticket i j p) * q.h (L.ticket j k p) := by
  rw [← h.cap hp, ← q.prod]
  exact (q.act ..).trans ((q.act ..).trans (q.act ..))

/-- Prices promised on an interval. -/
structure Prices (L : Line m P) (q : Charge P) (w : Weight A) (b : ℝ) (i j : s) : Prop where
  bound (x) : q.h (L.ticket i j x) ≤ (w.r x : ℝ) ^ (b * (j.val - i.val))
  exact {p} : A.Obj p → q.h (L.ticket i j p) = (w.r p : ℝ) ^ (b * (j.val - i.val))
  whole : i.val = 0 → j.val = 1 → ∀ x, q.h (L.ticket i j x) = (w.r x : ℝ) ^ b

def Paid (L : Line m P) (q : Charge P) (w : Weight A) (b : ℝ) :=
  ∀ {i j : s}, i < j → L.Prices q w b i j

lemma paid (g : L.Good) (q : Charge P) (w : Weight A) (hs : Stops s)
    (bound : ∀ {i j : s}, i < j → ∀ x, q.h (L.ticket i j x) ≤ (w.r x : ℝ) ^ (j.val - i.val))
    (whole : ∀ x, q.h (L.ticket 0 1 x) = w.r x) :
    L.Paid q w 1 := by
  intro i j e
  refine ⟨fun _ => by rw [one_mul]; exact bound e _, ?_,
          fun hi hj _ => by rw [hi,hj,whole,Real.rpow_one]⟩
  intro p hp
  rw [one_mul]
  rcases (w.r p).coe_nonneg.eq_or_lt with z | pos
  · refine le_antisymm (bound e p) ?_
    rw [← z,Real.zero_rpow (sub_pos.mpr (show i.val < j.val from e)).ne']
    exact q.nn _
  let full (i j : s) := q.h (L.ticket i j p) = (w.r p : ℝ) ^ (j.val - i.val)
  have split {x y z : s} (a : x < y) (b : y < z) (eq : full x z) :
      full x y ∧ full y z := by
    have h := (g.trio a b).price_le q hp
    rw [eq, ← sub_add_sub_cancel _ y.val, Real.rpow_add pos, mul_comm] at h
    constructor
    · refine (bound a p).eq_of_not_lt (fun lt => h.not_gt ?_)
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos lt (bound b p) (q.nn _) (Real.rpow_pos_of_pos pos _)
    · refine (bound b p).eq_of_not_lt (fun lt => h.not_gt ?_)
      rw [mul_comm, mul_comm ((w.r p : ℝ) ^ _)]
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos lt (bound a p) (q.nn _) (Real.rpow_pos_of_pos pos _)
  let a : s := ⟨0,hs.zero⟩
  let b : s := ⟨1,hs.one⟩
  have top : full a b := by simpa [a,b,full] using whole p
  have ai : a ≤ i := (hs.bounds i.2).1
  have shorter : full a j := by
    rcases (show j ≤ b from (hs.bounds j.2).2).eq_or_lt with rfl|jb
    · exact top
    exact (split (ai.trans_lt e) jb top).1
  change full i j
  rcases ai.eq_or_lt with eq|lt
  · rwa [← eq]
  exact (split lt e shorter).2

end Line

theorem finite_line (api : KioskAPI) (D : Deck A) (m : Mirror A) (w : Weight A) (sound : w.Sound)
    (table : Table w) (hs : Stops s) (fin : s.Finite) :
    ∃ (P : Pre O O s) (q : Charge P) (L : Line m P), L.Good ∧ L.Paid q w 1 := by
  obtain ⟨T,mid,last,h,⟨S⟩⟩ := Track.assemble D table
    (fin.toFinset.filter fun i => 0 < i ∧ i < 1) 1 zero_lt_one le_rfl
    (fun _ hi => (Finset.mem_filter.mp hi).2)
  have e : T.land = s := by
    ext i
    simp only [Track.land, Set.mem_ofPred_eq,last,mid,Finset.mem_filter,Set.Finite.mem_toFinset]
    constructor
    · rintro (rfl|rfl|⟨hi,_⟩)
      · exact hs.zero
      · exact hs.one
      · exact hi
    · intro hi
      rcases (hs.bounds hi).1.eq_or_lt with eq|lt
      · exact .inl eq.symm
      exact .inr ((hs.bounds hi).2.eq_or_lt.imp_right (fun gt => ⟨hi,lt,gt⟩))
  subst s
  obtain ⟨q,up,eq⟩ := api _ (S.kiosk m h last sound)
  refine ⟨_,q,_,T.good m h,Line.paid (T.good m h) _ _ hs ?_ ?_⟩
  · exact fun {_ _} lt x => up _ _ (S.show_ticket h (T.edge_of_lt lt) x)
  · intro x
    rw [← last]
    exact eq _ _ ⟨x,rfl,rfl⟩
