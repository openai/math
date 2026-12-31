module
public import OAI.NumberTheory.Langlands.BlochKato.Price.Bay.Proceed
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Offers and sharp testing
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Bay

open scoped Ac

variable {O : Type} [CommRing O] {A : Site O}
variable {D : Deck A}

open scoped NNReal

/-- Just multiplicative data for propagating offers. Subadditivity
only needed later to deal with sums. -/
structure Weight (A : Site O) where
  r : A.R → ℝ≥0
  e : r A.e = 1
  t (a b) : r (A.t a b) = r a * r b
  before (a b) : r (a*b) ≤ r a
  after (a b) : r (a*b) ≤ r b

/-- Weight schedule; pay adjacent tariffs, use Holder on composites at each extension.
The final rank has enough minimal factorizations. -/
structure Table (w : Weight A) where
  factor (a : A.R) : ∃ p, A.Obj p ∧ w.r p = w.r a ∧ ∃ b c, b*(p*c) = a
  rate : ℝ → ℝ → Weight A
  obj {p} : A.Obj p → ∀ i j, (rate i j).r p = w.r p
  full (a) : (rate 0 1).r a = w.r a
  holder {t u : ℝ} : 0 < t → t < u → u ≤ 1 → ∀ a b,
    (rate 0 u).r (b*a) ^ u ≤ (rate 0 t).r a ^ t * (rate t u).r b ^ (u-t)

namespace Track

def between (T : Track D) (i j : ℝ) := T.s.filter fun k => i < k ∧ k < j

theorem subdivide (T : Track D) (P : ℝ → ℝ → Prop)
    (adjacent : ∀ {i j}, T.Edge i j → T.between i j = ∅ → P i j)
    (join : ∀ {i m j}, T.Edge i m → m ∈ T.s → T.Edge m j → P i m → P m j → P i j)
    {i j} (e : T.Edge i j) : P i j := by
  induction h : T.between i j using Finset.strongInductionOn generalizing i j with
  | _ s ih =>
    subst s
    rcases Finset.eq_empty_or_nonempty (T.between i j) with ha|⟨m,hm⟩
    · exact adjacent e ha
    obtain ⟨ms,a,b⟩ := Finset.mem_filter.mp hm
    have l : T.Edge i m := ⟨a,e.from_,.inr ms⟩
    have r : T.Edge m j := ⟨b,.inr ms,e.to_⟩
    refine join l ms r (ih _ ?_ l rfl) (ih _ ?_ r rfl)
    all_goals
      refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨_,hm,by simp [between]⟩
      intro k hk
      obtain ⟨k',x,y⟩ := Finset.mem_filter.mp hk
    · exact Finset.mem_filter.mpr ⟨k',x,y.trans b⟩
    · exact Finset.mem_filter.mpr ⟨k',a.trans x,y⟩

variable {w : Weight A}

/-- `bid x c` if offering x at cost c. -/
structure Sale (T : Track D) (f : Table w) where
  bid : T.V → ℝ≥0 → Prop
  all (x) : ∃ c, bid x c
  act {x c} : bid x c → ∀ a, bid (T.act a x) c
  start {x c} : bid x c → ∀ a, bid ((T.start a).val x) c
  mid {x c} : bid x c → ∀ i ∈ T.s, ∀ a, bid ((T.mid i a).val x) c
  t {x y c d} : bid x c → bid y d → bid (T.t x y) (c*d)
  one : bid T.u 1
  adjacent {i j} : T.Edge i j → T.between i j = ∅ → ∀ a,
    bid (T.ticket i j a) ((f.rate i j).r a ^ (j - i))
  bound {x c} : bid x c → (f.rate 0 T.last).r (T.test x) ^ T.last ≤ c

def first_sale (D : Deck A) (t : ℝ) (h : 0 < t) (f : Table w) : Sale (first D t h) f where
  bid x c := (f.rate 0 t).r x ^ t ≤ c
  all _ := ⟨_,le_rfl⟩
  act {x c} hx a := (NNReal.rpow_le_rpow ((f.rate 0 t).after a x) h.le).trans hx
  start {x c} hx a := (NNReal.rpow_le_rpow ((f.rate 0 t).before x a) h.le).trans hx
  mid _ _ e := (Finset.notMem_empty _ e).elim
  t {x y c d} hx hy := by
    rw [show (first D t h).t x y = A.t x y from rfl,(f.rate 0 t).t,NNReal.mul_rpow]
    exact mul_le_mul' hx hy
  one := by change (f.rate 0 t).r A.e ^ t ≤ 1; simp [(f.rate 0 t).e]
  adjacent {i j} e _ a := by
    have hi : i = 0 := e.from_.resolve_right (Finset.notMem_empty _)
    have hj : j = t := e.to_.resolve_right (Finset.notMem_empty _)
    rw [hi,hj,sub_zero]; exact le_rfl
  bound hx := hx

namespace Sale

variable {T : Track D} {f : Table w} (S : T.Sale f)
variable {i j : ℝ} {x : T.V} {c : ℝ≥0}

lemma puts (e : T.Edge i j) (h : S.bid x c) (a) : S.bid ((T.put i a).val x) c := by
  unfold put
  split
  · exact S.start h _
  · rename_i hi
    exact S.mid h _ (e.from_.resolve_left hi) _

lemma gets (e : T.Edge i j) (h : S.bid x c) (a) : S.bid (T.get j a x) c := by
  unfold get
  split
  · exact S.act h _
  · rename_i hj
    exact S.mid h _ (e.to_.resolve_left hj) _

lemma object (L : T.Coherent) (e : T.Edge i j) {p} (hp : A.Obj p) :
    S.bid (T.ticket i j p) (w.r p ^ (j - i)) := by
  refine T.subdivide (fun i j => S.bid (T.ticket i j p) (w.r p ^ (j-i))) ?_ ?_ e
  · intro r s a h
    simpa only [f.obj hp] using S.adjacent a h p
  · intro r s t a m b l g
    rw [← L.cap a m b p hp, ← sub_add_sub_cancel t s,
      NNReal.rpow_add_of_nonneg _ (sub_nonneg.mpr b.lt.le) (sub_nonneg.mpr a.lt.le), mul_comm]
    exact S.puts a (S.gets b (S.mid (S.t l g) _ m _) _) _

theorem ticket (L : T.Coherent) (e : T.Edge i j) (a) : S.bid (T.ticket i j a) (w.r a ^ (j-i)) := by
  obtain ⟨p,hp,d,b,k,rfl⟩ := f.factor a
  rw [← d, ← (L.sells e).get, ← (L.sells e).put]
  exact S.gets e (S.puts e (S.object L e hp) _) _

/-- Path bid after extending: offer a representative using an old bid on its first half
and a weight bound on its second. The total price is the product (with the second
bound exponentiated by the new edge length). -/
def Next (u : ℝ) (z : Break T.toDock) (e : ℝ≥0) : Prop :=
  ∃ (p q r : D.C) (x : Out T.toDock (p ⊗ₒ r)) (y : In (q ⊗ₒ r)) (a b : ℝ≥0),
    box x y = z ∧ S.bid x.val a ∧ (f.rate T.last u).r y.val ≤ b ∧ e = a*b^(u-T.last)

variable {S} {u : ℝ} {z z' : Break T.toDock} {c' : ℝ≥0}

lemma Next.finish (h : S.Next u z c) (v : A.R) : S.Next u (finish v z) c := by
  obtain ⟨_,_,_,_,y,_,_,rfl,hx,hy,e⟩ := h
  exact ⟨_,_,_,_,_,_,_,(finish_box ..).symm,hx,
    ((f.rate T.last u).after v y.val).trans hy,e⟩

lemma Next.far (h : S.Next u z c) (g : Away T.toDock)
    (hg : ∀ {x c}, S.bid x c → S.bid (g.val x) c) :
    S.Next u (far g z) c := by
  obtain ⟨_,_,_,_,_,_,_,rfl,hx,hy,e⟩ := h
  exact ⟨_,_,_,_,_,_,_,(far_box ..).symm,hg hx,hy,e⟩

lemma cost_pre (v : Weight A) {p q : D.C} (g : Mor p q) (y : In q) (hy : v.r y.val ≤ c) :
    v.r (pre g y).val ≤ c := (v.before ..).trans hy

lemma Next.plug (h : S.Next u z c) (o : Opt D) : S.Next u (plug o z) c := by
  obtain ⟨_,_,_,_,_,rfl⟩ := has_shape o
  obtain ⟨_,_,_,_,_,_,_,rfl,hx,hy,e⟩ := h
  refine ⟨_,_,_,_,_,_,_,(plug_box ..).symm,?_,cost_pre _ _ _ hy,e⟩
  rw [post_val]
  exact S.act hx _

lemma Next.weave (h : S.Next u z c) (h' : S.Next u z' c') :
    S.Next u (weave z z') (c * c') := by
  obtain ⟨_,_,_,_,_,a,b,rfl,hx,hy,rfl⟩ := h
  obtain ⟨_,_,_,_,_,a',b',rfl,hx',hy',rfl⟩ := h'
  refine ⟨_,_,_,_,_,a*a',b*b',(weave_box ..).symm,?_,cost_pre _ _ _ ?_,?_⟩
  · rw [post_val]; exact S.act (S.t hx hx') _
  · rw [pair_val,(f.rate T.last u).t]; exact mul_le_mul' hy hy'
  · rw [NNReal.mul_rpow,mul_mul_mul_comm]

lemma Next.bound (h : S.Next u z c) (L : T.Coherent) (lt : T.last < u) (le : u ≤ 1) :
    (f.rate 0 u).r (T.test (erase z)) ^ u ≤ c := by
  obtain ⟨_,_,_,_,_,_,_,rfl,hx,hy,rfl⟩ := h
  rw [erase_box,L.test_act]
  refine (f.holder T.pos lt le ..).trans (mul_le_mul' (S.bound hx) ?_)
  exact NNReal.rpow_le_rpow (((f.rate T.last u).before ..).trans hy) (sub_nonneg.mpr lt.le)

lemma next_plain (u : ℝ) (hx : S.bid x c) (y : A.R) :
    S.Next u (plain _ x y) (c * (f.rate T.last u).r y ^ (u-T.last)) := by
  revert hx
  refine ending x (fun _ v => starting D y (fun _ q => ?_))
  intro h
  rw [plain_flat,flat,LinearMap.compl₁₂_apply]
  refine ⟨_,_,_,_,_,_,_,rfl,?_,cost_pre _ _ _ le_rfl,rfl⟩
  rw [post_val]
  exact S.act h _

lemma next_e (u : ℝ) (hx : S.bid x c) : S.Next u (plain _ x A.e) c := by
  simpa only [(f.rate T.last u).e, NNReal.one_rpow, mul_one] using next_plain u hx A.e

def step (S : T.Sale f) (L : T.Coherent) (lt : T.last < u) (le : u ≤ 1) :
    Sale (T.step lt) f where
  bid := S.Next u
  act h := h.finish
  start h a := h.far (T.start a) (fun x => S.start x a)
  mid h i hi o := by
    rcases (T.split_mid lt).mp hi with rfl|hi
    · rw [T.step_mid_last]
      exact h.plug o
    rw [T.step_mid lt (T.inside hi).2.ne]
    exact h.far (T.mid i o) (fun x => S.mid x i hi o)
  all z := by
    change ∃ _, S.Next _ _ _
    refine atom z (fun _ _ _ x y => ?_)
    obtain ⟨_,h⟩ := S.all x
    exact ⟨_,_,_,_,_,_,_,_,rfl,h,le_rfl,rfl⟩
  t h g := h.weave g
  one := next_e u S.one
  bound h := h.bound L lt le
  adjacent {i j} e adj a := by
    rw [Finset.eq_empty_iff_forall_notMem] at adj
    rcases T.step_edge lt e with ⟨ne,old⟩ | ⟨rfl,ends|rfl⟩
    · rw [T.step_old lt ne]
      refine next_e _ (S.adjacent old (Finset.eq_empty_iff_forall_notMem.mpr ?_) _)
      intro k h
      obtain ⟨m,p⟩ := Finset.mem_filter.mp h
      exact adj k (Finset.mem_filter.mpr ⟨(T.split_mid lt).mpr (.inr m),p⟩)
    · exact False.elim (adj _ (Finset.mem_filter.mpr
        ⟨(T.split_mid lt).mpr (.inl rfl),ends.lt,lt⟩))
    · rw [T.step_end]
      simpa only [one_mul] using next_plain _ S.one a

end Sale

theorem assemble (D : Deck A) (f : Table w) (s : Finset ℝ) (t : ℝ)
    (ht : 0 < t) (le : t ≤ 1) (hs : ∀ i ∈ s, 0 < i ∧ i < t) :
    ∃ T : Track D, T.s = s ∧ T.last = t ∧ T.Coherent ∧ Nonempty (T.Sale f) := by
  induction s using Finset.induction_on_max generalizing t with
  | empty => exact ⟨_,rfl,rfl,coherent_first D t ht,⟨first_sale D t ht f⟩⟩
  | insert a s hi ih =>
    obtain ⟨ha,at'⟩ := hs _ (Finset.mem_insert_self a _)
    obtain ⟨T,rfl,rfl,L,⟨S⟩⟩ := ih a ha (at'.le.trans le) (fun i h =>
      ⟨(hs i (Finset.mem_insert_of_mem h)).1,hi i h⟩)
    exact ⟨T.step at',rfl,rfl,L.step at',⟨S.step L at' le⟩⟩
