module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression.Scale


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Ops.Compression

section

variable {R : Type*} [Semiring R]

/-- Finite sums (possibly empty). -/
def Sums (P : R → Prop) (x : R) := x ∈ AddSubmonoid.closure {r | P r}

namespace Sums
variable {P Q S : R → Prop} {x y : R}

lemma term (h : P x) : Sums P x := AddSubmonoid.subset_closure h
lemma zero : Sums P 0 := AddSubmonoid.zero_mem _
lemma add (h : Sums P x) (h' : Sums P y) : Sums P (x+y) :=
  AddSubmonoid.add_mem _ h h'

lemma elim (h : Sums P x) (q0 : Q 0) (add : ∀ x y, Q x → Q y → Q (x+y))
    (cases : ∀ x, P x → Q x) : Q x :=
  AddSubmonoid.closure_induction cases q0 (fun _ _ _ _ => add _ _) h

lemma mono (h : Sums P x) (f : ∀ x, P x → Q x) : Sums Q x :=
  AddSubmonoid.closure_mono (fun _ hx => f _ hx) h

lemma mul (h : Sums P x) (h' : Sums Q y) (f : ∀ x y, P x → Q y → S (x*y)) :
    Sums S (x*y) := by
  refine h.elim (Q := fun x => Sums S (x*y)) (by rw [zero_mul]; exact zero)
    (fun _ _ h g => by rw [add_mul]; exact add h g) fun x hx => ?_
  exact h'.elim (by rw [mul_zero]; exact zero)
    (fun _ _ h g => by rw [mul_add]; exact add h g) fun y hy => term (f x y hx hy)

lemma sum {ι : Type*} {t : Finset ι} {x : ι → R}
    (hx : ∀ i ∈ t, Sums P (x i)) : Sums P (∑ i ∈ t, x i) :=
  AddSubmonoid.sum_mem _ hx

end Sums
end

structure Rules (s : Scale) (K : Type) (R : Type*) where
  Shift : ℝ → (K → ℕ) → R → Prop
  Tiny : R → Prop

structure Ticket (K : Type) (R : Type*) where
  h : ℝ
  w : K → ℕ
  F : ℝ
  x : R
  q : ℕ

variable {s : Scale} {K : Type} {R : Type*}

structure Book (r : Rules s K R) where
  basic : Finset R
  rows : Finset (Ticket K R)

def Ticket.Ok (s : Scale) (a : Ticket K R) : Prop :=
  0 ≤ a.h ∧ 0 ≤ a.F ∧ a.q ≤ s.D ∧ a.q*a.F ≤ (s.t:ℝ)^9

variable {r : Rules s K R} (b : Book r) [CommSemiring R]

inductive Plain : ℝ → (K → ℕ) → ℝ → R → Prop where
  | zero : Plain 0 0 0 0
  | one : Plain 0 0 0 1
  | basic {x} : x ∈ b.basic → Plain 0 0 1 x
  | shift {h w x} : 0 ≤ h → r.Shift h w x → Plain h w 0 x
  | mono {h w F h' w' F' x} : Plain h w F x → h ≤ h' → w ≤ w' → F ≤ F' → Plain h' w' F' x
  | add {h w F x y} : Plain h w F x → Plain h w F y → Plain h w F (x+y)
  | mul {h w F h' w' F' x y} :
      Plain h w F x → Plain h' w' F' y → Plain (h+h') (w+w') (F+F') (x*y)

namespace Book

abbrev Row := ↥b.rows

def Term (h : ℝ) (w : K → ℕ) (F : ℝ) (x : R) : Prop :=
  ∃ (m : Multiset b.Row), ∃ h₀ w₀ F₀ x₀, Plain b h₀ w₀ F₀ x₀ ∧
    h₀ + (m.map (·.val.h)).sum ≤ h ∧
    w₀ + (m.map (·.val.w)).sum ≤ w ∧
    F₀ + (m.map (·.val.F)).sum ≤ F ∧
    x₀ * (m.map (·.val.x)).prod = x

end Book

structure Bid (h : ℝ) (w : K → ℕ) (F : ℝ) (x : R) : Prop where
  nonneg : 0 ≤ h
  budget : 0 ≤ F
  sums : Sums (b.Term h w F) x

variable {b} {h h' : ℝ} {w w' : K → ℕ} {F F' : ℝ} {x y : R}

lemma Plain.nonneg (hx : Plain b h w F x) : 0 ≤ h ∧ 0 ≤ F := by
  induction hx with
  | zero | one | basic => simp
  | shift h => exact ⟨h,le_rfl⟩
  | mono _ h _ f ih => exact ⟨ih.1.trans h,ih.2.trans f⟩
  | add _ _ ih => exact ih
  | mul _ _ ih ih' => exact ⟨add_nonneg ih.1 ih'.1,add_nonneg ih.2 ih'.2⟩

lemma Plain.bid (hx : Plain b h w F x) : Bid b h w F x :=
  ⟨hx.nonneg.1,hx.nonneg.2,.term ⟨0,_,_,_,_,hx,by simp⟩⟩

namespace Bid

lemma zero (hh : 0 ≤ h) (hc : 0 ≤ F) : Bid b h w F 0 := ⟨hh,hc,.zero⟩
lemma one : Bid b 0 0 0 1 := Plain.one.bid
lemma basic (hx : x ∈ b.basic) : Bid b 0 0 1 x := (Plain.basic hx).bid

lemma minted {a : Ticket K R} (ok : a.Ok s) (ha : a ∈ b.rows) :
    Bid b a.h a.w a.F a.x :=
  ⟨ok.1,ok.2.1,.term ⟨{⟨a,ha⟩},_,_,_,_,.one,by simp⟩⟩

lemma mono (hx : Bid b h w F x) (ha : h ≤ h') (hw : w ≤ w') (hc : F ≤ F') :
    Bid b h' w' F' x :=
  ⟨hx.nonneg.trans ha,hx.budget.trans hc,hx.sums.mono fun _ ⟨m,_,_,_,_,p,hh,hi,hf,e⟩ =>
    ⟨m,_,_,_,_,p,hh.trans ha,hi.trans hw,hf.trans hc,e⟩⟩

lemma add (hx : Bid b h w F x) (hy : Bid b h w F y) : Bid b h w F (x+y) :=
  ⟨hx.nonneg,hx.budget,hx.sums.add hy.sums⟩

lemma mul (hx : Bid b h w F x) (hy : Bid b h' w' F' y) :
    Bid b (h+h') (w+w') (F+F') (x*y) := by
  refine ⟨add_nonneg hx.nonneg hy.nonneg,add_nonneg hx.budget hy.budget,
    hx.sums.mul hy.sums ?_⟩
  rintro _ _ ⟨m,_,_,_,_,p,i,j,k,rfl⟩ ⟨m',_,_,_,_,p',i',j',k',rfl⟩
  refine ⟨m+m',_,_,_,_,p.mul p',?_,?_,?_,?_⟩
  · rw [Multiset.map_add,Multiset.sum_add,add_add_add_comm]; exact add_le_add i i'
  · rw [Multiset.map_add,Multiset.sum_add,add_add_add_comm]; exact add_le_add j j'
  · rw [Multiset.map_add,Multiset.sum_add,add_add_add_comm]; exact add_le_add k k'
  · rw [Multiset.map_add,Multiset.prod_add,mul_mul_mul_comm]

lemma pow (hx : Bid b h w F x) (q : ℕ) : Bid b (q*h) (q • w) (q*F) (x^q) := by
  induction q with
  | zero => simpa using (one (b:=b))
  | succ q ih => simpa [add_smul,pow_succ,add_mul] using ih.mul hx

end Bid

namespace Book

variable (b)

def surcharge := ∑ a : b.Row, a.val.q

def Sound : Prop :=
  (∀ x ∈ b.basic, r.Tiny x) ∧ ∀ a ∈ b.rows, a.Ok s ∧ a.x ∈ b.basic

def Rebate (a : Ticket K R) : Prop :=
  Bid b (a.q*a.h) (a.q • a.w) (a.q*a.F-1) (a.x^a.q)

variable {b}

omit [CommSemiring R] in
lemma surcharge_le (hb : b.Sound) : b.surcharge ≤ b.rows.card * s.D := by
  have := Finset.sum_le_card_nsmul (s:=Finset.univ) (f:=fun a : b.Row => a.val.q)
    (n:=s.D) fun a _ => (hb.2 a.val a.property).1.2.2.1
  simpa [surcharge,Row] using this

private lemma bids (hb : b.Sound) (m : Multiset b.Row) :
    Bid b (m.map (·.val.h)).sum (m.map (·.val.w)).sum (m.map (·.val.F)).sum
      (m.map (·.val.x)).prod := by
  induction m using Multiset.induction_on with
  | empty => exact .one
  | cons a m ih => simpa using (Bid.minted (hb.2 _ a.property).1 a.property).mul ih

private lemma pay (hb : b.Sound) (m : Multiset b.Row) :
    Plain b (m.map (·.val.h)).sum (m.map (·.val.w)).sum ((m.map (·.val.F)).sum + m.card)
      (m.map (·.val.x)).prod := by
  induction m using Multiset.induction_on with
  | empty => simpa using (Plain.one (b:=b))
  | cons a m ih =>
    obtain ⟨⟨hh,hF,_⟩,hx⟩ := hb.2 _ a.property
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, Multiset.card_cons,
      Nat.cast_add, Nat.cast_one]
    have p := (Plain.basic hx).mono hh (show 0 ≤ a.val.w from fun _ => Nat.zero_le _) le_rfl
    exact (p.mul ih).mono le_rfl le_rfl (by linarith)

/-- Decode: stop only when no full row is left. -/
lemma decode (hb : b.Sound) (hR : ∀ a ∈ b.rows, b.Rebate a)
    (hx : Bid b h w F x) : Plain b h w (F + b.surcharge) x := by
  classical
  obtain ⟨n,hn⟩ := exists_nat_gt F
  induction n generalizing F x with
  | zero => simp only [Nat.cast_zero] at hn; exact (hn.not_ge hx.budget).elim
  | succ n ih =>
    refine hx.sums.elim (.mono .zero hx.nonneg (fun _ => Nat.zero_le _)
      (add_nonneg hx.budget (Nat.cast_nonneg _))) (fun _ _ => Plain.add) ?_
    rintro _ ⟨m,h₀,w₀,F₀,x₀,p,hh,hw,hF,rfl⟩
    by_cases done : ∀ a : b.Row, m.count a < a.val.q
    · have ht : m.card ≤ b.surcharge := by
        rw [← Multiset.sum_count_eq_card (m:=m) (fun _ _ => Finset.mem_univ _)]
        exact Finset.sum_le_sum (fun a _ => (done a).le)
      exact (p.mul (pay hb m)).mono hh hw (by
        rw [← add_assoc]; exact add_le_add hF (Nat.cast_le.mpr ht))
    obtain ⟨a,ha⟩ := not_forall.mp done
    obtain ⟨t,rfl⟩ := exists_add_of_le (Multiset.le_count_iff_replicate_le.mp (not_lt.mp ha))
    simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
      Multiset.sum_replicate, Multiset.prod_add, Multiset.prod_replicate, nsmul_eq_mul] at hh hw hF ⊢
    have rep := p.bid.mul (Bid.mul (hR _ a.property) (bids hb t))
    have cheap := rep.mono hh hw (F':=F-1) (by linarith)
    exact (ih cheap (by push_cast at hn; linarith)).mono le_rfl le_rfl (by linarith)

end Book
end BSD.P2.Ops.Compression

/-!
## Planning substitution tables

Our construction buys basic generators and substitution rows.
The purchase cost measures the (max of the two) numbers bought.
We also need to verify rebates on these rows. This gives a
compositional mode of argument: each purchase, under some
preconditions, leads to both a result and verification of all
the purchased rows.
-/

namespace BSD.P2.Ops.Compression

open Classical

variable {s : Scale} {K : Type} {R : Type*} {r : Rules s K R}

namespace Book

instance : LE (Book r) := ⟨fun b c => b.basic ⊆ c.basic ∧ b.rows ⊆ c.rows⟩

instance : Preorder (Book r) where
  le_refl _ := ⟨le_rfl,le_rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1,h.2.trans g.2⟩

def Request (b : Book r) (n : ℕ) : Prop :=
  b.basic.card ≤ n ∧ b.rows.card ≤ n ∧ b.Sound

def join (b c : Book r) : Book r := ⟨b.basic ∪ c.basic,b.rows ∪ c.rows⟩

lemma le_join_left {b c : Book r} : b ≤ b.join c :=
  ⟨Finset.subset_union_left,Finset.subset_union_left⟩

lemma le_join_right {b c : Book r} : c ≤ b.join c :=
  ⟨Finset.subset_union_right,Finset.subset_union_right⟩

lemma Request.join {b c : Book r} {m n : ℕ}
    (h : b.Request m) (h' : c.Request n) : (b.join c).Request (m+n) := by
  obtain ⟨u,v,z,p⟩ := h
  obtain ⟨u',v',z',p'⟩ := h'
  refine ⟨(Finset.card_union_le ..).trans (Nat.add_le_add u u'),
    (Finset.card_union_le ..).trans (Nat.add_le_add v v'),
    fun x hx => (Finset.mem_union.mp hx).elim (z _) (z' _),fun a ha => ?_⟩
  rcases Finset.mem_union.mp ha with hb|hc
  · exact ⟨(p a hb).1,Finset.mem_union_left _ (p a hb).2⟩
  · exact ⟨(p' a hc).1,Finset.mem_union_right _ (p' a hc).2⟩

end Book

variable [CommSemiring R]

def Plan (n : ℕ) (p q : Book r → Prop) : Prop :=
  ∃ b : Book r, b.Request n ∧ ∀ c ≥ b, p c → q c ∧ ∀ a ∈ b.rows, c.Rebate a

namespace Plan

variable {m n : ℕ} {p p' q q' : Book r → Prop}

lemma mono (h : Plan m p q) (le : m ≤ n) : Plan n p q :=
  let ⟨b,⟨i,j,e⟩,d⟩ := h
  ⟨b,⟨i.trans le,j.trans le,e⟩,d⟩

lemma free (imp : ∀ c, p c → q c) : Plan n p q :=
  ⟨⟨∅,∅⟩,by simp [Book.Request,Book.Sound],
    fun c _ h => ⟨imp c h,by simp⟩⟩

lemma map (h : Plan n p q) (f : ∀ c, p c → q c → q' c) : Plan n p q' :=
  let ⟨b,rq,d⟩ := h
  ⟨b,rq,fun c hc hp => (d c hc hp).imp_left (f c hp)⟩

lemma pre (h : Plan n p q) (f : ∀ c, p' c → p c) : Plan n p' q :=
  let ⟨b,rq,d⟩ := h
  ⟨b,rq,fun c hc hp => d c hc (f c hp)⟩

lemma anytime (h : Plan n (fun _ => True) q) : Plan n p q :=
  h.pre (fun _ _ => trivial)

lemma cut (h : Plan m p q) (g : Plan n q q') : Plan (m+n) p q' := by
  obtain ⟨b,rq,d⟩ := h
  obtain ⟨b',rq',d'⟩ := g
  refine ⟨b.join b',rq.join rq',fun c hc hp => ?_⟩
  obtain ⟨hq,e⟩ := d c (Book.le_join_left.trans hc) hp
  obtain ⟨hq',e'⟩ := d' c (Book.le_join_right.trans hc) hq
  exact ⟨hq',fun a ha => (Finset.mem_union.mp ha).elim (e a) (e' a)⟩

lemma pair (h : Plan m p q) (g : Plan n p q') : Plan (m+n) p (fun c => q c ∧ q' c) :=
  (h.map (fun _ hp hq => And.intro hp hq)).cut
    ((g.pre (fun _ h => h.1)).map (fun _ h h' => ⟨h.2,h'⟩))

lemma batch {ι : Type*} {t : Finset ι} {u : ι → Book r → Prop}
    (h : ∀ i ∈ t, Plan n p (u i)) :
    Plan (t.card * n) p fun c => ∀ i ∈ t, u i c := by
  induction t using Finset.induction_on with
  | empty => exact free (by simp)
  | @insert i t hi ih =>
    rw [Finset.card_insert_of_notMem hi,add_mul,one_mul]
    refine ((ih (fun j hj => h j (Finset.mem_insert_of_mem hj))).pair
      (h i (Finset.mem_insert_self ..))).map ?_
    rintro c _ ⟨a,b⟩
    simpa using And.intro b a

lemma many {k : ℕ} {u : Fin k → Book r → Prop}
    (h : ∀ i, Plan n p (u i)) :
    Plan (k*n) p fun c => ∀ i, u i c := by
  simpa using (batch (t:=Finset.univ) (fun i _ => h i))

lemma buy {x : R} (hx : r.Tiny x) :
    Plan 1 p fun c => Bid c 0 0 1 x :=
  ⟨⟨{x},∅⟩,by simp [Book.Request,Book.Sound,hx],
    fun c hc _ => ⟨.basic (hc.1 (Finset.mem_singleton_self _)),by simp⟩⟩

/-- Simultaneous validation: assume we can bid at these prices
and show how to rebate each such row. -/
lemma knot {ι : Type*} (t : Finset ι) (a : ι → Ticket K R)
    (ok : ∀ i ∈ t, (a i).Ok s) (tiny : ∀ i ∈ t, r.Tiny (a i).x)
    (h : Plan n (fun c => p c ∧ ∀ i ∈ t, Bid c (a i).h (a i).w (a i).F (a i).x)
      (fun c => ∀ i ∈ t, c.Rebate (a i))) :
    Plan (n+t.card) p fun c => ∀ i ∈ t, Bid c (a i).h (a i).w (a i).F (a i).x := by
  let b : Book r := ⟨t.image (fun i => (a i).x),t.image a⟩
  have hb : b.Request t.card :=
    ⟨Finset.card_image_le,Finset.card_image_le,fun x hx => by
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
        exact tiny i hi,
      fun row hr => by
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
        exact ⟨ok i hi,Finset.mem_image_of_mem _ hi⟩⟩
  obtain ⟨d,hd,step⟩ := h
  refine ⟨d.join b,hd.join hb,fun c hc hp => ?_⟩
  have stock : b ≤ c := Book.le_join_right.trans hc
  have minted (i) (hi : i ∈ t) :=
    Bid.minted (ok i hi) (stock.2 (Finset.mem_image_of_mem a hi))
  obtain ⟨e,g⟩ := step c (Book.le_join_left.trans hc) ⟨hp,minted⟩
  refine ⟨minted,fun row hr => ?_⟩
  rcases Finset.mem_union.mp hr with hd'|hb'
  · exact g row hd'
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb'
  exact e i hi

lemma mint {H F : ℝ} {w : K → ℕ} {x : R}
    (q : ℕ) (ok : Ticket.Ok s (⟨H,w,F,x,q⟩ : Ticket K R)) (tiny : r.Tiny x)
    (h : Plan n p (fun c => Bid c (q*H) (q • w) (q*F-1) (x^q))) :
    Plan (n+1) p fun c => Bid c H w F x := by
  simpa using knot (p:=p) ({()} : Finset Unit) (fun _ => ⟨H,w,F,x,q⟩)
    (fun _ _ => ok) (fun _ _ => tiny)
    ((h.pre (fun _ hp => hp.1)).map (fun _ _ pay _ _ => pay))

lemma run (h : Plan n (fun _ => True) q) :
    ∃ b, b.Request n ∧ q b ∧ ∀ a ∈ b.rows, b.Rebate a :=
  let ⟨b,rq,d⟩ := h
  ⟨b,rq,d b le_rfl trivial⟩

end Plan
end BSD.P2.Ops.Compression

end OAI.NumberTheory.BirchSwinnertonDyer
