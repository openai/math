module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Round
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Protocol.AEP
import Mathlib.Data.Sum.Order


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Joint

open Protocol

variable {S : Type*} {I : Type}

/-- Protocol inequality tested on nonempty assignments.
The weights may have either sign. -/
@[expose] public def Balanced (w : Finset S → ℝ) : Prop :=
  ∀ (I O : Type) [Fintype I] [DecidableEq I] [Fintype O] [LinearOrder O]
    (A : I → Finset S) (B : O → Finset S)
    (X : I → Type) [∀ i, Fintype (X i)] (r : Round A B X),
    (∀ i, (A i).Nonempty) → (∀ o, (B o).Nonempty) → r.Valid w

namespace Copy

variable {X : I → Type} [∀ i, Fintype (X i)]

@[expose] public section

def source (i : I) : Setoid (∀ i, X i) := Setoid.ker fun x => x i

structure Plan (_w : Finset S → ℝ) (A : I → Finset S) (_P : ∀ i, Protocol.Dist (X i)) where
  Step : Type
  [ft : Fintype Step]
  [lo : LinearOrder Step]
  msg : Step → Setoid (∀ i, X i)
  cond : Step → Setoid (∀ i, X i)
  send : Step → Finset S
  recv : Step → Finset S
  ne : ∀ t, (send t).Nonempty
  sub : ∀ t, send t ⊆ recv t
  valid : ∀ t s x z,
    (∀ i, s ∈ A i → x i = z i) →
    (∀ u < t, s ∈ recv u → msg u x z) →
    (s ∈ send t → msg t x z) ∧ (s ∈ recv t → cond t x z)

attribute [instance] Plan.ft Plan.lo

end

namespace Plan

variable {w : Finset S → ℝ} {A : I → Finset S} {P : ∀ i, Protocol.Dist (X i)}
variable (p : Plan w A P)

@[expose] public section

def cost [Fintype I] [DecidableEq I] : ℝ :=
  ∑ t, (w (p.send t) - w (p.recv t)) * (Dist.pi P).fee (p.cond t) (p.msg t)

def Has (s : S) (v : Setoid (∀ i, X i)) : Prop :=
  ∀ x x', (∀ i, s ∈ A i → x i = x' i) →
    (∀ u, s ∈ p.recv u → p.msg u x x') → v x x'

end

namespace Mask

variable {p} {n : ℕ} (b : Typical p.cond p.msg n)

/-- Pads, original strings. -/
def Y : p.Step ⊕ I → Type
  | .inl t => Bits (b.m t)
  | .inr i => Fin n → X i

local instance (i) : Fintype (Y b i) := match i with
  | .inl _ => inferInstanceAs (Fintype (Bits _))
  | .inr _ => inferInstanceAs (Fintype (Fin n → _))

def law (i) : Protocol.Dist (Y b i) := match i with
  | .inl _ => Dist.uniform (Bits _)
  | .inr i => (P i).block n

abbrev State := ∀ i, Y b i

def orig (x : State b) (j : Fin n) (i) : X i := x (.inr i) j
def mask (x : State b) t k := b.encode (orig b x) t k ^^ x (.inl t) k

def output : Unit ⊕ p.Step ⊕ I → Setoid (State b)
  | .inl _ => Setoid.ker fun x => header b.fail (orig b x)
  | .inr (.inl t) => Setoid.ker fun x => mask b x t
  | .inr (.inr i) => Setoid.ker fun x => x (.inr i)

lemma recovery {x z : State b} (e : ∀ o, output b o x z) : x = z := by
  have a (i) : x (.inr i) = z (.inr i) := e (.inr (.inr i))
  have f : orig b x = orig b z := funext fun _ => funext fun i => congrFun (a i) _
  apply funext
  rintro (t|i)
  · have m : mask b x t = mask b z t := e (.inr (.inl t))
    unfold mask at m
    rw [f] at m
    exact funext fun k => Bool.xor_right_inj.mp (congrFun m k)
  · exact a i

variable [LinearOrder I]

local instance : LinearOrder (p.Step ⊕ I) := inferInstanceAs (LinearOrder (Lex _))
local instance : LT (p.Step ⊕ I) := inferInstanceAs (LT (Lex _))
local instance : LinearOrder (Unit ⊕ p.Step ⊕ I) := inferInstanceAs (LinearOrder (Lex _))
local instance : LT (Unit ⊕ p.Step ⊕ I) := inferInstanceAs (LT (Lex _))

def give (p : Plan w A P) := Sum.elim p.recv A
def take (p : Plan w A P) (s₀ : S) (B : I → Finset S) :=
  Sum.elim (fun _ : Unit => ({s₀} : Finset S)) (Sum.elim p.send B)

lemma predict (s₀ : S) (hs₀ : ∀ i, s₀ ∈ A i) (B : I → Finset S)
    (final : ∀ i, ∀ s ∈ B i, p.Has s (source i)) :
    ∀ o, ∀ s ∈ take p s₀ B o, ∀ {x z : State b},
      (∀ i, s ∈ give p i → x i = z i) →
      (∀ u < o, output b u x z) → output b o x z := by
  rintro (_|o) s hs x z know prev
  · obtain rfl : s = s₀ := Finset.mem_singleton.mp hs
    exact congrArg _ (show orig b x = orig b z from
      funext fun j => funext fun i => congrFun (know (.inr i) (hs₀ i)) j)
  have start : header b.fail (orig b x) = header b.fail (orig b z) :=
    prev (.inl ()) (Sum.Lex.inl_lt_inr ..)
  let a := orig b x
  let a' := orig b z
  have seen (j i) (h : s ∈ A i) : a j i = a' j i := congrFun (know (.inr i) h) j
  -- Each intended receiver decodes the previous messages.
  have received (t) (lt : Sum.inl t < o) (h : s ∈ p.recv t) :
      ∀ j, p.msg t (a j) (a' j) := by
    induction t using (wellFounded_lt (α := p.Step)).induction with
    | h t ih =>
      have c (j) : p.cond t (a j) (a' j) :=
        (p.valid t s _ _ (seen j) (fun u l r =>
          ih _ l (lt_trans (c := toLex o) (Sum.Lex.inl_lt_inl_iff.mpr l) lt) r j)).2 h
      apply (b.agree t _ _ start c).mp
      have e : mask b x t = mask b z t :=
        prev _ (Sum.Lex.inr_lt_inr_iff.mpr lt)
      unfold mask at e
      simp only [know (.inl t) h] at e
      exact funext fun k => Bool.xor_left_inj.mp (congrFun e k)
  rcases o with t|i
  · have g (j) := p.valid t s _ _ (seen j)
      (fun u l r => received u (Sum.Lex.inl_lt_inl_iff.mpr l) r j)
    have h := p.sub t hs
    have e := (b.agree t _ _ start (fun j => (g j).2 h)).mpr (fun j => (g j).1 hs)
    change mask b x t = mask b z t
    unfold mask
    simp only [e, know (.inl t) h]
  · exact funext fun j =>
      final i s hs (a j) (a' j) (seen j)
        (fun t r => received t (Sum.Lex.inl_lt_inr ..) r j)

variable [Fintype I]

lemma iid (x : Fin n → ∀ i, X i) :
    (Dist.pi (law b)).pr (fun z => orig b z = x) = ((Dist.pi P).block n).mass x := by
  let Q : ∀ i, Y b i → Prop
    | .inl _ => fun _ => True
    | .inr i => fun a => a = (fun j => x j i)
  have e (z : State b) : orig b z = x ↔ ∀ i, Q i (z i) := by
    refine ⟨?_, fun h => funext (fun j => funext (fun i => congrFun (h (.inr i)) j))⟩
    rintro rfl (_|i)
    · trivial
    · rfl
  rw [Dist.pr_congr _ e, Dist.pr_pi, Fintype.prod_sum_type]
  simp only [Q,Dist.pr_true,Finset.prod_const_one,one_mul,Dist.pr_single]
  change ∏ i, ∏ j, (P i).mass (x j i) = ∏ j, ∏ i, (P i).mass (x j i)
  exact Finset.prod_comm

lemma disclosure : (Dist.pi (law b)).debit (output b) (.inl ()) ≤
    b.allowance (Dist.pi P) _ _ := by
  refine le_trans (Dist.fee_header _ _ _ (orig b)) ?_
  rw [Dist.pr_map _ _ _ (iid b), Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, Real.log_pow, Typical.allowance]

lemma masked (t) :
    (Dist.pi (law b)).debit (output b) (.inr (.inl t)) = b.m t * Real.log 2 := by
  refine (Dist.fee_uniform _ _ (fun x => mask b x t) ?_).trans ?_
  · intro a c
    let flip (x : State b) : State b := Function.update x (.inl t)
      (fun k => x (.inl t) k ^^ (a k ^^ c k))
    have self (x : State b) :
        flip x (.inl t) = (fun k => x (.inl t) k ^^ (a k ^^ c k)) :=
      Function.update_self ..
    have other {i} (x) (h : i ≠ .inl t) : flip x i = x i :=
      Function.update_of_ne h ..
    have inv : Function.Involutive flip := by
      intro x
      funext i
      by_cases h : i = .inl t
      · subst i
        rw [self, self]
        funext k
        simp
      · rw [other _ h, other _ h]
    refine ⟨⟨flip,flip,inv,inv⟩, ?_⟩
    intro x
    change (Dist.pi (law b)).mass (flip x) = _ ∧ _ ∧ (mask b (flip x) t = c ↔ _)
    have didnt : orig b (flip x) = orig b x := by
      funext j i
      exact congrFun (other x (i := .inr i) Sum.inr_ne_inl) j
    refine ⟨?_, ?_, ?_⟩
    · refine Finset.prod_congr rfl (fun i _ => ?_)
      rcases i with u|i
      · rfl
      · rw [other x (i := .inr i) Sum.inr_ne_inl]
    · apply preRead_iff.mpr
      rintro (_|u|i) h
      · exact congrArg _ didnt
      · have ne : (Sum.inl u : _ ⊕ I) ≠ .inl t := fun e =>
          (Sum.Lex.inl_lt_inl_iff.mp (Sum.Lex.inr_lt_inr_iff.mp h)).ne (Sum.inl.inj e)
        change mask b (flip x) u = mask b x u
        unfold mask
        rw [didnt, other x ne]
      · exact other x (i := .inr i) Sum.inr_ne_inl
    · unfold mask
      rw [didnt, self]
      have iff (d e f g : Bool) : (d ^^ (e ^^ (f ^^ g))) = g ↔ (d ^^ e) = f := by
        cases d <;> cases e <;> cases f <;> cases g <;> decide
      simp [funext_iff, iff]
  · simp [Real.log_pow]

lemma bound (p : Plan w A P) (hw : Balanced w) (s₀ : S) (hs₀ : ∀ i, s₀ ∈ A i)
    (B : I → Finset S) (bn : ∀ i, (B i).Nonempty)
    (final : ∀ i, ∀ s ∈ B i, p.Has s (source i)) :
    ∑ i, (w (A i) - w (B i)) * (P i).cost ⊥ ≤ p.cost := by
  have gn : ∀ i, (give p i).Nonempty := by
    rintro (t|i); exact (p.ne t).mono (p.sub t); exact ⟨_, hs₀ i⟩
  have tn : ∀ i, (take p s₀ B i).Nonempty := by
    rintro (_|t|i)
    · exact Finset.singleton_nonempty _
    · exact p.ne t
    · exact bn i
  obtain ⟨K,safe⟩ : ∃ K, ∀ i, 0 ≤ w (take p s₀ B i) + K := by
    simp_rw [← neg_le_iff_add_nonneg']
    obtain ⟨K,h⟩ := (Set.finite_range (fun i => -w (take p s₀ B i))).bddAbove
    exact ⟨_,fun i => h (Set.mem_range_self i)⟩
  refine Typical.rates (Dist.pi P) p.cond p.msg (w {s₀} + K) _
    (fun t => w (p.send t) - w (p.recv t)) ?_
  intro n b
  let r : Round (give p) (take p s₀ B) (Y b) :=
    { P := law b
      y := output b
      inj := recovery b
      predict := predict b s₀ hs₀ B final }
  -- Charge all masks exactly and the final reads at their full original
  -- entropy. Their deficits sum to the disclosure charge: this accounting
  -- is via conservation under constant shift (`Round.valid_shift`).
  have v := (r.valid_shift w K).mpr (hw _ _ _ _ _ r gn tn)
  have pads t : r.credit (.inl t) = b.m t * Real.log 2 :=
    (Dist.uniform_cost (Bits _)).trans (by simp [Real.log_pow])
  have sources i : r.credit (.inr i) = n * (P i).cost ⊥ :=
    (Dist.pi_cost (fun _ : Fin n => P i)).trans (by simp)
  have masks t : r.debit (.inr (.inl t)) = b.m t * Real.log 2 := masked b t
  simp only [Round.Valid, Fintype.sum_sum_type, pads, sources, masks,
    Fintype.sum_unique] at v
  replace v := v.trans (add_le_add
    (mul_le_mul_of_nonneg_left (disclosure b) (safe (.inl ())))
    (add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left
        ((Dist.fee_proj (law b) (.inr i) _).trans_eq (sources i))
        (safe (.inr (.inr i))))))
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm (n : ℝ) (_ - _)]
  simp only [give, take, Sum.elim_inl, Sum.elim_inr] at v
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib] at v ⊢
  linarith only [v]

end Mask

@[expose] public section

instance : Preorder (Plan w A P) where
  le p q := ∀ s v, p.Has s v → q.Has s v
  le_refl _ _ _ := id
  le_trans _ _ _ hp hq s v := (hq s v) ∘ (hp s v)

theorem has_initial {s : S} {i : I} (h : s ∈ A i) : p.Has s (source i) :=
  fun _ _ hx _ => hx _ h

def start (w : Finset S → ℝ) (A : I → Finset S) (P : ∀ i, Protocol.Dist (X i)) : Plan w A P where
  Step := Fin 0
  msg := fun t => Fin.elim0 t
  cond := fun t => Fin.elim0 t
  send := fun t => Fin.elim0 t
  recv := fun t => Fin.elim0 t
  ne := fun t => Fin.elim0 t
  sub := fun t => Fin.elim0 t
  valid := fun t => Fin.elim0 t

variable [Fintype I] [DecidableEq I]

@[simp] theorem cost_start : (start w A P).cost = 0 := by
  simp [cost, start]

theorem send_one [DecidableEq S] {m : Setoid (∀ i, X i)} {B : Finset S} (hne : B.Nonempty)
    (h : ∀ s ∈ B, p.Has s m) (tgt : S)
    (c : Setoid (∀ i, X i)) (g : ∀ s ∈ insert tgt B, p.Has s c) :
    ∃ q ≥ p, q.Has tgt m ∧
      q.cost = p.cost + (w B - w (insert tgt B)) * (Dist.pi P).fee c m := by
  let q : Plan w A P :=
    { Step := p.Step ⊕ Unit
      lo := (inferInstance : LinearOrder (Lex (p.Step ⊕ Unit)))
      msg := Sum.elim p.msg (fun _ => m)
      cond := Sum.elim p.cond (fun _ => c)
      send := Sum.elim p.send (fun _ => B)
      recv := Sum.elim p.recv (fun _ => insert tgt B)
      ne := by rintro (i|i); exact p.ne i; exact hne
      sub := by rintro (i|i); exact p.sub i; exact Finset.subset_insert _ _
      valid := by
        rintro (i|i) s x x' hx hu
        · exact p.valid i s x x' hx (fun j hj =>
            hu (.inl j) (Sum.Lex.inl_lt_inl_iff.mpr hj))
        · have e := fun j => hu (.inl j) (Sum.Lex.inl_lt_inr _ _)
          exact ⟨fun hs => h s hs x x' hx e, fun hs => g s hs x x' hx e⟩ }
  refine ⟨q, ?_, ?_, ?_⟩
  · intro s v hp x x' hx hu
    exact hp x x' hx fun j => hu (.inl j)
  · intro x x' _ hu
    exact hu (.inr ()) (Finset.mem_insert_self ..)
  · simp [cost, q, Fintype.sum_sum_type]

/-- Cost of private copying when there is a controller, a sector seeing
all original inputs. -/
theorem bound_has (hw : Balanced w) (s₀ : S) (hs₀ : ∀ i, s₀ ∈ A i)
    (B : I → Finset S) (bn : ∀ i, (B i).Nonempty)
    (final : ∀ i, ∀ s ∈ B i, p.Has s (source i)) :
    ∑ i, (w (A i) - w (B i)) * (P i).cost ⊥ ≤ p.cost := by
  rename_i dI
  let l : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  obtain rfl : dI = l.toDecidableEq := Subsingleton.elim ..
  exact Mask.bound p hw s₀ hs₀ B bn final

/-- Even after implementing more transmissions, this knowledge can still be
obtained for free. This lets us schedule free transmissions on demand. -/
def Knows (s : S) (m : Setoid (∀ i, X i)) : Prop :=
  ∀ q ≥ p, ∃ r ≥ q, r.cost = q.cost ∧ r.Has s m

theorem Knows.mono {p q : Plan w A P} {s m} (h : p.Knows s m) (hp : p ≤ q) :
    q.Knows s m := fun _ hq => h _ (hp.trans hq)

theorem Has.knows {p : Plan w A P} {s m} (h : p.Has s m) : p.Knows s m :=
  fun q hp => ⟨q, le_rfl, rfl, hp _ _ h⟩

theorem initial {s : S} {i : I} (h : s ∈ A i) : p.Knows s (source i) :=
  (p.has_initial h).knows

theorem realize {J : Type*} [Finite J] {s : J → S} {m : J → Setoid (∀ i, X i)}
    (h : ∀ j, p.Knows (s j) (m j)) :
    ∃ q ≥ p, q.cost = p.cost ∧ ∀ j, q.Has (s j) (m j) := by
  classical
  cases nonempty_fintype J
  suffices ∀ t : Finset J, ∃ q ≥ p, q.cost = p.cost ∧ ∀ j ∈ t, q.Has (s j) (m j) by
    simpa using this Finset.univ
  intro t
  induction t using Finset.induction with
  | empty => exact ⟨p, le_rfl, rfl, by simp⟩
  | @insert j t _ ih =>
    obtain ⟨q, hq, c, d⟩ := ih
    obtain ⟨r, hr, c', d'⟩ := h j q hq
    refine ⟨r, hq.trans hr, c'.trans c, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact d'
    · exact hr _ _ (d _ hi)

/-- Now, knowing a finite family of messages implies knowing any function of them. -/
theorem deduce {J : Type*} [Finite J] {s : S} {m : Setoid (∀ i, X i)} (m' : J → Setoid (∀ i, X i))
    (h : ∀ j, p.Knows s (m' j))
    (hf : ∀ x x', (∀ j, m' j x x') → m x x') :
    p.Knows s m := by
  intro q hp
  obtain ⟨r, hr, c, d⟩ := q.realize (fun j => (h j).mono hp)
  exact ⟨r, hr, c, fun x x' hx hu => hf _ _ (fun j => d j _ _ hx hu)⟩

theorem pay [DecidableEq S] {m : Setoid (∀ i, X i)} {B : Finset S} (hne : B.Nonempty)
    (h : ∀ s ∈ B, p.Knows s m) (tgt : S)
    (e : Setoid (∀ i, X i)) (g : ∀ s ∈ insert tgt B, p.Knows s e) :
    ∃ q ≥ p, q.cost = p.cost + (w B - w (insert tgt B)) * (Dist.pi P).fee e m ∧ q.Has tgt m := by
  obtain ⟨q, hq, c, d⟩ := p.realize (fun j : B => h j.1 j.2)
  obtain ⟨u, hu, uc, ud⟩ := q.realize (fun j : ↥(insert tgt B) => (g j j.2).mono hq)
  obtain ⟨r, hr, d', c'⟩ := u.send_one hne (fun s hs => hu _ _ (d ⟨s, hs⟩)) tgt e
    (fun s hs => ud ⟨s, hs⟩)
  exact ⟨r, hq.trans (hu.trans hr), by rw [c', uc, c], d'⟩

theorem free [DecidableEq S] {m : Setoid (∀ i, X i)} {B : Finset S} (hne : B.Nonempty)
    (h : ∀ s ∈ B, p.Knows s m) (tgt : S) (hf : w (insert tgt B) = w B) :
    p.Knows tgt m := by
  intro q hp
  simpa [hf] using q.pay hne (fun s hs => (h s hs).mono hp) tgt ⊤
    (fun _ _ => Has.knows (fun _ _ _ _ => trivial))

theorem pay_many [DecidableEq S] {J : Type*} [Fintype J]
    {m : J → Setoid (∀ i, X i)} {B : J → Finset S} (hne : ∀ j, (B j).Nonempty)
    (h : ∀ j, ∀ s ∈ B j, p.Knows s (m j)) (tgt : J → S)
    (e : J → Setoid (∀ i, X i))
    (g : ∀ j, ∀ s ∈ insert (tgt j) (B j), p.Knows s (e j)) :
    ∃ q ≥ p, q.cost = p.cost + ∑ j, (w (B j) - w (insert (tgt j) (B j))) *
        (Dist.pi P).fee (e j) (m j) ∧
      ∀ j, q.Knows (tgt j) (m j) := by
  classical
  suffices ∀ t : Finset J, ∃ q ≥ p,
      q.cost = p.cost + ∑ j ∈ t, (w (B j) - w (insert (tgt j) (B j))) *
        (Dist.pi P).fee (e j) (m j) ∧
      ∀ j ∈ t, q.Knows (tgt j) (m j) by
    simpa using this Finset.univ
  intro t
  induction t using Finset.induction with
  | empty => exact ⟨p, le_rfl, by simp⟩
  | @insert j t hj ih =>
    obtain ⟨q, hq, c, d⟩ := ih
    obtain ⟨r, hr, c', d'⟩ := q.pay (hne j) (fun s hs => (h j s hs).mono hq) (tgt j)
      _ (fun s hs => (g j s hs).mono hq)
    refine ⟨r, hq.trans hr, ?_, ?_⟩
    · rw [Finset.sum_insert hj, c', c]; abel
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact d'.knows
    · exact (d _ hi).mono hr

theorem bound (hw : Balanced w) (s₀ : S) (hn : ∀ i, s₀ ∈ A i)
    (B : I → Finset S) (bn : ∀ i, (B i).Nonempty)
    (h : ∀ i, ∀ s ∈ B i, p.Knows s (source i)) :
    ∑ i, (w (A i) - w (B i)) * (P i).cost ⊥ ≤ p.cost := by
  obtain ⟨q, -, c, d⟩ := p.realize (fun a : (Σ i, ↑(B i)) => h a.1 a.2 a.2.property)
  rw [← c]
  exact q.bound_has hw s₀ hn B bn fun i s hs => d ⟨i, s, hs⟩

end
end Plan
end Copy
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Joint
