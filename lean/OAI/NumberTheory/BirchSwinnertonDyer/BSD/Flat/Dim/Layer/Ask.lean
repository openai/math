module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Tag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Prim

/-!
## Oracle queries in hardware programs

We build deterministic verifiers in one ambient world type Ω.
A call is one child tag tape, including its flag. It is
simultaneously part of:
* the actual play (all its bits are signals);
* the open external interface of the verification hardware.

`Ask g v Γ c p bill x`: we can learn x, like Pay, but
using at most p tag tapes, of which bill enabled.
More precisely, with the tapes and tests we ensure:

* **Open determinism**: two passing fakes agreeing on input
  and tape values agree on output and all tests.
* **Soundness in closed evaluations**: a passing fake which sees
  valid tapes and agrees with an actual play on input must agree
  on output, tests, *and* tapes.

For composability we allow a combined premise (cf. `TagCond`).
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer

variable {Ω α β I J : Type} [View α] [View β] {g v : ℕ}

/-- Given two fakes, if not agreeing on tape,
the first sees a valid tape and the second is genuine. -/
def TagCond (t : Ω → FlagTape g v) (f h : Fake Ω) : Prop :=
  f.Same h t ∨ ∃ z ω, f.Sees t z ∧ z.Valid ∧ h = .trueAt ω

/-- Context allowing the tape premise. -/
def Info.tag (Γ : Info Ω) (t : I → Ω → FlagTape g v) : Info Ω :=
  ⟨fun f h ↦ Γ.agr f h ∧ ∀ i, TagCond (t i) f h⟩

structure Ask (g v : ℕ) (Γ : Info Ω) (c p : ℕ) (bill : Ω → ℕ)
    (x : Ω → α) : Prop where
  cert :
    ∃ (I : Type) (_ : Fintype I) (t : I → Ω → FlagTape g v),
      Fintype.card I ≤ p ∧
      (∀ i ω, (t i ω).Valid) ∧
      (∀ ω, (∑ i, (t i ω).1.toNat) = bill ω) ∧
      Pay (Γ.tag t) c (fun ω ↦ (x ω, fun i ↦ t i ω))

namespace Ask

variable {Γ : Info Ω} {c d p q : ℕ} {a b : Ω → ℕ}
variable {x : Ω → α} {y : Ω → β}

theorem mono (h : Ask g v Γ c p a x) (l : c ≤ d) (m : p ≤ q) (r : ∀ ω, a ω = b ω) :
    Ask g v Γ d q b x := by
  obtain ⟨I,fi,t,k,v',e,h⟩ := h.cert
  exact ⟨I,fi,t,k.trans m,v',fun ω ↦ (e ω).trans (r ω),h.mono l⟩

theorem pure (h : Pay Γ c x) : Ask g v Γ c 0 (fun _ ↦ 0) x := by
  refine ⟨Empty,inferInstance,Empty.elim,by simp,fun i ↦ i.elim,by simp,?_⟩
  exact (h.extend (by exact fun _ _ z ↦ z.1)).pair (Pay.all fun i ↦ i.elim)

theorem bindWith (h : Ask g v Γ c p a x)
    (k : Ask g v (Γ.with x) d q b y) :
    Ask g v Γ (c+d) (p+q) (fun ω ↦ a ω + b ω) y := by
  obtain ⟨I,fi,t,pi,vi,ei,hi⟩ := h.cert
  obtain ⟨J,fj,u,pj,vj,ej,hj⟩ := k.cert
  let T := Sum.elim t u
  refine ⟨I ⊕ J,inferInstance,T,by simpa using Nat.add_le_add pi pj,?_,?_,?_⟩
  · rintro (i|j)
    · exact vi i
    · exact vj j
  · intro ω
    rw [Fintype.sum_sum_type, ← ei, ← ej]; rfl
  · refine (hi.extend ?_).bind ?_
    · exact fun _ _ z ↦ ⟨z.1,fun i ↦ z.2 (.inl i)⟩
    intro Δ ext hx
    apply Pay.start
    buy hy := hj.extend (Δ := Δ) fun _ _ w ↦
      ⟨⟨(ext w).1, hx.fst.same w⟩,fun j ↦ (ext w).2 (.inr j)⟩
    refine .finish (hy.fst.both (.all ?_)) (by simp)
    rintro (i|j)
    · exact hx.snd.app i
    · exact hy.snd.app j

theorem pi [Fintype I] {δ : I → Type} [∀ i, View (δ i)]
    {z : Ω → ∀ i, δ i} {A : I → Ω → ℕ}
    (h : ∀ i, Ask g v Γ c p (A i) (fun ω ↦ z ω i)) :
    Ask g v Γ (Fintype.card I*c) (Fintype.card I*p) (fun ω ↦ ∑ i, A i ω) z := by
  choose J F t hj vt eqt ht using fun i ↦ (h i).cert
  let T (s : Sigma J) := t s.1 s.2
  refine ⟨Sigma J,inferInstance,T,?_,fun s ↦ vt s.1 s.2,?_,?_⟩
  · rw [Fintype.card_sigma]; simpa using
      Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hj i
  · intro ω
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ ↦ eqt i ω
  · refine (Pay.pi fun i ↦ (ht i).extend ?_).via ?_
    · exact fun _ _ w ↦ ⟨w.1,fun j ↦ w.2 ⟨_,j⟩⟩
    intro f g
    simp only [Fake.same_pi, Fake.same_prod]
    exact fun hs ↦ ⟨fun i ↦ (hs i).1, fun s ↦ (hs s.1).2 s.2⟩

structure Spend (g v : ℕ) (Γ : Info Ω) (ok : ℕ → ℕ → (Ω → ℕ) → Prop)
    (x : Ω → α) : Prop where
  out : ∃ c p a, Ask g v Γ c p a x ∧ ok c p a

theorem start (h : Spend g v Γ (fun d q b ↦ d ≤ c ∧ q ≤ p ∧ ∀ ω, b ω = a ω) x) :
    Ask g v Γ c p a x := by
  obtain ⟨_,_,_,h,l,m,e⟩ := h.out
  exact h.mono l m e

variable {ok : ℕ → ℕ → (Ω → ℕ) → Prop}

theorem Spend.query (h : Ask g v Γ c p a x)
    (k : ∀ Δ : Info Ω, Δ.Extends Γ → Pay Δ 0 x →
      Spend g v Δ (fun d q b ↦ ok (c+d) (p+q) (fun ω ↦ a ω + b ω)) y) :
    Spend g v Γ ok y := by
  obtain ⟨_,_,_,k,e⟩ := (k (Γ.with x) (fun _ _ z ↦ z.1) (.free fun _ _ z ↦ z.2)).out
  exact ⟨_,_,_, h.bindWith k, e⟩

theorem Spend.buy (h : Pay Γ c x)
    (k : ∀ Δ : Info Ω, Δ.Extends Γ → Pay Δ 0 x →
      Spend g v Δ (fun d q b ↦ ok (c+d) q b) y) :
    Spend g v Γ ok y := by
  refine Spend.query (.pure h) ?_
  simpa

theorem Spend.finish (h : Pay Γ c x) (k : ok c 0 (fun _ ↦ 0)) : Spend g v Γ ok x :=
  ⟨_,_,_, .pure h, k⟩

/-- Checks for "if disabled, equal." -/
private theorem guardEqual {on : Ω → Bool} {x y : Ω → α}
    (w : Thin c α) (ok : ∀ ω, on ω = false → x ω = y ω) :
    Checks (3*c) (fun f _ ↦ ∀ a b, f.Sees x a → f.Sees y b → f on = false → a = b)
      (fun f h ↦ f.Same h on ∧ f.Same h x ∧ f.Same h y) := by
  refine Checks.weaken (Honors.ite (x := x) (y := y) on (w.fits _)) ?_
  rintro f h ⟨p,_⟩
  constructor
  · intro a b ha hb ho
    have e := p (false,a,b) (by simpa using And.intro ho (And.intro ha hb))
    change f.Sees (fun ω ↦ if on ω then x ω else y ω) b at e
    have eq : (fun ω ↦ if on ω then x ω else y ω) = x := by
      funext ω; cases h : on ω <;> simp [ok, h]
    rw [eq] at e
    exact ha.unique e
  · simp

abbrev Pos (g : ℕ) := Fin (2^g)

private abbrev Bank (g v : ℕ) := Pos g → BitVec v

private abbrev banks (t : FlagTape g v) : Bank g v × Bank g v := t.2.2

private def idleBanks (t : FlagTape g v) : Bank g v × Bank g v :=
  (fun _ ↦ t.2.send 0, fun _ ↦ t.2.send 0)

private theorem wiredBanks : Wired (banks (g := g) (v := v)) :=
  Wired.id.snd.snd

private theorem wiredIdle : Wired (idleBanks (g := g) (v := v)) :=
  let p : Wired (fun t : FlagTape g v ↦ fun _ : Pos g ↦ t.2.send 0) :=
    .pi fun _ ↦ wiredBanks.fst.app 0
  p.pair p

/-- Even if disabled, enforce transfer for constant data. -/
private theorem guardTape (t : Ω → FlagTape g v)
    (ok : ∀ ω, (t ω).1 = false → banks (t ω) = idleBanks (t ω)) :
    Checks (6*(2^g*v)) (fun f _ ↦ ∀ z, f.Sees t z → z.Valid →
      ∀ i, z.2.recv i = z.2.send (z.2.addr i))
      (fun f h ↦ f.Same h t) := by
  have w : Thin (2^g*v) (Bank g v) :=
    (thinArr _ (Thin.bitVec _)).mono (by simp [Pos])
  refine ((guardEqual (w.prod w) ok).mono ?_).weaken ?_
  · omega
  intro f h hg
  refine ⟨fun z hz hv i ↦ ?_,fun k ↦ ⟨k.map Wired.id.fst,k.map wiredBanks,k.map wiredIdle⟩⟩
  cases e : z.1
  · have w := hg _ _ (hz.map wiredBanks) (hz.map wiredIdle)
      (((f.sees_bool ..).mp (hz.map Wired.id.fst)).trans e)
    change (banks z).2 i = (banks z).1 _
    rw [w]; rfl
  · exact (hv e).2 i

private theorem bit_link
    {enc : α → β} (he : Encodes enc)
    {f : Fake Ω} {ω : Ω} {a : β}
    (h : f.Sees (fun θ ↦ enc (x θ)) a) :
    f.Same (.trueAt ω) x ↔ a = enc (x ω) := by
  constructor
  · intro k
    exact h.unique (show f.Same (.trueAt ω) _ from k.map he.wired)
  · rintro rfl
    exact he.reflects h

variable (σ : Ω → Equiv.Perm (Pos g)) {on : Ω → Bool} {s r : Ω → Pos g → α}

/-- Query, with feedback.

One physical tape. Sends s and receives r (words at all positions);
address permutation σ, recv sees send at that address.
Flag on unless sending a constant array.
To verify knowledge of both message arrays, besides knowing the
address and flag we require a propagation criterion: comparing fake to
actual, if agreement propagates across each individual transfer
(both ways), show agreement on sends.
-/
theorem feedback
    (addr : Pay Γ 0 (fun ω i ↦ σ ω i)) (flag : Pay Γ 0 on)
    (w : Thin v α) (val : ∀ ω i, r ω i = s ω (σ ω i))
    (off : ∀ ω, on ω = false → ∀ i j, s ω i = s ω j)
    (propagate : ∀ ω (f : Fake Ω), Γ.agr f (.trueAt ω) →
      (∀ i, f.Same (.trueAt ω) (fun θ ↦ r θ i) ↔
        f.Same (.trueAt ω) (fun θ ↦ s θ (σ ω i))) →
      f.Same (.trueAt ω) s) :
    Ask g v Γ (6*(2^g*v)) 1 (fun ω ↦ (on ω).toNat) (fun ω ↦ (s ω,r ω)) := by
  obtain ⟨e,he⟩ := encode_vec w
  let t (ω) : FlagTape g v :=
    (on ω,σ ω,fun i ↦ e (s ω i),fun i ↦ e (r ω i))
  let Δ := Γ.tag (fun _ : Unit ↦ t)
  suffices pay : Pay Δ (6*(2^g*v)) t by
    refine ⟨Unit,inferInstance,fun _ ↦ t,by simp,?_,by simp [t], pay.via ?_⟩
    · exact fun _ ω _ ↦ ⟨(σ ω).bijective,fun i ↦ congrArg e (val ω i)⟩
    · intro f h k
      have ks := k.map wiredBanks.fst
      have kr := k.map wiredBanks.snd
      rw [Fake.same_prod, Fake.same_prod, Fake.same_pi, Fake.same_pi, Fake.same_pi]
      exact ⟨⟨fun i ↦ he.reflects (ks.app i), fun i ↦ he.reflects (kr.app i)⟩, fun _ ↦ k⟩
  refine ⟨(guardTape t ?_).weaken ?_⟩
  · intro ω o
    exact Prod.ext
      (funext fun _ ↦ congrArg e (off ω o _ _))
      (funext fun i ↦ congrArg e ((val ω i).trans (off ω o _ _)))
  intro f h hg
  suffices q : Δ.agr f h → f.Same h t from ⟨q,q⟩
  rintro ⟨a,c⟩
  rcases c () with k|⟨z,ω,hz,hv,rfl⟩
  · exact k
  have za : z.2.addr = σ ω := (hz.map Wired.id.snd.fst).unique (addr.same a)
  have rel i : z.2.recv i = z.2.send (σ ω i) := by rw [hg z hz hv, za]
  have link (i) :
      f.Same (.trueAt ω) (fun θ ↦ r θ i) ↔
      f.Same (.trueAt ω) (fun θ ↦ s θ (σ ω i)) := by
    rw [bit_link he (a := z.2.recv i), bit_link he (a := z.2.send (σ ω i)), rel, val]
    · exact (hz.map wiredBanks.fst).app _
    · exact (hz.map wiredBanks.snd).app _
  have hs := propagate ω f a link
  rw [Fake.same_prod, Fake.same_prod, Fake.same_prod]
  refine ⟨flag.same a,addr.same a,?_,?_⟩
  · exact hs.map (Wired.pi fun i ↦ he.wired.comp (Wired.id.app i))
  · rw [Fake.same_pi]
    exact fun i ↦ ((link i).mpr (hs.app _)).map he.wired

theorem map (h : Ask g v Γ c p a x) {u : α → β} (k : Wired u) :
    Ask g v Γ c p a (fun ω ↦ u (x ω)) := by
  obtain ⟨I,fi,t,m,v',e,pay⟩ := h.cert
  exact ⟨I,fi,t,m,v',e,pay.map ((k.comp Wired.id.fst).pair Wired.id.snd)⟩

theorem congr (h : Ask g v Γ c p a x) {x' : Ω → α} (e : ∀ ω, x ω = x' ω) :
    Ask g v Γ c p a x' := funext e ▸ h

/-- Send along one tape, optionally disabling if all same sent. -/
theorem sendIf (addr : Pay Γ 0 (fun ω i ↦ σ ω i)) (flag : Pay Γ 0 on)
    (data : Pay Γ 0 s) (w : Thin v α)
    (off : ∀ ω, on ω = false → ∀ i j, s ω i = s ω j) :
    Ask g v Γ (6*(2^g*v)) 1 (fun ω ↦ (on ω).toNat) (fun ω i ↦ s ω (σ ω i)) :=
  (feedback σ addr flag w (fun _ _ ↦ rfl) off
    (fun _ _ a _ ↦ data.same a)).map Wired.id.snd

theorem send (addr : Pay Γ 0 (fun ω i ↦ σ ω i))
    (data : Pay Γ 0 s) (w : Thin v α) :
    Ask g v Γ (6*(2^g*v)) 1 (fun _ ↦ 1) (fun ω i ↦ s ω (σ ω i)) :=
  sendIf σ addr (.const true) data w (by simp)

end Ask

/-- Like `buy`, but buying an `Ask` result. On `Ask.Spend` goals
both `buy` and `query` work (the former for local results without queries). -/
elab &"query " id:ident " := " t:term : tactic =>
  do refinePurchase (← `(.query $t ?_)) id

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer
