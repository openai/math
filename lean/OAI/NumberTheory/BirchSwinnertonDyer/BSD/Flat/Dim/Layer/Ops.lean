module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Pay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Width
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Prim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.BitSeen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Covers
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi

/-!
Basic hardware operations, including counting, multiplexing,
small lookup tables.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer

variable {Ω α β I : Type} [View α] [View β]
  {Γ : Info Ω} {c d e a b : ℕ}

namespace Pay

section
variable {x : Ω → α} {y : Ω → β} {n : ℕ}

/-- Work through an induced view. -/
theorem comap {κ : Type} (j : κ → α) (hj : Function.Injective j)
    {v : Ω → κ} :
    letI := View.comap j hj
    Pay Γ c v ↔ Pay Γ c (fun ω ↦ j (v ω)) := by
  let := View.comap j hj
  constructor
  · intro h; exact h.map (Wired.comap j hj)
  · intro h
    refine h.via ?_
    rintro f g k _ ⟨s,hs,rfl⟩
    exact k s hs

theorem subtype {p : α → Prop} {v : Ω → {a // p a}} :
    Pay Γ c v ↔ Pay Γ c (fun ω ↦ (v ω).val) := comap _ _

theorem fin {v : Ω → Fin n} :
    Pay Γ c v ↔ Pay Γ c (fun ω ↦ (v ω).val) := comap _ _

theorem val {v : Ω → Fin n} (h : Pay Γ c v) :
    Pay Γ c (fun ω ↦ (v ω).val) := fin.mp h

theorem bitVec {v : Ω → BitVec n} :
    Pay Γ c v ↔ Pay Γ c (fun ω ↦ (v ω).toNat) := comap _ _

theorem reindex {J : Type} {v : Ω → I → α} (h : Pay Γ c v) (j : J → I) :
    Pay Γ c (fun ω k ↦ v ω (j k)) :=
  h.map (.pi fun k ↦ Wired.id.app (j k))

theorem empty (h : ¬ Nonempty Ω) : Pay Γ c x := by
  refine mono (free ?_) (Nat.zero_le _)
  intro f g _ s _
  rw [show (fun ω ↦ s (x ω)) = fun _ ↦ false from funext fun ω ↦ (h ⟨ω⟩).elim]
  simp

end

section
variable {s t : Ω → Bool}

theorem binary (h : Pay Γ c s) (k : Pay Γ d t) (op : Bool → Bool → Bool) :
    Pay Γ (c+d+1) (fun ω ↦ op (s ω) (t ω)) :=
  (h.pair k).honors (Honors.binary (Function.uncurry op) _)

theorem not (h : Pay Γ c s) : Pay Γ (c+1) (fun ω ↦ !(s ω)) :=
  h.honors (Honors.unary Bool.not _)

theorem and (h : Pay Γ c s) (k : Pay Γ d t) :
    Pay Γ (c+d+1) (fun ω ↦ s ω && t ω) :=
  h.binary k Bool.and

theorem or (h : Pay Γ c s) (k : Pay Γ d t) :
    Pay Γ (c+d+1) (fun ω ↦ s ω || t ω) :=
  h.binary k Bool.or

variable {x y : Ω → α}

theorem muxFits (h : Pay Γ c s) (hx : Pay Γ d x) (hy : Pay Γ e y)
    (w : Fits b (Sum.elim x y)) :
    Pay Γ (c+(d+e)+3*b) (fun ω ↦ if s ω then x ω else y ω) :=
  (h.pair (hx.pair hy)).honors (Honors.ite _ w)

theorem mux (h : Pay Γ c s) (hx : Pay Γ d x) (hy : Pay Γ e y)
    (w : Thin b α) :
    Pay Γ (c+(d+e)+3*b) (fun ω ↦ if s ω then x ω else y ω) :=
  h.muxFits hx hy (w.fits _)

theorem eqFits [DecidableEq α] (hx : Pay Γ c x) (hy : Pay Γ d y)
    (w : Fits b (Sum.elim x y)) :
    Pay Γ (c+d+2*b) (fun ω ↦ decide (x ω = y ω)) :=
  (hx.pair hy).honors (Honors.eq w)

theorem eq [DecidableEq α] (hx : Pay Γ c x) (hy : Pay Γ d y)
    (w : Thin b α) :
    Pay Γ (c+d+2*b) (fun ω ↦ decide (x ω = y ω)) :=
  hx.eqFits hy (w.fits _)

end

end Pay

/-- Bool as ℕ. -/
theorem wiredToNat : Wired Bool.toNat := by
  rintro _ ⟨(_|i),rfl⟩
  · left; exact show _ = id from funext (by decide)
  · right
    exact ⟨false, by rintro (_|_) <;> simp [Nat.testBit_succ]⟩

namespace Pay

theorem toNat {s : Ω → Bool} (h : Pay Γ c s) : Pay Γ c (fun ω ↦ (s ω).toNat) :=
  h.map wiredToNat

section
variable {x y : Ω → ℕ}

theorem add (hx : Pay Γ c x) (hy : Pay Γ d y)
    (n : ℕ) (wx : ∀ ω, x ω < 2^n) (wy : ∀ ω, y ω < 2^n) :
    Pay Γ (c+d+64*(n+1)) (fun ω ↦ x ω + y ω) :=
  (hx.pair hy).honors (Honors.nat_add wx wy)

theorem lt (hx : Pay Γ c x) (hy : Pay Γ d y)
    (n : ℕ) (wx : ∀ ω, x ω < 2^n) (wy : ∀ ω, y ω < 2^n) :
    Pay Γ (c+d+64*(n+1)) (fun ω ↦ decide (x ω < y ω)) :=
  (hx.pair hy).honors (Honors.nat_lt wx wy)

theorem le (hx : Pay Γ c x) (hy : Pay Γ d y)
    (n : ℕ) (wx : ∀ ω, x ω < 2^n) (wy : ∀ ω, y ω < 2^n) :
    Pay Γ (c+d+64*(n+1)) (fun ω ↦ decide (x ω ≤ y ω)) :=
  (hx.pair hy).honors (Honors.nat_le wx wy)

theorem eqNat (hx : Pay Γ c x) (hy : Pay Γ d y)
    (n : ℕ) (wx : ∀ ω, x ω < 2^n) (wy : ∀ ω, y ω < 2^n) :
    Pay Γ (c+d+2*n) (fun ω ↦ decide (x ω = y ω)) :=
  hx.eqFits hy (Fits.nat (by rintro (ω|ω); exact wx _; exact wy _))

theorem sum [Fintype I] {v : Ω → I → ℕ} (h : Pay Γ c v)
    (n : ℕ) (w : ∀ ω, ∑ i, v ω i < 2^n) :
    Pay Γ (c+64*(n+1)*Fintype.card I) (fun ω ↦ ∑ i, v ω i) :=
  h.honors (Honors.nat_sum w)

end

theorem conj [Fintype I] {x : Ω → I → Bool} (h : Pay Γ c x) :
    Pay Γ (c+2*Fintype.card I) (fun ω ↦ decide (∀ i, x ω i)) := by
  classical
  have w : Thin (Fintype.card I) (I → Bool) :=
    (Thin.pi fun _ ↦ Thin.bool).mono (by simp)
  refine (h.eq (.const (fun _ ↦ true)) w).congr fun ω ↦ ?_
  simp [funext_iff]

theorem «forall» [Fintype I] {P : Ω → I → Prop} [∀ ω i, Decidable (P ω i)]
    (h : Pay Γ c (fun ω i ↦ decide (P ω i))) :
    Pay Γ (c+2*Fintype.card I) (fun ω ↦ decide (∀ i, P ω i)) := by
  exact h.conj.congr fun ω ↦ by simp

section
variable {idx : Ω → I} {v : Ω → I → α}

/-- Given indicator array for the index, choose row. -/
theorem selectHot [Fintype I] [DecidableEq I]
    (h : Pay Γ c (fun ω i ↦ decide (idx ω = i))) (hv : Pay Γ d v)
    (w : Fits b (Function.uncurry v)) :
    Pay Γ (c+d+Fintype.card I*(3*b)) (fun ω ↦ v ω (idx ω)) := by
  by_cases hz : Nonempty Ω
  swap; · exact empty hz
  let i₀ := idx hz.some
  apply start
  buy h' := h
  buy hv' := hv
  let r (s : Finset I) (ω : Ω) := if idx ω ∈ s then idx ω else i₀
  have recu (s : Finset I) : Pay Γ (s.card*(3*b)) (fun ω ↦ v ω (r s ω)) := by
    induction s using Finset.induction_on with
    | empty => simpa [r] using hv'.app i₀
    | @insert i s hs ih =>
      have w' : Fits b (Sum.elim (fun ω ↦ v ω i) (fun ω ↦ v ω (r s ω))) := by
        convert w.pull (Sum.elim (fun ω ↦ (ω,i)) (fun ω ↦ (ω,r s ω))) using 1
        funext x
        cases x <;> rfl
      refine mono (((h'.app i).muxFits (hv'.app i) ih w').congr ?_) ?_
      · intro ω
        by_cases e : idx ω = i <;> simp [r,e]
      · simp [hs,add_mul]
  refine .finish ((recu Finset.univ).congr (by simp [r])) ?_
  simp [add_assoc]

variable [View I] [Fintype I]

theorem hot [DecidableEq I] (h : Pay Γ c idx) (w : Thin a I) :
    Pay Γ (c + Fintype.card I*(2*a)) (fun ω i ↦ decide (idx ω = i)) := by
  apply start
  buy h' := h
  refine .finish (pi fun i ↦ h'.eq (.const i) w) (by simp)

theorem fetchFits (h : Pay Γ c idx) (hv : Pay Γ d v)
    (wi : Thin a I) (w : Fits b (Function.uncurry v)) :
    Pay Γ (c+d+Fintype.card I*(2*a+3*b)) (fun ω ↦ v ω (idx ω)) := by
  classical
  exact ((h.hot wi).selectHot hv w).mono (by rw [mul_add]; omega)

theorem fetch (h : Pay Γ c idx) (hv : Pay Γ d v) (wi : Thin a I) (w : Thin b α) :
    Pay Γ (c+d+Fintype.card I*(2*a+3*b)) (fun ω ↦ v ω (idx ω)) :=
  h.fetchFits hv wi (w.fits _)

theorem lutFits (h : Pay Γ c idx) (f : I → α)
    (wi : Thin a I) (w : Fits b f) :
    Pay Γ (c+Fintype.card I*(2*a+3*b)) (fun ω ↦ f (idx ω)) :=
  h.fetchFits (.const f) wi (w.pull Prod.snd)

theorem lut (h : Pay Γ c idx) (f : I → α) (wi : Thin a I) (w : Thin b α) :
    Pay Γ (c+Fintype.card I*(2*a+3*b)) (fun ω ↦ f (idx ω)) :=
  h.lutFits f wi (w.fits _)

end

end Pay

/-! Full data types, and packing bit strings. -/

/-- A fake sees a value of the type (not necessarily attained on an actual
play). Typical example: full cube.
Constants or repeated bits are fine. -/
structure Full (α : Type) [View α] : Prop where
  sees {Θ : Type} (f : Fake Θ) (x : Θ → α) : ∃ v, f.Sees x v

namespace Full

theorem bool : Full Bool :=
  ⟨fun f x ↦ ⟨_,(f.sees_bool x _).mpr rfl⟩⟩

theorem bitVec (b : ℕ) : Full (BitVec b) :=
  ⟨fun f x ↦ f.sees_bitVec_exists x⟩

theorem fin (b : ℕ) : Full (Fin (2^b)) := by
  refine ⟨fun f x ↦ ?_⟩
  obtain ⟨n,h,e⟩ := f.sees_nat_exists (fun ω ↦ (x ω).isLt)
  exact ⟨⟨n,h⟩, by rintro _ ⟨s,hs,rfl⟩; exact e s hs⟩

theorem prod (h : Full α) (k : Full β) : Full (α × β) := by
  refine ⟨fun f x ↦ ?_⟩
  obtain ⟨v,e⟩ := h.sees f fun ω ↦ (x ω).1
  obtain ⟨w,g⟩ := k.sees f fun ω ↦ (x ω).2
  exact ⟨(v,w),(f.sees_prod ..).mpr ⟨e,g⟩⟩

theorem pi {δ : I → Type} [∀ i, View (δ i)] (h : ∀ i, Full (δ i)) :
    Full (∀ i, δ i) := by
  refine ⟨fun f x ↦ ?_⟩
  choose v k using fun i ↦ (h i).sees f (fun ω ↦ x ω i)
  exact ⟨v,(f.sees_pi ..).mpr k⟩

theorem arr (h : Full α) : Full (I → α) := pi fun _ ↦ h

end Full

private theorem high_vec (v : BitVec b) {i : ℕ} (h : b ≤ i) :
    v.toNat.testBit i = false :=
  Nat.testBit_lt_two_pow (v.isLt.trans_le (Nat.pow_le_pow_right (by decide) h))

theorem vecBits_bij (b : ℕ) :
    Function.Bijective (fun (v : BitVec b) (i : Fin b) ↦ v.toNat.testBit i) := by
  constructor
  · intro v w h
    refine BitVec.eq_of_toNat_eq (Nat.eq_of_testBit_eq fun i ↦ ?_)
    rcases Nat.lt_or_ge i b with k|k
    · exact congrFun h ⟨i,k⟩
    · rw [high_vec v k, high_vec w k]
  · intro f
    obtain ⟨n,h,k⟩ := fill_testBit b fun i ↦ if h : i < b then f ⟨i,h⟩ else false
    refine ⟨⟨⟨n,h⟩⟩,funext fun i ↦ ?_⟩
    exact (k i i.isLt).trans (by simp)

noncomputable def vecBits (b : ℕ) : BitVec b ≃ (Fin b → Bool) :=
  Equiv.ofBijective _ (vecBits_bij b)

theorem wired_vecBits (b : ℕ) : Wired (vecBits b) := by
  rintro _ ⟨i,_,rfl,rfl⟩
  exact .inl ⟨_, ⟨i,rfl⟩, rfl⟩

theorem wired_vecBits_symm (b : ℕ) : Wired (vecBits b).symm := by
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  rcases Nat.lt_or_ge i b with hi|hi
  · exact .inl ⟨⟨i,hi⟩,_,rfl,funext fun x ↦
      congrFun ((vecBits b).apply_symm_apply x) (⟨i,hi⟩ : Fin b)⟩
  · exact .inr ⟨false,fun _ ↦ high_vec _ hi⟩

/-- Encoding which preserves and reflects fake agreement, e.g.
sending one packet payload. -/
structure Encodes (u : α → β) : Prop where
  wired : Wired u
  reflects {Ω : Type} {f g : Fake Ω} {x : Ω → α}
    (h : f.Same g (fun ω ↦ u (x ω))) : f.Same g x

theorem Encodes.injective {u : α → β} (h : Encodes u) : Function.Injective u := by
  intro x y e
  exact View.separate (h.reflects (f := .trueAt x) (g := .trueAt y)
    (x := id) (fun s _ ↦ congrArg s e))

theorem encode_bits (w : Thin b α) : ∃ u : α → Fin b → Bool, Encodes u := by
  obtain ⟨e,hw,c⟩ := Fits.encode w
  exact ⟨e,hw, fun h ↦ c.same _ _ (fun _ ↦ .actual id _) h⟩

theorem encode_vec (w : Thin b α) : ∃ u : α → BitVec b, Encodes u := by
  obtain ⟨u,h⟩ := encode_bits w
  refine ⟨(fun x ↦ (vecBits b).symm (u x)), (wired_vecBits_symm _).comp h.wired, ?_⟩
  intro Ω f g x k
  apply h.reflects
  simpa only [Equiv.apply_symm_apply] using k.map (wired_vecBits b)

theorem card_thin [Fintype α] (w : Thin b α) : Fintype.card α ≤ 2^b := by
  obtain ⟨u,h⟩ := encode_bits w
  simpa using Fintype.card_le_of_injective u h.injective

theorem thinArr (I : Type) [Fintype I] (w : Thin b α) :
    Thin (Fintype.card I*b) (I → α) :=
  Thin.pi fun _ ↦ w

theorem thinBits (I : Type) [Fintype I] : Thin (Fintype.card I) (I → Bool) :=
  (thinArr I Thin.bool).mono (by simp)

theorem fitsArr (I : Type) [Fintype I] {v : Ω → I → α}
    (h : ∀ i, Fits b (fun ω ↦ v ω i)) : Fits (Fintype.card I*b) v := by
  simpa using Fits.pi h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer
