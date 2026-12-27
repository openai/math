module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Piece
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Algebra
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Setup

/-!
# Spectral scalars on actual modules
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B

open Nat (Primes)


variable {p : Primes} {T V : Type} [CommRing T] [Algebra ℤ_[p] T]
    [AddCommGroup V] [Module ℤ_[p] V]
    {Q : Finset Primes} {m : ℕ}

/-- A stage with lit operator supported on a finite trace ring. -/
structure Portal (H : AddSubgroup V) (a : Deck p m Q → AddMonoid.End V)
    (t : Gℚ → AddMonoid.End V) (e : Gℚ → ZMod p) (b N d : ℕ)
    (f : AddMonoid.End V) (k : Residue p T) (τ : Gℚ → T) : Prop
    extends Stage H a t e b N where
  deck : Intertwines H a f
  tv : Intertwines H t f
  lit : ∃ x ∈ H, Shallow p a d x ∧ f x ≠ 0
  res : k.Local
  red (g) : k (τ g) = e g
  traces : Algebra.adjoin ℤ_[p] (Set.range τ) = ⊤
  vanish (u : Expr p Gℚ) : u.eval τ = 0 → ∀ x ∈ H, u.op t (f x) = 0

namespace Portal

open Function

variable {H : AddSubgroup V} {a : Deck p m Q → AddMonoid.End V}
    {t : Gℚ → AddMonoid.End V} {e : Gℚ → ZMod p} {b N d : ℕ}
    {f : AddMonoid.End V} {k : Residue p T} {τ : Gℚ → T}
    (h : Portal H a t e b N d f k τ) {L : AddSubgroup V}

include h


lemma le : H.map f ≤ H := by rintro _ ⟨x,hx,rfl⟩; exact h.deck.mem x hx

lemma base (l : L ≤ H) (z : ℤ_[p]) (x : V) (hx : x ∈ L) : z • x ∈ L := by
  obtain ⟨n,hn⟩ := Mini.exists_natCast (algebraMap ℤ_[p] (Mini p m) z)
  have a := Mini.Act.of_map (h.killed _ (l hx)) z
  rw [← hn] at a
  exact a.nsmul n ▸ L.nsmul_mem hx _

lemma deck_map (g) : ∀ x ∈ H.map f, a g x ∈ H.map f := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,h.action.mem g _ hx,h.deck.comm g x hx⟩

lemma stable (g) : ∀ x ∈ H.map f, t g x ∈ H.map f := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,(h.trace g).mem _ hx,h.tv.comm g x hx⟩

lemma intertwine (u : Expr p Gℚ) : Intertwines H a (u.op t) := by
  induction u with
  | C c =>
    exact ⟨h.base le_rfl c,fun g x hx => (Mini.Act.map_smul (h.killed _ hx) (a g) c).symm⟩
  | X g => exact h.trace g
  | add u v hu hv =>
    exact ⟨fun x hx => H.add_mem (hu.mem x hx) (hv.mem x hx), fun g x hx => by
      exact (congrArg₂ (· + ·) (hu.comm g x hx) (hv.comm g x hx)).trans (map_add ..).symm⟩
  | mul u v hu hv =>
    exact ⟨fun x hx => hu.mem _ (hv.mem x hx), fun g x hx =>
      (congrArg _ (hv.comm g x hx)).trans (hu.comm g _ (hv.mem x hx))⟩


lemma exists_rep (z : T) : ∃ u : Expr p Gℚ, u.eval τ = z :=
  Expr.exists_eval _ (by rw [h.traces]; trivial)

def rep (z : T) := (h.exists_rep z).choose

def s (z : T) : AddMonoid.End V := (h.rep z).op t

lemma s_mem (l : L ≤ H) (st : ∀ g, ∀ x ∈ L, t g x ∈ L)
    (z : T) : ∀ x ∈ L, h.s z x ∈ L :=
  (h.rep z).op_mem t L (h.base l) st

lemma eval_rep (z) : (h.rep z).eval τ = z := (h.exists_rep z).choose_spec

variable {x : V} (hx : x ∈ H.map f)
include hx

lemma s_eq (u : Expr p Gℚ) {z} (e : u.eval τ = z) :
    h.s z x = u.op t x := by
  obtain ⟨y,hy,rfl⟩ := hx
  have k := h.vanish (h.rep z - u) (by simp [h.eval_rep,e]) y hy
  rw [Expr.op_sub] at k
  exact sub_eq_zero.mp k

lemma s_base (a : ℤ_[p]) : h.s (algebraMap ℤ_[p] T a) x = a • x := h.s_eq hx (.C a) rfl
lemma s_tr (g) : h.s (τ g) x = t g x := h.s_eq hx (.X g) rfl
lemma s_zero : h.s 0 x = 0 := by simpa using h.s_base hx 0
lemma s_one : h.s 1 x = x := by simpa using h.s_base hx 1


lemma s_add (a b : T) : h.s (a+b) x = h.s a x + h.s b x :=
  h.s_eq hx (h.rep a + h.rep b) (by simp [h.eval_rep])

lemma s_mul (a b : T) : h.s (a*b) x = h.s a (h.s b x) :=
  h.s_eq hx (h.rep a * h.rep b) (by simp [h.eval_rep])

lemma s_sub (a b : T) : h.s (a-b) x = h.s a x - h.s b x :=
  eq_sub_of_add_eq (by rw [← h.s_add hx,sub_add_cancel])

omit hx

/-- Scalars through the trace ring. -/
abbrev scalars {R : Type} [CommRing R] [Algebra ℤ_[p] R]
    (l : L ≤ H.map f) (st : ∀ g, ∀ x ∈ L, t g x ∈ L)
    (π : R →ₐ[ℤ_[p]] T) : Module R L where
  smul r x := ⟨_,h.s_mem (l.trans h.le) st (π r) _ x.prop⟩
  smul_zero _ := Subtype.ext (map_zero _)
  smul_add _ _ _ := Subtype.ext (map_add ..)
  zero_smul x := Subtype.ext (by change h.s (π 0) _ = _; rw [map_zero,h.s_zero (l x.prop)];rfl)
  one_smul x := Subtype.ext (by change h.s (π 1) _ = _; rw [map_one,h.s_one (l x.prop)])
  add_smul _ _ x := Subtype.ext (by change h.s (π _) _ = _; rw [map_add,h.s_add (l x.prop)];rfl)
  mul_smul _ _ x := Subtype.ext (by change h.s (π _) _ = _; rw [map_mul,h.s_mul (l x.prop)];rfl)


omit h in
private lemma nil_bound {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [Finite M]
    (I : Ideal R) (hi : I ≤ (⊥ : Ideal R).jacobson)
    {b : ℕ} (P : Submodule R M) (hp : Nat.card P ≤ b) :
    I ^ b • P = ⊥ := by
  induction b generalizing P with
  | zero => exact absurd hp Nat.card_pos.not_ge
  | succ b ih =>
    by_cases w : P ≤ I • P
    · have e : P = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I P
        (Module.Finite.iff_fg.mp Module.Finite.of_finite) w hi
      simp [e]
    rw [pow_succ,mul_smul]
    have lt : Nat.card ↥(I • P) < Nat.card P := by
      have l : ((I • P : Submodule R M) : Set M) ⊂ P :=
        ⟨Submodule.smul_le_right, w⟩
      simpa [← Nat.card_coe_set_eq] using Set.ncard_lt_ncard l
    exact ih _ (Nat.lt_succ_iff.mp (lt.trans_le hp))


include hx

lemma nil_one (hs : Shallow p a 1 x) (z : T) (hz : z ∈ k.ker^b) : h.s z x = 0 := by
  let L := H.map f ⊓ depth p a 1
  have st (g) : ∀ x ∈ L, t g x ∈ L := by
    rintro y ⟨hy,dy⟩
    exact ⟨h.stable _ _ hy,Shallow.map_on dy H (h.le hy) h.action.mem (t g)
      (fun i v hv => ⟨i,((h.trace _).comm i v hv).symm⟩)⟩
  have _ := h.finite
  let U := {x // x ∈ H ∧ Shallow p a 1 x}
  have : Finite U :=
    Finite.of_injective (fun y => (⟨_,y.prop.1⟩ : H))
      (fun _ _ e => by rw [Subtype.ext_iff] at e; exact Subtype.ext e)
  let := h.scalars inf_le_left st (AlgHom.id ℤ_[p] T)
  let i (y : L) : U := ⟨_,h.le y.prop.1,y.prop.2⟩
  have ii : Injective i := fun _ _ e => by rw [Subtype.ext_iff] at e; exact Subtype.ext e
  have _ := Finite.of_injective _ ii
  let P : Submodule T L := ⊤
  have hb : Nat.card P ≤ b := (Nat.card_le_card_of_injective _
    (ii.comp (Subtype.val_injective (p := fun x => x ∈ P)))).trans h.small
  let y : L := ⟨x,hx,hs⟩
  have hm : z • y ∈ k.ker^b • P := Submodule.smul_mem_smul hz trivial
  rw [nil_bound _ h.res.jac P hb] at hm
  exact congrArg Subtype.val (show z • y = 0 from hm)


/-- A linear nilpotence bound, from shallow descent. -/
lemma nil {n : ℕ} (hs : Shallow p a n x) (z : T) (hz : z ∈ k.ker^(b*n)) : h.s z x = 0 := by
  induction n generalizing x z with
  | zero => rw [shallow_zero.mp hs,map_zero]
  | succ n ih =>
    rw [Nat.mul_succ,add_comm,pow_add,← smul_eq_mul] at hz
    refine Submodule.smul_induction_on (p := fun z => h.s z x = 0) hz ?_
      (fun _ _ a b => by rw [h.s_add hx,a,b,add_zero])
    · intro r hr y hy
      rw [smul_eq_mul,h.s_mul hx]
      refine h.nil_one (h.s_mem h.le h.stable _ _ hx) (shallow_one.mpr ⟨?_,fun i => ?_⟩) _ hr
      · rw [← map_nsmul]
        exact ih ((H.map f).nsmul_mem hx _) hs.times y hy
      · have e : h.s y (a i x) = a i (h.s y x) := (h.intertwine _).comm _ _ (h.le hx)
        rw [← e, ← sub_eq_zero, ← map_sub]
        exact ih ((H.map f).sub_mem (h.deck_map i _ hx) hx) (hs.delta i) y hy

lemma fiber (hf : ∀ z ∈ k.ker, h.s z x = 0) : Fiber t e x := by
  have n (a : ℕ) : h.s a x = a • x := by simpa [Nat.cast_smul_eq_nsmul] using h.s_base hx a
  refine ⟨by rw [← n]; exact hf _ k.cast_mem,fun g => ?_⟩
  rw [← h.s_tr hx, ← n, ← sub_eq_zero, ← h.s_sub hx]
  exact hf _ (by rw [← h.red]; exact k.center_mem _)

end Portal
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B
