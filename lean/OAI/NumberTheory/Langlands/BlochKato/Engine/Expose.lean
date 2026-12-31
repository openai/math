module

public import OAI.NumberTheory.Langlands.BlochKato.Engine.PrefixAPI
public import OAI.NumberTheory.Langlands.BlochKato.Peel

/-!
# Detecting hidden quotients one digit at a time

If a collection of digit readings separates, every nontrivial subgroup
of the hidden alphabet has a nonzero digit quotient detected by a single
one of these readings — even allowing arbitrary lifts of its coefficients
to full precision.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Engine

open ArithmeticGeometry.Langlands

open Reel Matrix

variable {D : Hub} {n m k : ℕ} {pay : Set (hiddenLab D n m k) → Prop}

local notation "ℓ" => D.ℓ.val
local notation "p" => (ℓ : D.W k)

private theorem top_digit (hk : 1 ≤ k) (x : D.W k) :
    p ^ (k - 1) * x = 0 ↔ Word.reduce hk x = 0 := by
  have hn : (ℓ : integers D.K) ≠ 0 := Nat.cast_ne_zero.mpr D.ℓ.prop.ne_zero
  obtain ⟨x,rfl⟩ := Word.mk_surjective x
  rw [Word.reduce_mk, ← map_natCast (Word.mk k), ← map_pow, ← map_mul,
    ← map_zero (Word.mk k), ← map_zero (Word.mk 1), Word.mk_eq_iff_dvd,
    Word.mk_eq_iff_dvd, sub_zero, sub_zero, pow_one]
  conv_lhs => lhs; rw [← Nat.sub_add_cancel hk, pow_succ]
  exact mul_dvd_mul_iff_left (pow_ne_zero _ hn)

private theorem lift_torsion (hk : 1 ≤ k) {x : D.W k} (hx : p * x = 0) :
    ∃ y, x = p ^ (k-1) * y := by
  have hn : (ℓ : integers D.K) ≠ 0 := Nat.cast_ne_zero.mpr D.ℓ.prop.ne_zero
  obtain ⟨x,rfl⟩ := Word.mk_surjective x
  rw [← map_natCast (Word.mk k), ← map_mul, ← map_zero (Word.mk k),
    Word.mk_eq_iff_dvd, sub_zero] at hx
  rw [← Nat.sub_add_cancel hk, pow_succ', mul_dvd_mul_iff_left hn] at hx
  obtain ⟨y,rfl⟩ := hx
  exact ⟨_, by rw [map_mul, map_pow, map_natCast]⟩

private theorem torsion_column {L : ALab finiteKit} [Nontrivial L]
    (e : L →+ hiddenLab D n m k) (he : Function.Injective e) :
    ∃ s : D.W k, ∃ j : Fin n,
      (∀ x i, p * (s * e x (i,j)) = 0) ∧ (∃ x i, s * e x (i,j) ≠ 0) := by
  classical
  let P (a : ℕ) := ∀ x i, p ^ a * e x i = 0
  have hex : ∃ a, P a := ⟨k, fun x i => by rw [Word.pow_eq_zero, zero_mul]⟩
  have h0 : ¬ P 0 := by
    intro h
    obtain ⟨x,hx⟩ := exists_ne (0 : L)
    apply hx
    apply he
    rw [map_zero]
    funext i
    simpa using! h x i
  cases h : Nat.find hex with
  | zero => exact (h0 (h ▸ Nat.find_spec hex)).elim
  | succ a =>
    have ha : P (a+1) := h ▸ Nat.find_spec hex
    have lo : ¬P a := Nat.find_min hex (by omega)
    obtain ⟨x,hx⟩ := not_forall.mp lo
    obtain ⟨⟨i,j⟩,hi⟩ := not_forall.mp hx
    exact ⟨_,j,(fun x' i' => by rw [← mul_assoc, ← pow_succ']; exact ha ..), x,i,hi⟩

/-- Recovery supplies peeling if all subsets detected by a good read pay. -/
theorem peels_of_span (hk : 1 ≤ k) {good : Read D n m 1 → Prop} (h : Hidden.Span good)
    (hp : ∀ r, good r → ∀ S : Set (hiddenLab D n m k), S.Nonempty →
      (∀ y ∈ S, ∀ R : Read D n m k, R.map (Word.reduce hk) = r → blowUp n R *ᵥ y ≠ 0) →
      pay S) :
    Peels (hiddenLab D n m k) ℓ pay := by
  intro L nt e he
  obtain ⟨s,j,ht,x₀,i₀,h₀⟩ := torsion_column e he
  choose y hy using fun x i => lift_torsion hk (ht x i)
  let f (x : L) := Word.reduce hk ∘ y x
  have fa x z : f (x+z) = f x + f z := by
    funext i
    change Word.reduce hk _ = Word.reduce hk _ + Word.reduce hk _
    rw [← map_add, ← sub_eq_zero, ← map_sub, ← top_digit, mul_sub, mul_add,
      ← hy, ← hy, ← hy, map_add, ← mul_add]
    exact sub_self _
  have f₀ : f x₀ ≠ 0 := fun k => h₀ <| by
    rw [hy, top_digit hk]; exact congrFun k i₀
  obtain ⟨r,hr,hf⟩ : ∃ r, good r ∧ r *ᵥ f x₀ ≠ 0 := by
    by_contra! hn
    exact f₀ (h _ hn)
  obtain ⟨i,hi⟩ : ∃ i, (r *ᵥ f x₀) i ≠ 0 := Function.ne_iff.mp hf
  let g : L →+ D.W 1 := AddMonoidHom.mk' (fun x => (r *ᵥ f x) i)
    (fun x z => by simp [fa, mulVec_add])
  have detects x (hx : g x ≠ 0) R (hr' : (R : Read D n m k).map (Word.reduce hk) = r) :
      blowUp n R *ᵥ e x ≠ 0 := by
    intro eq
    have zero : (R *ᵥ fun a => e x (a,j)) i = 0 := by
      rw [← blowUp_mulVec, eq]; rfl
    apply hx
    change (r *ᵥ f x) i = 0
    rw [← hr']
    have k' := (Word.reduce hk).toRingHom.map_mulVec R (y x) i
    refine k'.symm.trans ((top_digit hk _).mp ?_)
    change (p ^ (k - 1) • (R *ᵥ y x)) i = 0
    have a : s • (fun a => e x (a,j)) = p ^ (k-1) • y x := funext (hy x)
    rw [← mulVec_smul, ← a, mulVec_smul, Pi.smul_apply, zero, smul_zero]

  let H := ALab.ofFinite g.ker
  let Q := ALab.ofFinite g.range
  have surj (q : Q) : ∃ x, g.rangeRestrict x = q :=
    let ⟨x,hx⟩ := q.property
    ⟨x,Subtype.ext hx⟩
  choose t ht using surj
  let l : ALab.Flag H L Q :=
    ⟨⟨g.ker.subtype, trivial⟩, ⟨g.rangeRestrict, trivial⟩, ⟨t,trivial⟩,
      Subtype.val_injective, fun x =>
        ⟨fun h => ⟨⟨x, congrArg Subtype.val h⟩,rfl⟩,
          by rintro ⟨z,rfl⟩; exact Subtype.ext z.property⟩, ht⟩

  let S := e '' {x | g x ≠ 0}
  refine ⟨H,Q,l,S, ⟨l.p x₀,0,fun k => hi (congrArg Subtype.val k)⟩, ?_, ?_, ?_⟩
  · intro q
    apply Subtype.ext
    change ℓ • q.val = (0 : D.W 1)
    have hz : (ℓ : D.W 1) ^ 1 = 0 := Word.pow_eq_zero
    rw [pow_one] at hz
    rw [nsmul_eq_mul, hz, zero_mul]
  · exact fun x hx => ⟨x,(fun k => hx (Subtype.ext k)),rfl⟩
  · refine hp r hr _ ⟨_,x₀,hi,rfl⟩ ?_
    rintro _ ⟨x,hx,rfl⟩
    exact detects x hx

end OAI.NumberTheory.Langlands.BlochKato.Engine
