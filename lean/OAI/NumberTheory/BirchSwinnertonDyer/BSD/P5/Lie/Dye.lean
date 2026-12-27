module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Cooling
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Spine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Colouring APIs on a spine

A `Dye` pairs the operations with integer colourings (giving
streams of motions) and real ones (giving real matrices).
Uniform tame estimates need only be checked on slot bit
operations; similarly for smallness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie

open Swatch Filter P4.Hol Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

variable {p : Nat.Primes} {O : Ops p} {I : Type*} {n : I → ℕ} {u : I → ℝ}

namespace Swatch

variable {α : Type*}

abbrev cast (x : Cards α ℤ) : Cards α ℝ :=
  fun a => (x a).map (Int.cast : ℤ → ℝ)

lemma bit_cast (x : Bits α ℝ) : ∃ y : Bits α ℤ, cast y.val = x.val := by
  let f : ℝ → ℤ := fun r => if r = 0 then 0 else 1
  refine ⟨⟨fun a => (x.val a).map f, fun a γ => ?_⟩, ?_⟩
  · change f _ = _ ∨ f _ = _
    unfold f; split <;> simp
  · ext a γ : 2
    change (f (x.val a γ) : ℝ) = (x.val a γ : ℝ)
    rcases x.property a γ with h|h <;> simp [h,f]

end Swatch

namespace Spine

variable {s : Log.Shape} {M : Type*} [Ring M] (S : Spine O M s)

structure Dye (α : Type*) where
  ink : Cards α ℤ →+ Sec M
  hue : Cards α ℝ →ₗ[ℝ] Matrix s s O.R
  agree (x) : S.mix (ink x) = hue (Swatch.cast x)

variable {A : I → Type*}

structure Cool (d : ℕ) (D : ∀ i, S.Dye (A i)) : Prop where
  bit : S.Pace 0 d (fun j : Σ i, Bits (A i) ℤ => (D j.1).ink j.2.val)

structure Bleak (n : I → ℕ) (d : ℕ) (D : ∀ i, S.Dye (A i)) : Prop
    extends S.Cool d D where
  dark : S.Dark (fun j => n j.1) d (fun j : Σ i, Bits (A i) ℤ => (D j.1).ink j.2.val)

variable {S} {D : ∀ i, S.Dye (A i)} {d : ℕ}

lemma Cool.reindex (h : S.Cool d D) {J : Type*} (r : J → I) :
    S.Cool d (fun j => D (r j)) :=
  ⟨h.bit.reindex (fun j : Σ j, Bits (A (r j)) ℤ => ⟨r j.1,j.2⟩)⟩

lemma Bleak.reindex (h : S.Bleak n d D) {J : Type*} (r : J → I) :
    S.Bleak (fun j => n (r j)) d (fun j => D (r j)) :=
  ⟨h.toCool.reindex r,h.dark.reindex (fun j : Σ j, Bits (A (r j)) ℤ => ⟨r j.1,j.2⟩)⟩

variable [∀ i, Finite (A i)] {w : I → ℝ}

lemma Cool.mem (h : S.Cool d D) (i) (x) : (D i).ink x ∈ S.allowed d := by
  induction x using Swatch.induction with
  | base x b => exact h.bit.mem ⟨i,x,b⟩
  | add _ _ a b => rw [map_add]; exact add_mem a b
  | smul _ _ a => rw [map_zsmul]; exact zsmul_mem a _

variable [S.Laws] {k l : ℕ}

lemma Cool.toll (h : S.Cool d D) (kl : k+d ≤ l) (i) (x) :
    S.toll k l ((D i).ink x) :=
  .at kl (h.mem _ _)

def Cool.band (h : S.Cool d D) (kl : k+d ≤ l) (i) (j : ℕ) :
    Cards (A i) ℤ →+ Matrix ((S.port l).slot j) ((S.port k).slot j) O.R where
  toFun x := S.over k l j ((D i).ink x)
  map_zero' := by rw [map_zero, S.over_zero (by omega)]
  map_add' _ _ := by rw [map_add, over_add (h.toll kl ..) (h.toll kl ..)]

variable [O.Laws] [O.Complete]

section Ink

variable {x : ∀ i, Cards (A i) ℤ}

lemma Cool.slot_weight (h : S.Cool d D) (kl : k+d ≤ l)
    (hx : ∀ i a γ, |(x i a γ:ℝ)| ≤ exp (w i)) (u : I → ℝ) :
    O.Weight (paced u) (fun z => w z.1)
      (fun z => S.over k l z.2 ((D z.1).ink (x z.1))) := by
  refine Swatch.weight (Int.castRingHom ℝ)
    (fun z : I × ℕ => h.band kl z.1 z.2) ?_
    (x := fun z => x z.1) (fun _ => hx _) ?_
  · intro i k x; rw [map_zsmul, Int.coe_castRingHom, Int.cast_smul_eq_zsmul]
  · refine ((h.bit.tame k l kl).reindex
      (fun z : Σ z : I × ℕ, Bits (A z.1) ℤ => (⟨z.1.1,z.2⟩,z.1.2))).mono ?_
    simp only [paced,Pi.zero_apply,abs_zero,zero_add]
    growth_bound

lemma Cool.pace (h : S.Cool d D)
    (hx : ∀ i a γ, |(x i a γ:ℝ)| ≤ exp (w i)) (hw : Poly u w) :
    S.Pace u d (fun i => (D i).ink (x i)) :=
  ⟨fun _ => h.mem _ _, fun _ _ kl =>
    (h.slot_weight kl hx u).tame
      (Poly.trans (by unfold paced; growth_bound) (hw.comp Prod.fst))⟩

lemma Bleak.bleak (h : S.Bleak n d D)
    (hx : ∀ i a γ, |(x i a γ:ℝ)| ≤ exp (w i)) (hw : Poly (fun i => n i) w) :
    S.Dark n d (fun i => (D i).ink (x i)) := by
  refine ⟨h.toCool.pace hx hw, fun k l kl => ?_⟩
  refine Swatch.ultra (Int.castRingHom ℝ)
    (fun i => h.toCool.band kl i (N (n i))) ?_ (x := x) hx ?_ (h.dark.ultra _ _ kl) hw
  · intro i k x; rw [map_zsmul, Int.coe_castRingHom, Int.cast_smul_eq_zsmul]
  · refine ((h.bit.tame k l kl).reindex (fun i => (i,N (n i.1)))).mono ?_
    have hp : Poly (fun i => n i) (fun i => pc (n i)) := (Moderate.refl _).ell
    simpa [paced] using (hp.trans (Ops.poly_pc_N n)).comp Sigma.fst

end Ink

omit [∀ i, Finite (A i)] in
lemma Cool.bit_real (h : S.Cool d D) (u : I → ℝ) :
    O.Tame (fun z => u z.1)
      (fun z : Σ i, Bits (A i) ℝ => (D z.1).hue z.2.val) := by
  choose f hf using fun z : Σ i, Bits (A i) ℝ => bit_cast z.2
  refine ((h.bit.mix.reindex (fun z : Σ i, Bits (A i) ℝ => ⟨_,f z⟩)).mono
    (.const _ 0)).congr fun z => ?_
  rw [Dye.agree, hf]

lemma Cool.hue_weight (h : S.Cool d D)
    {x : ∀ i, Cards (A i) ℝ}
    (hx : ∀ i a γ, |x i a γ| ≤ exp (w i)) (u : I → ℝ) :
    O.Weight u w (fun i => (D i).hue (x i)) :=
  Swatch.weight (.id ℝ) (fun i => (D i).hue.toAddMonoidHom)
    (fun i r y => map_smul (D i).hue r y)
    (x := x) hx (h.bit_real u)

lemma Bleak.hue_ultra (h : S.Bleak n d D)
    {x : ∀ i, Cards (A i) ℝ}
    (hx : ∀ i a γ, |x i a γ| ≤ exp (w i)) (hw : Poly (fun i => n i) w) :
    O.Ultra n (fun i => (D i).hue (x i)) := by
  refine Swatch.ultra (.id ℝ) (fun i => (D i).hue.toAddMonoidHom)
    (fun i r y => map_smul (D i).hue r y)
    (x := x) hx (h.toCool.bit_real (fun i => n i)) ?_ hw
  choose f hf using fun z : Σ i, Bits (A i) ℝ => bit_cast z.2
  refine (h.dark.mix.reindex (fun z : Σ i, Bits (A i) ℝ => ⟨_,f z⟩)).eqn fun z => ?_
  rw [Dye.agree, hf]; rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Spine
