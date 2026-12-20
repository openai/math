module

public import OAI.NumberTheory.BSD.C13.Placement
public import Mathlib.Order.Hom.CompleteLattice

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C13.Casting
open C07

/-! ## Patterns -/

/-- Ingredient data for cones. -/
@[ext (iff := false)] structure Pattern (d : ℕ) (L : Type*) where
  slot : Box → L
  v : Fin d → Dyad → ℝ → L
  h : Fin d → Dyad → ℝ → L

abbrev Label (d : ℕ) := Fin d → Dyad

abbrev Corner (d : ℕ) (B : Box) (l e : ℝ) := ConeIdx (Fin d) Dyad B l e
abbrev Kind (d : ℕ) := Option (Fin d ⊕ Fin d)

variable {d : ℕ}

namespace Pattern
variable {L M N : Type*} {B : Box} {l e : ℝ}

section
variable (P : Pattern d L)

def map (f : L → M) : Pattern d M where
  slot b := f (P.slot b)
  v i g r := f (P.v i g r)
  h i g r := f (P.h i g r)

theorem map_slot (f : L → M) (b : Box) :
    (P.map f).slot b = f (P.slot b) := rfl

theorem map_v (f : L → M) (i g r) :
    (P.map f).v i g r = f (P.v i g r) := rfl

theorem map_h (f : L → M) (i g r) :
    (P.map f).h i g r = f (P.h i g r) := rfl

theorem map_map (f : L → M) (g : M → N) : (P.map f).map g = P.map (g ∘ f) := rfl

/-- Ingredients used in one generating corner. -/
def ingredient (σ : Label d) (j : Corner d B l e) : Kind d → L
  | none => P.slot j.b
  | some (.inl i) => P.v i (j.g i) (j.d i)
  | some (.inr i) => P.h i (j.g i + σ i) (j.k i)

variable [CompleteLattice L]

def rect (σ : Label d) (i : Fin d) (g : Dyad) (r s : ℝ) : L :=
  P.v i g r ⊓ P.h i (g + σ i) s

def corner (σ : Label d) (j : Corner d B l e) : L :=
  P.slot j.b ⊓ (⨅ i, P.rect σ i (j.g i) (j.d i) (j.k i))

theorem corner_eq (σ : Label d) (j : Corner d B l e) :
    P.corner σ j = ⨅ k, P.ingredient σ j k := by
  apply le_antisymm
  · apply le_iInf
    rintro (_|(_|_))
    · exact inf_le_left
    · rename_i i
      exact inf_le_right.trans ((iInf_le _ i).trans inf_le_left)
    · rename_i i
      exact inf_le_right.trans ((iInf_le _ i).trans inf_le_right)
  · exact le_inf (iInf_le _ none) (le_iInf fun i =>
      le_inf (iInf_le _ (some (Sum.inl i))) (iInf_le _ (some (Sum.inr i))))

def cone (B : Box) (l e : ℝ) (σ : Label d) : L :=
  coneCut B P.slot (P.rect σ) l e

theorem cone_eq (σ : Label d) :
    P.cone B l e σ = ⨆ j : Corner d B l e, P.corner σ j := rfl

end

/-- A map transports ingredients (slot for subboxes). -/
structure Carries (P : Pattern d L) (Q : Pattern d M) (B : Box) (f : L → M) : Prop where
  slot (b : Box) (hb : b ≤ B) : f (P.slot b) = Q.slot b
  v (i g r) : f (P.v i g r) = Q.v i g r
  h (i g r) : f (P.h i g r) = Q.h i g r

theorem carries_map (P : Pattern d L) (B : Box) (f : L → M) :
    P.Carries (P.map f) B f :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

namespace Carries

variable {P : Pattern d L} {Q : Pattern d M} {R : Pattern d N}

theorem trans {f : L → M} {g : M → N} (h : P.Carries Q B f) (k : Q.Carries R B g) :
    P.Carries R B (g ∘ f) :=
  ⟨fun b hb => (congrArg _ (h.slot b hb)).trans (k.slot b hb),
   fun i g r => (congrArg _ (h.v i g r)).trans (k.v i g r),
   fun i g r => (congrArg _ (h.h i g r)).trans (k.h i g r)⟩

theorem ingredient {f : L → M} (h : P.Carries Q B f)
    (σ : Label d) (j : Corner d B l e) (k : Kind d) :
    f (P.ingredient σ j k) = Q.ingredient σ j k := by
  rcases k with _|(_|_)
  · exact h.slot _ j.sub
  · exact h.v ..
  · exact h.h ..

variable [CompleteLattice L] [CompleteLattice M]
  {F : Type*} [FunLike F L M] [CompleteLatticeHomClass F L M] {f : F}

theorem corner (h : P.Carries Q B f) (σ : Label d) (j : Corner d B l e) :
    f (P.corner σ j) = Q.corner σ j := by
  simp only [Pattern.corner_eq, map_iInf, h.ingredient]

theorem cone (h : P.Carries Q B f) (l e : ℝ) (σ : Label d) :
    f (P.cone B l e σ) = Q.cone B l e σ := by
  simp only [Pattern.cone_eq, map_iSup, h.corner]

end Carries

theorem map_ingredient (P : Pattern d L) (f : L → M) (σ : Label d)
    (j : Corner d B l e) (k : Kind d) :
    (P.map f).ingredient σ j k = f (P.ingredient σ j k) :=
  ((P.carries_map B f).ingredient σ j k).symm

end Pattern

/-! ## Stock -/

/-- A bundle with packets indexed by the given labels. -/
structure Stock (A : AC) (ι : Type) where
  obj : A.Bundle
  cut : ι → obj.DCut

variable {A : AC} {ι : Type}

def Pattern.stock (T : A.Bundle) (P : Pattern d T.DCut) (B : Box) (l e : ℝ) :
    Stock A (Label d) :=
  ⟨T, P.cone B l e⟩

namespace Stock

/-- Sound: cost is meaningful. -/
structure Sound (S : Stock A ι) : Prop where
  rank_pos : 0 < S.obj.rank
  good (i : ι) : S.obj.DGood (S.cut i)

/-- A spectator bundle and finite list for the join test. -/
structure Trial (A : AC) (ι : Type) where
  τ : Type
  [finite : Finite τ]
  σ : τ → ι
  K : A.Bundle
  k : τ → K.DCut
  rank_pos : 0 < K.rank
  neutral : K.Neutral
  good (j : τ) : K.DGood (k j)

attribute [instance] Trial.finite

def fee (S : Stock A ι) (i : ι) : ℝ :=
  S.obj.fee (S.cut i) / S.obj.rank

variable [A.Tensor]

def tested (S : Stock A ι) (t : Trial A ι) : (S.obj ⊗ᵦ t.K).DCut :=
  testedJoin (fun j => S.cut (t.σ j)) t.k

def rate (S : Stock A ι) (t : Trial A ι) : ℝ :=
  (S.obj ⊗ᵦ t.K).fee (S.tested t) / (S.obj ⊗ᵦ t.K).rank

/-- Both sound, and all normalized joined fees on the target are bounded
by an affine function of their source counterparts. -/
structure Trade (S T : Stock A ι) (m b : ℝ) : Prop where
  src : S.Sound
  tgt : T.Sound
  bound (t : Trial A ι) : T.rate t ≤ m * S.rate t + b

namespace Trade
variable {S T U : Stock A ι} {m b m' b' : ℝ}

theorem refl (h : S.Sound) : S.Trade S 1 0 :=
  ⟨h, h, fun _ => by simp⟩

theorem trans (h : S.Trade T m b) (k : T.Trade U m' b') (hm' : 0 ≤ m') :
    S.Trade U (m' * m) (m' * b + b') := by
  refine ⟨h.src, k.tgt, fun t => (k.bound t).trans ?_⟩
  rw [mul_assoc, ← add_assoc, ← mul_add]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (h.bound t) hm') _

end Trade
end Stock
end OAI.NumberTheory.BSD.C13.Casting

/-! ## Placement patterns -/

namespace OAI.NumberTheory.BSD.C13.Arena
open Casting

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {d : ℕ}
  (G : Arena A pr d) (B : Box) (w : ℝ)

/-- Generators in a paired placement. -/
def pattern : Pattern d (G.obj B w).DCut where
  slot := G.slot B w
  v := G.v B w
  h := G.h B w

theorem pattern_cone (l e : ℝ) (σ : Label d) :
    (G.pattern B w).cone B l e σ = G.cone B w σ l e := rfl

/-- Stock of cones. -/
def stock (l e : ℝ) : Stock A (Label d) :=
  (G.pattern B w).stock _ B l e

theorem stock_tested (l e : ℝ) (t : Stock.Trial A (Label d)) :
    (G.stock B w l e).tested t = G.tested B w t.σ t.K t.k l e := rfl

end OAI.NumberTheory.BSD.C13.Arena

/-! ## Choosing an open tail of admissible marker widths -/

namespace OAI.NumberTheory.BSD.C13.Casting
open C07

/-- Parameters common to width changes of cones on a box.

At vertical widths aᵢ > α and horizontal widths cᵢ > γ, the threshold
is strictly below min(ν₋aᵢ,cᵢ)/8. This tail also supports amplification
from (a,c) if α < min(a,c/ν₋) and γ < c. -/
structure Gate (B : Box) where
  l : ℝ
  slope : B.band.upper ≤ l
  e : ℝ
  pos : 0 < e
  α : ℚ
  γ : ℚ
  vertical : e * 8 < B.band.lower * α
  horizontal : e * 8 < γ

namespace Gate
variable {B : Box}

def Fits (g : Gate B) (a c : ℚ) : Prop :=
  (g.α : ℝ) < min (a : ℝ) (c / B.band.lower) ∧ g.γ < c

theorem exists_fit {l e : ℝ} {a c : ℚ}
    (hl : B.band.upper ≤ l) (he : 0 < e)
    (he' : e < min (B.band.lower * a) c / 8) :
    ∃ g : Gate B, g.l = l ∧ g.e = e ∧ g.Fits a c := by
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp ((lt_div_iff₀ (by norm_num)).mp he')
  obtain ⟨γ, hx, hx'⟩ := exists_rat_btwn h₂
  have hy : e * 8 / B.band.lower < min (a : ℝ) (c / B.band.lower) :=
    lt_min ((div_lt_iff₀' B.band.lower_pos).mpr h₁)
      ((div_lt_div_iff_of_pos_right B.band.lower_pos).mpr h₂)
  obtain ⟨α, hy, hy'⟩ := exists_rat_btwn hy
  exact ⟨⟨l, hl, e, he, α, γ, (div_lt_iff₀' B.band.lower_pos).mp hy, hx⟩,
    rfl, rfl, hy', Rat.cast_lt.mp hx'⟩

variable {d : ℕ}

structure Above (g : Gate B) (a c : Fin d → ℚ) : Prop where
  v (i) : g.α < a i
  h (i) : g.γ < c i

section
variable (g : Gate B)

theorem l_pos : 0 < g.l := B.band.upper_pos.trans_le g.slope

private theorem eight_pos : 0 < g.e * 8 := mul_pos g.pos (by norm_num)

theorem alpha_pos : 0 < g.α := by
  have := pos_of_mul_pos_right (g.eight_pos.trans g.vertical)
  exact_mod_cast this B.band.lower_pos.le

theorem gamma_pos : 0 < g.γ := by
  exact_mod_cast g.eight_pos.trans g.horizontal

theorem depth (j : Corner d B g.l g.e) (i : Fin d) :
    j.d i < g.α ∧ j.k i < g.γ := by
  have hj : j.b.band.upper * j.d i + j.k i < g.e * 8 :=
    (Finset.single_le_sum
      (f := fun i => j.b.band.upper * j.d i + j.k i)
      (fun i _ => add_nonneg (mul_nonneg j.b.band.upper_pos.le (j.hd i)) (j.hk i))
      (Finset.mem_univ i)).trans_lt <|
      ((le_add_of_nonneg_left
        (mul_nonneg g.l_pos.le j.b.pos.le)).trans j.bound).trans_lt <|
      lt_mul_of_one_lt_right g.pos (by norm_num)
  have hband : B.band.lower ≤ j.b.band.upper :=
    (Band.lower_anti j.sub.1).trans j.b.band.lower_lt_upper.le
  constructor
  · apply (mul_lt_mul_iff_right₀ B.band.lower_pos).mp
    exact (mul_le_mul_of_nonneg_right hband (j.hd i)).trans_lt <|
      (le_add_of_nonneg_right (j.hk i)).trans_lt (hj.trans g.vertical)
  · exact (le_add_of_nonneg_left (mul_nonneg j.b.band.upper_pos.le (j.hd i))).trans_lt
      (hj.trans g.horizontal)

end

variable {g : Gate B}

theorem Fits.above {a c : ℚ} (h : g.Fits a c) (d : ℕ) :
    g.Above (d := d) (fun _ => a) (fun _ => c) :=
  ⟨fun _ => Rat.cast_lt.mp ((lt_min_iff.mp h.1).1), fun _ => h.2⟩

theorem Fits.gain {a c a' c' : ℚ} (h : g.Fits a c)
    (gain : Gain d B.band.lower a c a' c') : g.Fits a' c' :=
  ⟨lt_min (h.1.trans_le gain.1)
      ((lt_min_iff.mp h.1).2.trans_le (div_le_div_of_nonneg_right
        (Rat.cast_le.mpr gain.2.1) B.band.lower_pos.le)),
    h.2.trans_le gain.2.1⟩

namespace Above
variable {a c : Fin d → ℚ} (h : g.Above a c)
include h

theorem v_pos (i) : 0 < a i := g.alpha_pos.trans (h.v i)
theorem h_pos (i) : 0 < c i := g.gamma_pos.trans (h.h i)

theorem eighth (i) : g.e < min (B.band.lower * a i) (c i) / 8 :=
  (lt_div_iff₀ (by norm_num)).mpr <| lt_min
    (g.vertical.trans (mul_lt_mul_of_pos_left (Rat.cast_lt.mpr (h.v i)) B.band.lower_pos))
    (g.horizontal.trans (Rat.cast_lt.mpr (h.h i)))

theorem small (i) : g.e < harm (B.band.lower * a i) (c i) / 4 := by
  apply (h.eighth i).trans_le
  rw [show (8:ℝ) = 2*4 by norm_num, div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right
    (min_half_le_harm (mul_pos B.band.lower_pos (by exact_mod_cast h.v_pos i))
      (by exact_mod_cast h.h_pos i)) (by norm_num)

end Above
end Gate
end OAI.NumberTheory.BSD.C13.Casting
