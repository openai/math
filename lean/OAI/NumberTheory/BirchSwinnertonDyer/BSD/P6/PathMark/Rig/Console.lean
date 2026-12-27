module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig.Score

/-!
# The critical signature
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig

open Plate Cord Function
open scoped TensorProduct

open ExtQ
open scoped Classical

variable {G : Mesh} {m : ℤ}

abbrev comb {X M k : Type} [Fintype X] [AddCommMonoid M] [SMul k M]
    (v : X → M) (a : X → k) :=
  ∑ x, a x • v x

/-- The machine in its acting space Z, with chosen coordinate projections. -/
structure Console (b : Beat m) (Z : Cord G) where
  e : FSec Z
  L : b.X → FMap Z Z
  blocked : ∀ v, C Z v → Prop
  hush {v z} : blocked v z → ∀ x, (L x v).baseChange ℂ z = 0
  c : ∀ v, b.X → Z v →ₗ[ℚ] ℚ
  hom x : (Z.twist (b.wt x)).Hom Z (L x)
  dual v x y : c v x (L y v (e v)) = if x = y then 1 else 0
  image v y p : L y v p = comb (fun x => L x v (e v)) (fun x => c v x (L y v p))
  leading v {x y z} : b.wt x ≤ b.wt y + b.wt z →
    c v x (L y v (L z v (e v))) = b.q x y z

variable {b : Beat m} {Z P : Cord G}
namespace Console

variable (S : Console b Z)

abbrev V (v x) := S.L x v (S.e v)
abbrev LC (x v) := (S.L x v).baseChange ℂ
abbrev VC (v x) := emb ℂ (S.V v x)
abbrev eC (v) := emb ℂ (S.e v)
abbrev cC (v x) := BC.row (S.c v x) (K := ℂ)

abbrev p (v x y z) := S.c v x (S.L y v (S.V v z))

/-- The condition on a single operator (reduced). -/
structure Moves (v : G.V) (f : Module.End ℚ (Z v)) : Prop where
  comm y p : f (S.L y v p) = S.L y v (f p)
  spanned p : f p = comb (S.V v) (fun x => S.c v x (f p))

abbrev Act (P Z : Cord G) := ∀ v, Z v →ₗ[ℚ] P v →ₗ[ℚ] Z v

abbrev diff {v w} (g : G.E v w) :=
  Z.fly g (S.eC v) - S.eC w

abbrev loose {v w} (g : G.E v w) (a : b.X → ℂ) :=
  S.diff g - comb (S.VC w) a

/-- Equivariant reduced action. On each edge, the discrepancy of the
unit vector is spanned, up to a residual term which measures s. -/
structure Sound (μ : Dimple P) (s : Hue P) (f : Act P Z) : Prop where
  moves v p : S.Moves v ((f v).flip p)
  assoc v z p r : f v z (μ v p r) = f v (f v z p) r
  pair : Z.Pair P Z f
  tone {v w} (g : G.E v w) : ∃ a,
    S.blocked w (S.loose g a) ∧
    (∀ p, ext₂ ℂ (f w) (S.loose g a) (P.fly g p) = s g p • S.VC w b.star)

lemma coordsV (v x y) :
    S.c v x (S.V v y) = if x = y then 1 else 0 :=
  S.dual ..

lemma LV (v y z) :
    S.L y v (S.V v z) = ∑ x, S.p v x y z • S.V v x :=
  S.image ..

lemma coordsVC (v x y) :
    S.cC v x (S.VC v y) = if x = y then 1 else 0 := by
  simp [cC,VC,coordsV,apply_ite]

lemma LCe (v x) : S.LC x v (S.eC v) = S.VC v x :=
  baseChange_emb ..

lemma LVC (v y z) :
    S.LC y v (S.VC v z) = ∑ x, (S.p v x y z : ℂ) • S.VC v x := by
  simp [LC,VC,S.LV,Rat.cast_smul_eq_qsmul]

lemma LVC_val (v x y z) : S.cC v x (S.LC y v (S.VC v z)) = S.p v x y z := by
  simp [cC,LC,VC,p]

variable {v w : G.V}

lemma fly_L (g : G.E v w) (y z) :
    Z.fly g (S.LC y v z) = χ g (b.wt y) • S.LC y w (Z.fly g z) := by
  rw [← map_smul]
  exact ((S.hom y).comm ..).symm

lemma fly_e (g : G.E v w) (a) :
    Z.fly g (S.eC v) = S.eC w + comb (S.VC w) a + S.loose g a := by
  unfold loose diff
  abel

variable {S} {g : G.E v w} {a : b.X → ℂ}

lemma fly_VC (h : ∀ x, S.LC x w (S.loose g a) = 0) (y) :
    Z.fly g (S.VC v y) =
      χ g (b.wt y) • (S.VC w y + ∑ z, a z • S.LC y w (S.VC w z)) := by
  rw [← LCe,fly_L,S.fly_e g a]
  simp only [comb,map_add,h,add_zero,map_sum,map_smul,LCe]

lemma fly_VC_val (h : ∀ x, S.LC x w (S.loose g a) = 0) (x y) :
    S.cC w x (Z.fly g (S.VC v y)) =
      χ g (b.wt y) * ((if x = y then 1 else 0) + ∑ z, a z * S.p w x y z) := by
  rw [fly_VC h]
  simp only [map_smul,map_add,map_sum,smul_eq_mul,coordsVC,LVC_val]

lemma LVC_val₂ (S : Console b Z) (v x y z t) :
    S.cC v x (S.LC y v (S.LC z v (S.VC v t))) =
      ∑ u, (S.p v u z t : ℂ) * S.p v x y u := by
  rw [S.LVC]
  simp only [map_sum,map_smul,LVC_val,smul_eq_mul]

lemma covariance (h : ∀ x, S.LC x w (S.loose g a) = 0) (x y z) :
    χ g (b.wt x) * S.p v x y z +
      ∑ t, a t * ∑ u, χ g (b.wt u) * (S.p v u y z * (S.p w x u t : ℂ)) =
    χ g (b.wt y + b.wt z) * (S.p w x y z +
      ∑ t, a t * ∑ u, S.p w u z t * (S.p w x y u : ℂ)) := by
  trans S.cC w x (Z.fly g (S.LC y v (S.VC v z)))
  · rw [S.LVC]
    simp only [map_sum,map_smul,fly_VC_val h,smul_eq_mul,mul_add,Finset.sum_add_distrib]
    congr 1
    · simp; exact mul_comm _ _
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      ring
  · rw [fly_L,fly_VC h,χ_add]
    simp only [map_smul,map_add,map_sum,LVC_val₂,LVC_val,smul_eq_mul,mul_assoc]

lemma slope (S : Console b Z) {x y z} (h : S.p v x y z ≠ 0) :
    b.wt y + b.wt z ≤ b.wt x := by
  by_contra! hn
  have e : S.p v x y z = _ := S.leading v hn.le
  rw [e] at h
  exact hn.ne (b.weight h)

lemma pure {g : G.E v v} (hg : Injective (χ g))
    (h : ∀ x, S.LC x v (S.loose g a) = 0) (x y z) :
    S.p v x y z = b.q x y z := by
  suffices ∀ n : ℕ, ∀ x y z, b.wt x ≤ b.wt y + b.wt z + n →
      S.p v x y z = b.q x y z by
    exact this (b.wt x - (b.wt y + b.wt z)).toNat _ _ _ (by omega)
  intro n
  induction n with
  | zero => exact fun x y z e => S.leading v (by omega)
  | succ n ih =>
    intro x y z e
    by_cases l : b.wt x ≤ b.wt y + b.wt z
    · exact S.leading v l
    -- Composites with smaller total excess.
    have repl (r b₁ b₂ r' b₁' b₂') (bd : b.wt r + b.wt r' ≤
        b.wt b₁ + b.wt b₂ + b.wt b₁' + b.wt b₂' + n) :
        S.p v r b₁ b₂ * (S.p v r' b₁' b₂' : ℂ) =
          b.q r b₁ b₂ * (b.q r' b₁' b₂' : ℂ) := by
      by_cases l : b.wt r ≤ b.wt b₁ + b.wt b₂ + n
      · rw [ih _ _ _ l]
        by_cases hq : b.q r b₁ b₂ = 0
        · simp [hq]
        · have := b.weight hq
          rw [ih r' _ _ (by omega)]
      · rw [ih r' _ _ (by omega)]
        have hq : b.q r' b₁' b₂' = 0 := by
          by_contra hn
          have := b.weight hn
          omega
        simp [hq]
    have cancel (t) :
        (∑ u, χ g (b.wt u) * (S.p v u y z * (S.p v x u t : ℂ))) =
        χ g (b.wt y + b.wt z) * ∑ u, S.p v u z t * (S.p v x y u : ℂ) := by
      have := b.pos t
      trans χ g (b.wt y + b.wt z) * ((∑ u, b.q x u t * b.q u y z : ℚ) : ℂ)
      · rw [Rat.cast_sum,Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [repl _ _ _ _ _ _ (by omega), Rat.cast_mul]
        by_cases hq : b.q u y z = 0
        · simp [hq]
        · rw [b.weight hq]
          ring
      · rw [b.assoc,Rat.cast_sum]
        congr 1
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [repl _ _ _ _ _ _ (by omega),Rat.cast_mul,mul_comm]
    have key := covariance h x y z
    simp_rw [cancel,mul_left_comm (a _) (χ g _),← Finset.mul_sum] at key
    rw [mul_add] at key
    have eq := add_right_cancel key
    have q : b.q x y z = 0 := by
      by_contra hn
      exact l (b.weight hn).le
    rw [q]
    by_contra hn
    exact l (hg (mul_right_cancel₀ (Rat.cast_ne_zero.mpr hn) eq)).le

end Console
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig
