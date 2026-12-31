module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.StampAndShadowAlgebra
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Board.EstimatesAndOperations

/-!
# Rewiring ports
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LocalizedVorticity

open Set Function Replay SDK
open scoped FastNormed FastVector Finance

/-!
## Input/output ties

`Cord`: Change the encoding, the board and/or the anchor, but
preserve the physical payload exactly. A bit like an instant
shadow not needing a stamp/wallet.
-/

section

variable {ι κ μ : Type}

structure Cord (c : Caps) (A : Board ι) (B : Board κ)
    (x : ι → VF) (y : κ → VF) (p : ℝ)
    (F : (ι → VF) → κ → VF) : Prop where
  price : 1 ≤ p
  has {f} : A.Has f → B.Has (F f)
  weight {f} : A.Has f → B.weight c (F f) = A.weight c f
  near {f} {t} : A.Has f → c.Q⁻¹ ≤ t → (∀ i, SupLe (f i - x i) t) →
    ∀ i, SupLe (F f i - y i) (p * t)
  hol {f : ℂ → ι → VF} :
    (∀ z ∈ disk, A.Has (f z)) → (∀ i, TestVF .hol fun z => f z i) →
    ∀ i, TestVF .hol fun z => F (f z) i

variable {c : Caps} {A : Board ι} {B : Board κ} {C : Board μ}
  {x : ι → VF} {y : κ → VF} {z : μ → VF} {p q : ℝ}
  {F : (ι → VF) → κ → VF} {G : (κ → VF) → μ → VF}

namespace Cord

theorem refl (c : Caps) (A : Board ι) (x) : Cord c A A x x 1 id where
  price := le_rfl
  has h := h
  weight _ := rfl
  near _ _ h := by rw [one_mul]; exact h
  hol _ h := h

theorem mono (h : Cord c A B x y p F) (le : p ≤ q) :
    Cord c A B x y q F :=
  { h with
    price := h.price.trans le
    near := fun hf ht hn i =>
      (h.near hf ht hn i).mono (mul_le_mul_of_nonneg_right le (by pay [ht])) }

theorem trans (h : Cord c A B x y p F) (k : Cord c B C y z q G) :
    Cord c A C x z (p * q) (G ∘ F) where
  price := one_le_mul_of_one_le_of_one_le h.price k.price
  has hf := k.has (h.has hf)
  weight hf := (k.weight (h.has hf)).trans (h.weight hf)
  near hf ht hn := by
    rw [mul_comm p q, mul_assoc]
    exact k.near (h.has hf) (by pay [ht, h.price]) (h.near hf ht hn)
  hol hf hh := k.hol (fun z hz => h.has (hf z hz)) (h.hol hf hh)

theorem gap (A : Board ι) {x'} (hp : 1 ≤ p)
    (hg : ∀ i, SupLe (x i - x' i) ((p - 1) * c.Q⁻¹)) :
    Cord c A A x x' p id :=
  { refl c A x with
    price := hp
    near := by
      intro f t _ ht hn i
      refine ((hn i).trans (hg i)).mono ?_
      calc
        _ ≤ t + (p - 1) * t := by gcongr
        _ = _ := by ring }

theorem enlarge (c : Caps) (x : ι → VF) {B : Board ι}
    (hp : A.port = B.port) (hf : A.fee = B.fee)
    (hr : ∀ i, A.rad i ≤ B.rad i) : Cord c A B x x 1 id :=
  { refl c A x with
    has := fun h i => (h i).mono (hr i)
    weight := by intro _ _; unfold Board.weight Board.load; rw [hp, hf, id_eq] }

theorem equiv (c : Caps) (A : Board ι) (x) (e : κ ≃ ι) :
    Cord c A (A.map e) x (x ∘ e) 1 (· ∘ e) where
  price := le_rfl
  has hf := hf.map e
  weight _ := A.load_equiv c e 1 _
  near _ _ hn := by rw [one_mul]; exact fun i => hn (e i)
  hol _ hh i := hh (e i)

theorem pad (c : Caps) (B : Board κ) {e : ι → κ} (he : Injective e)
    (hz : ∀ i ∉ range e, y i = 0) :
    Cord c (B.map e) B (y ∘ e) y 1 (fun f => extend e f 0) where
  price := le_rfl
  has hf i := by
    by_cases hi : i ∈ range e
    · obtain ⟨j, rfl⟩ := hi
      rw [he.extend_apply]
      exact hf j
    · rw [extend_apply' _ _ _ hi]
      exact IsPacket.zero _
  weight {f} _ := by
    have heq : extend e f 0 ∘ e = f := funext fun _ => he.extend_apply _ _ _
    rw [← B.weight_map c he (fun i h => extend_apply' f (0 : κ → VF) i h), heq]
  near _ ht hn i := by
    rw [one_mul]
    by_cases hi : i ∈ range e
    · obtain ⟨j, rfl⟩ := hi
      rw [he.extend_apply]
      exact hn j
    · rw [extend_apply' _ _ _ hi, hz i hi, Pi.zero_apply, sub_self]
      exact SupLe.zero.mono (by pay [ht])
  hol _ hh i := by
    by_cases hi : i ∈ range e
    · obtain ⟨j, rfl⟩ := hi
      simpa only [he.extend_apply] using hh j
    · simp only [extend_apply' _ _ _ hi]
      exact TestVF.zero

end Cord

namespace Shadow

variable {S : MotionSchedule} {e : Env} {u g : ℝ} {J : ℝ → VF} {tag : Tag κ} {tag' : Tag μ}

theorem pre (h : Shadow c S B C e y z J u g tag') (k : Cord c A B x y p F) :
    Shadow c S A C e x z J (p * u) g tag' where
  le := h.le
  price := one_le_mul_of_one_le_of_one_le k.price h.price
  gain := h.gain
  replay := by
    obtain ⟨a, ha⟩ := h.replay
    have d {t E f} (hf : Admits c S A e x (p * u) t E f) :
        Admits c S B e y u (p * t) E (F f) :=
      have ht : t ≤ p * t := by pay [k.price, hf.floor]
      ⟨k.has hf.has, k.near hf.has hf.floor hf.near, hf.bias.relax ht,
        hf.floor.trans ht, by rw [← mul_assoc, mul_comm u]; exact hf.cap⟩
    refine ⟨⟨fun E f => a.record E (F f), fun E f => a.out E (F f)⟩, ?_, ?_⟩
    · intro t E f hf
      rw [mul_comm p, mul_assoc]
      refine { ha.hit (d hf) with stamp := ?_ }
      rw [← k.weight hf.has]; exact (ha.hit (d hf)).stamp
    · intro t E f hf hE hh
      exact ha.hol (fun z hz => d (hf z hz)) hE (k.hol (fun z hz => (hf z hz).has) hh)

theorem post_tagged (h : Shadow c S A B e x y J u g tag)
    (k : Cord c B C y z p G)
    (ht : ∀ {E K y'}, tag E K y' → tag' E K (G y')) :
    Shadow c S A C e x z J (u * p) g tag' where
  le := h.le
  price := one_le_mul_of_one_le_of_one_le h.price k.price
  gain := h.gain
  replay := by
    obtain ⟨a, ha⟩ := h.replay
    have l : u ≤ u * p := by pay [k.price, h.price]
    refine ⟨⟨a.record, fun E f => G (a.out E f)⟩, ?_, ?_⟩
    · intro t E f hf
      have H := ha.hit (hf.reduce l)
      refine ⟨k.has H.has, ?_, fun s hs => (H.emits s hs).mono ?_, ?_, ht H.tagged⟩
      · rw [mul_comm u p, mul_assoc]
        exact k.near H.has (by pay [hf.floor, h.price]) H.near
      · exact mul_le_mul_of_nonneg_right l hf.pos.le
      · dsimp only
        rw [k.weight H.has]
        exact H.stamp
    · intro t E f hf hE hh
      obtain ⟨hK, hout⟩ := ha.hol (fun z hz => (hf z hz).reduce l) hE hh
      exact ⟨hK, k.hol (fun z hz => (ha.hit ((hf z hz).reduce l)).has) hout⟩

theorem post (h : Shadow c S A B e x y J u g tag) (k : Cord c B C y z p G) :
    Shadow c S A C e x z J (u * p) g :=
  h.post_tagged k fun _ => trivial

end Shadow

end

/-! ## Change of scale at ports -/

section

variable {ι : Type} {p : ℝ}

namespace Board

variable {A B : Board ι}

def resize (A B : Board ι) (x : ι → VF) : ι → VF :=
  fun i => ((A.fee i / B.fee i : ℝ) : ℂ) •
    (fun v => x i (((B.port i).h / (A.port i).h) • v))

theorem test_resize {m : Mode} {x : ℂ → ι → VF}
    (hx : ∀ i, TestVF m fun z => x z i) (i : ι) :
    TestVF m fun z => A.resize B (x z) i :=
  TestVF.smul (fun _ => hx i _) (Test.real _)

structure Adapts (A B : Board ι) (p : ℝ) : Prop where
  centers (i) : (A.port i).center = (B.port i).center
  left (i) : 0 < (A.port i).h
  right (i) : 0 < (B.port i).h
  radius (i) : A.rad i * (A.port i).h ≤ B.rad i * (B.port i).h
  nonzero (i) : B.fee i ≠ 0
  ratio (i) : |A.fee i / B.fee i| ≤ p

namespace Adapts

variable (h : A.Adapts B p)
include h

theorem has {x} (hx : A.Has x) : B.Has (A.resize B x) := by
  intro i
  refine IsPacket.smul ⟨(hx i).toSol.comp_smul _, fun v hv => (hx i).supp ?_⟩ _
  rw [norm_smul, Real.norm_of_nonneg (div_pos (h.right i) (h.left i)).le,
    div_mul_eq_mul_div, lt_div_iff₀ (h.left i), mul_comm _ ‖v‖]
  exact (h.radius i).trans_lt (mul_lt_mul_of_pos_right hv (h.right i))

theorem load (c : Caps) (α x) : B.load c α (A.resize B x) = A.load c α x := by
  apply tsum_congr
  intro i
  have hn : (B.fee i : ℂ) ≠ 0 := by exact_mod_cast h.nonzero i
  rw [resize, Port.packet_smul, smul_smul, Complex.ofReal_div, mul_assoc,
    mul_div_cancel₀ _ hn, Port.packet, Port.packet]
  congr 2
  funext v
  dsimp only [Port.raw]
  rw [smul_smul, h.centers, div_eq_mul_inv, mul_right_comm,
    mul_inv_cancel₀ (h.right i).ne', one_mul]

theorem near {x y} {t} (hx : ∀ i, SupLe (x i - y i) t) (i) :
    SupLe (A.resize B x i - A.resize B y i) (p * t) := by
  intro v
  simp only [resize, Pi.sub_apply, Pi.smul_apply, ← smul_sub, norm_smul, Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_mul (h.ratio i) (hx i _) (norm_nonneg _) ((abs_nonneg _).trans (h.ratio i))

theorem cord (c : Caps) (hp : 1 ≤ p) (x) :
    Cord c A B x (A.resize B x) p (A.resize B) where
  price := hp
  has := h.has
  weight _ := h.load c 1 _
  near _ _ := h.near
  hol _ := test_resize

end Adapts
end Board

end

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
