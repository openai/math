module
public import OAI.NumberTheory.EllipticRank.Rebase.Contract
public import OAI.NumberTheory.RankCircuits.Rectangle.Gap
public import OAI.NumberTheory.RankCircuits.Rectangle.Standard
public import OAI.NumberTheory.RankCircuits.SQ.Units

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open Real NumberField Module

private theorem trunc_entry {K : Type} [Field K] [NumberField K] (k : Kit K)
    (p : Nat.Primes) (n d : ℕ) {x : K} (hx : IsIntegral ℤ x) :
    ∃ a b : K, IsIntegral ℤ a ∧ IsIntegral ℤ b ∧
      house a ≤ log (finrank ℚ K) + k.cost + ((n:ℝ) + d) * log p.val ∧
      a + (p.val : K)^n * ((p.val : K)^d * b) = x := by
  obtain ⟨a,e,h⟩ := SQ.trunc_lift K k (pow_pos p.property.pos (n+d))
    (SQ.trunc K _ ⟨x,hx⟩)
  obtain ⟨b,hb,eq⟩ := SQ.agrees_quo K e.symm
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_add] at h
  refine ⟨a,b,a.2,hb,h,?_⟩
  rw [Nat.cast_pow,pow_add,mul_assoc] at eq
  rw [← eq,add_sub_cancel]
  rfl

namespace Params
variable (z : Params)

def fieldCost := hlog z.k.dg + z.k.kitCost z.kit

def peelCost (p : HPrime) (d : ℕˢ) :=
  (hlog (hcard z.L) + (z.fieldCost + ((z.n:ℝˢ)+d)*p.log))/z.n

@[internal] abbrev liftPow (p : HPrime) (e : ℕˢ) (A : z.branch) :=
  z.vert (z.powMat p e) * A

theorem ok_liftPow (p d) {A} (h : z.OkB A) : z.OkB (z.liftPow p d A) := by
  intro σ
  have eq : z.liftPow p d A σ = z.powMat p d * A σ := by standardize; rfl
  rw [eq]
  exact (z.ok_powMat p d).mul (h σ)

/-- Peel a bounded-cost digit, with `d`-margin on tail. -/
def Peels (p : HPrime) (d : ℕˢ) (A B : z.branch) :=
  (∃ F, z.OkB F ∧ B = z.liftPow p d F) ∧
  ∃ C, z.OkB C ∧ z.htB C ≤ z.peelCost p d ∧ A = C + z.liftPow p z.n B

theorem peel_step (p d) {A} (h : z.OkB A) : ∃ B, z.Peels p d A B := by
  classical
  unfold Peels peelCost fieldCost
  zstd z with h
  let C := log (finrank ℚ fld.K) + kit.cost + ((n:ℝ)+d)*log p.val
  choose a b ia ib small e using fun σ i j => trunc_entry kit p n d (h σ i j)
  let Y σ := Matrix.of (b σ)
  refine ⟨_, ⟨Y,ib,rfl⟩,fun σ => Matrix.of (a σ),ia,?_,?_⟩
  · apply div_le_div_of_nonneg_right _ (by positivity)
    refine ciSup_le (fun σ => ?_)
    have c₀ : 0 ≤ C :=
      (house_nonneg _).trans (small σ (Classical.arbitrary L) (Classical.arbitrary L))
    have pos : (1 : ℝ) ≤ Nat.card L := by exact_mod_cast Nat.card_pos
    refine rowHt_le.mpr ⟨add_nonneg (log_nonneg pos) c₀, ?_⟩
    intro τ i
    rw [exp_add,exp_log (by linarith),Nat.card_eq_fintype_card]
    apply le_trans (Finset.sum_le_sum (fun j _ => (house_le.mp (small σ i j)).2 τ))
    simp
  · funext σ
    ext i j
    simpa [Pi.mul_apply,Matrix.smul_mul,Y] using (e σ i j).symm

private theorem chain {X : Type} {ok : X → Prop} {p : X → X → Prop}
    (step : ∀ x, ok x → ∃ y, p x y ∧ ok y)
    {x} (h : ok x) : ∃ f : ℕ → X, f 0 = x ∧ ∀ i, p (f i) (f (i+1)) := by
  choose g e v using fun x : {x // ok x} => step x x.2
  let f : ℕ → {x // ok x} := Nat.rec ⟨x,h⟩ fun _ y => ⟨g y,v y⟩
  exact ⟨fun i => (f i).val,rfl,fun i => e (f i)⟩

theorem peel_chain (p d) {A} (h : z.OkB A) :
    ∃ f : fixed ℕ ⟶ᵢ z.branch, f 0 = A ∧ ∀ i, z.Peels p d (f i) (f (i+1)) := by
  have step : ∀ X, z.OkB X → ∃ Y, z.Peels p d X Y ∧ z.OkB Y := by
    intro X hx
    obtain ⟨Y,hy⟩ := z.peel_step p d hx
    refine ⟨Y,hy,?_⟩
    obtain ⟨F,hf,rfl⟩ := hy.1
    exact z.ok_liftPow p d hf
  unfold Peels at step ⊢
  standardize with h step
  exact chain step h

end Params

theorem Plates.cheap_peel (z : Plates true) [Rooted z] {p d} (hp : z.Has p)
    (hd : z.d.Mod (z.load (d:ℕˢ))) {A} (a : z.OkB A)
    (h : z.htB A ≤ z.peelCost p d) : z.CheapB A := by
  unfold Params.peelCost Params.fieldCost at h
  rw [Params.load,hintCast_hnatCast] at hd
  trop [z.fits.log_dg,z.fits.kit,Rooted.lanes (z := z),z.priceB_le a]

end OAI.NumberTheory.RankCircuits.Square
