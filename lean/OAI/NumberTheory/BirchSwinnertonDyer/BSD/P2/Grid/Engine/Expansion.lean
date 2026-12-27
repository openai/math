module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Engine


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid

open _root_.CategoryTheory CategoryTheory Subobject SharedCat

universe v u

namespace Engine
open Chassis

variable {K : Type} [Fintype K] {pens : K → Pencil}
  {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C] {X Y : C}
  (G : Engine pens X)

variable {a : K → ℚ} {r ε : ℚ}

/-- Expansion over a sum of up to 2^n summands.

Collect products of the T factors from the leaves in a monoid A
graded by their total exponent x. We have a sum of products
A-factor × paid remainder (additive closure expressed by induction).
The total exponent deficit can be made arbitrarily small, and
the price of all remainders is controlled by the height n. -/
theorem expand (A : ℚ → G.Op → Prop)
    (one : A 0 1)
    (mul : ∀ {x y f g}, 0 ≤ x → 0 ≤ y → A x f → A y g → A (x+y) (f*g))
    {ι : Type*} {S : Finset ι} {s : ι → Sec pens} {n : ℕ}
    (ha : 0 ≤ a) (hs : ∀ i ∈ S, Valid a (s i))
    (card : S.card ≤ 2^n)
    (leaf : ∀ i ∈ S, ∀ x, 0 < x → A x (G.T (s i) x))
    (hr : 0 ≤ r) (he : 0 < ε)
    (P : G.Op → Prop) (zero : P 0) (add : ∀ f g, P f → P g → P (f+g))
    (term : ∀ {x d : ℚ} {f g}, 0 ≤ x → 0 ≤ d → d ≤ ε → x+d=r → A x f →
      G.Cost g (d • a) (((r:ℝ) * (n*G.toll)) • Pole.H) → P (f*g)) :
    P (G.T (∑ i ∈ S, s i) r) := by
  classical
  induction n generalizing r ε S P with
  | zero =>
    obtain rfl|hr := hr.eq_or_lt
    · simpa using term (g := 1) le_rfl le_rfl he.le (add_zero _) one (by simpa using Cost.one)
    rw [pow_zero] at card
    obtain lt|eq := Nat.lt_or_eq_of_le card
    · rw [Finset.card_eq_zero.mp (by omega : S.card = 0),
        Finset.sum_empty, G.T_zero_left hr]
      exact zero
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp eq
    rw [Finset.sum_singleton]
    simpa using term (g := 1) hr.le le_rfl he.le (add_zero _) (leaf _ (by simp) r hr)
      (by simpa using Cost.one)
  | succ n ih =>
    obtain rfl|hr := hr.eq_or_lt
    · simpa using term (g := 1) le_rfl le_rfl he.le (add_zero _) one (by simpa using Cost.one)
    rw [pow_succ] at card
    obtain ⟨U,u,cu⟩ := Finset.exists_subset_card_eq (min_le_left S.card (2^n))
    have v : S \ U ⊆ S := Finset.sdiff_subset
    have hv := fun i hi ↦ hs i (v hi)
    have hu := fun i hi ↦ hs i (u hi)
    have he' : 0 < ε/3 := by positivity
    rw [← Finset.sum_sdiff u]
    refine G.split (.sum ha hv) (.sum ha hu) hr he' P zero add ?_
    intro x y d R hx hy hd hde eq hR
    refine ih hv (by rw [Finset.card_sdiff_of_subset u]; omega) (fun i hi ↦ leaf i (v hi))
      hx he' (fun l ↦ P (l * G.T (∑ i ∈ U, s i) y * R))
      (by simpa) (fun _ _ h h' ↦ by simpa [add_mul] using add _ _ h h') ?_
    intro x' d₁ f₁ g₁ hx' hd₁ hd₁e eq₁ hf₁ hg₁
    refine ih hu (by omega) (fun i hi ↦ leaf i (u hi)) hy he'
      (fun l ↦ P (f₁*g₁ * l * R)) (by simpa)
      (fun _ _ h h' ↦ by simpa [add_mul,mul_add] using add _ _ h h') ?_
    intro y' d₂ f₂ g₂ hy' hd₂ hd₂e eq₂ hf₂ hg₂
    rw [mul_mul_mul_comm, mul_assoc (f₁*f₂)]
    refine term (add_nonneg hx' hy') (add_nonneg (add_nonneg hd₁ hd₂) hd)
      (by linarith) (by linarith) (mul hx' hy' hf₁ hf₂) ?_
    have h := (hg₁.mul hg₂).mul hR
    rw [← add_smul,← add_smul,← add_smul,← add_smul, ← add_mul] at h
    apply h.raise
    rw [Nat.cast_succ,add_mul (n:ℝ) 1,one_mul,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (by exact_mod_cast show x+y ≤ r by linarith) (mul_nonneg (by positivity) G.toll_nonneg)) le_rfl

variable {p : Pole}

structure Price (s : Sec pens) (a : K → ℚ) (p : Pole) : Prop where
  valid : Valid a s
  cost {r : ℚ} (hr : 0 ≤ r) : G.Cost (G.T s r) (r • a) ((r : ℝ) • p)

namespace Price

variable {G} {s t : Sec pens} {b : K → ℚ} {q : Pole}

lemma mono (h : G.Price s a p) (hp : p ≤ q) : G.Price s a q :=
  ⟨h.valid,fun hr ↦ (h.cost hr).mono le_rfl
    (smul_le_smul_of_nonneg_left hp (Rat.cast_nonneg.mpr hr))⟩

lemma one : G.Price 1 0 0 :=
  ⟨Valid.one,fun hr ↦ (G.T_one hr).cost (by simpa using Cost.one)⟩

lemma mul (hs : G.Price s a p) (ht : G.Price t b q) : G.Price (s*t) (a+b) (p+q) := by
  refine ⟨hs.valid.mul ht.valid,fun hr ↦ ?_⟩
  apply (G.T_mul hs.valid ht.valid hr).cost
  rw [smul_add,smul_add]
  exact (hs.cost hr).mul (ht.cost hr)

lemma pow_zero (hs : G.Price s a 0) (n : ℕ) : G.Price (s^n) ((n:ℚ) • a) 0 := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa [pow_succ,add_smul] using ih.mul hs

lemma prod {ι : Type*} {u : Finset ι} {s : ι → Sec pens} {a : ι → K → ℚ} {p : ι → Pole}
    (h : ∀ j, G.Price (s j) (a j) (p j)) :
    G.Price (∏ j ∈ u, s j) (∑ j ∈ u, a j) (∑ j ∈ u, p j) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using one
  | @insert j u hj ih => simpa [hj] using (h j).mul ih

lemma scalar {x : Qbar} (hx : IsIntegral ℤ x) (hp : p.IsPin) (h : p.Fits x) :
    G.Price (algebraMap _ _ x) 0 p := by
  refine ⟨Valid.scalar _ hx,fun {r} hr ↦ ?_⟩
  obtain rfl|hr := hr.eq_or_lt
  · simpa using Cost.one
  rw [smul_zero]
  obtain rfl|hx0 := eq_or_ne x 0
  · rw [map_zero,G.T_zero_left hr]; exact Cost.zero
  rw [Pole.fits_iff hx0,hp.pin_eq] at h
  exact (G.cost_cash hx hx0 hr.le).mono le_rfl (smul_le_smul_of_nonneg_left h (by positivity))

lemma exists_price (hs : Valid a s) :
    ∃ c : ℝ, 0 ≤ c ∧ G.Price s a (c • Pole.H) := by
  obtain ⟨c,h⟩ := G.cost_uniform hs
  refine ⟨c⁺,posPart_nonneg _,hs,fun hr ↦ ?_⟩
  rw [smul_smul]
  exact (h _ hr).raise (mul_le_mul_of_nonneg_left (le_posPart _) (Rat.cast_nonneg.mpr hr))

variable (G) [DecidableEq K] (k : K)

lemma priceX : G.Price (Sec.X pens k) (mark k (pens k).deg) 0 :=
  ⟨Valid.X _ _,fun hr ↦ by rw [smul_zero]; exact G.cost_X k hr⟩

lemma priceY : G.Price (Sec.Y pens k) (mark k (pens k).deg) 0 :=
  ⟨Valid.Y _ _,fun hr ↦ by rw [smul_zero]; exact G.cost_Y k hr⟩

lemma solo :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ u, G.Price (Sec.ofMon pens (MMon.solo pens k u))
      (mark k ((pens k).weight u * (pens k).deg)) (c • Pole.H) := by
  have gen (g : (pens k).Gen) :
      Valid (mark k ((pens k).start g * (pens k).deg)) (Sec.gen pens k g) := by
    simpa using Valid.of (Sec.pure_gen pens k g) (Sec.entire_gen pens k g)
  choose c hc hg using fun g ↦ exists_price (G := G) (gen g)
  obtain ⟨d,hd⟩ := (Set.finite_range c).bddAbove
  refine ⟨d⁺,posPart_nonneg _,fun u ↦ ?_⟩
  rw [Sec.ofMon_solo]
  unfold PencilData.weight
  push_cast
  rw [add_mul,add_mul,mark_add,mark_add,mark_smul k (u.x : ℚ),mark_smul k (u.y : ℚ)]
  exact (((hg u.gen).mul ((priceX G k).pow_zero _)).mul ((priceY G k).pow_zero _)).mono (by
    rw [add_zero,add_zero]
    exact smul_le_smul_of_nonneg_right
      ((hd (Set.mem_range_self u.gen)).trans (le_posPart d)) Pole.H_nonneg)

lemma monomial : ∃ c : ℝ, 0 ≤ c ∧ ∀ m,
    G.Price (Sec.ofMon pens m) (breadth pens (MMon.weight pens m)) (c • Pole.H) := by
  choose c hc h using solo G
  refine ⟨_,Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ hc i),fun m ↦ ?_⟩
  rw [Sec.ofMon_eq_prod,← sum_mark (breadth pens _),Finset.sum_smul]
  exact prod fun k ↦ h k _

end Price

/-- In particular, expand in the monomial basis with scalar coefficients
and charge the log of the support size plus a uniform constant. -/
lemma Price.sum {ι : Type*} {S : Finset ι} {s : ι → Sec pens} {n : ℕ}
    (ha : 0 ≤ a) (card : S.card ≤ 2^n)
    (h : ∀ i ∈ S, G.Price (s i) a p) :
    G.Price (∑ i ∈ S, s i) a (p + (n*G.toll) • Pole.H) := by
  have hv := fun i hi ↦ (h i hi).valid
  refine ⟨.sum ha hv, fun {r} hr q b ↦ G.le_closed (negPart_nonneg p) (fun ε hε ↦ ?_)⟩
  rw [add_assoc]
  apply (show G.Cost _ _ _ from ?_) q b
  obtain ⟨δ,hδ,lδ⟩ := exists_rat_btwn hε
  refine G.expand (fun x f ↦ G.Cost f (x • a) ((x:ℝ) • p)) (by simpa using Cost.one)
    ?_ ha hv card (fun i hi x hx ↦ (h i hi).cost hx.le) hr (Rat.cast_pos.mp hδ)
    (fun f ↦ G.Cost f _ _) Cost.zero (fun _ _ ↦ Cost.add) ?_
  · intro x y f g _ _ hf hg; rw [add_smul,Rat.cast_add,add_smul]; exact hf.mul hg
  intro x d f g hx hd hd' eq hf hg
  subst r
  rw [add_smul]
  refine (hf.mul hg).mono le_rfl ?_
  have he : (d:ℝ) ≤ ε := (Rat.cast_le.mpr hd').trans lδ.le
  rw [smul_add,smul_smul,add_right_comm _ _ (ε • p⁻)]
  refine add_le_add ?_ le_rfl
  push_cast
  rw [add_smul _ (d:ℝ),add_assoc]
  refine le_add_of_nonneg_right ?_
  rw [add_comm, ← neg_le_iff_add_nonneg, ← smul_neg]
  exact (smul_le_smul_of_nonneg_left (neg_le_negPart p) (by positivity)).trans
    (smul_le_smul_of_nonneg_right he (negPart_nonneg p))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Engine
