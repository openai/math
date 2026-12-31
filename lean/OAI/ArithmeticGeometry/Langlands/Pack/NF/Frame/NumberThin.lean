module

public import OAI.ArithmeticGeometry.Langlands.Pack.NF.NumberBox

/-!
# Number box lower witnesses

To see large expansion at y, use an integer interval as digit tester.
A collision of y*i and y*j up to lattice translates forces any
chosen coordinate denominator to divide i-j. Moreover large coordinate
magnitude also forces i close to j.
-/

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack.NF.Frame

open Finset Real
open scoped Pointwise

theorem fibers {α β : Type} [DecidableEq β] {γ : Type}
    (s : Finset α) (g : α → β) (t : Finset γ) (move : α → γ → α)
    (h : ∀ p ∈ s, ∀ q ∈ s, g p = g q → ∃ w ∈ t, move p w = q) :
    s.card ≤ (s.image g).card * t.card := by
  have m (p) (hp : p ∈ s) : g p ∈ s.image g := mem_image_of_mem _ hp
  have le : (∑ _p ∈ s, (1:ℕ)) ≤ ∑ _ ∈ s.image g, t.card := by
    rw [← sum_fiberwise_of_maps_to m]
    apply sum_le_sum
    rintro b hb
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
    simp only [sum_const, smul_eq_mul, mul_one]
    apply card_le_card_of_surjOn (move p)
    intro q hq
    obtain ⟨hqs,hg⟩ := mem_filter.mp hq
    exact h _ hp _ hqs hg.symm
  simpa using le

def cands (U : ℝ) : Finset ℤ := Icc (-⌊exp U⌋) ⌊exp U⌋

theorem cand {U : ℝ} {c : ℤ} (h : |(c : ℝ)| ≤ exp U) : c ∈ cands U :=
  mem_Icc.mpr (abs_le.mp (Int.le_floor.mpr (by simpa)))

theorem cand_card {U : ℝ} (h : 0 ≤ U) : ((cands U).card : ℝ) ≤ exp (U+2) := by
  rw [cands, Int.card_Icc, ← Int.cast_natCast]
  have hf := Int.floor_nonneg.mpr (exp_pos U).le
  rw [Int.toNat_of_nonneg (by omega), exp_add]
  push_cast
  nlinarith [one_le_exp h, Int.floor_le (exp U), add_one_le_exp 2]

def Rate (q : ℚ) (L S U : ℝ) : Prop :=
  ∀ c : ℤ, |(c : ℝ)| * |(q.num : ℝ)| ≤ exp L →
    |(c : ℝ)| * q.den ≤ exp S → |(c : ℝ)| ≤ exp U

theorem rate_ht (q : ℚ) {L S : ℝ} (h : S ≤ L) :
    Rate q L S (L - ht q) := by
  intro c hnum hden
  rw [exp_sub, le_div_iff₀ (exp_pos _), ht.exp_eq]
  rcases max_choice |(q.num : ℝ)| q.den with e|e <;> rw [e]
  · exact hnum
  · exact hden.trans (exp_le_exp.mpr h)

theorem rate_den (q : ℚ) (L S : ℝ) :
    Rate q L S (S - log q.den) := by
  intro c _ hden
  have := q.den_pos
  rw [exp_sub, le_div_iff₀ (exp_pos _), exp_log (by positivity)]
  exact hden

variable {K E : Type} [NontriviallyNormedField K] [Field E] [NumberField E]
  {f : E →+* K} {C L S U : ℝ} (b : Frame f C L)

def pairs (E : Type) [Field E] [NumberField E] (L S : ℝ) :=
  stock E L ×ˢ range ⌈exp S⌉₊

def send (y : E) (p : E × ℕ) : K := b.lift (p.1 + y*p.2)

def skew (y : E) (d : ℕ) (p : E × ℕ) (c : ℤ) : E × ℕ :=
  let k := c*d
  (p.1 - k*y,(p.2 + k).toNat)

theorem collision (y : E) (i : Axis E) (hr : Rate (coord y i) (L+1) S U) :
    ∀ p ∈ pairs E L S, ∀ q ∈ pairs E L S, b.send y p = b.send y q →
      ∃ c ∈ cands U, skew y (coord y i).den p c = q := by
  rintro ⟨x,n⟩ hp ⟨z,m⟩ hq h
  simp only [pairs, mem_product, mem_stock, mem_range] at hp hq
  let k : ℤ := m - n
  have hk : |(k : ℝ)| ≤ exp S := by
    dsimp [k]
    push_cast
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (by positivity)).trans (Nat.lt_ceil.mp hq.2).le,
      (sub_le_self _ (by positivity)).trans (Nat.lt_ceil.mp hp.2).le⟩
  have G : x + y*n = z + y*m := b.inj h
  have e : k*y = x-z := by
    dsimp [k]; push_cast
    linear_combination -G
  have hfit : Fits (k*y) (L+1) := e.symm ▸ hp.1.sub hq.1
  obtain ⟨a,ha⟩ := icoord hfit.int i
  have hw := wide_le.mp hfit.wide i
  rw [ha, Rat.cast_intCast] at hw
  rw [coord_int_mul] at ha
  obtain ⟨c,hc,hd⟩ := ht.witness _ _ _ ha
  rw [hc, Int.cast_mul, abs_mul] at hw
  rw [hd, Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast] at hk
  refine ⟨c,cand (hr c hw hk),?_⟩
  simp only [skew, ← hd, e, sub_sub_cancel]
  congr 1
  omega

variable [CharZero K]

theorem sep_expand (h : 0 ≤ L) (y : E)
    (hy : rank E * htE y ≤ L) :
    Sep (4*b.box.m) (b.box.carrier + ((f y * ·) '' b.box.carrier)) := by
  obtain ⟨d,dp,hd,hi⟩ := clear y
  have hc := b.over.one
  have hr := rank_one E
  have hy' := (le_mul_of_one_le_left (htE_nonneg y) hr).trans hy
  apply b.sep_div (R := 3*L+C+1) (by linarith) dp hd
  · rintro _ ⟨x,hx,_,⟨z,hz,rfl⟩,rfl⟩
    exact b.expand (A := L) (B := L) hx hz hi hd (by linarith) (by linarith)
  · rw [size, ← mul_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem trial (h : 0 ≤ L) (y : E) (hy : rank E * htE y ≤ L)
    {D : Set K} {cost : ℝ}
    (test : b.box.Thin (4*b.box.m) cost (f y) D)
    (hD : D ⊆ b.box.carrier) (hS : shortSet ⌈exp S⌉₊ b.u ⊆ D)
    (i : Axis E) (hU : 0 ≤ U) (hr : Rate (coord y i) (L+1) S U) :
    S ≤ U + 2 + cost + rank E * (4*C) := by
  classical
  let t := (pairs E L S).image (b.send y)
  have ht : (t : Set K) ⊆ b.box.carrier + ((f y * ·) '' D) := by
    intro _ hx
    obtain ⟨⟨x,n⟩,hp,rfl⟩ := mem_image.mp hx
    simp only [pairs, mem_product, mem_stock, mem_range] at hp
    simp only [send, map_add, lift_mul, lift_nat]
    exact Set.add_mem_add (b.mem_box.mpr ⟨_,hp.1,rfl⟩)
      ⟨_,hS ⟨⟨n,hp.2⟩,rfl⟩,rfl⟩
  have ht' : (t : Set K) ⊆ b.box.carrier + ((f y * ·) '' b.box.carrier) := by
    intro z hz
    obtain ⟨x,hx,_,⟨w,hw,rfl⟩,rfl⟩ := ht hz
    exact Set.add_mem_add hx ⟨_,hD hw,rfl⟩
  have upper := test t ht (fun x hx y' hy' ↦ b.sep_expand h y hy x (ht' hx) y' (ht' hy'))

  have cmp : rank E * L + S ≤ b.box.m + cost + (U+2) := by
    rw [← exp_le_exp, exp_add, exp_add _ (U+2)]
    apply le_trans _ (mul_le_mul upper (cand_card hU) (by positivity) (exp_pos _).le)
    apply le_trans (b := ((pairs E L S).card : ℝ))
    · rw [pairs, card_product, card_range, Nat.cast_mul]
      exact mul_le_mul (stock_size E h).1 (Nat.le_ceil _) (by positivity) (by positivity)
    exact_mod_cast fibers _ _ _ _ (b.collision y i hr)
  rw [size] at cmp
  linarith

omit [CharZero K] in
theorem short_subset (hs : S ≤ L-C) :
    shortSet ⌈exp S⌉₊ b.u ⊆ b.box.carrier := by
  rintro _ ⟨i,rfl⟩
  exact b.box_nat ((Nat.lt_ceil.mp i.isLt).le.trans (exp_le_exp.mpr hs))

public theorem thin_box {y : E} (hy : rank E * htE y ≤ L)
    {cost : ℝ} (test : Thin b.box cost (f y)) :
    htE y ≤ cost + (rank E * (4*C) + C + 3) := by
  have hy' := (le_mul_of_one_le_left (htE_nonneg y) (rank_one E)).trans hy
  apply htE_le.mpr
  intro i
  have cmp := b.trial ((htE_nonneg y).trans hy') y hy test (fun _ ↦ id)
    (b.short_subset le_rfl) i (U := L+1-ht (coord y i)) (by linarith [le_htE y i])
    (rate_ht _ (by linarith [b.over.one]))
  linarith

public theorem thin_short {y : E} (hy : rank E * htE y ≤ L)
    (hys : htE y ≤ S) (hs : S ≤ L-C)
    {cost : ℝ} (test : b.box.Thin (4*b.box.m) cost (f y) (shortSet ⌈exp S⌉₊ b.u)) (i : Axis E) :
    log (coord y i).den ≤ cost + (rank E * (4*C) + 2) := by
  have h : 0 ≤ L := by linarith [htE_nonneg y,b.over.one]
  have hU : 0 ≤ S - log (coord y i).den := by
    have := (coord y i).den_pos
    rw [sub_nonneg, ← exp_le_exp, exp_log (by positivity)]
    exact (ht.den _).trans (exp_le_exp.mpr ((le_htE ..).trans hys))
  have cmp := b.trial h y hy test (b.short_subset hs) (fun _ ↦ id) i hU (rate_den _ _ _)
  linarith

end OAI.ArithmeticGeometry.Langlands.Pack.NF.Frame
