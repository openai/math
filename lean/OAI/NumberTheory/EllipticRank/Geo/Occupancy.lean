module

public import OAI.NumberTheory.EllipticRank.Apex.ACT.Knot
public import OAI.NumberTheory.EllipticRank.Geo.Freq

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open Finset Housing Apex
open scoped Classical

theorem fin_occ {n : ℕ} {l u : ℝ} (h : l ≤ u) :
    let x := n * freq (fun i : Fin n => l ≤ (i.val : ℝ) ∧ (i.val : ℝ) ≤ u)
    x ≤ u-l+1 ∧ (-1 < l → u < n → u-l-1 ≤ x) := by
  dsimp only
  let s := Icc ⌈l⌉ ⌊u⌋
  have hs (i : ℤ) : i ∈ s ↔ l ≤ (i : ℝ) ∧ (i : ℝ) ≤ u :=
    mem_Icc.trans (and_congr Int.ceil_le Int.le_floor)
  have count : |(Fintype.card s : ℝ) - (u-l)| ≤ 1 := by
    rw [Fintype.card_coe, Int.card_Icc]
    cash
  let P := fun i : Fin n => l ≤ (i.val : ℝ) ∧ (i.val : ℝ) ≤ u
  have hc := card_mul_freq P
  rw [Fintype.card_fin] at hc
  rw [hc]
  let f (i : {i // P i}) : s :=
    ⟨i.val.val,(hs _).mpr (by rw [Int.cast_natCast]; exact i.property)⟩
  constructor
  · have := Fintype.card_le_of_injective f (by
      intro i j eq
      apply Subtype.ext; apply Fin.ext
      exact Int.ofNat_inj.mp (congrArg Subtype.val eq : (f i).val = (f j).val))
    cash only [count, this]
  · intro hl hu
    have hf : Function.Surjective f := by
      rintro ⟨z,hz⟩
      obtain ⟨a,b⟩ := (hs _).mp hz
      have zl : -1 < z := by cash only [a,hl]
      have zu : z < (n : ℤ) := by cash only [b,hu]
      have : z.toNat < n := by omega
      have e : (z.toNat : ℤ) = z := by omega
      refine ⟨⟨⟨z.toNat,this⟩, ?_⟩, Subtype.ext e⟩
      change _ ≤ (z.toNat : ℝ) ∧ (z.toNat : ℝ) ≤ _
      rw [← Int.cast_natCast, e]
      exact ⟨a,b⟩
    cash only [count, Fintype.card_le_of_surjective f hf]

variable {n d : ℕ} {w s e : ℝ}

theorem knot_occ (hn : 0 < n) (hw : 0 < w) (hs : 0 ≤ s) (x : ℝ) :
    let f := freq (fun i : Fin n => |knot w i - x| ≤ s/2)
    f ≤ s/w + 1/n ∧ (|x| + s/2 ≤ w/2 → s/w - 1/n ≤ f) := by
  let l := (x - s/2 + w/2) * (n/w) - 1/2
  let u := (x + s/2 + w/2) * (n/w) - 1/2
  have m : l ≤ u := by cash unfold [l,u]
  have len : u - l = s/w*n := by dsimp [l,u]; ring
  have a (i : Fin n) :
      |knot w i - x| ≤ s/2 ↔ l ≤ (i.val : ℝ) ∧ (i.val : ℝ) ≤ u := by
    have p : 0 < (n : ℝ) := by positivity
    unfold knot l u
    rw [abs_le]
    field_simp
    constructor <;> rintro ⟨al,au⟩ <;> constructor <;> linarith only [al,au]
  rw [freq_congr a]
  obtain ⟨b,c⟩ := fin_occ (n := n) m
  rw [len] at b c
  constructor
  · cash only [hn,b]
  · intro h
    cash only [hn,c (by cash only [hn,hw,h] unfold [l]) (by cash only [hn,hw,h] unfold [u])]

abbrev Pad (d n : ℕ) := Fin d → Fin n

theorem card_pad : Fintype.card (Pad d n) = n^d := by simp [Pad]

theorem knotOccUp (hn : 0 < n) (hw : 0 < w) (hs : 0 ≤ s) (he : 1/(n:ℝ) ≤ e * (s/w))
    (x : Fin d → ℝ) :
    Up (d*e) (freq (fun i : Pad d n => ∀ j, |knot w (i j) - x j| ≤ s/2)) ((s/w)^d) := by
  let Q := fun j (i : Fin n) => |knot w i - x j| ≤ s/2
  refine ((Up.of_linear (by positivity : 0 ≤ s/w + 1/n) (by positivity : 0 ≤ s/w)
    (by linarith only [he] : _ ≤ (1+e)*_)).pow d).of_left (freq_nonneg _) ?_
  have k : ∀ j, freq (Q j) ≤ s/w + 1/n := fun j => (knot_occ hn hw hs (x j)).1
  rw [freq_pi Q]
  simpa using prod_le_prod₀ (s := univ) (fun j _ => freq_nonneg (Q j)) (fun j _ => k j)

theorem knotOccClose (hn : 0 < n) (hw : 0 < w) (hs : 0 ≤ s) (he₀ : 0 ≤ e) (he₁ : e ≤ 1)
    (he : 1/(n:ℝ) ≤ e/2 * (s/w)) {x : Fin d → ℝ} (hx : ∀ j, |x j| + s/2 ≤ w/2) :
    Close (d*e) (freq (fun i : Pad d n => ∀ j, |knot w (i j) - x j| ≤ s/2)) ((s/w)^d) := by
  refine ⟨knotOccUp hn hw hs (by cash) x, ?_⟩
  let Q := fun j (i : Fin n) => |knot w i - x j| ≤ s/2
  have c : Close e (s/w - 1/n) (s/w) :=
    Close.of_abs (by positivity) he₀ he₁ (by cash)
  refine (c.down.pow d).trans_le ?_
  rw [freq_pi Q]
  have k : ∀ j, s/w - 1/n ≤ freq (Q j) := fun j => (knot_occ hn hw hs _).2 (hx j)
  simpa using prod_le_prod₀ (s := univ) (fun _ _ => c.up.left) (fun j _ => k j)

theorem knot_bound (hw : 0 < w) (i : Fin n) : |knot w i| ≤ w/2 :=
  (le_add_of_nonneg_right (by positivity)).trans (abs_knot_add hw i)

theorem knot_mul (a w : ℝ) (i : Fin n) : knot (a*w) i = a*knot w i := by
  unfold knot; ring

theorem knot_gap (hw : 0 < w) {i j : Fin n} (h : i < j) :
    knot w i + w/n ≤ knot w j := by
  cash only [hw, show i.val < j.val from h] unfold [knot]

theorem knot_mono (hw : 0 < w) : Monotone (@knot w n) := by
  intro i j h
  rcases h.eq_or_lt with rfl|lt
  · exact le_rfl
  cash only [knot_gap hw lt, hw]

end OAI.NumberTheory.EllipticRank.Geo
