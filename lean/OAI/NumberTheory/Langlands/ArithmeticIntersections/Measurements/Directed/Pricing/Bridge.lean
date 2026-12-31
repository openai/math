module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Hot
public import OAI.Combinatorics.Langlands.Crossing.TwoOrders

/-!
# Single crossing, clock form
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Combinatorics.Langlands

open Filter Real
open scoped Ac Topology

open Classical
variable {I : Type}

/-- Catalyst. One boundary wire and, per order, a middle wire.
Parameter z is the required energy increment at **y** step
(= delta on x offer). -/
structure Bridge (t : Timer I) (L : Label I) (z : I → ℝ) (τ c : ℝ) where
  u : Block I
  v : Block I
  r : Block I
  hotU : Hot t u τ 0
  hotV : Hot t v τ c
  hotR : Hot t r τ c
  ev : u.energy - v.energy = z
  er : r.energy - u.energy = z
  ax : Masks u v L
  ay : Masks v u L
  byx : Masks r u L
  byy : Masks u r L
  identity : ∀ᶠ i in t.fl, ∀ l k,
    ay i k * ax i l + byx i l * byy i k = if k = l then 1 else 0

abbrev fee (a b τ : ℝ) := 1 + (b^2-a^2)/(2*τ)

lemma get_bridge (two : Crossing.TwoOrders.{0,0}) {t : Timer I}
    {L : Label I} {z a b τ} (rz : Rate t z a) (s : Slack t L b)
    (ha : |a| < b) (ht : τ ∈ Set.Ioc (0:ℝ) 1) :
    Nonempty (Bridge t L z τ (fee a b τ)) := by
  obtain ⟨d,hd,s⟩ := s
  obtain ⟨e,he,heb⟩ := exists_between (max_lt hd ha)
  obtain ⟨m,hm,k⟩ := two e b a τ ((le_max_right ..).trans_lt he).le heb ht.1 ht.2
  have event := ((t.N_top.prodMk rz).eventually k).and
    (s.bound.plain ((le_max_left ..).trans_lt he))
  obtain ⟨A,hA,h⟩ := eventually_iff_exists_mem.mp event
  let u (i) := m (t.N i)
  let w (i) := log (u i)
  have g (i) (hi : i ∈ A) :
      ∃ v r : ℕ,
        (0 < v ∧ log v ∈ Set.Icc ((w-z) i) ((w-z) i + fee a b τ)) ∧
        (0 < r ∧ log r ∈ Set.Icc ((w+z) i) ((w+z) i + fee a b τ)) ∧
        Nonempty (Crossing.Factors ℚ (L i) (u i) v r) := by
    let := Fintype.ofFinite (L i)
    obtain ⟨⟨_,v,r,l,n,_,p,q,F⟩,small⟩ := h i hi
    have zu := div_mul_cancel₀ (z i) (t.N_pos i).ne'
    dsimp only at p q
    rw [zu] at p q
    exact ⟨v,r,⟨l,p⟩,⟨n,q⟩,F _ _ (by rw [← Nat.card_eq_fintype_card]; exact small)⟩
  choose! v r hv hr hF using g
  let U := Block.shape u w
  let V := Block.shape v (w-z)
  let R := Block.shape r (w+z)
  let M (X Y : Block I) (i) := L i → Matrix (Y.box i).Ix (X.box i).Ix ℚ
  have matrices (i) (hi : i ∈ A) :
      ∃ (ax : M U V i) (ay : M V U i) (bx : M R U i) (byy : M U R i),
        ∀ l k, ay k * ax l + bx l * byy k = if k = l then 1 else 0 := by
    let su : (U.box i).Ix ≃ Fin (u i) := (Box.model _).index
    let sv : (V.box i).Ix ≃ Fin (v i) := (Box.model _).index
    let sr : (R.box i).Ix ≃ Fin (r i) := (Box.model _).index
    obtain ⟨F⟩ := hF i hi
    refine ⟨fun l => (F.a l).submatrix sv su, fun l => (F.b l).submatrix su sv,
      fun l => (F.a' l).submatrix su sr, fun l => (F.b' l).submatrix sr su, fun l k => ?_⟩
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    change (F.b k * F.a l + F.a' l * F.b' k).submatrix su su = _
    rw [F.identity]
    simp only [eq_comm (a := l) (b := k)]
    split
    · exact Matrix.submatrix_one_equiv _
    · rfl
  have (X Y : Block I) (i) : Nonempty (M X Y i) := ⟨0⟩
  choose! ax ay bx byy iden using matrices
  have eA : ∀ᶠ i in t.fl, i ∈ A := hA
  have hu : Tendsto (fun i => w i / t.N i ^ 2) t.fl (𝓝 τ) := hm.comp t.N_top
  refine ⟨U,V,R, Hot.shape ?_ hu,
    Hot.shape (eA.mono hv) ?_,Hot.shape (eA.mono hr) ?_,
    sub_sub_cancel w z, add_sub_cancel_left w z,ax,ay,bx,byy,eA.mono iden⟩
  · exact eA.mono fun i hi => ⟨(h i hi).1.1,le_rfl,(add_zero _).ge⟩
  · simpa only [Pi.sub_apply, sub_div, sub_zero] using hu.sub rz.tiny
  · simpa only [Pi.add_apply, add_div, add_zero] using hu.add rz.tiny

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
