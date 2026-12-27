module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Wiring.Wire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Boost

@[expose] public section
noncomputable section

/-!
Two shops, both purchased via side splits. The marker works on
integer wires and requires absolute base; the prefix works over
the whole ring and uses digits.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Wiring

open NumberField Gates

variable {F K A R : Type} [Field F] [NumberField F] [Places F]
  [Field K] [NumberField K] [CommRing R]

section
variable [Spectra R] [Gates.Spectral R] {ι : Type} [Fintype ι] {f : ι → R}
  {l : Line} {a T : ℝ}

private lemma below (h : ∀ i, Below l (f i) a) : Below l (∑ i, f i) a := by
  intro z hz
  obtain ⟨i,-,hi⟩ := live_sum hz
  exact h i z hi

private lemma above (h : ∀ i, Above l (f i) a) : Above l (∑ i, f i) a := by
  intro z hz
  obtain ⟨i,-,hi⟩ := live_sum hz
  exact h i z hi

private lemma short (h : ∀ i, Short (f i) T) : Short (∑ i, f i) T :=
  fun l => ⟨below (fun i => (h i l).1),above (fun i => (h i l).2)⟩

lemma total [Nonempty ι] {x y z : ι → R}
    (h : ∀ i, CutPair l a T (x i) (y i) (z i)) :
    CutPair l a T (∑ i, x i) (∑ i, y i) (∑ i, z i) where
  eq_add := by simp_rw [(h _).eq_add,Finset.sum_add_distrib]
  pos := (h (Classical.arbitrary _)).pos
  high := below (fun i => (h i).high)
  low := above (fun i => (h i).low)
  short_y := short (fun i => (h i).short_y)
  short_z := short (fun i => (h i).short_z)

end

variable (X : Stock F A) (e : Axis)
variable {B N : ℝ}

private lemma coord (ν : R →+* 𝓞 K) (l : Line) (a : ℝ)
    (hb : 1 ≤ B) (hn : 10000 ≤ N) (hl : Real.log B ≤ N)
    {x : Wire A ℤ} (hx : Thin x (B*N)) (s : ℤ →+ R) :
    (booth ν X e).Buys (1/N^2) (fun u =>
      ∃ y z, x = y + z ∧ Thin y (B*N^7) ∧ Thin z (B*N^7) ∧
        ∀ t ∈ u, CutPair l a (N^8) (t (s ∘ x)) (t (s ∘ y)) (t (s ∘ z))) := by
  have one : 1 ≤ N := by linarith
  have np : 0 < N := zero_lt_one.trans_le one
  have bp : 0 < B := zero_lt_one.trans_le hb
  refine cut X e ν hx (one_le_mul_of_one_le_of_one_le hb one) (by positivity)
    (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ one) |>.trans (by norm_num)) ?_ ?_ l a s
  · calc
      _ = 20 * (B * N) * N^2 := by simp
      _ ≤ N^4 * (B * N) * N^2 := by
        gcongr; exact le_trans (by linarith) (le_self_pow₀ one (by decide))
      _ = _ := by ring
  · have : 1 + Real.log (B*N) ≤ N^3 := by
      rw [Real.log_mul bp.ne' np.ne']
      refine le_trans ?_ (pow_le_pow_right₀ one (show 2 ≤ 3 by decide))
      nlinarith only [Real.log_le_sub_one_of_pos np,hl,hn]
    unfold Stock.Side.window
    rw [div_pow, one_pow, one_div, div_inv_eq_mul]
    calc
      _ ≤ 10000 * N^3 * (N^2)^2 := by gcongr
      _ ≤ N * N^3 * (N^2)^2 := by gcongr
      _ = _ := by ring

variable (K) in
/-- Integer shop. -/
abbrev markerShop : Shop (Wire A ℤ) where
  Small := Thin
  base := 10000
  base_ge := by norm_num
  zero := by intro; simp
  mono h k := Thin.mono h k
  add h g i := by
    rw [Pi.add_apply,Int.cast_add]
    exact (abs_add_le ..).trans (add_le_add (h i) (g i))
  neg h i := by simpa using h i
  mul h g i := by
    rw [Pi.mul_apply,Int.cast_mul,abs_mul]
    exact mul_le_mul (h i) (g i) (abs_nonneg _) ((abs_nonneg _).trans (h i))
  tickets := booth (Int.castRingHom (𝓞 K)) X e
  split l a {x B N} hx hb hn hl := by
    have one : 1 ≤ N := by linarith
    have buys := coord X e (Int.castRingHom (𝓞 K)) l a hb hn hl
      (hx.mono (le_mul_of_one_le_right (by linarith) one)) (.id _)
    refine (buys.le (one_div_le_one_div_of_le (by linarith)
      (le_self_pow₀ one (by decide)))).map ?_
    rintro u ⟨y,z,h,hy,hz,p⟩
    have le : B*N^7 ≤ B*N^8 := by gcongr; linarith
    exact ⟨_,_,h,hy.mono le,hz.mono le,p⟩
variable {b : Basis K} {H : ℝ}

def Full (x : Wire A (𝓞 K)) (B : ℝ) : Prop :=
  ∀ i, House (x i) B

private def coeff (b : Basis K) (i : Coord K) : ℤ →+ 𝓞 K :=
  { toFun := (· • b i)
    map_zero' := zero_smul ..
    map_add' := fun _ _ => add_smul .. }

private def pack (b : Basis K) (y : Coord K → Wire A ℤ) : Wire A (𝓞 K) :=
  ∑ i, coeff b i ∘ y i

private lemma full (gr : Grain b H) (hn : Real.exp H ≤ N)
    {y : Coord K → Wire A ℤ} (hy : ∀ i, Thin (y i) (B*N^7)) :
    Full (pack b y) (B*N^8) := by
  intro j
  have box : Box b (pack b y j) (B*N^7) := by
    have eq : pack b y j = b.equivFun.symm (fun i => y i j) := by
      simp [pack,coeff,Module.Basis.equivFun_symm_apply]
    intro i
    rw [eq]
    change |(b.equivFun _ i : ℝ)| ≤ _
    rw [b.equivFun.apply_symm_apply]
    exact hy i j
  rw [pow_succ,← mul_assoc]
  exact (gr.house box).mono (mul_le_mul_of_nonneg_left hn box.nonneg)

variable (gr : Grain b H)

include gr in
private theorem bundle (l : Line) (a : ℝ) {x : Wire A (𝓞 K)} (hx : Full x B)
    (hb : 1 ≤ B) (hn : 10000 * Real.exp H ≤ N) (hl : Real.log B ≤ N) :
    (booth (.id (𝓞 K)) X e).Buys (1/N) (fun u =>
      ∃ y z, x = y + z ∧ Full y (B*N^8) ∧ Full z (B*N^8) ∧
        ∀ t ∈ u, CutPair l a (N^8) (t x) (t y) (t z)) := by
  have e1 := Real.one_le_exp gr.pos.le
  have en : Real.exp H ≤ N := by linarith
  have np : 0 < N := by linarith
  let f i (j : A × ℕ) := b.repr (x j) i
  have hf (i) : Thin (f i) (B*N) := fun j =>
    (gr.box (hx j) i).trans (mul_le_mul_of_nonneg_left en (by linarith))
  have eq : pack b f = x := by
    ext1 j
    simpa only [pack,Finset.sum_apply] using! b.sum_repr (x j)
  have cost : Fintype.card (Coord K) * (1/N^2) ≤ 1/N := by
    rw [card_coord]
    field_simp
    linarith [Real.add_one_le_exp H,gr.deg_le]
  have buys := Ticket.Buys.several (fun i =>
    coord X e (.id (𝓞 K)) l a hb (by linarith) hl (hf i) (coeff b i))
  refine (buys.le cost).map ?_
  intro u h
  choose v sub y z s wy wz promise using h
  refine ⟨_,_,?_,full gr en wy,full gr en wz,?_⟩
  · rw [← eq]
    unfold pack
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [s]
    ext1
    exact map_add ..
  · intro t ht
    rw [← eq]
    simp only [pack,map_sum]
    exact total (fun i => promise i t (sub i ht))

/-- Full ring shop. -/
abbrev fullShop (gr : Grain b H) : Shop (Wire A (𝓞 K)) where
  Small := Full
  base := 10000 * Real.exp H
  base_ge := by linarith [Real.one_le_exp gr.pos.le]
  zero _ := House.zero
  mono h k i := (h i).mono k
  add h g i := (h i).add (g i)
  neg h i := (h i).neg
  mul h g i := (h i).mul (g i)
  tickets := booth (.id _) X e
  split l a {_ _ _} h hb hn hl := by exact bundle X e gr l a h hb hn hl

lemma digits : @Digits _ _ (fullShop X e gr) := by
  let := fullShop X e gr
  constructor
  intro x B hx hb
  have le : 6 * Real.exp H ≤ 10000 * Real.exp H := by gcongr; norm_num
  obtain ⟨n,hn,f⟩ := gr.digit (le.trans hb.le)
  choose y z s hy hz using (fun i => f _ (hx i))
  refine ⟨n,y,z,hn,?_,fun i => (hy i).mono le,hz⟩
  ext1 i
  simpa using s i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Wiring
