module

public import OAI.ArithmeticGeometry.Langlands.Sen.Ice.Matrix

/-! # Finite inertia from ramification input -/

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Sen.Ice

open Analysis.Langlands NumberTheory.Langlands

open scoped MNA
open Filter Topology

variable {p : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d]
variable {H : Subgroup (Gp p)} (ρ : H →* M d ℚ_[p])

def low (n : ℕ) (g : H) := Deep p (ρ g - 1) n

lemma low_inv {n m : ℕ} {g : H} (hi : low ρ m g⁻¹) (h : low ρ n g) :
    low ρ n g⁻¹ := by
  unfold low at *
  have t := (hi.mul h).mono (show (n:ℝ) ≤ m + n by linarith)
  rw [sub_mul, mul_sub, ← map_mul, inv_mul_cancel, map_one, mul_one, one_mul] at t
  apply Deep.symm
  simpa only [sub_add_cancel] using t.add h

lemma low_mul {n : ℕ} {g h : H} (k : low ρ n g) (l : low ρ n h) : low ρ n (g*h) := by
  unfold low at *
  rw [map_mul, show ρ g * ρ h - 1 =
    (ρ g - 1) * (ρ h - 1) + (ρ g - 1) + (ρ h - 1) by
      rw [sub_mul, one_mul, mul_sub, mul_one]; abel]
  exact (((k.mul l).mono (by linarith)).add k).add l


def both (n : ℕ) : Subgroup H where
  carrier := {g | low ρ n g ∧ low ρ n g⁻¹}
  one_mem' := by simp [low]
  mul_mem' h k := ⟨low_mul ρ h.1 k.1, by rw [mul_inv_rev]; exact low_mul ρ k.2 h.2⟩
  inv_mem' h := ⟨h.2, by rw [inv_inv]; exact h.1⟩

def layer (n : ℕ) := (both ρ n).map H.subtype

lemma layer_le (n : ℕ) : layer ρ n ≤ H := by rintro _ ⟨g,_,rfl⟩; exact g.property

lemma layer_step (n : ℕ) : layer ρ (n+1) ≤ layer ρ n := by
  rintro _ ⟨g,⟨h,k⟩,rfl⟩
  have t : (n:ℝ) ≤ (↑(n+1 : ℕ):ℝ) := by norm_cast; omega
  exact ⟨g,⟨Deep.mono h t, Deep.mono k t⟩,rfl⟩

lemma layer_iff (n : ℕ) (g : H) :
    (g : Gp p) ∈ layer ρ n ↔ low ρ n g ∧ low ρ n g⁻¹ :=
  Subgroup.mem_map_iff_mem H.subtype_injective

lemma layer_open (o : Open H) (ct : Continuous ρ) (n : ℕ) : Open (layer ρ n) := by
  have s : IsOpen {g | low ρ n g} := by
    have E : {g | low ρ n g} = ρ ⁻¹' Metric.closedBall 1 (pRad p n) := by
      ext; simp [low, Deep, dist_eq_norm]
    rw [E]
    exact (IsUltrametricDist.isOpen_closedBall _ (pRad_pos p n).ne').preimage ct
  exact IsOpen.isOpenEmbedding_subtypeVal o |>.isOpenMap _ (s.inter (s.preimage continuous_inv))

def levels [AxAPI] (o : Open H) (f : Pair ρ) {b d₀}
    (hb : Deep p f.B b) (hd : Deep p f.D d₀) : Levels p where
  H := layer ρ
  op := layer_open ρ o f.cont
  step := layer_step ρ
  D := b - 2 + d₀
  witness n _ g ng := by
    let i := Subgroup.inclusion (layer_le ρ n)
    let r := ρ.comp i
    let F : Pair r := f.restr (layer_le ρ n)
    have mem (g) := (layer_iff ρ n (i g)).mp g.property
    have s (g) : Deep p (r g - 1) n := (mem g).1
    have miss : ¬Deep p (r g - 1) (n+1) := by
      intro h
      have k : low ρ (n+1) (i g) := by unfold low; push_cast; exact h
      exact ng ((layer_iff ρ (n+1) (i g)).mpr ⟨k,low_inv ρ (mem g).2 k⟩)
    rw [Deep, Matrix.norm_le_iff (pRad_nonneg ..)] at miss
    obtain ⟨u,v,m⟩ := not_forall.mp miss |>.imp fun u => not_forall.mp
    have t := snap ((s g).of_norm_le (MNA.entry_le _ u v)) m
    refine ⟨entry r F.cont s u v, ?_, F.near (layer_open ρ o f.cont _) hb hd s u v, ?_⟩
    · rw [← sub_self (n:ℝ)]
      exact t.div (depth_p_pow p n)
    intro h j dh hh
    have k : Deep p (r h - 1) (n+j+1 : ℕ) := ((layer_iff ρ _ (i h)).mp hh).1
    have z := dh.deep_iff.mp
      ((k.of_norm_le (MNA.entry_le _ u v)).div (depth_p_pow p n).shallow)
    push_cast at z; linarith

lemma vanish [AxAPI] (U : Fuel p) (o : Open H) (f : Pair ρ)
    (g : H) (hg : (g : Gp p) ∈ AbsGal.inertia ℚ_[p])
    (k : (g : Gp p) ∈ layer ρ 2) : ρ g = 1 := by
  obtain ⟨_,hb⟩ := exists_deep p f.B
  obtain ⟨_,hd⟩ := exists_deep p f.D
  have climb (n) (hn : 2 ≤ n) : (g : Gp p) ∈ layer ρ n := by
    induction n, hn using Nat.le_induction with
    | base => exact k
    | succ n hn ih => exact rounds U (levels ρ o f hb hd) n hn ⟨_,ih⟩ hg
  by_contra h
  obtain ⟨w,e⟩ := exists_pRad_eq p (norm_pos_iff.mpr (sub_ne_zero.mpr h))
  obtain ⟨n,hn⟩ := exists_nat_gt (max 2 w)
  have a : Deep p (ρ g - 1) n :=
    ((layer_iff _ _ _).mp (climb n (by exact_mod_cast (le_max_left ..).trans hn.le))).1
  exact (lt_of_le_of_lt (le_max_right ..) hn).not_ge (pRad_le_pRad.mp (e.le.trans a))

lemma finite [AxAPI] (U : Fuel p) (o : Open H) (f : Pair ρ) :
    (ρ '' {g | (g : Gp p) ∈ AbsGal.inertia ℚ_[p]}).Finite := by
  let S := {g : H | (g : Gp p) ∈ AbsGal.inertia ℚ_[p]}
  choose g hg using fun x : ρ '' S => x.property
  let q (x : ρ '' S) : Gp p ⧸ layer ρ 2 := ((g x : Gp p) : Gp p ⧸ layer ρ 2)
  have := (layer ρ 2).quotient_finite_of_isOpen (layer_open ρ o f.cont _)
  refine Finite.of_injective q ?_
  intro x y he
  have v := vanish ρ U o f ((g x)⁻¹ * g y)
    ((AbsGal.inertia _).mul_mem ((AbsGal.inertia _).inv_mem (hg x).1) (hg y).1)
    (QuotientGroup.eq.mp he)
  apply Subtype.ext
  rw [← (hg y).2, ← mul_inv_cancel_left (g x) (g y), map_mul, v, mul_one, (hg x).2]

public theorem proof [AxAPI] (u : ∀ (p) [Fact p.Prime], Fuel p) : InertiaAPI where
  criterion {p} _ _ _ _ {H} o ρ {B} hu hB := by
    obtain ⟨v,rfl⟩ := hu
    let f : Pair ρ := ⟨v,(v⁻¹).val,v.mul_inv,v.inv_mul,hB⟩
    refine ⟨f.cont, finite ρ (u p) o f, ?_⟩
    have t : ∀ᶠ g : H in 𝓝 1, (g : Gp p) ∈ layer ρ 2 :=
      (IsOpen.preimage continuous_subtype_val (layer_open ρ o f.cont 2)).mem_nhds
        (layer ρ 2).one_mem
    exact t.mono fun g h hg => vanish ρ (u p) o f g hg h

end OAI.ArithmeticGeometry.Langlands.Sen.Ice
