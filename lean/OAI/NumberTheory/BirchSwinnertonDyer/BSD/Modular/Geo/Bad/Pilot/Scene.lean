module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Pilot

/-!
# From graph and tail tests to full-level identities

For the resulting tame inertia relations on full-level Kummer classes,
see [`Bad.singer_geoF`](../../Results.lean).
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
open BSD.Common

namespace Pilot
open Auto.GL2 (upper diag)

variable {q : Nat.Primes}

private lemma reduce_coset (h : HQ q) (a : (ZMod q)ˣ) :
    (∃ r u, diag 1 a * h = upper r * h * diag 1 a * upper u) ∨
    (∃ r u, diag 1 a * h = upper r * h * diag a 1 * upper u) := by
  by_cases hz : h 1 0 = 0
  · have hd := h.det.ne_zero
    rw [Auto.GL2.det_eq,hz,mul_zero,sub_zero] at hd
    obtain ⟨u,hu⟩ := (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hd)).dvd
      (a := h 0 1 - h 0 1 * a)
    refine .inl ⟨0,u,?_⟩
    rw [Auto.GL2.upper_zero, one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Auto.GL2.mul_apply,hz]
    · exact sub_eq_iff_eq_add.mp hu
    · exact mul_comm _ _
  obtain ⟨c,hc⟩ := (a.isUnit.mul (isUnit_iff_ne_zero.mpr hz)).dvd (a := (a : ZMod q) - 1)
  refine .inr ⟨-(c * h 0 0),c * h 1 1,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Auto.GL2.mul_apply]
  · linear_combination -(h 0 0) * hc
  · linear_combination -(h 0 0) * c * h 1 1 * hc
  · exact mul_comm _ _
  · linear_combination h 1 1 * hc

variable {L : Type} [CommRing L] [Algebra ℂ L] {p : Pilot q L}
    {a : (ZMod q)ˣ} {v : Widget q L}

private lemma slide (ho : ProxOuter p.D p.t p.T a) (hv : v.Gauss p.t) :
    (∃ u, v.Prox (p.op 1 1) (p.op 0 (diag 1 a * upper u))) ∨
    (∃ u, v.Prox (p.op 1 1) (p.op 0 (diag a 1 * upper u))) := by
  obtain ⟨h,h₁,h₂⟩ := p.outer ho v hv
  have aux (r u e) (he : diag 1 a * h = upper r * h * e * upper u) :
      v.Prox (p.op 1 1) (p.op 0 (e * upper u)) := by
    refine h₁.trans ?_
    simpa only [zero_add,one_mul,mul_assoc,he]
      using p.prox_right (h₂ r) 0 (e * upper u)
  rcases reduce_coset h a with ⟨r,u,e⟩|⟨r,u,e⟩
  · exact .inl ⟨u,aux _ _ _ e⟩
  · exact .inr ⟨u,aux _ _ _ e⟩

private def num : Fin 4 → ℕ := ![2,1,1,0]
private def mat (a : (ZMod q)ˣ) : Fin 4 → HQ q :=
  ![1,diag 1 a,diag a 1,diag a 1 * diag 1 a]
private def mats (a : (ZMod q)ˣ) (i : Fin 4 × ZMod q) : HQ q :=
  mat a i.1 * upper i.2

/-- Expand diamond into four packets averaged on the right by upper
unipotents. Signed weights cancel in any outer specialization. -/
private lemma balance (ho : ProxOuter p.D p.t p.T a) (hv : v.Gauss p.t)
    (w : Fin 4 × ZMod q → ℤ)
    (hw : ∀ i j, v.Prox (p.op (num i.1) (mats a i)) (p.op (num j.1) (mats a j)) → w i = w j) :
    (∑ u, w (0,u)) + (∑ u, w (3,u)) = (∑ u, w (1,u)) + (∑ u, w (2,u)) := by
  have aux {e : HQ q} {r}
      (hs : v.Prox (p.op 1 1) (p.op 0 (e * upper r)))
      {i j} (hn : num i = 1 + num j) (hm : mat a j = e * mat a i)
      (ht : ∃ u, upper r * mat a i = mat a i * upper u) :
      ∑ u, w (i,u) = ∑ u, w (j,u) := by
    obtain ⟨u,hu⟩ := ht
    refine Fintype.sum_equiv (Equiv.addLeft u) _ _ fun k => hw _ _ ?_
    have hp := p.prox_right hs (num j) (mat a i * upper k)
    rw [zero_add,one_mul,mul_assoc e,← mul_assoc (upper r),hu] at hp
    simpa only [mats,hn,hm,Equiv.coe_addLeft,Auto.GL2.upper_add,mul_assoc] using hp
  have top r : ∃ u, upper r * mat a 0 = mat a 0 * upper u := ⟨r,by simp [mat]⟩
  rcases slide ho hv with ⟨r,hs⟩|⟨r,hs⟩
  · apply congrArg₂ (· + ·)
    · exact aux hs rfl (mul_one _).symm (top r)
    · symm
      exact aux hs rfl (by simp [mat,Auto.GL2.diag_mul]) (normalize a 1 r)
  · rw [add_comm]
    apply congrArg₂ (· + ·)
    · symm
      exact aux hs rfl rfl (normalize 1 a r)
    · exact aux hs rfl (mul_one _).symm (top r)

variable {m : ℕ} {x : Kum m L}

private def signs {B : Type} [AddCommGroup B] (x : B) : Fin 4 → B := ![x,-x,-x,x]

private lemma diamond_row (ho : ProxOuter p.D p.t p.T a) (hv : v.Gauss p.t)
    (x : Kum m L) :
    v.Row (fun i => p.op (num i.1) (mats a i)) (fun i => signs x i.1) := by
  intro w hw
  have he := congrArg (· • x) (balance ho hv w hw)
  rw [add_smul,add_smul] at he
  rw [Fintype.sum_prod_type,Fin.sum_univ_four]
  simp [← Finset.sum_smul,signs]
  rw [eq_sub_of_add_eq he]
  abel

private lemma diamond_expand (hx : UFixed p.D x) (a : (ZMod q)ˣ) :
    (∑ i, p.act (num i.1) (mats a i) (signs x i.1)) =
      q.val • diamond p.D p.T a x := by
  have aux (j : Fin 4) (u : ZMod q) :
      p.act (num j) (mats a (j,u)) x = p.act (num j) (mat a j) x := by
    simpa only [mats,act_act,add_zero] using
      congrArg (p.act (num j) (mat a j)) (p.u_iff.mp hx u)
  rw [Fintype.sum_prod_type,Fin.sum_univ_four]
  simp [signs,aux,ZMod.card]
  simp [p.diamond_eq,mat,num,smul_sub]
  abel

private lemma super_row [Fintype (HQ q)] (hm : ¬ q.val ∣ m)
    (ho : ProxOuter p.D p.t p.T a) (hv : v.Gauss p.t)
    (hx : Super p.D x) :
    v.Row (p.op 0) (fun g => p.act 0 g⁻¹ x) := by
  intro w hw
  obtain ⟨h,_,hh⟩ := p.outer ho v hv
  let f g := w g • p.act 0 g⁻¹ x
  let e (u) : HQ q := h⁻¹ * upper (-u) * h
  have he u g : f (e u * g) = w g • p.act 0 ((g⁻¹ * h⁻¹) * upper u * h) x := by
    have hp := p.prox_right (hh (-u)) 0 g
    rw [add_zero,one_mul] at hp
    unfold f e
    rw [hw _ _ hp]
    simp [mul_assoc]
  have ht : (∑ u, ∑ g, f (e u * g)) = 0 := by
    rw [Finset.sum_comm]
    simp [he, ← Finset.smul_sum,p.super_pair hx]
  have hz u : ∑ g, f (e u * g) = ∑ g, f g := Equiv.sum_comp (Equiv.mulLeft (e u)) f
  exact cancel hm (show q.val • ∑ g, f g = 0 by simpa [hz,ZMod.card] using ht)

private lemma diamond_outer (hm : ¬ q.val ∣ m) (ho : ProxOuter p.D p.t p.T a)
    (hv : v.Gauss p.t) (hL : v.Level)
    (hx : UFixed p.D x) : v.Silent (diamond p.D p.T a x) := by
  apply Widget.Silent.coprime (q.2.coprime_iff_not_dvd.mpr hm)
  rw [← diamond_expand hx]
  exact (diamond_row ho hv x).silent hm hL (fun _ => ⟨_,p.op_above _ _⟩)

private lemma super_outer (hm : ¬ q.val ∣ m) (ho : ProxOuter p.D p.t p.T a)
    (hv : v.Gauss p.t) (hL : v.Level)
    (hx : Super p.D x) : v.Silent x := by
  obtain ⟨h,_,hh⟩ := p.outer ho v hv
  have he := congrArg (Kum.map v.pt) (p.super_pair hx h⁻¹ h)
  apply Widget.Silent.coprime (q.2.coprime_iff_not_dvd.mpr hm)
  have hr (u) := p.prox_eq hm hL (hh u) x
  simpa [map_sum,hr,p.act_id,ZMod.card,Widget.Silent] using he

namespace Scene

variable {s : L} {N : HQ q} (S : p.Scene s N) (ho : ProxOuter p.D p.t p.T a)
include S ho

private lemma diamond_graph (hm : ¬ q.val ∣ m)
    (hx : UFixed p.D x) (hz : Hidden q s x) : diamond p.D p.T a x = 0 := by
  apply cancel hm
  rw [← diamond_expand hx]
  refine S.row hm (fun (i : Fin 4 × ZMod q) => num i.1) (mats a) (fun i => signs x i.1)
    ?_ (fun _ hv => diamond_row ho hv x)
  rintro ⟨i,k⟩
  fin_cases i
  exacts [hz,hz.neg,hz.neg,hz]

private lemma diamond_hidden (hm : ¬ q.val ∣ m)
    (hx : UFixed p.D x) (hc : x.Clean ℂ) : Hidden q s (diamond p.D p.T a x) := by
  have h₀ : Hidden q p.t (diamond p.D p.T a x) :=
    ⟨p.diamond_clean hc a, fun v hv => diamond_outer hm ho hv (S.level v hv) hx⟩
  refine ⟨h₀.clean, ?_⟩
  intro v hv
  by_cases ht : v.Gauss p.t
  · exact h₀.silent v ht
  have h₁ := (S.tails hm _ h₀ v hv ht).1
  rw [p.loop_u (p.diamond_u hx a)] at h₁
  exact Widget.Silent.coprime (q.2.coprime_iff_not_dvd.mpr hm) h₁

private lemma super_graph [IsArtinianRing L] (hm : ¬ q.val ∣ m)
    (hx : Super p.D x) (hz : Hidden q s x) : Nat.card (HQ q) • x = 0 := by
  let := Fintype.ofFinite (HQ q)
  have hm' (g : HQ q) : Hidden q s (p.act 0 g⁻¹ x) :=
    hz.map _ (p.op_above _ _) (S.fix _ _)
  have h := S.row hm (fun _ => 0) id (fun g => p.act 0 g⁻¹ x) hm'
    (fun _ hv => super_row hm ho hv hx)
  simpa [act_act,p.act_id,Nat.card_eq_fintype_card] using h

private lemma super_outer_hidden (hm : ¬ q.val ∣ m)
    (hx : Super p.D x) (hc : x.Clean ℂ) : Hidden q p.t x :=
  ⟨hc,fun v hv => super_outer hm ho hv (S.level v hv) hx⟩

theorem finish [IsArtinianRing L] : FGeo p.D p.T a N where
  square hm _ hc hx := diamond_graph S ho hm (p.diamond_u hx a) (diamond_hidden S ho hm hx hc)
  sums hm x hc hx := by
    have hy := super_outer_hidden S ho hm hx hc
    have aux (d n : ℕ) (g : HQ q)
        (h : ∀ v : Widget q L, v.Gauss s → ¬ v.Gauss p.t → v.Silent (p.loop d n g x)) :
        Nat.card (HQ q) • p.loop d n g x = 0 := by
      have hs := p.super_loop hx d n g
      have hz := super_outer_hidden S ho hm hs (p.loop_clean hc d n g)
      apply super_graph S ho hm hs
      refine ⟨hz.clean,fun v hv => ?_⟩
      by_cases ht : v.Gauss p.t
      · exact hz.silent v ht
      · exact h v hv ht
    rw [← p.loop_scalar, ← p.loop_torus]
    exact ⟨aux _ _ _ (fun v hv ht => (S.tails hm x hy v hv ht).2.1),
      aux _ _ _ (fun v hv ht => (S.tails hm x hy v hv ht).2.2)⟩

end Scene
end Pilot
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
