module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Vectors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.LocalRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.H.BadAction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Profile.ProfileCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start.Packets
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.HeckeAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.H.Cofree

/-!
# Profiles of eigenpackets

Local level conditions imply Galois restrictions at q ≠ p. Dually:
integral trace identities on H itself, via transfer from characteristic
zero at levels with the marker at 3. In particular:

* `Occurs.spherical`, `Occurs.iw_new`
* `Eigen.diagonal_eigen`, `X.singer`, `Eigen.nonsplit`
* `X.t_diagonal`, `X.t_new`, `X.no_new`

See `Mazur` for the level lowering statement on H.
The Iwahori Weyl eigenvalue here is −σ.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

namespace Start

open Auto Common B Filter Topology

variable {p q : Nat.Primes} (X : Start p)

variable {X} {ρ : GRep Gℚ (Cp p)} {x : X.V}

namespace Eigen

theorem spherical (hx : X.Eigen ρ x) (hr : X.Lift ρ) (hne : x ≠ 0)
    (hq : q ≠ p) (hfix : FixedAt q ⊤ x) :
    ρ.UnramAt q :=
  (Profile.wave hx).spherical (Profile.regular hr) hne hq hfix

theorem iw_nil (hx : X.Eigen ρ x) (hr : X.Lift ρ) (hne : x ≠ 0)
    (hq : q ≠ p) (hfix : FixedAt q (iw q) x)
    {i j : Gq q} (hi : i ∈ Iq q) (hj : j ∈ Iq q) :
    (ρ (loc q i) - 1) * (ρ (loc q j) - 1) = 0 :=
  (Profile.wave hx).iw_nil (Profile.regular hr) hne hq hfix hi hj

theorem iw_trace (hx : X.Eigen ρ x) (hr : X.Lift ρ) (hne : x ≠ 0)
    (hq : q ≠ p) (hfix : FixedAt q (iw q) x)
    {i : Gq q} (hi : i ∈ Iq q) : ρ.tr (loc q i) = 2 :=
  (Profile.wave hx).iw_trace (Profile.regular hr) hne hq hfix hi

theorem iw_new (hx : X.Eigen ρ x) (hr : X.Lift ρ) (hne : x ≠ 0)
    (hq : q ≠ p) (hnew : NewAt q x)
    {σ : ℤ} (hs : σ ^ 2 = 1) (he : weyl q • x = (-σ) • x) :
    ρ.tr (Frob q) = σ * (q.val + 1) :=
  (Profile.wave hx).iw_new (Profile.regular hr) hne hq hnew hs he

theorem diagonal (hx : X.Eigen ρ x) (hq : q ≠ p) {τ : Gq q} (ht : IsTameGen τ)
    (hfix : FixedAt q (proIw q) x) :
    ρ.tr (loc q τ) • x = delta q τ • x + (delta q τ)⁻¹ • x ∧
      (ρ.tr (loc q τ) = 2 → delta q τ • x = x) :=
  (Profile.wave hx).diagonal hq ht hfix

theorem diagonal_eigen (hx : X.Eigen ρ x) (hne : x ≠ 0)
    (hq : q ≠ p) {τ : Gq q} (ht : IsTameGen τ)
    (hfix : FixedAt q (proIw q) x) {w : (Cp p)ˣ} (he : delta q τ • x = w.val • x) :
    ρ.tr (loc q τ) = w.val + (w⁻¹).val :=
  (Profile.wave hx).diagonal_eigen hne hq ht hfix he

theorem iw_of_trace (hx : X.Eigen ρ x) (hq : q ≠ p) {τ : Gq q} (ht : IsTameGen τ)
    (hfix : FixedAt q (proIw q) x) (he : ρ.tr (loc q τ) = 2) :
    FixedAt q (iw q) x :=
  (Profile.wave hx).iw_of_trace hq ht hfix he

theorem nonsplit (hx : X.Eigen ρ x) (hr : X.Lift ρ) (hne : x ≠ 0)
    (hq : q ≠ p) {τ : Gq q} (ht : IsTameGen τ) (hs : Super q x)
    {z : (Cp p)ˣ} (hz : z.val + (z⁻¹).val = ρ.tr (loc q τ)) :
    z ^ (q.val - 1) ≠ 1 :=
  (Profile.wave hx).nonsplit (Profile.regular hr) hne hq ht hs hz

end Eigen

/-- A nonsplit torus generator omitting both inertia eigenvalues on each
super packet. Apply also with z⁻¹. -/
theorem singer (X : Start p) (hq : q ≠ p) {τ : Gq q} (ht : IsTameGen τ) :
    ∃ n, Singer n ∧ ∀ ρ (x : X.V),
      X.Eigen ρ x → X.Lift ρ → x ≠ 0 → Super q x →
      ∀ z : (Cp p)ˣ, z.val + (z⁻¹).val = ρ.tr (loc q τ) →
        hereF q n • x ≠ z.val • x := by
  obtain ⟨n,hn,he⟩ := Profile.singer X.packet hq ht
  exact ⟨n,hn,fun _ _ hx hr => he _ _ (Profile.wave hx) (Profile.regular hr)⟩

namespace Occurs

variable {S : Set X.H}

theorem spherical (h : X.Occurs S ρ) (hq : q ≠ p)
    (hs : ∀ x ∈ S, FixedAt q ⊤ x) :
    ρ.UnramAt q := by
  obtain ⟨hr,x,hne,hx,hm⟩ := h
  exact hx.spherical hr hne hq (x.fixedAt_iff.mpr (fun u => hs _ (hm u)))

theorem iw_nil (h : X.Occurs S ρ) (hq : q ≠ p)
    (hs : ∀ x ∈ S, FixedAt q (iw q) x)
    {i j : Gq q} (hi : i ∈ Iq q) (hj : j ∈ Iq q) :
    (ρ (loc q i) - 1) * (ρ (loc q j) - 1) = 0 := by
  obtain ⟨hr,x,hne,hx,hm⟩ := h
  exact hx.iw_nil hr hne hq (x.fixedAt_iff.mpr (fun u => hs _ (hm u))) hi hj

theorem iw_trace (h : X.Occurs S ρ) (hq : q ≠ p)
    (hs : ∀ x ∈ S, FixedAt q (iw q) x)
    {i : Gq q} (hi : i ∈ Iq q) :
    ρ.tr (loc q i) = 2 := by
  obtain ⟨hr,x,hne,hx,hm⟩ := h
  exact hx.iw_trace hr hne hq (x.fixedAt_iff.mpr (fun u => hs _ (hm u))) hi

theorem iw_new (h : X.Occurs S ρ) (hq : q ≠ p)
    {σ : ℤ} (hσ : σ ^ 2 = 1) (hs : ∀ x ∈ S, NewAt q x ∧ weyl q • x = (-σ) • x) :
    ρ.tr (Frob q) = σ * (q.val + 1) := by
  obtain ⟨hr,x,hne,hx,hm⟩ := h
  exact hx.iw_new hr hne hq ((x.newAt_iff q).mpr (fun u => (hs _ (hm u)).1)) hσ
    (Spectral.ext fun u => (hs _ (hm u)).2)

end Occurs

/-! ## Transfer to torsion -/

variable (X)

/- Uses Auto cofreeness API for divisibility. Only these inputs use it here. -/

private theorem lift_level (K : Level) (hn : K ≤ neat)
    (x : X.H) (hx : Fixed K x) :
    ∃ y, Fixed K y ∧ p.val • y = x := by
  exact H.divisible hn hx

private theorem lift_new (K : Level) (h3 : q ≠ prime3) (hn : K ≤ neat)
    (hk : K q = iw q)
    (x : X.H) (hx : Fixed K x) (hx' : NewAt q x) :
    ∃ y, (Fixed K y ∧ NewAt q y) ∧ p.val • y = x := by
  simpa only [and_assoc] using H.divisible_new hn h3 hk hx hx'

private theorem shrink_level (h3 : q ≠ prime3) {L : LocalLevel q}
    {x : X.H} (hx : FixedAt q L x) :
    ∃ K, K ≤ neat ∧ K q = L ∧ Fixed K x := by
  obtain ⟨K,hK⟩ := x.smooth
  exact ⟨(K ⊓ neat).update q L, (update_le_neat L h3).mpr inf_le_right, by simp,
    (hK.mono inf_le_left).update hx⟩

/-- Induction on packets for vectors subject to a level condition at
one prime away from the marker. -/
theorem packets_at (h3 : q ≠ prime3) (L : LocalLevel q)
    (P : X.H → Prop) (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (eigen : ∀ ρ, X.Lift ρ → ∀ x : X.V, x ≠ 0 → X.Eigen ρ x →
      FixedAt q L x → ∀ u, P (x u)) :
    ∀ x, FixedAt q L x → P x := by
  intro x hx
  obtain ⟨K,hn,he,hK⟩ := X.shrink_level h3 hx
  exact X.packets (fixedSpace X.H ℤ K).toAddSubgroup K (fun _ => id)
    (X.lift_level K hn) (fun g _ hy => X.fixed_t hy g)
    P zero (fun a _ b _ => add a b)
    (fun ρ hr y hne hy hm => eigen ρ hr y hne hy
      (((y.fixed_iff (K := K)).mpr hm).fixedAt he))
    x hK

private theorem packets_new_aux (h3 : q ≠ prime3)
    (P : X.H → Prop) (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (eigen : ∀ ρ, X.Lift ρ → ∀ x : X.V, x ≠ 0 → X.Eigen ρ x →
      NewAt q x → ∀ u, P (x u)) :
    ∀ x, NewAt q x → P x := by
  intro x hx
  obtain ⟨K,hn,he,hK⟩ := X.shrink_level h3 hx.fixed
  let S := (fixedSpace X.H ℤ K ⊓ newSpace X.H ℤ q).toAddSubgroup
  exact X.packets S K (fun _ hy => hy.1)
    (fun y hy => X.lift_new K h3 hn he y hy.1 hy.2)
    (X.t_mem S (fun g _ hy => ⟨Fixed.smul hy.1 g,NewAt.smul hy.2 g⟩))
    P zero (fun a _ b _ => add a b)
    (fun ρ hr y hne hy hm => eigen ρ hr y hne hy ((y.newAt_iff q).mpr (fun u => (hm u).2)))
    x ⟨hK,hx⟩

theorem Eigen.neg {X : Start p} {x : X.V} (hx : X.Eigen ρ x) : X.Eigen ρ (-x) :=
  fun _ => by rw [map_neg, hx, smul_neg]

/-- Induction on packets for q-new vectors. -/
theorem packets_new (h3 : q ≠ prime3)
    (P : X.H → Prop) (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (eigen : ∀ ρ, X.Lift ρ → ∀ x : X.V, x ≠ 0 → X.Eigen ρ x →
      NewAt q x → ∀ σ : ℤ, σ ^ 2 = 1 → weyl q • x = (-σ) • x → ∀ u, P (x u)) :
    ∀ x, NewAt q x → P x := by
  apply X.packets_new_aux h3 P zero add
  intro ρ hr x _ hx hn u
  let y := (2 : Cp p)⁻¹ • x
  have hy := hx.smul (2 : Cp p)⁻¹
  have hy' := hn.smul (2 : Cp p)⁻¹
  have eq : x = (y + weyl q • y) + (y + -(weyl q • y)) := by
    rw [add_add_add_comm, add_neg_cancel, add_zero]
    rw [← two_smul (Cp p) y]
    exact (smul_inv_smul₀ (by norm_num) x).symm
  rw [eq, Spectral.add_apply]
  apply add
  · by_cases hz : y + weyl q • y = 0
    · rw [hz]; exact zero
    refine eigen ρ hr _ hz (hy.add (hy.translate _)) (hy'.add hy'.weyl)
      (-1) (by decide) ?_ u
    rw [smul_add, y.central.weyl_weyl, neg_neg, one_smul, add_comm]
  · by_cases hz : y + -(weyl q • y) = 0
    · rw [hz]; exact zero
    refine eigen ρ hr _ hz (hy.add (hy.translate _).neg) (hy'.add hy'.weyl.neg)
      1 (by decide) ?_ u
    rw [smul_add, smul_neg, y.central.weyl_weyl, neg_smul, one_smul, neg_add, neg_neg, add_comm]

/-- In the characteristic-0 spectrum, regular residual Frobenius trace
away from the Steinberg values excludes new packets, so also in torsion. -/
theorem no_new (hp : q ≠ p) (h3 : q ≠ prime3)
    (h : X.r.tr (Frob q) ^ 2 ≠ (q.val + 1)^2) :
    ∀ x : X.H, NewAt q x → x = 0 := by
  apply X.packets_new h3 (· = 0) rfl (fun _ _ ha hb => by rw [ha,hb,add_zero])
  intro ρ hr x hne hx hn σ hs he _
  have hd := hr.red_tr (Frob q)
  rw [hx.iw_new hr hne hp hn hs he] at hd
  have eq := hd.unique ((Reduces.intCast σ).mul ((Reduces.natCast _).add .one))
  exact (h (by rw [eq, mul_pow, ← Int.cast_pow, hs, Int.cast_one, one_mul])).elim

/-- Integral trace–Weyl relation on new vectors. -/
theorem t_new (hp : q ≠ p) (h3 : q ≠ prime3) :
    ∀ x : X.H, NewAt q x → X.t (Frob q) x = (-(q.val + 1) : ℤ) • weyl q • x := by
  refine X.packets_new h3 _ (by simp) ?_ ?_
  · intro a b ha hb; rw [map_add, ha, hb, smul_add, smul_add]
  intro ρ hr x hne hx hn σ hs he u
  have eq : X.vt (Frob q) x = (-(q.val + 1) : ℤ) • weyl q • x := by
    rw [hx, hx.iw_new hr hne hp hn hs he, he, ← mul_smul, neg_mul_neg, mul_comm _ σ,
      ← Int.cast_smul_eq_zsmul (Cp p)]
    simp
  exact congrArg (fun y : X.V => y u) eq

/-- Integral trace–diamond relation at pro-q Iwahori. -/
theorem t_diagonal (hp : q ≠ p) (h3 : q ≠ prime3) {τ : Gq q} (ht : IsTameGen τ) :
    ∀ x : X.H, FixedAt q (proIw q) x →
      X.t (loc q τ) x = delta q τ • x + (delta q τ)⁻¹ • x := by
  refine X.packets_at h3 _ _ (by simp) ?_ ?_
  · intro a b ha hb; rw [map_add, ha, hb, smul_add, smul_add, add_add_add_comm]
  intro ρ _ x _ hx hf u
  exact congrArg (fun y : X.V => y u) ((hx _).trans (hx.diagonal hp ht hf).1)

theorem t_diagonal_hereK (hp : q ≠ p) (h3 : q ≠ prime3)
    {τ : Gq q} (ht : IsTameGen τ)
    {g} (hg : reduceK q g = GL2.diag (tameCyclo q τ) 1)
    {x : X.H} (hx : FixedAt q (proIw q) x) :
    X.t (loc q τ) x = hereK q g • x + (hereK q g)⁻¹ • x := by
  have h := hx.mono ball_le_proIw
  rw [X.t_diagonal hp h3 ht _ hx, delta, ← hg, h.hereF_reduce,
    ← h.hereF_inv, ← map_inv, h.hereF_reduce, map_inv]

end Start
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
