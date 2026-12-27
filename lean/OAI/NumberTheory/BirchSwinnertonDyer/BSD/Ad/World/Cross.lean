module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Translate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.CapsDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cross
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.RawMix

/-!
F.5 hot digit transfer: cyclic translation cost on quantum ghost
bounds displacement on fresh classical hot beacon. Uses F4 crossing
line at just three points. See also OpenAI *Adelic comparison
for tensors and Hodge filtrations*, F.4-5.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
open CAT H.Row _root_.Filter Filter
variable {S : World} {A B : Slot} [Live A] [Live B]



private theorem fall (σ : Reindex A A) (f : ℝ → S.Space A)
    (c : ℝ) (hc : 0 ≤ c) (hf : ∀ s t, edist (f s) (f t) = ENNReal.ofReal (c * |s-t|))
    (h : edist (f 1) (σ ◂ₛ f 1) = edist (f 2) (σ ◂ₛ f 2)) :
    edist (f 1) (σ ◂ₛ f 1) ≤ edist (f 0) (σ ◂ₛ f 0) := by
  by_cases ht : edist (f 0) (σ ◂ₛ f 0) = ⊤
  · simp [ht]
  let x t : S.Neb (f 0) := ⟨f t,by simp [Space.Same,hf]⟩
  let y t : S.Neb (f 0) := ⟨σ ◂ₛ f t, ((x t).same.perm σ).trans (.symm ht)⟩
  have span (z : ℝ → S.Neb (f 0))
      (hz : ∀ s t, edist (z s) (z t) = edist (f s) (f t)) :
      z 1 = mix (1/2) (z 0) (z 2) := by
    have d s t : dist (z s) (z t) = c * |s-t| := by
      rw [← ENNReal.ofReal_eq_ofReal_iff dist_nonneg (by positivity), ← edist_dist, hz, hf]
    apply IsMix.eq_mix _ in_half
    constructor <;> rw [d,d] <;> norm_num <;> linarith
  have h' : edist (x 1) (y 1) = edist (x 2) (y 2) := h
  change edist (x 1) (y 1) ≤ edist (x 0) (y 0)
  simp only [edist_dist, ENNReal.ofReal_eq_ofReal_iff dist_nonneg dist_nonneg,
    ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h' ⊢
  have m := dist_mix_mix_le in_half (x 0) (x 2) (y 0) (y 2)
  rw [← span x (fun _ _ => rfl), ← span y (fun _ _ => Space.edist_perm ..)] at m
  linarith



private theorem peel {C : Slot} [Live C] (x y : S.Space A) (u v : S.Space B) (w : S.Space C)
    (e : Reindex (B * C) A)
    (hx : x = e ◂ₛ (u ⊗ₛ w)) (hy : y = e ◂ₛ (v ⊗ₛ w)) :
    edist x y = edist u v := by rw [hx,hy]; simp

variable [∀ i, AddCommGroup (B i)]

omit [Live A] [Live B] in
private def subWire (j : ∀ i, A i → B i) : Reindex (A*B) (A*B) :=
  fun i => shear (j i)

private theorem transfer (x : S.Space A) (cold hot q : S.Space B)
    (j : ∀ i, A i → B i)
    (hx : subWire j ◂ₛ (x ⊗ₛ cold) = x ⊗ₛ cold)
    (g : ℝ → S.Space (B*B))
    (c : ℝ) (hc : 0 ≤ c) (hg : ∀ s t, edist (g s) (g t) = ENNReal.ofReal (c * |s-t|))
    (h0 : g 0 = cold ⊗ₛ q)
    (h1 : ∀ t, 1 ≤ t → ∃ z, g t = Cross.XP B ◂ₛ (hot ⊗ₛ z)) :
    edist (x ⊗ₛ hot) (subWire j ◂ₛ (x ⊗ₛ hot)) ≤
      edist (x ⊗ₛ q) (subWire j ◂ₛ (x ⊗ₛ q)) := by

  let σ : Reindex (A*(B*B)) (A*(B*B)) := fun i => shear (Y:=B i × B i) fun a => (j i a, j i a)
  have price {t} (ht : 1 ≤ t) :
      edist (x ⊗ₛ g t) (σ ◂ₛ (x ⊗ₛ g t)) =
        edist (x ⊗ₛ hot) (subWire j ◂ₛ (x ⊗ₛ hot)) := by
    obtain ⟨z,e⟩ := h1 t ht
    rw [e]
    apply peel _ _ _ _ z ((Reindex.assoc A B B).trans ((Reindex.refl _).mul (Cross.XP B)))
    · dance; intros; rfl
    · dance
      intro i a b p
      change (a,b-j i a,p+b-j i a) = (a,b-j i a,p+(b-j i a))
      rw [add_sub_assoc]
  rw [← price le_rfl]
  refine (fall σ (fun t => x ⊗ₛ g t) c hc (by simpa using hg)
    ((price le_rfl).trans (price (by norm_num)).symm)).trans (le_of_eq ?_)
  rw [h0]
  apply peel _ _ _ _ cold
    ((Reindex.assoc A B B).trans ((Reindex.refl _).mul (.swap B B)))
  · dance; intros; rfl
  · have e := Space.perm_symm_perm (x ⊗ₛ cold) (subWire j)
    rw [hx] at e
    rw [show x ⊗ₛ (cold ⊗ₛ q) = (.assoc A B B) ◂ₛ ((x ⊗ₛ cold) ⊗ₛ q) from by dance; intros; rfl, ← e]
    dance
    intro i a b p
    change (a,b+j i a-j i a,p-j i a) = (a,b,p-j i a)
    rw [add_sub_cancel_right]

private theorem transfer_mast (x : S.Space A) (r : S.a.Rated B)
    (j : ∀ i, A i → B i)
    (hx : subWire j ◂ₛ (x ⊗ₛ S.mast B 0) = x ⊗ₛ S.mast B 0) :
    let q := S.bare fun _ => S.a.q B (S.k * 1)
    edist (x ⊗ₛ S.mast B 1) (subWire j ◂ₛ (x ⊗ₛ S.mast B 1)) ≤
      edist (x ⊗ₛ q) (subWire j ◂ₛ (x ⊗ₛ q)) := by
  have hk := S.k_pos.le
  refine transfer _ _ _ _ _ hx (fun t => S.bare fun n =>
    S.a.crossTop B (S.k * -(n:ℝ)) (S.k*1) (S.k*1) (S.k*t))
    (S.μ * (√(S.a.rate B / 2) * S.k)) (mul_nonneg S.μ_pos.le (by positivity)) ?_ ?_ ?_
  · intro s t
    apply tendsto_nhds_unique (S.edist_bare ..)
    apply tendsto_const_nhds.congr'
    filter_upwards [S.eventually_above 1] with n hn
    refine congrArg ENNReal.ofReal ?_
    rw [mul_assoc]
    refine congrArg _ ?_
    apply (sq_eq_sq₀ (by positivity) dist_nonneg).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (S.a.rate_nonneg B) (by norm_num)), sq_abs,
      S.a.dist_crossTop_sq r hn le_rfl]
    ring
  · rw [mast_eq, ten_bare]
    apply bare_congr
    filter_upwards [S.eventually_above 0] with n hn
    rw [S.a.crossTop_left, S.a.plane_of_le hn, S.a.plane_of_le le_rfl]
    · rfl
    · linarith
  · intro t ht
    refine ⟨S.bare (fun _ => S.a.plane B (S.k*1) (S.k*t)), ?_⟩
    rw [mast_eq, ten_bare, perm_bare]
    apply bare_congr
    filter_upwards [S.eventually_above 1] with n hn
    rw [S.a.crossTop_right r hn le_rfl (mul_le_mul_of_nonneg_left ht hk), S.a.plane_of_le hn]
    rfl



namespace Sky
variable {X G : Type} [Finite X] [Nonempty X] [Finite G] [AddCommGroup G]

private def pushReg (S : World) (j : X → G) :=
  let e := Block.join S.e.lam X G
  ((e.trans (Block.letters S.e.lam (shear j))).trans e.symm)


public theorem Lower.disp_le_toll {x : S.Sky X} (hx : x.Lower 0) (j : X → G) :
    x.disp j (S.beacon G 1) ≤ x.toll j := by
  let e := Block.join S.a.lam X G
  have hd (t) :
      ENNReal.ofReal (x.disp j (S.beacon G t)) =
        edist (x.space ⊗ₛ S.mast (S.fullReg G) t)
          (pushReg S j ◂ₛ (x.space ⊗ₛ S.mast (S.fullReg G) t)) := by
    rw [disp, ← edist_dist, ← isometry_space.edist_eq, space_perm, space_ten,
      ← Space.edist_perm e.symm, Space.perm_symm_perm, ← Space.perm_trans, ← Space.perm_trans]
    rfl
  have hg : ENNReal.ofReal (x.toll j) =
      edist (x.space ⊗ₛ (S.ghost G 1).val)
        (pushReg S j ◂ₛ (x.space ⊗ₛ (S.ghost G 1).val)) := by
    apply fee_of_pattern x _ (.const (fun a => MatU.perm (Equiv.subRight (j a))))
    change PatternAct _ (fun _ _ => MatU.block (fun a => MatU.perm (Equiv.subRight (j a)))) _ _
    rw [MatU.block_perm]
    exact PatternAct.permute (shear j) _ _
  let : ∀ i, AddCommGroup (S.fullReg G i) := fun i => inferInstanceAs (AddCommGroup (_ → G))
  let J : ∀ i, S.fullReg X i → S.fullReg G i := fun _ a b => j (a b)
  have e : pushReg S j = subWire J := by funext i; apply Equiv.ext; intro; rfl
  rw [← ENNReal.ofReal_le_ofReal_iff (show 0 ≤ x.toll j from dist_nonneg), hd, hg, e, val_ghost]
  apply transfer_mast _ (S.rated_fullReg G) J
  have h := hd 0
  rw [disp, show shear j ◂ₛ (x ⊗ₛ S.beacon G 0) = _ from
      hx (fun a => Equiv.subRight (j a)), dist_self, ENNReal.ofReal_zero, e] at h
  exact (edist_eq_zero.mp h.symm).symm

end Sky
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
