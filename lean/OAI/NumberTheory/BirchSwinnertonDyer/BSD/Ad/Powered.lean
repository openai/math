module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Climbing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.BasisChange.MatrixSlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.IIDBlock
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Info.Block


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] section

namespace BSD.Ad
open H.Row
open scoped Classical

variable {A B C D : Slot} {e : Env}

namespace BasisChange

section Reindex

/-- Conjugate along a slot equivalence. -/
def reindex (r : Reindex A B) (u : BasisChange A A) : BasisChange B B :=
  (perm r).mul (u.mul (perm r.symm))

variable (r : Reindex A B) (u v : BasisChange A A)

theorem perm_mul : (perm r).mul u = (u.reindex r).mul (perm r) := by
  apply BasisChange.ext; simp [reindex]

theorem reindex_ofMatU (g : ∀ i, MatU (A i)) :
    (ofMatU g).reindex r = ofMatU (fun i => (g i).reindex (r i)) :=
  (ofMatU_reindex g r).symm

@[simp] theorem toMatU_reindex (i) :
    (u.reindex r).toMatU i = (u.toMatU i).reindex (r i) := by
  conv_lhs => rw [← ofMatU_toMatU u, reindex_ofMatU, toMatU_ofMatU]

@[simp] theorem mat_reindex_apply (i a b) :
    (u.reindex r).mat i a b = u.mat i ((r i).symm a) ((r i).symm b) := by
  simp [reindex]

theorem reindex_mul :
    (u.mul v).reindex r = (u.reindex r).mul (v.reindex r) := by
  apply BasisChange.ext; simp [reindex]

theorem reindex_symm : u.symm.reindex r = (u.reindex r).symm := by
  apply BasisChange.ext; simp [reindex]

@[simp] theorem reindex_refl : (refl A).reindex r = refl B := by
  apply BasisChange.ext; simp [reindex]

@[simp] theorem reindex_id : u.reindex (.refl A) = u := by
  ext; simp; rfl

theorem reindex_trans (s : Reindex B C) :
    u.reindex (r.trans s) = (u.reindex r).reindex s := by
  ext; simp

@[simp] theorem reindex_symm_cancel : (u.reindex r).reindex r.symm = u := by
  ext; simp

@[simp] theorem reindex_symm_cancel' (w : BasisChange B B) :
    (w.reindex r.symm).reindex r = w :=
  reindex_symm_cancel r.symm w

theorem reindex_kron (s : Reindex C D) (w : BasisChange C C) :
    (u.kron w).reindex (r.mul s) = (u.reindex r).kron (w.reindex s) := by
  ext; simp; rfl

theorem Unitary.reindex {u : BasisChange A A} (h : u.Unitary) : (u.reindex r).Unitary :=
  .mul (.perm _) (.mul h (.perm _))

end Reindex

section Diag

/-- A complex diagonal, entries given as units. -/
def diag (d : ∀ i, A i → ℂˣ) : BasisChange A A :=
  ofMatU (fun i => .diag (d i))

variable (d d' : ∀ i, A i → ℂˣ)

@[simp] theorem toMatU_diag (i) : (diag d).toMatU i = MatU.diag (d i) := rfl

theorem diag_mat : (diag d).mat = diagOp (fun i a => d i a) := by
  ext; simp [diag, MatU.diag_apply, Matrix.diagonal_apply]

@[simp] theorem diag_apply (i a b) :
    (diag d).mat i a b = if a = b then (d i a : ℂ) else 0 := by
  simp [diag_mat, Matrix.diagonal_apply]

@[simp] theorem diag_one : diag (A:=A) 1 = refl A := by
  ext; simp [Matrix.one_apply]

theorem diag_mul : diag (d * d') = (diag d).mul (diag d') := by
  apply BasisChange.ext
  rw [diag_mat, mul_mat, diag_mat, diag_mat, ← diagOp_mul]; rfl

theorem reindex_diag (r : Reindex A B) :
    (diag d).reindex r = diag (fun i => d i ∘ (r i).symm) := by
  ext; simp

theorem Unitary.diag {d : ∀ i, A i → ℂˣ} (h : ∀ i a, ‖(d i a : ℂ)‖ = 1) :
    (diag d).Unitary :=
  .ofMatU (fun i => .diag (h i))

end Diag

end BasisChange

section Reindex

variable [Live A] [Live B] {u : BasisChange A A}

theorem Env.Ready.reindex (r : Reindex A B) (hu : e.Ready u) : e.Ready (u.reindex r) :=
  .mul (.perm _) (.mul hu (.perm _))

namespace Cloud

theorem act_reindex (r : Reindex A B) (hu : e.Ready u) (x : Cloud e B) :
    x.act (u.reindex r) = ((x.perm r.symm).act u).perm r := by
  rw [BasisChange.reindex, act_mul (.perm _) (.mul hu (.perm _)), act_mul hu (.perm _)]
  rfl

theorem act_reindex_perm (r : Reindex A B) (hu : e.Ready u) (x : Cloud e A) :
    (x.perm r).act (u.reindex r) = (x.act u).perm r := by
  rw [act_reindex _ hu, perm_symm_perm]

theorem dist_act_reindex (r : Reindex A B) (hu : e.Ready u) (x : Cloud e B) :
    dist x (x.act (u.reindex r)) = dist (x.perm r.symm) ((x.perm r.symm).act u) := by
  rw [act_reindex _ hu, ← dist_perm r.symm, perm_symm_perm]

end Cloud

end Reindex

section Absolute

/-- Scaled log shifts corresponding to the absolute values of a diagonal. -/
def Place.logProfile (p : Place) (d : ∀ i, A i → ℂˣ) : Profile A :=
  fun i a => p.lam i * Real.log ‖(d i a : ℂ)‖

private def angle (z : ℂˣ) : ℂˣ := z / expU (Real.log ‖(z : ℂ)‖)

private theorem norm_angle (z : ℂˣ) : ‖(angle z : ℂ)‖ = 1 := by
  simp [angle, Complex.norm_exp, Real.exp_log, norm_pos_iff]

private theorem split_diag (p : Place) (d : ∀ i, A i → ℂˣ) :
    BasisChange.diag d =
      (p.climb (p.logProfile d)).mul (.diag (fun i a => angle (d i a))) := by
  apply BasisChange.ext
  rw [BasisChange.mul_mat, Place.climb_mat, BasisChange.diag_mat,
    BasisChange.diag_mat, ← diagOp_mul]
  congr 1
  funext i a
  simp [Place.charge, Place.logProfile, Place.coin, Place.budget,
    mul_div_cancel_left₀ _ (p.pos i).ne', angle]
  rw [mul_div_cancel₀ _ (Complex.exp_ne_zero _)]

variable [Live A] {d : ∀ i, A i → ℂˣ}

theorem Env.Ready.diag (h : e.RMS (e.logProfile d)) :
    e.Ready (.diag d) := by
  rw [split_diag e.toPlace d]
  exact .mul (.climb h) (.unitary (.diag (fun _ _ => norm_angle _)))

end Absolute

namespace Cloud

variable [Live A] {x : Cloud e A}
variable {S T : ℕ → Type*} {f : ∀ i, A i → S i} {d : ∀ i, A i → ℂˣ}

/-- Fixed by all diagonal unitaries controlled by a given statistic. -/
def Lit (x : Cloud e A) (f : ∀ i, A i → S i) : Prop :=
  ∀ z : ∀ i, A i → ℂˣ, (∀ i a, ‖(z i a : ℂ)‖ = 1) →
    (∀ i, Info.Determines (f i) (z i)) →
    x.act (.diag z) = x

theorem Lit.zero : (0 : Cloud e A).Lit f :=
  fun _ hu _ => act_zero (.diag hu)

theorem Lit.mono {g : ∀ i, A i → T i} (hx : x.Lit f)
    (h : ∀ i, Info.Determines (f i) (g i)) : x.Lit g :=
  fun z hu hz => hx z hu (fun i => (h i).trans (hz i))

theorem Lit.reindex [Live B] (r : Reindex A B) (hx : x.Lit f) :
    (x.perm r).Lit (fun i => f i ∘ (r i).symm) := by
  intro z hu hz
  let w (i) := z i ∘ r i
  have vu (i a) : ‖(w i a : ℂ)‖ = 1 := hu _ _
  rw [show BasisChange.diag z = (BasisChange.diag w).reindex r by
      simp [BasisChange.reindex_diag, w, Function.comp_assoc],
    act_reindex_perm _ (.unitary (.diag vu)), hx w vu]
  intro i a b hab
  exact hz i (by simpa)

theorem Lit.attuned {s : Profile A} (hx : x.Lit s) : x.Attuned s := by
  intro z hz
  let w i t := Units.mk0 (z i t) (norm_pos_iff.mp (by simp [hz]))
  let u i a := w i (s i a)
  have hu (i a) : ‖(u i a : ℂ)‖ = 1 := hz _ _
  have hy := (Matches.act (u:=.diag u) (.unitary (.diag hu)) x).fwd
  rw [BasisChange.diag_mat, hx u hu (fun i => .comp _ (w i))] at hy
  exact hy

theorem Lit.act_diag (hx : x.Lit d) (h : e.RMS (e.logProfile d)) :
    x.act (.diag d) = x.act (e.climb (e.logProfile d)) := by
  let z i a := angle (d i a)
  have hzu (i a) : ‖(z i a : ℂ)‖ = 1 := norm_angle _
  rw [split_diag e.toPlace d,
    act_mul (.climb h) (.unitary (.diag hzu)), hx z hzu (fun _ => .comp _ angle)]

open _root_.Filter Filter Topology

/-- Matched drift: second moment bound (no centering). -/
theorem Lit.dist_diag_le (hx : x.Lit d) {C : ℝ}
    (h : ∀ C', C < C' → ∀ᶠ i in e.u, Profile.avg ((e.logProfile d)^2) i ≤ C') :
    dist x (x.act (.diag d)) ^ 2 ≤ C := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro C' hC'
  rw [hx.act_diag ⟨C', h _ hC'⟩]
  exact (hx.mono (g:=e.logProfile d)
    (fun i => .comp _ (fun z : ℂˣ => e.lam i * Real.log ‖(z : ℂ)‖))).attuned.dist_sq_le (h _ hC')

/-- Unit-modulus scalar per index acts trivially. -/
theorem act_scalar (z : ℕ → ℂˣ) (h : ∀ i, ‖(z i : ℂ)‖ = 1) (x : Cloud e A) :
    x.act (.ofMatU (fun i => .scalar _ (z i))) = x := by
  refine Matches.act_eq ⟨?_, ?_⟩
  · have k : e.Pays (fun i => ‖(z i : ℂ)‖) 0 := by simp only [h]; exact .const _
    convert ((Carry.one (X:=x)).smul (r:=fun i => z i) k) using 1
    funext i
    exact MatU.mat_scalar _
  · have k : e.Pays (fun i => ‖((z i)⁻¹ : ℂ)‖) 0 := by
      simp only [norm_inv, h, inv_one]; exact .const _
    convert ((Carry.one (X:=x)).smul (r:=fun i => (z i : ℂ)⁻¹) k) using 1
    funext i
    rw [BasisChange.ofMatU_inv, ← MatU.scalar_inv]
    rw [MatU.mat_scalar]; simp

end Cloud
end BSD.Ad

end

namespace BSD.Ad
open H.Row Info _root_.Filter Filter Topology
open scoped Classical

variable {G H : Type} [Finite G] [Finite H]

namespace Place

variable (p : Place)

/-- Letterwise tensor power; determinant modulus normalized by a positive scalar. -/
@[expose] def powered (m : ℕ → MatU G) : BasisChange (p.reg G) (p.reg G) :=
  .ofMatU (fun i => MatU.pack (fun _ : p.Copy i => (m i).center))

variable (m n : ℕ → MatU G)

theorem powered_toMatU (i) :
    (p.powered m).toMatU i = MatU.pack (fun _ : p.Copy i => (m i).center) := rfl

theorem powered_apply (i a b) :
    (p.powered m).mat i a b = ∏ j, (m i).center.mat (a j) (b j) :=
  MatU.pack_apply (fun _ : p.Copy i => (m i).center) a b

@[simp] theorem powered_one :
    p.powered (fun _ => (1 : MatU G)) = .refl _ := by
  apply BasisChange.toMatU_injective
  funext i
  simp [powered_toMatU]

theorem powered_mul :
    p.powered (fun i => m i * n i) = (p.powered m).mul (p.powered n) := by
  apply BasisChange.toMatU_injective
  funext i
  simp [powered_toMatU, MatU.center_mul, MatU.pack_mul]

theorem powered_inv : p.powered (fun i => (m i)⁻¹) = (p.powered m).symm := by
  apply BasisChange.toMatU_injective
  funext i
  simp [powered_toMatU, MatU.center_inv, MatU.pack_inv]

theorem powered_reindex (e : G ≃ H) :
    p.powered (fun i => (m i).reindex e) = (p.powered m).reindex (Block.letters p.lam e) := by
  apply BasisChange.toMatU_injective
  funext i
  simp [powered_toMatU, MatU.center_reindex, MatU.pack_reindex, Block.letters]

theorem powered_perm (σ : ℕ → G ≃ G) :
    p.powered (fun i => MatU.perm (σ i)) =
      .perm (fun i => Block.letters p.lam (σ i) i) := by
  apply BasisChange.toMatU_injective
  funext i
  rw [powered_toMatU, (MatU.Unitary.perm _).center, MatU.pack_perm,
    BasisChange.toMatU_perm]
  rfl

theorem powered_move (r : ∀ i, Equiv.Perm (p.Copy i)) :
    (p.powered m).reindex (Block.move p.lam G r) = p.powered m := by
  ext i a b
  rw [BasisChange.mat_reindex_apply, powered_apply, powered_apply]
  exact Equiv.prod_comp (r i) (fun j => (m i).center.mat (a j) (b j))

theorem powered_unitary {m : ℕ → MatU G} (h : ∀ i, (m i).Unitary) :
    (p.powered m).Unitary :=
  .ofMatU (fun i => .pack (fun _ => by rw [(h i).center]; exact h i))

variable [Nonempty G]

theorem powered_kron [Nonempty H] (w : ℕ → MatU H) :
    p.powered (fun i => (m i).kron (w i)) =
      ((p.powered m).kron (p.powered w)).reindex (Block.join p.lam G H) := by
  suffices (p.powered (fun i => (m i).kron (w i))).reindex (Block.join p.lam G H).symm =
      (p.powered m).kron (p.powered w) from by rw [← this]; simp
  apply BasisChange.toMatU_injective
  funext i
  rw [BasisChange.toMatU_reindex, BasisChange.toMatU_kron, powered_toMatU,
    MatU.center_kron, powered_toMatU, powered_toMatU]
  exact MatU.pack_kron (fun _ : p.Copy i => (m i).center) (fun _ => (w i).center)

theorem powered_norm_det (i) :
    ‖((p.powered m).mat i).det‖ = 1 := by
  have : ‖((p.powered m).toMatU i).det‖ = 1 := by
    change ‖(MatU.pack (fun _ : p.Copy i => (m i).center)).det‖ = 1
    rw [← MatU.dilation_eq_zero, MatU.dilation_pack]
    simp
  simpa [MatU.det_eq] using this

@[simp] theorem powered_jac : p.jac (p.powered m).mat = 0 := by
  funext
  simp [jac, Matrix.rdet, Matrix.det_mul, p.powered_norm_det]

end Place

variable [Nonempty G]

@[simp] theorem Env.drift_powered (e : Env) (m : ℕ → MatU G) :
    e.drift (e.powered m) = 0 := by
  simp [Env.drift]

section Scalar

variable (p : Place)

theorem Place.powered_scalar_unitary (z : ℕ → ℂˣ) :
    (p.powered (fun i => MatU.scalar G (z i))).Unitary :=
  .ofMatU (fun _ => .pack (fun _ => .center_scalar _))

variable {e : Env}

theorem Env.Ready.powered_scalar (z : ℕ → ℂˣ) :
    e.Ready (e.powered (fun i => MatU.scalar G (z i))) :=
  .unitary (e.powered_scalar_unitary z)

theorem Cloud.act_powered_scalar (z : ℕ → ℂˣ) (x : Cloud e (e.reg G)) :
    x.act (e.powered (fun i => MatU.scalar G (z i))) = x := by
  let w i := expU (-Real.log ‖(z i : ℂ)‖) * z i
  let y i := ∏ _j : e.Copy i, w i
  have eqa : e.powered (fun i => MatU.scalar G (z i)) = .ofMatU
      (fun i => .scalar _ (y i)) := congrArg BasisChange.ofMatU (funext fun i => by
        simp only [MatU.center_scalar]
        exact MatU.pack_scalar (fun _ : e.Copy i => w i))
  rw [eqa, act_scalar]
  intro
  simp [y, w, Complex.norm_exp, Real.exp_neg, Real.exp_log, norm_pos_iff]

end Scalar

namespace Place

variable (p : Place) (d : ℕ → G → ℂˣ)

/-- Diagonal entries of a powered gate. -/
@[expose] def poweredDiag : ∀ i, p.reg G i → ℂˣ :=
  fun i a => ∏ j, expU (-(MatU.diag (d i)).dilation) * d i (a j)

omit [Nonempty G] in
theorem powered_diag : p.powered (fun i => MatU.diag (d i)) = .diag (p.poweredDiag d) := by
  apply congrArg BasisChange.ofMatU
  funext i
  rw [MatU.center, MatU.scalar, ← MatU.diag_mul]
  exact MatU.pack_diag (fun _ : p.Copy i =>
    (fun _ => expU (-(MatU.diag (d i)).dilation)) * d i)

omit [Nonempty G] in
theorem poweredDiag_dep (i) (a b : p.reg G i)
    (h : ∀ j, d i (a j) = d i (b j)) :
    p.poweredDiag d i a = p.poweredDiag d i b := by simp [poweredDiag, h]

private theorem log_poweredDiag_sq (i) :
    Profile.avg (p.logProfile (p.poweredDiag d) ^ 2) i =
    (p.lam i ^ 2 * Fintype.card (p.Copy i)) *
      variance (fun a => Real.log ‖(d i a : ℂ)‖) := by
  let f a := Real.log ‖(d i a : ℂ)‖
  let w (a : p.Copy i → G) := ∑ j, f (a j)
  have hw (a : p.reg G i) :
      p.logProfile (p.poweredDiag d) i a = p.lam i * (w a - avg w) := by
    unfold logProfile poweredDiag
    rw [show avg w = ∑ _ : p.Copy i, avg f from avg_pi_sum _]
    simp [MatU.dilation_diag, Real.log_prod, Real.log_mul,
      Complex.norm_exp, w, f, Finset.sum_add_distrib, sub_eq_neg_add]
  calc
    _ = avg (fun a => p.logProfile (p.poweredDiag d) i a ^ 2) := by
      simp [Profile.avg, Shape.dim, Shape.card, avg, tsum_fintype, Nat.card_eq_fintype_card]
    _ = p.lam i ^ 2 * variance w := by
      simp only [hw, mul_pow, avg_mul]
      rfl
    _ = _ := by
      rw [show variance w = ∑ _ : p.Copy i, variance f from variance_pi_sum _]
      simp [mul_assoc, f]

private theorem poweredDiag_bound {C : ℝ}
    (h : ∀ᶠ i in p.u, avg (fun a => Real.log ‖(d i a : ℂ)‖ ^ 2) ≤ C)
    (C') (hc : C < C') :
    ∀ᶠ i in p.u, Profile.avg (p.logProfile (p.poweredDiag d) ^ 2) i ≤ C' := by
  have b := p.tendsto_scale_card_copy.mul_const C
  rw [one_mul] at b
  filter_upwards [h, b.eventually_le_const hc] with i h k
  apply le_trans _ k
  rw [log_poweredDiag_sq, variance_eq]
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ (sq_nonneg _)).trans h) (by positivity)

end Place

variable {e : Env}

section Diag

variable {d : ℕ → G → ℂˣ} {C : ℝ} {x : Cloud e (e.reg G)}

theorem Env.Ready.powered_diag
    (h : ∀ᶠ i in e.u, avg (fun a => Real.log ‖(d i a : ℂ)‖ ^ 2) ≤ C) :
    e.Ready (e.powered (fun i => MatU.diag (d i))) := by
  rw [Place.powered_diag]
  obtain ⟨C', hc⟩ := exists_gt C
  exact .diag ⟨_, Place.poweredDiag_bound _ d h C' hc⟩

/-- Matched drift for diagonal powers. Squared bound by uncentered moment. -/
theorem Cloud.dist_powered_diag_le
    (hx : x.Lit (fun i a j => d i (a j)))
    (h : ∀ᶠ i in e.u, avg (fun a => Real.log ‖(d i a : ℂ)‖ ^ 2) ≤ C) :
    dist x (x.act (e.powered (fun i => MatU.diag (d i)))) ^ 2 ≤ C := by
  rw [Place.powered_diag]
  exact Lit.dist_diag_le
    (hx.mono (fun i a b hab => e.poweredDiag_dep d i a b (congrFun hab)))
    (Place.poweredDiag_bound _ d h)

end Diag

section SVD

variable {C : ℝ} {m : ℕ → MatU G} (s : ∀ i, MatU.SVD (m i)) {x : Cloud e (e.reg G)}

omit [Nonempty G] in
theorem Place.powered_svd (p : Place) :
    p.powered m =
      ((p.powered (fun i => (s i).left)).mul
        (p.powered (fun i => MatU.diag (s i).d))).mul
        (p.powered (fun i => (s i).right)) := by
  rw [← powered_mul, ← powered_mul]
  exact congrArg p.powered (funext fun i => (s i).eq)

theorem Env.Ready.powered_svd
    (h : ∀ᶠ i in e.u, avg (fun a => Real.log ‖((s i).d a : ℂ)‖ ^ 2) ≤ C) :
    e.Ready (e.powered m) := by
  rw [e.powered_svd s]
  exact .mul
    (.mul (.unitary (e.powered_unitary (fun i => (s i).unitary_left))) (.powered_diag h))
    (.unitary (e.powered_unitary (fun i => (s i).unitary_right)))

theorem Cloud.dist_powered_svd_le
    (h : ∀ᶠ i in e.u, avg (fun a => Real.log ‖((s i).d a : ℂ)‖ ^ 2) ≤ C)
    (hl : x.act (e.powered (fun i => (s i).left)) = x)
    (hr : x.act (e.powered (fun i => (s i).right)) = x)
    (hx : x.Lit (fun i a j => (s i).d (a j))) :
    dist x (x.act (e.powered m)) ^ 2 ≤ C := by
  have rl : e.Ready (e.powered (fun i => (s i).left)) :=
    .unitary (e.powered_unitary (fun i => (s i).unitary_left))
  have rr : e.Ready (e.powered (fun i => (s i).right)) :=
    .unitary (e.powered_unitary (fun i => (s i).unitary_right))
  have rd : e.Ready (e.powered (fun i => MatU.diag (s i).d)) := .powered_diag h
  rw [e.powered_svd s, act_mul (rl.mul rd) rr, hr, act_mul rl rd]
  conv_lhs => enter [1,1]; rw [← hl]
  rw [dist_act rl]
  exact dist_powered_diag_le hx h

end SVD

variable {m : ℕ → MatU G} {C : ℝ}

theorem MatU.SVD.avg_sq {a : MatU G} (s : MatU.SVD a) (h : a.Bound C) :
    avg (fun j => Real.log ‖(s.d j : ℂ)‖ ^ 2) ≤ C ^ 2 :=
  avg_le (fun j => sq_le_sq.mpr (((s.bound_iff C).mp h j).trans (le_abs_self _)))

namespace Env.Ready

theorem powered_of_eventually (h : ∀ᶠ i in e.u, (m i).Bound C) :
    e.Ready (e.powered m) :=
  powered_svd (fun i => (m i).svd) (h.mono fun i => (m i).svd.avg_sq)

/-- Readiness from a uniform bound. -/
theorem powered (h : ∀ i, (m i).Bound C) : e.Ready (e.powered m) :=
  powered_of_eventually (Eventually.of_forall h)

theorem powered_of_compact (h : IsCompact (closure (Set.range m))) : e.Ready (e.powered m) := by
  obtain ⟨c, -, hc⟩ := MatU.bound_of_compact h
  exact .powered (fun i => hc _ (subset_closure ⟨i,rfl⟩))

end Env.Ready

namespace Cloud

theorem dist_zero_powered_le_of_eventually (h : ∀ᶠ i in e.u, (m i).Bound C) :
    dist (0 : Cloud e (e.reg G)) (act (e.powered m) 0) ≤ C := by
  obtain ⟨_, hi⟩ := h.exists
  refine le_of_sq_le_sq ?_ hi.nonneg
  exact dist_powered_svd_le (fun i => (m i).svd) (h.mono fun i => (m i).svd.avg_sq)
    (act_zero (e.powered_unitary (fun i => (m i).svd.unitary_left)))
    (act_zero (e.powered_unitary (fun i => (m i).svd.unitary_right))) .zero

theorem dist_zero_powered_le (h : ∀ i, (m i).Bound C) :
    dist (0 : Cloud e (e.reg G)) (act (e.powered m) 0) ≤ C :=
  dist_zero_powered_le_of_eventually (Eventually.of_forall h)

end Cloud
end BSD.Ad

end OAI.NumberTheory.BirchSwinnertonDyer
