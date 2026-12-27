module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Mix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.RawMix

/-!
Basic cost calculus on Sky, also for varying gates (`fee`, `Pays`).
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open CAT Info

variable {S : World} {X Y G H : Type}
variable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable [Finite G] [Nonempty G] [Finite H] [Nonempty H]

namespace Sky
open Neb

variable (x : S.Sky X) (y : S.Sky Y) (t : ℝ)

section Fee

variable (p q : Pulse X G)

theorem fee_nonneg : 0 ≤ x.fee t p := dist_nonneg

theorem fee_eq_zero :
    x.fee t p = 0 ↔ (x.fog G t).pulse p = x.fog G t := dist_eq_zero.trans eq_comm

theorem fee_mul_le : x.fee t (p*q) ≤ x.fee t p + x.fee t q := by
  rw [fee, pulse_mul]
  exact (dist_triangle _ ((x.fog G t).pulse p) _).trans (by rw [dist_pulse]; exact le_rfl)

@[simp] theorem fee_one : x.fee t (1 : Pulse X G) = 0 := by simp [fee_eq_zero]

@[simp] theorem fee_inv : x.fee t p⁻¹ = x.fee t p := by
  rw [fee, ← dist_pulse p, pulse_pulse_inv, dist_comm, fee]

theorem fee_change (x' : S.Sky X) (t' : ℝ) :
    x.fee t p ≤ x'.fee t' p + 2 * dist (x.fog G t) (x'.fog G t') := by
  refine (dist_triangle4 _ (x'.fog G t') ((x'.fog G t').pulse p) _).trans ?_
  rw [dist_pulse, dist_comm (x'.fog G t') (x.fog G t), fee]
  linarith

theorem fee_le (x' : S.Sky X) : x.fee t p ≤ x'.fee t p + 2 * dist x x' := by
  simpa using x.fee_change t p x' t

theorem lipschitz_fee : LipschitzWith 2 (fun x : S.Sky X => x.fee t p) := by
  refine LipschitzWith.of_dist_le_mul fun x x' => ?_
  rw [Real.dist_eq, abs_sub_le_iff, NNReal.coe_ofNat]
  have := x'.fee_le t p x
  rw [dist_comm] at this
  constructor <;> linarith [x.fee_le t p x']

theorem fee_mix (x' : S.Sky X) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    (mix s x x').fee t p ≤ (1-s)*x.fee t p + s*x'.fee t p := by
  rw [fee, (isometry_fog G t).catMix, (isometry_pulse _).catMix]
  exact dist_mix_mix_le hs ..

theorem fee_kron_one :
    x.fee t (p.kron (1 : Pulse X H)) = x.fee t p := by
  rw [fee, ← enlarge_fog, ← enlarge_pulse, (isTensor_enlarge.isometry_left _).dist_eq, fee]

theorem fee_ten_fst : (x ⊗ₛ y).fee t (p.pull Prod.fst) = x.fee t p := by
  rw [fee, ← aux_fog, ← aux_pulse, (isTensor_aux.isometry_left _).dist_eq, fee]

theorem fee_ten_sq (r : Pulse Y H) :
    (x ⊗ₛ y).fee t ((p.pull Prod.fst).kron (r.pull Prod.snd)) ^ 2 =
      x.fee t p ^ 2 + y.fee t r ^ 2 := by
  rw [fee, ← couple_fog, ← couple_pulse, isTensor_couple.dist_sq]
  rfl

theorem fee_relabel (e : X ≃ Y) (d : G ≃ H) :
    (e ◂ₛ x).fee t ((p.pull e.symm).reindex d) = x.fee t p := by
  rw [fee, ← relabel_fog e d, ← relabel_pulse, dist_relabel, fee]

theorem fee_reindex (d : G ≃ H) : x.fee t (p.reindex d) = x.fee t p := by
  have := x.fee_relabel t p (.refl _) d
  rw [perm_refl] at this
  exact this

theorem fee_perm (e : X ≃ Y) (r : Pulse Y G) :
    (e ◂ₛ x).fee t r = x.fee t (r.pull e) := by
  rw [← fee_relabel x t (r.pull e) e (.refl _)]
  congr 1
  exact Pulse.ext_apply fun m i y => by simp

theorem fee_one_kron :
    x.fee t ((1 : Pulse X H).kron p) = x.fee t p := by
  rw [← fee_kron_one (H:=H) x t p,
    ← fee_reindex x t (p.kron _) (Equiv.prodComm ..)]
  congr 1
  exact Pulse.ext_apply fun m i y => by simp [MatU.kron_swap]

theorem fee_ten_snd : (y ⊗ₛ x).fee t (p.pull Prod.snd) = x.fee t p := by
  rw [← ten_swap, fee_perm]
  exact fee_ten_fst ..

theorem fee_beacon {l : ℝ} (ht : t ≤ l)
    {c : ℝ} (hc : ∀ m i, avg (fun y => (p m i y).charge) ≤ c) :
    (S.beacon X l).fee t p ≤ S.μ * √c :=
  fee_beacon_aux ht p hc

theorem fee_ghost (u : ℕ → ℕ → MatU G) (hp : ∀ m i a, p m i a = u m i)
    {c : ℝ} (hc : ∀ m i, (u m i).charge ≤ c) :
    x.fee t p ≤ S.μ * √c :=
  x.fee_ghost_aux t p u hp hc

theorem fee_scalar (s : ℝ) (u : ℕ → ℕ → X → ℂˣ)
    (hp : ∀ m i a, p m i a = MatU.scalar G (u m i a)) :
    x.fee t p = x.fee s p :=
  x.fee_scalar_aux t p s u hp

end Fee

section Cost

variable (f g : X → MatU G)

@[simp] theorem fee_const : x.fee t (.const f) = x.cost t f := rfl

theorem cost_nonneg : 0 ≤ x.cost t f := dist_nonneg

theorem cost_eq_zero :
    x.cost t f = 0 ↔ (x.fog G t).wave f = x.fog G t := dist_eq_zero.trans eq_comm

theorem cost_mul_le : x.cost t (f*g) ≤ x.cost t f + x.cost t g :=
  x.fee_mul_le t (.const f) (.const g)

@[simp] theorem cost_one : x.cost t (1 : X → MatU G) = 0 := x.fee_one t

@[simp] theorem cost_inv : x.cost t f⁻¹ = x.cost t f := x.fee_inv t (.const f)

theorem cost_change (x' : S.Sky X) (t' : ℝ) :
    x.cost t f ≤ x'.cost t' f + 2 * dist (x.fog G t) (x'.fog G t') :=
  x.fee_change t (.const f) x' t'

theorem cost_le (x' : S.Sky X) : x.cost t f ≤ x'.cost t f + 2 * dist x x' :=
  x.fee_le t (.const f) x'

theorem cost_time (t' : ℝ) :
    x.cost t f ≤ x.cost t' f + 2 * dist (S.ghost G t) (S.ghost G t') := by
  refine (x.cost_change t f x t').trans_eq ?_
  congr 2
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by simp [dist_fog_sq])

theorem lipschitz_cost : LipschitzWith 2 (fun x : S.Sky X => x.cost t f) :=
  lipschitz_fee t (.const f)

theorem cost_mix (x' : S.Sky X) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    (mix s x x').cost t f ≤ (1-s)*x.cost t f + s*x'.cost t f :=
  x.fee_mix t (.const f) x' hs

theorem cost_reindex (d : G ≃ H) :
    x.cost t (fun i => (f i).reindex d) = x.cost t f :=
  x.fee_reindex t (.const f) d

theorem cost_perm (e : X ≃ Y) (h : Y → MatU G) :
    (e ◂ₛ x).cost t h = x.cost t (fun i => h (e i)) :=
  x.fee_perm t e (.const h)

theorem cost_kron_one :
    x.cost t (fun i => (f i).kron (1 : MatU H)) = x.cost t f :=
  x.fee_kron_one t (.const f)

theorem cost_one_kron :
    x.cost t (fun i => (1 : MatU H).kron (f i)) = x.cost t f :=
  x.fee_one_kron t (.const f)

theorem cost_ten_fst :
    (x ⊗ₛ y).cost t (fun i => f i.1) = x.cost t f :=
  x.fee_ten_fst y t (.const f)

theorem cost_ten_snd :
    (y ⊗ₛ x).cost t (fun i => f i.2) = x.cost t f :=
  x.fee_ten_snd y t (.const f)

theorem cost_ten_sq (h : Y → MatU H) :
    (x ⊗ₛ y).cost t (fun i => (f i.1).kron (h i.2)) ^ 2 =
      x.cost t f ^ 2 + y.cost t h ^ 2 :=
  x.fee_ten_sq y t (.const f) (.const h)

theorem cost_beacon {l : ℝ} (ht : t ≤ l) :
    (S.beacon X l).cost t f ≤ S.μ * √(avg (fun y => (f y).charge)) :=
  fee_beacon t (.const f) ht (fun _ _ => le_rfl)

theorem cost_ghost (u : MatU G) :
    x.cost t (fun _ => u) ≤ S.μ * √u.charge :=
  x.fee_ghost t (.const (fun _ => u)) (fun _ _ => u) (fun _ _ _ => rfl) (fun _ _ => le_rfl)

theorem cost_ghost_unitary {u : MatU G} (h : u.Unitary) :
    x.cost t (fun _ => u) = 0 :=
  le_antisymm (by simpa [h.charge] using x.cost_ghost t u) (x.cost_nonneg ..)

theorem cost_scalar (s : ℝ) (u : X → ℂˣ) :
    x.cost t (fun a => MatU.scalar G (u a)) = x.cost s (fun a => MatU.scalar G (u a)) :=
  x.fee_scalar t (.const _) s (fun _ _ => u) (fun _ _ _ => rfl)

theorem cost_pre {g : X → MatU G} (hg : x.cost t g = 0) :
    x.cost t (f*g) = x.cost t f := by
  rw [cost, wave_mul, (cost_eq_zero ..).mp hg, cost]

theorem cost_post {g : X → MatU G} (hg : x.cost t g = 0) :
    x.cost t (g*f) = x.cost t f := by
  simpa only [← mul_inv_rev, cost_inv] using x.cost_pre t f⁻¹ (g:=g⁻¹) (by simpa)

theorem cost_conj (u : MatU G) (hu : u.Unitary) :
    x.cost t (fun a => u * f a * u⁻¹) = x.cost t f :=
  (x.cost_pre t _ (x.cost_ghost_unitary t hu.inv)).trans (x.cost_post t f (x.cost_ghost_unitary t hu))

end Cost

section

variable {x y t}
variable {f g : ℕ → ℕ → X → MatU G} {a b c : ℝ}

theorem pays_pulse (p : Pulse X G) :
    x.Pays t p.val c ↔ x.fee t p ≤ c := by
  constructor
  · rintro ⟨q,e,h⟩
    rwa [Pulse.ext e] at h
  · exact fun h => ⟨_,rfl,h⟩

@[simp] theorem pays_const (u : X → MatU G) :
    x.Pays t (fun _ _ => u) c ↔ x.cost t u ≤ c :=
  pays_pulse (.const u)

theorem pays_const_zero (u : X → MatU G) :
    x.Pays t (fun _ _ => u) 0 ↔ (x.fog G t).wave u = x.fog G t := by
  rw [pays_const, ← cost_eq_zero, le_antisymm_iff, and_iff_left (cost_nonneg ..)]

namespace Pays

theorem bound (h : x.Pays t f c) : ∃ a, ∀ m i y, (f m i y).Bound a := by
  obtain ⟨p,rfl,_⟩ := h
  exact p.bound

theorem nonneg (h : x.Pays t f c) : 0 ≤ c := by
  obtain ⟨p,rfl,hp⟩ := h
  exact (fee_nonneg ..).trans hp

theorem mono (h : x.Pays t f a) (hab : a ≤ b) : x.Pays t f b := by
  obtain ⟨p,rfl,hp⟩ := h
  exact ⟨_,rfl,hp.trans hab⟩

theorem congr (h : x.Pays t f a) (e : ∀ m i y, f m i y = g m i y) :
    x.Pays t g a :=
  (funext fun m => funext fun i => funext (e m i)) ▸ h

theorem one : x.Pays t (fun _ _ _ => (1 : MatU G)) 0 :=
  (pays_const (1 : X → MatU G)).mpr (cost_one ..).le

theorem mul (hf : x.Pays t f a) (hg : x.Pays t g b) :
    x.Pays t (fun m i y => f m i y * g m i y) (a + b) := by
  obtain ⟨p,rfl,hp⟩ := hf
  obtain ⟨q,rfl,hq⟩ := hg
  exact ⟨p*q,rfl,(fee_mul_le ..).trans (add_le_add hp hq)⟩

theorem mul_zero (hf : x.Pays t f a) (hg : x.Pays t g 0) :
    x.Pays t (fun m i y => f m i y * g m i y) a :=
  (hf.mul hg).mono (add_zero _).le

theorem zero_mul (hf : x.Pays t f 0) (hg : x.Pays t g a) :
    x.Pays t (fun m i y => f m i y * g m i y) a :=
  (hf.mul hg).mono (zero_add _).le

theorem inv (hf : x.Pays t f a) : x.Pays t (fun m i y => (f m i y)⁻¹) a := by
  obtain ⟨p,rfl,hp⟩ := hf
  exact ⟨p⁻¹,rfl,(fee_inv ..).le.trans hp⟩

theorem kron_one (hf : x.Pays t f a) (H : Type) [Finite H] [Nonempty H] :
    x.Pays t (fun m i y => (f m i y).kron (1 : MatU H)) a := by
  obtain ⟨p,rfl,hp⟩ := hf
  exact ⟨p.kron 1,rfl,(fee_kron_one ..).le.trans hp⟩

theorem of_kron_one
    (hf : x.Pays t (fun m i y => (f m i y).kron (1 : MatU H)) a) : x.Pays t f a := by
  obtain ⟨c,hc⟩ := hf.bound
  have b m i y : (f m i y).Bound c := by
    have h := (hc m i y).reindex (Equiv.prodComm ..)
    rw [MatU.kron_swap, ← MatU.block_const, MatU.bound_block] at h
    exact h Classical.ofNonempty
  let p : Pulse X G := ⟨f,c,b⟩
  exact ⟨p,rfl,(fee_kron_one ..).symm.le.trans ((pays_pulse (p.kron (1:Pulse X H))).mp hf)⟩

theorem reindex (hf : x.Pays t f a) (d : G ≃ H) :
    x.Pays t (fun m i y => (f m i y).reindex d) a := by
  obtain ⟨p,rfl,hp⟩ := hf
  exact ⟨p.reindex d,rfl,(fee_reindex ..).le.trans hp⟩

theorem one_kron (hf : x.Pays t f a) (H : Type) [Finite H] [Nonempty H] :
    x.Pays t (fun m i y => (1 : MatU H).kron (f m i y)) a :=
  ((hf.kron_one H).reindex (Equiv.prodComm ..)).congr (fun _ _ _ => MatU.kron_swap ..)

theorem ten (hf : x.Pays t f a) (y : S.Sky Y) :
    (x ⊗ₛ y).Pays t (fun m i j => f m i j.1) a := by
  obtain ⟨p,rfl,hp⟩ := hf
  exact ⟨p.pull Prod.fst,rfl,(fee_ten_fst ..).le.trans hp⟩

theorem of_ten (hf : (x ⊗ₛ y).Pays t (fun m i j => f m i j.1) a) : x.Pays t f a := by
  obtain ⟨c,hc⟩ := hf.bound
  let p : Pulse X G := ⟨f,c,fun m i k => hc m i (k, Classical.ofNonempty)⟩
  exact ⟨p,rfl,(fee_ten_fst ..).symm.le.trans ((pays_pulse _).mp hf)⟩

theorem perm (e : X ≃ Y) {g : ℕ → ℕ → Y → MatU G}
    (hf : (e ◂ₛ x).Pays t g a) : x.Pays t (fun m i j => g m i (e j)) a := by
  obtain ⟨p,rfl,hp⟩ := hf
  exact ⟨p.pull e,rfl,(fee_perm ..).symm.le.trans hp⟩

variable (x t)

theorem ghost {u : ℕ → ℕ → MatU G} (h : ∀ m i, (u m i).Bound a) :
    x.Pays t (fun m i _ => u m i) (S.μ * a) := by
  refine ⟨⟨_,a,fun m i _ => h m i⟩,rfl,?_⟩
  exact (fee_ghost x t _ u (fun _ _ _ => rfl) (fun m i => (h m i).charge_le)).trans
    (by rw [Real.sqrt_sq (h 0 0).nonneg])

theorem unitary {u : ℕ → ℕ → MatU G} (h : ∀ m i, (u m i).Unitary) :
    x.Pays t (fun m i _ => u m i) 0 :=
  (ghost x t (fun m i => (h m i).bound)).mono (by simp)

variable {x t}

theorem conj (hf : x.Pays t f a) (u : ℕ → ℕ → MatU G) (h : ∀ m i, (u m i).Unitary) :
    x.Pays t (fun m i y => u m i * f m i y * (u m i)⁻¹) a :=
  ((unitary x t h).zero_mul hf).mul_zero (unitary x t h).inv

theorem of_lt (h : ∀ b, a < b → x.Pays t f b) : x.Pays t f a := by
  obtain ⟨p,rfl,-⟩ := h _ (lt_add_one a)
  exact ⟨_,rfl,le_of_forall_gt_imp_ge_of_dense fun b hab => (pays_pulse p).mp (h b hab)⟩

theorem finset_prod {ι : Type*} (s : Finset ι) {M : Type*} [CommMonoid M]
    (u : ℕ → ℕ → X → M → MatU G)
    (u_one : ∀ m i y, u m i y 1 = 1)
    (u_mul : ∀ m i y a b, u m i y (a*b) = u m i y a * u m i y b)
    (r : ι → ℕ → ℕ → X → M) (b : ι → ℝ)
    (h : ∀ j ∈ s, x.Pays t (fun m i y => u m i y (r j m i y)) (b j)) :
    x.Pays t (fun m i y => u m i y (∏ j ∈ s, r j m i y)) (∑ j ∈ s, b j) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, u_one]; exact one
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj, Finset.sum_insert hj, u_mul]
    exact (h j (by simp)).mul (ih (fun _ hk => h _ (Finset.mem_insert_of_mem hk)))

end Pays
end
end Sky
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
