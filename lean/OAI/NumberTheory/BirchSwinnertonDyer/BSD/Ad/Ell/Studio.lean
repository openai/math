module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell.Cusp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Cost

/-!
# Mixing studio

Realize theta-family block actions and drift estimates
on the mixed register (classical label X, quantum frequency label A and bit).
Also telescope the rate-ray cross term, using spectator compatibility.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell

open MatU Info World Neb
open scoped Real MatrixGroups UpperHalfPlane

/-- Mixed studio. -/
abbrev Studio (S : World) (X A : Type) [Finite X] [Nonempty X] [Finite A] [Nonempty A] :=
  S.Mix X (A × Fin 2)

section

variable {X A : Type} [Finite A]

/-- Deploy a block family. -/
@[expose] def deck (g : X × A → Gl) : X → MatU (A × Fin 2) :=
  fun x => block (fun a => g (x,a))

lemma deck_one : deck (1 : X × A → Gl) = 1 :=
  funext fun _ => block_one

lemma deck_mul (g h : X × A → Gl) : deck (g*h) = deck g * deck h :=
  funext fun _ => block_mul ..

lemma deck_scal (c : ℂˣ) :
    deck (X := X) (A := A) (scal c) = fun _ => scalar _ c := by
  funext x
  simp [deck,scal,block_const,one_kron_scalar]

end

section
variable (S : World) (X A : Type) [Finite X] [Nonempty X] [Finite A] [Nonempty A]

/-- Starting point for the theta trial: cold label, quantum hot. -/
@[expose] def start : Studio S X A := (S.beacon X 0).fog _ 1

/-- All hot. -/
@[expose] def hot : Studio S X A := (S.beacon X 1).fog _ 1

lemma dist_start_hot : dist (start S X A) (hot S X A) = √(bits X) := by
  simp [start,hot,dist_beacon]

variable {S X A}

/-- Block action on the studio. -/
@[expose] def shift (g : X × A → Gl) (z : Studio S X A) : Studio S X A :=
  z.wave (deck g)

lemma shift_one (z : Studio S X A) : shift 1 z = z := by
  simp [shift,deck_one]

lemma shift_mul (g h : X × A → Gl) (z : Studio S X A) :
    shift (g*h) z = shift g (shift h z) := by
  simp only [shift,deck_mul,wave_mul]

lemma shift_scal (c) (z : Studio S X A) : shift (scal c) z = z := by
  simp [shift,deck_scal]

lemma isometry_shift (g : X × A → Gl) : Isometry (shift (S := S) g) :=
  isometry_wave _

@[simp] lemma dist_shift (g : X × A → Gl) (z z' : Studio S X A) :
    dist (shift g z) (shift g z') = dist z z' := dist_wave ..

lemma drift_add (g h : X × A → Gl) (z : Studio S X A) :
    dist z (shift (g*h) z) ≤ dist z (shift g z) + dist z (shift h z) := by
  simpa [shift_mul] using dist_triangle z (shift g z) (shift (g*h) z)

variable (S) {C : ℝ}

lemma Budget.hot {g : X × A → Gl} (h : Budget g C) :
    dist (hot S X A) (shift g (hot S X A)) ≤ S.μ * C := by
  obtain ⟨f,hf,hg⟩ := h
  refine (Sky.cost_beacon 1 (deck g) le_rfl).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hf.nonneg,le_trans ?_ hf.le⟩) S.μ_pos.le
  rw [avg_prod]
  exact avg_mono fun x => charge_block_le_sq (fun a => hg (x,a))

variable (X) in
lemma Budget.start_ghost {g : A → Gl} (h : Budget g C) :
    dist (start S X A) (shift (ghost g) (start S X A)) ≤ S.μ * C := by
  obtain ⟨f,hf,hg⟩ := h
  refine ((S.beacon X 0).cost_ghost 1 (block g)).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr
    ⟨hf.nonneg, (charge_block_le_sq hg).trans hf.le⟩) S.μ_pos.le

variable (A)

lemma bit_cost (g : X → Gl) :
    dist (start S X A) (shift (bit g) (start S X A)) = (S.beacon X 0).cost 1 g := by
  have h : deck (A := A) (bit g) = fun x => kron 1 (g x) := funext fun x => block_const (g x)
  unfold shift
  rw [h]
  exact Sky.cost_one_kron ..

private lemma bit_cool : dist (S.ghost (Fin 2) 1) (S.ghost (Fin 2) 0) ≤ 2 := by
  rw [dist_ghost,sub_zero,abs_one,one_mul,Real.sqrt_le_iff]
  simp [bits]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma Budget.start_bit {g : X → Gl} (h : Budget g C) :
    dist (start S X A) (shift (bit g) (start S X A)) ≤ S.μ * C + 4 := by
  obtain ⟨f,hf,hg⟩ := h
  rw [bit_cost]
  refine (Sky.cost_time _ _ _ 0).trans (add_le_add ((Sky.cost_beacon _ _ le_rfl).trans ?_)
    (by linarith only [bit_cool S]))
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr
    ⟨hf.nonneg, (avg_mono fun x => (hg x).charge_le).trans hf.le⟩) S.μ_pos.le

lemma phase_fix (c : X → ℂˣ) (hc : ∀ x, ‖(c x : ℂ)‖ = 1) :
    shift (bit (fun x => scalar _ (c x))) (start S X A) = start S X A := by
  let g : X → Gl := fun x => scalar _ (c x)
  symm
  rw [← dist_le_zero, bit_cost, Sky.cost_scalar _ 1 0]
  have h x : (g x).Unitary := .scalar (hc x)
  simpa [fun x => (h x).charge] using Sky.cost_beacon (S := S) 0 g le_rfl

variable {A}

/-- Rate-ray cross term. -/
private def term (g : X × A → Gl) : ℝ :=
  cross (start S X A) (hot S X A) (shift g (hot S X A))

variable {Y : Type} [Finite Y] [Nonempty Y]

private lemma term_relabel (e : X ≃ Y) (g : X × A → Gl) :
    term S (fun d => g (e.symm d.1,d.2)) = term S g := by
  let d := Equiv.refl (A × Fin 2)
  have he (z : Studio S X A) :
      (shift g z).relabel e d =
        shift (fun u => g (e.symm u.1,u.2)) (z.relabel e d) := by
    rw [shift,relabel_wave,shift]
    simp only [d, reindex_refl]
    rfl
  suffices cross ((start S X A).relabel e d) ((hot S X A).relabel e d)
      ((shift g (hot S X A)).relabel e d) = term S g from by
    rw [he] at this
    simpa only [term,start,hot,relabel_fog,perm_beacon] using this
  simp [cross,term]

private lemma term_aux (g : X × A → Gl) :
    term S (fun d : (X × Y) × A => g (d.1.1,d.2)) = term S g := by
  let o := S.beacon Y 1
  let p := S.beacon Y 0
  have h₁ : start S (X × Y) A = (start S X A).aux p := by
    simp [start,p,ten_beacon]
  have h₂ : hot S (X × Y) A = (hot S X A).aux o := by
    simp [hot,o,ten_beacon]
  have he (z : Studio S X A) :
      shift (fun d => g (d.1.1,d.2)) (z.aux o) = (shift g z).aux o :=
    (aux_wave z o (deck g)).symm
  unfold term
  rw [h₁,h₂,he]
  simp [cross,isTensor_aux.dist_sq]
  ring

variable (w : A → V) (t : ℝ)

private lemma term_lip (f g : X → V) (d : ℝ)
    (h : ∀ x, dist (f x) (g x) ≤ d) :
    term S (runup f w t) ≤ term S (runup g w t) +
      (2*(S.μ * (8*|t|))) * (√(bits X) * d) := by
  let v := runup f w t
  let u := runup g w t
  let o := hot S X A
  have hb : Budget (u⁻¹ * v) (8*|t| * d) :=
    Budget.uniform fun ⟨x,a⟩ =>
      (rise_diff t (f x) (g x) (w a)).mono (by gcongr; exact h x)
  have hd : dist (shift v o) (shift u o) ≤ S.μ * (8*|t| * d) := by
    rw [← dist_shift u⁻¹, ← shift_mul, ← shift_mul, inv_mul_cancel, shift_one, dist_comm]
    exact hb.hot S
  apply (cross_le _ _ _ (shift u o)).trans
  rw [dist_start_hot]
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring)

private lemma term_telescope (n : ℕ) {b : V} (hb : Small b)
    (σ : Equiv.Perm (Sq (2^n))) :
    term S (runup (fun x => tile b (σ x)) w t) ≤ 128 * S.μ * |t| := by
  rw [show 128 * S.μ * |t| = 8 * (2*(S.μ * (8*|t|))) by ring]
  have := S.μ_pos
  refine telescope (fun _ f => term S (runup f w t)) (by positivity) ?_
    (fun _ f g d _ => term_lip S w t f g d) ?_ n hb σ
  · intro f
    have he : start S (Sq (2^0)) A = hot S (Sq (2^0)) A := by
      rw [← dist_eq_zero, dist_start_hot, bits, nat_card_sq]
      simp
    rw [term,he,cross_same]
  · intro j e f
    exact (term_relabel S e.symm (fun d => runup f w t (d.1.1,d.2))).trans
      (term_aux S _)

lemma cross_layer (l : Layer) (g : SL(2,ℤ)) :
    cross (start S l.X A) (hot S l.X A)
      (shift (runup (fun x => frac (l.f g x)) w t) (hot S l.X A)) ≤
    128 * S.μ * |t| := by
  obtain ⟨b,hb,e,he⟩ := l.f_grid g
  simp only [he]
  exact term_telescope S w t _ hb e

/-- Radial estimates with absolute constants. -/
lemma studio_radial :
    ∃ C ≥ 1, ∀ (S : World) (l : Layer) (γ : SL(2,ℤ)) (t : ℝ), 2 ≤ t →
    let o := hot S l.X l.A
    ∃ q,
      dist o q ≤ (S.μ*C)*t ∧
      cross (start S l.X l.A) o q ≤ (S.μ*C)*t ∧
      ∀ z : ℍ, z.im ∈ Set.Icc t (t+1) → dist (shift (l.gate (γ • z)) q) o ≤ S.μ*C := by
  obtain ⟨C,hC,h⟩ := Layer.gate_cusp
  refine ⟨max 192 C, le_max_of_le_right hC, ?_⟩
  intro S l γ t ht o
  let g := labelSL γ⁻¹
  let p := start S l.X l.A
  let r := runup (fun x => frac (l.f g x)) (l.w g) t
  let x := shift r o
  obtain ⟨v,hv,h⟩ := h l γ
  let u : l.D → Gl := bit v
  let q := shift u⁻¹ x
  have hx : shift u q = x := by dsimp only [q]; rw [← shift_mul,mul_inv_cancel,shift_one]
  have hu : Budget u 0 := .uniform fun d => (hv d.1).bound
  have ho : shift u o = o := by
    symm
    rw [← dist_le_zero]
    simpa only [mul_zero] using hu.hot S
  have hp : dist (shift u p) p ≤ 4 := by
    rw [dist_comm]
    simpa using (Budget.uniform (fun i => (hv i).bound)).start_bit S l.A
  have ht' : 0 ≤ t := by linarith only [ht]
  have hr : Budget r (8*t) := by
    rw [← abs_of_nonneg ht']
    exact .uniform fun d => rise_bound ..
  have hd : dist o x ≤ S.μ * (8*t) := hr.hot S
  have := S.μ_pos
  refine ⟨q,?_,?_,?_⟩
  · rw [← dist_shift u, hx, ho]
    apply hd.trans
    rw [← mul_assoc]
    gcongr
    exact le_max_of_le_left (by norm_num)
  · apply (cross_rotate p o q x _ (isometry_shift _) ho hx).trans
    have h₁ := cross_layer S (l.w g) t l g
    rw [abs_of_nonneg ht'] at h₁
    apply (add_le_add h₁ (mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num))
      hd dist_nonneg (by norm_num))).trans
    rw [show 128 * S.μ * t + 2*4*(S.μ*(8*t)) = S.μ*192*t by ring]
    gcongr
    exact le_max_left _ _
  · rintro z ⟨hz,hz'⟩
    obtain ⟨c,hc⟩ := h z (by linarith only [ht,hz])
    have h := (hc t (by rw [abs_le]; constructor <;> linarith only [hz,hz'])).hot S
    rw [shift_mul, shift_mul, shift_mul, shift_scal] at h
    rw [dist_comm]
    exact h.trans (mul_le_mul_of_nonneg_left (le_max_right ..) S.μ_pos.le)

end

namespace Layer

variable (l : Layer) (S : World)

abbrev Room := Studio S l.X l.A

/-- Unsurgerized trial field. -/
@[expose] def raw (τ : ℍ) : l.Room S :=
  shift (l.gate τ) (start S l.X l.A)

/-- Quantum knot at translation t. -/
@[expose] def node (t : l.X → l.A) : l.Room S :=
  shift (l.tag t) (start S l.X l.A)

def transform : MatU (l.A × Fin 2) := ofIso (ft _) ft_unitary.1

lemma fourier_node (t : l.X → l.A) (σ : l.X → Equiv.Perm (l.A × Fin 2))
    (h : ∀ x a i, σ x (a,i) = (a - t x, i)) :
    (l.node S t).wave (fun _ => l.transform⁻¹) =
      (start S l.X l.A).wave (fun x => MatU.perm (σ x)) := by
  let u : l.X → MatU (l.A × Fin 2) := fun _ => l.transform
  have hm : l.transform.mat = ft _ := mat_ofIso ..
  have hf : (start S l.X l.A).wave u = start S l.X l.A :=
    (Sky.cost_eq_zero ..).mp (Sky.cost_ghost_unitary _ _ (.ofIso ..))
  have he : u * (fun x => MatU.perm (σ x)) = deck (l.tag t) * u := by
    funext x
    dsimp only [u,Pi.mul_apply,deck,tag]
    ext b ⟨a,i⟩
    rw [mul_perm_apply,h,hm,ft_sub,block_diag,diag_mul_apply,hm]
  change (l.node S t).wave u⁻¹ = _
  apply (isometry_wave u).injective
  rw [wave_wave_inv, ← wave_mul, he, wave_mul, hf]
  rfl

variable {H C : ℝ} (s : Sheet H)

/-- Exit target varies with exit variables z. -/
@[expose] def target (z : l.X → ℂ) : l.Room S :=
  shift (l.wing s z) (start S l.X l.A)

private lemma unit_le : S.μ ≤ 2 := by
  have h : (1:ℝ) ≤ S.k := by exact_mod_cast S.hk
  exact (div_le_self (Real.sqrt_nonneg _) h).trans (by rw [Real.sqrt_le_iff]; norm_num)

variable (hk : S.k = l.P^2) (hC : 1 ≤ C) (h : Theta.Control s.τ C)
include hC h

lemma target_start :
    dist (l.target S s (l.run s hk).start) (l.raw S (s.γ • s.τ)) ≤ 2*C+22 := by
  obtain ⟨c,v,hv,he⟩ := l.wing_start s hk hC h
  rw [target, raw, he, shift_mul, shift_mul, shift_scal, dist_shift, dist_comm]
  refine (hv.start_bit ..).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (unit_le S) (by linarith : 0 ≤ C+9)]

lemma target_bounded (v : l.Room S) :
    ∃ M, ∀ z ∈ (l.run s hk).arena, dist v (l.target S s z) ≤ M := by
  obtain ⟨B,hB⟩ := l.wing_bounded s hk hC h
  let o := hot S l.X l.A
  refine ⟨dist v o + S.μ * B + dist o (start S l.X l.A), fun z hz => ?_⟩
  apply (dist_triangle4 v o (shift (l.wing s z) o) _).trans
  rw [target, dist_shift]
  exact add_le_add (add_le_add le_rfl ((hB z hz).hot S)) le_rfl

lemma target_hit (B : ℝ)
    (hb : ∀ u, Floats u C S.k →
      dist (start S l.X l.A) (shift u (start S l.X l.A)) ≤ B)
    (hole : Exit.hole S.k < C⁻¹)
    {z} (hz : z ∈ (l.run s hk).arena) {n} (hn : (l.run s hk).Near z n) :
    dist (l.node S (l.twist s.g n)) (l.target S s z) ≤ 8*C+64+2*boxL H+B := by
  obtain ⟨a,b,u,p,ha,hbg,hu,hp,he⟩ := l.wing_hit s hk hC h hole hz hn
  rw [target,node,he,shift_mul,dist_shift]
  refine (drift_add ..).trans ?_
  refine (add_le_add (ha.start_bit ..) ((drift_add ..).trans
    (add_le_add (hbg.start_ghost ..) ((drift_add ..).trans
      (add_le_add (hb u hu) (hp.start_bit ..)))))).trans ?_
  have hm : S.μ * S.k ≤ 2 := by
    rw [μ, div_mul_cancel₀ _ S.k_pos.ne', Real.sqrt_le_iff]
    norm_num
  linarith only [hm, mul_le_mul_of_nonneg_right (unit_le S)
    (by linarith only [hC, boxL_pos H] : 0 ≤ 4*C+18+boxL H)]

end Layer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell
