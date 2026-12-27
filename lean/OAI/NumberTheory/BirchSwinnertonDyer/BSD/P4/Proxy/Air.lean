module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol.Begins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Roll
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction

/-!
# Using a roll to read the archimedean marking

We need moving complex entries but **real** readout coefficients.
The roll's complex read data become real data by doubling the number
of test rows, including copies rotated by i (still meet the movement
condition by rotation of the markers).

We obtain `Tune` on the label of a path from one parcel. The output
can be used both in low degree and for positive markings.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 Hol Filter CategoryTheory
open scoped _root_.Matrix

open Slide Masks

section
variable {n K : ℕ} {L : Bridge} {σ : Bool}

def turnBeam {α J : Type} {Q : Pencil} {b : ℚ}
    {τ : AlgebraicClosure ℚ →+* ℂ} {k : ℕ} {ρ η q L : ℝ}
    {z : α → ℂ} {U : α → Table Q b J} {s : α → Set J}
    (A : Beam τ k ρ η q L z U s) :
    Beam τ k ρ η q L (fun l => Complex.I⁻¹ * z l) U s where
  I := A.I
  mat x := A.mat (Complex.I * x)
  hol a i _ := (A.hol a i _).comp (analyticAt_const.mul analyticAt_id)
  upper x hx := A.upper _ (by simpa)
  lower x hx := A.lower _ (by simpa)
  tiny x hx a i hi j hj := by
    refine A.tiny _ (by simpa) _ _ ?_ _ hj
    rw [← mul_inv_cancel_left₀ (show Complex.I ≠ 0 by simp) (z i), ← mul_sub]
    simpa using hi

lemma turn {x : L.I σ → Sec ℂ} {y : L.J → Sec ℂ} (h : Glitter n K L σ x y) :
    Glitter n K L σ (fun i => (x i).map (Complex.I * ·))
      (fun j => (y j).map (Complex.I * ·)) := by
  constructor
  · obtain ⟨Z,cs,norm,a,b⟩ := h.size
    classical
    refine ⟨Z.image (Complex.I * ·), le_trans ?_ cs, ?_,
      fun γ i => Finset.mem_image.mpr ⟨_, a γ i, rfl⟩,
      fun γ j => Finset.mem_image.mpr ⟨_, b γ j, rfl⟩⟩
    · exact Finset.card_image_le
    · intro z hz; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      simpa using norm w hw
  · intro γ Q b J α z U s τ mark i j a c
    let w := fun l => Complex.I⁻¹ * z l
    have ni : Complex.I ≠ 0 := by simp
    have mw : Marker τ (N n) w U s := by
      refine ⟨mark.1, ?_⟩
      filter_upwards [mark.2] with m hm
      obtain ⟨A,B,dim⟩ := hm
      exact ⟨turnBeam A, turnBeam B, dim⟩
    apply h.slides γ mw
    · intro k; exact (inv_mul_eq_iff_eq_mul₀ ni).mpr (a k)
    · intro k; exact (inv_mul_eq_iff_eq_mul₀ ni).mpr (c k)

end

section
variable {I : Type} [Fintype I]

def stack (A : Matrix I I ℂ) := A.fromRows (Complex.I • A)
def parts (u : I → ℂ) := Sum.elim (Complex.re ∘ u) (Complex.im ∘ u)

lemma stack_kill {A : Matrix I I ℂ} {u} (h : A *ᵥ u = 0) :
    stack A *ᵥ u = 0 := by
  rw [stack, Matrix.fromRows_mulVec, Matrix.smul_mulVec, h, smul_zero]
  funext i; cases i <;> rfl

lemma parts_stack (A : Matrix I I ℂ) (u) :
    (fun i => (parts u i : ℂ)) ᵥ* stack A = u ᵥ* A := by
  rw [stack, Matrix.vecMul_fromRows, Matrix.vecMul_smul, ← Matrix.smul_vecMul, ← Matrix.add_vecMul]
  congr 1
  funext i
  change (u i).re + Complex.I * (u i).im = _
  rw [mul_comm, Complex.re_add_im]

omit [Fintype I] in
lemma parts_bound {D : ℝ} {u : I → ℂ} (h : ∀ i, ‖u i‖ ≤ D) (i) :
    ‖parts u i‖ ≤ D := by
  cases i with
  | inl i => exact (Complex.abs_re_le_norm _).trans (h i)
  | inr i => exact (Complex.abs_im_le_norm _).trans (h i)

end

lemma place {x : AbsPlace} {γ} (h : Over x γ) : x = γ.toPlace.val := by
  exact AbsPlace.ext_abs fun z => (h z).trans (γ.toPlace_abs z).symm

variable {B : Coeff} {M : Log.Shape} {n₀ n : ℕ} {m : ℕ+} {H : ℕ}
variable {r : B.ι → ℂ}

namespace Roll.Valid
variable {U : Roll B M} (h : U.Valid n₀ n m H r) (σ : Bool)

include h in
@[instance_reducible] def cloud : U.L.Cloud n σ where
  tag := (U.panel σ).tag
  tagA i := (U.face σ).map fun v => v.tagA i
  tagB j := (U.face σ).map fun v => v.tagB j
  loss := by
    refine ⟨slack n • Pole.H, smul_nonneg (slack_pos n).le Pole.H_nonneg, ?_, ?_⟩
    · rw [Pole.width_smul, Pole.width_H, mul_one]
      exact le_refl _
    intro x γ hx s
    rw [place hx, Pole.smul_apply, Pole.H, Pole.atBase_inl, _root_.ite_eq_left γ.toPlace.property,
      mul_one]
    exact ⟨ℂ, inferInstance, inferInstance, γ.emb.toRingHom,
      fun z => (γ.toPlace_abs z).symm, (h.meets σ γ).coupled s⟩

@[instance_reducible] def views : Sec (View (.of B.ι) M (.of (M ⊕ M)) (h.cloud σ)) :=
  (U.face σ).map fun v =>
    ⟨v.label, v.init, v.final, v.toLong, v.toShort, stack ∘ v.fA, stack ∘ v.fB,
      parts ∘ v.read⟩

lemma motion (K) (bd : N n ^ H ≤ N (XY.t n₀) ^ K) (mono : D n₀ ≤ D n) (u v) :
    Glitter n₀ K U.L σ (fun i => (h.views σ).map (fun a => a.fA i u v))
      (fun j => (h.views σ).map (fun a => a.fB j u v)) := by
  have each w : Glitter n₀ K U.L σ (fun i => (U.face σ).map (fun a => a.fA i w v))
      (fun j => (U.face σ).map (fun a => a.fB j w v)) := by
    refine ⟨⟨_, (h.fits σ).card.trans bd,
      fun z hz => ((h.fits σ).small z hz).trans ?_,
      fun γ i => (h.meets σ γ).memA i w v, fun γ j => (h.meets σ γ).memB j w v⟩,
      fun γ => (h.meets σ γ).moving w v⟩
    have := D_pos n₀
    gcongr
  cases u with
  | inl w => exact each w
  | inr w => exact turn (each w)

lemma good (γ : ArchSector) (g : Matrix B.ι B.ι ℤ)
    (hg : g.castInt (ZMod (2 ^ (n^2))) = action B ⟨2,Nat.prime_two⟩ (n^2) γ)
    (hm : 2 ^ (n^2) ∣ m.val)
    (short : D n ^ H ≤ Real.exp (shortScale n))
    (K) (bd : (m.val:ℝ)^H ≤ large n K) :
    (h.views σ γ).Good K r γ g (U.panel σ).lam := by
  have k := h.meets σ γ
  refine ⟨?_, k.undo, k.factor, fun i => stack_kill (k.kill i),
    fun j => (k.read j).trans (parts_stack ..).symm,
    fun i u => (k.short_init i u).trans short,
    fun j u v => (k.short_final j u v).trans short,
    fun j u => (parts_bound (k.short_read j) u).trans short,
    fun t u v => (k.deck_long t u v).trans bd,
    fun t u v => (k.deck_short t u v).trans bd⟩
  intro i j u
  rw [show modulus n = ((2 ^ (n^2) : ℕ) : ℤ) by simp [modulus],
    ← ZMod.intCast_eq_intCast_iff]
  have hg' := k.gal i j ⟨2,Nat.prime_two⟩ (n^2) hm
  rw [← hg] at hg'
  exact (congrFun hg' u).trans ((Int.castRingHom _).map_mulVec _ _ _).symm

end Roll.Valid

lemma emboss (A : Primary) (k : ℕ) : ∃ g, Emboss A k g := by
  let ℓ : Nat.Primes := ⟨2,Nat.prime_two⟩
  let lift (x : Matrix A.obj.ι A.obj.ι (ZMod (2^k))) := x.map (fun y => (y.val:ℤ))
  refine ⟨⟨_, (action_lc A.obj ℓ k).comp lift⟩, fun γ => ?_⟩
  change (lift _).castInt _ = action A.obj ℓ k γ
  ext
  simp [lift]

lemma large_bound (H : ℕ) :
    ∀ᶠ n in atTop, ((dyad n).val : ℝ)^H ≤ large n 3 := by
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually
    (eventually_ge_atTop ((H:ℝ) * Real.log 2))] with n hn
  rw [large, ← Real.log_le_iff_le_exp (by positivity), Real.log_pow,
    dyad_val, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left hn (sq_nonneg (n:ℝ))]

public theorem Prints.tune {V : Primary} {s : Set (V.obj.ι → ℤ)}
    {r : V.obj.ι → ℂ} {v : V.obj.ι → ℤ}
    (hp : Prints V.obj s r v) : Tune V r v := by
  obtain ⟨M,H,F,L,P⟩ := hp
  let J : Plan (.of V.obj.ι) := ⟨M,.of (M ⊕ M)⟩
  refine ⟨J,max H 3,F,?_⟩
  filter_upwards [P, XY.tendsto_t.eventually dyad_window, eventually_ge_atTop 1,
    XY.tendsto_t.eventually (D_pow_le_exp_shortScale 1 H),
    XY.tendsto_t.eventually (large_bound H), XY.tendsto_t.eventually (dyad_bound 1 L)]
    with n₀ hp hn hn₀ short bd deep
  let n := XY.t n₀
  have le : n₀ ≤ n := XY.le_t _
  have mono : D n₀ ≤ D n := by
    have : (1:ℝ) ≤ n₀ := by exact_mod_cast hn₀
    unfold D
    gcongr
  obtain ⟨g,hg⟩ := emboss V (n^2)
  obtain ⟨U,h,-,f⟩ := hp n le (dyad n) hn (by simpa using deep)
  rw [one_mul] at short
  let c : J.Column n := ⟨U.L,fun σ => (U.panel σ).lam,h.cloud,h.views⟩
  have large' : large n 3 ≤ large n (max H 3) :=
    Real.exp_le_exp.mpr (pow_le_pow_right₀ (by exact_mod_cast hn₀.trans le) (le_max_right ..))
  refine ⟨g,hg,c,⟨?_, fun σ γ =>
    h.good σ γ (g γ) (hg γ) (dvd_refl _) short _ (bd.trans large'),
    fun σ => h.motion σ _ (pow_le_pow_right₀ (N_pos _) (le_max_left ..)) mono⟩, (f rfl).2⟩
  have gate0 : 0 ≤ gate F := Finset.sum_nonneg fun _ _ => Pole.atBase_nonneg _
  refine (f rfl).1.trans (smul_le_smul_of_nonneg_right ?_ gate0)
  have := D_pos n₀
  unfold slack
  gcongr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy
