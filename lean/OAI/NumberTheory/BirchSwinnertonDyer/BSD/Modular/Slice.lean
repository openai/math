module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Operators

/-!
Slash transformation of progressions in modular forms;
multiplication of coefficients by a periodic sequence.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open UpperHalfPlane CongruenceSubgroup Auto
open scoped ModularForm MatrixGroups

variable {N D : ℕ} [NeZero D] {k : ℤ} {f : ℍ → ℂ}

omit [NeZero D] in
theorem gamma1_mono (h : N ∣ D) : Gamma1 D ≤ Gamma1 N := by
  intro γ hγ
  obtain ⟨a,d,c⟩ := (Gamma1_mem _ _).mp hγ
  let φ := ZMod.castHom h (ZMod N)
  simpa only [Gamma1_mem,map_one,map_zero,map_intCast] using
    And.intro (congrArg φ a) (And.intro (congrArg φ d) (congrArg φ c))

omit [NeZero D] in
theorem gamma0_ad {γ : SL(2,ℤ)} (hγ : γ ∈ Gamma0 D) :
    (γ 0 0 : ZMod D) * (γ 1 1 : ZMod D) = 1 := by
  simpa only [Matrix.det_fin_two, Int.cast_sub, Int.cast_mul, Gamma0_mem.mp hγ,
    mul_zero, sub_zero, Int.cast_one] using
    congrArg (Int.cast : ℤ → ZMod D) γ.property


theorem Invariant.slash_eq (hf : Invariant (Gamma1 N) k f)
    {γ δ : SL(2,ℤ)} (hγ : γ ∈ Gamma0 N) (hδ : δ ∈ Gamma0 N)
    (hd : (γ 1 1 : ZMod N) = (δ 1 1 : ZMod N)) :
    f ∣[k] γ = f ∣[k] δ := by
  let φ := Gamma0Map N
  change φ ⟨γ,hγ⟩ = φ ⟨δ,hδ⟩ at hd
  have he : f ∣[k] (γ * δ⁻¹) = f := by
    apply hf.gamma1_mem _ ((Gamma0 N).mul_mem hγ ((Gamma0 N).inv_mem hδ))
    change φ (⟨γ,hγ⟩ * (⟨δ,hδ⟩ : Gamma0 N)⁻¹) = 1
    rw [map_mul,hd,← map_mul,mul_inv_cancel,map_one]
  calc
    _ = f ∣[k] (γ * δ⁻¹ * δ) := by rw [inv_mul_cancel_right]
    _ = _ := by rw [SlashAction.slash_mul,he]

private def shift {D : ℕ} (x : ZMod D) : GQ := GQ.upper (x.val / D)

private theorem shift_gamma (hf : Invariant (Gamma1 N) k f)
    {γ : SL(2,ℤ)} (hγ : γ ∈ Gamma0 (N*D^2))
    {x y : ZMod D} (h : x * (γ 1 1 : ZMod D) = y * (γ 0 0 : ZMod D)) :
    (f ∣[k] (shift x)) ∣[k] γ = (f ∣[k] γ) ∣[k] (shift y) := by
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (Gamma0_mem.mp hγ)
  push_cast at hc
  have e : (D:ℤ) ∣ (x.val : ℤ) * γ 1 1 - y.val * γ 0 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simp [h])
  obtain ⟨b,hb⟩ := e
  let M := !![γ 0 0 + x.val * N*D*c, γ 0 1 + b - x.val * y.val * N*c;
              γ 1 0, γ 1 1 - y.val * N*D*c]
  have hm : M.det = 1 := by
    rw [← γ.property, Matrix.det_fin_two,Matrix.det_fin_two]
    simp [M,hc] at hb ⊢
    linear_combination (N:ℤ)*(D:ℤ)*c * hb
  let δ : SL(2,ℤ) := ⟨M,hm⟩
  have hg := gamma0_mono (dvd_mul_right ..) hγ
  have he := hf.slash_eq hg (δ := δ)
    (Gamma0_mem.mpr (Gamma0_mem.mp hg)) (by simp [δ,M])

  have rel : shift x * GQ.int γ = GQ.int δ * shift y := by
    have hb' := congrArg (Int.cast : ℤ → ℚ) hb
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [shift,GQ.mul_apply,δ,M,hc] at hb' ⊢ <;>
      field_simp [NeZero.ne D]
    · linear_combination hb'
    · ring
  rw [he,← GQ.slash_int, ← SlashAction.slash_mul, rel, SlashAction.slash_mul, GQ.slash_int]

private theorem slice_eq (k : ℤ) (r : ZMod D) :
    slice 1 r f = (D:ℂ)⁻¹ • ∑ x : ZMod D,
      ZMod.stdAddChar (x * -r) • (f ∣[k] (shift x)) := by
  simp only [slice,shift,GQ.slash_upper,one_mul,Rat.cast_div,Rat.cast_natCast]

theorem slice_slash (hf : Invariant (Gamma1 N) k f)
    {γ : SL(2,ℤ)} (hγ : γ ∈ Gamma0 (N*D^2)) (r : ZMod D) :
    slice 1 r f ∣[k] γ = slice 1 ((γ 0 0 : ZMod D)^2 * r) (f ∣[k] γ) := by
  have hd : D ∣ N*D^2 := dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) N
  have had := gamma0_ad (gamma0_mono hd hγ)
  let u : (ZMod D)ˣ := Units.mkOfMulEqOne _ _ had
  rw [slice_eq k,slice_eq k,ModularForm.SL_smul_slash, SlashAction.sum_slash]
  congr 1
  rw [← Equiv.sum_comp (u^2).mulRight]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e : (u^2).mulRight y = y * (γ 0 0 : ZMod D)^2 := by
    change y * ↑(u^2) = _
    rw [Units.val_pow_eq_pow_val]; rfl
  rw [ModularForm.SL_smul_slash,e,mul_assoc,mul_neg,shift_gamma hf hγ (y := y)]
  rw [sq,mul_assoc,mul_assoc,had,mul_one]


theorem Controlled.slice (hf : Controlled f) (r : ZMod D) :
    Controlled (slice 1 r f) := by
  rw [slice_eq 0]
  exact (sum fun _ _ => (hf.slashQ ..).smul _).smul _

theorem Vanishing.slice (hf : Vanishing k f) (r : ZMod D) :
    Vanishing k (slice 1 r f) := by
  rw [slice_eq k]
  exact (sum fun _ _ => (hf.slashQ _).smul _).smul _

theorem Invariant.slice (hf : Invariant (Gamma1 N) k f) (r : ZMod D) :
    Invariant (Gamma1 (N*D^2)) k (slice 1 r f) := by
  intro γ hγ
  have hd : D ∣ N*D^2 := dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) N
  rw [slice_slash hf (Gamma1_in_Gamma0 _ hγ),
    hf _ (gamma1_mono (dvd_mul_right ..) hγ), ((Gamma1_mem ..).mp (gamma1_mono hd hγ)).1,
    one_pow, one_mul]

theorem IsForm.slice (hf : IsForm (Gamma1 N) k f) (r : ZMod D) :
    IsForm (Gamma1 (N*D^2)) k (slice 1 r f) := ⟨hf.controlled.slice _,hf.invariant.slice _⟩


theorem IsCuspForm.slice (hf : IsCuspForm (Gamma1 N) k f) (r : ZMod D) :
    IsCuspForm (Gamma1 (N*D^2)) k (slice 1 r f) := ⟨hf.form.slice _,hf.vanishing.slice _⟩

theorem QSeries.change {a : ℕ → ℂ} (h : QSeries 1 f a)
    (hf : IsCuspForm (Gamma N) k f) {u : ℕ → ℂ} (hu : Function.Periodic u D) :
    ∃ g, IsCuspForm (Gamma (N*D^2)) k g ∧ QSeries 1 g (fun n => u n * a n) := by
  have hf' : IsCuspForm (Gamma1 N) k f :=
    ⟨⟨hf.controlled, invariant_gamma1_iff.mpr ⟨hf.invariant,h.period one_ne_zero⟩⟩,
      hf.vanishing⟩
  refine ⟨∑ r : ZMod D, u r.val • Modular.slice 1 r f,
    (IsCuspForm.sum (fun r _ => (hf'.slice r).smul _)).mono (gamma_le_gamma1 _),?_⟩
  convert QSeries.sum (fun (r : ZMod D) _ => (h.slice one_ne_zero r).smul (u r.val)) using 1
  funext n
  simp [Finset.sum_apply,ZMod.val_natCast,hu.map_mod_nat]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
