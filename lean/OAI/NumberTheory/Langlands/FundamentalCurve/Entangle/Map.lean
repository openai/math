module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic
public import OAI.NumberTheory.Langlands.RankHom
public import OAI.NumberTheory.Langlands.RankedLimit

/-! Pushing forward charts by rank homomorphisms. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise ENNReal

open MeasureTheory

variable {L : Type*} [CompleteLattice L] [Ranked L] {ι : Type} [Fintype ι]
variable {M : Type*} [CompleteLattice M] [Ranked M]

/-- Transfer fuel along a map scaling rank and surjective on the regular domain. -/
theorem fuel_map {P : L → Prop} {Q : M → Prop} (f : L → M) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ y, Q y ↔ ∃ x, P x ∧ f x = y) (ht : P ⊤) (ht' : f ⊤ = ⊤)
    (hk : ∀ x, rk (f x) = r * rk x)
    {d : L → ℝ} {e : M → ℝ} (hd : ∀ x, P x → e (f x) = r * d x) :
    fuel Q e = ENNReal.ofReal r * fuel P d := by
  let F : Subtype P → Subtype Q := fun x => ⟨f x, (h _).mpr ⟨x,x.2,rfl⟩⟩
  have hF : Function.Surjective F := by
    rintro ⟨y,hy⟩
    obtain ⟨x,hx,rfl⟩ := (h y).mp hy
    exact ⟨⟨x,hx⟩,rfl⟩
  have hp (t) : rawProfit Q e t = r * rawProfit P d t := by
    unfold rawProfit
    rw [Real.mul_iSup_of_nonneg hr, ← hF.iSup_comp]
    refine iSup_congr fun x => ?_
    simp only [F, hk, hd x x.2]
    ring
  have hk' (t) : fuelKernel Q e t = r * fuelKernel P d t := by
    unfold fuelKernel
    rw [hp, ←ht', hd ⊤ ht, hk]
    split <;> ring
  unfold fuel
  simp_rw [hk', ENNReal.ofReal_mul hr]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]

namespace Chart

variable (c : Chart L ι) (f : RankHom L M) (hf : 0 < f.scale)

/-- Pushforward with degrees scaled by rank factor; irregular off image. -/
def map (hf : 0 < f.scale) : Chart M ι where
  reg y := ∃ x, c.reg x ∧ f x = y
  deg y := f.scale • c.deg (Function.invFun f y)
  reg_bot := ⟨⊥, c.reg_bot, map_bot f.toBoundedLatticeHom⟩
  reg_top := ⟨⊤, c.reg_top, map_top f.toBoundedLatticeHom⟩
  reg_sup := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x ⊔ y, c.reg_sup hx hy, map_sup ..⟩
  reg_inf := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x ⊓ y, c.reg_inf hx hy, map_inf ..⟩
  deg_bot := by
    rw [←map_bot f.toBoundedLatticeHom, Function.leftInverse_invFun (f.injective hf) _, c.deg_bot, smul_zero]
  deg_sym := by
    rintro _ ⟨x,hx,rfl⟩ X
    rw [Function.leftInverse_invFun (f.injective hf) _]
    simp [c.deg_sym hx]
  bounded X hX := by
    obtain ⟨C,hC⟩ := c.bounded X hX
    refine ⟨f.scale * C, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    rw [Function.leftInverse_invFun (f.injective hf) _]
    exact mul_le_mul_of_nonneg_left (hC x hx) hf.le
  supermod X hX := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    rw [←map_sup, ←map_inf]
    simp only [Function.leftInverse_invFun (f.injective hf) _, LinearMap.smul_apply,
      smul_eq_mul, ←mul_add]
    exact mul_le_mul_of_nonneg_left (c.supermod X hX hx hy) hf.le

theorem map_reg (y : M) : (c.map f hf).reg y ↔ ∃ x, c.reg x ∧ f x = y := Iff.rfl

@[simp] theorem map_reg_apply (x : L) : (c.map f hf).reg (f x) ↔ c.reg x := by
  simp [map_reg, (f.injective hf).eq_iff]

@[simp] theorem map_deg (x : L) : (c.map f hf).deg (f x) = f.scale • c.deg x := by
  simp [map, Function.leftInverse_invFun (f.injective hf) x]

@[simp] theorem map_d (X) (x : L) : (c.map f hf).d X (f x) = f.scale * c.d X x := by
  simp [d]

theorem map_w (X) : (c.map f hf).w X = ENNReal.ofReal f.scale * c.w X :=
  fuel_map f hf.le (c.map_reg f hf) c.reg_top (map_top f.toBoundedLatticeHom) f.rk_apply fun _ _ => map_d ..


variable {c} in
theorem Closed.map [CutOK L] (hc : c.Closed) : (c.map f hf).Closed := by
  let := Ranked.metricSpace L
  let := Ranked.metricSpace M
  have := RankMetric.completeSpace L
  have h1 : LipschitzWith ⟨f.scale,hf.le⟩ f :=
    LipschitzWith.of_dist_le_mul fun x y => (f.rdist_apply x y).le
  have h2 : AntilipschitzWith ⟨f.scale⁻¹, inv_nonneg.mpr hf.le⟩ f := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    change rdist x y ≤ f.scale⁻¹ * rdist (f x) (f y)
    rw [f.rdist_apply, inv_mul_cancel_left₀ hf.ne']
  have h := (h2.isClosedEmbedding h1.uniformContinuous).isClosedMap
  intro X hx
  obtain ⟨D,hD⟩ := hc X hx
  apply Models.of_level ((c.map f hf).goodRaw (interior_subset hx))
  intro r
  convert h _ (hD.level (r / f.scale)) using 1
  ext y
  simp only [Set.mem_ofPred, map_reg, Set.mem_image]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,h⟩
    exact ⟨x,⟨hx,(div_le_iff₀' hf).mpr (by rwa [map_d] at h)⟩,rfl⟩
  · rintro ⟨x,⟨hx,h⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩, by rw [map_d]; exact (div_le_iff₀' hf).mp h⟩

end Chart

variable {c : Chart L ι} {κ : Fin 2 → ℝ} {e : Form (Test ι)}

/-- Transfer along a rank homomorphism, even when degrees only agree on
the regular domain. -/
theorem AX.transfer {d : Chart M ι} (h : AX c κ e) (f : RankHom L M)
    (hr : ∀ y, d.reg y ↔ ∃ x, c.reg x ∧ f x = y)
    (hd : ∀ x, c.reg x → d.deg (f x) = f.scale • c.deg x) :
    AX d κ (f.scale • e) := by
  have ht : f ⊤ = ⊤ := map_top _
  have ff {a : L → ℝ} {b : M → ℝ} :
      (∀ x, c.reg x → b (f x) = f.scale * a x) →
      fuel d.reg b = ENNReal.ofReal f.scale * fuel c.reg a :=
    fuel_map f f.scale_nonneg hr c.reg_top ht f.rk_apply
  refine ⟨⟨h.coeff, by simp [h.sym], ?_⟩, ?_⟩
  · intro X hx
    have he : d.w X = ENNReal.ofReal f.scale * c.w X :=
      ff fun x hx => by simp [Chart.d, hd x hx]
    rw [he]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h.finite X hx)
  intro I J _ _ X Y K _ u' r hu' ha
  choose u hu he using fun i => (hr _).mp (hu' i)
  have eu : u' = f ∘ u := (funext he).symm
  rw [eu]
  let P := c.packet κ e X Y
  let Q := d.packet κ (f.scale • e) X Y
  have hm x (hx : c.reg x) : Q.m (f x) = f.scale • P.m x := by
    simp only [Q,P,Chart.packet, hd x hx]; rfl
  let R := P.charge u r
  let S := Q.charge (f ∘ u) r
  have hM x (hx : c.reg x) : S.m (f x) = f.scale • R.m x := by
    simp only [S,R,Packet.charge, hm x hx, smul_add, Function.comp_apply,
      ←map_inf, f.rk_apply, Finset.smul_sum, smul_smul]
  have hE : S.e = f.scale * R.e := by
    have hq : Q.e = f.scale * P.e := rfl
    simp only [S,R,Packet.charge,hq,Function.comp_apply,←map_inf,f.rk_apply,
      hm _ (hu _), Lor.pair_smul, mul_add, Finset.mul_sum, mul_div_assoc',
      mul_assoc]
  have f1 := ff (a:=R.a) (b:=S.a) fun x hx => congrArg Prod.fst (hM x hx)
  change S.Rect d.reg
  intro t ht
  have f2 := ff (a:=R.a + t • R.b) (b:=S.a + t • S.b) fun x hx => by
    simp [Packet.a,Packet.b,hM x hx, mul_add, mul_left_comm t]
  rw [f1,f2,hE, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal f.scale_nonneg, mul_left_comm (2*t), ←mul_add]
  exact mul_le_mul_of_nonneg_left (h.rect X Y u r hu ha t ht) f.scale_nonneg

theorem AX.map (h : AX c κ e) (f : RankHom L M) (hf : 0 < f.scale) :
    AX (c.map f hf) κ (f.scale • e) :=
  h.transfer f (c.map_reg f hf) (fun x _ => c.map_deg f hf x)
