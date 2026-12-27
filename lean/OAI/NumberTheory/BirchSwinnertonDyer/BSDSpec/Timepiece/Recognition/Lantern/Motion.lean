module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern.Face

/-!
# Actions and the periodic field

On the ambient union we untwist the nonpositive action (using Frobenius
forcing to take roots). Then the periodic part of the union carries this
action too. We identify fixed fields layer by layer and build the input data
for the column comparison.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern

open Filter Function
open scoped LaurentSeries
open BSD BSD.P3 BSD.P3.Timepiece BSD.Common.Hodge
open WeilGroup Cyc Hub

variable {p : Nat.Primes} {W : Subgroup (WeilGroup p)} {g f : WeilGroup p}
  {H K : Level p} {σ : J p}
  {D : Board W (k0 p)}

def Goes (W : Subgroup (WeilGroup p)) (g : WeilGroup p) : Prop :=
  g ∈ W ∧ g.deg ≤ 0

lemma Goes.cross (h : Goes W g) (H : Level p) : Cross W g H (turn g H) :=
  cross_turn h.1 h.2 _

lemma Goes.mul (hf : Goes W f) (hg : Goes W g) : Goes W (f*g) :=
  ⟨mul_mem hf.1 hg.1, by rw [deg_mul]; exact add_nonpos hf.2 hg.2⟩

def power (g : WeilGroup p) : ℕ := (p : ℕ)^(-g.deg).toNat

lemma power_one : power (1 : WeilGroup p) = 1 := by simp [power]

lemma power_mul (hf : Goes W f) (hg : Goes W g) : power (f*g) = power f * power g := by
  rw [power,deg_mul,neg_add,
    Int.toNat_add (neg_nonneg.mpr hf.2) (neg_nonneg.mpr hg.2),pow_add]
  rfl

lemma power_anchor_pow (p : Nat.Primes) (m : ℕ) : power (anchor p^m) = (p : ℕ)^m := by
  rw [power,deg_anchor_pow,neg_neg,Int.toNat_natCast]

lemma power_inj {F : Type*} [Field F] [CharP F p] (g : WeilGroup p) :
    Injective fun x : F => x ^ power g :=
  (iterateFrobenius F p _).injective

namespace Face
variable (e : Face D)

lemma motion_exists (g : WeilGroup p) : ∃ a : e.F →+* e.F,
    ∀ ⦃H K⦄, Cross W g H K → ∀ x, a (e.i H x) ^ power g = e.i K (mv D g H K x) := by
  by_cases hg : Goes W g
  · -- Glue substitutions first.
    obtain ⟨b,hb⟩ := glue e.i e.jointly
      (fun H => (e.i (turn g H)).comp (mv D g H (turn g H))) (by
        intro H K h x
        refine ⟨_,e.res h x,?_⟩
        rw [RingHom.comp_apply,RingHom.comp_apply,← e.res (turn_mono g h),
          ← mul D (cross_one W (turn_mono g h)) (hg.cross H),
          ← mul D (hg.cross K) (cross_one W h),one_mul,mul_one])
    rw [show power g = (p : ℕ)^(-g.deg).toNat from rfl]
    -- Lift through Frobenius, using sparseness.
    obtain ⟨a,ha⟩ := lift_hom (iterateFrobenius e.F p (-g.deg).toNat) (RingHom.injective _) b (by
      intro y
      obtain ⟨H,x,rfl⟩ := e.jointly y
      obtain ⟨z,hz⟩ := Thin.root p (iterateFrobeniusEquiv (k0 p) p _).surjective
        (forced e.accepts D e.supply (hg.cross H) x)
      exact ⟨e.i _ z, by rw [iterateFrobenius_def,← map_pow,hz,hb]; rfl⟩)
    refine ⟨a, fun H K h x => ?_⟩
    rw [← iterateFrobenius_def,ha,hb,RingHom.comp_apply,← e.res h.le,
      ← mul D (cross_one W h.le) (hg.cross H),one_mul]
  · exact ⟨.id _,fun _ _ h => (hg ⟨h.mem,h.deg⟩).elim⟩

/-- Untwisted action on the ambient union. Used at g satisfying Goes. -/
def act (g : WeilGroup p) := (e.motion_exists g).choose

lemma law (h : Cross W g H K) (x) :
    e.act g (e.i H x) ^ power g = e.i K (mv D g H K x) :=
  (e.motion_exists g).choose_spec h x

lemma act_mul (hf : Goes W f) (hg : Goes W g) (y) :
    e.act (f*g) y = e.act f (e.act g y) := by
  obtain ⟨H,x,rfl⟩ := e.jointly y
  apply power_inj (f*g)
  dsimp only
  rw [e.law ((hf.cross _).mul (hg.cross H)), mul D (hf.cross _) (hg.cross H),
    power_mul hf hg,mul_comm (power f),pow_mul,← map_pow,e.law (hg.cross H),e.law (hf.cross _)]

lemma act_one (y) : e.act 1 y = y := by
  obtain ⟨H,x,rfl⟩ := e.jointly y
  have h := e.law (cross_one W (le_refl H)) x
  rw [power_one,pow_one] at h
  exact h.trans (congrArg _ (D.id_actual ..))

lemma act_norm (hg : Goes W g) (y) : ‖e.act g y‖ = ‖y‖ := by
  obtain ⟨H,x,rfl⟩ := e.jointly y
  by_cases hx : x = 0
  · simp [hx]
  have ex := scroll_exact hx
  have ex' : Exact ((power g : ℤ)*x.order) _ :=
    (subst_turn D hg.1 hg.2 H).exact ex
  have hp : 0 < power g := pow_pos p.2.pos _
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hp.ne').mp
  rw [← norm_pow,e.law (hg.cross H),e.norm ex',e.norm ex,rho_turn,mul_comm,zpow_mul,zpow_natCast]

lemma act_κ (hg : Goes W g) (a) : e.act g (e.κ a) ^ power g = e.κ a := by
  have ht := hg.cross ⊤
  have eq : mv D g _ _ (HahnSeries.single 0 a) = _ := (subst D ht).coeff a
  exact (e.κ_eq ⊤ a).symm ▸
    (e.law ht _).trans ((congrArg _ eq).trans (e.κ_eq _ _).symm)

lemma inertia_acts (_e : Face D) (σ : J p) : Goes W σ.val :=
  ⟨_e.accepts.mem σ,σ.property.1.le⟩

lemma anchor_acts (_e : Face D) : Goes W (anchor p) :=
  ⟨_e.accepts.mem_anchor,by rw [deg_anchor]; omega⟩

lemma anchor_pow_acts (_e : Face D) (m : ℕ) : Goes W (anchor p^m) :=
  ⟨pow_mem _e.accepts.mem_anchor _,by rw [deg_anchor_pow]; omega⟩

lemma interlace (hg : Goes W g) (σ : J p) (y) :
    e.act g (e.act σ.val y) = e.act (adj g σ).val (e.act g y) := by
  rw [← e.act_mul hg (e.inertia_acts σ), ← e.act_mul (e.inertia_acts _) hg,
    adj_val, inv_mul_cancel_right]

lemma act_stable (h : Stable K σ.val) (x) :
    e.act σ.val (e.i K x) = e.i K (loc D K σ x) := by
  have eq := e.law (e.accepts.cross_stable h) x
  rw [power,σ.property.1,neg_zero,Int.toNat_zero,pow_zero,pow_one] at eq
  exact eq

lemma act_mem (h : σ ∈ H) (x) : e.act σ.val (e.i H x) = e.i H x :=
  (e.act_stable (stable_mem h) x).trans (congrArg _ (D.trivial h _))

/-- Fixed field, by the power-spanning and distinct-conjugates argument. -/
lemma fixed_stage (H : Level p) (y : e.F) :
    (∀ σ ∈ H, e.act σ.val y = y) ↔ y ∈ Set.range (e.i H) := by
  constructor
  · obtain ⟨U,x,rfl⟩ := e.jointly y
    obtain ⟨K,le,round⟩ := exists_round (H ⊓ U)
    rw [← e.res (le.trans inf_le_right)]
    intro h
    have hu := round.under (le.trans inf_le_left)
    obtain ⟨z,hz⟩ := invariants e.accepts D e.supply hu (mv D 1 U K x)
      (fun σ mem => (e.i K).injective ((e.act_stable (round _) _).symm.trans (h σ mem)))
    exact ⟨z, by rw [← hz,e.res hu.le]⟩
  · rintro ⟨x,rfl⟩ σ h; exact e.act_mem h _

/-- Periodic part of the ambient union. -/
def sea : Subfield e.F where
  carrier := {y | ∀ᶠ m in periods, e.act (anchor p^m) y = y}
  zero_mem' := by simp only [_root_.Set.mem_ofPred_eq] at *; exact Eventually.of_forall (fun _ => map_zero _)
  one_mem' := by simp only [_root_.Set.mem_ofPred_eq] at *; exact Eventually.of_forall (fun _ => map_one _)
  add_mem' hx hy := by simp only [_root_.Set.mem_ofPred_eq] at *; exact (hx.and hy).mono fun _ h => by rw [map_add,h.1,h.2]
  mul_mem' hx hy := by simp only [_root_.Set.mem_ofPred_eq] at *; exact (hx.and hy).mono fun _ h => by rw [map_mul,h.1,h.2]
  neg_mem' hx := by simp only [_root_.Set.mem_ofPred_eq] at *; exact hx.mono fun _ h => by rw [map_neg,h]
  inv_mem' _ hx := by simp only [_root_.Set.mem_ofPred_eq] at *; exact hx.mono fun _ h => by rw [map_inv₀,h]

lemma period {y} : y ∈ e.sea ↔ ∀ᶠ m in periods, e.act (anchor p^m) y = y := Iff.rfl

lemma on_sea (hg : Goes W g) {y} (hy : y ∈ e.sea) : e.act g y ∈ e.sea := by
  obtain ⟨H,x,rfl⟩ := e.jointly y
  rw [period]
  filter_upwards [e.period.mp hy,eventually_central H (anchor p)] with m hm hc
  obtain ⟨σ,mem,eq⟩ := hc g
  rw [← e.act_mul (e.anchor_pow_acts _) hg,eq,e.act_mul (hg.mul (e.anchor_pow_acts _)) (e.inertia_acts _),
    e.act_mem mem,e.act_mul hg (e.anchor_pow_acts _),hm]

lemma of_one_period {m : ℕ} (pos : 0 < m) {y}
    (fix : e.act (anchor p^m) y = y) : y ∈ e.sea := by
  rw [period]
  filter_upwards [eventually_dvd pos]
  rintro _ ⟨n,rfl⟩
  induction n with
  | zero => rw [mul_zero,pow_zero,e.act_one]
  | succ n ih =>
    rw [Nat.mul_succ,pow_add,e.act_mul (e.anchor_pow_acts _) (e.anchor_pow_acts _),fix,ih]

lemma at_pure {m : ℕ} (h : Pure D H m) (x) :
    e.act (anchor p^m) (e.i H x) = e.i H x ↔
      ∀ i, x.coeff i ^ ((p : ℕ)^m) = x.coeff i := by
  rw [← h.periodic, ← (e.i H).injective.eq_iff, ← e.law h.cross,map_pow,
    ← power_anchor_pow]
  exact (power_inj _).eq_iff.symm

/-- Precisely finite constant extensions on each scroll. -/
lemma sea_iff (H : Level p) (x) :
    e.i H x ∈ e.sea ↔
      ∃ m : ℕ, 0 < m ∧ ∀ i, x.coeff i ^ ((p : ℕ)^m) = x.coeff i := by
  rw [period]
  constructor
  · intro h
    obtain ⟨m,pos,pure,eq⟩ := (eventually_pos.and ((e.normal H).and h)).exists
    exact ⟨m,pos,(e.at_pure pure x).mp eq⟩
  · rintro ⟨m,pos,all⟩
    filter_upwards [e.normal H,eventually_dvd pos] with n pure mul
    obtain ⟨c,rfl⟩ := mul
    exact (e.at_pure pure x).mpr fun i => Recur.promote (all i) c

lemma parameter_sea (H : Level p) : e.i H (T _) ∈ e.sea := by
  refine (e.sea_iff _ _).mpr ⟨1,by decide,?_⟩
  intro i
  rw [T,HahnSeries.coeff_single]
  split
  · exact one_pow _
  · exact zero_pow (pow_pos p.2.pos _).ne'

lemma κ_sea (a) : e.κ a ∈ e.sea := by
  rw [e.κ_eq ⊤,sea_iff]
  obtain ⟨m,pos,eq⟩ := k0.periodic a
  refine ⟨m,pos,fun i => ?_⟩
  rw [HahnSeries.coeff_single]
  split
  · exact eq
  · exact zero_pow (pow_pos p.2.pos _).ne'

def coeff : k0 p →+* e.sea := e.κ.codRestrict _ e.κ_sea

instance : CharP e.sea p := charP_of_injective_ringHom e.coeff.injective _

def actSea (hg : Goes W g) : e.sea →+* e.sea :=
  ((e.act g).comp e.sea.subtype).codRestrict _ fun y => e.on_sea hg y.2

def s : e.sea ≃+* e.sea :=
  RingEquiv.ofBijective (e.actSea e.anchor_acts) ⟨(e.actSea _).injective, by
    intro y
    obtain ⟨m,pos,eq⟩ := (eventually_pos.and (e.period.mp y.2)).exists
    cases m with
    | zero => omega
    | succ m =>
      rw [pow_succ',e.act_mul e.anchor_acts (e.anchor_pow_acts _)] at eq
      exact ⟨e.actSea (e.anchor_pow_acts _) y,Subtype.ext eq⟩⟩

lemma s_pow (m : ℕ) (y) : ((e.s^m) y).val = e.act (anchor p^m) y.val := by
  induction m with
  | zero => rw [pow_zero,pow_zero,e.act_one]; rfl
  | succ m ih =>
    rw [pow_succ',pow_succ',e.act_mul e.anchor_acts (e.anchor_pow_acts _),← ih]
    rfl

instance : MulSemiringAction (J p) e.sea where
  smul σ := e.actSea (e.inertia_acts σ)
  one_smul y := Subtype.ext (e.act_one y.val)
  mul_smul σ τ y := Subtype.ext (e.act_mul (e.inertia_acts σ) (e.inertia_acts τ) y.val)
  smul_zero σ := map_zero (e.actSea (e.inertia_acts σ))
  smul_add σ := map_add (e.actSea (e.inertia_acts σ))
  smul_one σ := map_one (e.actSea (e.inertia_acts σ))
  smul_mul σ := map_mul (e.actSea (e.inertia_acts σ))

lemma smul_coe (σ : J p) (y : e.sea) : (σ • y).val = e.act σ.val y.val := rfl

instance : IsIsometricSMul (J p) e.sea :=
  ⟨fun σ => AddMonoidHomClass.isometry_of_norm (e.actSea (e.inertia_acts σ))
    (fun _ => e.act_norm (e.inertia_acts σ) _)⟩

lemma sea_stage (H : Level p) (y : e.sea) :
    (∀ σ ∈ H, σ • y = y) ↔ y.val ∈ Set.range (e.i H) := by
  simpa only [Subtype.ext_iff,e.smul_coe] using e.fixed_stage H y.val

lemma complete_sea (H : Level p) {m : ℕ} (pos : 0 < m) :
    IsComplete {y : e.sea | (∀ σ ∈ H, σ • y = y) ∧ (e.s ^ m) y = y} := by
  rw [Subtype.isComplete_iff]
  intro l hl h
  have bound : ∀ᶠ y in l, y ∈ Set.range (e.i H) ∧ e.act (anchor p^m) y = y := by
    filter_upwards [le_principal_iff.mp h]
    rintro _ ⟨y,⟨hy,hs⟩,rfl⟩
    exact ⟨(e.sea_stage _ _).mp hy, by rw [← e.s_pow,hs]⟩
  obtain ⟨y,hy,lim⟩ := e.complete H l hl (le_principal_iff.mpr (bound.mono fun _ => And.left))
  have cont := (AddMonoidHomClass.isometry_of_norm _ (e.act_norm (e.anchor_pow_acts m))).continuous
  have := hl.1
  have fix : e.act (anchor p^m) y = y :=
    (isClosed_eq cont continuous_id).mem_of_tendsto (tendsto_id.mono_left lim)
      (bound.mono fun _ => And.right)
  refine ⟨y, ⟨⟨y,e.of_one_period pos fix⟩, ⟨(e.sea_stage _ _).mpr hy,Subtype.ext ?_⟩, rfl⟩, lim⟩
  rw [e.s_pow]
  exact fix

end Face

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern
