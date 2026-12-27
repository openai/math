module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Gap.Ribbon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DRFil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Filtered

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter Module
open scoped Topology TensorProduct

namespace Gap

lemma exists_shot (p : Nat.Primes) (n : ℕ) :
    ∃ f : BDR p →ₗ[ℚ_[p]] Jet p n,
      ∀ x : BDRPlus p, f (algebraMap _ _ x) = algebraMap _ _ x := by
  let i := (IsScalarTower.toAlgHom ℚ_[p] (BDRPlus p) (BDR p)).toLinearMap
  obtain ⟨r,h⟩ := i.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (BDRPlus.inj p))
  refine ⟨(IsScalarTower.toAlgHom _ _ _).toLinearMap.comp r, fun x => ?_⟩
  exact congrArg (algebraMap (BDRPlus p) (Jet p n)) (DFunLike.congr_fun h x)

def shot (p : Nat.Primes) (n : ℕ) := (exists_shot p n).choose

lemma shot_plus (n : ℕ) (x : BDRPlus p) :
    shot p n (algebraMap _ _ x) = algebraMap _ _ x :=
  (exists_shot p n).choose_spec x

lemma shot_zero (n : ℕ) {x} (hx : x ∈ BDR.plus p) :
    shot p n x = 0 ↔ x ∈ BDR.fil p n := by
  obtain ⟨x,rfl⟩ := (BDR.mem_plus _ _).mp hx
  rw [shot_plus,Jet.eq_zero,BDR.mem_fil_nat]

lemma shot_gal (n : ℕ) {x} (hx : x ∈ BDR.plus p) (g : Gp p) :
    shot p n (g • x) = g • shot p n x := by
  obtain ⟨x,rfl⟩ := (BDR.mem_plus _ _).mp hx
  rw [← BDRPlus.algebraMap_smul,shot_plus,shot_plus,Jet.algebraMap_smul]

lemma shot_mul (n : ℕ) {x y} (hx : x ∈ BDR.plus p) (hy : y ∈ BDR.plus p) :
    shot p n (x*y) = shot p n x * shot p n y := by
  obtain ⟨x,rfl⟩ := (BDR.mem_plus _ _).mp hx
  obtain ⟨y,rfl⟩ := (BDR.mem_plus _ _).mp hy
  rw [← map_mul,shot_plus,shot_plus,shot_plus,map_mul]

lemma shot_continuous (n : ℕ) {V : CRep ℚ_[p] (Gp p)} (c : Coord V)
    (f : Periods p V →ₗ[BDR p] BDR p) (hf : ∀ x ∈ Periods.fil p V 0, f x ∈ BDR.plus p) :
    Continuous (fun x => shot p n (f (c.vD (c.inD x)))) := by
  let e (i : c.ι) := c.row.symm (Pi.single i 1)
  have he (i) : f (e i) ∈ BDR.plus p := by
    refine hf _ ((c.row_fil ..).mp ?_)
    intro j
    simp only [e,LinearEquiv.apply_symm_apply,BDR.mem_fil_zero]
    by_cases h : j = i
    · subst j; simp
    · rw [Pi.single_eq_of_ne h]; exact (BDR.plus p).zero_mem
  let t := B.has_core p
  have s (x : c.D (Band.core p)) :
      shot p n (f (c.vD (c.inD x))) =
        ∑ i, B.expan t n (x.val i) * shot p n (f (e i)) := by
    have de : c.vD (c.inD x) = ∑ i,
        algebraMap _ (BDR p) (B.dr t (x.val i)) • e i := by
      apply c.row.injective
      simp only [e,map_sum,map_smul,LinearEquiv.apply_symm_apply]
      funext i
      refine (c.row_view ..).trans ((B.see_put (x.val i)).trans ?_)
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,mul_one]; rfl
      · intro j _ h
        rw [Pi.smul_apply,Pi.single_eq_of_ne (Ne.symm h),smul_zero]
      · simp
    rw [de,map_sum,map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul,smul_eq_mul,shot_mul n (by exact ⟨_,rfl⟩) (he i),shot_plus,B.dr_expan]
  simp_rw [s]
  exact continuous_finsetSum _ fun i _ =>
    ((B.continuous_expan ..).comp ((continuous_apply i).comp continuous_subtype_val)).mul
      continuous_const

variable {V : CRep ℚ_[p] (Gp p)} {ι : Type}
lemma shot_onto (n : ℕ) (y : Jet p n) :
    ∃ x ∈ BDR.plus p, shot p n x = y := by
  obtain ⟨x,rfl⟩ := Jet.surjective _ _ y
  exact ⟨_, ⟨x,rfl⟩, shot_plus _ _⟩

/-- Lattice of periods in diagonal coordinates, with a smaller lattice. -/
structure Window (V : CRep ℚ_[p] (Gp p)) (ι : Type) where
  k : ι → ℤ
  n : ι → ℕ
  axis : Periods p V ≃ₗ[BDR p] (ι → BDR p)
  gal (g x i) : axis (Periods.gal (base p) V g x) i =
    chiQp p g ^ k i • g • axis x i

namespace Window

variable (W : Window V ι)

def line (i : ι) : Periods p V →ₗ[BDR p] BDR p :=
  (LinearMap.proj i).comp W.axis.toLinearMap

def wide : Submodule ℚ_[p] (Periods p V) where
  carrier := {x | ∀ i, W.line i x ∈ BDR.plus p}
  zero_mem' i := by rw [map_zero]; exact (BDR.plus p).zero_mem
  add_mem' hx hy i := by rw [map_add]; exact (BDR.plus p).add_mem (hx i) (hy i)
  smul_mem' a x hx i := by
    change ((W.line i).restrictScalars ℚ_[p]) (a • x) ∈ _
    rw [map_smul]
    exact ((BDR.plus p).restrictScalars ℚ_[p]).smul_mem (hx i) _

lemma gal_wide {x} (hx : x ∈ W.wide) (g : Gp p) :
    Periods.gal (base p) V g x ∈ W.wide := by
  intro i
  change W.axis _ i ∈ _
  rw [gal]
  exact ((BDR.plus p).restrictScalars ℚ_[p]).smul_mem (BDR.smul_mem_plus g (hx i)) _

abbrev Print := ∀ i, Jet p (W.n i)

def spot : Periods p V →ₗ[ℚ_[p]] W.Print :=
  LinearMap.pi fun i => (shot p (W.n i)).comp ((W.line i).restrictScalars ℚ_[p])

lemma spot_apply (x i) : W.spot x i = shot p (W.n i) (W.axis x i) := rfl

lemma spot_gal {x} (hx : x ∈ W.wide) (g i) :
    W.spot (Periods.gal (base p) V g x) i =
      raw p (W.k i) (W.n i) g (W.spot x i) := by
  have h : W.axis x i ∈ _ := hx i
  rw [spot_apply,spot_apply,gal,map_smul,shot_gal _ h,raw_apply]

def thin : Submodule ℚ_[p] (Periods p V) := W.wide ⊓ LinearMap.ker W.spot

lemma mem_thin (x) :
    x ∈ W.thin ↔ ∀ i, W.axis x i ∈ BDR.fil p (W.n i) := by
  change (_ ∧ W.spot x = 0) ↔ _
  constructor
  · rintro ⟨hx,e⟩ i
    exact (shot_zero _ (hx i)).mp (congrFun e i)
  · intro h
    have mem : x ∈ W.wide :=
      fun i => (BDR.mem_fil_zero _).mp (BDR.fil_anti p (by positivity) (h i))
    exact ⟨mem,funext fun i => (shot_zero _ (mem i)).mpr (h i)⟩

def Good (x : Periods p V) : Prop :=
  x ∈ W.wide ∧
  ∀ g ∈ H' p, Periods.gal (base p) V g x - x ∈ W.thin

abbrev Pay := Ribbon p W.k W.n

def showPay : W.Pay →ₗ[ℚ_[p]] W.Print := LinearMap.piMap fun i => (Slit p (W.k i) (W.n i)).subtype

lemma show_inj : Function.Injective W.showPay :=
  fun _ _ e => funext fun i => Subtype.ext (congrFun e i)

lemma good_iff (x) :
    W.Good x ↔ x ∈ W.wide ∧ ∃ y, W.showPay y = W.spot x := by
  refine and_congr_right fun hx => ⟨fun h => ?_,?_⟩
  · have fix (i) : W.spot x i ∈ Slit p (W.k i) (W.n i) := by
      intro g hg
      have e : W.spot (Periods.gal (base p) V g x - x) = 0 := (h g hg).2
      rw [map_sub,sub_eq_zero] at e
      rw [← W.spot_gal hx,e]
    exact ⟨fun i => ⟨_,fix i⟩,rfl⟩
  · rintro ⟨y,e⟩ g hg
    refine ⟨W.wide.sub_mem (W.gal_wide hx g) hx, ?_⟩
    change W.spot _ = 0
    rw [map_sub,sub_eq_zero]
    funext i
    rw [W.spot_gal hx,← e]
    exact (y i).property g hg

lemma cash_exists :
    ∃ f : Periods p V →ₗ[ℚ_[p]] W.Pay,
      ∀ x, W.Good x → W.showPay (f x) = W.spot x := by
  obtain ⟨r,h⟩ := W.showPay.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr W.show_inj)
  refine ⟨r.comp W.spot, fun x hx => ?_⟩
  obtain ⟨y,e⟩ := ((W.good_iff _).mp hx).2
  rw [LinearMap.comp_apply,← e]
  exact congrArg _ (DFunLike.congr_fun h y)

/-- Linear extension of the desired map from the good subspace. -/
def cash := W.cash_exists.choose

lemma cash_spec {x} (hx : W.Good x) : W.showPay (W.cash x) = W.spot x :=
  W.cash_exists.choose_spec x hx

lemma cash_ker {x} (hx : W.Good x) : W.cash x = 0 ↔ x ∈ W.thin := by
  change _ ↔ x ∈ W.wide ∧ W.spot x = 0
  rw [← W.cash_spec hx, ← W.showPay.map_zero,W.show_inj.eq_iff]
  exact (and_iff_right hx.1).symm

lemma good_fix {x} (hx : x ∈ W.wide)
    (h : ∀ g ∈ H' p, Periods.gal (base p) V g x = x) : W.Good x :=
  ⟨hx, fun g hg => by rw [h g hg,sub_self]; exact W.thin.zero_mem⟩

lemma thin_good {x} (hx : x ∈ W.thin) : W.Good x :=
  (W.good_iff _).mpr ⟨hx.1, 0, W.showPay.map_zero.trans (Eq.symm hx.2)⟩

lemma cash_eq {x y} (h : x - y ∈ W.thin) : W.cash x = W.cash y :=
  sub_eq_zero.mp ((W.cash.map_sub _ _).symm.trans ((W.cash_ker (W.thin_good h)).mpr h))

lemma cash_onto (y : W.Pay) : ∃ x, W.Good x ∧ W.cash x = y := by
  choose u hu he using (fun i => shot_onto _ (y i).val)
  obtain ⟨x,rfl⟩ := W.axis.surjective u
  have e : W.showPay y = W.spot x := (funext he).symm
  have hx : W.Good x := (W.good_iff _).mpr ⟨hu,y,e⟩
  exact ⟨x,hx,W.show_inj ((W.cash_spec hx).trans e.symm)⟩

abbrev run := wave p W.k W.n

lemma cash_gamma {x} (hx : W.Good x) :
    W.cash (Periods.gal (base p) V (gamma p) x) = W.run (W.cash x) := by
  have e : W.showPay (W.run (W.cash x)) = W.spot (Periods.gal (base p) V (gamma p) x) := by
    funext i
    rw [W.spot_gal hx.1, ← W.cash_spec hx]
    rfl
  exact W.show_inj ((W.cash_spec ((W.good_iff _).mpr
    ⟨W.gal_wide hx.1 _,_,e⟩)).trans e.symm)

lemma cash_continuous {V' : CRep ℚ_[p] (Gp p)} (c : Coord V')
    (f : Periods p V' →ₗ[BDR p] Periods p V)
    (h : ∀ x ∈ Periods.fil p V' 0, f x ∈ W.wide)
    (good : ∀ x, W.Good (f (c.vD (c.inD x)))) :
    Continuous (fun x => W.cash (f (c.vD (c.inD x)))) := by
  apply continuous_pi; intro i
  apply Topology.IsInducing.continuous_iff Topology.IsInducing.subtypeVal |>.mpr
  refine (shot_continuous (W.n i) c ((W.line i).comp f)
    (fun x hx => h x hx i)).congr ?_
  exact fun x => congrFun (W.cash_spec (good x)).symm i

end Window
end Gap
end BSD.P6.LocalEps

namespace BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter Module
open scoped Topology TensorProduct

namespace Gap

structure Scale (V : CRep ℚ_[p] (Gp p)) (ι : Type) where
  h : IsDR (base p) V
  b : Basis ι ℚ_[p] (DR (base p) V)
  wt : ι → ℤ
  good : DR.Adapted (K := base p) (V := V) b wt

namespace Scale

variable {V : CRep ℚ_[p] (Gp p)} {ι : Type} [Fintype ι]
  (S : Scale V ι)

def vol : Periods p V ≃ₗ[BDR p] (ι → BDR p) := (S.h.comparison S.b).equivFun

lemma vol_inv (x) : S.vol.symm x = ∑ i, x i • (S.b i).val := by
  rw [vol,Basis.equivFun_symm_apply]
  simp_rw [IsAdm.comparison_apply]

lemma vol_gal (g x i) : S.vol (Periods.gal (base p) V g x) i = g • S.vol x i := by
  have e : Periods.gal (base p) V g x = S.vol.symm (g • S.vol x) := by
    nth_rw 1 [← S.vol.symm_apply_apply x]
    rw [vol_inv,vol_inv,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Periods.gal_smul,(S.b j).property.1 g]
    rfl
  rw [e,S.vol.apply_symm_apply]; rfl

lemma vol_fil (x j) :
    x ∈ Periods.fil p V j ↔ ∀ i, S.vol x i ∈ BDR.fil p (j + S.wt i) :=
  S.good.comparison_mem_fil S.h j x

lemma vol_dr (x : DR (base p) V) (i) :
    S.vol x.val i = algebraMap ℚ_[p] _ (S.b.repr x i) :=
  S.h.comparison_repr S.b x i

def shift (p : Nat.Primes) (k : ι → ℤ) :
    (ι → BDR p) ≃ₗ[BDR p] (ι → BDR p) where
  toFun x i := x i / BDR.t p ^ k i
  map_add' _ _ := funext fun _ => add_div ..
  map_smul' a x := funext fun i => mul_div_assoc a (x i) _
  invFun y i := y i * BDR.t p ^ k i
  left_inv _ := funext fun _ => div_mul_cancel₀ _ (zpow_ne_zero _ (BDR.t_ne_zero _))
  right_inv _ := funext fun _ => mul_div_cancel_right₀ _ (zpow_ne_zero _ (BDR.t_ne_zero _))

def window (k : ι → ℤ) (n : ι → ℕ) : Window V ι where
  k := k
  n := n
  axis := S.vol.trans (shift p k)
  gal g x i := by
    change S.vol _ i / BDR.t p ^ k i = _
    rw [vol_gal, BDR.smul_div_t]
    rfl

lemma wide (k n x) : x ∈ (S.window k n).wide ↔
    ∀ i, S.vol x i ∈ BDR.fil p (k i) := Iff.rfl

lemma thin (k n x) : x ∈ (S.window k n).thin ↔
    ∀ i, S.vol x i ∈ BDR.fil p ((n i:ℤ) + k i) :=
  (Window.mem_thin ..).trans (forall_congr' fun _ => BDR.div_t_mem_fil_iff ..)

def twist (n : ℕ) := S.window S.wt (fun _ => n)

lemma twist_wide (n x) : x ∈ (S.twist n).wide ↔ x ∈ Periods.fil p V 0 := by
  simp [twist, wide, S.vol_fil]

lemma twist_thin (n x) : x ∈ (S.twist n).thin ↔ x ∈ Periods.fil p V n := by
  rw [twist, thin, S.vol_fil]

def plus := S.window (fun _ => 1) (fun i => (S.wt i - 1).toNat)

omit [Fintype ι] in
lemma wt_pos (h : DR.fil (base p) V 0 = ⊥) : ∀ i, 0 < S.wt i :=
  (S.good.fil_eq_bot_iff 0).mp h

lemma plus_thin (h : DR.fil (base p) V 0 = ⊥) (x) :
    x ∈ S.plus.thin ↔ x ∈ Periods.fil p V 0 := by
  rw [plus,thin,S.vol_fil]
  refine forall_congr' fun i => ?_
  have := S.wt_pos h i
  rw [show ((S.wt i - 1).toNat : ℤ) + 1 = 0 + S.wt i by omega]

lemma pure_wide (h : Weights (base p) V 1 1) (x) :
    x ∈ S.plus.wide ↔ x ∈ Periods.fil p V 0 := by
  rw [plus,wide,S.vol_fil]
  refine forall_congr' fun i => ?_
  have := (S.good.weights_iff_bounds 1 1).mp h i
  rw [show 0 + S.wt i = 1 by omega]

lemma plus_mem {a} (ha : a ∈ BDR.fil p 1) (x : DR (base p) V) :
    a • x.val ∈ S.plus.wide := by
  rw [plus,wide,map_smul]
  intro i
  rw [Pi.smul_apply, vol_dr, smul_eq_mul, mul_comm, ← Algebra.smul_def]
  exact ((BDR.fil p 1).restrictScalars ℚ_[p]).smul_mem _ ha

lemma plus_map {V' : CRep ℚ_[p] (Gp p)} {ι' : Type} [Fintype ι'] (S' : Scale V' ι')
    (f : Periods p V →ₗ[BDR p] Periods p V')
    (d : DR (base p) V → DR (base p) V')
    (hf : ∀ x, f x.val = (d x).val) {x} (hx : x ∈ S.plus.wide) :
    f x ∈ S'.plus.wide := by
  rw [plus,wide] at hx
  rw [← S.vol.symm_apply_apply x,vol_inv,map_sum]
  refine S'.plus.wide.sum_mem fun i _ => ?_
  rw [map_smul,hf]
  exact S'.plus_mem (hx i) _

lemma exists_coord (c : Coord V) (h : IsDR (base p) V) : Nonempty (Scale V c.ι) := by
  have := c.finiteDimensional
  obtain ⟨b,wt,a⟩ := DR.adapted_exists
    (show finrank (base p) (DR (base p) V) = Fintype.card c.ι from
      h.finrank_D.trans (finrank_eq_card_basis c.b))
  exact ⟨⟨h,b,wt,a⟩⟩

end Scale
end Gap
end BSD.P6.LocalEps

end OAI.NumberTheory.BirchSwinnertonDyer
