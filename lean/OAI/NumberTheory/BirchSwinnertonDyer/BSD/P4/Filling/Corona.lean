module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Crimson
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Filling.Halo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.PeriodRules
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PeriodRuleImpl


namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P4.Filling

open Common Hodge Disk
open scoped _root_.Matrix

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Interior leg indices. -/
abbrev CoronaLegs (q : ℕ) := Set.Ico (1 : ℤ) (q+1)

variable {D : Type} [CommRing D]

/-- The disk input. -/
structure Corona (p : Nat.Primes) (q : ℕ) (f : AInf p →+* D)
    (leg : CoronaLegs q → D →+* BDRPlus p) : Prop where
  sep : ∀ a, (∀ n : ℕ, f (AInf.z p)^n ∣ a) → a = 0
  reserve : ∃ S, Reserve p (AInf.z p) (p.val^(q+1)-1) f S
  thick_z : Thick p (AInf.z p) f
  reg_z : IsRegular (f (AInf.z p))
  thick (i : CoronaLegs q) : Thick p (AInf.xi p i) f
  reg (i : CoronaLegs q) : IsRegular (f (AInf.xi p i))
  eval (i : CoronaLegs q) : (leg i).comp f = legPlus p i

variable {q : ℕ} {f : AInf p →+* D} {leg : CoronaLegs q → D →+* BDRPlus p}
variable {X : LocalRep p ι}

/-- Disk period column. -/
structure Corona.Shines (f : AInf p →+* D) (leg : CoronaLegs q → D →+* BDRPlus p)
    (X : LocalRep p ι) (d : X.DC) (v : ι → D) : Prop where
  nil {R : Type} [CommRing R] (g : D →+* R)
    (hz : IsNilpotent (g (f (AInf.z p)))) :
    g ∘ v = X.period (q+1) (X.frame (q+1)) (g.comp f) d
  leg_eq (i : CoronaLegs q) : leg i ∘ v =
    X.jet i (X.frame (q+1)) (Cris.toDR (base p) _ d)

namespace Corona
section Halo

variable (τ : ℕ)

def evalJet (leg : CoronaLegs q → D →+* BDRPlus p) (i : CoronaLegs q) : D →+* Jet p τ :=
  (algebraMap (BDRPlus p) (Jet p τ)).comp (leg i)

variable (c : Corona p q f leg)
include c

lemma evalJet_comp (i : CoronaLegs q) :
    (evalJet τ leg i).comp f = (algebraMap (BDRPlus p) (Jet p τ)).comp (legPlus p i) := by
  rw [evalJet, RingHom.comp_assoc, c.eval]

lemma leg_f (i : CoronaLegs q) (a : AInf p) :
    leg i (f a) = legPlus p i a :=
  RingHom.congr_fun (c.eval i) a

lemma thick_leg (i : CoronaLegs q) : Thick p (f (AInf.xi p i)) (leg i) :=
  (c.thick i).of_comp (by rw [c.eval]; exact thick_legPlus ..)

lemma xi_zero (i : CoronaLegs q) :
    evalJet τ leg i (f (AInf.xi p i ^ τ)) = 0 := by
  rw [evalJet, RingHom.comp_apply, c.leg_f, Jet.eq_zero, map_pow]
  exact pow_dvd_pow_of_dvd (legPlus_xi_assoc p i).symm.dvd _

lemma evalJet_surj (i : CoronaLegs q) : Function.Surjective (evalJet τ leg i) := by
  intro y
  obtain ⟨b, hb⟩ := Jet.surjective p τ y
  have r : IsRegular (leg i (f (AInf.xi p i))) := by
    rw [c.leg_f]
    exact legPlus_xi_regular ..
  obtain ⟨a, ha⟩ := ((c.thick_leg i).pow τ r).surj_mod c.thick_z.unit b
  rw [← map_pow] at ha
  have h := map_dvd (algebraMap (BDRPlus p) (Jet p τ)) ha
  change evalJet τ leg i (f (AInf.xi p i ^ τ)) ∣ _ at h
  rw [c.xi_zero, map_sub, zero_dvd_iff, sub_eq_zero] at h
  exact ⟨a, h.symm.trans hb⟩

lemma xi_unit (i j : CoronaLegs q) (h : i ≠ j) :
    IsUnit (evalJet τ leg i (f (AInf.xi p j ^ τ))) := by
  rw [evalJet, RingHom.comp_apply, c.leg_f, map_pow]
  exact ((legPlus_xi_unit p (fun e => h (Subtype.ext e))).pow _).map _

lemma interpolate : ∀ u : CoronaLegs q → Jet p τ, ∃ a : D, ∀ i, evalJet τ leg i a = u i := by
  suffices ∀ t : Finset (CoronaLegs q), ∀ u : CoronaLegs q → Jet p τ, ∃ a : D,
      ∀ i ∈ t, evalJet τ leg i a = u i by
    simpa using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun _ => ⟨0, by simp⟩
  | @insert i t hi ih =>
    intro u
    obtain ⟨a, ha⟩ := c.evalJet_surj τ i (u i)
    let z := f (AInf.xi p i ^ τ)
    have d (j) : (evalJet τ leg j z) ∣ u j - evalJet τ leg j a := by
      by_cases h : j = i
      · rw [h, ha, sub_self]
        exact dvd_zero _
      · exact (c.xi_unit τ _ _ h).dvd
    choose w hw using d
    obtain ⟨b, hb⟩ := ih w
    refine ⟨a + z * b, fun j hj => ?_⟩
    rw [map_add, map_mul]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [ha, c.xi_zero, zero_mul, add_zero]
    · rw [hb j hj, ← hw, add_sub_cancel]

lemma xi_dvd (i : CoronaLegs q) {a : D} (ha : evalJet τ leg i a = 0) :
    f (AInf.xi p i ^ τ) ∣ a := by
  have r : IsRegular (leg i (f (AInf.xi p i))) := by
    rw [c.leg_f]
    exact legPlus_xi_regular ..
  rw [map_pow, ← ((c.thick_leg i).pow τ r).dvd_iff, map_pow, c.leg_f]
  exact (pow_dvd_pow_of_dvd (legPlus_xi_assoc p i).dvd _).trans ((Jet.eq_zero _ _).mp ha)

/-- Vanishing on all interior thickened legs implies divisibility by
the entire product. -/
lemma kernel (a : D) (ha : ∀ i, evalJet τ leg i a = 0) :
    f (AInf.xiProd p 1 (q+1) ^ τ) ∣ a := by
  suffices ∀ t : Finset ℤ, (∀ i ∈ t, i ∈ CoronaLegs q) →
      ∀ a : D, (∀ i : CoronaLegs q, (i : ℤ) ∈ t → evalJet τ leg i a = 0) →
      f ((∏ i ∈ t, AInf.xi p i) ^ τ) ∣ a from
    this _ (fun _ hi => Finset.mem_Ico.mp hi) a (fun i _ => ha i)
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    intro ht b hb
    rw [Finset.prod_insert hi, mul_pow, map_mul]
    have hm := Finset.mem_insert_self i t
    let k : CoronaLegs q := ⟨i, ht i hm⟩
    obtain ⟨d, rfl⟩ := c.xi_dvd τ k (hb _ hm)
    refine mul_dvd_mul_left _ (ih (fun j hj => ht j (Finset.mem_insert_of_mem hj))
      d (fun j hj => ?_))
    have n : j ≠ k := fun e => hi (by subst j; exact hj)
    have u := hb j (Finset.mem_insert_of_mem hj)
    rwa [map_mul, (c.xi_unit τ _ _ n).mul_right_eq_zero] at u

lemma thick_X : Thick p (AInf.xiProd p 1 (q+1) ^ τ) f := by
  suffices ∀ t : Finset ℤ, (∀ i ∈ t, i ∈ CoronaLegs q) →
      Thick p ((∏ i ∈ t, AInf.xi p i) ^ τ) f from
    this _ (fun _ hi => Finset.mem_Ico.mp hi)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.prod_empty, one_pow]
    simpa using c.thick_z.pow 0 c.reg_z
  | @insert i t hi ih =>
    intro ht
    rw [Finset.prod_insert hi, mul_pow]
    have hi := ht i (Finset.mem_insert_self ..)
    exact ((c.thick ⟨i, hi⟩).pow τ (c.reg _)).mul
      (ih (fun j hj => ht j (Finset.mem_insert_of_mem hj)))
      (by rw [map_pow]; exact (c.reg _).pow _)

lemma halo : Halo p (AInf.z p) (p.val^(q+1)-1) (AInf.xiProd p 1 (q+1) ^ τ) f
    (evalJet τ leg) where
  pos := Nat.sub_pos_of_lt (one_lt_pow₀ p.2.one_lt (by simp))
  reserve := c.reserve
  thick := c.thick_X τ
  thick_z h := c.thick_z.pow h c.reg_z
  kernel := c.kernel τ
  unit i := by
    rw [evalJet, RingHom.comp_apply, c.leg_f]
    exact (legPlus_z_unit p i).map _
  null i := by
    have h := map_dvd (evalJet τ leg i) (map_dvd f
      (pow_dvd_pow_of_dvd (AInf.xi_dvd_xiProd p i.2.1 i.2.2) τ))
    rwa [c.xi_zero, zero_dvd_iff] at h
  interpolate := c.interpolate τ

end Halo

variable {τ : ℕ}
variable {s : Springlet X}
variable (x : X.DRWeights 0 τ) (w : s.E.DRWeights 0 τ)

section Nil

variable {R : Type} [CommRing R] {g : AInf p →+* R}
variable {d : s.E.DC} (proj : Cris.map (base p) s.proj.Vhom d = MatRep.trivCris p)
variable (hp : IsUnit (p : R)) (hz : IsNilpotent (g (AInf.z p)))
include w proj hp hz

lemma nil_proj (j : ℤ) :
    (s.tint j).map g *ᵥ s.E.period j (s.E.frame j) g d = vmap g (fun _ => 1) := by
  have triv := MatRep.IsFrame.triv p Unit j
  have e := s.proj.period (w.isDR.isFrame j) triv (F := s.tint j) (w := 1)
    (by rw [map_one, one_smul]; exact s.focus_tint w j) hp hz d
  rw [e, map_one, one_smul, proj]
  apply triv.period_pure hp hz (x := fun _ => 1)
  · rw [MatRep.val_trivCris]
    exact congrArg (Periods.pure p _) (funext fun _ => (map_one _).symm)
  · rw [MIso.inv_one, Matrix.one_mulVec]
    funext i
    simp

end Nil

omit [DecidableEq ι] in
lemma vmap_through {κ : Type} {R : Type} [CommRing R]
    (g : D →+* R) (M : Matrix κ ι (AInf p)) (v : ι → D) :
    vmap g (M.map f *ᵥ v) = M.map (g.comp f) *ᵥ vmap g v :=
  vmap_mulVec ..

include w in
lemma projection (c : Corona p q f leg) {d : s.E.DC}
    (proj : Cris.map (base p) s.proj.Vhom d = MatRep.trivCris p)
    {v} (r : Shines f leg s.E d v) :
    (s.tint (q+1)).map f *ᵥ v = vmap f (fun _ => 1) := by
  funext i
  rw [← sub_eq_zero]
  apply c.sep
  intro n
  let g := Ideal.Quotient.mk (Ideal.span {f (AInf.z p)^n})
  have hz : IsNilpotent (g (f (AInf.z p))) :=
    ⟨n, by
      rw [← map_pow g]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)⟩
  have hp := c.thick_z.unit.map g
  rw [map_natCast] at hp
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  change vmap g (_ *ᵥ v) i = vmap g (vmap f _) i
  have rv : vmap g v = _ := r.nil g hz
  rw [vmap_through, vmap_comp, rv, nil_proj w proj hp hz]

include x w in
/-- The analytic column is completely determined by its framed
kernel coordinate, since the projection is 1. -/
lemma rebuild (c : Corona p q f leg) {d : s.E.DC}
    (proj : Cris.map (base p) s.proj.Vhom d = MatRep.trivCris p)
    {v} (r : Shines f leg s.E d v) :
    (s.screen (q+1)).map f *ᵥ ((s.left (q+1)).map f *ᵥ v) +
      vmap f (s.iris (q+1)) = v := by
  rw [← s.right_one, vmap_mulVec, ← projection w c proj r,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec]
  exact (congrArg (· *ᵥ v) ((s.split x w _).map f).id).trans (Matrix.one_mulVec _)

include x w in
lemma hit (c : Corona p q f leg)
    {d : s.E.DC} (phi : Cris.phi (base p) _ d = d)
    (proj : Cris.map (base p) s.proj.Vhom d = MatRep.trivCris p)
    {v} (r : Shines f leg s.E d v)
    (N P : ℕ) (y : ι → AInf p)
    (h : Halo.Hit p (AInf.z p) f ((s.left (q+1)).map f *ᵥ v) N P y) :
    s.Hit (q+1) N P y := by
  refine ⟨p.val^P • d, by rw [map_nsmul, phi],
    w.isDR.isFrame _, fun g hp hz => ?_⟩
  obtain ⟨g, rfl⟩ := c.thick_z.exists_extend c.reg_z g hp ⟨N, hz⟩
  rw [RingHom.comp_apply] at hz
  obtain ⟨t, e⟩ := h
  have hv : vmap f (s.loan (q+1) P y) =
      p.val^P • v + (f (AInf.z p))^N • ((s.screen (q+1)).map f *ᵥ t) := by
    rw [Springlet.loan, map_add, map_nsmul, vmap_mulVec, e, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, add_right_comm,
      ← smul_add, rebuild x w c proj r]
  have rv : vmap g v = _ := r.nil g ⟨N, hz⟩
  change vmap g (vmap f _) = _
  rw [hv, map_add, map_nsmul, vmap_smul, map_pow, hz, zero_smul, add_zero, rv,
    map_nsmul]

include x w in
/-- Lift low on each leg by the Fil⁰ property and compatibility
of retraction with transition. -/
lemma lift_BDR {u : DR (base p) s.E.V} {b : DR (base p) X.V}
    (hf : u - DR.map (base p) s.inj.Vhom b ∈ DR.fil _ _ 0)
    {i j : ℤ} (lo : 1 ≤ j) (hi : i < j) :
    ∃ y, (X.tau 1 j).map (legPlus p i) *ᵥ y -
        (s.left j).map (legPlus p i) *ᵥ s.E.jet i (s.E.frame j) u =
      -X.jet i (X.frame j) b := by
  let u' := u - DR.map (base p) s.inj.Vhom b
  have eqn := (x.isDR.isFrame j).jet_map hi s.inj (s.focus_screen x w j).map b
  refine ⟨(s.left 1).map (legPlus p i) *ᵥ s.E.jet i (s.E.frame 1) u', ?_⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, s.tau_left x w lo, Matrix.map_mul,
    ← Matrix.mulVec_mulVec,
    (w.isDR.isFrame 1).jet_transition_fil (w.map_tau lo) hf,
    map_sub, ← eqn, Matrix.mulVec_sub, sub_sub_cancel_left,
    Matrix.mulVec_mulVec, ← Matrix.map_mul, s.left_screen x w,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

include x w in
lemma lift (c : Corona p q f leg)
    {d : s.E.DC} {b : DR (base p) X.V}
    (hf : Cris.toDR (base p) _ d - DR.map (base p) s.inj.Vhom b ∈ DR.fil _ _ 0)
    {v} (r : Shines f leg s.E d v)
    (i : CoronaLegs q) :
    ∃ y, (X.tau 1 (q+1)).map ((evalJet τ leg i).comp f) *ᵥ y -
        vmap (evalJet τ leg i) ((s.left (q+1)).map f *ᵥ v) =
      vmap (algebraMap (BDRPlus p) (Jet p τ)) (-X.jet i (X.frame (q+1)) b) := by
  obtain ⟨y, e⟩ := lift_BDR x w hf (by omega) i.2.2
  refine ⟨vmap (algebraMap (BDRPlus p) (Jet p τ)) y, ?_⟩
  have ev : vmap (leg i) v = _ := r.leg_eq i
  rw [← e, evalJet, RingHom.comp_assoc, c.eval,
    ← vmap_comp, vmap_through, c.eval, ev, map_sub, vmap_through, vmap_through]

lemma crimson (c : Corona p q f leg)
    {b : DR (base p) X.V} (P : ℕ) (x : ι → AInf p)
    (h : Halo.Jet p f (evalJet τ leg)
      (fun i => vmap (algebraMap (BDRPlus p) (Jet p τ)) (-X.jet i (X.frame (q+1)) b)) P x) :
    X.Crimson τ q b P x := by
  intro i lo hi
  have e := h ⟨i, lo, hi⟩
  rw [c.evalJet_comp, ← map_nsmul, smul_neg] at e
  rw [map_neg, map_nsmul]
  exact e

include x in
lemma back (v : ι → D) :
    ∃ y, (X.tau 1 (q+1)).map f *ᵥ y = f (AInf.xiProd p 1 (q+1) ^ τ) • v := by
  refine ⟨(X.tauBack τ 1 (q+1)).map f *ᵥ v, ?_⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, x.tau_mul_tauBack (a := τ) (by omega),
    Matrix.map_smulₛₗ _ f _ (fun _ => map_mul f _ _),
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.smul_mulVec, Matrix.one_mulVec]

include x w in
theorem traces (c : Corona p q f leg)
    (disk : ∀ d : s.E.DC, Cris.phi (base p) _ d = d → ∃ v, Shines f leg s.E d v)
    {b : DR (base p) X.V} (b_ray : s.Rays b) : s.Traces τ q b := by
  obtain ⟨d, phi, proj, hf⟩ := b_ray
  obtain ⟨v, r⟩ := disk d phi
  have tr := (c.halo τ).trace (X.tau 1 (q+1)) ((s.left (q+1)).map f *ᵥ v)
    (fun i => vmap (algebraMap (BDRPlus p) (Jet p τ)) (-X.jet i (X.frame (q+1)) b))
    (lift x w c hf r) (back x)
  exact tr.mono (hit x w c phi proj r) (crimson c)

end Corona

/-- It suffices to have generation by constants modulo T. -/
lemma reserve_of_dense {A R : Type} [CommRing A] [CommRing R]
    (z : A) (k : ℕ) (g : A →+* R) (i : R →+* D) (T : R)
    (clear : ∀ x : D, ∃ n : ℕ, (p : D)^n * x ∈ i.range)
    (hT : (p : R) * T = g z ^ k)
    (genT : ∀ y : R, ∃ a : A, T ∣ y - g a) :
    Reserve p z k (i.comp g) i.range := by
  have eT : (p : D) * i T = (i.comp g) z ^ k := by
    rw [← map_natCast i, ← map_mul, hT, map_pow, RingHom.comp_apply]
  refine ⟨clear, ?_⟩
  rintro ⟨_, y, rfl⟩
  obtain ⟨a, b, h⟩ := genT y
  refine ⟨a, ⟨i b, b, rfl⟩, ?_⟩
  change _ • i y = _ • i (g a) + _ * i b
  rw [sub_eq_iff_eq_add'.mp h, map_add, smul_add, map_mul,
    nsmul_eq_mul _ (i T * _), ← mul_assoc, eT]

end BSD.P4.Filling

end

noncomputable section
namespace BSD.P4.Filling

open Common Hodge Disk

variable (p : Nat.Primes) (q : ℕ)

/-! ## Instantiation from unary periods -/

def diskCut : Cut p where
  a := ((p.val^(q+1)-1 : ℕ) : ℚ≥0)
  j := q+1
  lower := by
    rw [add_sub_cancel_right, zpow_natCast, ← Nat.cast_pow, Nat.cast_le]
    exact Nat.le_sub_one_of_lt (pow_lt_pow_right₀ p.2.one_lt (Nat.lt_succ_self _))
  upper := by
    rw [← Nat.cast_succ, zpow_natCast, ← Nat.cast_pow, Nat.cast_lt]
    exact Nat.sub_lt (pow_pos p.2.pos _) Nat.zero_lt_one

local notation "c" => diskCut p q
local notation "k" => p.val^(q+1)-1

lemma rad_eq : (c).rad = AInf.z p ^ (k) := by
  change AInf.zPow p ((k : ℕ) : ℚ≥0) = AInf.zPow p 1 ^ _
  rw [← AInf.zPow_mul_natCast, one_mul]

def crownLegs (i : CoronaLegs q) : (c).D →+* BDRPlus p :=
  (c).leg i.2.2

lemma coronation : Corona p q (c).of (crownLegs p q) where
  sep := (c).sep_z
  thick_z := (c).visible_z.thick
  reg_z := (c).visible_z.reg
  thick i := ((c).visible_xi i.2.2).thick
  reg i := ((c).visible_xi i.2.2).reg
  eval i := RingHom.ext ((c).leg_of i.2.2)
  reserve := by
    refine ⟨_, reserve_of_dense (AInf.z p) (k) (Ball.of p (c).rad)
      (Disc.inc ..) (Ball.T p (c).rad) ?_ ?_ ?_⟩
    · intro x
      obtain ⟨n, a, e⟩ := InvertP.clear p x
      exact ⟨n, a, e.symm⟩
    · rw [Ball.rel, ← map_pow, ← rad_eq]
    · exact Ball.surj p (c).rad (c).pair

variable {p} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {τ : ℕ}
variable {X : LocalRep p ι}

lemma radiant (w : X.DRWeights 0 τ) (d : X.DC) (fix : Cris.phi (base p) _ d = d) :
    ∃ v, Corona.Shines (c).of (crownLegs p q) X d v := by
  have h := w.isDR.isFrame (q+1)
  refine ⟨X.series (c) _ d, (fun g hz => h.eval_series le_rfl g hz d), fun i => ?_⟩
  rw [crownLegs, h.leg_series le_rfl i.2.2, MatRep.specialize_fixed fix]

/-- Weighted scalar traces matching the pole frame jets and
recovering the crystalline period to arbitrary horizons. -/
public theorem traces {s : Springlet X}
    (x : X.DRWeights 0 τ) (w : s.E.DRWeights 0 τ)
    {b : DR (base p) X.V} (hb : s.Rays b) :
    s.Traces τ q b :=
  Corona.traces x w (coronation p q) (radiant q w) hb

end BSD.P4.Filling

end
end OAI.NumberTheory.BirchSwinnertonDyer
