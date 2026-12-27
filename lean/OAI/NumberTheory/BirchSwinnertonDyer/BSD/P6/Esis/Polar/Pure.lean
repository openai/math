module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Torrent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Branches

/-!
# Single-tile high symbols

On passing to a higher level, use distribution to express a single series
through a degree-zero combination of series, hence through edge symbols.
This is the analytic input for constructing an admissible class downstairs
with the single-label formula. Also the chart calculation for compatibility
at the two levels.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology Matrix
open scoped ContDiff ComplexConjugate


open Plate

variable {D L k t : ℕ} [NeZero D] [NeZero L]
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {B : Scene X} {C : Scene Y}
  {b : Book D t B} {l : Book L t C} {Ad : Submodule ℚ C.Form}
  {P : Tile D}

omit [NeZero D] in
private lemma kne (e : L = D*k) : k ≠ 0 := fun h =>
  NeZero.ne L (by rw [e,h,mul_zero])

omit [NeZero D] [NeZero L] in
lemma factor_mul (e : L = D*k) :
    factor L t = (k:ℂ)^t * factor D t := by
  rw [e,factor,factor,Nat.cast_mul,mul_pow]
  ring

lemma ruche_thick (e : L = D*k) (d : D ∣ L) (M : Label L)
    (hp : P ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    ruche t (dot (thick e P)) M z = ((k:ℚ)^t) • ruche t (dot P) (redLabel d M) z := by
  rw [ruche,ruche,factor_mul e,ice_thick (by omega) e d M hp hz,Rat.smul_def]
  simp [mul_assoc]

lemma ruche_red (e : L = D*k) (d : D ∣ L) (M : Label L)
    (hp : P ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    ∑ Q with redTile d Q = P, ruche t (dot Q) M z =
      ruche t (dot P) (redLabel d M) z := by
  simp_rw [ruche]
  rw [← Finset.mul_sum,ice_red (by omega) e d M hp hz,factor_mul e]
  have : (k:ℂ) ≠ 0 := by exact_mod_cast kne e
  rw [pow_add]; field_simp

lemma ruche_sum {ι : Type*} {S : Finset ι} {c : ι → Tile L → ℚ} (h : ∀ i ∈ S, c i 0 = 0)
    (M : Label L) {z : ℂ} (hz : 0 < z.im) :
    ruche t (∑ i ∈ S, c i) M z = ∑ i ∈ S, ruche t (c i) M z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ruche_zero t M hz]
  | @insert i S hi ih =>
    simp only [Finset.forall_mem_insert] at h
    have e : (∑ i ∈ S, c i) 0 = 0 := by rw [Finset.sum_apply]; exact Finset.sum_eq_zero h.2
    rw [Finset.sum_insert hi,Finset.sum_insert hi,ruche_add _ h.1 e M hz,ih h.2]

lemma thick_dot_zero (e : L = D*k) (hp : P ≠ 0) : dot (thick e P) 0 = 0 :=
  dot_else fun h => hp (thick_injective e (by rw [map_zero, ← h]))

theorem HasSymbols.pure (hs : HasSymbols l Ad) (e : L = D*k) (hk : 1 < k) (hp : P ≠ 0) :
    ∃ α ∈ Ad, Fits l α (dot (thick e P)) := by
  have d : D ∣ L := ⟨_,e⟩
  have : NeZero k := ⟨kne e⟩
  let S : Finset (Tile L) := {Q | redTile d Q = P}
  have hcard : S.card = k*k := (splits_red e d 1 P).card
  have hS Q (hQ : Q ∈ S) : dot Q 0 = 0 := dot_else ((splits_red e d 1 P).ne hp hQ).symm
  let u := (-(k:ℚ)^2) • dot (thick e P)
  let v := ∑ Q ∈ S, dot Q
  have hu : u 0 = 0 := by unfold u; rw [Pi.smul_apply,thick_dot_zero e hp,smul_zero]
  have hv : v 0 = 0 := by unfold v; rw [Finset.sum_apply]; exact Finset.sum_eq_zero hS
  have h : Leaf (u + v) := by
    refine ⟨by rw [Pi.add_apply,hu,hv,add_zero], ?_⟩
    simp only [u,v,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,Finset.sum_add_distrib,
      ← Finset.smul_sum]
    conv_lhs => rhs; rw [Finset.sum_comm]
    simp [dot,hcard,sq]
  obtain ⟨α,ha,hα⟩ := hs.wick h
  have hn : 1 - (k:ℚ)^(2+t) ≠ 0 :=
    sub_ne_zero.mpr (one_lt_pow₀ (by exact_mod_cast hk) (by omega)).ne
  let q : ℚ := k^t / (1 - (k:ℚ)^(2+t))
  refine ⟨q • α, Ad.smul_mem q ha, thick_dot_zero e hp, fun M x hx => ?_⟩
  rw [map_rat_smul,Pi.smul_apply,hα.chart _ _ hx, ← smul_assoc, ruche_add _ hu hv M hx,
    ruche_sum hS M hx, ruche_smul _ (thick_dot_zero e hp) _ M hx, ruche_thick e d M hp hx,
    ruche_red e d M hp hx]
  have j (z : ℂ) :
      (-(k:ℚ)^2) • ((k:ℚ)^t • z) + z = (1 - (k:ℚ)^(2+t)) • z := by
    rw [pow_add,smul_smul]; module
  rw [j,smul_smul,div_mul_cancel₀ _ hn]

lemma fits_down (e : L = D*k) (d : D ∣ L) {f : Y → X}
    (hf : C.Smooth B.toStage f)
    (hc : ∀ M x, 0 < x.1.im → f (l.ch M x) = b.ch (redLabel d M) x)
    (hp : P ≠ 0) (α : B.Form) :
    Fits l (((k:ℚ)^t) • C.pull B.toStage f α) (dot (thick e P)) ↔ Fits b α (dot P) := by
  have v M x (hx : 0 < x.1.im) :
      l.pull M (C.pull B.toStage f α) x = b.pull (redLabel d M) α x := by
    unfold Book.pull
    rw [(l.smoothAt M hx).pull_pull (hf _)]
    exact Stage.pull_congr _ _ ((near_high hx).mono fun _ h => hc M _ h) _
  constructor
  · intro h
    refine ⟨dot_else hp.symm, fun N x hx => ?_⟩
    obtain ⟨M,rfl⟩ := redLabel_surjective d N
    have j := h.chart M x hx
    rw [map_rat_smul,Pi.smul_apply,v M x hx,ruche_thick e d M hp hx,smul_assoc] at j
    exact smul_right_injective _ (pow_ne_zero _ (by exact_mod_cast kne e)) j
  · intro h
    refine ⟨thick_dot_zero e hp,fun M x hx => ?_⟩
    rw [map_rat_smul, Pi.smul_apply,v M x hx,h.chart _ x hx,ruche_thick e d M hp hx,smul_assoc]


/-! ## Formula under Hecke pullback -/

/-- Diagonal scaling of a flat chart. -/
private def tiltRay (t a c : ℕ) : Plane t →ₗ[ℝ] Plane t where
  toFun x := (a / (c : ℂ) * x.1, c • x.2.1, a • x.2.2)
  map_add' _ _ := by simp [mul_add]
  map_smul' _ _ := Prod.ext (mul_smul_comm ..) (Prod.ext (smul_comm ..) (smul_comm ..))

variable {a c e f : ℕ}

private lemma tiltRay_pos (ha : a ≠ 0) (hc : c ≠ 0)
    {x : Plane t} (hx : 0 < x.1.im) :
    0 < (tiltRay t a c x).1.im := by
  simp [tiltRay]; positivity

private lemma tiltRay_pull (hc : c ≠ 0) (x : Plane t) :
    Blade.pull (tiltRay t a c) (dzw t (tiltRay t a c x).1) =
      ((a : ℂ)/c * (a:ℂ)^t) • dzw t x.1 := by
  let y := (tiltRay t a c x).1
  have hz : (dz t).comp (tiltRay t a c) = ((a : ℂ)/c) • dz t := LinearMap.ext fun _ => rfl
  have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast hc
  have hv (i : Fin t) : (rib (y,1) i).comp (tiltRay t a c) =
      rib ((a:ℂ) • (x.1,1)) i := by
    apply LinearMap.ext; intro w
    simp [y,tiltRay]
    field_simp
  have hm : Blade.pull (tiltRay t a c) (mast t (y,1)) = mast t ((a:ℂ) • (x.1,1)) := by
    simp [mast,Blade.wedge_apply,map_list_prod,List.map_ofFn,Function.comp_def,hv]
  rw [dzw,map_mul,Blade.pull_of,hz,map_smul,hm,mast_smul,
    smul_mul_assoc,mul_smul_comm,smul_smul,dzw]

lemma Splits.ruche {M : Label L} {N : Label D} {A}
    (s : Splits f e M A N P)
    (hL : L = D*k) (ha : k = a*f) (hc : k = c*e)
    (hp : P ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    ∑ Q ∈ A, ruche t (dot Q) M z =
      ruche t (dot P) N (a/(c:ℂ)*z) * ((a:ℂ)/c * (a:ℂ)^t) := by
  have hf : f ≠ 0 := fun h => kne hL (by rw [ha,h,mul_zero])
  have he : e ≠ 0 := fun h => kne hL (by rw [hc,h,mul_zero])
  have hcn : c ≠ 0 := fun h => kne hL (by rw [hc,h,zero_mul])
  have hf' : (f:ℂ) ≠ 0 := by exact_mod_cast hf
  have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast hcn
  have ratio : e / (f:ℂ) = a / (c:ℂ) := by
    rw [div_eq_div_iff hf' hc',mul_comm]
    exact_mod_cast hc.symm.trans ha
  have : NeZero f := ⟨hf⟩
  have : NeZero e := ⟨he⟩
  simp only [Polar.ruche]
  rw [← Finset.mul_sum,s.ice (by omega) hp hz,ratio,factor_mul hL,pow_add,
    ← ratio,ha,Nat.cast_mul,mul_pow]
  field_simp

/-- Hecke pullback calculation in one adapted chart. -/
theorem split_pull (hL : L = D*k) (ha : k = a*f) (hc : k = c*e)
    {g : Y → X} (hg : C.Smooth B.toStage g)
    {M : Label L} {N : Label D}
    (h : ∀ x, 0 < x.1.im →
      g (l.ch M x) = b.ch N (a/(c:ℂ)*x.1, c • x.2.1, a • x.2.2))
    {A} (s : Splits f e M A N P)
    {α : B.Form} {u : Tile L → C.Form}
    (hα : Fits b α (dot P)) (hu : ∀ Q ∈ A, Fits l (u Q) (dot Q))
    {x : Plane t} (hx : 0 < x.1.im) :
    (∑ Q ∈ A, u Q) (l.ch M x) = C.pull B.toStage g α (l.ch M x) := by
  have hp : P ≠ 0 := fun eq => by simpa [eq] using hα.zero
  have ha' : a ≠ 0 := fun eq => kne hL (by rw [ha,eq,zero_mul])
  have hc' : c ≠ 0 := fun eq => kne hL (by rw [hc,eq,zero_mul])
  have hy := tiltRay_pos ha' hc' hx
  have sm : (flat t).Smooth (flat t) (tiltRay t a c) :=
    Stage.smooth_room_iff.mpr (tiltRay t a c).toContinuousLinearMap.contDiff
  apply (l.pull_eq_iff M hx).mp
  have eq : l.pull M (C.pull B.toStage g α) x =
      (flat t).pull (flat t) (tiltRay t a c) (b.pull N α) x := by
    unfold Book.pull
    rw [(l.smoothAt M hx).pull_pull (hg _),(sm x).pull_pull (b.smoothAt N hy)]
    exact Stage.pull_congr _ _ ((near_high hx).mono fun _ hv => h _ hv) _
  have hD : (flat t).D (flat t) (tiltRay t a c) x = tiltRay t a c := by
    rw [Stage.D_room]
    exact congrArg ContinuousLinearMap.toLinearMap (tiltRay t a c).toContinuousLinearMap.hasFDerivAt.fderiv
  have htilt :
      ruche t (dot P) N (tiltRay t a c x).1 •
          Blade.pull (tiltRay t a c) (dzw t (tiltRay t a c x).1) =
        ∑ Q ∈ A, ruche t (dot Q) M x.1 • dzw t x.1 := by
    rw [tiltRay_pull hc' x, smul_smul, show (tiltRay t a c x).1 = a/(c:ℂ)*x.1 from rfl,
      ← Finset.sum_smul, s.ruche hL ha hc hp hx]
  rw [eq, Stage.pull_apply _ (flat t), hα.chart _ _ hy, hD, map_smul]
  refine Eq.trans ?_ htilt.symm
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun Q hQ => (hu Q hQ).chart M x hx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
