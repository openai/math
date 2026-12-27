module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Transitivity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Port
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Screen.Defect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Field
public import Mathlib.LinearAlgebra.FreeModule.PID
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Pay.Debt

/-!
# The index formula for credited columns of a screen over a DVR
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Length

open Matrix Function IsDiscreteValuationRing
open Module (length finrank)

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem dvr_inf : length R R = ⊤ := by
  rw [Module.length_eq_coheight, ENat.eq_top_iff_forall_ge]
  intro n
  rw [← coheight_pow_maximalIdeal R]
  exact Order.coheight_anti bot_le

theorem value_eq (x : R) : addVal R x = length R (R ⧸ Ideal.span {x}) := by
  by_cases hx : x = 0
  · rw [Ideal.span_singleton_eq_bot.mpr hx, hx, addVal_zero,
      Module.length_quotient, ← Module.length_eq_coheight, dvr_inf]
  obtain ⟨p,hp⟩ := exists_irreducible R
  obtain ⟨n,h⟩ := associated_pow_irreducible hx hp
  rw [(addVal_eq_iff_associated ..).mpr h, addVal_pow, addVal_uniformizer hp,
    Ideal.span_singleton_eq_span_singleton.mpr h, ← Ideal.span_singleton_pow,
    ← hp.maximalIdeal_eq, length_quotient_pow_maximalIdeal]
  simp

theorem idx_scalar (x : R) :
    idx (LinearMap.toSpanSingleton R R x) = addVal R x := by
  rw [idx,LinearMap.range_toSpanSingleton,value_eq]

theorem idx_line {M : Type*} [AddCommGroup M] [Module R M] (e : M ≃ₗ[R] R) (x : M) :
    idx (LinearMap.toSpanSingleton R M x) = addVal R (e x) := by
  rw [← idx_scalar, ← idx_post _ e]
  congr 1
  exact LinearMap.ext fun _ => map_smul e _ _

theorem tors_of_length {M : Type*} [AddCommGroup M] [Module R M]
    (h : length R M ≠ ⊤) (x : M) : ∃ r : R, r ≠ 0 ∧ r • x = 0 := by
  by_contra! hn
  let f := LinearMap.toSpanSingleton R M x
  have hf : Injective f :=
    (injective_iff_map_eq_zero _).mpr fun r hr => by_contra fun e => hn r e hr
  exact h (top_unique (dvr_inf.symm.trans_le (Module.length_le_of_injective f hf)))

theorem length_of_tors {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (h : ∀ x : M, ∃ r : R, r ≠ 0 ∧ r • x = 0) : length R M ≠ ⊤ := by
  obtain ⟨n,z,hz⟩ := Module.Finite.exists_fin (R:=R) (M:=M)
  choose r hr h0 using fun i => h (z i)
  let f := LinearMap.piMap fun i => LinearMap.toSpanSingleton R R (r i)
  have hf : idx f ≠ ⊤ := by
    simp only [f,idx_pi,idx_scalar]
    exact ENat.sum_ne_top.mpr fun i _ => mt addVal_eq_top_iff.mp (hr i)
  let g := Fintype.linearCombination R z
  have hg : Surjective g := LinearMap.range_eq_top.mp ((Fintype.range_linearCombination R z).trans hz)
  have k (x) : g (f x) = 0 := by
    unfold g
    rw [Fintype.linearCombination_apply]
    exact Finset.sum_eq_zero fun i _ => show (x i * r i) • z i = 0 by rw [mul_smul,h0,smul_zero]
  have hh := Module.length_le_of_surjective (Cok.lift f g k)
    (fun x => by obtain ⟨y,rfl⟩ := hg x; exact ⟨Cok.mk _ y,rfl⟩)
  exact (hh.trans_lt (lt_top_iff_ne_top.mpr hf)).ne

open LocalEps

theorem value_emultiplicity {p : R} (hp : Prime p) (x : R) :
    addVal R x = emultiplicity p x := by
  by_cases hx : x = 0
  · rw [hx, addVal_zero, _root_.emultiplicity_zero_right]
  rw [value_eq]
  exact (Pay.pays_slice hx).length_eq hp

theorem idx_det {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Free R M]
    (f : M →ₗ[R] M) :
    idx f = addVal R (LinearMap.det f) := by
  obtain ⟨p,hp⟩ := exists_prime R
  rw [value_emultiplicity hp]
  exact Pay.length_coker hp f

end BSD.P6.Length
namespace BSD.P6.Patch

open Matrix Function Length

variable {R : Type} [CommRing R] (T : Submonoid R) {U I J : Type} [Fintype I] [Fintype J]

theorem local_act (D : Matrix I J R) :
    (Port.free T J).map (Port.free T I) (actL R D) =
      actL _ (D.map (algebraMap R (Localization T))) := by
  apply Port.map_eq
  exact fun x => funext ((algebraMap R (Localization T)).map_mulVec D x)

theorem gauge_matrix (D : Matrix I J R) :
    gauge T (Cok (actL R D)) = idx (actL (Localization T) (D.map (algebraMap R (Localization T)))) := by
  rw [← local_act]
  exact Port.cok ..

namespace Screen

variable (S : Screen R U)

theorem gauge_defect :
    gauge T (S.Defect R) =
      Module.length (Localization T) ((S.map (algebraMap R (Localization T))).Defect (Localization T)) :=
  gauge_matrix T S.D

local notation "O" => Localization T
local notation "ι" => algebraMap R (Localization T)

theorem exists_port :
    ∃ a : Port T (S.space R) ((S.map ι).space O),
      ∀ x, (a.inb x).val = ι ∘ x.val := by
  obtain ⟨a,ha⟩ := Port.kernel (Port.free T S.Col) (Port.free T S.Row)
    S.draw_injective S.draw_exact (S.map ι).draw_injective
    (by rw [local_act]; exact (S.map ι).draw_exact)
  refine ⟨a,fun x => ?_⟩
  rw [← draw_read (S.map ι) (a.inb x), ← draw_read S x]
  refine (congrArg (fun v : S.Col → O => act (S.map ι).read v) (ha x).symm).trans ?_
  exact (funext ((ι).map_mulVec S.read _)).symm

/-- Localize by extending the equations. -/
def port : Port T (S.space R) ((S.map ι).space O) :=
  (S.exists_port T).choose

theorem port_inb (x : S.space R) :
    ((S.port T).inb x).val = ι ∘ x.val := (S.exists_port T).choose_spec x

instance [IsNoetherianRing R] (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.Finite R (S.space M) :=
  Module.Finite.of_injective (S.draw M) S.draw_injective

variable [IsDomain R] [IsPrincipalIdealRing R]
open Module (finrank)

theorem loc_finrank [Nontrivial O] :
    finrank R (S.space R) = finrank O ((S.map ι).space O) :=
  let b := Module.Free.chooseBasis R (S.space R)
  (Module.finrank_eq_nat_card_basis b).trans
    (Module.finrank_eq_nat_card_basis
      (b.ofIsLocalizedModule O T (S.port T).inb)).symm

theorem frac_finrank :
    finrank R (S.space R) = (S.map (algebraMap R (FractionRing R))).dim :=
  S.loc_finrank (nonZeroDivisors R)

theorem le_finrank {d : ℕ} (hs : S.Size d) : d ≤ finrank R (S.space R) := by
  rw [frac_finrank]
  exact le_dim _ (hs.map _)

theorem volume_finrank {d : ℕ} (hs : S.Size d) :
    S.volume ≠ ⊥ ↔ finrank R (S.space R) = d := by
  rw [frac_finrank]
  exact S.volume_dim_map (IsFractionRing.injective _ _) hs

variable {S} {z : J → S.space R} {h : R}

theorem credit_li (hc : S.Credit (fun i => (z i).val) h) (hs : S.Size (Fintype.card J)) :
    Injective (Fintype.linearCombination R z) ↔
      finrank R (S.space R) = Fintype.card J ∧ h ≠ 0 := by
  rw [← volume_finrank _ hs, ← hc.linearIndependent_iff hs,
    ← linearIndependent_iff_injective_fintypeLinearCombination]
  exact ((S.space R).subtype.linearIndependent_iff (Submodule.ker_subtype _)).symm

end Screen
end BSD.P6.Patch

namespace BSD.P6.Length
open IsDiscreteValuationRing Function

variable {R : Type} [CommRing R] (T : Submonoid R)

/-- Valuation expressed via lengths. -/
def toll (b : R) := gauge T (R ⧸ Ideal.span {b})

theorem toll_eq [IsDomain (Localization T)] [IsDiscreteValuationRing (Localization T)]
    (b : R) : toll T b = addVal (Localization T) (algebraMap R _ b) := by
  refine ((Port.scal T).quot_single b).trans ?_
  rw [idx,LinearMap.range_toSpanSingleton,value_eq]; rfl

local notation "O" => Localization T
variable [IsDomain (Localization T)] [IsDiscreteValuationRing (Localization T)]

theorem toll_short (hinj : Injective (algebraMap R O)) {x : R} :
    toll T x ≠ ⊤ ↔ x ≠ 0 := by
  rw [Ne, toll_eq, addVal_eq_top_iff, map_eq_zero_iff _ hinj]

theorem toll_mul (x y : R) : toll T (x * y) = toll T x + toll T y := by
  rw [toll_eq, toll_eq, toll_eq, map_mul, addVal_mul]

theorem toll_free {x : R} (hx : x ∈ T) : toll T x = 0 := by
  rw [toll_eq, addVal_eq_zero_iff]
  exact IsLocalization.map_units _ (⟨x,hx⟩ : T)

/-- Two credit/debt pairs with the same excess.
Retains the finiteness information in case of infinite entries. -/
def Converts (p d q e : ℕ∞) : Prop :=
  ∀ x y : ℕ∞, p + x = d + y ↔ q + x = e + y

namespace Converts
variable {p d q e r g : ℕ∞}

theorem symm (h : Converts p d q e) : Converts q e p d :=
  fun x y => (h x y).symm

theorem trans (h : Converts p d q e) (k : Converts q e r g) :
    Converts p d r g :=
  fun x y => (h x y).trans (k x y)

theorem add (h : Converts p d q e) (x y : ℕ∞) :
    Converts (p+x) (d+y) (q+x) (e+y) := by
  intro a b
  simp only [add_assoc]
  exact h _ _

theorem credit (h : Converts p d q e) : p ≠ ⊤ ↔ q ≠ ⊤ := by
  simpa using not_congr (h 0 ⊤)

theorem debt (h : Converts p d q e) : d ≠ ⊤ ↔ e ≠ ⊤ := by
  simpa [eq_comm (a := (⊤ : ℕ∞))] using not_congr (h ⊤ 0)

theorem excess (h : Converts p d q e) (x : ℕ∞) :
    p = d + x ↔ q = e + x := by
  simpa using h 0 x

theorem le (h : Converts p d q e) : d ≤ p ↔ e ≤ q := by
  rw [le_iff_exists_add, le_iff_exists_add]
  exact exists_congr h.excess

theorem bump (p d : ℕ∞) {x : ℕ∞} (hx : x ≠ ⊤) :
    Converts p d (p+x) (d+x) := by
  intro a b
  rw [add_right_comm p x, add_right_comm d x]
  exact (WithTop.add_right_inj hx).symm

theorem via {x y : ℕ∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤)
    (hp : p+x = q+y) (hd : d+x = e+y) : Converts p d q e := by
  refine (bump _ _ hx).trans ?_
  rw [hp, hd]
  exact (bump _ _ hy).symm

end Converts

/-- The balance sheet of a determinant comparison. For an evaluation at
which either the volume coordinate is nonzero, or both the debt is finite
and the proposed columns have nonzero determinant, the excess in the
lengths equals the excess in the valuations. -/
def Bill (p d w v : ℕ∞) : Prop :=
  v ≠ ⊤ ∨ d ≠ ⊤ ∧ w ≠ ⊤ →
    v ≠ ⊤ ∧ p ≤ w ∧ Converts p d w v

theorem Bill.of_eval {p d w v f : ℕ∞} (hv : v = d+f) (hs : f ≤ w)
    (hw : v ≠ ⊤ → w = p+f) : Bill p d w v := by
  intro h
  have vfin : v ≠ ⊤ := h.elim id fun h2 =>
    hv.symm ▸ WithTop.add_ne_top.mpr
      ⟨h2.1, (hs.trans_lt (lt_top_iff_ne_top.mpr h2.2)).ne⟩
  refine ⟨vfin, ?_⟩
  rw [hw vfin, hv]
  rw [hv] at vfin
  exact ⟨le_self_add, Converts.bump p d (WithTop.add_ne_top.mp vfin).2⟩

end BSD.P6.Length

namespace BSD.P6.Patch

open Matrix Function Length IsDiscreteValuationRing
open Fintype (linearCombination)

variable {R : Type} [CommRing R] {L U : Type} [Fintype L] (S : Screen R U)

section overDVR

/-! The index formula after restriction along a DVR map $Z → R$
with $R$ finite free, $R$ an integral domain. We use both
$O → O$ for $O$ the height-one localization, and
$ℤ_p → R$ for the sampled determinant. -/

variable (Z : Type) [CommRing Z] [IsDomain Z] [IsDiscreteValuationRing Z]
  [Algebra Z R] [Module.Finite Z R] [Module.Free Z R]

theorem idx_act [DecidableEq L] (M : Matrix L L R) :
    idx ((actL R M).restrictScalars Z) = addVal Z (Algebra.norm Z M.det) := by
  rw [idx_det, LinearMap.det_restrictScalars]
  rw [show actL R M = M.toLin' from rfl, LinearMap.det_toLin']

theorem idx_turn {I : Type} [Fintype I] (M : Matrix I L R)
    (hs : Fintype.card I = Fintype.card L) :
    idx ((actL R M).restrictScalars Z) = addVal Z (Algebra.norm Z (turn M)) := by
  classical
  rw [← idx_post _ (LinearEquiv.funCongrLeft Z R (turnEquiv hs).symm), turn_def _ hs]
  exact idx_act Z (M.submatrix _ _)

namespace Screen

theorem eval_cost (hs : S.Size (Fintype.card L)) (u : L → U) :
    idx ((S.evaluate (M := R) u).restrictScalars Z) + Module.length Z (S.Defect R) =
      addVal Z (Algebra.norm Z (S.psi u)) := by
  rw [← idx_stack]
  exact idx_turn Z _ hs.square

variable [IsDomain R]

theorem v_norm_short (x : R) : addVal Z (Algebra.norm Z x) ≠ ⊤ ↔ x ≠ 0 := by
  rw [Ne, addVal_eq_top_iff, Algebra.norm_eq_zero_iff]

theorem defect_short (hs : S.Size (Fintype.card L)) (hv : S.volume ≠ ⊥) :
    Module.length Z (S.Defect R) ≠ ⊤ := by
  obtain ⟨u,hu⟩ := (S.volume_ne hs).mp hv
  rw [← v_norm_short Z, ← S.eval_cost Z hs] at hu
  exact (WithTop.add_ne_top.mp hu).2

theorem bill (hs : S.Size (Fintype.card L)) (z : L → S.space R) (u : L → U) :
    Bill (idx ((linearCombination R z).restrictScalars Z)) (Module.length Z (S.Defect R))
      (addVal Z (Algebra.norm Z (wedge (fun i => (z i).val) u)))
      (addVal Z (Algebra.norm Z (S.psi u))) := by
  classical
  rw [wedge_def, ← idx_act, ← evaluate_lc]
  change Bill _ _ (idx (((S.evaluate u).restrictScalars Z).comp
    ((linearCombination R z).restrictScalars Z))) _
  refine Bill.of_eval ((S.eval_cost Z hs u).symm.trans (add_comm ..)) ?_ ?_
  · unfold idx
    rw [Module.length_quotient, Module.length_quotient]
    exact Order.coheight_anti (LinearMap.range_comp_le_range _ _)
  · intro hv
    exact idx_comp _ _ (S.evaluate_injective _ hs ((v_norm_short ..).mp hv))

theorem credit_cost (hs : S.Size (Fintype.card L)) (hv : S.volume ≠ ⊥)
    {z : L → S.space R} {h : R}
    (hc : S.Credit (fun i => (z i).val) h) :
    idx ((linearCombination R z).restrictScalars Z) =
      addVal Z (Algebra.norm Z h) + Module.length Z (S.Defect R) := by
  obtain ⟨u,hu⟩ := (S.volume_ne hs).mp hv
  obtain ⟨_, _, k⟩ := S.bill Z hs z u (.inl ((v_norm_short ..).mpr hu))
  rw [add_comm, k.excess, hc u, map_mul, addVal_mul, add_comm]

end Screen
end overDVR

namespace Screen

variable (T : Submonoid R)
local notation "O" => Localization T
local notation "ι" => algebraMap R (Localization T)

theorem bill_local [IsDomain O] [IsDiscreteValuationRing O]
    (hs : S.Size (Fintype.card L)) (z : L → S.space R) {cols : L → U → R}
    (hz : ∀ i, (z i).val = cols i) (u : L → U) :
    Bill (gauge T ((S.space R) ⧸ Submodule.span R (Set.range z))) (gauge T (S.Defect R))
      (toll T (wedge cols u)) (toll T (S.psi u)) := by
  have b := (S.map ι).bill O (hs.map _) ((S.port T).inb ∘ z) u
  simp_rw [Function.comp_apply, port_inb, hz, wedge_map, psi_map, Algebra.norm_self] at b
  rw [gauge_defect, (S.port T).quot_span, toll_eq, toll_eq]
  exact b

theorem cost_local [IsDomain O] [IsDiscreteValuationRing O]
    (hinj : Injective ι) (hs : S.Size (Fintype.card L))
    (hv : S.volume ≠ ⊥)
    {z : L → S.space R} {h : R}
    (hc : S.Credit (fun i => (z i).val) h) :
    gauge T (S.Defect R) ≠ ⊤ ∧
      gauge T ((S.space R) ⧸ Submodule.span R (Set.range z)) =
        addVal O (ι h) + gauge T (S.Defect R) := by
  have hu : (S.map ι).volume ≠ ⊥ := by
    rw [volume_map, Ne, Ideal.map_eq_bot_iff_of_injective hinj]
    exact hv
  rw [gauge_defect, (S.port T).quot_span]
  have hc' : (S.map ι).Credit
      (fun i => ((S.port T).inb (z i)).val) (ι h) := by
    simp_rw [port_inb]
    exact hc.map ι
  have k := (S.map ι).credit_cost O (z := (S.port T).inb ∘ z) (hs.map _) hu hc'
  rw [Algebra.norm_self] at k
  exact ⟨(S.map ι).defect_short O (hs.map _) hu, k⟩

end Screen
end BSD.P6.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
