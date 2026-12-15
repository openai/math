module

public import OAI.NumberTheory.Beal.Cone.Costs
public import OAI.NumberTheory.Beal.Bose.Gauss
import OAI.NumberTheory.Beal.Bose.SeedTest
import OAI.NumberTheory.Beal.Gauss.Calm
import OAI.NumberTheory.Beal.Gauss.LocalModel
import OAI.NumberTheory.Beal.Gauss.Scale

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter Gauss
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Topology

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]

variable (A) in
def trial (I : Sector) (b h : ℝ) : Trial A Unit (Seed b) where
  env := Env.atom I (Seed b)
  tap := View.copy 0 id
  S := Unit
  idx _ := Fin (Nat.card (Seed b))
  site _ := up h
  coeff _ k x := (MvPolynomial.X () * MvPolynomial.C (Seed.value A x)) ^ k.val
  sep _ _ hx := hx 0 rfl
  unit _ := ⟨⟨0, Nat.card_pos⟩, fun _ => pow_zero _⟩
  integral _ _ x := pow_mem (mul_mem (intPoly_X ()) (intPoly_C (Seed.value_integral A x))) _

theorem trial_scale (I : Sector) (b h g : ℝ) :
    (trial A I b h).scale g = trial A I b (g*h) := by
  unfold trial Trial.scale
  simp [up_mul, View.map_copy]

variable [Costs] {s : ℝ}

theorem trial_bounds (L : LocalModel B p) {P : PriceAt B} (e : L.toPriceAt = P)
    {a : Arena A B} (ha : a.Generic P) (I : Sector) (b h : ℝ) (hs : 0 < s) :
    L.pot I h s - Seed.loss p h b s ≤
      (trial A I b h).price a P (fun _ => s) ∧
    (trial A I b h).price a P (fun _ => s) ≤ L.pot I h s := by
  subst P
  let T := trial A I b h
  let w (_ : Unit) := s
  let u := a.x w ()
  let c (x : Seed b) := a.emb (Seed.value A x)
  have hu : L.av u = Real.exp (-s) := ha.av_x _ _
  have hc (x) : c x ∈ L.O :=
    L.mem_O_of_isIntegral ((Seed.value_integral A x).map a.emb.toIntAlgHom)
  have leg : T.leg a L.toPriceAt w () = Leg.power L.lab (fun x => u * c x) := by
    refine (T.gen_leg ..).unique ?_
    have ev : (fun k x => a.eval w (T.coeff () k x)) =
        (fun k : Fin (Nat.card (Seed b)) => (fun x => u * c x) ^ k.val) := by
      funext k x
      simp [T, trial, u, c]
    rw [ev]
    refine Leg.gen_power_card (fun x => ?_)
    change L.av (u * c x) ≤ 1
    rw [map_mul, hu]
    exact (mul_le_of_le_one_left (L.av.nonneg _) (Real.exp_le_one_iff.mpr (by linarith))).trans (L.av_le_one (hc x))
  have body : T.body a L.toPriceAt w = Body.tap L.lab 0 id +
      (Leg.power L.lab (fun x => u * c x)).atSite (up h) := by
    unfold Trial.body
    let : Unique T.S := (inferInstance : Unique Unit)
    rw [Fintype.sum_unique]
    erw [leg]
    rfl
  have eq : (request L I (seedLabel L a.emb b) h s).cost =
      Asymptotic.const (U B) (T.price a L.toPriceAt w) := by
    rw [Trial.price, body, ← Asymptotic.mk_const]
    exact ((queryLaws L).realizes_read_ask (x := fun _ => c)
      (etype.and (eventually_all.mpr fun x => L.eventually_mem_S (hc x))) hu hs.le).cost
  constructor
  · have hq := ask_seed L I a.emb h b hs
    rw [eq, ← map_add, ← zero_add (up h), cap_ask_eq L I 0 h hs, Asymptotic.const_le] at hq
    exact sub_le_iff_le_add.mpr hq
  · have hq := cost_request_le L I (seedLabel L a.emb b) h hs
    rw [eq, Asymptotic.const_le] at hq
    exact hq

theorem trial_limit (L : LocalModel B p) {P : PriceAt B} (e : L.toPriceAt = P)
    {a : Arena A B} (ha : a.Generic P) (I : Sector) (h : ℝ) (hs : 0 < s) :
    Tendsto (fun b => (trial A I b h).price a P (fun _ => s)) atTop (𝓝 (L.pot I h s)) := by
  have lo : Tendsto (fun b => L.pot I h s - Seed.loss p h b s) atTop (𝓝 (L.pot I h s - 0)) := by
    refine tendsto_const_nhds.sub (tends_seed_loss p h tendsto_id hs ?_)
    filter_upwards [eventually_ge_atTop 1] with b hb
    exact le_mul_of_one_le_left hs.le hb
  rw [sub_zero] at lo
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo tendsto_const_nhds
    (fun b => (trial_bounds L e ha I b h hs).1) (fun b => (trial_bounds L e ha I b h hs).2)

theorem scale_eq {p'} (L : LocalModel B p) (L' : LocalModel B p') {g} (hg : 0 < g)
    (e : L'.toPriceAt = L.toPriceAt.scale hg) : L.μ = L'.μ := by
  funext I
  rw [μ_def, μ_def]
  congr 1
  funext h
  obtain ⟨emb⟩ := L.hasQbar
  let a : Arena (AlgebraicClosure ℚ) B := ⟨emb, fun r _ => L.lab.scl r⟩
  have ha : a.Generic L.toPriceAt := fun r _ => L.lab.av_scl r
  have hlim := (trial_limit L rfl ha I (g*h) (mul_pos hg one_pos)).const_mul g⁻¹
  rw [pot_scale L I h one_pos hg, inv_mul_cancel_left₀ hg.ne'] at hlim
  have hlim' := trial_limit L' e (ha.scale hg) I h one_pos
  simp_rw [Trial.price_scale, trial_scale] at hlim'
  exact tendsto_nhds_unique hlim hlim'

variable {K : Type} [Field K] [NumberField K] {i : K →+* A} {S : System i}
    (Q : Zoom S) (v : FinPlace K)

def colder (j : Q.I) : LocalModel S.B v.resPrime := (Q.coldLab v).lab j

/-- Potential for the limit of the zoom's cold laboratories. -/
def limitPot (I : Sector) (h s : ℝ) : ℝ :=
  limUnder Q.U (fun j => (colder Q v j).pot I h s)

theorem tends_limitPot (I : Sector) (h : ℝ) (hs : 0 < s) :
    Tendsto (fun j => (colder Q v j).pot I h s) Q.U (𝓝 (limitPot Q v I h s)) := by
  apply tendsto_nhds_limUnder
  exact ((isCompact_Icc (a := 0) (b := boseCost h s)).ultrafilter_le_nhds'
    (Q.U.map fun j => (colder Q v j).pot I h s)
    (show ∀ᶠ j in Q.U.toFilter, (colder Q v j).pot I h s ∈ Set.Icc 0 (boseCost h s) from .of_forall fun j =>
      ⟨pot_nonneg (colder Q v j) I h hs, pot_le _ _ _ hs⟩)).imp fun _ => And.right

theorem angular_limitPot (h : ℝ) (hs : 0 < s) :
    Angular (fun I => limitPot Q v I h s) := by
  intro I J R he
  apply tendsto_nhds_unique (tends_limitPot Q v I h hs)
  exact ((tends_limitPot Q v J h hs).add (tends_limitPot Q v R h hs)).congr
    fun j => (angular_pot (colder Q v j) h hs he).symm

variable (hv : S.Valid) {v' : FinPlace K} {t : ℝ} (ht : 0 < t)
    (z : S.Ω v' t) (L : LocalModel S.B p) (e : L.toPriceAt = S.lab z)
include hv ht z e

/-- Every potential in this Gauss system is under this limiting potential:
use domination for trials and the cold-emulation property. -/
theorem le_limitPot (I : Sector) (h : ℝ) (hs : 0 < s) :
    L.pot I h s ≤ limitPot Q v I h s := by
  let T (n : ℕ) := trial A I n h
  let w (_ : Unit) := s
  have lhs := (trial_limit L e (S.generic_lab z) I h hs).comp Q.tendsto_b_real
  have rhs := (tends_limitPot Q v I h hs).add (Q.loss_cold hv v T (fun _ => w))
  rw [add_zero] at rhs
  refine le_of_tendsto_of_tendsto' lhs rhs (fun j => ?_)
  apply (hv.dominated (T (Q.b j)) w ht z).trans
  rw [System.loss, ← add_sub_assoc, add_sub_right_comm, le_add_iff_nonneg_left, sub_nonneg]
  exact (trial_bounds (colder Q v j) (Q.coldLab_price v j) (S.generic_lab _) I _ h hs).2

/-- Domination forces equality by semicircle conservation. -/
theorem μ_eq_limit : L.μ = fun I => BoseDist.zoom (fun h => limitPot Q v I h 1) := by
  funext I
  rw [μ_def]
  congr 1
  funext h
  have hlo (J) := le_limitPot Q v hv ht z L e J h one_pos
  refine le_antisymm (hlo I) (sub_nonpos.mp ?_)
  have hlim := (tendsto_const_nhds (x := boseCost h 1)).sub (tends_pot L h one_pos)
  rw [sub_self] at hlim
  refine ((angular_limitPot Q v h one_pos).sub (angular_pot L h one_pos)).le_of_tendsto
    (fun J => sub_nonneg.mpr (hlo J)) (fun J => ?_) hlim I
  exact sub_le_sub (le_of_tendsto' (tends_limitPot Q v J h one_pos)
    (fun _ => pot_le _ _ _ one_pos)) le_rfl

end OAI.NumberTheory.Beal.LocalModel.BoseImpl

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

public theorem universality [Cone.Costs] : UnivBose where
  μ_eq_of_scale := scale_eq
  μ_eq := by
    intro _ _ _ _ _ _ _ _ S hv v _ _ _ ht ht' z z' _ _ L L' e e'
    obtain ⟨Q⟩ := Gauss.exists_zoom S
    rw [μ_eq_limit Q v hv ht z L e, μ_eq_limit Q v hv ht' z' L' e']

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
