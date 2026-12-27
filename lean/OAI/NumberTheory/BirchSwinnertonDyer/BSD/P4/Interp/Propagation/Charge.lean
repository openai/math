module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Ride
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Fire
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Caps

/-!
Forward bounds on compact sets and disk recovery.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp
open BSD.Common CategoryTheory Set Filter Topology BSD.P2


open scoped BSD.Common.Analytic PowerSeries
open BasisRatio Metric
open Real (exp sqrt)
namespace Propagation
open Scene
open DivTable
variable {T : Tower} {S U : DivTable T} {C : Scene T} {M : C.Mark S}
  {N : C.Mark U} {σ : Emb} {n : ℕ+} {L : Link T C.τ σ}
  {D : Stadium M} {d m : ℕ} {φ : Form C S d} {B E K : ℝ} {R : Reading S S} {P : Reading S U}


open LineBundle

lemma value_bound (z : S.Mon n d → ℂ) {x : ((T.X n).bc σ).pts ℂ}
    {r : (Bun T n σ).Section} (hx : On r x) {A : ℝ} (hA : 0 ≤ A)
    (hg : ∀ i, ‖gr r (S.GenBC σ i) x‖ ≤ A) (hB : 0 ≤ B)
    (ha : ‖ratio r (arm S n σ) x‖ ≤ exp B) (hr : ‖ratio r (ref T n σ) x‖ ≤ exp B) :
    ‖gr r (S.sections σ z) x‖ ≤ Fintype.card (S.Mon n d) * A * (exp (B*d) * ‖z‖) := by
  rw [gr_ok _ hx,S.sections_sum,map_sum, mul_comm B _,Real.exp_nat_mul]
  refine (norm_sum_le_of_le _ (n:=fun _ => ‖z‖ * (A * exp B ^ d)) ?_).trans ?_
  · intro i _
    rw [Total.read_smul,S.read_monBC,← gr_ok, ← ratio_ok, ← ratio_ok,
      norm_mul,norm_mul,norm_mul,norm_pow,norm_pow,mul_assoc ‖gr _ _ _‖]
    refine mul_le_mul (norm_le_pi_norm z i) (mul_le_mul (hg _) ?_ (by positivity) hA)
      (by positivity) (norm_nonneg _)
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha _)
      (pow_le_pow_left₀ (norm_nonneg _) hr _) (by positivity) (by positivity)).trans ?_
    rw [← pow_add]
    refine pow_le_pow_right₀ (Real.one_le_exp hB) ?_
    apply le_of_le_of_eq _ i.prop
    exact Nat.add_le_add_right (Nat.le_add_left ..) _
  · simp
    exact le_of_eq (by ring)

lemma charge {r : (Bun T n σ).Section} {k : Set (((T.X n).bc σ).pts ℂ)}
    (hk : IsCompact k) (hx : ∀ x ∈ k, On r x) (hB : 0 ≤ B)
    (ha : ∀ x ∈ k, ‖ratio r (arm S n σ) x‖ ≤ exp B)
    (hr : ∀ x ∈ k, ‖ratio r (ref T n σ) x‖ ≤ exp B) :
    ∀ᶠ d in atTop, ∀ (z : S.Mon n d → ℂ), ∀ x ∈ k,
      ‖gr r (S.sections σ z) x‖ ≤ exp ((B+1)*d) * ‖z‖ := by
  obtain ⟨A,hA,hg⟩ := finite_uniform (p:=fun i a => ∀ x ∈ k, ‖gr r (S.GenBC σ i) x‖ ≤ a)
    (fun i => hk.exists_bound_of_continuousOn
      (fun x h => (gr_continuous _ (hx x h)).continuousWithinAt))
    (fun i _ _ h e x m => (h x m).trans e)
  filter_upwards [S.absorb_mon n one_pos hA.le] with d hd z x m
  refine ((value_bound z (hx x m) hA.le (fun i => hg i x m) hB (ha x m) (hr x m)).trans
    (mul_le_mul_of_nonneg_right hd (by positivity))).trans ?_
  rw [← mul_assoc, ← Real.exp_add, add_comm, add_mul]

lemma self_bound {r : (Bun T n σ).Section} {x : ((T.X n).bc σ).pts ℂ} (h : On r x) (hB : 0 ≤ B) :
    ‖ratio r r x‖ ≤ exp B := by
  rw [ratio_ok _ h,coord_framed,norm_one]
  exact Real.one_le_exp hB

def Ride.form (G : Ride C L n) (hs : L.Sync S) (z : S.Mon n d → ℂ) :
    Form C S d where
  f := gr (arm S n σ) (S.sections σ z) ∘ G.g
  t := G.printRef (S.sections σ z)
  glue _ hr h := (gr_change _ (G.onRef hr) (G.onArm hs h)).trans (by rw [G.showRatio hs hr]; rfl)

lemma Ride.local_form (G : Ride C L n) (hs : L.Sync S) (z : S.Mon n d → ℂ) (r : ℝ) :
    (G.form hs z).Local r where
  anf hp _ hx _ h := gr_analytic _ (G.an hp hx) (G.onArm hs h)
  ant hp _ hx _ h := gr_analytic _ (G.an hp hx) (G.onRef h)

def Amplifier (D : Stadium M) (hs : L.Sync S) (n : ℕ+) (d : ℕ) (B : ℝ) : Prop :=
  ∀ (G : Ride C L n) (z : S.Mon n d → ℂ), ∀ y, C.foot y ∈ D.safe →
    ‖(G.form hs z).f y‖ ≤ exp (B*d) * ‖z‖

lemma amplifier (D : Stadium M) :
    ∃ B ≥ 0, ∀ σ (L : Link T C.τ σ) (hs : L.Sync S) (n : ℕ+),
      ∀ᶠ d in atTop, Amplifier D hs n d B := by
  obtain ⟨H,hH⟩ := D.compact.exists_bound_of_continuousOn
    (fun x hx => (ratio_continuous T.refLow (D.good x hx)).continuousWithinAt)
  let B := max H 0
  have hB : 0 ≤ B := le_max_right ..
  refine ⟨B+1, by positivity, fun σ L hs n => ?_⟩
  have := T.hausC σ
  have := T.compactX σ n
  let k : Set (((T.X n).bc σ).pts ℂ) :=
    (T.p n).app σ ⁻¹' (L.compactMap '' D.safe)
  have hk : IsCompact k :=
    ((D.compact.image L.continuousC).isClosed.preimage ((T.p n).continuous_app σ)).isCompact
  have on : ∀ x ∈ k, On (arm S n σ) x := by
    rintro x ⟨z,hz,e⟩
    change On S.low ((T.p n).app σ x)
    exact e ▸ hs.on (D.good z hz)
  have hr : ∀ x ∈ k, ‖ratio (arm S n σ) (ref T n σ) x‖ ≤ exp B := by
    rintro x ⟨z,hz,e⟩
    change ‖ratio S.low T.refLow ((T.p n).app σ x)‖ ≤ _
    rw [← e,hs.revRatio (D.good z hz)]
    exact (hH z hz).trans ((le_max_left ..).trans (Real.add_one_le_exp B |>.trans' (by linarith)))
  filter_upwards [charge hk on hB (fun x hx => self_bound (on x hx) hB) hr]
    with d hd G z y hy
  exact hd z _ ⟨_,hy,(G.down y).symm⟩

lemma disk_sub (N : C.Mark U) : N.disk ⊆ ball 0 N.r :=
  closedBall_subset_ball (half_lt_self N.pos)

lemma disk_zero (N : C.Mark U) : 0 ∈ N.disk :=
  mem_closedBall_self (half_pos N.pos).le

lemma disk_charge (h : Aligned N L) (hs : L.Sync S)
    (hB : 0 ≤ B) (hb : ∀ a, ∀ z ∈ N.disk, ‖ratio T.refLow S.low (C.foot (N.d a z))‖ ≤ exp B)
    (G : Ride C L n) (a) :
    ∀ᶠ d in atTop, ∀ (v : S.Mon n d → ℂ), ∀ x ∈ N.disk,
      ‖G.printRef (S.sections σ v) (N.d a x)‖ ≤ exp ((B+1)*d) * ‖v‖ := by
  have hk := (isCompact_closedBall ..).image_of_continuousOn
    (G.lifts.1.comp_continuousOn ((N.plot a).cont.mono (disk_sub N)))
  have on : ∀ y ∈ (G.g ∘ N.d a) '' N.disk, On (ref T n σ) y := by
    rintro _ ⟨x,hx,rfl⟩
    exact (G.radial h a (disk_sub N hx)).1
  filter_upwards [charge (S:=S) hk on hB (by
    rintro _ ⟨x,hx,rfl⟩
    rw [Function.comp_apply, G.showRatio hs (h.radial a x (disk_sub N hx)).1]
    exact hb a x hx) (fun y hy => self_bound (on y hy) hB)] with d hd v x hx
  exact hd v _ ⟨x,hx,rfl⟩

lemma correct_an (h : Correct N L P)
    {w : ℚ} {k : ℕ} (a : U.Index n) (z : S.Col n w k → ℂ) :
    AnalyticOnNhd ℂ (P.view a z) N.disk := by
  obtain ⟨G,hG⟩ := Ride.thru h.aligned a
  rw [h.eqn G hG]
  exact (G.anRef h.aligned _ _).mono (disk_sub N)

lemma price (h : Radial N) (S : DivTable T) :
    ∀ᶠ K in atTop, ∀ σ (L : Link T C.τ σ), L.Sync S →
      ∀ (P : Reading S U), Correct N L P → Price N P K := by
  obtain ⟨B,hB,hb⟩ := ((eventually_ge_atTop 0).and (shows_bounded h S)).exists
  filter_upwards [eventually_ge_atTop (B+1),
    eventually_all.mpr (fun a => eventually_ge_atTop (U.mult a : ℝ)),
    eventually_all.mpr (fun a => eventually_ge_atTop (-4*(Real.log (N.r/2)*U.mult a))),
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually (ge_mem_nhds (half_pos N.pos))]
    with K hK km kl kr σ L hs P hP
  refine ⟨kr,fun a => km a.base,fun a => ?_,correct_an hP,?_⟩
  · change Real.log _ * (U.mult a.base) ≥ _
    linarith [kl a.base]
  intro n w hw
  choose G hg using fun a : U.Index n => Ride.thru hP.aligned a
  filter_upwards [S.eventually_degAt n hw.le, (S.degAt_top n hw).eventually
    (eventually_all.mpr (fun a => disk_charge hP.aligned hs hB (fun i z hz =>
      (hb i z hz).trans (half_le_self (Real.exp_pos _).le)) (G a) a.base))]
    with m he hd k a z x hx
  rw [hP.eqn _ (hg a), Function.comp_apply, mul_left_comm, ← he]
  exact (hd a z x hx).trans (pay_mono (by gcongr) (norm_nonneg z))

structure Testing (S : DivTable T) (σ : Emb) (n : ℕ+) (d : ℕ) (B : ℝ) : Prop where
  forward (a : S.Index n) (z : S.Mon n d → ℂ) (i : ℕ) (hi : i < d*a.mult) :
    ‖(a.read S σ z).coeff i‖ ≤ exp (B*d) * ‖z‖
  recover (z : S.Mon n d → ℂ) {H : ℝ} (hH : 0 ≤ H)
    (hb : ∀ a : S.Index n, ∀ i < a.mult*(d+1), ‖(a.read S σ z).coeff i‖ ≤ H) :
      ‖z‖ ≤ exp (B*d) * H

lemma testing (h : Radial M) :
    ∃ B ≥ 0, ∀ σ (L : Link T C.τ σ), L.Sync S → ∀ n,
      ∀ᶠ d in atTop, Testing S σ n d B := by
  obtain ⟨m,hm⟩ := (capped_ev S).exists
  obtain ⟨H,hH,ha⟩ := ((eventually_ge_atTop 0).and (assay_ev h S hm)).exists
  refine ⟨8*rate m H,by unfold rate; positivity,fun σ L hs n => ?_⟩
  have assay := ha σ L hs hs n
  filter_upwards [assay.recover,assay.forward_coeff] with d hd hf
  refine ⟨fun a z i hi => ?_,hd⟩
  have := assay.rate_pos
  exact (hf a z i (hi.le.trans (by
    rw [mul_comm d]
    exact Nat.mul_le_mul_right _ ((hm a.base).trans (by omega))))).trans
      (pay_mono (by gcongr; norm_num) (norm_nonneg _))

def Fares (M : C.Mark S) (K : ℝ) : Prop :=
  ∀ a (d i : ℕ), i ≤ 4*d*S.mult a → ((M.r/2)^i)⁻¹ ≤ exp (K*d)

lemma fares (M : C.Mark S) : ∃ K ≥ 0, Fares M K := by
  obtain ⟨K,hK,h⟩ := ((eventually_ge_atTop 0).and (eventually_all.mpr (fun a =>
    eventually_ge_atTop (4*S.mult a * |Real.log (M.r/2)|)))).exists
  refine ⟨K,hK,fun a d i hi => ?_⟩
  rw [← Real.exp_log (half_pos M.pos), ← Real.exp_nat_mul, ← Real.exp_neg,
    Real.exp_le_exp, ← mul_neg]
  calc
    _ ≤ i * |Real.log (M.r/2)| := by gcongr; exact neg_le_abs _
    _ ≤ (4*d*S.mult a) * |Real.log (M.r/2)| := by gcongr; exact_mod_cast hi
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right (h a) (Nat.cast_nonneg d)]

lemma Fares.cauchy (h : Fares M K) (hm : Aligned M L)
    (G : Ride C L n) {a} (ha : G.Hits M a)
    (z : S.Mon n d → ℂ) {H : ℝ} (hH : 0 ≤ H)
    (hb : ∀ x ∈ M.disk, ‖G.printRef (S.sections σ z) (M.d a.base x)‖ ≤ H)
    {e i : ℕ} (hi : i ≤ 4*e*a.mult) :
    ‖(a.read S σ z).coeff i‖ ≤ exp (K*e) * H := by
  change ‖(a.jet σ (S.sections σ z)).coeff i‖ ≤ _
  rw [G.norm_coeff hm ha]
  refine (norm_coeff_taylor (half_pos M.pos)
    ((G.anRef hm _ _).mono (disk_sub M)) hb i).trans ?_
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (h a.base e i hi) hH

lemma recovers (h : Radial M) :
    ∀ᶠ K in atTop, ∀ σ (L : Link T C.τ σ) (R : Reading S S),
      Correct M L R → Recovers M R K := by
  obtain ⟨B,_,test⟩ := testing h
  obtain ⟨F,_,fare⟩ := fares M
  filter_upwards [eventually_ge_atTop (B+F)] with K hK σ L R hR n w hw
  have hb := test σ L hR.aligned.sync n
  filter_upwards [S.eventually_degAt n hw.le,
    (S.degAt_top n hw).eventually (hb.and (eventually_ge_atTop 1))]
    with m he hd k z H hH hb
  let d := S.degAt n w k
  rw [mul_left_comm, ← he]
  refine (hd.1.recover z (H:=exp (F*d) * H) (by positivity) (fun a i hi => ?_)).trans ?_
  · obtain ⟨G,hG⟩ := Ride.thru hR.aligned a
    refine fare.cauchy hR.aligned G hG z hH (by simpa [hR.eqn G hG] using hb a)
      (hi.le.trans ?_)
    rw [mul_comm _ a.mult]
    exact Nat.mul_le_mul_left _ (by have : 1 ≤ d := hd.2; change d+1 ≤ _; omega)
  · rw [← mul_assoc,← Real.exp_add, ← add_mul]
    exact pay_mono (by gcongr) hH

def Screen (N : C.Mark U) (S : DivTable T) (F : ℝ) : Prop :=
  ∀ a, ∀ x ∈ N.disk, spanFS (ratio T.refLow S.low (C.foot (N.d a x))) ≤ exp F

lemma screen (h : Radial N) (S : DivTable T) :
    ∃ F ≥ 0, Screen N S F := by
  obtain ⟨F,hF,hb⟩ := ((eventually_ge_atTop 2).and (shows_bounded h S)).exists
  refine ⟨F, by linarith, fun a x hx => ?_⟩
  rw [spanFS, Real.sqrt_le_iff]
  refine ⟨(Real.exp_pos _).le, ?_⟩
  nlinarith [Real.add_one_le_exp F, pow_le_pow_left₀ (norm_nonneg _) (hb a x hx) 2]

def Display (h : Form C S d) (B : ℝ) : Prop :=
  ∀ x ∈ C.core, On T.refLow (C.foot x) →
    ‖h.t x‖ ≤ exp B * spanFS (ratio T.refLow S.low (C.foot x)) ^ d

lemma Display.mono (h : Display φ B) (e : B ≤ E) : Display φ E := by
  intro x hx hr
  exact (h x hx hr).trans (pay_mono e (pow_nonneg (spanFS_pos _).le _))

lemma Display.showDisk (h : Display φ B) (hn : Radial N) (hf : Screen N S E)
    (a) (x) (hx : x ∈ N.disk) :
    ‖φ.t (N.d a x)‖ ≤ exp (B + E*d) := by
  refine (h _ (N.core _ (disk_sub N hx)) (hn _ _ (disk_sub N hx)).1).trans ?_
  rw [Real.exp_add, mul_comm E, Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (spanFS_pos _).le (hf a x hx) _)
    (Real.exp_pos _).le

lemma clip {f : ℂ → ℂ} (D : Stadium M) (hf : AnalyticAt ℂ f 0)
    (hb : ∀ i < d, ‖(taylor 0 f).coeff i‖ ≤ exp B) :
    Sound M.disk d (exp (B+1)) f := by
  let b (i) := (taylor 0 f).coeff i
  let a (i) := (fun _ : ℂ => b i) * id^i
  let e := ∑ i ∈ Finset.range d, a i
  have ha z i : AnalyticAt ℂ (a i) z := analyticAt_const.mul (analyticAt_id.pow i)
  have he z : AnalyticAt ℂ e z := Finset.analyticAt_sum _ fun i _ => ha z i
  refine ⟨e,fun z _ => he z,fun z hz => ?_,?_⟩
  · have hn : ‖z‖ ≤ (1:ℝ)/2 := (mem_closedBall_zero_iff.mp hz).trans (by linarith [D.short])
    unfold e
    rw [Finset.sum_apply]
    refine (norm_sum_le_of_le _ (n:=fun i => exp B * ((1:ℝ)/2)^i) (fun i hi => ?_)).trans ?_
    · rw [show a i z = b i * z^i from rfl, norm_mul, norm_pow]
      exact mul_le_mul (hb i (Finset.mem_range.mp hi)) (pow_le_pow_left₀ (norm_nonneg _) hn _)
        (by positivity) (by positivity)
    · rw [← Finset.mul_sum,Real.exp_add,geom_sum_eq (by norm_num : (1:ℝ)/2 ≠ 1)]
      gcongr
      rw [div_le_iff_of_neg (by norm_num)]
      linarith [Real.add_one_le_exp 1,show 0 ≤ ((1:ℝ)/2)^d by positivity]
  · have eqn : taylor 0 (f-e) = taylor 0 f - taylor 0 e := by
      rw [eq_sub_iff_add_eq, ← taylor_add (hf.sub (he 0)) (he 0), sub_add_cancel]
    rw [eqn]
    refine PowerSeries.nat_le_order _ _ (fun i hi => ?_)
    have ta j : taylor 0 (a j) = PowerSeries.C (b j) * PowerSeries.X ^ j := by
      rw [taylor_mul analyticAt_const (analyticAt_id.pow _), taylor_pow analyticAt_id,
        taylor_id, taylor_const, map_zero, zero_add]
    unfold e
    rw [map_sub, taylor_sum (fun j _ => ha 0 j),map_sum]
    simp [ta,PowerSeries.coeff_X_pow,b,hi]
private lemma rewindAux (h : C.Reversible) (l : C.Word) :
    ∃ k : C.Word, k.length = l.length ∧ Function.RightInverse (C.act k) (C.act l) := by
  induction l with
  | nil => exact ⟨[],rfl,fun _ => rfl⟩
  | cons g l ih =>
    obtain ⟨b,hb⟩ := h g
    obtain ⟨k,hk,e⟩ := ih
    refine ⟨k++[b], by simp [hk],fun x => ?_⟩
    rw [C.act_cons,C.act_append,e]
    exact hb x

lemma Scene.Reversible.rewind (h : C.Reversible) (l : C.Word) :
    ∃ k : C.Word, k.length = l.length ∧ Function.RightInverse (C.act k) (C.act l) ∧
      Function.LeftInverse (C.act k) (C.act l) := by
  obtain ⟨k,hk,e⟩ := rewindAux h l
  refine ⟨k,hk,e,fun x => ?_⟩
  obtain ⟨_,_,e'⟩ := rewindAux h k
  obtain ⟨x,rfl⟩ := e'.surjective x
  rw [e]

/-- Core version of the gluing estimate, measuring discrepancies
on core (thus not limited to actual disks). -/
def CoreThread (M : C.Mark S) (hs : L.Sync S) (n : ℕ+) (d : ℕ) (η J K : ℝ) : Prop :=
  Thread (L.access C) M n (S.Mon n d) η (K*J^2) ((K-J*η)*d) (fun z y g f E =>
    ∀ h : (L.access C).Lift g, let G : Ride C L n := ⟨g,h⟩
    Display ((G.form hs z).error (G.form hs y) f) E)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation
