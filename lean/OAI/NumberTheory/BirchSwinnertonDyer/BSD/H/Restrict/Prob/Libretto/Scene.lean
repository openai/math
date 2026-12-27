module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Libretto.Libretto
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Conditioning.Conditioning
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Variation

/-!
# Events for the libretto

We specify the observation events and give the lower price bound,
using the single-drum analysis and a conditional Gaussian estimate. The remaining
playability requirement, forkability, is proved separately.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Libretto

open P2 SharedCat Geo Real MeasureTheory ProbabilityTheory Set

attribute [local instance_reducible] Stage.race

set_option maxHeartbeats 50000

variable {ι : Type} [Fintype ι] {r : Round ι} {s : Stage r}
variable {X : Type} [CompleteLattice X] {u : Issue s.race X}
variable {n : ℕ}

abbrev Pair (u : Issue s.race X) := Σ i, (u.g i).Seat

def near (u : Issue s.race X) (b : r.Bin) (c : r.Cell) :=
  {_z | r.Safe c} ∩ {z : ℝ | |z - (u.intercept + u.gain * r.center b c)| ≤ r.N}

lemma meas_near (u : Issue s.race X) (b c) : MeasurableSet (near u b c) :=
  (MeasurableSet.const _).inter (measurableSet_le (by fun_prop) measurable_const)

def choice (u : Issue s.race X) (b : r.Bin) := ⋃ c, near u b c

lemma meas_choice (u : Issue s.race X) (b) : MeasurableSet (choice u b) :=
  MeasurableSet.iUnion (meas_near _ _)

variable {K : Type} [Fintype K] (e : u.Seed) (d : Deck X K n)

section Scene

variable (l : Leaf u n)

abbrev footprint := (cue l).feet e d
abbrev probes (i p) := listen ((cue l).probe e d i p)
abbrev reads := listen ((cue l).read e d)
abbrev pilot := (cue l).pilot e d

def seatEvent (i) (p : (u.g i).Seat) : Set (Fin n → ℝ) :=
  if Used l i p then (drum u n i p).event (endAt l i p) (l.2 i p)
  else if l.2 i p = fun _ => none then univ else ∅

def centerEvent :=
  (pilot e d l ⁻¹' near u (cue l).bin (cue l).cell) ∩
  (reads e d l ⁻¹' wins (cue l).cell)

def action :=
  ⋂ j : Pair u, probes e d l j.1 j.2 ⁻¹' seatEvent l j.1 j.2

def scene :=
  centerEvent e d l ∩ action e d l

lemma meas_seatEvent (i p) : MeasurableSet (seatEvent l i p) := by
  unfold seatEvent
  split
  · exact Drum.meas_event ..
  · split <;> simp

lemma meas_center : MeasurableSet (centerEvent e d l) :=
  ((meas_near ..).preimage (by fun_prop)).inter
    ((measurable_wins ..).preimage (by fun_prop))

lemma meas_action : MeasurableSet (action e d l) :=
  MeasurableSet.iInter fun _ => (meas_seatEvent ..).preimage (by fun_prop)

lemma meas_scene : MeasurableSet (scene e d l) :=
  (meas_center ..).inter (meas_action ..)

variable {l e d} {x : K → ℝ} (hx : x ∈ scene e d l)
include hx

lemma mem_choice : pilot e d l x ∈ choice u (cue l).bin :=
  mem_iUnion.mpr ⟨_,hx.1.1⟩

lemma mem_wins : reads e d l x ∈ wins (cue l).cell := hx.1.2

lemma mem_seatEvent (i p) : probes e d l i p x ∈ seatEvent l i p :=
  mem_iInter.mp hx.2 ⟨i,p⟩

lemma mem_used {i p} (hp : Used l i p) :
    probes e d l i p x ∈ (drum u n i p).event (endAt l i p) (l.2 i p) := by
  simpa only [seatEvent, _root_.ite_eq_left hp] using mem_seatEvent hx i p

lemma mem_unused {i p} (hp : ¬ Used l i p) : l.2 i p = fun _ => none := by
  by_contra hne
  simpa [seatEvent,hp,hne] using mem_seatEvent hx i p

end Scene

section
variable [LinearOrder ι] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
namespace SetUp
variable (h : SetUp u n)
include h

lemma dep_reads (l) : DependsOn (reads e d l) (footprint e d l) :=
  fun _ _ he => funext fun c => (cue l).read_dep e d h.hu c he

lemma dep_probes (l i p) : DependsOn (probes e d l i p) (footprint e d l) :=
  fun _ _ he => funext fun j => (cue l).probe_dep e d h.hu i p j he

lemma dep_scene (l) : DependsOn (· ∈ scene e d l) (footprint e d l) := by
  intro x y he
  have hp : pilot e d l x = pilot e d l y := (cue l).pilot_dep e d h.hu he
  simp only [scene,action,centerEvent,mem_inter_iff,mem_iInter,mem_preimage,hp,
    h.dep_reads e d l he, h.dep_probes e d l _ _ he]

lemma choice_unique {z : ℝ} {b b'} (hb : z ∈ choice u b) (hb' : z ∈ choice u b') :
    b = b' := by
  obtain ⟨c,hc⟩ := mem_iUnion.mp hb
  obtain ⟨c',hc'⟩ := mem_iUnion.mp hb'
  simp only [near,mem_inter_iff,_root_.Set.mem_ofPred] at hc hc'
  have hx := abs_le.mp hc.2
  have hy := abs_le.mp hc'.2
  rcases lt_trichotomy b b' with lt|eq|lt
  · linarith only [hx,hy,h.hr.pilot_sep h.gain lt hc.1 hc'.1]
  · exact eq
  · linarith only [hx,hy,h.hr.pilot_sep h.gain lt hc'.1 hc.1]

end SetUp
end

section Price

variable (l : Leaf u n)

private def tokens : ℝ := ∏ i, ∏ p, ticket l i p

private lemma tokens_nonneg : 0 ≤ tokens l :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => fare_nonneg ..

private abbrev last (i) := ((cue l).won i).1

private abbrev winRun (i) :=
  Drum.active (endAt l i (last l i)) (l.2 i (last l i))

/-- Probe projection of each read. -/
private def echo : Form K :=
  s.T⁻¹ • ∑ i, ∑ j ∈ winRun l i, (cue l).probe e d i (last l i) j

private def cost (i) := (drum u n i (last l i)).cost (winRun l i)

private def β := (∑ i, 2 * cost l i) / s.T^2

private lemma tail {N : ℝ} (hn : 10 ≤ N)
    (μ : Measure (K → ℝ)) [IsGaussian μ] (Z : Form K) (vz : cvs μ Z Z ≤ 1) :
    μ.real {x | ¬ |Z x - avg μ Z| ≤ N} ≤ 2 * exp (-(2*N)) := by
  have one (Y : Form K) (vy : cvs μ Y Y ≤ 1) :
      μ.real {x | N < Y x - avg μ Y} ≤ exp (-(2*N)) := by
    apply chernoff μ ((4:ℝ) • Y) (measurableSet_lt measurable_const (by fun_prop))
    intro x hx
    change N < Y x - _ at hx
    simp only [cg,map_smul,smul_apply,smul_eq_mul]
    linarith only [vy,hn,hx]
  rw [two_mul]
  refine le_trans ?_ (add_le_add (one Z vz) (one (-Z) (by simpa)))
  refine le_trans ?_ (measureReal_union_le ..)
  refine measureReal_mono fun x hx => ?_
  simp only [mem_union,_root_.Set.mem_ofPred,map_neg,neg_apply]
  by_contra! he
  exact hx (abs_le.mpr ⟨by linarith only [he.2],he.1⟩)

variable [LinearOrder ι] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
variable {l e d} {μ : Measure (K → ℝ)} [IsGaussian μ]
variable (h : SetUp u n) (P : (cue l).Portrait e d μ)

include h

/-! ### Factoring tilted tape prices (also with pilot) -/

include P

section Factor

variable {W : Form K}
variable (proj : ∀ i p j, cvs μ ((cue l).probe e d i p j) ((cue l).key e d) =
    cvs μ ((cue l).probe e d i p j) W)
include proj

private lemma seat_price (i p) :
    ticket l i p = (shift μ (s.T • W)).real (probes e d l i p ⁻¹' seatEvent l i p) := by
  by_cases hp : Used l i p
  · rw [ticket_used l hp, ← map_measureReal_apply (by fun_prop) (meas_seatEvent ..),
      seatEvent, _root_.ite_eq_left hp]
    refine Drum.pay_eq _ (h.drum_ready i p).nonneg _ _ _ ?_ ?_
    · intro j
      unfold probes
      rw [avg_listen,avg_shift,P.centered,zero_add,map_smul,smul_apply,cvs_comm,smul_eq_mul,
        ← proj,Queue.key,P.probe_read]
      rw [mul_div_assoc]
      classical
      exact if_congr (cue_active ..) rfl rfl
    · intro j j'
      unfold probes
      rw [cvs_listen,cvs_shift,P.probe_diag i p hp,mul_div_assoc]
      rfl
  · rw [ticket_unused l hp, seatEvent, _root_.ite_eq_right hp]
    split <;> simp

private lemma factor {A} (ma : MeasurableSet A) :
    (shift μ (s.T • W)).real ((pilot e d l ⁻¹' A) ∩ action e d l) =
      (shift μ (s.T • W)).real (pilot e d l ⁻¹' A) * tokens l := by
  rw [tokens,← Fintype.prod_sigma']
  simp_rw [seat_price h P proj]
  refine real_listen_and_prod _ (κ := fun _ : Pair u => Fin n)
    (X := fun x => (cue l).probe e d x.1 x.2)
    (Y := fun _ : Unit => pilot e d l)
    (A := fun x => seatEvent l x.1 x.2)
    ?_ ?_ (fun _ => meas_seatEvent ..)
    (ma.preimage (measurable_pi_apply ()))
  · intro i j ne a b
    rw [cvs_shift]
    exact P.probe_pair ne a b
  · intro _ i j
    rw [cvs_shift,cvs_comm]
    exact P.probe_pilot ..

end Factor

private lemma miss (z : ℝ) (safe : r.Safe (cue l).cell) :
    μ.real ((reads e d l ⁻¹' s.hit z (cue l).cell) ∩
      ((pilot e d l ⁻¹' (near u (cue l).bin (cue l).cell)ᶜ) ∩ action e d l)) ≤
        exp (-z) * (s.q * exp (-(r.N:ℝ))) * tokens l := by
  let A := (near u (cue l).bin (cue l).cell)ᶜ
  let Z := pilot e d l
  let key := (cue l).key e d
  let w := s.T • key
  let ν := shift μ w
  have ma := (meas_near u (cue l).bin (cue l).cell).compl
  have vz : cvs ν Z Z ≤ 1 := (cvs_shift ..).le.trans P.pilot_var
  have mz : avg ν Z = u.intercept + u.gain * r.center (cue l).bin (cue l).cell := by
    unfold ν w
    rw [avg_shift,P.centered,zero_add,map_smul,smul_apply,smul_eq_mul,cvs_comm]
    exact P.pilot_key
  have miss : ν.real (Z ⁻¹' A) ≤ 2 * exp (-(2*r.N)) := by
    have hn : (10:ℝ) ≤ r.N := by linarith only [h.hr.cliff,h.hr.steps]
    have k := tail hn ν Z vz
    rw [mz] at k
    exact le_trans (measureReal_mono fun x hx h => hx ⟨safe,h⟩) k
  have key_var : cvs μ key key = 1 := (P.across _ _).trans (r.corr_self _)
  refine (real_le_shift μ w (a := s.T^2/2 + z)
    (((s.mhit ..).preimage (by fun_prop)).inter
      ((ma.preimage (by fun_prop)).inter (meas_action ..))) ?_).trans ?_
  · intro x hx
    have hy : s.cut z ≤ key x := hx.1
    have he := mul_le_mul_of_nonneg_left hy (h.hr.T_pos s).le
    rw [h.hr.T_mul_cut] at he
    simp [w,cg,key_var,P.centered]
    linarith only [he]
  · have fee : exp (-(s.T^2/2+z)) * (2 * exp (-(2*r.N))) ≤
          exp (-z) * (s.q * exp (-(r.N:ℝ))) := by
      rw [Stage.q]
      have := h.hr.T_pos s
      powerlog
      linarith only [h.hr.steps,h.hr.cliff,h.hr.T_log s]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right fee (tokens_nonneg l))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    refine (measureReal_mono inter_subset_right).trans ?_
    unfold w key
    rw [factor h P (fun _ _ _ => rfl) ma]
    exact mul_le_mul_of_nonneg_right miss (tokens_nonneg l)

/-! ### Probe projection -/

omit [IsGaussian μ] in
private lemma project (i p j c) :
    cvs μ ((cue l).probe e d i p j) ((cue l).read e d c) =
      cvs μ ((cue l).probe e d i p j) (echo e d l) := by
  apply mul_left_cancel₀ (h.hr.T_pos s).ne'
  rw [P.probe_read,echo,map_smul,smul_eq_mul,mul_inv_cancel_left₀ (h.hr.T_pos s).ne',
    map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  swap
  · intro i' _ ne
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro j' _
    exact P.probe_pair (fun eq => ne (congrArg Sigma.fst eq).symm) _ _
  rw [map_sum]
  classical
  rw [if_congr (cue_active l i p j) rfl rfl]
  by_cases hp : p = last l i
  · subst p
    simp [P.probe_diag i _ (le_refl _), winRun]
  · rw [endAt,terminal_other _ hp,Drum.active_none,_root_.ite_eq_right (Finset.notMem_empty _)]
    refine (Finset.sum_eq_zero ?_).symm
    intro j' _
    exact P.probe_pair (fun eq => hp (by simpa using eq)) _ _

omit [IsGaussian μ] P in
private lemma beta_aux (Z : Form K)
    (cov : ∀ i j, j ∈ winRun l i →
      s.T * cvs μ ((cue l).probe e d i (last l i) j) Z =
        2 * (drum u n i (last l i)).drift) :
    cvs μ Z (echo e d l) = β l := by
  have pt := h.hr.T_pos s
  rw [β,eq_div_iff (by positivity : s.T^2 ≠ 0),echo,map_smul,smul_eq_mul]
  rw [mul_comm, sq, ← mul_assoc, mul_inv_cancel_right₀ pt.ne',
    map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum,Finset.mul_sum, cost, Drum.cost,
    mul_left_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [cvs_comm]
  exact cov i j hj

section
omit P

private lemma limits {x} (hx : x ∈ action e d l) (i) :
    |2 * cost l i| ≤ (r.N:ℝ)^5 ∧
    |(∑ j ∈ winRun l i, (cue l).probe e d i (last l i) j x) - 2 * cost l i| ≤ (r.N:ℝ)^5 := by
  have hh := h.drum_ready i (last l i)
  let d₀ := drum u n i (last l i)
  let y := probes e d l i (last l i) x
  have he : y ∈ seatEvent l i (last l i) := mem_iInter.mp hx ⟨_,_⟩
  rw [seatEvent,_root_.ite_eq_left (by exact le_refl _)] at he
  have eq : endAt l i (last l i) = some ((cue l).won i).2 := terminal_last _
  rw [eq] at he
  have se := Drum.selected _ he
  rw [← eq,← winRun] at se
  have cp : 0 ≤ cost l i := mul_nonneg (by positivity) hh.drift_pos.le
  have cb : cost l i ≤ (r.N:ℝ)^4 + 1 :=
    le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr se.1) hh.drift_pos.le) hh.quota_high
  have lo : (r.N:ℝ)^3 ≤ d₀.gain (winRun l i) y := se.2.1
  have hi : d₀.gain (winRun l i) y ≤ (r.N:ℝ)^3 + r.ε^3 := se.2.2
  have obs : (∑ j ∈ winRun l i, (cue l).probe e d i (last l i) j x) =
      d₀.gain (winRun l i) y + cost l i := by
    rw [Drum.gain_eq, cost]
    rw [sub_add_cancel,Drum.solo,sum_apply]
    rfl
  have hn : 10 ≤ (r.N:ℝ) := by linarith only [h.hr.cliff,h.hr.steps]
  have pn : 1 ≤ (r.N:ℝ)^3 := one_le_pow₀ (by linarith only [hn])
  have pn' : (r.N:ℝ)^3 ≤ (r.N:ℝ)^4 :=
    pow_le_pow_right₀ (by linarith only [hn]) (by decide)
  have pn'' : 10*(r.N:ℝ)^4 ≤ (r.N:ℝ)^5 := by
    rw [pow_succ' _ 4]
    gcongr
  have pe : r.ε^3 ≤ 1 := pow_le_one₀ r.ε_pos.le r.ε_lt.le
  rw [obs,abs_le,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [cp,cb,lo,hi,pn,pn',pn'',pe]

private lemma small {x} (hx : x ∈ action e d l) :
    β l ≤ 1/(r.N:ℝ)^5 ∧ |echo e d l x - s.T*β l| ≤ 1/(r.N:ℝ)^5 := by
  have axes : Fintype.card (WithBot ι) = r.D := by
    change Fintype.card (Option ι) = _
    simp [Round.D,Nat.card_eq_fintype_card]
  have pt := h.hr.T_pos s
  have bound (f : WithBot ι → ℝ) (hf : ∀ i, |f i| ≤ (r.N:ℝ)^5) :
      |∑ i, f i| ≤ 1/(r.N:ℝ)^5*s.T := calc
    _ ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _i : WithBot ι, (r.N:ℝ)^5 := Finset.sum_le_sum fun i _ => hf i
    _ ≤ r.L * (r.N:ℝ)^5 := by
      rw [Finset.sum_const,Finset.card_univ,axes,nsmul_eq_mul]
      gcongr
      linarith only [h.hr.D_up]
    _ ≤ _ := by
      have := h.hr.L_pos
      have := h.hr.N_pos
      powerlog
      linarith only [h.hr.steps,h.hr.climb s]
  constructor
  · rw [β,div_le_iff₀ (by positivity)]
    refine ((le_abs_self _).trans (bound _ (fun i => (limits h hx i).1))).trans ?_
    gcongr
    exact le_self_pow₀ (h.hr.T_one s) (by decide)
  · have ident :
        echo e d l x - s.T*β l =
          ((∑ i, ∑ j ∈ winRun l i, (cue l).probe e d i (last l i) j x)
            - ∑ i, 2 * cost l i)/s.T := by
      simp only [echo,β,smul_apply,smul_eq_mul,sum_apply]
      field_simp
    rw [ident,abs_div,abs_of_pos pt,div_le_iff₀ pt,← Finset.sum_sub_distrib]
    exact bound _ (fun i => (limits h hx i).2)

end

/-! ### Conditional comparison -/

private lemma joint {z : ℝ} (hz : |z| ≤ log r.L) :
    exp (-z) * (r.discount * (s.ticket (cue l).cell - s.q*exp (-(2*r.N)))) * tokens l ≤
      μ.real ((reads e d l ⁻¹' (s.hit z (cue l).cell ∩ wins (cue l).cell)) ∩
        action e d l) := by
  let S := (cue l).read e d
  let Z := (1/2:ℝ) • (S 0 + S ⊤)
  let Y := echo e d l
  have hzv (c) : cvs μ (S c) Z = r.baseV := by
    rw [cvs_comm]
    simp only [Z,S,map_smul,map_add,smul_apply,add_apply,P.across,smul_eq_mul]
    linarith only [r.corr_end c]
  have hv : cvs μ Z Z = r.baseV := by
    nth_rw 1 [show Z = (1/2:ℝ) • (S 0 + S ⊤) from rfl]
    simp only [map_smul,map_add,smul_apply,add_apply,hzv,smul_eq_mul]
    ring
  have runCov (c i j) (hj : j ∈ winRun l i) :
      s.T * cvs μ ((cue l).probe e d i (last l i) j) (S c) =
        2 * (drum u n i (last l i)).drift := by
    unfold S
    rw [P.probe_read,_root_.ite_eq_left ((cue_active ..).mpr hj),mul_div_assoc]
    rfl
  have hyc (c) : cvs μ (S c) Y = β l := beta_aux h _ (runCov c)
  have hy : cvs μ Z Y = β l := by
    simp only [Z,map_smul,map_add,smul_apply,add_apply,hyc,smul_eq_mul]
    ring
  have hb : cvs μ Y Y = β l := by
    refine beta_aux h _ (fun i j hj => ?_)
    unfold Y
    rw [← project h P i _ j 0]
    exact runCov 0 i j hj
  let J := Option (Pair u × Fin n)
  let U : J → Form K := Option.rec Y (fun a => (cue l).probe e d a.1.1 a.1.2 a.2)
  have orth (k c) : cvs μ (U k) (S c) = cvs μ (U k) Y := by
    cases k with
    | none => exact ((cvs_comm ..).trans (hyc c)).trans hb.symm
    | some a => exact project h P ..
  let A : Set (J → ℝ) :=
    ⋂ p : Pair u, (fun x j => x (some (p,j))) ⁻¹' seatEvent l p.1 p.2
  have ma : MeasurableSet A := MeasurableSet.iInter fun _ =>
    (meas_seatEvent ..).preimage (by fun_prop)
  have act : listen U ⁻¹' A = action e d l := by
    unfold A
    rw [preimage_iInter]
    rfl
  let c := (cue l).cell
  have hn : (10:ℝ) ≤ r.N := by linarith only [h.hr.steps,h.hr.cliff]
  have probe := Conditioning.probe P.centered hzv hv (show U none = Y from rfl)
    orth hy hb r.base_range hn ((s.mhit z c).inter (measurable_wins c)) ma
    (T := s.T) (fun x hx => small h (show x ∈ action e d l by rw [← act]; exact hx))
  have fw : (shift μ (s.T • Y)).real (action e d l) = tokens l := by
    simpa using (factor h P (W := Y) (fun i p j => project h P ..) MeasurableSet.univ)
  rw [act,fw] at probe
  refine le_trans ?_ probe
  apply mul_le_mul_of_nonneg_right _ (tokens_nonneg l)
  have law : r.CenterLaw (μ.map (listen S)) :=
    ⟨inferInstance,fun _ => (avg_listen ..).trans (P.centered _),
      fun _ _ => (cvs_listen ..).trans (P.across _ _)⟩
  have hz' := (h.hr.window hz).trans
    (le_self_pow₀ (n := 5) (by linarith only [hn]) (by decide))
  have low := law.ticket_shift h.hr s hz' c
  rw [map_measureReal_apply (by fun_prop) (s.mgood ..)] at low
  refine le_trans ?_ (mul_le_mul_of_nonneg_right low (exp_pos _).le)
  rw [← mul_assoc,Round.discount,mul_right_comm (exp (-z-1/r.N)),← exp_add,← exp_add,
    show -z-1/r.N + -(1/r.N) = -z + -(2/r.N) by ring]

lemma paid {z : ℝ} (hz : |z| ≤ log r.L) :
    exp (-z) * (playlist u n).price l ≤
      μ.real (scene e d l ∩ {x | s.cut z ≤ (cue l).key e d x}) := by
  change exp (-z) * (s.net (cue l).cell * tokens l) ≤ _
  rw [← mul_assoc,Stage.net]
  split
  swap
  · simp
  rename_i safe
  rw [max_def]
  split
  swap
  · simp
  rw [mul_sub,sub_mul,sub_le_iff_le_add]
  refine (joint h P hz).trans ?_
  refine le_trans ?_ (add_le_add le_rfl (miss h P z safe))
  refine le_trans ?_ (measureReal_union_le ..)
  refine measureReal_mono (fun x hx => ?_)
  by_cases hg : pilot e d l x ∈ near u (cue l).bin (cue l).cell
  · exact Or.inl ⟨⟨⟨hg,hx.1.2⟩,hx.2⟩,hx.1.1⟩
  · exact Or.inr ⟨hx.1.1,hg,hx.2⟩

end Price
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Libretto
