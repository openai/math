module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Payoff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Harmonic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Realm.Press
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DisplacementRate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Compare

/-!
# Pressure: pin and diagonal, literal identification and pin replacement
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Wild

open _root_.CategoryTheory CategoryTheory MonoidalCategory H Realm
open Filter Topology Real _root_.MeasureTheory MeasureTheory
open scoped Pointwise

universe u
variable {A : Arith.{u}} [Shifts A] [H.Good A] (T : Tape A) [T.Good] [T.Detection]
variable {F E : Level} {w : ℝ}

section

/-! ## Rates, isolation and filling -/

lemma hue_good : Good (hue F) := ⟨dyes_compact .., fun h => h.2 rfl⟩

def fine (v : Place F) (l u : ℝ) := (gamma F v).real (F.line (Set.Icc l u))
def toll (v : Place F) (l u : ℝ) := (gamma F v).real {x | x.t ∈ Set.Icc l u}

lemma fine_rate (v : Place F) : Rate (fine v) (v.localDegree:ℝ)⁻¹ where
  nonneg := by positivity
  bound τ hτ := by
    obtain ⟨C,_,h⟩ := gamma_real_rate v hτ
    refine ⟨max C ((gamma F v).real {x|x.t ≤ -τ}), fun l u le lu => ?_, fun l u _ le => ?_⟩
    · rw [← div_eq_inv_mul]
      exact sub_le_iff_le_add'.mp ((abs_le.mp (h l u le lu).2).2.trans (le_max_left ..))
    · exact le_trans (measureReal_mono (fun x hx => le_trans hx.1.2 le)
        (gamma_negative_tail v hτ).ne) (le_max_right ..)

lemma toll_rate (v : Place F) : Rate (toll v) 1 where
  nonneg := zero_le_one
  bound τ hτ := by
    obtain ⟨C,_,h⟩ := gamma_real_rate v hτ
    refine ⟨max C ((gamma F v).real {x|x.t ≤ -τ}), fun l u le lu => ?_, fun l u _ le => ?_⟩
    · rw [one_mul]
      exact sub_le_iff_le_add'.mp ((abs_le.mp (h l u le lu).1).2.trans (le_max_left ..))
    · exact le_trans (measureReal_mono (fun x hx => le_trans hx.2 le)
        (gamma_negative_tail v hτ).ne) (le_max_right ..)

def pale (le : F ≤ E) : Set E.G := (Level.restr le).ker

lemma pale_mem (le : F ≤ E) (g) : g ∈ pale le ↔ Level.restr le g = 1 := Iff.rfl

lemma pale_size (le : F ≤ E) : (pale le).ncard * F.degree = E.degree := by
  have h := (Level.restr le).ker.card_mul_index
  rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr (Level.surjective_restr le)] at h
  rw [← F.card_G, ← E.card_G, ← Nat.card_coe_set_eq]
  rw [Subgroup.card_top] at h; exact h

lemma pale_prod (le : F ≤ E) : (pale le)⁻¹ * pale le = pale le := by
  ext x
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    rw [Set.mem_inv,pale_mem,map_inv,inv_eq_one] at ha
    rw [pale_mem] at hb
    rw [pale_mem,map_mul,ha,hb,one_mul]
  · exact fun h => ⟨1,by simp [pale_mem],x,h,one_mul x⟩

lemma pale_self (F : Level) (g : F.G) (h : g ∈ pale le_rfl) : g = 1 := by
  simpa [pale_mem] using h

lemma pale_volume (le : F ≤ E) (v : Place F) (k : ℝ) :
    (k * v.localDegree) * (pale le).ncard / E.degree = k * F.mass v := by
  have ed : (0:ℝ) < E.degree := by exact_mod_cast E.degree_pos
  have fd : (0:ℝ) < F.degree := by exact_mod_cast F.degree_pos
  rw [Level.mass,← mul_div_assoc, div_eq_div_iff ed.ne' fd.ne',
    mul_assoc _ (↑(pale le).ncard:ℝ),←Nat.cast_mul,pale_size]

lemma local_pos (v : Place F) : (0:ℝ) < v.localDegree := by
  have h := F.mass_pos v
  rw [Level.mass,lt_div_iff₀ (by exact_mod_cast F.degree_pos),zero_mul] at h
  exact h

lemma Rate.pack {ν : ℝ → ℝ → ℝ} {ρ : ℝ}
    (r : Rate ν ρ) (B : Set F.G) (a : ℝ) {b ε} (hb : 0 < b) (he : 0 < ε) :
    ∃ P : Pack F, P.Harmonic ν ρ B b a ε := by
  obtain ⟨_,k⟩ := r.exists_pulse B a he {b} (Set.finite_singleton _) ∅ Set.finite_empty
  obtain ⟨P,h,-⟩ := k b rfl hb
  exact ⟨P,h⟩

def Slot.left (s : Slot F) : F.Time := ⟨s.X.a, s.X.g⟩

lemma Slot.cap (s : Slot F) : Cap F s.p s.h := ⟨s.reg,s.bound⟩

lemma Slot.thin (s : Slot F) {δ : ℝ} (len : s.X.len ≤ δ) (ht : s.h ≤ δ) :
    Thin s.p s.left δ := by
  refine ⟨⟨s.reg, fun x => (s.bound x).trans ht⟩, fun x hx => ?_⟩
  obtain ⟨⟨l,u⟩,g⟩ := s.support hx
  refine (tube_iff_mem ..).mpr ⟨?_,g⟩
  change |x.t - s.X.a| ≤ δ
  rw [abs_of_nonneg (sub_nonneg.mpr l)]
  exact (sub_le_sub u le_rfl).trans len

lemma erase_le (P : Pack F) (i j) (h : j ≠ i) :
    (P.slot j).p ≤ P.erase i :=
  Finset.single_le_sum (fun l _ => (P.slot l).nonneg) (Finset.mem_erase.mpr ⟨h,Finset.mem_univ j⟩)

namespace Pack

variable (P : Pack F) (i : Fin P.n)

def r : ℝ := (P.slot i).left.R
lemma r_pos : 0 < P.r i := (P.slot i).left.R_pos

def tab (x : F.Time) : ℝ := P.r i * P.bill i x

lemma high : High (P.tab i) := by
  have pos := P.r_pos i
  have usc : UpperSemicontinuous (P.tab i) := by
    intro x a lt
    exact (P.bill_usc i x (a / P.r i) ((lt_div_iff₀' pos).mpr lt)).mono
      (fun _ h => (lt_div_iff₀' pos).mp h)
  refine ⟨fun x => mul_nonneg pos.le (P.bill_nonneg ..),usc.measurable,?_,?_,.of_forall usc⟩
  · have g : Good (P.tracks i) := ⟨P.tracks_compact i,P.tracks_avoid i⟩
    apply g.tsupp
    intro x hx
    refine P.bill_support i (fun h => hx ?_)
    rw [tab,h,mul_zero]
  · obtain ⟨b,k⟩ := P.bill_bound i
    exact ⟨_,fun x => mul_le_mul_of_nonneg_left (k x) pos.le⟩

def limit : Ray A := depth T (P.tab i)

lemma limit_nn : 0 ≤ P.limit T i := depth_nn T (P.high i)

lemma isolate :
    Cover T F (P.slot i).p (P.erase i) (P.limit T i) := by
  let s := P.slot i
  apply depth_upper T (P.high i) s.cap (P.reg_erase i) s.X.compact
    (fun _ => s.support) (fun _ hx => hx.1.2)
  intro x hx z hz
  obtain ⟨j,hj,zj⟩ := P.support_erase i hz.ne'
  let t := P.slot j
  have ez : (P.erase i).down F z ≤ t.h := by
    have k := P.p_down zj
    rw [← P.add_erase i, Profile.down_add] at k
    exact ((le_add_of_nonneg_left (s.cap.down_nn z)).trans_eq k).trans (t.bound z)
  have mem : x⁻¹*z ∈ P.offset i j := by
    rw [offset,Strip.set_mul,Strip.set_inv]
    exact Set.mul_mem_mul (Set.inv_mem_inv.mpr hx) zj
  have c := P.line_le_bill i j (x⁻¹*z)
  rw [line, _root_.ite_eq_right (Ne.symm hj),Set.indicator_of_mem mem] at c
  refine le_trans ?_ (mul_le_mul_of_nonneg_left c (P.r_pos i).le)
  change _ ≤ exp s.X.a * ((s.h + t.h) * exp s.X.len)
  rw [mul_left_comm, ← exp_add, Strip.len, add_sub_cancel]
  exact mul_le_mul_of_nonneg_right (add_le_add_right ez _) (exp_pos _).le

/-- Available depth gap in each slot. Both the target and the gap are
in units of the left-endpoint exponential. -/
def Fits (z e : Ray A) :=
  ∀ j, P.r j • e ≤ (P.r j • z - P.limit T j)⁺

end Pack

def Fills (ν : ℝ → ℝ → ℝ) (ρ : ℝ) (B : Set F.G) (b δ : ℝ) (z e : Ray A) :=
  ∀ ⦃ε a⦄, ε ≤ δ → ∀ P : Pack F, P.Harmonic ν ρ B b a ε → P.Fits T z e

variable {T} {C : Casting} {R : Light T C} {z e : Ray A} {f g : Sample → ℝ}

lemma Light.fills {ν : ℝ → ℝ → ℝ} {ρ : ℝ} {B : Set F.G} {b δ : ℝ}
    (sz : R.Shows z f) (se : R.Shows e g)
    (win : ∀ᵐ ω ∂C.P, 0 < g ω → ∃ c : ℝ, 0 ≤ c ∧
      g ω ≤ f ω - (δ*(C.xi F ω).real (hue F) + (ρ*b+δ)*c) ∧
      ∀ l u, l ≤ u → 0 ∉ Set.Icc l u →
        (C.xi F ω).real (dyes (B⁻¹*B) l u) ≤ ν l u * c) :
    Fills T ν ρ B b δ z e := by
  intro ε a le P pack i
  have d := R.show_depth (P.high i).integrable
  have pos := (P.r_pos i).le
  apply ((se.smul _).order (((sz.smul _).sub d).positive)).mpr
  filter_upwards [win] with ω gol
  change _ ≤ _ ⊔ (0 : ℝ)
  rcases le_or_gt (g ω) 0 with neg|gt
  · exact le_sup_of_le_right (mul_nonpos_of_nonneg_of_nonpos pos neg)
  obtain ⟨c,nn,h,k⟩ := gol gt
  apply le_sup_of_le_left
  have tax := pack.tax i (C.xi F ω) c (fun _ cp off => (C.xi_finite ω ⟨cp,off⟩).ne) nn k
  unfold Pack.tab
  rw [integral_const_mul, ← mul_sub]
  refine mul_le_mul_of_nonneg_left (h.trans (sub_le_sub le_rfl (tax.trans ?_))) pos
  exact add_le_add (mul_le_mul_of_nonneg_right le measureReal_nonneg)
    (mul_le_mul_of_nonneg_right (add_le_add_right le _) nn)

/-- Shared pressure conclusion, reducing to vanishing of fittable excess when
the limiting pack volume beats an obstacle mass. The witness depth itself
is the precise positive-part excess (with vanishing error), in particular
for the pin comparison; no bounding subevent needed for the time-zero step. -/
lemma Light.force (le : F ≤ E) (v : Place F)
    {S : Set Sample} (me : MeasurableSet S)
    {c : Sample → ℝ} (ic : Integrable c C.P) (nn : 0 ≤ c)
    (line : ∀ᵐ ω ∂C.P, ω ∈ S → C.OnLine F v ω (c ω))
    (sz : R.Shows z f)
    {k : ℝ} (k0 : 0 ≤ k)
    (block : ∀ b : ℝ, 0 < b → k * F.mass v < b * (pale le).ncard / E.degree →
      ∀ δ > 0, ∀ e, 0 ≤ e →
        Fills T (fine v) (v.localDegree:ℝ)⁻¹ (pale le) b δ z e →
        cost e ≤ 0) :
    ∀ᵐ ω ∂C.P, ω ∈ S → f ω ≤ k * c ω := by
  let m ω := (C.xi E ω).real (hue E)
  have im : Integrable m C.P := (R.show_xi hue_good).integrable
  have room (δ : ℝ) (pos : 0 < δ) : ∀ᵐ ω ∂C.P, ω ∈ S →
      f ω ≤ δ*m ω + (k+δ+δ)*c ω := by
    let d ω := δ*m ω + (k+δ+δ)*c ω
    let g := S.indicator fun ω => (f ω - d ω)⁺
    have ig : Integrable g C.P :=
      (sz.integrable.sub ((im.const_mul δ).add (ic.const_mul _))).pos_part.indicator me
    have se := R.shows ig
    let e := R.read (ig.toL1 g)
    have en : 0 ≤ e := se.nn.mpr (.of_forall
      (Set.indicator_nonneg (fun _ _ => posPart_nonneg _)))
    have kill : cost e ≤ 0 := by
      refine block ((k+δ)*v.localDegree) (mul_pos (by linarith) (local_pos v))
        (by rw [pale_volume]; gcongr; exacts [F.mass_pos v, by linarith]) δ pos e en
        (Light.fills sz se ?_)
      filter_upwards [line,R.project le] with ω hl hp gt
      have hs : ω ∈ S := by
        by_contra h
        exact gt.ne' (Set.indicator_of_notMem h _)
      refine ⟨c ω,nn _,?_,?_⟩
      · rw [mul_left_comm,inv_mul_cancel₀ (local_pos v).ne',mul_one]
        change g ω ≤ f ω - d ω
        unfold g at *
        rw [Set.indicator_of_mem hs] at gt ⊢
        exact sup_le le_rfl (by by_contra! h; exact gt.not_ge (sup_le h.le le_rfl))
      · intro l u lu ok
        let I : Strip F := ⟨l,u,1,lu⟩
        rw [pale_prod, show dyes (pale le) l u = Level.restrTime le ⁻¹' I.set from rfl,
          Measure.real, hp _ I.compact.measurableSet (fun h => ok h.1)]
        have sub : I.set ⊆ {x | x.g = 1} := fun _ h => h.2
        unfold Casting.OnLine at hl
        rw [← Measure.restrict_eq_self _ sub,hl hs,Measure.smul_apply,
          Measure.restrict_eq_self _ sub,smul_eq_mul,ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (nn _),mul_comm]
        exact le_rfl
    have z : 0 = e := eq_of_cost en (by rw [map_zero]; exact (cost_nonneg en).antisymm kill)
    filter_upwards [se.clean.mp z.symm] with ω hz hs
    have h : (f ω - d ω)⁺ = 0 := (Set.indicator_of_mem hs _).symm.trans hz
    exact sub_nonpos.mp (le_sup_left.trans_eq h)
  obtain ⟨a,ta,ha⟩ := exists_seq_forall_of_frequently eventually_pos.frequently
  have ta := small.comp ta
  filter_upwards [ae_all_iff.mpr fun n => room (a n) (ha n)] with ω h hs
  simpa using ge_of_tendsto
    ((ta.mul_const (m ω)).add (((ta.const_add k).add ta).mul_const (c ω)))
    (.of_forall fun n => h n hs)

end

section

/-! ## Pin pressure and replacement -/

open Rx

/-- Reduction of a kernel through depth `e`, in the whole tape. -/
def red (w : ℝ) (e : Ray A) (Q : Rx) : Realm (T.obj w) := L T w Q ⊔ slide e ⊤

omit [H.Good A] [T.Detection] in
lemma red_wt (e : Ray A) (Q : Rx) : wt (red T w e Q) = wt (⊤ : Realm (T.obj w)) :=
  wt_band le_top _

variable {e : Ray A}

lemma red_val {Q : Rx} (hq : Q.Reg F) (hw : Q.mu ≤ w) (he : 0 ≤ e) :
    valn (red T w e Q) = valn (⊤ : Realm (T.obj w)) - Q.mu * cost e := by
  have h := (closed_L T w hq).valn_cover le_top he
  have k := wt_slot T .zero hq (w := w) (by simpa)
  rw [L_zero,zero_add] at k
  rw [k] at h
  unfold red; linarith

variable {v u : Place F} {B : Set F.G} {ν : ℝ → ℝ → ℝ} {ρ s b δ : ℝ}

/-- For any fittable excess: rank bound, and approximate capture of the pin
in the pack kernel modulo the excess band. Uniform in seam prior and width. -/
lemma pin_mesh (hs : 0 ≤ s) (col : ∀ k ∈ B, k⁻¹ • v = u)
    (he : 0 ≤ e) {D : ℝ} (hd : 0 < D)
    (pos : 0 < δ) (supply : Fills T ν ρ B b δ (s • coin A F u) ((2*D) • e))
    {g : ℝ} (hg : 0 < g) :
    ∀ᶠ a : ℝ in atTop, ∀ᶠ ε in 𝓝[>] 0, ∀ P : Pack F, P.Harmonic ν ρ B b a ε →
      ∀ ⦃d : Profile⦄ ⦃w⦄, d.Regular F → (d+P.p).mu < w →
        (ofSeam d + pin v s).mu ≤ w →
        P.p.mu * cost e ≤ s * F.mass v * cost e + g ∧
        GLE (red T w e (ofSeam d + pin v s)) (red T w e (ofSeam (d+P.p))) g := by
  obtain ⟨η,py,cheap⟩ := (eventually_pos.and
    (((small.mul_const (b*B.ncard/F.degree)).div_const D).eventually (ge_mem_nhds
      (show 0 * (b*B.ncard/F.degree) / D < g by simpa)))).exists
  filter_upwards [(Real.tendsto_exp_atTop.const_mul_atTop hd).eventually
    (eventually_ge_atTop 1)] with a big
  filter_upwards [small.eventually (ge_mem_nhds pos),access T v hs py]
    with ε tiny leak P pack d w reg wide pin_wide
  let M := L T w (ofSeam d + pin v s)
  have mb : M ≤ K T w d := L_drop T w (.ofSeam reg) (pin_reg v hs)
  let W i : Window (K T w d) :=
    ⟨K T w (d+(P.slot i).p), K_drop T reg (P.slot i).reg, closed_K T _ _⟩
  have wi i := (Profile.mu_mono (add_le_add_right (P.slot_le i) d)).trans_lt wide
  have fits i : Window.Fits W i M e (η * (P.slot i).p.mu / D) := by
    have sq : (d + (P.slot i).p + P.erase i).mu < w := by rwa [add_assoc,P.add_erase]
    refine ⟨_,P.limit_nn T i,
      ⟨_,fun j ne => K_anti T w (reg.add (P.slot j).reg) (reg.add (P.reg_erase i))
        (add_le_add_right (erase_le P i j ne) d),
        (P.isolate T i).after reg sq⟩,?_⟩
    have wh := leak _ reg ((P.slot i).thin (pack.len i) (pack.height i)) (wi i)
    have k : (P.slot i).left.g ∈ B := pack.color i
    rw [col _ k,mul_smul,mul_comm η,mul_assoc] at wh
    have ri : 1 ≤ D * P.r i :=
      big.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (pack.after i)) hd.le)
    refine (W i).quantify mb (P.limit_nn T i) he hd ri ?_
      (mul_nonneg py.le (pack.pos i).le) wh
    rw [mul_comm (2*D),mul_smul]
    exact supply tiny P pack i
  have tot : ∑ i, (wt (K T w d) - wt (W i).K) = P.p.mu := by
    rw [P.mu_p]
    exact Finset.sum_congr rfl fun i _ => wt_drop T reg (P.slot i).reg (wi i).le
  have cod : wt (K T w d) - wt M = s * F.mass v :=
    (wt_slot T (.ofSeam reg) (pin_reg v hs) pin_wide).trans (pin_mu ..)
  have fee : η * P.p.mu / D ≤ g := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left pack.upper py.le) hd.le).trans cheap
  have key := press W he mb (closed_L T w ((Reg.ofSeam reg).add (pin_reg v hs))) fits
  rw [tot,cod,← Finset.sum_div,←Finset.mul_sum,←P.mu_p] at key
  refine ⟨key.1.trans (add_le_add_right fee _),?_⟩
  have k := key.2 _ (K_drop T reg P.reg) (closed_K T _ _)
    (fun i => K_anti T _ (reg.add (P.slot i).reg) (reg.add P.reg)
      (add_le_add_right (P.slot_le i) d))
    (wt_drop T reg P.reg wide.le)
  exact ((k.weaken fee).mono le_rfl (sup_le_sup le_rfl (slide_mono e le_top))).close le_sup_right

variable {T}

theorem Light.pressure {C : Casting} (R : Light T C) (v : Place F)
    (c : Sample → ℝ) (nn : 0 ≤ c) (ic : Integrable c C.P)
    (line : ∀ᵐ ω ∂C.P, ω ∈ C.event F v → C.OnLine F v ω (c ω)) :
    ∀ᵐ ω ∂C.P, C.e F v ω ≤ c ω := by
  suffices h : ∀ᵐ ω ∂C.P, ω ∈ C.event F v → C.e F v ω ≤ 1*c ω by
    filter_upwards [h] with ω hw
    rcases le_or_gt (C.e F v ω) 0 with l|l
    · exact l.trans (nn ω)
    · simpa using hw l
  apply Light.force le_rfl v (C.measurable_event F v) ic nn line (R.show_e F v) zero_le_one
  intro b hb lt δ pos e he fills
  by_contra! h
  let B := pale (F := F) le_rfl
  let m := 1 * F.mass v * cost e
  let n := b * B.ncard / F.degree
  obtain ⟨g,hg,gap⟩ := exists_between (show 0 < n * cost e - m from
    sub_pos.mpr (mul_lt_mul_of_pos_right lt h))
  have col : ∀ k ∈ B, k⁻¹ • v = v :=
    fun k hk => by rw [pale_self F k hk,inv_one,one_smul]
  have f : Fills T (fine v) (v.localDegree:ℝ)⁻¹ B b δ
      ((1:ℝ) • coin A F v) ((2*(1/2:ℝ)) • e) := by norm_num; exact fills
  obtain ⟨a,key⟩ := (pin_mesh T zero_le_one col he (by norm_num) pos f hg).exists
  obtain ⟨ε,pe,l,p⟩ := (eventually_pos.and
    ((((small.const_sub n).mul_const (cost e)).eventually
      (lt_mem_nhds (show m + g < (n-0)*cost e by linarith))).and key)).exists
  obtain ⟨P,pack⟩ := (fine_rate v).pack B a hb pe
  obtain ⟨w,wide⟩ := exists_gt (max (0+P.p).mu (ofSeam 0 + pin v 1).mu)
  obtain ⟨wx,wy⟩ := max_lt_iff.mp wide
  exact l.not_ge ((mul_le_mul_of_nonneg_right pack.lower h.le).trans
    (p P pack .zero wx wy.le).1)

/-! ## Pin replacement, used post-rigidity -/

def palette (v u : Place F) : Set F.G := {g | g • u = v}

lemma palette_ncard {g : F.G} (h : g • u = v) : (palette v u).ncard = v.localDegree := by
  let e : {g // g ∈ palette v u} ≃ MulAction.stabilizer F.G v := {
    toFun x := ⟨x * g⁻¹, by
      rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff.mpr h.symm]; exact x.property⟩
    invFun x := ⟨x * g, by
      change _ • u = v
      rw [mul_smul,h]
      exact MulAction.mem_stabilizer_iff.mp x.property⟩
    left_inv x := Subtype.ext (inv_mul_cancel_right ..)
    right_inv x := Subtype.ext (mul_inv_cancel_right ..)
  }
  rw [← Nat.card_coe_set_eq,Nat.card_congr e]
  exact (v.card_stabilizer ℚ).trans (v.relDegree_rat)

lemma palette_volume {g : F.G} (h : g • u = v) (b : ℝ) :
    b * (palette v u).ncard / F.degree = b * F.mass v := by
  rw [Level.mass,palette_ncard h, mul_div_assoc]

lemma TrueLight.fills (lit : TrueLight T) (u : Place F) (lt : b < s) (t : ℝ) :
    ∃ δ > 0, Fills T (toll u) 1 B b δ (s • coin A F u)
      ((2*δ) • (t • coin A F u)) := by
  let m := (gamma F u).real (hue F)
  obtain ⟨δ,pos,ok⟩ := (eventually_pos.and ((small.mul_const (m + 1 + 2*t)).eventually
    (ge_mem_nhds (show 0 * (m + 1 + 2*t) < s-b by linarith)))).exists
  obtain ⟨C,⟨R⟩,lc⟩ := lit
  refine ⟨δ,pos,Light.fills ((R.show_e F u).smul s) (((R.show_e F u).smul t).smul _) ?_⟩
  filter_upwards [Light.one_place lc u] with ω h gt
  have nn := C.e_nonneg F u ω
  have hw : 0 < C.e F u ω := lt_of_le_of_ne nn fun z => by simp [← z] at gt
  have eq (I) : (C.xi F ω).real I = (gamma F u).real I * C.e F u ω := by
    rw [h hw,Measure.real,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal nn,mul_comm]
    rfl
  refine ⟨C.e F u ω,nn,?_,?_⟩
  · rw [eq,←mul_assoc,←mul_assoc,←add_mul,←sub_mul]
    exact mul_le_mul_of_nonneg_right (by unfold m at ok; linarith) nn
  · intro l r _ no
    rw [eq]
    exact mul_le_mul_of_nonneg_right (measureReal_mono (fun x hx => hx.1)
      (gamma_lt_top F u (TimeType.isCompact_preimage_t isCompact_Icc) no).ne) nn

variable (T)

def NearRed (w : ℝ) (e : Ray A) (Q Q' : Rx) (g : ℝ) :=
  GLE (red T w e Q) (red T w e Q') g ∧ GLE (red T w e Q') (red T w e Q) g

lemma near_red {Q Q' : Rx} (hq : Q.Reg F) (hq' : Q'.Reg F)
    (hw : Q.mu ≤ w) (hw' : Q'.mu ≤ w) (he : 0 ≤ e)
    {g : ℝ} (h : GLE (red T w e Q) (red T w e Q') (g/2))
    (cheap : (Q.mu-Q'.mu)*cost e ≤ g/2) :
    NearRed T w e Q Q' g := by
  refine ⟨h.weaken (by linarith [h.nonneg]),?_,?_⟩
  · rw [sup_comm,h.fin,red_wt,red_wt]
  · have lo := h.le
    rw [gap,red_val T hq' hw' he] at lo
    rw [gap,sup_comm,red_val T hq hw he]
    linarith

def Replaces (v : Place F) (s : ℝ) (e : Ray A) (p : Profile) (g : ℝ) :=
  p.mu ≤ s*F.mass v ∧ ∀ ⦃d : Profile⦄ ⦃w⦄, d.Regular F →
    (ofSeam d + pin v s).mu < w →
    NearRed T w e (ofSeam d + pin v s) (ofSeam (d+p)) g

/-- After literal identification: large packs replace a pin after
any seam prior, at any prescribed reduction depth locally. -/
theorem replaces (lit : TrueLight T) {k : F.G} (h : k • u = v)
    {t g : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hg : 0 < g) :
    ∀ᶠ r in 𝓝[<] (1:ℝ), ∀ᶠ a in atTop, ∀ᶠ ε in 𝓝[>] 0,
      ∀ P : Pack F, P.Harmonic (toll u) 1 (palette v u) (s*r) a ε →
      Replaces T v s (t • coin A F u) P.p g := by
  let e := t • coin A F u
  have he : 0 ≤ e := smul_nonneg ht (coin_nonneg ..)
  let m := s*F.mass v
  let err (x : ℝ) := (m-x) * cost e
  have lim : Tendsto (fun r => err (s*r*F.mass v)) (𝓝[<] 1) (𝓝 0) := by
    rw [show 0 = err (s*1*F.mass v) by simp [err,m]]
    exact (show Continuous (fun r => err (s*r*F.mass v)) by unfold err; fun_prop).continuousAt.mono_left
      nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin,lim.eventually (gt_mem_nhds (half_pos hg))] with r lt cheaply
  have lt : s*r < s := mul_lt_of_lt_one_right hs lt
  obtain ⟨δ,pos,fills⟩ := lit.fills (B := palette v u) u lt t
  have col : ∀ k ∈ palette v u, k⁻¹ • v = u :=
    fun k (h : k • u = v) => inv_smul_eq_iff.mpr h.symm
  filter_upwards [pin_mesh T hs.le col he pos pos fills (half_pos hg)] with a mesh
  have lim : Tendsto (fun ε => err (s*r*F.mass v - ε)) (𝓝[>] 0) (𝓝 (err (s*r*F.mass v))) := by
    simpa using ((small.const_sub (s*r*F.mass v)).const_sub m).mul_const (cost e)
  filter_upwards [mesh,lim.eventually (ge_mem_nhds cheaply)] with ε key cheap P pack
  have lo := pack.lower
  have hi := pack.upper
  rw [palette_volume h] at lo hi
  have le : P.p.mu ≤ s*F.mass v :=
    hi.trans (mul_le_mul_of_nonneg_right lt.le (F.mass_pos v).le)
  refine ⟨le,fun d w reg wide => ?_⟩
  have m₁ : (ofSeam d + pin v s).mu = d.mu + s*F.mass v := by simp [pin_mu]
  have k : (d+P.p).mu < w := by rw [Profile.mu_add]; linarith
  refine near_red T ((Reg.ofSeam reg).add (pin_reg v hs.le)) (.ofSeam (reg.add P.reg))
    wide.le (by rw [mu_ofSeam]; exact k.le) he (key P pack reg k wide.le).2 ?_
  rw [m₁,mu_ofSeam,Profile.mu_add,add_sub_add_left_eq_sub]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub le_rfl lo) (cost_nonneg he)).trans cheap

end

section

/-! ## Diagonal pressure and conclusion -/

open Rx

/-- Thin slots in colors preserving J by conjugation allow simultaneous
diagonal tests. -/
structure Pass (s : Slot F) (a b : Profile) (z : Ray A) (m : ℝ) where
  p : Profile
  q : Profile
  hp : p.Regular F
  hq : q.Regular F
  tp : a.TestPair s.p p
  tq : b.TestPair s.p q
  mu : p.mu = m
  low (w : ℝ) : K T w q ≤ K T w p ⊔ slide (s.left.R • z) ⊤

lemma Slot.pair (s : Slot F) {a p : Profile} {h ε l : ℝ} {Y : Set F.Time}
    (ha : a.Regular F) (high : s.h ≤ ε) (cap : Cap F p h) (on : On p Y)
    (cost : ε + h ≤ l)
    (via : ∀ x ∈ s.X.set, ∀ y ∈ Y, x.t - y.t ≤ 0 ∧ l ≤ a.down F (y * x⁻¹)) :
    a.TestPair s.p p := by
  intro x y hx hy
  obtain ⟨le,j⟩ := via (F.resTime x) (s.support' hx.ne') (F.resTime y)
    (on (by rw [cap.reg.atLevel.down_resTime]; exact hy.ne'))
  rw [← map_inv, ←map_mul,ha.atLevel.down_resTime] at j
  refine (add_le_add (ratio x y le (s.h_nonneg.trans high) ((s.bound' x).trans high))
    (mul_le_mul_of_nonneg_left (cap.bound' y) y.R_pos.le)).trans ?_
  rw [←mul_add,exp_zero,mul_one]
  exact mul_le_mul_of_nonneg_left (cost.trans j) y.R_pos.le

variable {a b : Profile} {J : Set F.Time} {d c : ℝ}

def Holds (g : F.G) (J : Set F.Time) : Prop :=
  ∀ z ∈ J, (⟨z.t, g * z.g * g⁻¹⟩ : F.Time) ∈ J

lemma pass (good : Good J) (zero : ∀ x ∈ J, x.t = 0)
    (hb : b.Regular F) (fl : Floor b (tube (2*d) J) (1+2*d))
    (hc : 0 < c) (cd : c < d) {ε : ℝ} (he : 0 < ε) (small : ε < (d-c)/4)
    (s : Slot F) (conj : Holds s.X.g J) (len : s.X.len ≤ ε) (high : s.h ≤ ε) :
    Nonempty (Pass T s (pip F d) b (xi T J) (pip F c).mu) := by
  let t := (d-c)/2
  have ht : 0 < t := half_pos (sub_pos.mpr cd)
  have hd : 0 < d := hc.trans cd
  let I : Strip F := ⟨s.X.a+t,s.X.a+t+c,s.X.g, by linarith⟩
  have le : I.a < I.b := by dsimp [I]; linarith
  let p := puff I.g I.a I.b c
  have hp : Cap F p c := puff_cap _ le hc.le
  have on : On p I.set := puff_on _ le
  obtain ⟨q,hq,sup,f⟩ := plateau (I.compact.mul good.1) he (show 0 ≤ 1+c by linarith)
  have dist (x) (hx : x ∈ s.X.set) (y) (hy : y ∈ I.set) :
      ε < y.t - x.t ∧ y.t - x.t < d-ε := by
    have la : s.X.a+t ≤ y.t := hy.1.1
    have hi : y.t ≤ s.X.a+t+c := hy.1.2
    have : s.X.b - s.X.a ≤ ε := len
    have : t = (d-c)/2 := rfl
    constructor <;> linarith [hx.1.1,hx.1.2]
  refine ⟨⟨p,q,hp.reg,hq.reg,?_,?_,?_,?_⟩⟩
  · refine s.pair (l := d) (pip_cap hd).reg high hp on (by linarith) ?_
    intro x hx y hy
    obtain ⟨lo,hi⟩ := dist x hx y hy
    refine ⟨by linarith,?_⟩
    rw [pip,puff_down _ hd,_root_.ite_eq_left]
    refine ⟨?_,?_⟩
    · change 0 < y.t - x.t ∧ y.t - x.t < d
      constructor <;> linarith
    · change y.g * x.g⁻¹ = 1
      rw [hy.2,hx.2,show I.g = s.X.g from rfl,mul_inv_cancel]
  · refine s.pair (l := 1+2*d) hb high hq sup (by linarith) ?_
    rintro x hx _ ⟨w,hw,_,⟨y,hy,z,hz,rfl⟩,rfl⟩
    obtain ⟨l,h⟩ := dist x hx y hy
    have mz : z.t = 0 := zero z hz
    constructor
    · change x.t - (w.t+(y.t+z.t)) ≤ 0
      linarith [hw.1.1]
    apply fl
    refine ⟨⟨w.t+y.t-x.t,1⟩,⟨?_,rfl⟩,_,conj z hz, TimeType.ext ?_ ?_⟩
    · change w.t+y.t-x.t ∈ Set.Icc (-(2*d)) (2*d)
      constructor <;> linarith [hw.1.1,hw.1.2]
    · change w.t+y.t-x.t+z.t = w.t+(y.t+z.t)+ -x.t
      abel
    · change 1 * (s.X.g * z.g * s.X.g⁻¹) = w.g * (y.g*z.g) * x.g⁻¹
      rw [hw.2,hy.2,hx.2,one_mul,one_mul]
  · rw [pip_mu hc,puff_mu _ le]
    dsimp [I]; ring
  · intro w
    have lo := xi_lower T hp hq.reg I.compact on (r := s.X.a)
      (fun x hx => (le_add_of_nonneg_right ht.le).trans hx.1.1) f good w
    rwa [add_sub_cancel_right,one_mul] at lo

local infixr:70 " ⊗ₛ " => Subobject.tensor

abbrev origK (w : ℝ) (p : Profile) := T.lat w (ofSeam p)

omit [H.Good A] [T.Detection] in
lemma origK_sat (w : ℝ) (p : Profile) : Saturated (origK T w p) := by
  rw [origK, T.lat_ofSeam]
  exact saturated_sat _

def block (w v : ℝ) (p q : Profile) :
    Window (⊤ : Realm (T.obj w ⊗ T.obj v)) where
  K := orig (origK T w p ⊗ₛ ⊤ ⊔ ⊤ ⊗ₛ origK T v q)
  le := le_top
  cl := closed_orig ((origK_sat T _ _).sup_tensor (origK_sat T _ _))

lemma origK_dim {p : Profile} (hp : p.Regular F) (wide : p.mu ≤ w) :
    mass (T.obj w) - vol (origK T w p) = p.mu := by
  simpa only [K,L,wt_orig,wt_top] using codim_K T hp wide

lemma block_dim {p q : Profile} {v : ℝ} (hp : p.Regular F) (hq : q.Regular F)
    (hw : p.mu ≤ w) (hv : q.mu ≤ v) :
    wt (⊤ : Realm (T.obj w ⊗ T.obj v)) - wt (block T w v p q).K = p.mu * q.mu := by
  have m := vol_modular (origK T w p ⊗ₛ ⊤) (⊤ ⊗ₛ origK T v q)
  rw [← (origK_sat T _ _).tensor_eq_inf,vol_tensor,vol_tensor,vol_tensor,vol_top,vol_top] at m
  rw [wt_top,mass_tensor,←origK_dim T hp hw,←origK_dim T hq hv,block]
  dsimp only
  rw [wt_orig]
  linarith

variable {m : ℝ} {z e : Ray A}

/-- Diagonal trapping with one pack. -/
lemma diagonal_press (ha : a.Regular F) (hb : b.Regular F) (hab : a ⊓ b = 0)
    (he : 0 ≤ e) {P : Pack F} (ri : ∀ i, 1 ≤ P.r i) (fills : P.Fits T z e)
    (tests : ∀ i, Nonempty (Pass T (P.slot i) a b z m))
    (lt : a.contact b < P.p.mu * m) :
    cost e ≤ 0 := by
  let t i := (tests i).some
  obtain ⟨v,hv⟩ := exists_gt (max (a+b).mu m)
  obtain ⟨v₁,v₂⟩ := max_lt_iff.mp hv
  obtain ⟨w,hw,L,cl,low,pairs⟩ := ((eventually_gt_atTop P.p.mu).and
    (T.wild_pressure ha hb hab v₁ (sub_pos.mpr lt))).exists
  let W i := block T w v (P.slot i).p (t i).p
  have fit i : Window.Fits W i (orig L) e 0 := by
    let s := P.limit T i
    have cov := P.isolate T i
    refine ⟨s,P.limit_nn T i,?_,?_⟩
    · refine ⟨orig (origK T w (P.erase i) ⊗ₛ ⊤),?_,?_⟩
      · intro j hj
        have le := K_anti T w (P.slot j).reg (P.reg_erase i) (erase_le P i j hj)
        exact orig_mono ((Subobject.tensor_mono (orig_le.mp le) le_rfl).trans le_sup_left)
      have vld : act s.step (orig (⊤ : Subobject (T.obj w))) ≤
          orig (origK T w (P.slot i).p ⊔ origK T w (P.erase i)) := by
        rw [orig_sup]
        exact cov.wide (by rwa [P.add_erase])
      have raised := append_act_le (T.obj v) vld
      rw [Subobject.tensor_top_top,Subobject.sup_tensor,orig_sup] at raised
      exact raised.trans (sup_le_sup (orig_mono le_sup_left) le_rfl)
    · have leak : orig L ≤ (W i).band (P.r i • z) := by
        have co := pairs _ _ _ (P.slot i).reg (t i).hp (t i).hq (t i).tp (t i).tq
        rw [← T.lat_ofSeam, ← T.lat_ofSeam, ← T.lat_ofSeam] at co
        refine (orig_mono co).trans ?_
        rw [orig_sup]
        refine sup_le le_sup_left ?_
        exact (prepend_le_act (T.obj w) (show orig (origK T v (t i).q) ≤
          orig (origK T v (t i).p) ⊔ act ((P.r i • z).step) ⊤ from
          (t i).low v)).trans (sup_le_sup (orig_mono le_sup_right) le_rfl)
      apply GLE.of_le
      have ro : e ≤ (P.r i • z - s)⁺ :=
        (le_smul_of_one_le_left he (ri i)).trans (fills i)
      refine (inf_le_inf leak le_rfl).trans ?_
      rw [← Window.band_sup]
      apply Window.mono
      rwa [← le_sub_iff_add_le',sup_sub,sub_self]
  have total : (∑ i, (wt (⊤ : Realm (T.obj w ⊗ T.obj v)) - wt (W i).K)) = P.p.mu * m := by
    rw [P.mu_p,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [block_dim T (P.slot i).reg (t i).hp
      ((Profile.mu_mono (P.slot_le i)).trans hw.le) (by rw [(t i).mu]; exact v₂.le), (t i).mu]
  have bound := (press W he le_top (closed_orig cl) fit).1
  rw [total,wt_top,wt_orig,vol,← size_liftCut,Finset.sum_const_zero,add_zero] at bound
  by_contra! h
  exact bound.not_gt (mul_lt_mul_of_pos_right (by linarith) h)

lemma trap (good : Good J) (zero : ∀ x ∈ J, x.t = 0)
    {B : Set F.G} (conj : ∀ g ∈ B, Holds g J)
    {ν : ℝ → ℝ → ℝ} {ρ k δ : ℝ} (rate : Rate ν ρ) (hk : 0 < k)
    (low : (gammaTotal F).real J < k*B.ncard/F.degree)
    (he : 0 ≤ e) (pos : 0 < δ)
    (fills : Fills T ν ρ B k δ (xi T J) e) :
    cost e ≤ 0 := by
  let limit := k*B.ncard/F.degree
  obtain ⟨u,ov,lim⟩ := depth_approx T (good.high zero_le_one)
  obtain ⟨n,lt⟩ := ((cost.continuous.continuousAt.tendsto.comp lim).eventually
    (gt_mem_nhds (show cost (xi T J) < limit from (cost_xi T good).trans_lt low))).exists
  change cost (depth T (u n).f) < limit at lt
  rw [cost_depth T (u n).high] at lt
  obtain ⟨d,hd,fl,hab,l⟩ := (eventually_pos.and ((over_floor (ov n)).and
    ((u n).sep.and ((u n).price.eventually (gt_mem_nhds lt))))).exists
  let g := (pip F d).contact (u n).p
  have lt : g < limit * (pip F d).mu := (div_lt_iff₀ (pip_pos hd)).mp l
  have pick : ∃ c > 0, c < d ∧ g < limit * (pip F c).mu := by
    let f x := limit * (x * (x/F.degree))
    have T : Tendsto f (𝓝[<] d) (𝓝 (limit * (pip F d).mu)) := by
      rw [pip_mu hd]
      exact (show Continuous f by unfold f; fun_prop).continuousAt.mono_left nhdsWithin_le_nhds
    obtain ⟨c,h,cd,ch⟩ := ((show ∀ᶠ x in 𝓝[<] d, x > 0 from
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hd)).and
      (eventually_mem_nhdsWithin.and (T.eventually (lt_mem_nhds lt)))).exists
    exact ⟨c,h,cd,by rw [pip_mu h]; exact ch⟩
  obtain ⟨c,hc,cd,ch⟩ := pick
  obtain ⟨ε,pe,le,sm,lt⟩ := (eventually_pos.and ((small.eventually (ge_mem_nhds pos)).and
    ((small.eventually (gt_mem_nhds (show 0 < (d-c)/4 by linarith))).and
      (((small.const_sub limit).mul_const (pip F c).mu).eventually
        (lt_mem_nhds (show g < _ by simpa using ch)))))).exists
  obtain ⟨P,pack⟩ := rate.pack B 0 hk pe
  exact diagonal_press T (pip_cap hd).reg (u n).reg hab he
    (fun i => one_le_exp_iff.mpr (pack.after i)) (fills le P pack)
    (fun i => pass T good zero (u n).reg fl hc cd pe sm _
      (conj _ (pack.color i)) (pack.len i) (pack.height i))
    (lt.trans_le (mul_le_mul_of_nonneg_right pack.lower (pip_pos hc).le))

theorem trueLight : TrueLight T := by
  obtain ⟨C,⟨R⟩⟩ := (scores T).construct
  have R : Light T C := R
  refine ⟨C,⟨R⟩, Casting.Law.literal ⟨R.project,R.support,R.inversion,R.compose,
    fun F v c nn _ => R.pressure v c nn, ?_⟩⟩
  intro F E le v J s w good zero grouped me line
  refine Light.force le w me (C.e_integrable F w) (C.e_nonneg F w)
    line (R.show_xi good) (div_nonneg measureReal_nonneg (F.mass_pos w).le) ?_
  intro b hb lt δ pos e he
  rw [div_mul_cancel₀ _ (F.mass_pos w).ne'] at lt
  exact trap T good zero (fun _ hg => grouped _ hg) (fine_rate w) hb lt he pos

end

end Wild
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
