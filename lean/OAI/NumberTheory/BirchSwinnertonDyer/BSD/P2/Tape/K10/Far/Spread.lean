module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Slots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Below
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Face
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Measure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology

namespace BSD.P2.Tape.K10.Far
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal

variable {A : Arith}

variable [Shifts A] {T : Tape A} [T.Good] {w : ℝ} {z : TimeAxis} {F : Level}

abbrev block (T : Tape A) (w : ℝ) (p : Profile) (n : ℝ) :=
  T.kernel w (p.right (low n))

namespace Lens

abbrev glass (q : Lens T w z) := face q.k

scoped instance (q : Lens T w z) : Bundle q.glass := q.k_rat.bundle_face

lemma glass_mass (q : Lens T w z) : mass q.glass = q.m :=
  q.k_rat.mass_face.trans q.codim

variable {p : Profile}

variable (T w z F) in
lemma crossing (hp : p.Basic) (hm : p.mu < w) :
    ∀ᶠ q in focus T w z F, ∀ᶠ n in atTop, block T w p n ⊔ q.k = ⊤ := by
  obtain ⟨L,hL⟩ := hp.compact
  filter_upwards [(tendsto_m T w z F).eventually_le_const (sub_pos.mpr hm)] with q hq
  obtain ⟨U,hU⟩ := q.lsc.compact
  filter_upwards [eventually_gt_atTop (L+U)] with n hn
  let r := p.right (low n)
  have hr : 0 ≤ r := (Profile.right_nonneg ..).mpr hp.nonneg
  have eq : r ⊔ q.p = r + q.p := by
    ext x
    change r x ⊔ q.p x = r x + q.p x
    by_cases h : r x = 0
    · rw [h, zero_add]; exact sup_eq_right.mpr (q.lsc.nonneg x)
    have e : q.p x = 0 := by
      by_contra h'
      have g := abs_le.mp (hL (x * (low n)⁻¹) (by simpa [r] using h))
      simp at g
      linarith only [g,abs_le.mp (hU x h'),hn]
    rw [e,add_zero]; exact sup_eq_left.mpr (hr x)
  have s := size_inf_add_size_sup (T.kernel w r) q.k
  rw [q.sz,← T.kernel_sup w hr q.lsc.nonneg,eq,T.size_kernel w hr,
    T.size_kernel w (add_nonneg hr q.lsc.nonneg),Profile.mu_add,
    show r.mu = p.mu from Profile.mu_right ..] at s
  rw [posPart_of_nonneg (sub_nonneg.mpr (by change p.mu + q.m ≤ w; linarith only [hq])),
    posPart_of_nonneg (sub_nonneg.mpr hm.le)] at s
  by_contra ne
  have lt := size_strictMono (lt_of_le_of_ne le_top ne)
  rw [size_top, ← mass, q.mass_obj] at lt
  linarith only [lt,s]

variable [H.Good A]

variable (T w z) in
lemma slots_bare {δ} (hp : p.Lsc) (hF : p.AtLevel F) (hd : 0 < δ) :
    ∀ᶠ q in focus T w z F, ∀ ε > 0, ∀ᶠ n in atTop, ∃ d : Depth A,
      z.R * (p.mu - δ) ≤ d.cost ∧ d.cost ≤ z.R * p.mu ∧ d.fee (block T w p n) q.k ≤ ε := by
  have ready : Ready (fun _ => (⊥ : Cut (T.obj w))) p z 0 := by
    intro G b _ _; rw [mul_zero]; exact (dirDist_eq_zero.mpr le_rfl).le
  filter_upwards [slots T w z hp hF Act.bot le_rfl ready hd] with q ⟨s⟩ ε he
  filter_upwards [s.cost, s.bare ε he] with n h g
  exact ⟨_, (le_div_iff₀' z.R_pos).mp h.1, (div_le_iff₀' z.R_pos).mp h.2, g⟩

variable (T w z) in
private lemma gain {δ} (hp : p.Lsc) (hF : p.AtLevel F) (hm : p.mu < w) (hd : 0 < δ) :
    ∀ᶠ q in focus T w z F, ∀ Y, Rational Y → q.k ≤ Y →
      (w - size Y) * (z.R * (p.mu - δ)) ≤ -cutDeg Y := by
  have cheap' : Cheap (block T w p) := by
    simpa only [lo_def, one_mul] using (Act.kernel T w hp.nonneg).cheap 1
  filter_upwards [crossing T w z F hp.toBasic hm, slots_bare T w z hp hF hd] with q cr s Y hy le
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨η,hη,r⟩ := shrink (2*z.R*p.mu+2) he
  obtain ⟨n,hB,⟨d,lo,hi,bare⟩,A',ha,dr,c⟩ :=
    (cr.and ((s η hη).and (cheap'.point hη))).exists
  let B := block T w p n
  have eq : dirDist B Y = w - size Y := by
    have e : B ⊔ Y = ⊤ := top_unique (hB.ge.trans (sup_le_sup_left le _))
    rw [dirDist_eq_size_sup_sub,e,size_top,← mass,q.mass_obj]
  have tra : dirDist B Y ≤ η + dirDist A' Y :=
    (dirDist_triangle ..).trans (add_le_add ((dirDist_le_dist ..).trans dr) le_rfl)
  have fee : d.fee A' Y ≤ η * d.cost + η :=
    (dirDist_triangle _ (d.sp B) _).trans (add_le_add
      ((d.fee_le ha.visible (cheap'.visible n)).trans (mul_le_mul_of_nonneg_right
        ((dirDist_le_dist ..).trans ((dist_comm ..).trans_le dr)) d.cost_nonneg))
      ((dirDist_mono le_rfl (d.sp_mono q.k_rat.visible hy.visible le)).trans bare))
  rw [← eq]
  refine (mul_le_mul_of_nonneg_left lo (dirDist_nonneg ..)).trans
    ((mul_le_mul_of_nonneg_right tra d.cost_nonneg).trans ?_)
  have bound := d.excess_le ha hy
  unfold Depth.excess at bound
  linarith only [r, fee, bound, (abs_le.mp c).1,
    cutDeg_nonpos (A' ⊓ Y), cutDeg_nonpos (A' ⊔ Y),
    mul_le_mul_of_nonneg_left hi hη.le]

omit [Shifts A] [T.Good] [H.Good A] in
private lemma chi_pull (q : Lens T w z) {Y : Cut q.glass} (hy : Rational Y) (b : ℝ) :
    cutChi (pullCut (faceπ q.k) Y) b = cutChi Y b + cutChi q.k b := by
  let π : T.obj w ⟶ q.glass := faceπ q.k
  have bot : pullCut π ⊥ = q.k := q.k_rat.pull_faceπ_bot
  have deg := (rational_bot _).cutDeg_pull_epi π
  rw [bot,cutDeg_bot,zero_add] at deg
  change cutChi (pullCut π Y) _ = _
  unfold cutChi
  rw [size_pullCut,pushCut_top_of_epi,top_inf_eq,bot,hy.cutDeg_pull_epi,deg]
  ring

omit [Shifts A] [T.Good] [H.Good A] in
lemma H0_glass {q : Lens T w z} {Y} (hy : Rational Y) (le : q.k ≤ Y) (b : ℝ) :
    cutChi Y b ≤ H0 q.glass b + cutChi q.k b := by
  have h := hy.push (faceπ q.k)
  have k := chi_pull q h b
  rw [pullCut_pushCut,q.k_rat.pull_faceπ_bot,sup_eq_right.mpr le] at k
  exact k.trans_le (add_le_add (h.le_H0 _) le_rfl)

variable (T w z F)

/-- There is eventually no mass below any strict lower bound. -/
lemma slopes {b : ℝ} (hb : b < z.R * w) : ∀ᶠ q in focus T w z F, SlopesGE q.glass b := by
  by_cases hw : 0 < w
  swap
  · exact Eventually.of_forall (fun q => (hw q.wp).elim)
  obtain ⟨t,ht,h⟩ := exists_between (max_lt hw ((div_lt_iff₀' z.R_pos).mpr hb))
  obtain ⟨p,hp,hF,rfl⟩ := exists_mass F ((le_max_left ..).trans ht.le)
  filter_upwards [gain T w z hp hF h (sub_pos.mpr ((le_max_right ..).trans_lt ht))] with q gain
  refine le_antisymm ?_ (H1_nonneg ..)
  unfold H1
  refine sub_nonpos.mpr (H0_le_cuts fun Y hy => ?_)
  have le : q.k ≤ pullCut (faceπ q.k) Y :=
    q.k_rat.pull_faceπ_bot.ge.trans (pullCut_mono _ bot_le)
  have c := gain _ (hy.pull _) le
  rw [sub_sub_cancel,mul_div_cancel₀ _ z.R_pos.ne'] at c
  have yp := chi_pull q hy (-b)
  unfold cutChi at yp
  rw [q.sz] at yp
  unfold cutChi H.chi
  rw [q.glass_mass,show deg q.glass = -cutDeg q.k from deg_face q.k]
  linarith only [c,yp]

lemma deviation_lim :
    Tendsto (fun q => deviation q.glass (z.R * w) / q.m) (focus T w z F) (𝓝 0) := by
  let c := z.R * w
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall
    (fun q => hb.trans_le (div_nonneg (deviation_nonneg ..) q.pos.le)), ?_⟩
  intro ε he
  have lt : c - ε/3 < c := sub_lt_self _ (by positivity)
  filter_upwards [slopes T w z F lt,(cost_lim T w z F).eventually
    (gt_mem_nhds (show c < c + ε/3 by linarith only [he]))]
    with q (h : H1 q.glass (-(c - ε/3)) = 0) (d : -cutDeg q.k / q.m < _)
  have le := H1_sub_H1_le q.glass (neg_le_neg lt.le)
  rw [h,q.glass_mass] at le
  have eq := H0_sub_H1 q.glass (-c)
  rw [H.chi,q.glass_mass,show deg q.glass = -cutDeg q.k from deg_face q.k] at eq
  change deviation _ c / _ < _
  rw [deviation,div_lt_iff₀ q.pos]
  linarith only [eq,le,(div_lt_iff₀ q.pos).mp d]

lemma focused {x : ℝ} (g : F.G) {B : ℕ → FreqBox}
    (hB : ThinBox x B) (hw : 0 < w) :
    Tendsto (fun n =>
      let P := (B n).pole (.single F g)
      deviation (face (T.cut w P)) (Real.exp x * w) / P.width)
      atTop (𝓝 0) := by
  obtain ⟨a,rfl⟩ := F.surjective_res g
  let z : TimeAxis := ⟨x, a⟩
  refine tendsto_iff_forall_eventually_mem.mpr fun S hS => ?_
  simpa only [kernel_pulse,FreqBox.width_pole_single,FreqBox.mu_pulse] using!
    pass_pulse (P := fun p => deviation (face (T.kernel w p)) (z.R * w) / p.mu ∈ S)
      ((deviation_lim T w z F).eventually hS) hw hB

end Lens

end BSD.P2.Tape.K10.Far

end OAI.NumberTheory.BirchSwinnertonDyer
