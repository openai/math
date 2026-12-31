module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.Scenery
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse

open scoped Names

open_stabilization_methods

/-!
# Solving on scenes

Finishes the `Scene` wrappers (plane sheets and far conic fans).
Uses short-haul transport at unit scale; on sheets near the vertex
we need additionally short-scale comparison with flat.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Rig.Pulse.PJ SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Pulse

open SmoothBranching.Ultra Matrix Filter Set SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.Cyl SmoothBranching.Rig.Zoom Bench SetUp
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "H" => Ten ℝ
local notation "X" => V 4
local notation "N" => V 3

namespace OnStage

private lemma ray_sq {v : N} (h : v ⬝ᵥ v = 1) : ray v ⬝ᵥ ray v = 2 := by
  rw [ray,tx_dot,h]
  norm_num

private lemma sheet_times {v : N} (h : v ⬝ᵥ v = 1) (x : X) :
    (sheet v).Times (sheetTime v) x := by
  refine .of_forall fun t => ?_
  change ((x + t • ray v) ⬝ᵥ ray v) / 2 = t + (x ⬝ᵥ ray v) / 2
  rw [add_dotProduct,smul_dotProduct,ray_sq h,smul_eq_mul]
  ring

private lemma sheet_rad {v : N} (h : v ⬝ᵥ v = 1) {x : X} {t : ℝ}
    (ht : t ∈ uIcc (-sheetTime v x) 0) :
    rad ((sheet v).flow x t) ≤ rad x := by
  apply le_of_sq_le_sq _ (rad_nonneg _)
  rw [rad_sq,rad_sq]
  change (x+t • ray v) ⬝ᵥ (x+t • ray v) ≤ _
  rw [add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_add,dotProduct_smul,
    dotProduct_smul,ray_sq h,dotProduct_comm (ray v) x]
  simp only [smul_eq_mul]
  have e : t * ((x ⬝ᵥ ray v)+t) ≤ 0 := by
    unfold sheetTime at ht
    rcases mem_uIcc.mp ht with ⟨a,b⟩ | ⟨b,a⟩
    · exact mul_nonpos_of_nonpos_of_nonneg b (by linarith)
    · exact mul_nonpos_of_nonneg_of_nonpos b (by linarith)
  linarith

private lemma sheet_R {v : N} (h : v ⬝ᵥ v = 1) {x : X} {t : ℝ}
    (ht : t ∈ uIcc (-sheetTime v x) 0) (r : ℝ) :
    R r ((sheet v).flow x t) ≤ R r x := by
  apply le_of_sq_le_sq _ ((rad_nonneg x).trans (rad_le_R r x))
  rw [R_sq,R_sq]
  exact add_le_add le_rfl (pow_le_pow_left₀ (rad_nonneg _) (sheet_rad h ht) _)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {p : Hy P} {z : Hy X}

private lemma sheet_terms {b : Budget} {l : Hy ℝ} {w : Hy (P → N)}
    (hw : AllJetAt b 1 w p) (hz : ‖z‖ ≲[b] l) :
    Cell b l l (fun q => Profile.U (w q)) p z ∧
      Cell b l l (fun q => sheetTime (w q)) p z := by
  have j := Cell.first (l := l) hw z
  constructor
  · unfold Profile.U
    pjet [j,hz,jet_snd_zero (E := X) b p]
  · unfold sheetTime ray
    pjet [j,hz,jet_snd_zero (E := X) b p]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
private def screen (n : P → N) (q : P) := sheet (dir (n q))
private def clock (n : P → N) (q : P) := sheetTime (dir (n q))

section
variable [Zoom] [Depth] [Bench]

section Sheets

variable {a : Hy Lot} {t : Hy Seat} {n : Hy (P → N)}

private lemma pair {l : Hy ℝ} (h : StageSheet a t n p z) (hz : ‖z‖ ≲[subp] l)
    (hs : Sturdy subp l 1 (sheetCo n a t) p z) :
    RideCell subp l 1 1 (screen n) (sheetCo n a t) p z ∧
      Cell subp l l (clock n) p z :=
  ⟨⟨hs,h.ride,Cell.first h.w z,(sheet_terms h.w hz).1,Cell.const (by ugrow []),
      show 1 ≲[subp] 1 by ugrow []⟩,(sheet_terms h.w hz).2⟩

private lemma static
    [Gravity.API] [CovarianceAPI] [Calibrated]
    (h : StageSheet a t n p z)
    {data : Hy (P → H)} {A : Hy ℝ} (hd : AllJetAt subp A data p) :
    Cell subp (R r z) (A * recoil (R r z) / R r z)
      (fun q => TOp (sheetCo n a t q) (Profile.U (dir (n q))) (fun _ => data q)) p z := by
  unfold TOp
  simp only [pd_const,mulVec_zero,Finset.sum_const_zero,zero_add]
  pjet [h.waver.sheet_sublead h.w,Cell.first (l := R r z) hd z]

private lemma pair_both (h : StageSheet a t n p z) :
    RideBoth (seats a) (fun _ => screen n) (sheetCo n a) t p z ∧
      Both (seats a) (fun _ => clock n) t p z := by
  have w : Both (seats a) (fun _ q _ => dir (n q)) t p z :=
    Both.first (.fixed fun i => (h.w i).cd) z
  have x := (Arrives.id (K := seats a) (t := t) (x := (p,z))).snd
  exact ⟨⟨h.mem,h.ride,h.both,w,w.wick_map.dot x,Arrives.constant 1⟩,
    (x.dot w.ray_map).quotient (.constant 2) (.of_forall two_ne_zero)⟩

private lemma fine (h : StageSheet a t n p z) :
    RideCell subp (R r z) 1 1 (screen n) (sheetCo n a t) p z ∧
      Cell subp (R r z) (R r z) (clock n) p z :=
  pair h (by ugrow [reach r z]) h.waver.toSturdy

variable [Early] [Slow] [Brief]

private lemma coarse (gz : Ev (z ∈ nook)) (h : StageSheet a t n p z) :
    RideCell subp 1 1 1 (screen n) (sheetCo n a t) p z ∧
      Cell subp 1 1 (clock n) p z :=
  pair h (by ugrow [reach r z,nook_R gz]) h.sturdy

variable [Gravity.API] [CovarianceAPI] [Calibrated]

private lemma twist (gz : Ev (z ∈ nook)) (h : StageSheet a t n p z)
    {l : Hy ℝ} (hl : Ev (0 < l)) (u : l ≲[subp] 1) (v : R r z ≲[subp] l) :
    Cell subp l (recoil l / l) (fun q => (screen n q).twist (sheetCo n a t q)) p z := by
  have j := Cell.unit.mp (coarse gz h).1.twist
  have e := (fine h).1.sheet_twist h.waver h.w
  have b : recoil (R r z) / R r z ≲[subp] recoil l / l := by
    by_cases w : weak = true
    · simp only [recoil,ite_eq_left w]
      ugrow [hl,v,positive_R r_pos z]
    · simp only [recoil,ite_eq_right w]
      ugrow [hl,positive_R r_pos z]
  refine cell_gain j u (by ugrow [hl,recoil_bounds hl u]) ?_
  exact (e.mono b).probe (u := fun q => q) (v := fun _ => z) (positive_R r_pos z)
    (.of_forall rfl) (.of_forall rfl) (jet_center subp p)
    (by simp only [sub_self]; exact .zero)

private lemma angle
    (hg : ∀ y : Hy X, Ev (y ∈ nook) → StageSheet a t n p y)
    (h : Route subp (screen n) (sheetCo n a t) (clock n) (fun _ => 1) p nook)
    (hz : Ev (z ∈ nook)) :
    Cell subp (R r z) (recoil (R r z))
      (fun q => (screen n q).angle (sheetCo n a t q) (clock n q)) p z := by
  obtain ⟨f,c⟩ := fine (hg _ hz)
  have d := positive_R r_pos z
  unfold Front.angle
  refine (cell_along (A := recoil (R r z) / R r z) d f.w c ?_).mono (by ugrow [d])
  intro s e
  have k := h.inside hz e
  apply twist k (hg _ k) d (nook_R hz)
  have v : Ev (R r ((screen n p).flow z s) ≤ R r z) :=
    (f.unit.and e).mono fun t => sheet_R t.1 t.2 r
  ugrow [v,positive_R r_pos ((screen n p).flow z s)]

private lemma onSheet
    (hg : ∀ y : Hy X, Ev (y ∈ nook) → StageSheet a t n p y)
    (hz : Ev (z ∈ nook)) :
    OnSheet a t n p z := by
  have m := hg _ hz
  obtain ⟨f,c⟩ := fine m
  have w := f.unit
  have box : Ev (PathBox (screen n p) (clock n p) nook) :=
    w.mono fun e _ g _ s => (sheet_rad e s).trans_lt g
  have h : Route subp (screen n) (sheetCo n a t) (clock n) (fun _ => 1) p nook :=
    ⟨box,fun e => (coarse e (hg _ e)).1,fun e => (coarse e (hg _ e)).2,
     fun _ => w.mono fun e => sheet_times e _⟩
  have j : Sailing (seats a) (fun _ => screen n) (sheetCo n a) (fun _ => clock n) t p nook :=
    ⟨box, fun e => (pair_both (hg _ e)).1,fun e => (pair_both (hg _ e)).2⟩
  refine ⟨m.sturdy,m.ride,m.both,m.waver.change,m.waver.one,static m,?_,?_,
    fun hd => j.start hz hd,fun hd => j.send hz hd⟩
  · intro data A hd
    refine ⟨(Cell.unit.mp (h.start hz hd)).mono (by ugrow []), ?_, h.start_exact hz hd⟩
    unfold sheetStart
    simp only [Front.start_eq]
    exact f.sheet_play m.waver ((h.angle hz).shrink (.of_forall one_pos) (nook_R hz))
      (angle hg h hz) (Cell.first hd z)
  · intro g A hq
    have k (y : Hy X) (e : Ev (y ∈ nook)) : Cell subp 1 (A / 1^3) g p y :=
      (Cell.unit.mpr (hq y e)).mono (by ugrow [])
    obtain ⟨s,d⟩ := h.send hz k
    exact ⟨(Cell.unit.mp s).mono (by ugrow []),
      (h.send_short hz (nook_R hz) f c k).mono (by ugrow []),d⟩

lemma sheets (ha : Sweep a) (ht : Ev (t ∈ seats a))
    (hn : AllJetAt subp 1 n p) (hm : Ev (n p ∈ bearings)) :
    Sheets a t n p :=
  ⟨onSheet (fun _ => sheet_scene ha ht hn hm), sheet_bridge ha ht hn hm⟩

end Sheets

end
end OnStage

lemma fan_flow_radius {h : Half} {x : X} (hx : 0 < ρ x) {t : ℝ}
    (ht : 0 ≤ ρ x + h.sign * t) :
    ρ ((fan h).flow x t) = ρ x + h.sign * t := by
  rw [fan_flow,ρ_put ht (rad_bearing h hx)]

lemma fan_times {h : Half} {x : X} (hx : 0 < ρ x) (base : ℝ → N → ℝ) :
    (fan h).Times (fun y => h.sign * (ρ y - base (s h y) (bearing h y))) x := by
  have c : ContinuousAt (fun t => ρ x + h.sign*t) 0 := by fun_prop
  refine (c.eventually (lt_mem_nhds (a := 0) (by simpa))).mono fun t ht => ?_
  have r := rad_bearing h hx
  dsimp only
  rw [fan_flow,ρ_put ht.le r,s_put ht.le r,bearing_put ht r]
  cases h <;> simp <;> ring

lemma fan_span {h : Half} {u v t : ℝ} (hu : u ≤ v)
    (ht : t ∈ uIcc (-(h.sign*(v-u))) 0) :
    u ≤ v + h.sign * t ∧ v + h.sign * t ≤ v := by
  rcases mem_uIcc.mp ht with ⟨a,b⟩ | ⟨b,a⟩ <;>
    cases h <;> simp at a ⊢ <;> constructor <;> linarith

section
variable [Zoom] [Depth] [Bench]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {a : Hy Lot} {t : Hy Seat} {h : Hy Half} {z : Hy X}

lemma OnPatch.fan_both (hx : OnPatch a t z) (ht : Ev (t ∈ seats a))
    (hc : Ev (OnCone h r z)) (p : Hy P) :
    RideBoth (seats a) (fun _ _ => fan h) (fun u _ => cloth a u) t p z :=
  ⟨ht,hx.ride hc,Both.second hx.arrives p,
   Both.second (.fixed fun _ => hc.mono fun c => smooth_bearing _ c.pos) p,
   Both.second (.fixed fun _ => hc.mono fun c => smooth_s _ c.pos) p,
   Both.second (.fixed fun _ => hc.mono fun c => smooth_ρ c.pos) p⟩

lemma OnPatch.fan_cell [Early] (hx : OnPatch a t z)
    (hc : Ev (OnCone h r z)) {l : Hy ℝ}
    (hl : Ev (0 < l)) (he : R r z ≐[subp] l) (p : Hy P) :
    RideCell subp l (tail r z) l (fun _ => fan h) (fun _ => cloth a t) p z := by
  have hp := positive_R r_pos z
  refine ⟨(hx.sturdy p).shrink hl he.2,hx.ride hc,?_,?_,?_,?_⟩
  · exact Cell.second ((reg_bearing _ r_pos hc).shrink hp he.2) p
  · exact Cell.second (((reg_s _ r_pos hc).shrink hp he.2).mono he.1) p
  · exact Cell.second (((reg_ρ _ r_pos hc).shrink hp he.2).mono he.1) p
  · change l ≲[subp] ρ z
    ugrow [he,cone_sizes r_pos hc]

namespace OnStage

variable [Early] [Slow]

omit [Bench] in
private lemma station :
    Ev (0 < stationRadius ∧ 0 < r ∧ r ≤ stationRadius/100) ∧
      stationRadius ≐[subp] 1 := by
  unfold stationRadius
  ugrow [r_tick,b_tick,η_tick]

private lemma far_small (hz : Ev (z ∈ farHalf a t h)) :
    Ev (16 * soft r (s h z) < stationRadius) := by
  filter_upwards [hz,station.1] with i e g
  have v := soft_le r (s h z)
  rw [abs_of_pos g.2.1] at v
  linarith [e.2.2]

private lemma cone_far (hz : Ev (z ∈ farHalf a t h)) : Ev (OnCone h r z) :=
  ((far_small hz).and hz).mono fun e => e.1.trans_le e.2.2.1

private lemma path_far (hz : Ev (z ∈ farHalf a t h)) :
    Ev (∀ y ∈ farPath h z,
      y ∈ farHalf a t h ∧ bearing h y = bearing h z ∧ ρ y ≤ ρ z ∧ s h y = s h z) := by
  filter_upwards [hz,station.1,far_small hz,cone_far hz] with i e p g c
  rintro _ ⟨v,⟨lo,hi⟩,rfl⟩
  have vp := p.1.trans_le lo
  have w := c.unit
  have rect : Rectangular r (patchSet a t) := Tube.rectangular _ _
  have j := rect.step e.1 c le_rfl hi (g.trans_le lo)
  have r1 := ρ_put (h := h) (u := s h z) vp.le w
  have s1 := s_put (h := h) (u := s h z) vp.le w
  unfold atRadius
  exact ⟨⟨j.1,lo.trans_eq r1.symm, by rw [s1]; exact e.2.2⟩,
    bearing_put vp w,r1.trans_le hi,s1⟩

omit [Early] [Slow] in
private lemma path_here (hz : Ev (z ∈ farHalf a t h)) : Ev (z ∈ farPath h z) :=
  hz.mono fun e => ⟨_,⟨e.2.1,le_rfl⟩,put_s _ _⟩

private lemma path_box (hz : Ev (z ∈ farHalf a t h)) :
    Ev (PathBox (fan h) (fanTime h) (farPath h z)) := by
  filter_upwards [path_far hz] with i g
  intro y hy s hs
  obtain ⟨m,w,v,e⟩ := g y hy
  obtain ⟨lo,hi⟩ := fan_span (h := h) m.2.1 hs
  rw [fan_flow,e,w]
  exact ⟨_,⟨lo,hi.trans v⟩,rfl⟩

variable [Brief]

private lemma scale_far (hz : Ev (z ∈ farHalf a t h)) : R r z ≐[subp] 1 := by
  have f : Ev (stationRadius ≤ ρ z) := hz.mono fun e => e.2.1
  exact ⟨Ω_R (hz.mono fun e => e.1),by ugrow [station,f,cone_sizes r_pos (cone_far hz)]⟩

private lemma time_far (hz : Ev (z ∈ farHalf a t h)) :
    RoundAt subp 1 1 (fanTime h) z := by
  have e := scale_far hz
  have j := (reg_ρ subp r_pos (cone_far hz)).shrink (positive_R r_pos z) e.2
  unfold fanTime
  pjet [j,sign_size h,station.2,e]

lemma far [Calibrated] [Gravity.API]
    (ha : Sweep a) (ht : Ev (t ∈ seats a)) (hz : Ev (z ∈ farHalf a t h)) :
    FansFar a t h z := by
  have patch {y : Hy X} (e : Ev (y ∈ farHalf a t h)) :=
    patch_scene ha ht (e.mono fun g => g.1)
  have here := path_here hz
  have belongs {y : Hy X} (e : Ev (y ∈ farPath h z)) : Ev (y ∈ farHalf a t h) :=
    ((path_far hz).and e).mono fun g => (g.1 _ g.2).1
  refine ⟨patch hz,cone_far hz,scale_far hz,path_far hz,?_,?_⟩
  · intro P _ _ p q A hq
    have k : Route subp (fun _ => fan h) (fun _ => cloth a t) (fun _ => fanTime h)
        (tail r) p (farPath h z) :=
      ⟨path_box hz,
       fun e => (patch (belongs e)).fan_cell (cone_far (belongs e)) (.of_forall one_pos)
         (scale_far (belongs e)) p,
       fun e => Cell.second (time_far (belongs e)) p,
       fun e => (cone_far (belongs e)).mono fun c =>
         fan_times c.pos (fun _ _ => stationRadius)⟩
    obtain ⟨v,g⟩ := k.send here (fun y e => Cell.unit.mpr (hq y e))
    exact ⟨Cell.unit.mp v,g⟩
  · intro P _ _ p q hq
    have k : Sailing (seats a) (fun _ _ => fan h) (fun u _ => cloth a u)
        (fun _ _ => fanTime h) t p (farPath h z) :=
      ⟨path_box hz,
       fun e => (patch (belongs e)).fan_both ht (cone_far (belongs e)) p,
       fun e => Both.second (.fixed ((time_far (belongs e)).cd (.of_forall one_pos))) p⟩
    exact k.send here hq

end OnStage

end

theorem makeSceneTheory [Calibrated] [Gravity.API] [CovarianceAPI] : SceneTheory where
  scene_patch := fun ha => fun ht => fun hz => patch_scene ha ht hz
  scene_sheets := fun ha => fun ht => fun hn hm => OnStage.sheets ha ht hn hm
  scene_far := fun ha => fun ht => fun hz => OnStage.far ha ht hz

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Pulse.makeSceneTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse
