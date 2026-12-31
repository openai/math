module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.High.Adapter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.TravelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Film
import Mathlib.Tactic.ScopedNS
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Evolution.ManODEEvolution
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Calendar ray test proof

The geometry discount is formulated using short-gap errors against exact rays,
arbitrarily small in log powers. Here we give:

* A variation-of-constants argument for tracks with right derivatives.
* Passage to fixed (level-standard) log powers in the kick tolerance,
  given the desired loss.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.High

set_option autoImplicit false

noncomputable section

open scoped FilterAll RealArith Ultra.Grow

open CPU Set Filter Bichar Ultra Param
open scoped Topology

local notation "b" => Budget.level YY
local notation "lb" => Budget.poly YY L

/-! ## Integration of right increments -/

private theorem pe_nn {M : ℝ} (hM : 0 ≤ M) (e f : Phase) : 0 ≤ phaseErr M e f :=
  add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) hM)

private theorem pe_symm (M : ℝ) (e f : Phase) : phaseErr M e f = phaseErr M f e := by
  unfold phaseErr
  rw [norm_sub_rev e.1, norm_sub_rev e.2]

private theorem integrate {M K a z : ℝ} {f : ℝ → Phase}
    (hM : 0 < M) (fc : ContinuousOn f (Icc a z))
    (h : ∀ x ∈ Ico a z, ∀ᶠ y in 𝓝[>] x, phaseErr M (f x) (f y) ≤ K * (y - x))
    {u v : ℝ} (hu : u ∈ Icc a z) (hv : v ∈ Icc a z) :
    phaseErr M (f u) (f v) ≤ K * |v - u| := by
  wlog huv : u ≤ v generalizing u v
  · rw [pe_symm, abs_sub_comm]
    exact this hv hu (le_of_not_ge huv)
  rw [abs_of_nonneg (sub_nonneg.mpr huv)]
  let s := {x | phaseErr M (f u) (f x) ≤ K * (x - u)}
  have hc : IsClosed (s ∩ Icc u v) := by
    have c := fc.mono (Icc_subset_Icc hu.1 hv.2)
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le
      (((continuousOn_const.sub c.fst).norm).add
        ((continuousOn_const.sub c.snd).norm.div_const M))
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  refine hc.Icc_subset_of_forall_mem_nhdsWithin (by simp [s, phaseErr]) ?_ ⟨huv, le_rfl⟩
  rintro x ⟨hx, hx'⟩
  filter_upwards [h x ⟨hu.1.trans hx'.1, hx'.2.trans_le hv.2⟩] with y hy
  calc
    phaseErr M (f u) (f y)
        ≤ phaseErr M (f u) (f x) + phaseErr M (f x) (f y) := by
          unfold phaseErr
          rw [add_add_add_comm _ (_ / M), ← add_div]
          exact add_le_add (norm_sub_le_norm_sub_add_norm_sub ..)
            (div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub ..) hM.le)
    _ ≤ K * (x - u) + K * (y - x) := add_le_add hx hy
    _ = _ := by ring

private theorem right {x δ : ℝ} {f : ℝ → V 3} {d : V 3}
    (h : HasDerivWithinAt f d (Ici x) x) (hz : f x = 0) (hd : ‖d‖ < δ) :
    ∀ᶠ y in 𝓝[>] x, ‖f y‖ ≤ (y - x) * δ := by
  have e := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (h.mono Ioi_subset_Ici_self)
  filter_upwards [e.norm.eventually (gt_mem_nhds hd), self_mem_nhdsWithin] with y hy hxy
  change ‖slope f x y‖ < _ at hy
  have p := sub_pos.mpr (show x < y from hxy)
  rw [slope_def_module, hz, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr p),
    inv_mul_lt_iff₀ p] at hy
  exact hy.le

private theorem launch {J : Set (V 4)} {g : Met} {s t δ x : ℝ} {f : CPU.Track}
    (hf : Track J g δ s t (fun r => (f r).1) (fun r => (f r).2))
    (p : 0 < δ) (hx : x ∈ Ico s t) (h : Lives g x (f x) x) :
    ∀ᶠ y in 𝓝[>] x, phaseErr (f.freq y) (f y) (ray g x (f x) y) ≤ 6 * δ * (y - x) := by
  let R := ray g x (f x)
  have re : R x = f x := (rays g).flow_self ..
  have de : HasDerivAt R (field g (x, f x)) x := by
    have d : HasDerivAt R (field g (x, R x)) x := h.deriv
    rwa [re] at d
  have d₁ : HasDerivAt _ (field g (x, f x)).1 x := de.fst
  have d₂ : HasDerivAt _ (field g (x, f x)).2 x := de.snd
  obtain ⟨v, dv, ev⟩ := hf.vel _ hx
  obtain ⟨w, dw, ew⟩ := hf.force _ hx
  have pf : 0 < f.freq x := norm_pos_iff.mpr (hf.nz _ (Ico_subset_Icc_self hx))
  have h₁ := right (dv.sub d₁.hasDerivWithinAt) (by simp [re])
    (ev.trans_lt (lt_add_of_pos_right _ p))
  have h₂ := right (dw.sub d₂.hasDerivWithinAt) (by simp [re])
    (ew.trans_lt (lt_add_of_pos_right _ (mul_pos p pf)))
  have c : ContinuousWithinAt f.freq (Ioi x) x :=
    dw.continuousWithinAt.norm.mono Ioi_subset_Ici_self
  filter_upwards [h₁, h₂, c.eventually (lt_mem_nhds (half_lt_self pf)), self_mem_nhdsWithin]
    with y e₁ e₂ ef hxy
  change f.freq x / 2 < f.freq y at ef
  have p' := mul_pos p (sub_pos.mpr (show x < y from hxy))
  rw [show 6 * δ * (y - x) = (y - x) * (δ + δ) + 4 * δ * (y - x) by ring]
  refine add_le_add e₁ ((div_le_iff₀ ((half_pos pf).trans ef)).mpr (e₂.trans ?_))
  change (y - x) * (δ * f.freq x + δ * f.freq x) ≤ _
  rarith [ef * p']

private theorem perturb {J : Set (V 4)} {g : Met} {s t δ a z M K : ℝ} {f : CPU.Track}
    (hf : Track J g δ s t (fun r => (f r).1) (fun r => (f r).2))
    (p : 0 < δ) (sa : s ≤ a) (zt : z ≤ t)
    (life : ∀ x ∈ Icc a z, ∀ y ∈ Icc a z, Lives g x (f x) y)
    (pK : 0 < K)
    (lip : ∀ x ∈ Icc a z, ∀ y ∈ Icc a z, ∀ e : Phase, e.2 ≠ 0 →
      phaseErr (f.freq x) (ray g x (f x) y) (ray g x e y)
        ≤ K * phaseErr (f.freq x) (f x) e)
    (pM : 0 < M)
    (hM : ∀ x ∈ Icc a z, f.freq x ≤ M)
    {u v : ℝ} (hu : u ∈ Icc a z) (hv : v ∈ Icc a z) :
    phaseErr M (ray g u (f u) v) (f v) ≤ (K * (6 * δ)) * |v - u| := by
  have sub := Icc_subset_Icc sa zt
  suffices phaseErr M (ray g u (f u) v) (ray g v (f v) v) ≤ _ by
    rwa [show ray g v (f v) v = _ from (rays g).flow_self ..] at this
  refine integrate (f := fun x => ray g x (f x) v) pM ?_ ?_ hu hv
  · have fc : ContinuousOn f (Icc a z) :=
      (hf.continuous_y.prodMk hf.continuous_p).mono sub
    intro x hx
    exact ContinuousAt.comp_continuousWithinAt (f := fun y => (y, f y, v))
      ((good g).continuousAt_flowMap (life x hx v hv))
      (continuousWithinAt_id.prodMk ((fc x hx).prodMk continuousWithinAt_const))
  intro x hx'
  have hx := Ico_subset_Icc_self hx'
  filter_upwards [launch hf p ⟨sa.trans hx'.1, hx'.2.trans_le zt⟩ (life x hx x hx),
    Ioc_mem_nhdsGT hx'.2] with y hy hy'
  have hy'' : y ∈ Icc a z := ⟨hx'.1.trans hy'.1.le, hy'.2⟩
  have h := life x hx y hy''
  rw [← h.comp (life x hx v hv), pe_symm, mul_assoc K]
  refine le_trans ?_ ((lip y hy'' v hv _ h.finish.2).trans
    (mul_le_mul_of_nonneg_left hy pK.le))
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (norm_nonneg _)
    (norm_pos_iff.mpr (hf.nz _ (sub hy''))) (hM y hy''))

/-! ## Kicks on short intervals -/

private theorem gap {x y a z : Hy ℝ} (hx : Ev (x ∈ Icc a z)) (hy : Ev (y ∈ Icc a z)) :
    y - x ≲[b] z - a :=
  (b).of_bound (.of_abs_le (filter_all _ =>
    (abs_le.mpr ⟨by rw [neg_sub]; exact sub_le_sub (¡hy).1 (¡hx).2,
      sub_le_sub (¡hy).2 (¡hx).1⟩).trans (le_abs_self (z-a))))

private theorem kick [Scale] {J : Hy (Set (V 4))} {g : Hy Met} {s t δ : Hy ℝ} {f : Hy CPU.Track}
    (m : Medium s g)
    (hf : Ev (Track J g δ s t (fun r => (f r).1) (fun r => (f r).2)))
    (hp : Ev (0 < δ)) (tiny : δ ≺[lb] 1) (dur : t - s ≲[b] L) :
    SlowBeat g s t f := by
  intro u v hu hv d
  let a : Hy ℝ := min u v
  let z : Hy ℝ := max u v
  have sub : Ev (Icc a z ⊆ Icc s t) := filter_all _ => uIcc_subset_Icc ¡hu ¡hv
  have ua : Ev (u ∈ Icc a z) := .of_forall left_mem_uIcc
  have va : Ev (v ∈ Icc a z) := .of_forall right_mem_uIcc
  have sa : Ev (s ≤ a) := filter_all _ => le_min (¡hu).1 (¡hv).1
  have zt : Ev (z ≤ t) := filter_all _ => max_le (¡hu).2 (¡hv).2
  have gap' {x y : Hy ℝ} (hx : Ev (x ∈ Icc a z)) (hy : Ev (y ∈ Icc a z)) :
      y - x ≲[b] 1 := by
    have e : Ev (z - a = |v-u|) := .of_forall (max_sub_min_eq_abs u v)
    ugrow [gap hx hy, e, d]
  have near {x : Hy ℝ} (hx : Ev (x ∈ Icc a z)) : NearTime s x :=
    (gap (x := s) (hf.mono fun h => left_mem_Icc.mpr h.ord)
      (filter_all _ => (¡sub) ¡hx)).trans dur
  have nz {x : Hy ℝ} (hx : Ev (x ∈ Icc a z)) : Ev ((f x).2 ≠ 0) :=
    filter_all _ => (¡hf).nz _ ((¡sub) ¡hx)
  have pos {x : Hy ℝ} (hx : Ev (x ∈ Icc a z)) : Ev (0 < f.freq x) :=
    (nz hx).mono fun h => norm_pos_iff.mpr h
  have life : Ev (∀ x ∈ Icc a z, ∀ y ∈ Icc a z, Lives g x (f x) y) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx => ev_forall.mpr fun _ => ev_imp.mpr fun hy =>
    m.lives (near hx) (near hy) (nz hx)
  have lip : Ev (∀ x ∈ Icc a z, ∀ y ∈ Icc a z, ∀ e : Phase, e.2 ≠ 0 →
      phaseErr (f.freq x) (ray g x (f x) y) (ray g x e y)
        ≤ L * phaseErr (f.freq x) (f x) e) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_forall.mpr fun y =>
      ev_imp.mpr fun hy => ev_forall.mpr fun e => ev_imp.mpr fun he => ?_
    have h := m.lip_ray (near hx) (gap' hx hy) (gap' hx hy) (gap' hx hx) (nz hx) he
    simp only [sub_self, abs_zero, zero_add] at h
    have r : Ev (0 ≤ phaseErr (f.freq x) (f x) e) :=
      filter_all _ => pe_nn (¡(pos hx)).le _ _
    unfold CPU.Track.freq at *
    ugrow [r, m.ok.one_strict_L, m.ok.L_pos, h]
  have max_exists : Ev (∃ x ∈ Icc a z, ∀ y ∈ Icc a z, f.freq y ≤ f.freq x) :=
    filter_all _ =>
      isCompact_Icc.exists_isMaxOn ⟨_, ¡ua⟩ ((¡hf).continuous_p.norm.mono ¡sub)
  obtain ⟨x, hx⟩ := ev_exists.mp max_exists
  obtain ⟨xa, mx⟩ := ev_and.mp hx
  have lev := Budget.level_le_poly YY L
  have err {y : Hy ℝ} (ya : Ev (y ∈ Icc a z)) :
      phaseErr (f.freq x) (ray g u (f u) y) (f y) ≺[lb] 1 := by
    have h : Ev (phaseErr (f.freq x) (ray g u (f u) y) (f y) ≤ L * (6 * δ) * |y-u|) :=
      filter_all _ => perturb ¡hf ¡hp ¡sa ¡zt ¡life ¡(m.ok.L_pos) ¡lip ¡(pos xa) ¡mx ¡ua ¡ya
    have p : Ev (0 ≤ phaseErr (f.freq x) (ray g u (f u) y) (f y)) :=
      filter_all _ => pe_nn (¡(pos xa)).le _ _
    ugrow [h, p, lev, gap' ua ya, tiny, m.ok.hugeL.same_poly]
  have peak : f.freq x ≲[lb] f.freq u := by
    have r : Ev (f.freq x ≤ ‖(ray g u (f u) x).2‖ + ‖(ray g u (f u) x).2 - (f x).2‖) :=
      .of_forall (by intro; rw [← sub_le_iff_le_add']; rw [norm_sub_rev]; exact norm_sub_norm_le ..)
    have e := err xa
    unfold phaseErr at e
    unfold CPU.Track.freq at *
    ugrow [r, e, pos xa, lev, m.freq (near ua) (gap' ua xa) (nz ua)]
  have e := err va
  unfold CPU.Track.err
  unfold phaseErr at *
  unfold CPU.Track.freq at *
  ugrow [peak, pos xa, pos ua, e]

/-! ## All windows -/

variable [Clock] [Drum] [ClockOK]

private theorem adapter {P T : Hy ℝ}
    (ps : Std YY P) (ts : Std YY T) (pp : Ev (0 < P)) (tp : Ev (0 < T))
    (med : ∀ [Scale] {s : Hy ℝ}, Alive s → Medium s g₀)
    (rate : ∀ [Scale] {s t : Hy ℝ} {f : Hy CPU.Track},
      Alive s → Travels g₀ s t f →
      (f.freq t ≲[lb] f.freq s) ∧
      f.freq t ≲[sub] f.freq s * (hh ^ (-P) * Real.exp (-(t-s)/(2*T)))) :
    TestAPI := by
  let κ : Hy ℝ := (4*T)⁻¹
  let C : Hy ℝ := 4*T*(P+1)
  have cs : Std YY C := ts.map₂ ps (fun t p => 4*t*(p+1))
  refine ⟨κ, C, ts.map (fun t => (4*t)⁻¹), cs, ?_, ?_⟩
  · filter_upwards [pp, tp] with i hp ht
    unfold κ C
    constructor <;> positivity
  intro η ηs ηp
  -- Underspill.
  let Good : Hy (ℕ → Prop) := fun n =>
    ∀ t, Param.Y ≤ yr t →
      Test (cyl 0.131 (t - logTime (hc t) ^ 6) (t + logTime (hc t)))
        g₀ (hc t) κ C (n+1) η
  suffices ∃ n : Hy ℕ, Std YY n ∧ Ev (Good n) by
    obtain ⟨n, ns, h⟩ := this
    exact ⟨n+1, ns.map (fun n => (n:ℝ)+1), .of_forall (by intro; positivity),
      fun t => ev_imp.mp (ev_forall.mp h t)⟩
  by_contra! bad
  obtain ⟨n, -, ns, e⟩ := std_overspill (k := YY) (fun n => ¬Good n)
    (fun n h => ev_not.mpr (bad n h))
  apply ev_not.mp e
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  let : Scale := ⟨hc z⟩
  have az : Alive z := Late.alive (late_Y.mono hz)
  have ok := az.ok
  change Ev (Test (cyl _ (z - L ^ 6) (z + L)) g₀ hh κ C (n+1) η)
  let δ : Hy ℝ := L ^ (-((n:ℝ)+1))
  have δp : Ev (0 < δ) := ok.L_pos.mono fun p => Real.rpow_pos_of_pos p _
  have δt : δ ≺[lb] 1 := by
    refine ok.hugeL.strict_poly_iff.mpr fun d ds => ?_
    filter_upwards [ok.hugeL.one_lt, δp, (huge_natCast_iff.mpr ns) d ds] with i lp p lt
    rw [abs_of_pos p, abs_one]
    unfold δ
    rw [← Real.rpow_add (one_pos.trans lp)]
    exact Real.rpow_lt_one_of_one_lt_of_neg lp (by rarith [lt])
  unfold Test
  refine ev_forall.mpr fun s => ev_forall.mpr fun t => ev_forall.mpr fun y =>
    ev_forall.mpr fun q => ev_imp.mpr fun hf => ev_imp.mpr fun dur => ev_and.mpr ?_
  let f : Hy CPU.Track := fun x => (y x, q x)
  have dur' : t - s ≲[b] L := by
    have p : Ev (0 ≤ t - s) := hf.mono fun h => sub_nonneg.mpr h.ord
    change Ev (t - s ≤ C * L) at dur
    ugrow [p, dur, cs.level_bound]
  have al : Alive s := by
    have h : Ev (-L ^ 6 ≤ s - z ∧ s - z ≤ L) := by
      filter_upwards [hf] with i hf
      obtain ⟨l, r⟩ := (hf.mem _ (left_mem_Icc.mpr hf.ord)).2
      change _ ≤ s at l
      change s ≤ _ at r
      constructor <;> rarith [l, r]
    exact az.shift (by ugrow [h, ok.L_sub, sub_le_powb])
  have tr : Travels g₀ s t f := by
    refine ⟨?_, dur', kick (med al) hf δp δt dur'⟩
    filter_upwards [hf] with i hf
    refine ⟨hf.ord, fun x hx => ⟨hf.nz x hx, ?_⟩⟩
    have r := (hf.mem _ hx).1
    rw [sp_tx] at r
    exact r.trans (by norm_num)
  obtain ⟨weak, strong⟩ := rate al tr
  have p := tr.follows.pos tr.left
  constructor
  · change Ev (f.freq t ≤ hh ^ (-η / 8) * f.freq s)
    have e := ok.strict_rpow (ηs.map (· / 8))
      (ηp.mono fun h => div_pos h.1 (by norm_num))
    ugrow [p, e, weak, show lb ≤ sub from ok.huge.poly_log_le, ok.pos]
  · refine ev_imp.mpr fun he => ?_
    change Ev (f.freq t ≤ hh ^ (κ * C) * f.freq s)
    have e : Ev (Real.exp (-(t-s)/(2*T)) = hh ^ (κ*C + P + 1)) := by
      filter_upwards [ok.pos, he, tp] with i pos he tp
      rw [he, Real.rpow_def_of_pos pos, logTime, Real.log_inv]
      unfold κ C
      congr 1
      field_simp
      ring
    ugrow [p, e, strong, ok.pos, ok.strict]

open CPU.Ch

public theorem makeTestAPI [Built] [BuiltOK] [Geo.TravelAPI]
    [Gait] [Master] [Soundstage] : TestAPI := by
  refine adapter (P := Geo.penalty) (T := Splan) ?_ ?_ ?_ ?_
    (fun h => (art_lc h).medium) ?_
  · exact BuiltOK.std_layout.map (fun u => (u.toCircuit.nodes.card + 10 : ℝ))
  · exact ((std_giant (k := 2000) (by decide)).map
      (fun u => ((u+1 : ℕ) : ℝ) - 0.2)).mono (by decide)
  · exact .of_forall (by intro; unfold Geo.penalty; positivity)
  · exact .of_forall (by
      intro
      have h : (1:ℝ) ≤ S := by exact_mod_cast Nat.succ_pos (giant 2000)
      exact sub_pos.mpr ((show (0.2:ℝ)<1 by norm_num).trans_le h))
  · intro _ _ _ _ hs hf
    have h := Geo.TravelAPI.discount hs hf
    exact ⟨h.slow,h.decay⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Interior.High.makeTestAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.High
