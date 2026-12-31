module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Relief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK.ExteriorEllKerrKAPI

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Station geometry

Helpers in the Station proof.

* Radial halos and crossing between K shells and raw shells.
* Anchoring near Schwarzschild: `Neighbor.anchor` derives the conditions
  needed for the angular relief from closeness to Kerr at positive price
  through one derivative and a smallness bound on the spin.
* `Folded` for smooth compact stationary fields: the global max of derivative
  norm occurs in a fixed compact set. For transferring uniform bound tests.
* Shutter: working in K and raw with solutions extended from inside
  the belt. The extension returns to a fixed reference metric. `Folded`
  holds for differences of extensions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped KArith

open Ultra ZoomCalc

open Cap Ell Cal EE.Spot AxK
section
variable [Zoom] {x y : KV 4} {a b : K} {p : ℝ}

theorem on_shell (hx : x ∈ shell a) : -a ≤ srad x - 3 ∧ srad x - 3 ≤ a :=
  abs_le.mp hx

theorem tall (hx : x ∈ shell 0.39) : 2.6 < srad x ∧ srad x < 4 := by
  constructor <;> karith [on_shell hx]

theorem on_belt (hx : x ∈ shell 0.39) : x ∈ kBelt :=
  .inl ⟨by karith [tall hx],by karith [tall hx]⟩

theorem on_ring (hx : x ∈ shell 0.39) : x ∈ kSourceAnn :=
  ⟨(tall hx).1.le,(tall hx).2.le⟩

section
variable [AxK.Theory]

theorem srad_disc (h : y ∈ disc p x) : High p (srad y - srad x) :=
  let ⟨_,k,e⟩ := h
  ⟨_,k,price_srad_sub e⟩

theorem widen_shell (hx : x ∈ shell a) (hab : a < b) (low : Low p (b-a)) :
    disc p x ⊆ shell b := by
  intro y hy
  have h := (srad_disc hy).abs_lt low
  rw [abs_of_pos (sub_pos.mpr hab)] at h
  apply abs_le.mpr
  constructor <;> karith [abs_lt.mp h, on_shell hx]

theorem avoid_shell (hx : x ∉ shell a) : ∃ p, disc p x ⊆ (shell a)ᶜ := by
  have h : a < |srad x - 3| := lt_of_not_ge hx
  obtain ⟨p,hp⟩ := exists_low (sub_pos.mpr h).ne'
  refine ⟨p,fun y hy he => ?_⟩
  have l := (srad_disc hy).abs_lt hp
  rw [abs_of_pos (sub_pos.mpr h)] at l
  have r := abs_sub_abs_le_abs_sub (srad x - 3) (srad y - 3)
  rw [sub_sub_sub_cancel_right, abs_sub_comm (srad x) (srad y)] at r
  karith [l,r, show |srad y - 3| ≤ a from he]

theorem spread_shell (hx : x ∈ shell 0.36) : disc 0 x ⊆ shell 0.39 :=
  widen_shell hx (by karith) (by rw [show (0.39:K)-0.36=0.03 by karith]; zprice [])

end

/-! ### Schwarzschild on a shell -/

namespace Black

open KerrK

theorem radial (hx : x ∈ shell 0.36) : 2.6 < srad x ∧ srad x < 4 :=
  tall (shell_subset (by karith) hx)

theorem dr_time : dr x 0 = 0 := rfl

theorem dr_eq : dr x = (srad x)⁻¹ • n x := by
  funext i
  fin_cases i
  · exact (mul_zero _).symm
  all_goals rfl

def f (x : KV 4) := 1 - 2 / srad x

structure Span (x : KV 4) : Prop where
  safe : 2 < srad x
  gap : 0.6 ≤ srad x - 2
  upper : srad x ≤ 4
  flow : 0.2 ≤ f x

theorem span (hx : x ∈ shell 0.36) : Span x where
  safe := by karith [radial hx]
  gap := by karith [radial hx]
  upper := (radial hx).2.le
  flow := by
    have h : 2 / srad x ≤ 0.8 := (div_le_iff₀ (by karith [radial hx])).mpr (by karith [radial hx])
    unfold f
    karith [h]

private theorem of_gap (hz : 0.1 ≤ a) : Firm a := by
  unfold Firm; karith [hz, le_abs_self a]

private theorem two : Bounded 2 := ⟨2,by rw [map_ofNat,abs_of_pos (by karith)]⟩

namespace Span

theorem inv (s : Span x) : Bounded (srad x)⁻¹ :=
  (of_gap (by karith [s.safe])).inv

theorem lapse (s : Span x) : Bounded (f x) :=
  Bounded.one.sub (two.div s.inv)

theorem eq_n (s : Span x) : n x = srad x • dr x := by
  rw [dr_eq,smul_smul,mul_inv_cancel₀ (by karith [s.safe]), one_smul]

private theorem one_mat (i j : Fin 4) : Bounded ((1 : KMat 4 4) i j) := by
  rw [Matrix.one_apply]
  split
  · exact .one
  · exact .zero

variable [AxK.Theory]

private theorem bt (i : Fin 4) : Bounded (dt i) := by
  rw [dt_eq, Pi.single_apply]
  split
  · exact .one
  · exact .zero

theorem normal (s : Span x) (i : Fin 4) : Bounded (dr x i) := by
  refine ⟨1, ?_⟩
  rw [map_one]
  have h : dr x i * dr x i ≤ 1 :=
    (Finset.single_le_sum (f := fun j => dr x j * dr x j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)).trans_eq (dr_dot_self (by karith [s.safe]))
  exact (sq_le_sq.mp (by karith [h] : dr x i ^ 2 ≤ 1 ^ 2)).trans_eq (abs_one)

theorem n_bound (s : Span x) (i : Fin 4) : Bounded (n x i) := by
  rw [s.eq_n]
  exact Bounded.mul ⟨4,by rw [map_ofNat, abs_of_pos (by karith [s.safe])]; exact s.upper⟩ (s.normal i)

variable [KerrK.Theory]

theorem metric (s : Span x) (i j : Fin 4) : Bounded (bl 0 x i j) := by
  rw [bl_zero s.safe]
  refine Bounded.add (Bounded.add ?_ ((two.div s.inv).mul ((bt i).mul (bt j))))
    ((two.div (of_gap (by karith [s.gap])).inv).mul ((s.normal i).mul (s.normal j)))
  rw [keta,Matrix.diagonal_apply]
  split
  · split
    · exact .neg .one
    · exact .one
  · exact .zero

theorem connection (s : Span x) (k i j : Fin 4) : Bounded (christ (bl 0) x k i j) := by
  have ft : Bounded (f x)⁻¹ := (of_gap (by karith [s.flow])).inv
  have sq : Bounded (srad x ^ 2)⁻¹ := by rw [← inv_pow]; exact s.inv.sq
  change Bounded (Matrix.of (christ (bl 0) x k) i j)
  rw [christ_zero s.safe]
  have t := (bt i).mul (bt j)
  have r := (s.normal i).mul (s.normal j)
  refine Bounded.add (((bt k).div ?_).mul
      (((bt i).mul (s.normal j)).add ((s.normal i).mul (bt j))))
    (((s.normal k).div sq).mul (((s.lapse.mul t).sub (ft.mul r)).add
      (two.mul (((one_mat i j).sub t).sub r))))
  rw [mul_inv_rev]
  exact ft.mul sq

theorem lapse_time (s : Span x) : bl 0 x 0 0 = -f x := by
  rw [bl_zero s.safe]
  simp [square, Matrix.vecMulVec, dr_time, dt_zero, keta, f]
  ring

theorem connection_tt (s : Span x) :
    (fun i => christ (bl 0) x i 0 0) = (f x / srad x ^ 2) • dr x := by
  funext i
  change Matrix.of (christ (bl 0) x i) 0 0 = _
  rw [christ_zero s.safe]
  simp [square, Matrix.vecMulVec, dr_time, dt_zero, f]
  ring

theorem restoring (s : Span x) :
    0.05 ≤ n x ⬝ᵥ (fun i => christ (bl 0) x i 0 0) := by
  have pos : 0 < srad x := by karith [s.safe]
  rw [s.eq_n, s.connection_tt, dotProduct_smul, smul_dotProduct,
    dr_dot_self pos,smul_eq_mul,smul_eq_mul,mul_one,pow_two,← div_div, div_mul_cancel₀ _ pos.ne']
  exact (le_div_iff₀ pos).mpr (by karith [s.upper,s.flow])

end Span

/-! ### Anchoring -/

private theorem small (hp : 0 < p) (h : Price p a) : |a| < 0.001 := by
  rw [← abs_of_pos (by karith : (0:K)<0.001)]
  exact (h.high hp).abs_lt (by zprice [])

private theorem nearby (hp : 0 < p) (h : Price p (a-b)) (hb : Bounded b) :
    Bounded a :=
  sub_add_cancel a b ▸ (Bounded.add ⟨1, by rw [map_one]; karith [small hp h]⟩ hb)

variable [AxK.Theory] [KerrK.Theory] {g : Cloth K}

theorem anchor (hp : 0 < p)
    (hg : ∀ x ∈ shell 0.36, Price p (g x - bl 0 x))
    (hc : ∀ x ∈ shell 0.36, Price p (christ g x - christ (bl 0) x)) :
    Anchor g where
  metric _ hx i j := nearby hp ((hg _ hx).entry i j) ((span hx).metric i j)
  connection _ hx k i j :=
    nearby hp ((((hc _ hx).apply k).apply i).apply j) ((span hx).connection k i j)
  time x hx := by
    have t : |g x 0 0 - bl 0 x 0 0| < 0.001 := small hp ((hg _ hx).entry 0 0)
    rw [(span hx).lapse_time] at t
    unfold Firm
    karith [abs_lt.mp t,(span hx).flow,neg_le_abs (g x 0 0)]
  radial x hx := by
    let charge (g : Cloth K) := n x ⬝ᵥ (fun i => christ g x i 0 0)
    have hc : Price p (charge g - charge (bl 0)) := by
      unfold charge; rw [← dotProduct_sub]
      rw [← zero_add p]
      exact .sum (fun i _ => ((span hx).n_bound i).price.mul ((((hc x hx).apply i).apply 0).apply 0))
    have e : 0.05 ≤ charge (bl 0) := (span hx).restoring
    change _ ≤ |charge g|
    karith [e, abs_lt.mp (small hp hc),le_abs_self (charge g)]

end Black

/-! ### Criterion by positive-price closeness (through one derivative) -/

structure Neighbor (p : ℝ) (g g' : Cloth K) : Prop where
  gap : ∀ x ∈ shell 0.36, Price p (g x - g' x)
  gap' : ∀ x ∈ shell 0.36, Price p (dm g x - dm g' x)

namespace Neighbor
variable {g h k : Cloth K} {q w : ℝ} {r : Probes}

theorem mono (near : Neighbor p g h) (le : q ≤ p) : Neighbor q g h :=
  ⟨fun x hx => (near.gap x hx).mono le, fun x hx => (near.gap' x hx).mono le⟩

theorem trans (near : Neighbor p g h) (more : Neighbor p h k) :
    Neighbor p g k :=
  ⟨fun x hx => by simpa using (near.gap x hx).add (more.gap x hx),
    fun x hx => by simpa using (near.gap' x hx).add (more.gap' x hx)⟩

theorem connection (near : Neighbor p g h) (hp : 0 < p) (hg : Warm w r g)
    (hx : x ∈ shell 0.36) : Price p (christ g x - christ h x) := by
  have g0 := hg.bound.apply x
  have gd := hg.dm_bound.apply x
  have gu := hg.det_price x
  have e := near.gap x hx
  have d := near.gap' x hx
  have h0 := g0.sub (e.mono hp.le)
  have hd := gd.sub (d.mono hp.le)
  rw [sub_sub_cancel] at h0 hd
  have hu : ExactPrice 0 (h x).det := by
    have de := ((cheapRel p).det (cheap_mat g0 h0 e)).2.2
    zprice [hp,de,gu]
  intro i j k
  exact ((cheapRel p).christ
    (cheap_mat (price_mat_inv g0 gu) (price_mat_inv h0 hu)
      (price_mat_inv_sub g0 gu h0 hu e))
    (fun l => cheap_mat (gd.apply l) (hd.apply l) (d.apply l)) i j k).2.2

variable [Cal.ZoomTheory] [ArcTheory]

theorem disc_width (hw : 0 ≤ w)
    (hg : ∀ x ∈ shell 0.36, Hol g (disc w x))
    (hh : ∀ x ∈ shell 0.36, Hol h (disc w x))
    (gap : ∀ x ∈ shell 0.36, ∀ y ∈ disc w x, Price p (g y - h y)) :
    Neighbor (p-w) g h where
  gap _ hx := (gap _ hx _ mem_disc_self).mono (sub_le_self _ hw)
  gap' x hx := by
    have g' := hg x hx
    have h' := hh x hx
    rw [← dm_linear.sub (niceM_zoom.mpr (g'.at_disc mem_disc_self))
      (niceM_zoom.mpr (h'.at_disc mem_disc_self))]
    intro i j k
    have H : Hol (fun z => (g - h) z j k) (disc w x) :=
      fun _ he hs => ((g'.sub h').arc he hs).entry j k
    simpa only [add_zero] using! H.price_difZ_disc
      (fun _ hy => (gap x hx _ hy).entry j k) mem_disc_self (price_coord i)

theorem warm (hw : 0 ≤ w) (hg : Warm w r g) (hh : Warm w r h)
    (gap : Price p (g - h)) :
    Neighbor (p-w) g h :=
  disc_width hw (fun _ _ => hg.hol _) (fun _ _ => hh.hol _) (fun _ _ y _ => gap.apply y)

variable [KerrK.Theory] [AxK.Theory]
open KerrK

theorem kerr (hp : 0 < p) (ha : Price p a) :
    Neighbor p (bl a) (bl 0) := by
  have H (x : KV 4) (hx : x ∈ shell 0.36) :=
    hol_bl (a := 0) (p := x) (by rw [abs_zero]; karith) (by karith [Black.radial hx])
  have da : a ∈ disc 0 0 := by simpa [disc] using ha.high hp
  have h (b : K) (hb : b ∈ disc 0 0) (x : KV 4) (hx : x ∈ shell 0.36) :
      Hol (bl b) (disc 0 x) :=
    (H x hx).comp (f := fun y => (b,y)) ((Hol.const b).pair .id) (by rw [disc_prod]; exact fun _ hy => ⟨hb,hy⟩)
  rw [← sub_zero p]
  refine disc_width le_rfl (h _ da) (h _ mem_disc_self) fun x hx y hy => ?_
  suffices Price (0+p-0) (Function.uncurry bl (a,y) - Function.uncurry bl (0,y)) by
    simpa using this
  refine (H x hx).price_sub_disc ?_ ?_ ?_ ?_
  · rw [disc_prod]
    rintro ⟨b,z⟩ ⟨hb,hz⟩
    apply price_bl
    · have h : High 0 b := by simpa [disc] using hb
      rw [← abs_of_pos (by karith : (0:K)<1/2)]
      exact (h.abs_lt (by zprice [])).le
    · karith [tall (spread_shell hx hz)]
  · rw [disc_prod]; exact ⟨da,hy⟩
  · rw [disc_prod]; exact ⟨mem_disc_self,hy⟩
  · rw [Prod.mk_sub_mk, sub_self, sub_zero]
    exact price_prod_iff.mpr ⟨ha,.zero⟩

theorem anchor (hp : 0 < p) (hg : Warm w r g) (ha : Price p a) (near : Neighbor p g (bl a)) :
    Anchor g :=
  let n := near.trans (kerr hp ha)
  Black.anchor hp n.gap (fun _ hx => n.connection hp hg hx)

end Neighbor

/-! ### Crossing to raw shells -/

open OfScientific in
theorem read_decimal {m : ℕ} {s : Bool} {e : ℕ} :
    Reads (ofScientific m s e : K) (fun [_] => (ofScientific m s e : ℝ)) := by
  have h := Reads.real (ofScientific m s e)
  erw [NNRatCast.toOfScientific_def, map_nnratCast] at h
  exact h

section
variable [AxK.Theory] {v : Hy (V 4)} {u : Hy ℝ}

theorem band_reads (hx : Reads x v) :
    Reads |srad x - 3| (|Ax.srad v - 3|) :=
  ((model_srad (Set.mem_univ x) hx).sub (Reads.ofNat 3)).abs

theorem read_shell (hx : Reads x v) (ha : Reads a u) (hv : Ev (v ∈ rawShell u)) :
    x ∈ shell a :=
  (band_reads hx).le ha hv

theorem inside_shell (hx : Reads x v) (ha : Reads a u) (hab : b < a) (hx' : x ∈ shell b) :
    Ev (v ∈ rawShell u) := by
  by_contra outside
  have h := ha.le (band_reads hx) ((ev_not.mpr outside).mono (fun e => (lt_of_not_ge e).le))
  exact (not_le_of_gt hab) (h.trans hx')

theorem shell_shadow {W : Hy (Set (V 4))} (ha : Reads a u)
    (hw : Ev (W ⊆ rawShell u)) : shadowSet W ⊆ shell a := by
  rintro x ⟨v,hx,hv⟩
  exact read_shell hx ha ((hw.and hv).mono (fun e => e.1 e.2))

end

/-! ### The shutter -/

namespace Ground
section
omit [Zoom]

theorem shutter_nonneg (r : ℝ) : 0 ≤ shutter r :=
  Real.smoothTransition.nonneg _

theorem shutter_le (r : ℝ) : shutter r ≤ 1 :=
  Real.smoothTransition.le_one _

theorem shutter_outer {z : V 4} (hz : z ∉ rawShell 0.38) : shutter (Ax.srad z) = 0 := by
  have e : |(0.38:ℝ)| < |Ax.srad z - 3| := by rw [abs_of_pos (by norm_num)]; exact lt_of_not_ge hz
  exact Real.smoothTransition.zero_of_nonpos (by karith [sq_lt_sq.mpr e])

theorem shutter_inner {z : V 4} (hz : z ∈ rawShell 0.365) : shutter (Ax.srad z) = 1 := by
  have e : |Ax.srad z - 3| ≤ |(0.365:ℝ)| := by rw [abs_of_pos (by norm_num : (0:ℝ)<0.365)]; exact hz
  exact Real.smoothTransition.one_of_one_le (by karith [sq_le_sq.mpr e])

end

abbrev curtain (x : KV 4) := kshutter (srad x)

theorem price_curtain : Price 0 curtain := fun _ => Price.smoothTransition _

theorem open_curtain (hx : x ∈ shell 0.365) : curtain x = 1 := by
  have e : |srad x - 3| ≤ |(0.365:K)| := (le_abs_self _).trans' hx
  exact K.smoothTransition.one_of_one_le (by karith [sq_le_sq.mpr e])

theorem dark_curtain (hx : x ∉ shell 0.38) : curtain x = 0 := by
  have e : |(0.38:K)| < |srad x - 3| := by rw [abs_of_pos (by karith)]; exact lt_of_not_ge hx
  exact K.smoothTransition.zero_of_nonpos (by karith [sq_lt_sq.mpr e])

variable [AxK.Theory]

theorem across (hx : x ∈ shell 0.36) (hy : y ∈ disc 0 x) : curtain y = 1 :=
  open_curtain (widen_shell hx (by karith) (by
    rw [show (0.365:K)-0.36=0.005 by karith]; zprice []) hy)

theorem model_curtain :
    Models curtain (fun [_] z => shutter (Ax.srad z)) := by
  intro x hx v hv
  exact (((read_decimal.pow 2).sub (((model_srad hx hv).sub (.ofNat 3)).pow 2)).mul
    (.ofNat 100)).smoothTransition

theorem hol_curtain [ElemTheory] (x : KV 4) : Hol curtain (disc 0 x) := by
  by_cases hx : x ∈ shell 0.385
  · have hs (z : KV 4) (hz : z ∈ disc 0 x) : z ∈ shell 0.39 :=
      widen_shell hx (by karith) (by rw [show (0.39:K)-0.385=0.005 by karith]; zprice []) hz
    have fee (z : KV 4) (hz : z ∈ disc 0 x) : ExactPrice 0 (srad z) := by
      obtain ⟨l,u⟩ := tall (hs z hz)
      zprice +sign [l,u]
    let p (z : KV 4) := (0.38 ^ 2 - (srad z - 3) ^ 2) * 100
    have cost (z : KV 4) (hz : z ∈ disc 0 x) : Price 0 (p z) := by
      unfold p
      zprice [fee z hz]
    intro f hf h
    have r := (hol_srad (fee x mem_disc_self).low).arc hf h
    have a : Arc (fun t => p (f t)) :=
      ((Arc.const _).sub ((r.sub (.const _)).pow 2)).mul (.const _)
    exact a.smoothTransition fun _ ht => (cost _ (h ht)).sub (cost _ (h zero_mem_delta))
  · intro f _ h
    refine (Arc.const 0).congr fun t ht => (dark_curtain ?_).symm
    intro he
    have := widen_shell he (show (0.38:K)<0.385 by karith)
      (p := 0) (by rw [show (0.385:K)-0.38=0.005 by karith]; zprice [])
    rw [disc_eq (h ht)] at this
    exact hx (this mem_disc_self)

end Ground
end

/-! ### Globalizing raw estimates

For compact stationary supports it's enough to test on bounded inputs,
where the models and transfers apply. -/

open Filter Topology
open scoped ContDiff
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable {z : V 4}

theorem raw_closed (c : ℝ) : IsClosed (rawShell c) :=
  isClosed_le ((Ax.continuous_srad.sub continuous_const).abs) continuous_const

theorem raw_nhds {c d : ℝ} (hz : z ∈ rawShell c) (hc : c < d) :
    rawShell d ∈ 𝓝 z :=
  mem_of_superset ((isOpen_lt ((Ax.continuous_srad.sub (continuous_const (y := 3))).abs)
    (continuous_const (y := d))).mem_nhds (show |Ax.srad z - 3| < d from lt_of_le_of_lt hz hc))
      (fun y h => show |Ax.srad y - 3| ≤ d from le_of_lt h)

theorem raw_expand {c d : ℝ} (hz : z ∈ rawShell c) (hle : c ≤ d) :
    z ∈ rawShell d :=
  le_trans (show |Ax.srad z - 3| ≤ c from hz) hle

theorem raw_ring (hz : z ∈ rawShell 0.39) : z ∈ sourceAnn := by
  change |Ax.srad z - 3| ≤ _ at hz
  constructor <;> karith [abs_le.mp hz]

theorem raw_belt (hz : z ∈ sourceAnn) : z ∈ belt :=
  ⟨by karith [hz.1], by karith [hz.2]⟩

theorem deck_norm (hr : Ax.srad z ≤ 5) (ht : z 0 = 0) : ‖z‖ ≤ 5 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 5)).mpr
  intro i
  rw [Real.norm_eq_abs, ← abs_of_pos (by norm_num : (0:ℝ)<5)]
  apply sq_le_sq.mp
  have e := pow_le_pow_left₀ (Ax.srad_nonneg z) hr 2
  rw [Ax.srad_sq] at e
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
  rcases cases with rfl|rfl|rfl|rfl
  · rw [ht]; norm_num
  all_goals karith [e, sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Folded (f : V 4 → E) : Prop where
  cd : ContDiff ℝ ∞ f
  time (t : ℝ) (z : V 4) : f (Ax.shiftT t z) = f z
  outside : ∀ z, 5 < Ax.srad z → f z = 0

namespace Folded

variable {f g : V 4 → E}

theorem sub (hf : Folded f) (hg : Folded g) : Folded (f-g) where
  cd := hf.cd.sub hg.cd
  time t y := congrArg₂ (· - ·) (hf.time t y) (hg.time t y)
  outside y hy := by rw [Pi.sub_apply,hf.outside y hy,hg.outside y hy,sub_self]

theorem iter_time (hf : Folded f) (j : ℕ) (t : ℝ) (z : V 4) :
    iteratedFDeriv ℝ j f (Ax.shiftT t z) = iteratedFDeriv ℝ j f z := by
  rw [Ax.shiftT_eq_add_smul, ← iteratedFDeriv_comp_add_right]
  have h := funext (hf.time t)
  simp only [Ax.shiftT_eq_add_smul] at h
  rw [h]

theorem iter_outside (hf : Folded f) (j : ℕ) (hz : 5 < Ax.srad z) :
    iteratedFDeriv ℝ j f z = 0 := by
  have h : f =ᶠ[𝓝 z] 0 :=
    ((Ax.continuous_srad.continuousAt.eventually (lt_mem_nhds hz))).mono (fun y hy => hf.outside y hy)
  rw [(h.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero]; rfl

theorem argmax (hf : Folded f) (j : ℕ) : ∃ z : V 4, ‖z‖ ≤ 5 ∧
    ∀ y, ‖iteratedFDeriv ℝ j f y‖ ≤ ‖iteratedFDeriv ℝ j f z‖ := by
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall (0 : V 4) 5).exists_isMaxOn
    ⟨0,Metric.mem_closedBall_self (by norm_num)⟩
    ((hf.cd.continuous_iteratedFDeriv (m := j) (by exact_mod_cast le_top (a := (j:ℕ∞)))).norm.continuousOn)
  rw [Metric.mem_closedBall,dist_zero_right] at hz
  refine ⟨z,hz,fun y => ?_⟩
  rcases lt_or_ge 5 (Ax.srad y) with hy|hy
  · rw [hf.iter_outside _ hy, norm_zero]
    exact norm_nonneg _
  rw [← hf.iter_time _ (-y 0)]
  apply hm
  rw [Metric.mem_closedBall,dist_zero_right]
  apply deck_norm
  · rwa [Ax.srad_shiftT]
  · exact add_neg_cancel _

variable [Zoom]

theorem tame (hf : Folded f) :
    TameZ (fun [_] => f) (Set.univ : Set (KV 4)) := by
  intro _ _ v _ j
  obtain ⟨z,_,hz⟩ := hf.argmax j
  refine ⟨.of_forall (fun [_] => (hf.cd.of_le ?_).contDiffAt),
    (Moderate.const ‖iteratedFDeriv ℝ j f z‖).of_bound
      (.of_le (.of_forall (fun [_] => norm_nonneg _)) (.of_forall fun [_] => hz v))⟩
  exact_mod_cast le_top (a := (j:ℕ∞))

theorem global {F : Hy (V 4 → E)} (hf : Ev (Folded F))
    {j : Hy ℕ} {c : Hy ℝ}
    (h : ∀ {x : KV 4} {v : Hy (V 4)}, Reads x v → Ev (‖iteratedFDeriv ℝ j F v‖ ≤ c)) :
    Ev (∀ z, ‖iteratedFDeriv ℝ j F z‖ ≤ c) := by
  obtain ⟨v,hv⟩ := ev_exists.mp (hf.mono fun hf => hf.argmax j)
  have hm : Moderate ‖v‖ :=
    (Moderate.const 5).of_bound (.of_le (.of_forall (fun [_] => norm_nonneg _)) (hv.mono fun hv => hv.1))
  exact ((h hm.reads_ofZ).and hv).mono (fun e z => (e.2.2 z).trans e.1)

end Folded

theorem fold_source {S : FieldM} (hs : SourceM S) : Folded S where
  cd := hs.cd
  time t y := (hs.toric y).time t
  outside y hy := by
    by_contra h
    karith [(hs.support h).2, hy]

namespace Ground

theorem shutter_folded : Folded (fun z => shutter (Ax.srad z)) where
  cd := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz : z ∈ rawShell 0.38
    · apply Real.smoothTransition.contDiff.contDiffAt.comp z
      refine (contDiffAt_const.sub ((Ax.contDiffAt_srad ?_).sub contDiffAt_const |>.pow 2)).mul
        contDiffAt_const
      change |Ax.srad z - 3| ≤ _ at hz
      karith [abs_le.mp hz]
    · exact contDiffAt_const.congr_of_eventuallyEq
        (show (fun y => shutter (Ax.srad y)) =ᶠ[𝓝 z] (fun _ => 0) from
          mem_of_superset ((raw_closed _).isOpen_compl.mem_nhds hz) fun _ hy => shutter_outer hy)
  time t y := by rw [Ax.srad_shiftT]
  outside y hy := shutter_outer (by
    intro h
    change |Ax.srad y - 3| ≤ _ at h
    karith [abs_le.mp h,hy])

section
variable [Respond] {G : Ground ℝ} {S S' : Cloth ℝ} {Λ Λ' : ℝ}

abbrev Solid (G : Ground ℝ) (Λ : ℝ) (S : Cloth ℝ) :=
  RawSol G.a Λ S G.H (G.cr Λ S)

theorem mist_front (hz : z ∈ rawShell 0.365) : G.mist Λ S z = G.cr Λ S z := by
  rw [mist, shutter_inner hz, one_smul, add_sub_cancel]

theorem mist_dark (hz : z ∉ rawShell 0.38) : G.mist Λ S z = G.venue z := by
  rw [mist, shutter_outer hz, zero_smul, add_zero]

theorem mist_in (hz : z ∈ rawShell 0.36) : G.mist Λ S =ᶠ[𝓝 z] G.cr Λ S :=
  mem_of_superset (raw_nhds hz (by karith : (0.36:ℝ)<0.365)) (fun _ hy => mist_front hy)

theorem mist_out (hz : z ∉ rawShell 0.38) : G.mist Λ S =ᶠ[𝓝 z] G.venue :=
  mem_of_superset ((raw_closed _).isOpen_compl.mem_nhds hz) (fun _ hy => mist_dark hy)

theorem mist_rest (he : Set.EqOn G.venue (G.cr 0 G.S) (rawShell 0.39)) :
    G.mist 0 G.S = G.venue := by
  funext y
  by_cases hy : y ∈ rawShell 0.38
  · rw [mist, he (raw_expand hy (by karith)), sub_self, smul_zero, add_zero]
  · exact mist_dark hy

theorem mist_sub :
    G.mist Λ S - G.mist Λ' S' =
      fun y => shutter (Ax.srad y) • (G.cr Λ S y - G.cr Λ' S' y) := by
  funext y
  simp [mist, ← smul_sub]

theorem folded_mist_sub (s : G.Solid Λ S) (s' : G.Solid Λ' S') :
    Folded (G.mist Λ S - G.mist Λ' S') where
  cd := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz : z ∈ rawShell 0.38
    · rw [mist_sub]
      have h := raw_belt (raw_ring (raw_expand hz (by karith)))
      exact shutter_folded.cd.contDiffAt.smul
        ((niceM_real.mp (s.metric z h).nice).contDiffAt.sub
          (niceM_real.mp (s'.metric z h).nice).contDiffAt)
    · exact contDiffAt_const.congr_of_eventuallyEq (show
        G.mist Λ S - G.mist Λ' S' =ᶠ[𝓝 z] (fun _ => 0) from
        mem_of_superset ((raw_closed _).isOpen_compl.mem_nhds hz) (fun y hy => by
          simp only [Set.mem_ofPred_eq]
          erw [Pi.sub_apply,mist_dark hy,mist_dark hy,sub_self]))
  time t y := by
    simp only [mist_sub,  Ax.srad_shiftT]
    by_cases hy : y ∈ rawShell 0.38
    · have h := raw_belt (raw_ring (raw_expand hy (by karith)))
      rw [(s.toric _ h).time, (s'.toric _ h).time]
    · rw [shutter_outer hy,zero_smul,zero_smul]
  outside y hy := by
    simp only [mist_sub, shutter_folded.outside y hy, zero_smul]
end

variable [Zoom] [KRespond] {G : Ground K} {Λ Λ' : K} {S S' : Cloth K} {x : KV 4}

theorem kmist_dark (hx : 0.38 ≤ |srad x - 3|) :
    G.kmist Λ S x = G.venue x := by
  have e : |(0.38:K)| ≤ |srad x - 3| := by rw [abs_of_pos (by karith)]; exact hx
  have h : kshutter (srad x) = 0 :=
    K.smoothTransition.zero_of_nonpos (by karith [sq_le_sq.mpr e])
  rw [kmist,h,zero_smul,add_zero]

theorem kmist_in [AxK.Theory] (hx : x ∈ shell 0.36) :
    Set.EqOn (G.kmist Λ S) (G.kcr Λ S) (disc 0 x) := by
  intro y hy
  have h : kshutter (srad y) = 1 := across hx hy
  rw [kmist,h,one_smul,add_sub_cancel]

theorem kmist_diff {p : ℝ}
    (h : ∀ x ∈ shell 0.38, Price p (G.kcr Λ S x - G.kcr Λ' S' x)) :
    Price p (G.kmist Λ S - G.kmist Λ' S') := by
  intro x
  by_cases hx : x ∈ shell 0.38
  · rw [Pi.sub_apply, kmist, kmist, add_sub_add_left_eq_sub,
      ← smul_sub, sub_sub_sub_cancel_right]
    exact ((price_curtain.apply x).smul (h x hx)).mono (by simp)
  · have e := lt_of_not_ge (show ¬ |srad x - 3| ≤ 0.38 from hx)
    rw [Pi.sub_apply, kmist_dark e.le,kmist_dark e.le,sub_self]
    exact Price.zero

end Ground

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station
