module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Duct.Wire

/-!
# High gap solvers in pen coordinates

Use the physical solvers `Board` and `Splice` by the exact dilation law
for `L`. Needed radial-width improvement is by `Rapid` wherever the
equations are exact with exact Gaussian gauge. This completes `Ell`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]

namespace Duct
open scoped XPay

variable {s : Stage} {G : Rest} {d : Dial s} {f h : MF} {t : K} {i : Beat}
  {X : K4} {p e : ℝ}

abbrev write (s : Stage) : MF → MF := penF s.α
abbrev read (s : Stage) : MF → MF := penF s.α⁻¹
abbrev send (s : Stage) : MF → MF := penDen s.α⁻¹
abbrev label (s : Stage) (i : Beat) := (lab s i).pen s.α⁻¹

lemma shrink_band (s : Stage) : s.bandN ≤ shrink s := by xpay s.weight_pos []

lemma full_bill (s : Stage) : s.bandN + shrink s < bill s := by xpay s.weight_pos []

lemma ne (s : Stage) : s.α ≠ 0 := (alpha_pos s).ne'

lemma write_read (s) (f) : write s (read s f) = f := by
  rw [write,read,←penF_mul,inv_mul_cancel₀ (ne s),penF_one]

lemma return_send (s) (f) : penDen s.α (send s f) = f := by
  rw [send,←penDen_mul,inv_mul_cancel₀ (ne s),penDen_one]

lemma label_pen : (label s i).pen s.α = lab s i := by
  simp [label,Label.pen,ne]

lemma invprice (s : Stage) : Price (-(shrink s)) s.α⁻¹ :=
  (exactPrice_alpha s).inv.price

lemma lifts_label (s : Stage) : Lifts (label s) :=
  let h := lab_lifts s
  (((LiftsOn.const _).mul h.fst.fst).pair
    ((LiftsOn.const _).mul h.fst.snd)).pair h.snd

lemma cheap (hs : s.Valid) (hi : Tick s i) : Cheap s (label s i) := by
  obtain ⟨pl,pb⟩ := lab_price hs hi
  refine ⟨⟨((invprice s).mul pb).mono (by xpay s.weight_pos []),?_⟩,
    pl.snd.mono (by xpay s.weight_pos [])⟩
  change Price _ (_ * (lab s i).q)
  rw [lab_q, mul_zero]
  exact .zero

def task {A B : Type} (d : Dial s) (ok : Beat → (A → B) → Prop)
    (tick : ∀ {i f}, ok i f → Tick s i) : Task d A B :=
  ⟨ok,label s,lifts_label s,fun h => cheap d.valid (tick h)⟩

lemma grid_geo [ArcTheory] [IntegrationTheory] [PlaneTheory] (hs : s.Valid) :
    Grid s.ξ (geo s) :=
  (Grid.ξ hs.frame.plane).mono (by xpay s.weight_pos [])

lemma lane_dil (s) (a X) : lane s (dil a X) = a * lane s X := slope_dil a X

lemma write_support {c} (hs : House (s.fy c) f) :
    Function.support (write s f) ⊆ gap s c := by
  intro Y h
  by_contra hy
  have z : f (dil s.α Y) = 0 := hs hy
  apply h; apply Matrix.ext
  simp [write,penF_apply,z]

lemma write_fine (hf : Fine s f (s.α*t) p) {q} (le : p ≤ shrink s + q) :
    Fine s (write s f) t q :=
  Cone.penF hf (exactPrice_alpha s).price le

lemma write_zero (hf : ∀ j, f (dil s.α X) 2 j = 0) (j) :
    write s f X 2 j = 0 := by simp [write,penF_apply,hf]

section
variable [ArcTheory] [ElemTheory]

lemma write_band (hf : Chime d (label s i) f) (hi : Tick s i)
    (le : d.R ≤ shrink s + s.bandN) :
    Band s i (write s f) :=
  ⟨by
    have v := (hf.profile (cheap d.valid hi)).penF (ne s)
    rwa [label_pen] at v,
    fun _ => write_fine (hf.fine _) le⟩

lemma write_sleeve (hf : Chime d (label s i) f) (hi : Tick s i)
    (le : d.R ≤ shrink s + s.bandN) {c} (hs : House (s.fy c) f) :
    Sleeve s c i (write s f) :=
  ⟨write_band hf hi le,write_support hs⟩
end

section
variable [ProfileTheory]

lemma write_L (a : Calm s G) (hf : Reg f) (hs : SymF f) :
    (pen s G).L (write s f) = penDen s.α (G.L f) :=
  a.timber.valid.fieldLive.L_pen (ne s) hf hs

lemma write_van (a : Calm s G) (hf : Reg f) (hs : SymF f)
    (h : G.L f (dil s.α X) = 0) : (pen s G).L (write s f) X = 0 := by
  rw [write_L a hf hs]; apply Matrix.ext
  simp [penDen_apply,h]

lemma write_surface (a : Calm s G) (hf : Reg f) (hs : SymF f)
    (ht : tangent (G.L f) (send s h) (dil s.α X)) :
    surface s G (write s f) X = keepOff 2 h X := by
  rw [surface, write_L a hf hs, ← return_send s h]
  apply Matrix.ext
  intro j k; simp only [keepOff,Matrix.of_apply,penDen_apply]
  split
  · rfl
  · rename_i he; push Not at he
    rw [ht j k he.1 he.2]; rfl

lemma read_van (a : Calm s G) (hf : Reg f) (hs : SymF f)
    (h : (pen s G).L f (dil s.α⁻¹ X) = 0) : G.L (read s f) X = 0 := by
  have j := (Mend.valid a).fieldLive.L_pen (inv_ne_zero (ne s)) hf hs
  rw [pen, ← Rest.pen_mul, mul_inv_cancel₀ (ne s), Rest.pen_one] at j
  rw [read,j]
  apply Matrix.ext
  change (∀ i k, penDen _ ((pen s G).L f) X i k = _)
  simp [penDen_apply,h]

end

omit [Request] [Design] [Forecast] in
lemma weight_index (j : Fin 4) : ∃ k : ℕ, k ≤ 2 ∧ ∀ a : K, dilWeight a j = a^k := by
  fin_cases j
  · exact ⟨1,by decide,fun _ => (pow_one _).symm⟩
  · exact ⟨2,le_rfl,fun _ => rfl⟩
  · exact ⟨1,by decide,fun _ => (pow_one _).symm⟩
  · exact ⟨0,by decide,fun _ => (pow_zero _).symm⟩

lemma low_weight (s : Stage) (j) : Low (bill s) (dilWeight s.α j) := by
  obtain ⟨k,hk,e⟩ := weight_index j
  have h := spend hk (shrink_pos s).le le_rfl
  rw [e]
  exact ((exactPrice_alpha s).pow k).low.mono (h.trans (by norm_num; xpay s.weight_pos []))

lemma inv_weight (s : Stage) (j) : Price (-(bill s)) (dilWeight s.α⁻¹ j) := by
  have h : dilWeight s.α⁻¹ j = (dilWeight s.α j)⁻¹ := by
    obtain ⟨_,_,e⟩ := weight_index j
    rw [e,e s.α,inv_pow]
  rw [h]
  exact (low_weight s j).inv

lemma inv_low_weight (s : Stage) (j) : Low 0 (dilWeight s.α⁻¹ j) := by
  obtain ⟨k,_,e⟩ := weight_index j
  rw [e]
  exact ((exactPrice_alpha s).inv.pow k).low.mono
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [shrink_pos s]))

lemma shrink_bill (s : Stage) : shrink s ≤ bill s := by xpay s.weight_pos []

lemma read_price (s : Stage) (hf : Price p f) : Price (p - 4*bill s) (read s f) :=
  fun X i j =>
    ((((inv_weight s i).mul (inv_weight s j)).div
      ((exactPrice_alpha s).inv.pow 2).low).smul (hf (dil s.α⁻¹ X) i j)).mono
      (by push_cast; linarith [shrink_pos s,bill_pos s])

lemma send_price (s : Stage) (hf : Price p f) : Price (p - 4*bill s) (send s f) :=
  fun X i j =>
    ((((invprice s).pow 4).div ((inv_low_weight s i).mul (inv_low_weight s j))).smul
      (hf (dil s.α⁻¹ X) i j)).mono (by push_cast; linarith [shrink_bill s])

section
omit [Request] [Design] [Forecast]
variable {A B : Type} [Reps A B] {U : Set A} {v : A → MF}

lemma rows_dil (hv : Rows v U) (a) : Rows (fun j X => v j (dil a X)) U :=
  hv.evalOn LiftsOn.id.fst (LiftsOn.id.snd.linear (dilLin a)) (fun _ h => h.1)

lemma rows_penF (hv : Rows v U) (a) : Rows (fun j => penF a (v j)) U :=
  LiftsOn.matrix fun i j => (LiftsOn.const (_ : K)).smul ((rows_dil hv a).entry i j)

lemma rows_penDen (hv : Rows v U) (a) : Rows (fun j => penDen a (v j)) U :=
  LiftsOn.matrix fun i j => (LiftsOn.const (_ : K)).smul ((rows_dil hv a).entry i j)

end

namespace Cable
variable {A B R S : Type} [Reps A R] [Reps B S]
  [Add B] [SMul KC B] [Prices B]
  {u : Task d A B} {n : ℝ} {x : Program A B MF}
  {g : A → B} {H : Rest} {δ : ℝ}

lemma plain_write (h : Cable u n x) (a : Calm s G) :
    Plain u.ok (fun i g => write s (x G i g)) where
  add f g := by rw [(h.plain a).add f g]; exact penF_add ..
  smul c f := by rw [(h.plain a).smul c f]; exact penF_smul ..
  rows i f b p := rows_penF ((h.plain a).rows i f b p) _

lemma price_write (h : Cable u n x) (a : Calm s G) (hg : u.ok i g) (hp : Price p g) :
    Price (p - (n+1)*bill s) (write s (x G i g)) :=
  (Mend.pen_price (h.price a hg hp) s).mono (by unfold bill; linarith)

lemma lip_write (h : Cable u n x) (a : Calm s G) (b : Calm s H) (hc : ClosePilot G H δ)
    (hg : u.ok i g) (hp : Price p g) :
    Price (p+δ - (n+3)*bill s) (write s (x G i g) - write s (x H i g)) := by
  have e : Close s G H (δ - 2 * geo s) := by rwa [Close,sub_add_cancel]
  have v := d.geo_rad.trans d.upper.le
  rw [write,←penF_sub]
  exact (Mend.pen_price (h.lip a b e hg hp) s).mono (by unfold bill at *; linarith)

lemma keen (h : Cable u n x) (hn : n ≤ 1000) :
    Keen s u.ok (fun G i g => write s (x G i g)) := by
  have v : (n+3)*bill s ≤ localToll s :=
    (mul_le_mul_of_nonneg_right (show n+3 ≤ 1003 by linarith) (bill_pos s).le).trans
      (by xpay s.weight_pos [])
  exact {
    plain := h.plain_write
    price := fun a f p => (h.price_write a f p).mono (by linarith [bill_pos s])
    lip := fun a b k f p => (h.lip_write a b k f p).mono (by linarith)
  }
end Cable

/-! ## Teeth -/

structure Window (s : Stage) (c c' w : ℝ) : Prop where
  valid : s.Valid
  ease : Ease s c c'
  low : s.fy c' < w
  high : w < s.fy c
  geoGrid : Grid s.ξ (geo s)

lemma chime {l} (hp : Profile l f) (hs : House (foot s) f)
    (hw : ∀ t, Fine s f t d.R)
    (ht : ∀ t j k, Tall l.ell d.w (fun u => castAt s f t u j k)) :
    Chime d l f :=
  ⟨fun j k => {
    lifts := hp.reg.lifts.entry j k
    flo := hp.flo.entry j k
    house := fun _ hx => congrArg (fun v => v j k) (hs hx)
    fine := fun t => (hw t).entry j k
    tall := fun t => ht t j k
  }⟩

lemma dil_shot (s : Stage) (a t u) : dil a (shot s.ξ t u) = shot s.ξ (a*t) u := by
  rw [shot, dil_sec4, shot,mul_assoc]

omit [Request] [Design] [Forecast] in
lemma tall_scale {m w} {f : K → KC} (hf : Tall m w f) (c : K) :
    Tall m w (fun u => c • f u) :=
  tall_weight hf (fun _ _ _ => rfl) (.const c)

lemma echo_write (hf : Fine s (write s f) t p) :
    Fine s f (s.α*t) (shrink s + p) := by
  have v : Fine s (read s (write s f)) (s.α*t) (shrink s + p) := by
    apply Cone.penF (z:=p) _ (invprice s) (by linarith)
    rwa [inv_mul_cancel_left₀ (ne s)]
  rwa [read,write,←penF_mul,mul_inv_cancel₀ (ne s),penF_one] at v

/-- Outside support the needed width is automatic. -/
lemma outside (d : Dial s) (hs : House e f) (he : e ≤ s.bandN) (ha : Admits s t p)
    (ht : ¬Price e (s.α*t)) : Fine s (write s f) t p :=
  write_fine (hs.fine_zero d ht (by linarith [ha.cost])) le_rfl

lemma near_pitch (d : Dial s) (he : e ≤ s.bandN) (ha : Admits s t p)
    (ht : Price e (s.α*t)) (hx : lane s X ∈ disc p t) :
    dil s.α X ∈ bank e := by
  apply d.price_lane.mp
  rw [lane_dil,price_alpha_mul,ha.price_iff hx (by linarith [shrink_band s])]
  rwa [price_alpha_mul] at ht

namespace Window
variable {c c' w : ℝ} (a : Window s c c' w)
include a

lemma outer : rise s < s.fy c' :=
  (fy_strict s) ((show 0.015*s.w < 0.02*s.w by linarith [w_pos s]).trans_le a.ease.outer)

lemma outer_foot : foot s ≤ s.fy c' := (foot_rise s).le.trans a.outer.le

lemma inner : s.fy c ≤ s.bandN :=
  ((fy_strict s).monotone a.ease.inner).trans (by xpay s.weight_pos [])

lemma cap : w ≤ s.bandN := a.high.le.trans a.inner

lemma narrow : s.fy c' < s.fy c := a.low.trans a.high

def fast : Dial s where
  R := s.bandN + shrink s
  w := w
  row := by linarith [shrink_pos s]
  upper := full_bill s
  floor := a.outer.trans a.low
  cap := a.cap
  valid := a.valid
  grid := a.geoGrid

def slow : Dial s := { a.fast with
  R := s.bandN
  row := le_rfl
  upper := a.fast.row.trans_lt a.fast.upper
}

def toothTask := task a.fast (TeethIn false s c w) (fun h => h.tick)

omit a in
lemma send_house (hf : TeethIn false s c w i f) : House (s.fy c) (send s f) := by
  intro Y hy
  have hx : dil s.α⁻¹ Y ∉ gap s c := by
    change ¬Price _ (s.α * (s.α⁻¹ * Y 2))
    rwa [mul_inv_cancel_left₀ (ne s)]
  apply Matrix.ext
  simp [send,penDen_apply,hf.van hx]

lemma send_chime (hf : TeethIn false s c w i f) :
    Chime a.fast (label s i) (send s f) := by
  refine chime (hf.toProfile.penDen (inv_ne_zero (ne s)))
    ((send_house hf).mono (a.outer_foot.trans a.narrow.le))
    (fun _ => Cone.penDen (hf.fine _) (invprice s) (by simp [fast]))
    ?_
  have ht : TallPitch s i w f := hf.zone
  intro t j k
  simp only [send,castAt,penDen_apply,dil_shot]
  exact tall_scale (ht (s.α⁻¹*t) j k) _

lemma send_cable : Cable a.toothTask 4 (fun _ _ => send s) :=
  .build (fun _ => a.send_chime)
    (fun _ => {
      add := fun _ _ => penDen_add ..
      smul := fun _ _ => penDen_smul ..
      rows := fun _ h _ _ => rows_penDen h _
    })
    (fun _ _ => send_price s)
    (fun _ _ _ _ _ => by rw [sub_self]; exact .zero)

variable {o : K}

def toothBoard (m : Motor a.fast) (ho : Sign o) : Board a.toothTask (s.fy c') 4 where
  m := m
  r := o
  x := fun _ _ => send s
  y := fun _ _ _ => 0
  lo := a.outer
  hi := a.low
  pr := by rcases ho with h|h <;> rw [h]; exact .one; exact Price.one.neg
  cable := a.send_cable
  cord := .zero
  sym := fun _ h => (show TeethIn .. from h).sym.penDen _
  outer := fun _ h => (send_house h).mono (a.outer.le.trans a.narrow.le)
  inside := fun _ _ _ _ => rfl
  flat := fun _ _ _ _ => difZ_const ..

omit a in
/-- The fixed overlap (in pen) is fully inside the region licensed
in physical coordinates. -/
lemma cover_verge (d : Dial s) (ho : Sign o) (hx : X ∈ verge s o)
    (he : e ≤ shrink s) :
    dil s.α X ∈ bank e ∨ dil s.α X ∈ tail o e := by
  by_cases hv : dil s.α X ∈ bank e
  · exact .inl hv
  right
  rw [← far_lane d]
  refine ⟨fun h => hv (d.price_lane.mp h),?_⟩
  rw [lane_dil,mul_left_comm]
  refine mul_nonneg (alpha_pos s).le ?_
  by_contra! hn
  have h2 : Price 0 (2 : K) := by
    rw [show (2 : K) = 1+1 by norm_num]
    exact Price.one.add .one
  change -2 ≤ o * lane s X at hx
  have hp : Price 0 (lane s X) :=
    h2.of_abs_le (by rcases ho with h|h <;> rw [h] at hx hn <;>
      rw [abs_of_pos (by norm_num : (0:K) < 2),abs_le] <;> constructor <;> linarith)
  apply hv
  apply d.price_lane.mp
  rw [lane_dil]
  exact ((exactPrice_alpha s).price.mul hp).mono (by linarith)

section
variable [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory] [ElemTheory]
  [IntegrationTheory] [GenericTheory] [Cal.ZoomTheory] [EE.Theory] [Jaw]
  (m : Motor a.fast) (ho : Sign o)

lemma teeth :
    Teeth false s o c c' w (fun G i f => write s ((a.toothBoard m ho).net G i f)) := by
  let b := a.toothBoard m ho
  have le : a.fast.R ≤ shrink s + s.bandN := by rw [add_comm]; exact le_rfl
  have upper := a.low.le.trans a.cap
  refine ⟨b.net_cable.keen (by norm_num),?_⟩
  intro G i f hg hf
  have ns := b.normal hg hf
  refine ⟨write_sleeve (b.net_cable.chime hg hf) hf.tick le b.house, ns.penF _, ?_, ?_⟩
  · intro t v hv ht
    by_cases hp : Price (s.fy c') (s.α*t)
    swap; · exact outside a.fast b.house upper hv hp
    let h := b.raw G i f
    have rs := b.raw_sym hg hf
    have band : Band s i (write s h) := write_band (b.raw_cable.chime hg hf) hf.tick le
    have base : Fine s (write s h) t v := by
      apply (Jaw.rapid a.valid hg).speed hf.tick band.reg band.flo (rs.penF _)
        (hp.mono a.outer_foot) hv.cost ht hf.reg hf.flo hf.sym (fun r _ => band.fine r)
      · exact fun X hx => write_zero (b.raw_zero hg hf (near_pitch a.fast upper hv hp hx))
      · exact fun X hx => write_surface hg (b.raw_cable.reg hg hf) rs
          (b.raw_tangent hg hf (near_pitch a.fast upper hv hp hx))
    have bu := (uniform_bump (s.fy c') 0).mono' (show _ ≤ shrink s + v by linarith [hv.cost])
    exact write_fine (fine_edge a.fast (bu.hol _) (echo_write base)) le_rfl
  · intro X hx
    apply write_surface hg (b.net_cable.reg hg hf) ns.1
    rcases hx with hx|hx
    · obtain ⟨u,lo,hi⟩ := exists_between a.low
      rcases cover_verge a.fast ho hx (hi.le.trans (a.cap.trans (shrink_band s))) with near|far
      · exact b.net_tangent hg hf lo near
      · exact b.tail_tangent hg hf ho rfl rfl lo.le hi
          ((send_house hf).mono (hi.trans a.high).le) far
    · exact b.net_tangent hg hf a.narrow hx
end
end Window

/-! ## Rungs -/

abbrev feeRow (s : Stage) (j : Fin 4) : K := s.α * dilWeight s.α j

lemma row_pen [ProfileTheory] (a : Calm s G) (hf : Reg f) (hs : SymF f) (X j) :
    row (pen s G) (write s f) X j =
      2 * (feeRow s j • mixed G (G.L f) (dil s.α X) j) := by
  rw [row, write_L a hf hs, pen, a.timber.valid.fieldLive.pen_gc]
  simp only [mixed,mix,Matrix.mul_apply,penDen_apply,penF_apply,Finset.smul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [smul_mul_assoc,mul_smul_comm,smul_smul]
  have ha := ne s
  have hw := dilWeight_ne_zero ha k
  congr 1
  rw [feeRow, show dilWeight s.α 2 = s.α from rfl]
  field_simp

def scaleRow (s : Stage) (j : Fin 4) : KC :=
  EE.half * ((feeRow s j)⁻¹ : K)

lemma scale_pull (s j) (c : KC) :
    2 * (feeRow s j • (scaleRow s j * c)) = c := by
  have h := mul_ne_zero (ne s) (dilWeight_ne_zero (ne s) j)
  have e : scaleRow s j * c = (feeRow s j)⁻¹ • (EE.half * c) := by
    rw [scaleRow, mul_comm EE.half, mul_assoc]; exact (Algebra.smul_def ..).symm
  rw [e, smul_inv_smul₀ h, ←mul_assoc, EE.two_mul_half,one_mul]

lemma scale_price (s j) : Price (-(2*bill s)) (scaleRow s j) := by
  have h : Price 0 (EE.half : KC) := by simpa [EE.half] using Loom.price_half
  exact (h.mul ((exactPrice_alpha s).low.mul (low_weight s j)).inv.ofK).mono
    (by linarith [shrink_bill s])

def call (s : Stage) (i : Beat) (y : Song) (j : Fin 4) : Scalar :=
  wrap s.ξ (label s i) fun _ u => scaleRow s j * y u j

def cord (s : Stage) (i : Beat) (y : Song) : VF :=
  fun X j => edge s (bump (rise s) 0) (call s i y j) X

variable {y : Song}

lemma lifts_call {A B : Type} [Reps A B] {U : Set A}
    {b : A → Beat} {v : A → Song} {X : A → K4}
    (s) (hb : LiftsOn b U) (hv : Rows v U) (hx : LiftsOn X U) (j) :
    LiftsOn (fun k => call s (b k) (v k) j (X k)) U :=
  let l := (lifts_label s).comp hb (fun _ _ => trivial)
  ((l.fst.fst.mul (hx.apply 0)).add (l.fst.snd.mul (hx.apply 1))).phase.mul
    ((LiftsOn.const _).mul ((hv.evalOn LiftsOn.id (hx.apply 3) (fun _ => id)).apply j))

lemma house_cord (d : Dial s) : House (rise s) (cord s i y) :=
  fun _ hx => funext fun _ => house_bump d _ _ hx

lemma flat_call (s j) : Cal.D 2 (call s i y j) X = 0 := by
  have v : HasDifZ (fun x => call s i y j (Function.update X 2 x)) (X 2) 1 0 := by
    simp [call,wrap]
    apply HasDifZ.const
  change difZ _ X (Pi.single 2 1) = _
  simpa using (normal_hasDifZ_iff.mp v).difZ

lemma flat_cord (d : Dial s) (he : rise s < e) (hx : X ∈ bank e) (j) :
    Cal.D 2 (fun X => cord s i y X j) X = 0 :=
  (D_eqOn bank_wide (plateau_bump d he _) 2 hx).trans (flat_call s j)

lemma cord_mid (d : Dial s) (u j) :
    cord s i y (section4 0 u) j = scaleRow s j * y u j := by
  have h : section4 0 u ∈ bank d.w := show Price d.w (0 : K) from .zero
  rw [cord, plateau_bump d d.floor _ h]
  have h' : section4 0 u = shot s.ξ 0 u := by rw [shot,zero_mul]
  rw [call,h',wrap_shot d.grid]

lemma cast_call (d : Dial s) (j t) :
    castAt s (call s i y j) t = scaleRow s j • (fun u => y u j) :=
  funext fun _ => wrap_shot d.grid _ _

namespace Window
variable {c c' w : ℝ} (a : Window s c c' w)

def rungTask := task a.slow (RungIn false s w) (fun h => h.tick)

section
variable [ArcTheory] [ElemTheory]

lemma cord_ear (hy : RungIn false s w i y) (j) :
    Ear a.slow (label s i) (fun X => cord s i y X j) := by
  have h : rise s ≤ a.slow.R := a.slow.floor.le.trans a.slow.rad
  refine ear_edge ((uniform_bump _ _).mono' h)
    ((house_bump a.slow _ _).mono (foot_rise s).le)
    (lifts_call s (.const _) (const_rows hy.uniform.lifts) .id j) ?_ ?_ ?_
  · unfold call
    apply flo_wrap a.slow.grid
    intro t u k hk
    rw [hy.twist u k hk, Pi.smul_apply]
    exact mul_left_comm ..
  · intro t u
    change Hol (fun v : K × K => castAt s (call s i y j) v.1 v.2) _
    rw [show (fun v : K × K => castAt s (call s i y j) v.1 v.2) =
      (fun v => scaleRow s j * y v.2 j) from
      funext fun v => congrFun (cast_call a.slow j v.1) v.2]
    exact (Hol.const _).mul (((hy.uniform.hol u).comp Hol.id.snd (fun _ h => h.2)).apply j)
  · intro t
    rw [cast_call a.slow]
    have ht : TallSong s i w y := hy.zone
    exact (ht j).smul _

lemma cord_program : Cord a.rungTask 2 (fun _ => cord s) := by
  refine ⟨fun j => ⟨fun _ h => a.cord_ear h j, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun _ _ hp X => ((bump_price _ _ (lane s X)).mul
      ((Price.phase _).mul ((scale_price s j).mul (hp (X 3) j)))).mono (by linarith)
  · intros; rw [sub_self]; exact .zero
  · intros; funext; simp [cord,edge,call,wrap,mul_add]
  · intro _ _ _ c _ _
    funext; simp [cord,edge,call,wrap]; ring
  · intro _ A B _ U b v p _ hb hv _ _
    let hm := (uniform_bump (rise s) 0).lifts
    let hl := a.slow.lifts_lane
    exact (const_rows (hm.comp hl (fun _ _ => trivial))).mul
      (lifts_call s (hb.comp LiftsOn.id.fst (fun _ h => h.1))
        (reindex_rows hv LiftsOn.id.fst (fun _ h => h.1)) LiftsOn.id.snd j)

def rungBoard (m : Motor a.slow) : Board a.rungTask (s.fy c') 2 where
  m := m
  r := 0
  x := fun _ _ _ => 0
  y := fun _ => cord s
  lo := a.outer
  hi := a.low
  pr := .zero
  cable := .zero
  cord := a.cord_program
  sym := fun _ _ => .zero
  outer := fun _ _ _ _ => rfl
  inside := fun _ _ => house_cord a.slow
  flat := fun _ _ => flat_cord a.slow a.outer

end

variable [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory] [ElemTheory]
  [IntegrationTheory] [GenericTheory] [Cal.ZoomTheory] [EE.Theory] [PlaneTheory]

lemma rung (m : Motor a.slow) (hg : Calm s G) :
    Rung false s G c c' w (fun i y => write s ((a.rungBoard m).net G i y)) := by
  let b := a.rungBoard m
  have k := b.net_cable.keen (by norm_num)
  refine ⟨k.plain hg,?_,fun y p => k.price hg y p.price⟩
  intro i y hy
  have hs := b.normal hg hy
  have hf := b.net_cable.reg hg hy
  have ch := b.net_cable.chime hg hy
  have le : a.slow.R ≤ shrink s + s.bandN := by simpa [slow] using (shrink_pos s).le
  have sl := write_sleeve ch hy.tick le b.house
  refine ⟨sl.toProfile, EvenShell.of_fine a.valid
    (sl.support.trans (gap_subset a.ease.d'_pos.le))
    (fun _ => write_fine (ch.fine _) (by simp [slow])),
    sl.support, hs.penF _, ?_, ?_⟩
  · intro X hx
    rw [write_surface (h:=0) hg hf hs.1]
    · apply Matrix.ext; simp [keepOff]
    · rw [send,penDen_zero]; exact b.net_tangent hg hy a.narrow hx
  · funext u j
    rw [tuneRow,row_pen hg hf hs.1,dil_sec4,mul_zero,
      b.mid hg hy rfl (show (section4 0 u) 2 = 0 from rfl)]
    change 2 * (feeRow s j • cord s i y (section4 0 u) j) = _
    rw [cord_mid a.slow,scale_pull]

end Window

lemma high [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory] [ElemTheory]
  [IntegrationTheory] [GenericTheory] [Cal.ZoomTheory] [EE.Theory]
    [FourierTheory] [PlaneTheory] [Jaw] (hs : s.Valid) : GapPart false s where
  teeth {_ c c' w} ho he low hi :=
    let a : Window s c c' w := ⟨hs,he,low,hi,grid_geo hs⟩
    ⟨_, a.teeth (motor _) ho⟩
  rung {_ c c' w} hg he low hi :=
    let a : Window s c c' w := ⟨hs,he,low,hi,grid_geo hs⟩
    ⟨_, a.rung (motor _) hg⟩

/-! ## Slot for the gauge splice

The working radius near the seam is `shrink`, i.e. unit scale
in pen. Fatten sets to wide sets with this width.
-/

namespace Seam

abbrev radius := shrink
abbrev field (s : Stage) := s.fy (5*s.w)
abbrev highFee (s : Stage) := s.fy (9*s.w)

def station (s : Stage) (X : K4) := s.α⁻¹ * lane s X

lemma field_lo (s : Stage) : rise s < field s := by xpay s.weight_pos []
lemma field_hi (s : Stage) : field s < highFee s := by xpay s.weight_pos []
lemma high_band (s : Stage) : highFee s ≤ s.bandN := by xpay s.weight_pos []
lemma field_radius (s : Stage) : field s ≤ radius s :=
  (field_hi s).le.trans ((high_band s).trans (shrink_band s))
lemma foot_field (s : Stage) : foot s ≤ field s :=
  (foot_rise s).le.trans (field_lo s).le

lemma sta_dil (s : Stage) (X) : station s (dil s.α X) = lane s X := by
  rw [station,lane_dil,inv_mul_cancel_left₀ (ne s)]

lemma sta_price : Price 0 (station s X) ↔ Price (radius s) (lane s X) := by
  rw [← mul_inv_cancel_left₀ (ne s) (lane s X), price_alpha_mul]
  simp [radius,station]

def fat (s : Stage) (P : K → Prop) : Set K4 :=
  {Y | ∃ X, P (station s X) ∧ Y ∈ disc (radius s) X}

lemma fat_wide (s P) : WideZ (fat s P) := by
  refine ⟨radius s,?_⟩
  rintro Y ⟨X,h,v⟩ Z hz
  exact ⟨X,h,disc_subset v hz⟩

lemma fat_intro {P : K → Prop} (h : P (station s X)) : X ∈ fat s P :=
  ⟨X,h,by simp⟩

private abbrev unit (s : Stage) (X : K4) := s.α * s.ξ (X 3)

lemma drift (d : Dial s) {Y : K4} (hy : Y ∈ disc (radius s) X)
    {c : K} (hc : Price 0 c) :
    (station s X ≤ c → station s Y ≤ c + 1) ∧
    (c ≤ station s X → c - 1 ≤ station s Y) := by
  have p Z : 0 < unit s Z := mul_pos (alpha_pos s) (d.grid.pos _)
  have l : Low (radius s) (unit s Y) := by
    simpa using (exactPrice_alpha s).low.mul (d.grid.exact (Y 3)).low
  have v : High (radius s) (unit s Y - unit s X) := by
    have q : Price 0 s.α := (exactPrice_alpha s).price.mono (shrink_pos s).le
    rw [unit,unit,←mul_sub,mul_comm]
    simpa using (d.grid.high (show High (radius s) (Y 3 - X 3) from
      (mem_disc.mp hy).apply 3)).mul_price q
  have w := v.mul_price hc
  rw [add_zero] at w
  have r : High (radius s) (Y 2 - X 2) := (mem_disc.mp hy).apply 2
  have z := (r.sub w).abs_lt l
  rw [abs_of_pos (p Y),abs_lt] at z
  have eq Z : station s Z = Z 2 / unit s Z := by
    rw [station,lane,unit]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
  rw [eq,eq Y,div_le_iff₀ (p X),div_le_iff₀ (p Y),le_div_iff₀ (p X),le_div_iff₀ (p Y)]
  constructor <;> intro <;> linarith

def left (s : Stage) := fat s (· ≤ 2)
def right (s : Stage) := fat s (5 ≤ ·)
def slot (s : Stage) := fat s (fun y => -2 ≤ y ∧ y ≤ 5)

section
omit [Request] [Design] [Forecast]
lemma two : Price 0 (2 : K) := by simpa using (Price.natCast (A:=K) 2)
lemma five : Price 0 (5 : K) := by simpa using (Price.natCast (A:=K) 5)

def step (c t : K) : KC := K.smoothTransition (t-c)
def tape (t : K) := step (-7) t * step (-7) (-t)

lemma step_price (c) : Price 0 (step c) := fun _ => (Price.smoothTransition _).ofK
lemma tape_price : Price 0 tape := fun _ => ((step_price _ _).mul (step_price _ _)).mono (by simp)

lemma step0 {c} (ht : t ≤ c) : step c t = 0 := by
  simp [step,K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)]

lemma step1 {c} (ht : c + 1 ≤ t) : step c t = 1 := by
  simp [step,K.smoothTransition.one_of_one_le (show 1 ≤ t-c from by linarith)]

lemma tape1 (ht : |t| ≤ 6) : tape t = 1 := by
  rw [abs_le] at ht
  rw [tape,step1 (by linarith),step1 (by linarith),one_mul]

lemma tape0 (ht : ¬Price 0 t) : tape t = 0 := by
  have h : ¬ |t| ≤ 7 :=
    fun e => ht ((show Price 0 (7 : K) from by simpa using
      (Price.natCast (A:=K) 7)).of_abs_le (by simpa))
  rw [abs_le] at h
  rw [tape]
  by_cases h' : t ≤ -7
  · rw [step0 h', zero_mul]
  · rw [step0 (show -t ≤ -7 from by by_contra!; exact h ⟨by linarith,by linarith⟩),mul_zero]

lemma uniform_scale {v : K → KC} (hv : UniformZ 0 v) {e} {c : K} (hc : Price (-e) c) :
    UniformZ e (fun t => v (t*c)) :=
  ⟨hv.lifts.comp (LiftsOn.id.mul (.const c)) (fun _ _ => trivial),
   fun t => (hv.hol (t*c)).comp (Hol.id.mul (.const c)) fun y hy => by
     rw [mem_disc, ←sub_mul]
     simpa using (mem_disc.mp hy).mul_price hc⟩

variable [ElemTheory]

lemma uniform_step (c) : UniformZ 0 (step c) :=
  let h : UniformZ 0 K.smoothTransition := ⟨LiftsOn.id.smoothTransition, hol_smoothTransition⟩
  by unfold step; simp_rw [sub_eq_add_neg]; exact (h.translate (-c)).ofK

lemma uniform_tape : UniformZ 0 tape :=
  let a := uniform_step (-7)
  have b : UniformZ 0 (fun t => step (-7) (-t)) := by
    simpa using uniform_scale a (e:=0) (c:= -1) (by rw [neg_zero]; exact Price.one.neg)
  ⟨a.lifts.mul b.lifts,fun t => (a.hol t).mul (b.hol t)⟩
end

lemma warp (s : Stage) (X) : |station s X| ≤ 2 ∨ 5 ≤ |station s X| →
    X ∈ left s ∪ right s := by
  rintro (h|h)
  · exact .inl (fat_intro (abs_le.mp h).2)
  · rcases le_abs.mp h with h|h
    · exact .inr (fat_intro h)
    · exact .inl (fat_intro (by change _ ≤ (2:K); linarith))

lemma right_slot (h : -2 ≤ station s X) : X ∈ right s ∪ slot s := by
  rcases le_total 5 (station s X) with q|q
  · exact .inl (fat_intro q)
  · exact .inr (fat_intro ⟨h,q⟩)

lemma slot_bound (d : Dial s) (hx : X ∈ slot s) : |station s X| ≤ 6 := by
  obtain ⟨Y,⟨h,k⟩,hy⟩ := hx
  exact abs_le.mpr ⟨by linarith [(drift d hy two.neg).2 h],
    by linarith [(drift d hy five).1 k]⟩

lemma slot_bank (d : Dial s) (hx : X ∈ slot s) : X ∈ bank (radius s) := by
  apply d.price_lane.mp
  rw [← sta_price]
  exact ((show Price 0 (6 : K) by simpa using Price.natCast (A:=K) 6).of_abs_le
    (by simpa using slot_bound d hx))

structure Site (s : Stage) : Prop where
  valid : s.Valid
  grid : Grid s.ξ (geo s)

lemma slot_lane {v : ℝ} (ht : ¬Price 0 t) (ha : Admits s t v)
    (hx : lane s X ∈ disc v t) : ¬Price 0 (lane s X) :=
  fun h => ht ((ha.price_iff hx le_rfl).mp h)

lemma slot_far (d : Dial s) (hx : ¬Price 0 (lane s X)) :
    dil s.α X ∉ bank (radius s) := by
  intro h
  have v := sta_price.mpr ((d.price_lane).mpr h)
  rw [sta_dil] at v
  exact hx v

lemma slot_normal (hx : ¬Price 0 (lane s X)) : 5 ≤ |lane s X| := by
  by_contra! h
  exact hx (five.of_abs_le (by simpa using h.le))

namespace Site
variable (a : Site s)

def dial : Dial s where
  R := radius s
  w := highFee s
  row := shrink_band s
  upper := by xpay s.weight_pos []
  floor := (field_lo s).trans (field_hi s)
  cap := high_band s
  valid := a.valid
  grid := a.grid

def shutter [ElemTheory] : Shutter a.dial (field s) where
  left := left s
  right := right s
  slot := slot s
  left_wide := fat_wide _ _
  right_wide := fat_wide _ _
  slot_wide := fat_wide _ _
  cover X := by
    rcases le_total (-2) (station s X) with h|h
    · exact .inr (right_slot h)
    · exact .inl (fat_intro (h.trans (by norm_num)))
  v t := step 3 (s.α⁻¹ * t)
  price _ := step_price _ _
  uniform := by simp_rw [mul_comm s.α⁻¹]; exact uniform_scale (uniform_step 3) (invprice s)
  zero := by
    rintro X ⟨Y,h,hy⟩
    apply step0; change station s X ≤ _
    linarith [(drift a.dial hy two).1 h]
  one := by
    rintro X ⟨Y,h,hy⟩
    apply step1; change _ ≤ station s X
    linarith [(drift a.dial hy five).2 h]
  west := by
    intro X h
    have v : lane s X ≤ 0 := by linarith [((far_lane a.dial).mpr h).2]
    exact fat_intro (((mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (alpha_pos s).le) v)).trans
      (by norm_num))
  east := by
    intro X h
    have v : 0 ≤ station s X :=
      mul_nonneg (inv_nonneg.mpr (alpha_pos s).le)
        (by simpa using ((far_lane a.dial).mpr h).2)
    exact (right_slot ((by norm_num : (-2:K) ≤ 0).trans v)).resolve_right
      (fun hx => h.1 (bank_anti (field_radius s) (slot_bank a.dial hx)))

def job := task a.dial (NeedleIn s) (fun h => h.tick)

def pick (s : Stage) (t : K) := tape (s.α⁻¹*t)

def first (s : Stage) (G : Rest) (i : Beat) (v : Ribbon) :=
  read s (test s G i v)

def seed (s : Stage) (G : Rest) (i : Beat) (v : Ribbon) :=
  edge s (pick s) (first s G i v)

variable {v : Ribbon}

lemma test_in (hv : NeedleIn s i v) : TestIn s i v := ⟨hv.pad,hv.free,hv.tick,hv.static⟩

lemma pick_price (s) : Price 0 (pick s) := fun _ => tape_price _

lemma seed_eq (hx : |station s X| ≤ 6) : seed s G i v X = first s G i v X := by
  rw [seed,edge,pick,←station,tape1 hx,one_smul]

include a

lemma seed_house : House (radius s) (seed s G i v) := by
  intro X hx
  have h : ¬Price 0 (station s X) :=
    fun p => hx (a.dial.price_lane.mp (sta_price.mp p))
  rw [seed,edge,pick,←station,tape0 h,zero_smul]; rfl

omit a in
lemma pull (ht : Price (radius s) t) : Price 0 (s.α⁻¹*t) :=
  ((invprice s).mul ht).mono (by simp [radius])

section
variable [ElemTheory]

lemma pick_uniform : UniformZ a.dial.R (pick s) := by
  unfold pick
  simp_rw [mul_comm s.α⁻¹]
  exact uniform_scale uniform_tape (invprice s)

lemma lifts_pick : Lifts (fun X => pick s (lane s X)) :=
  a.pick_uniform.lifts.comp a.dial.lifts_lane (fun _ _ => trivial)
end

variable [Test]

lemma profile_first (hg : Calm s G) (hv : NeedleIn s i v) :
    Profile (label s i) (first s G i v) :=
  ((Test.rules a.valid hg).band (test_in hv)).toProfile.penF (inv_ne_zero (ne s))

lemma normal (hg : Calm s G) (hv : NeedleIn s i v) : NormalF (seed s G i v) :=
  (((Test.rules a.valid hg).normal (test_in hv)).penF _).smul _

lemma germ [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory]
    (hg : Calm s G) (hv : NeedleIn s i v) :
    Set.EqOn (G.L (seed s G i v)) 0 (slot s) := by
  refine (dais_L.eqOn hg (fat_wide _ _)
    (fun _ hx => seed_eq (slot_bound a.dial hx))).trans ?_
  let tr := Test.rules a.valid hg
  let v' := test_in hv
  intro X hx
  exact read_van hg (tr.band v').reg (tr.normal v').sym
    (tr.jacobi v' _ (core_of_price (pull (slot_bank a.dial hx))))

lemma plain [ElemTheory] (hg : Calm s G) : Plain a.job.ok (seed s G) := by
  let tl := (Test.tools a.valid).linear hg
  refine ⟨fun v w => ?_,fun c v => ?_,fun b v h _ => ?_⟩
  · simp only [seed,first,read,tl.add (test_in v) (test_in w),penF_add]
    funext Y; exact smul_add ..
  · simp only [seed,first,read,tl.smul c (test_in v),penF_smul]
    funext Y; exact smul_comm _ c _
  · exact LiftsOn.smul (const_rows a.lifts_pick)
      (rows_penF (tl.rows b v (fun j hj => .inl (test_in (h j hj)))) _)

omit [Test] in
lemma tall [Jaw] (hg : Calm s G) (hv : NeedleIn s i v) (t j k) :
    Tall (lab s i).ell a.dial.w (fun u => castAt s (seed s G i v) t u j k) := by
  by_cases ht : Price (radius s) t
  · have e := (Jaw.seed a.valid hg).tall hv _ (pull ht) j k
    simp only [seed,castAt,edge,lane_shot a.dial,first,read, Matrix.smul_apply,
      penF_apply,dil_shot]
    exact (tall_scale e _).smul _
  · rw [a.seed_house.cast_zero a.dial ht]
    exact .zero

variable [Jaw] [ElemTheory]

omit [Test] in
lemma fine (hg : Calm s G) (hv : NeedleIn s i v) (t) :
    Fine s (seed s G i v) t a.dial.R := by
  by_cases ht : Price (radius s) t
  · have e := (Jaw.seed a.valid hg).fine hv _ (pull ht)
    exact fine_edge a.dial (a.pick_uniform.hol _) (Cone.penF e (invprice s) (by simp [dial,radius]))
  · exact a.seed_house.fine_zero a.dial ht le_rfl

lemma sound (hg : Calm s G) (hv : NeedleIn s i v) :
    Chime a.dial (label s i) (seed s G i v) := by
  refine ⟨fun j k => ?_⟩
  have p := a.profile_first hg hv
  exact {
    lifts := a.lifts_pick.smul (p.reg.lifts.entry j k)
    flo := fun X y u l hl => by
      simp only [seed,edge]
      rw [a.dial.still_lane X y u l hl,p.flo X y u l hl,smul_comm]; rfl
    house := fun _ hx => congrArg (fun y => y j k)
      (a.seed_house.mono ((foot_field s).trans (field_radius s)) hx)
    fine := fun t => (a.fine hg hv t).entry j k
    tall := fun t => a.tall hg hv t j k
  }

lemma cable : Cable a.job 50000004 (seed s) := by
  have r : localToll s = 50000000 * bill s := by change s.weight * _ = _ * (s.weight * _); ring
  refine .build (fun hg h => a.sound hg h) a.plain ?_ ?_
  · intro G i v p hg hv hp X
    have h : Price (p-localToll s) (test s G i v) :=
      (((Test.tools a.valid).linear hg).price (test_in hv) hp).mono
        (by linarith [(Mend.budget s).1])
    exact ((pick_price s (lane s X)).smul (read_price s h X)).mono (by linarith)
  · intro G H δ i v p hg hh hc hv hp X
    have h := (Jaw.seed a.valid hg).lip hh hc hv hp
    rw [Pi.sub_apply,seed,seed,edge,edge,←smul_sub,first,first,←Pi.sub_apply,read,←penF_sub]
    exact ((pick_price s (lane s X)).smul (read_price s h X)).mono (by linarith [geo_pos s])

variable [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory]

def splice (m : Motor a.dial) : Splice a.job (field s) 50000004 where
  toShutter := a.shutter
  m := m
  lo := field_lo s
  hi := field_hi s
  x := seed s
  cable := a.cable
  normal := a.normal
  core := fun _ _ => a.seed_house
  germ := a.germ

variable [IntegrationTheory] [GenericTheory] [Cal.ZoomTheory] [EE.Theory]

lemma patch (m : Motor a.dial) :
    Patch s (fun o G i v => write s ((a.splice m).net o G i v)) := by
  let b := a.splice m
  have le : a.dial.R ≤ shrink s + s.bandN := by
    simpa [dial,radius] using (bandN_pos s).le
  have cost : (50000004+14+3)*bill s ≤ 3 * localToll s := by xpay s.weight_pos []
  refine {
    plain := fun _ hg => (b.net_cable _).plain_write hg
    price := fun _ hg hv hp => ((b.net_cable _).price_write hg hv hp).mono
      (by linarith [bill_pos s])
    lip := fun _ hg hh hc hv hp => ((b.net_cable _).lip_write hg hh hc hv hp).mono
      (by linarith)
    seam := fun {G i v} _ _ X h => ?_
    solves := fun {o G i v} ho hg hv => ?_
  }
  swap
  · have bound : |station s (dil s.α X)| ≤ 6 := by rw [sta_dil]; linarith
    rw [←Pi.sub_apply,write,←penF_sub,b.seam]
    change write s (seed s G i v) X = test s G i v X
    refine Eq.trans (b := write s (first s G i v) X) ?_ (by rw [first,write_read])
    apply Matrix.ext
    simp [write,penF_apply,seed_eq bound]
  · have hs := b.sym (k:=i) (g:=v) hg hv o
    have hf := (b.net_cable o).reg (i:=i) (f:=v) hg hv
    have ch := (b.net_cable o).chime (i:=i) (f:=v) hg hv
    have sm := b.small (k:=i) (g:=v) hg hv o
    have sl := write_sleeve ch hv.tick le sm
    have st : Straight s (write s (b.net o G i v)) :=
      ⟨hs.penF _, fun X hx => write_zero
        (b.normal_net hg hv o (warp s (dil s.α X) (by rwa [sta_dil])))⟩
    refine ⟨sl,st,?_,?_⟩
    · intro t p ha
      by_cases ht : Price 0 t
      · exact write_fine (ch.fine _) (by simpa [Site.dial,radius] using ha.nonneg ht)
      by_cases hp : Price (field s) (s.α * t)
      swap; · exact outside a.dial sm ((field_hi s).le.trans (high_band s)) ha hp
      apply (Jaw.rapid a.valid hg).speed (f:=0) hv.tick sl.reg sl.flo st.sym
        (hp.mono (foot_field s)) ha.cost .zero .zero .zero .zero (fun r _ => sl.fine r)
      · exact fun X hx => st.fall X (.inr (slot_normal (slot_lane ht ha hx)))
      · intro X hx
        exact write_surface hg hf hs (fun j k _ _ => by
          have v0 := b.house_net_L (k:=i) (g:=v) hg hv o (slot_far a.dial (slot_lane ht ha hx))
          rw [v0,send,penDen_zero])
    · intro X hx
      change -2 ≤ o * lane s X at hx
      apply write_van hg hf hs
      rcases ho with rfl|rfl
      · exact b.pos_L hg hv (right_slot (by rwa [sta_dil,←one_mul (lane s X)]))
      · apply b.neg_L hg hv
        change _ ∈ fat s (· ≤ 2)
        apply fat_intro
        rw [sta_dil]; linarith

end Site
end Seam
end Duct

omit [Zoom] [Request] [Design] [Forecast] in
theorem ell [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory] [ElemTheory]
    [IntegrationTheory] [GenericTheory] [Cal.ZoomTheory] [EE.Theory]
    [FourierTheory] [PlaneTheory] [Jaw] [Test] : Ell where
  high hs := Duct.high hs
  patch := by
    intro _ _ _ _ s hs
    let a : Duct.Seam.Site s := ⟨hs,Duct.grid_geo hs⟩
    exact ⟨_, a.patch (Duct.motor _)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Soft.ell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft
