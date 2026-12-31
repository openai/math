module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Sheet
import OAI.Analysis.AsymptoticField.ElemJet
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Normalized chart symbols

Coefficients for graphs (in particular length), flux and the potential,
at independent normalized arguments for area and slope. They have unit
jet bounds; they and their derivatives have exact repetition properties.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.MovingLoop

open Analysis.AsymptoticField Set Meridian
open scoped FastCol

variable [Scale]

namespace Sheet

/-!
## Chart invariance

Periodicity and pauses, also for functions defined outside the
tubes. The values there don't matter physically; this convention
allows global equalities without tube bookkeeping.
-/

section

/-- The two types of exact repetition. -/
inductive Echo (p : Plane) : Plane → Prop
| cycle : Echo p (p + (0, 1))
| pause {q} : Paused p.1 q.1 → p.2 = q.2 → Echo p q

open Filter Topology

theorem open_paused : IsOpen {w : Plane | Paused w.1 w.2} := by
  unfold Paused
  apply IsOpen.union
  · exact (isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt continuous_snd continuous_const)
  apply IsOpen.union
  · exact (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
      (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const)
  · exact (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const continuous_snd)

/-- Echoes include equality of all local derivatives: the repetition
echoes nearby too. -/
theorem Echo.localize {p q} (h : Echo p q) :
    ∀ᶠ z : Plane in 𝓝 0, Echo (z + p) (z + q) := by
  cases h with
  | cycle =>
    filter_upwards with z
    rw [← add_assoc]
    exact .cycle
  | pause hp e =>
    have c : Continuous (fun z : Plane => (z.1 + p.1, z.1 + q.1)) := by fun_prop
    filter_upwards [c.continuousAt (open_paused.mem_nhds (by simpa))] with z hz
    exact .pause hz (by simp [e])

section
variable {X Z : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

theorem dirDerivWithin_germ {f : X → Z} {p q : X}
    (he : (fun z => f (z + p)) =ᶠ[𝓝 0] fun z => f (z + q)) (v) :
    dirDerivWithin univ v f p = dirDerivWithin univ v f q := by
  have d : dirDerivWithin univ v (fun z => f (z + p)) 0 =
    dirDerivWithin univ v (fun z => f (z + q)) 0 :=
    cds_congr_nhds he [v]
  simpa only [dirDerivWithin_comp_add_right, zero_add] using d

theorem dirDerivWithin_echo {f : Plane → Z} (hf : ∀ ⦃p q⦄, Echo p q → f p = f q)
    {p q} (h : Echo p q) (v) :
    dirDerivWithin univ v f p = dirDerivWithin univ v f q :=
  dirDerivWithin_germ (h.localize.mono (fun _ hz => hf hz)) v

theorem dirDerivWithin_echo' {f : Plane × X → Z}
    (hf : ∀ ⦃p q⦄, Echo p q → ∀ x, f (p, x) = f (q, x))
    {p q} (h : Echo p q) (x) (v) :
    dirDerivWithin univ v f (p, x) = dirDerivWithin univ v f (q, x) := by
  refine dirDerivWithin_germ ?_ _
  have c : Tendsto Prod.fst (𝓝 (0 : Plane × X)) (𝓝 0) := continuous_fst.continuousAt
  filter_upwards [c.eventually h.localize] with z hz
  exact hf hz _

theorem dirDerivWithin_flat {f : X → Z} {p v : X}
    (he : (fun s : 𝓡 => f (p + s • v)) =ᶠ[𝓝 0] fun _ => f p) :
    dirDerivWithin univ v f p = 0 := by
  rw [dirDerivWithin_univ]
  by_cases hf : DifferentiableAt 𝓡 f p
  · exact (hf.hasFDerivAt.hasLineDerivAt v).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)
  · rw [fderiv_zero_of_not_differentiableAt hf]
    rfl

end

variable [MovingLoop] [Wind]

variable [Params] [hr : Room]
include hr

namespace Echo
variable {p q : Plane} (h : Echo p q)
include h

theorem positions : Y p = Y q ∧ g p = g q ∧ nu p = nu q := by
  cases h with
  | cycle => exact ⟨(period_Y _).symm, (period_g _).symm, (Room.period_nu _).symm⟩
  | pause ht e =>
    obtain ⟨t, x⟩ := p
    obtain ⟨s, y⟩ := q
    change x = y at e
    subst y
    exact ⟨(Paused.rest ht).Y _, (Paused.rest ht).g _, (Paused.rest ht).nu _⟩

theorem wind (v) : u (p.1, v) = u (q.1, v) := by
  cases h with
  | cycle => simp
  | pause ht _ => rw [(Paused.rest ht).u, (Paused.rest ht.symm).u]

theorem pot (v) : potential (p.1, v) = potential (q.1, v) := by
  cases h with
  | cycle => simp
  | pause ht _ => rw [(Paused.rest ht).potential, (Paused.rest ht.symm).potential]

theorem rad : r p = r q := congrArg Prod.fst h.positions.1

theorem chart_eq (v) : chart (p, v) = chart (q, v) := by
  simp only [chart, h.positions.1, h.positions.2.2]

theorem area_eq (v) : areaY (p, v) = areaY (q, v) := by
  rw [area, area, h.rad]
  unfold d k tangent
  rw [h.positions.2.1, h.positions.2.2,
    dirDerivWithin_echo (fun _ _ e => e.positions.1) h,
      dirDerivWithin_echo (fun _ _ e => e.positions.2.2) h]

theorem height_eq (v) : height (p, v) = height (q, v) := by
  simp only [height, h.rad, h.area_eq]

theorem chartY_eq (v) : chartY (p, v) = chartY (q, v) := by
  simp only [chartY, h.height_eq, h.chart_eq]

theorem dirDerivWithin_chartY_eq (b v) : dirDerivWithin univ b chartY
    (p, v) = dirDerivWithin univ b chartY (q, v) :=
  dirDerivWithin_echo' (fun _ _ e => e.chartY_eq) h _ _

theorem vert_eqn (v) : vert (p, v) = vert (q, v) := h.dirDerivWithin_chartY_eq _ v

theorem star (v) : vstar (p, v) = vstar (q, v) := by
  simp only [vstar, h.chartY_eq, h.vert_eqn, h.dirDerivWithin_chartY_eq, h.wind]

theorem prim (v) : vprim (p, v) = vprim (q, v) := by
  simp only [vprim, h.star]

end Echo

omit [MovingLoop] [Wind] [Params] hr in
private theorem on_pause {t} (h : Paused t t) (x) :
    ∀ᶠ s : 𝓡 in 𝓝 0, Echo ((t, x) + s • (1, 0)) (t, x) := by
  have hc : Continuous (fun s => (t + s, t)) := by fun_prop
  filter_upwards [hc.continuousAt (open_paused.mem_nhds (by simpa))] with s hs
  exact .pause (by simpa) (by simp)

theorem pause_m {t} (h : Paused t t) (x) : m (t, x) = 0 := by
  have e := dirDerivWithin_flat ((on_pause h x).mono (fun _ he => he.positions.2.1))
  rw [m, e, zero_div]

theorem pause_vstar {t} (h : Paused t t) (x v) : vstar ((t, x), v) = 0 := by
  have e : dirDerivWithin univ ((1, 0), 0) chartY ((t, x), v) = 0 :=
    dirDerivWithin_flat ((on_pause h x).mono (fun _ he => by simpa using he.chartY_eq v))
  simp [vstar, e, (Paused.rest h).u, wedge]

omit [MovingLoop] [Wind] [Params] hr in
private theorem cycle {U X : Type} [AddMonoid U] {f : Plane × U → X}
    (h : ∀ ⦃p q⦄, Echo p q → ∀ v, f (p, v) = f (q, v)) :
    Function.Periodic f ((0, 1), 0) := by
  rintro ⟨p, v⟩
  simpa using (h (.cycle (p := p)) v).symm

theorem period_height : Function.Periodic height ((0, 1), 0) := cycle (fun _ _ h => h.height_eq)
theorem period_chartY : Function.Periodic chartY ((0, 1), 0) := cycle (fun _ _ h => h.chartY_eq)

end

/-! ## Symbols and normalized arguments -/

theorem offTube_open : IsOpen offTube := isOpen_lt continuous_snd.norm continuous_const

local notation "R(" q ")" => ‖r (Prod.fst q)‖
local notation "C(" q ")" => offCap (Prod.fst q)

variable [MovingLoop]

theorem symbol_mk {f : Off → 𝓡} (r : RegularOn f offTube)
    (e : ∀ ⦃p q⦄, Echo p q → ∀ b, f (p, b) = f (q, b))
    (j : ∀ q ∈ offTube, JetBound C(q) f q 1) : Symbol f :=
  ⟨r, cycle e,
    fun h _ => e (.pause h rfl), fun h => j _ h⟩

theorem symbol_dirDerivWithin {f} (hf : Symbol f) {ab} (h : ‖ab‖ ≤ 1) :
    Symbol (dirDerivWithin univ (0, ab) f) := by
  have e ⦃p q⦄ (hp : Echo p q) (b) : f (p, b) = f (q, b) := by
    cases hp with
    | cycle => simpa using (hf.periodic (p, b)).symm
    | pause ht he =>
      exact (hf.pause ht p.2 b).trans (by rw [he])
  exact symbol_mk (hf.reg.cds_univ offTube_open [_]) (fun _ _ hp b => dirDerivWithin_echo' e hp b _)
    (fun _ hq => (hf.jet hq).cd ⟨zero_cap _, h⟩)

theorem off_base (q) : PositiveOrderJetBound C(q) Prod.fst q (cap q.1) :=
  positiveOrderJetBound_fst (zero_cap _) (fun _ h => h.1)

theorem ab_jet {q} (h : q ∈ offTube) : JetBound C(q) Prod.snd q 1 :=
  (positiveOrderJetBound_snd (by simp) (fun _ h => h.2)).cjet (le_of_lt h)

theorem regular_radius : Regular (fun q : Off => r q.1) := regular_r.after RegularOn.id.fst

theorem regular_offY : Regular offY :=
  RegularOn.id.fst.prod ((regular_radius.pow 2).mul RegularOn.id.snd.fst)

variable [Wind] [Params] [hr : Room]
include hr

theorem jet_radius (q) : JetBound C(q) (fun z => r z.1) q R(q) :=
  (Room.jet_r _).comp (off_base q)

theorem offY_mem {q} (hq : q ∈ offTube) : offY q ∈ areaTube := by
  change ‖q.2‖ < 1 at hq
  change ‖r q.1 ^ 2 * q.2.1‖ < R(q) ^ 2
  trop [hq, r_norm_pos q.1]

theorem off_map {q} (hq : q ∈ offTube) : PositiveOrderJetBound C(q) offY q (areaCap (offY q)) :=
  (off_base q).prod
    (((jet_radius q).pow 2).mul_one_right (ab_jet hq).fst).map

section Pull

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

theorem pull {f : Box → X} (hf : RegularOn f areaTube) :
    RegularOn (fun q => f (offY q)) offTube :=
  hf.comp regular_offY.onSet (fun _ => offY_mem)

end Pull

theorem Echo.off {X : Type} {f : Box → X} {p q} (h : Echo p q)
    (e : ∀ v, f (p, v) = f (q, v)) (b) : f (offY (p, b)) = f (offY (q, b)) := by
  simp only [offY, h.rad, e]

/-- Normalize a decaying coefficient at its own scale to get a unit symbol. -/
theorem symbol_div {f : Off → 𝓡} (n : ℕ) (hf : RegularOn f offTube)
    (he : ∀ ⦃p q⦄, Echo p q → ∀ b, f (p, b) = f (q, b))
    (hj : ∀ q ∈ offTube, JetBound C(q) f q (R(q) ^ n)) :
    Symbol (fun q => f q / r q.1 ^ n) := by
  have ne p := pow_ne_zero n (Room.r_pos p).ne'
  refine symbol_mk (hf.div (regular_radius.pow n).onSet (fun q _ => ne q.1))
    (fun p q h b => by simp only [he h, h.rad]) ?_
  exact fun q hq => ((hj q hq).div ((jet_radius q).pow n) (ne _) (by simp)).mono (div_self_le_one _)

theorem symbol_div1 {f : Off → 𝓡} (hf : RegularOn f offTube)
    (he : ∀ ⦃p q⦄, Echo p q → ∀ b, f (p, b) = f (q, b))
    (hj : ∀ q ∈ offTube, JetBound C(q) f q R(q)) :
    Symbol (fun q => f q / r q.1) := by
  simpa using symbol_div 1 hf he (by simpa only [pow_one])

theorem symbol_hHat : Symbol hHat :=
  symbol_div1 (pull reg_height) (fun _ _ h => h.off h.height_eq)
    (fun _ h => (jet_height (offY_mem h)).comp (off_map h))

theorem symbol_rHat : Symbol rHat :=
  symbol_div1 (pull reg_chartY.fst) (fun _ _ h b => congrArg Prod.fst (h.off h.chartY_eq b))
    (fun _ h => (jet_chartY_r (offY_mem h)).comp (off_map h))

theorem symbol_vHat : Symbol vHat :=
  symbol_div 2 (pull Flux.reg_vstar) (fun _ _ h => h.off h.star)
    (fun _ h => (Flux.star_jet (offY_mem h)).comp (off_map h))

theorem symbol_vpHat : Symbol vpHat :=
  symbol_div 4 (pull Flux.reg_vprim) (fun _ _ h => h.off h.prim)
    (fun _ h => (Flux.prim_jet (offY_mem h)).comp (off_map h))

omit [Wind] [Params] hr in
theorem symbols_pair {f : Off → Plane} (hf : RegularOn f offTube)
    (he : ∀ ⦃p q⦄, Echo p q → ∀ b, f (p, b) = f (q, b))
    (hj : ∀ q ∈ offTube, JetBound C(q) f q 1) :
    Symbol (fun q => (f q).1) ∧ Symbol (fun q => (f q).2) :=
  ⟨symbol_mk hf.fst (by intros; rw [he ‹_›]) (fun q h => (hj q h).fst),
    symbol_mk hf.snd (by intros; rw [he ‹_›]) (fun q h => (hj q h).snd)⟩

theorem symbol_chartY : Symbol (fun q => (chartY (offY q)).1) ∧
    Symbol (fun q => (chartY (offY q)).2) :=
  symbols_pair (pull reg_chartY) (fun _ _ h => h.off h.chartY_eq)
    (fun _ h => (jet_chartY (offY_mem h)).comp (off_map h))

theorem jet_off_vert {q} (h : q ∈ offTube) : JetBound C(q) (fun q => vert (offY q)) q R(q)⁻¹ :=
  (jet_vert (offY_mem h)).comp (off_map h)

omit [Wind] [Params] hr in
theorem reg_radius' : RegularOn (fun q => r q.1) offTube := regular_radius.onSet

theorem symbol_vectHat : Symbol (fun q => (vectHat q).1) ∧ Symbol (fun q => (vectHat q).2) :=
  symbols_pair (reg_radius'.smul (pull reg_vert))
    (fun _ _ h b => by simp only [vectHat, h.rad, h.off h.vert_eqn])
    (fun q h => ((jet_radius q).smul (jet_off_vert h)).mono (by trop))

theorem symbol_nHat : Symbol nHat := by
  have h := pull reg_vert
  refine symbol_mk ((reg_radius'.pow 2).mul ((h.fst.mul h.fst).add (h.snd.mul h.snd)))
    (fun _ _ h b => by simp only [nHat, h.rad, h.off h.vert_eqn]) ?_
  exact fun q h =>
    (((jet_radius q).pow 2).mul (jet_dot (jet_off_vert h) (jet_off_vert h))).mono (by trop)

theorem symbol_phiHat : Symbol phiHat := by
  have hrev : Regular (rev 0) := by
    apply RegularOn.pi
    intro i
    fin_cases i <;> simp [rev] <;> fun_prop
  refine symbol_mk (Room.regular_potential.after
    (RegularOn.id.fst.fst.prod (hrev.after (pull reg_chartY))))
    (fun _ _ h b => by simp only [phiHat, h.pot, h.off h.chartY_eq]) (fun q h => ?_)
  have j := jet_chartY (offY_mem h)
  have k : JetBound (areaCap (offY q)) (fun x => rev 0 (chartY x)) (offY q) 1 := by
    unfold rev
    jets
    simp
  have e := JetBound.comp (f := fun w => (w.1.1, rev 0 (chartY w)))
    (Room.jet_potential _ k.norm) (Flux.eval_map k)
  exact e.comp (off_map h)

omit [Wind] [Params] hr in
theorem off_zero (p) : offY (p, 0) = (p, 0) := by simp [offY]

theorem dirDerivWithin_vpHat_zero (b p) : dirDerivWithin univ (0, b) vpHat (p, 0) = 0 := by
  have m : (p, (0 : Plane)) ∈ offTube := by change ‖(0 : Plane)‖ < 1; simp
  rw [← (symbol_vpHat.reg.regAt (offTube_open.mem_nhds m)).dirDerivWithin_right]
  have j : HasRegularDerivAlongAt (0 : Plane) b (fun z => offY (p, z)) (0, r p ^ 2 * b.1) := by
    unfold offY
    dsimp only
    jets
    simp
  have e := ((j.after vprim (Flux.reg_vprim.regAt (areaTube_open.mem_nhds
    (offY_mem m)))).div_const (r p ^ 4)).eqn
  unfold vpHat
  rw [e, off_zero, show ((0 : Plane), r p ^ 2 * b.1) = (r p ^ 2 * b.1) • Flux.y by simp [Flux.y],
    dirDerivWithin_smul_dir, Flux.y, Flux.dirDerivWithin_vprim
      (zero_mem_areaTube p), Flux.star_zero, smul_zero, zero_div]

theorem vHat_zero (p) : vHat (p, 0) = 0 := by rw [vHat, off_zero, Flux.star_zero, zero_div]

omit [Params] hr in
theorem vpHat_zero (p) : vpHat (p, 0) = 0 := by rw [vpHat, off_zero, Flux.prim_zero, zero_div]

theorem norm_rHat {q} (h : q ∈ offTube) : ‖rHat q‖ = 1 := by
  rw [rHat, chartY, norm_div,
    (chart_ok (height_ok (offY_mem h)).1).2]
  exact div_self (r_norm_pos _).ne'

theorem symbol_inv_rHat : Symbol (fun q => (rHat q)⁻¹) := by
  have n {q} (h : q ∈ offTube) : rHat q ≠ 0 :=
    norm_pos_iff.mp (by rw [norm_rHat h]; simp)
  have s := symbol_rHat
  exact ⟨s.reg.inv (fun _ h => n h), fun p => congrArg Inv.inv (s.periodic p),
    fun h x b => congrArg Inv.inv (s.pause h x b),
    fun h => ((s.jet h).inv (n h) (norm_rHat h).ge).mono (by simp)⟩

/-!
## Length factor of graphs in the area chart

As in A4, the perturbation of this factor is quadratic in reference
radius (or better); near the axis, the axial component of the tangent
doesn't change at all.
-/

local notation "G(" q ")" => ‖g (Prod.fst q)‖

theorem reg_l : RegularOn lHat offTube :=
  ((regular_inv_g.after RegularOn.id.fst).smul
    (pull (reg_chartY.cds_univ areaTube_open [Flux.x]))).add
    (((reg_radius'.pow 2).mul RegularOn.id.snd.snd).smul (pull reg_vert))

theorem Echo.l {p q} (h : Echo p q) (b) : lHat (p, b) = lHat (q, b) := by
  simp only [lHat, h.positions.2.1, h.rad, h.off (h.dirDerivWithin_chartY_eq _), h.off h.vert_eqn]

omit [Wind] [Params] hr in
theorem jet_dirDerivWithin_x {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] {f : Box → E} {w A}
    (hf : JetBound (areaCap w) f w A) :
    JetBound (areaCap w) (dirDerivWithin univ Flux.x f) w (A * G(w)) := by
  have hm : (g w.1)⁻¹ • Flux.x ∈ areaCap w := by simp [areaCap, cap, Flux.x]
  simpa using hf.dirDerivWithin_of_smul_mem (inv_ne_zero (g_pos _).ne') hm

theorem jet_lHat {q} (h : q ∈ offTube) : JetBound C(q) lHat q 1 ∧
    JetBound C(q) (fun z => (lHat z).1) q R(q) := by
  have w := offY_mem h
  have i := (jet_inv_g _).comp (off_base q)
  have b := ((jet_radius q).pow 2).mul_one_right (ab_jet h).snd
  constructor
  · have j : JetBound C(q) (fun z => dirDerivWithin univ Flux.x chartY (offY z)) q (1 * G(q)) :=
      (jet_dirDerivWithin_x (jet_chartY w)).comp (off_map h)
    exact ((i.smul j).add (b.smul (jet_off_vert h))).mono (by trop [Room.r_upper q.1])
  have j : JetBound (areaCap (offY q)) (fun z => (dirDerivWithin univ Flux.x chartY z).1)
      (offY q) (R(q) * G(q)) := by
    refine (jet_dirDerivWithin_x (jet_chartY_r w)).congr ?_
    filter_upwards [areaTube_open.mem_nhds w] with z hz
    exact ((reg_chartY.regAt (areaTube_open.mem_nhds hz)).cdr.dirDerivWithin_fst _).symm
  exact ((i.smul (j.comp (off_map h))).add (b.smul (jet_off_vert h).fst)).mono (by trop)

theorem symbol_lHat : Symbol (fun q => (lHat q).1) ∧ Symbol (fun q => (lHat q).2) :=
  symbols_pair reg_l (fun _ _ h => h.l) (fun _ h => (jet_lHat h).1)

theorem lHat_zero (p) : lHat (p, 0) =
    tangent p := by simp [lHat, off_zero, dirDerivWithin_chartY_zero, tangent]

theorem symbol_mHat : Symbol mHat := by
  have j := pull reg_vert
  refine symbol_mk ((reg_l.fst.mul j.fst).add (reg_l.snd.mul j.snd))
    (fun _ _ h b => by simp only [mHat, h.l, h.off h.vert_eqn]) (fun q h => ?_)
  have jz : JetBound C(q) (fun z => (vert (offY z)).2) q R(q) :=
    (jet_vert_z (offY_mem h)).comp (off_map h)
  exact (((jet_lHat h).2.mul (jet_off_vert h).fst).add ((jet_lHat h).1.snd.mul jz)).mono
    (by trop [Room.r_upper q.1])

local notation "sqL" => (fun q => Meridian.dot (lHat q) (lHat q))

theorem reg_sqL : RegularOn sqL offTube :=
  (reg_l.fst.mul reg_l.fst).add (reg_l.snd.mul reg_l.snd)

theorem jet_sqL {q} (h : q ∈ offTube) : JetBound C(q) sqL q 1 :=
  (jet_dot (jet_lHat h).1 (jet_lHat h).1).mono (by simp)

theorem narrow_l {q} (h : q ∈ offTube) (n : R(q) < 1) :
    (fun z => (lHat z).2) =ᶠ[nhds q] (fun z => (tangent z.1).2) := by
  have hc := (continuousOn_univ.mp regular_offY.continuousOn).continuousAt (x := q)
  have w := offY_mem h
  filter_upwards [hc.eventually (narrow_dirDerivWithin w n Flux.x), hc.eventually (narrow_vert w n)]
    with z hx hy
  change (g z.1)⁻¹ * (dirDerivWithin univ Flux.x chartY (offY z)).2 + _ * (vert (offY z)).2 = _
  rw [hx, hy, mul_zero, add_zero]
  rfl

theorem sq_error {q} (h : q ∈ offTube) :
    JetBound C(q) (fun z => sqL z - 1) q (R(q) ^ 2) := by
  rcases (Room.r_upper q.1).lt_or_eq with n | n
  · have j := ((jet_lHat h).2.pow 2).sub_same (((jet_tangent_r _).comp (off_base q)).pow 2)
    refine j.congr ?_
    filter_upwards [narrow_l h n] with z he
    rw [← Room.tangent_unit z.1, Meridian.dot, Meridian.dot, he]
    ring
  · exact ((jet_sqL h).sub (.const _)).mono (by simp [n])

theorem wedge_l {q} (h : q ∈ offTube) :
    (chartY (offY q)).1 * wedge (vert (offY q)) (lHat q) = 1 := by
  rw [lHat, wedge_add_right, wedge_smul_right, wedge_smul_right, wedge_self, mul_zero,
    add_zero, mul_left_comm, det_chartY (offY_mem h)]
  exact inv_mul_cancel₀ (g_pos _).ne'

theorem norm_l {q} (h : q ∈ offTube) : ‖lHat q‖ = 1 := by
  have e := congrArg norm (wedge_l h)
  have hv : ‖vert (offY q)‖ ≤ R(q)⁻¹ := (jet_off_vert h).norm
  have hc : ‖(chartY (offY q)).1‖ ≤ R(q) := (jet_chartY_r (offY_mem h)).norm
  trop [e, hv, hc, norm_wedge_le (vert (offY q)) (lHat q), (jet_lHat h).1.norm]

theorem norm_dot_lHat {q} (h : q ∈ offTube) : ‖sqL q‖ = 1 := by
  rw [norm_plane_dot_self, norm_l h, one_pow]

theorem sq_pos {q} (h : q ∈ offTube) : 0 < sqL q :=
  lt_of_le_of_ne (dot_nonneg _) (norm_pos_iff.mp (by rw [norm_dot_lHat h]; simp)).symm

theorem symbol_aHat : Symbol aHat := by
  refine symbol_div 2 ((reg_sqL.inv (fun _ h => (sq_pos h).ne')).sub (.const 1))
    (fun _ _ h b => by simp only [h.l]) (fun q h => ?_)
  refine (((sq_error h).neg.div (jet_sqL h) (sq_pos h).ne' (norm_dot_lHat h).ge).mono
    (by simp)).congr ?_
  filter_upwards [offTube_open.mem_nhds h] with z hz
  change (sqL z)⁻¹ - 1 = _
  rw [neg_sub, sub_div, div_self (sq_pos hz).ne', one_div]

theorem symbol_tHat : Symbol tHat := by
  refine symbol_div 2 ((reg_sqL.csqrt (fun _ h => sq_pos h)).sub (.const 1))
    (fun _ _ h b => by simp only [h.l]) (fun q h => ?_)
  have j : JetBound C(q) (fun z => csqrt (sqL z)) q 1 := by
    simpa [norm_csqrt (sq_pos h).le, norm_dot_lHat h] using
      (jet_sqL h).csqrt (sq_pos h) (norm_dot_lHat h).ge
  refine jet_sub_of_sq j (csqrt_nonneg _) zero_lt_one norm_one ?_
  simpa only [sq_csqrt (dot_nonneg _), one_pow] using sq_error h

/-- Length as inverse square root of the `A` coefficient. -/
theorem tape {q} (h : q ∈ offTube) :
    (1 + r q.1 ^ 2 * tHat q) ^ 2 * (1 + r q.1 ^ 2 * aHat q) = 1 := by
  have n := pow_ne_zero 2 (Room.r_pos q.1).ne'
  rw [tHat, aHat, mul_div_cancel₀ _ n, mul_div_cancel₀ _ n]
  rw [add_sub_cancel, add_sub_cancel, sq_csqrt (dot_nonneg _)]
  exact mul_inv_cancel₀ (sq_pos h).ne'

theorem aHat_zero (p) : aHat (p, 0) = 0 := by simp [aHat, lHat_zero, Room.tangent_unit]

theorem tHat_zero (p) : tHat (p, 0) = 0 := by simp [tHat, lHat_zero, Room.tangent_unit]

end Sheet

export Sheet (period_height period_chartY pause_m pause_vstar offTube_open offY_mem
  symbol_dirDerivWithin symbol_hHat symbol_rHat symbol_vHat symbol_vpHat symbol_lHat symbol_mHat
  symbol_nHat symbol_aHat symbol_tHat symbol_phiHat symbol_chartY symbol_vectHat
  symbol_inv_rHat norm_rHat vHat_zero vpHat_zero dirDerivWithin_vpHat_zero lHat_zero norm_dot_lHat
  tape aHat_zero tHat_zero)

end HarmonicTransfer.MovingLoop

end

end OAI.MathematicalPhysics.NavierStokes
