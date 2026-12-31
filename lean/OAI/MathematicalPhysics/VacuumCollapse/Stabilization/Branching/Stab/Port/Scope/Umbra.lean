module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope.Temper
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraCubeIFT
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope

/-!
# The remote Hamiltonian under deformation

Low estimates through compactification, and better estimates in
momentum alone. A further auxiliary parameter lets us *differentiate*
to obtain the integrand for the receive map: do this after demodulation,
so even for vertical estimates we need no high **mixed** regularity
through the deformation.

See also `Bell`, `Spire`, `Temper`.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Ultra.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Set Filter Topology SmoothBranching.Ultra Cal SmoothBranching.Geometry SmoothBranching.Bichar Branching.EAlg SmoothBranching.EAlg Branching.Stab.Port.Bell SmoothBranching.Stab.Port.Bell _root_.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open scoped ContDiff

variable {θ : Turf} {e : Env} {n : ℕ} {b : Scope e n}

abbrev Arg := Param × ℝ
abbrev Cue := Arg × ℝ
abbrev Bit := ℝ × Arg × Phase

namespace Film

variable (f : Film θ)

def drift (g : Mat 4 4) : Ten ℝ →L[ℝ] Mat 4 4 :=
  fderiv ℝ Reduced.decode (Reduced.encode g)

def k (p : Param) : Met := fun x => drift (f.g p x) (f.u p x)

/-- Variation amplitude. Scaling makes variation fields decay. -/
def amp (d : ℝ) (y : Cue) := Real.exp (d*y.2) * y.1.2

variable (d : ℝ)

def metric (y : Cue) : Met := f.g y.1.1 + amp d y • f.k y.1.1

def slot (y : Cue) : Slot θ.a := f.s y.1.1 y.2 + amp d y • f.w y.1.1 y.2

def vel (y : Cue) : Slot θ.a :=
  Frame.field (f.metric d y) f.rates y.2 (f.slot d y)

def cost (y : Cue) : Phase → ℝ :=
  comovingHam (f.metric d y) f.rates y.2 (f.slot d y) (f.vel d y)

def price (a : ℝ) (p : Bit) : ℝ :=
  Real.exp (-a*p.1) * f.cost d (p.2.1,p.1) p.2.2

/-- Integrand before differentiating in the variation parameter,
with matching weight to cancel the variation scaling. -/
def kernel (T : ℝ) : Bit → ℝ :=
  fold T (f.price d d)

/-- Hamiltonian for paths before variation. -/
def H (T : ℝ) (p : Param) : Energy :=
  energy T (f.g p) f.rates (f.s p)

lemma cost_zero (p : Param) (t : ℝ) :
    f.cost d ((p,0),t) = movingH (f.g p) f.rates (f.s p) t := by
  simp [cost,vel,movingH,slot,metric,amp]

lemma H_price (T : ℝ) (p : Param) (t : ℝ) (l : Phase) :
    f.H T p (t,l) = fold T (f.price d 0) (t,(p,0),l) := by
  simp [H,energy,fold,price,cost_zero]

end Film

abbrev order : ℕ := 6

/-! ## Instantaneous samples -/

lemma drift_cd {g : Mat 4 4} (h : Sliced g) :
    ContDiffAt ℝ ∞ Film.drift g :=
  (cd_decode _).comp _ (Reduced.encode_cd contDiffAt_id h)

lemma Film.symm {f : Film θ} {d y x} (h : (f.g y.1.1 x).IsSymm) :
    (f.metric d y x).IsSymm := by
  simp only [metric, Pi.add_apply, Pi.smul_apply,k,drift,Reduced.fderiv_decode]
  exact h.add (((isSymm_mat _).smul _).smul _)

lemma amp_cd (d) : ContDiff ℝ ∞ (Film.amp d) :=
  ((contDiff_const.mul contDiff_snd).exp).mul contDiff_fst.snd

lemma Hut.tip_room [SiteCore] (h : b.Hut) (t) : (b.slots t).pt t ∈ room := by
  have g := h.gap_red t
  rw [h.red] at g
  exact h.radius g.le

section
open SmoothBranching.Extensions
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma tc {k : ℕ} {x : X} {g : X → Y} (h : ContDiffAt ℝ ∞ g x) : TC k g g x :=
  (h.of_le (WithTop.coe_le_coe.mpr le_top)).tendsCAt

end

lemma Hut.two [SiteCore] (p : b.Hut) : 2 ≤ e.θ.a := le_trans (by decide) p.rates_valid.large

lemma metric_zero [Tracks] {v d t} : (b.still v).metric d (0,t) = b.g := by
  simp [Film.metric, Film.amp]; rfl

lemma slot_zero [Tracks] {v d t} : (b.still v).slot d (0,t) = b.slots t := by
  simp [Film.slot, Film.amp]; rfl

lemma enough (θ) : order ≤ level θ := by unfold level order; omega

def cue (w : Bit) : Cue := (w.2.1,w.1)

def Film.ticket (f : Film θ) (d : ℝ) (w : Bit) : Pack θ.a :=
  (f.rates,f.slot d (cue w),f.vel d (cue w),w.1,w.2.2)

abbrev Slip (a : ℕ) := ℝ × (Pack a × Mat 4 4)

def Film.slip (f : Film θ) (d a : ℝ) (w : Bit) : Slip θ.a :=
  (Real.exp (-a*w.1),f.ticket d w,f.metric d (cue w) (target (f.ticket d w)))

def sumDue {a} (w : Slip a) := w.1 * price w.2

def vert (f : Bit → ℝ) (w : Bit) (q : V 3) :=
  f (w.1,w.2.1,w.2.2.1,q)

/-! ### Ordinary time -/

section
variable [Tracks]
namespace Gentle

variable {v : V n} {T : ℝ} {f : Hy (Film e.θ)} (h : Gentle b v T f)
include h

variable {d t : ℝ}

lemma rate (r : Cue) : TC order (fun _ => f.rates) (fun _ => b.τ.rates) r :=
  tendsCAt_const h.rates

lemma slot (ht : t < T) :
    TC (level e.θ) (f.slot d) ((b.still v).slot d) (0,t) :=
  let a := tc (k := level e.θ) (x := ((0,t):Cue)) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  (a.andThen (h.s _)).add ((tc (amp_cd d).contDiffAt).smul (a.andThen (h.w ht)))

variable [SiteCore] (p : b.Hut)
include p

lemma met {x} (hx : x ∈ room) (lt : x 0 < T) :
    TC (level e.θ) (Function.uncurry (f.metric d))
      (Function.uncurry ((b.still v).metric d)) ((0,t),x) := by
  have a := tc (k := level e.θ) (x := (((0,t):Cue),x))
    (contDiffAt_fst.fst.fst.prodMk contDiffAt_snd)
  have g := a.andThen (h.g hx)
  have k := (g.andThen (tc (drift_cd (p.regular hx).sliced))).clm_apply (a.andThen (h.u lt))
  exact g.add ((tc (((amp_cd d).comp contDiff_fst).contDiffAt)).smul k)

variable [InstantAPI]

lemma vel (ht : t < T) :
    TC order (f.vel d) ((b.still v).vel d) (0,t) := by
  have m := h.met (d := d) (t := t) p (p.tip_room t) (by simpa [Slot.pt])
  rw [← slot_zero (v := v) (d := d)] at m
  refine InstantAPI.tendsCAt_field p.two (tc contDiffAt_snd) (h.rate _)
    ((h.slot ht).of_le (Nat.cast_le.mpr (enough _)))
    (m.of_le (Nat.cast_le.mpr (show order + e.θ.a ≤ _ by unfold level order; omega))) ?_ ?_
  · rw [metric_zero, slot_zero]
    exact (p.regular (p.tip_room _)).sliced
  · rw [slot_zero]; exact p.slot_ok t

lemma due {z : Sky} {l} (ht : t < T)
    (hl : l = pass b.g b.τ.rates b.slots z t)
    (room_pt : (z.atTime b.g t).1 ∈ room)
    (ne : l.2 ≠ 0) (mo : Motion b.g b.τ.rates b.slots) (a) :
    TC order (f.slip d a) ((b.still v).slip d a) (t,0,l) ∧
    ContDiffAt ℝ ∞ sumDue ((b.still v).slip d a (t,0,l)) := by
  have c : TC order cue cue (t,0,l) := tc (contDiffAt_snd.fst.prodMk contDiffAt_fst)
  have w := (h.slot (d := d) ht).of_le (Nat.cast_le.mpr (enough _))
  have k : TC order (f.ticket d) ((b.still v).ticket d) (t,0,l) :=
    (c.andThen (h.rate _)).prodMk <| (c.andThen w).prodMk <|
    (c.andThen (h.vel p ht)).prodMk <| tc (contDiffAt_fst.prodMk contDiffAt_snd.snd)
  have pt : target ((b.still v).ticket d (t,0,l)) = (z.atTime b.g t).1 := by
    dsimp only [Film.ticket, cue]
    rw [slot_zero, hl]
    exact target_pass mo _
  have rt : target ((b.still v).ticket d (t,0,l)) ∈ room := pt.symm ▸ room_pt
  constructor
  · have lt : target ((b.still v).ticket d (t,0,l)) 0 < T := by simpa [target]
    have g := (c.prodMk (k.andThen (tc cd_target))).andThen
      ((h.met (d := d) p rt lt).of_le (Nat.cast_le.mpr (enough _)))
    exact (tc (((contDiffAt_const (c := -a)).mul contDiffAt_fst).exp)).prodMk (k.prodMk g)
  · refine contDiffAt_fst.mul (via (g := price) contDiffAt_snd ?_)
    apply cd_price
    · dsimp only [cue]
      rw [slot_zero]; exact p.slot_ok _
    · exact ne
    · dsimp only [cue]
      rw [metric_zero]; exact (p.regular rt).sliced

end Gentle
end

def rewriteQ {a} (y : Slip a × V 3) : Slip a :=
  let w := y.1.2.1
  (y.1.1,(w.1,w.2.1,w.2.2.1,w.2.2.2.1,w.2.2.2.2.1,y.2),y.1.2.2)

lemma rewriteQ_cd {a} {y : Slip a × V 3} : ContDiffAt ℝ ∞ rewriteQ y := by
  have w := (contDiffAt_fst (𝕜 := ℝ) (n := ∞) (p := y)).snd.fst
  exact contDiffAt_fst.fst.prodMk
    ((w.fst.prodMk (w.snd.fst.prodMk (w.snd.snd.fst.prodMk (w.snd.snd.snd.fst.prodMk
      (w.snd.snd.snd.snd.fst.prodMk contDiffAt_snd))))).prodMk contDiffAt_fst.snd.snd)

lemma fixed_spot {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F]
    {x : Hy E} {v : Hy F} {z β} (hv : Near (𝓝 z) v) :
    Spot β x (fun _ => v) z :=
  ⟨hv,.const (near_cost hv)⟩

lemma due_vert {f : Hy (Film θ)} {g : Film θ} {d a w}
    (h : TC order (f.slip d a) (g.slip d a) w ∧ ContDiffAt ℝ ∞ sumDue (g.slip d a w))
    {y : Hy Bit} (hy : Near (𝓝 w) y) :
    AllJetAt .base 1 (vert (f.price d a) y) y.2.2.2 :=
  let s := Spot.id (β := .base) hy.snd.snd.snd
  let u := (((fixed_spot (h.1.near hy)).prod s).post rewriteQ_cd)
  (u.post h.2).jet

/-! ### Remote samples

Shift by a very large negative multiple of the period, and
recover regular plotting conditions for the shifted instantaneous
metric and slot at ordinary times.
-/

def delayCue (D : ℝ) (y : Cue) : Cue := (y.1,y.2+D)

def Film.scene (f : Film θ) (d D : ℝ) (y : Cue) : Met :=
  shift D (f.metric d (delayCue D y))

lemma shift_vel [InstantAPI] (ha : 2 ≤ θ.a) {f : Film θ} {d D} {y : Cue}
    (h : Good (f.scene d D y) y.2 (f.slot d (delayCue D y))) :
    f.vel d (delayCue D y) = Frame.field (f.scene d D y) f.rates y.2 (f.slot d (delayCue D y)) := by
  have e : y.2 = (delayCue D y).2 + -D := by simp [delayCue]
  rw [e] at h ⊢
  rw [← InstantAPI.field_shift ha h]
  have g : shift (-D) (f.scene d D y) = f.metric d (delayCue D y) := by
    funext x
    simp [shift,Film.scene,add_assoc,← tx_add]
  rw [g]; rfl

lemma amp_delayCue (d D : ℝ) (y : Cue) :
    Film.amp d (delayCue D y) = Film.amp d y * Real.exp (d*D) := by
  simp [Film.amp,delayCue,mul_add,Real.exp_add]; ring

structure StageFar (b : Scope e n) (f : Hy (Film e.θ)) (t : ℝ) (D : Hy ℝ) : Prop where
  far : Near atBot D
  rates : Near (𝓝 b.τ.rates) f.rates
  slot : TC (level e.θ) (fun y => f.slot b.dimRate (delayCue D y)) (fun y => b.slots y.2) (0,t)
  plot : PlotAt (level e.θ) uf (fun i => (@f i).scene b.dimRate (@D i))
    (fun _ => b.g) ((0,t),(b.slots t).pt t)

section
variable [Tracks] [SiteCore]

attribute [local irreducible] Slot.pt

lemma Gentle.far {v T} {f : Hy (Film e.θ)} (h : Gentle b v T f) (p : b.Hut)
    {k : Hy ℤ} {t} (far : Near atBot (k*b.P)) (ht : t ∈ narrow b.P) :
    StageFar b f t (k*b.P) where
  far := far
  rates := h.rates
  slot := by
    have c := tc (k := level e.θ) (x := ((0,t):Cue)) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    refine ((c.andThen (h.s _)).add
      ((tc (amp_cd b.dimRate).contDiffAt).smul (c.andThen (h.far_w far ht)))).congr ?_ ?_
    · refine (tendsto_fst.eventually h.periodic).mono fun y hp => ?_
      rw [Film.slot,amp_delayCue,mul_smul]
      dsimp only [delayCue]
      rw [(hp _ _).2]; rfl
    · exact .of_forall fun y => by simp
  plot := by
    have hx := p.tip_room t
    have s := (p.regular hx).sliced
    refine plotAt_of_symm ?_ (by exact_mod_cast show 2 ≤ level e.θ by unfold level; omega) s ?_ ?_
    · have c := tc (k := level e.θ) (x := (((0,t):Cue),(b.slots t).pt t))
        (contDiffAt_fst.fst.fst.prodMk contDiffAt_snd)
      have g := c.andThen (h.g hx)
      have u := c.andThen (h.far_u far (x := (b.slots t).pt t) (by simpa [Slot.pt]))
      have dr := (g.andThen (tc (drift_cd s))).clm_apply u
      have a := tc (k := level e.θ) (x := (((0,t):Cue),(b.slots t).pt t))
        ((amp_cd b.dimRate).comp contDiff_fst).contDiffAt
      refine (g.add (a.smul dr)).congr ?_ ?_
      · refine (tendsto_fst.eventually h.periodic).mono fun y hp => ?_
        simp only [Film.scene,shift,Film.metric,amp_delayCue,mul_smul,Pi.add_apply,Pi.smul_apply,
          Film.k]
        dsimp only [delayCue]
        rw [(hp _ _).1,map_smul]; rfl
      · exact .of_forall fun y => by simp
    · exact (continuousAt_snd.eventually (room_open.eventually_mem hx)).mono
        (fun _ hyd => (p.regular hyd).sliced.isSymm)
    · filter_upwards [tendsto_fst.eventually h.symm,
        tendsto_snd.eventually (continuousAt_snd.eventually (room_open.eventually_mem hx))]
          with y hg hy
      apply Film.symm
      apply hg
      simpa [room,sp_add]

end

lemma scaled_cost (f : Film θ) (d D) (y : Cue) :
    scaledH (f.scene d D y) f.rates y.2
      (f.slot d (delayCue D y)) (f.vel d (delayCue D y)) (y.2+D) =
    f.cost d (delayCue D y) := by
  funext l
  simp [scaledH,Slot.metric, Film.cost,comovingHam, Film.scene,shift,← tx_add,delayCue]

namespace StageFar

variable {t : ℝ} {D : Hy ℝ} {f : Hy (Film e.θ)}
    [SiteCore] (h : StageFar b f t D) (p : b.Hut)
include h p

lemma good {y : Hy Cue} (hy : Near (𝓝 ((0,t):Cue)) y) :
    Ev (Good (f.scene b.dimRate D y) y.2 (f.slot b.dimRate (delayCue D y))) := by
  have s := h.slot.near hy
  have o := p.slot_ok t
  have pt := (s.prodMk hy.snd).map ((Slot.cd_pt (k := 0) contDiffAt_fst contDiffAt_snd).continuousAt)
  have c := hy.prodMk pt
  have r := c.index_pair.ev h.plot.eventually_regular
  have cd := h.plot.tends.ev_contDiffAt c (fun e => by have := WithTop.coe_eq_coe.mp e; simp only [ENat.natCast_ne_top] at this)
  filter_upwards [s.ev o.eventually,r,cd] with i ok a w
  exact ⟨ok,a,(via (contDiffAt_const.prodMk contDiffAt_id) w).of_le (Nat.cast_le.mpr
    (by unfold level; omega))⟩

lemma small [InstantAPI] [ZoomAPI] {l : Phase} (hl : 0 < l.2 0) :
    ScaledSmall order uf
      (fun i y => (@f i).cost b.dimRate (delayCue (@D i) y))
      (fun i y => y.2 + @D i)
      (fun i _ => (21/50)*e.θ.α*(@f i).rates.κ) (0,t) l := by
  simp_rw [← scaled_cost]
  refine scaled_est (x := ((0,t):Cue)) (k := order) (s := fun y => b.slots y.2)
    (r := fun _ => b.τ.rates) p.rates_valid (p.slot_ok _)
    (h.plot.of_le (Nat.cast_le.mpr (by unfold order level; omega)))
    (tc contDiffAt_snd) (h.slot.of_le (Nat.cast_le.mpr (enough _)))
    (tendsCAt_const h.rates) ?_ h.far (q := fun _ => 1) one_pos ?_ hl
  · refine (eventually_prod_near (fun y => (f.vel b.dimRate (delayCue D y)).X =
      (Frame.field (f.scene b.dimRate D y) f.rates y.2 (f.slot b.dimRate (delayCue D y))).X)).mpr fun y hy => ?_
    exact (h.good p hy).mono fun g => congrArg Slot.X (shift_vel p.two g)
  · have a := tc (k := order) (x := ((0,t):Cue)) contDiffAt_snd
    refine ((a.mul (tendsCAt_const (tendsto_inv_atBot_zero.comp h.far))).add
      (tc (contDiffAt_const (c := 1)))).congr ?_ (.of_forall fun y => by simp)
    filter_upwards [tendsto_fst.eventually (h.far.ev (eventually_lt_atBot 0))] with z hz
    simp [add_mul,hz.ne,div_eq_mul_inv]

end StageFar

/-! ## From scaled estimates to decay

* Pure momentum derivatives have joint low regularity by `ScaledSmall`;
  here we extract their vertical jet bounds (`iter_jet`).
* Translating joint estimates back from the sampled time to actual time
  contributes weights. `shifted_jet` handles such a weight.
* Decay for price, including in arbitrarily many pure momentum derivatives:
  `Gentle.remote`.
-/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (E → F)} {x : Hy E} {A : Hy ℝ} {β : Budget}

lemma jet_iso {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {k : Hy ℕ}
    (h : JetAt β k A f x) (e : F ≃ₗᵢ[ℝ] G) : JetAt β k A (e ∘ f) x := by
  simpa only [one_mul] using! h.clm_comp (L := e.toContinuousLinearEquiv.toContinuousLinearMap)
    (β.of_bound (.const _))

lemma iter_jet (cd : ∀ i : ℕ, Ev (ContDiffAt ℝ 1 (iteratedFDeriv ℝ i f) x))
    (bd : ∀ i : ℕ, ‖iteratedFDeriv ℝ i f x‖ ≲[β] A) :
    AllJetAt β A f x := by
  have all (k i : ℕ) : JetAt β k A (iteratedFDeriv ℝ i f) x := by
    induction k generalizing i with
    | zero => exact .of_order_zero ((cd i).mono fun c => c.of_le zero_le_one) (bd i)
    | succ k hk =>
      have j := jet_iso (hk (i+1)) (continuousMultilinearCurryLeftEquiv ..)
      exact j.of_hasFDerivAt (bd i) ((cd i).mono fun c =>
        (c.eventually (by decide)).mono fun _ d => (d.differentiableAt (by simp)).hasFDerivAt)
  intro k
  have z := jet_iso (all k 0) (continuousMultilinearCurryFin0 ℝ E F)
  simpa [iteratedFDeriv_zero_eq_comp, ← Function.comp_assoc] using z

end

lemma shifted_jet {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D r : Hy ℝ} {r₀ a t s : ℝ} {l : Phase} {w : Hy Bit}
    (hr : Near (𝓝 r₀) r) (lt : s < r₀ - a)
    (hw : Near (𝓝 ((t,0,l):Bit)) (w.1-D,w.2)) (far : Near atBot w.1)
    (f : Hy (Bit → F))
    (h : TC order (fun x : Cue × Phase =>
      Real.exp (-(x.1.2+D)*r) • f (x.1.2+D,x.1.1,x.2)) 0 ((0,t),l)) :
    JetAt .base order (Real.exp (s*w.1)) (fun x => Real.exp (-a*x.1) • f x) w := by
  have c := tc (k := order) (x := ((t,0,l):Bit)) contDiffAt_fst
  have m := (((c.sub (tendsCAt_const hw.fst)).mul
    (tendsCAt_const (hr.tendsto.sub_const a))).andThen (tc Real.contDiff_exp.contDiffAt)).smul
      ((tc ((contDiffAt_snd.fst.prodMk contDiffAt_fst).prodMk contDiffAt_snd.snd)
        (x := ((t,0,l):Bit))).andThen h)
  have nw : Near (𝓝 ((t,0,l):Bit)) ((-D,0)+w) := by
    change Near _ (-D+w.1,0+w.2)
    simpa only [zero_add,sub_eq_neg_add] using hw
  have j := JetAt.comp_add_left (fun [UIdx] => (-D,0)) (x := w) (m.jetAt nw)
  have bd : Real.exp ((r-a)*w.1) ≲[Budget.base] Real.exp (s*w.1) := by
    refine .of_le (.of_forall (Real.exp_pos _).le) ?_
    filter_upwards [(hr.tendsto.sub_const a).eventually (lt_mem_nhds lt),
      far.ev (eventually_le_atBot 0)] with i m n
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right m.le n)
  have v := j.const_smul bd
  simp only [mul_one] at v
  refine v.congr (.of_forall (.of_forall fun x => ?_))
  simp only [smul_smul,← Real.exp_add, Prod.fst_add, Prod.snd_add, zero_add]
  rw [show -D+x.1+D = x.1 by ring]
  congr 2
  ring

lemma year_far {P : ℝ} (pos : 0 < P) {x : Hy ℝ} (far : Near atBot x) :
    ∃ (k : Hy ℤ) (t : ℝ), Near atBot (k*P) ∧ t ∈ narrow P ∧ Near (𝓝 t) (x-k*P) := by
  have h (x : ℝ) : ∃ k : ℤ, x-k*P ∈ Icc 0 P := by
    obtain ⟨k,v,_⟩ := existsUnique_add_zsmul_mem_Ico pos x 0
    exact ⟨-k,by simpa [zsmul_eq_mul] using (Ico_subset_Icc_self v)⟩
  let k : Hy ℤ := (h x).choose
  have m : Ev (x-k*P ∈ Icc 0 P) := .of_forall ((h x).choose_spec)
  obtain ⟨t,ht,n⟩ := isCompact_Icc.exists_near m
  refine ⟨k,t,?_,⟨(neg_neg_of_pos pos).trans_le ht.1,ht.2.trans_lt (by linarith)⟩,n⟩
  exact tendsto_atBot_mono' _ (m.mono (fun d => sub_nonneg.mp d.1)) far

section
variable [SiteCore] [Tracks] [Cusp.Engine] [InstantAPI] [ZoomAPI]
    {v : V n} {T : ℝ} {f : Hy (Film e.θ)}

lemma Gentle.remote (h : Gentle b v T f) (p : b.Pod)
    {l : Phase} (hl : 0 < l.2 0) {w : Hy Bit}
    (far : Near atBot w.1) (near : Near (𝓝 ((0,l):Arg × Phase)) w.2)
    {a} (le : a ≤ b.dimRate) :
    JetAt .base order (Real.exp (b.dimRate*w.1)) (f.price b.dimRate a) w ∧
    AllJetAt .base (Real.exp (b.dimRate*w.1)) (vert (f.price b.dimRate a) w) w.2.2.2 := by
  obtain ⟨k,t,d,m,g⟩ := year_far p.pos far
  have u := (h.far p.hut d m).small p.hut hl
  have r := h.rates.fst.tendsto.const_mul ((21/50)*e.θ.α)
  have lt : b.dimRate < (21/50)*e.θ.α*b.τ.rates.κ - a := by
    unfold dimRate glowRate at *
    linarith only [le, mul_pos p.α_pos p.κ_pos]
  let c : Hy (Bit → ℝ) := fun x => f.cost b.dimRate (cue x) x.2.2
  refine ⟨shifted_jet r lt (g.prodMk near) far c u.value, ?_⟩
  have lt' : a + b.dimRate < (21/50)*e.θ.α*b.τ.rates.κ - 0 := by linarith
  have j (i : ℕ) : JetAt .base order (Real.exp ((a+b.dimRate)*w.1))
      (fun x => iteratedFDeriv ℝ i (vert c x) x.2.2.2) w := by
    simpa using shifted_jet r lt' (g.prodMk near) far
      (fun x => iteratedFDeriv ℝ i (vert c x) x.2.2.2) (u.momentum i)
  have vj : AllJetAt .base (Real.exp ((a+b.dimRate)*w.1)) (vert c w) w.2.2.2 :=
    iter_jet (fun i => (j i).cd.mono fun hj =>
      (hj.of_le (by decide : (1:ℕ∞ω) ≤ order)).comp w.2.2.2
      (f := fun q => (w.1,w.2.1,w.2.2.1,q)) (contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))))
      (fun i => (j i).val)
  simp_rw [show ∀ x, Real.exp (b.dimRate*x) = Real.exp (-a*x)*Real.exp ((a+b.dimRate)*x) from
    fun _ => by rw [← Real.exp_add]; congr 1; ring]
  exact vj.const_smul .rfl

end

lemma dimRate_pos [SiteCore] [Tracks] [Cusp.Engine] (p : b.Pod) : 0 < b.dimRate :=
  mul_pos (by norm_num) p.rate_pos

/-! ## Through compactification -/

lemma toll {T d : ℝ} (pos : 0 < d) {x : Hy ℝ} (near : Near (𝓝 (0 : ℝ)) x) (p : Ev (0 < x)) :
    x⁻¹^2 * Real.exp (d * time T x) ≺ 1 := by
  have f := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨near.tendsto,p⟩)
  have u := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 d pos).comp f
  simp only [Real.rpow_two] at u
  simp_rw [time,mul_sub,sub_eq_add_neg,Real.exp_add, mul_left_comm _ (Real.exp (d*T)), ← neg_mul]
  exact near_zero_iff.mp (by simpa using! u.const_mul (Real.exp (d*T)))

lemma vert_fold {w : Hy Bit} {T : ℝ} (hp : Ev (0 < w.1)) {A : Hy ℝ}
    {g : Hy (Bit → ℝ)}
    (j : AllJetAt .base A (vert g (time T w.1,w.2)) w.2.2.2)
    (pay : w.1⁻¹^2 * A ≲ 1) :
    AllJetAt .base 1 (vert (fold T g) w) w.2.2.2 := by
  refine ((j.const_smul .rfl).mono (Budget.bound_base.mpr pay)).congr ?_
  filter_upwards [hp] with i p
  exact .of_forall fun q => by simp [vert,fold,p]

lemma fold_tc {u : ℝ} (hu : 0 < u) {T : ℝ} {w}
    {g : Hy (Bit → ℝ)} {g₀}
    (h : TC order g g₀ (time T u,w)) :
    TC order (fold T g) (fold T g₀) (u,w) := by
  have ineq := continuousAt_fst (p := (u,w)) |>.eventually (lt_mem_nhds hu)
  have c := tc (k := order) (x := (u,w)) ((contDiffAt_fst.inv hu.ne').pow 2)
  have d := tc (k := order) (x := (u,w))
    ((via contDiffAt_fst (cd_time (T := T) hu.ne')).prodMk contDiffAt_snd)
  refine (c.smul (d.andThen h)).congr ?_ ?_
  · exact (tendsto_snd.eventually ineq).mono fun _ v => (ite_eq_left v).symm
  · exact ineq.mono fun _ v => (ite_eq_left v).symm

lemma due_price (f : Film θ) (d a w) : sumDue (f.slip d a w) = f.price d a w := rfl

attribute [local irreducible] Film.price Film.slip Film.H

lemma due_tc {f : Hy (Film θ)} {g : Film θ} {d a w}
    (h : TC order (f.slip d a) (g.slip d a) w ∧ ContDiffAt ℝ ∞ sumDue (g.slip d a w)) :
    TC order (f.price d a) (g.price d a) w :=
  (h.1.andThen (tc h.2)).congr (.of_forall fun _ => due_price ..) (.of_forall fun _ => due_price ..)

variable [SiteCore] [Tracks] [Cusp.Engine]

/-- Main low estimates through the compactified arc. -/
structure Ripe (b : Scope e n) (v : V n) (T : ℝ) (f : Hy (Film e.θ)) : Prop
    extends Gentle b v T f where
  spire : b.Spire
  tcKernel {z} : z ∈ b.recv → z.t < T → ∀ {u}, u ∈ Icc 0 (tick T z.t) →
    TC order (f.kernel b.dimRate T) ((b.still v).kernel b.dimRate T) (u,0,b.loop T z u)
  tcH {z} : z ∈ b.recv → z.t < T → ∀ {u}, u ∈ Icc 0 (tick T z.t) →
    TC order (Function.uncurry (f.H T)) (Function.uncurry ((b.still v).H T)) (0,u,b.loop T z u)
  vert {z} : z ∈ b.recv → z.t < T → ∀ {u}, u ∈ Icc 0 (tick T z.t) →
    ∀ {w : Hy Bit}, Near (𝓝 (u,0,b.loop T z u)) w →
      AllJetAt .base 1 (vert (f.kernel b.dimRate T) w) w.2.2.2

section
variable [InstantAPI] [ZoomAPI]
variable {v : V n} {T : ℝ} {f : Hy (Film e.θ)} {a : ℝ}

lemma Gentle.decays (h : Gentle b v T f) (p : b.Pod) (le : a ≤ b.dimRate) {l : Phase}
    (hl : 0 < l.2 0) :
    Decays .base order 1 (f.price b.dimRate a) (0,l) :=
  ⟨_,dimRate_pos p,fun t far y near =>
    by simpa using (h.remote p hl (w := (t,y)) far near le).1⟩

variable [StateAPI] [Green.Cold] [Green.Dichotomy] [TransportAPI]

lemma Gentle.fold_price (h : Gentle b v T f) (s : b.Spire)
    (le : a ≤ b.dimRate) {z u} (hz : z ∈ b.recv) (lt : z.t < T) (hu : u ∈ Icc 0 (tick T z.t)) :
    TC order (fold T (f.price b.dimRate a)) (fold T ((b.still v).price b.dimRate a))
      (u,0,b.loop T z u) ∧
    ∀ {w : Hy Bit}, Near (𝓝 (u,0,b.loop T z u)) w →
      AllJetAt .base 1 (vert (fold T (f.price b.dimRate a)) w) w.2.2.2 := by
  obtain ⟨arc,remote⟩ := s.arc hz lt
  let p := s.pod
  rcases hu.1.eq_or_lt with eq|pos
  · subst u
    refine ⟨(h.decays p le remote.1).tends ((p.still s v T).decays p le remote.1) _, ?_⟩
    intro w nw
    by_cases hp : Ev (0 < w.1)
    · have far : Near atBot (time T w.1) := tendsto_time.comp
        (tendsto_nhdsWithin_iff.mpr ⟨nw.fst,hp⟩)
      exact vert_fold hp
        (h.remote p remote.1 (w := (time T w.1,w.2)) far nw.snd le).2
        (toll (dimRate_pos p) nw.fst hp).bound
    · refine AllJetAt.zero.congr ((ev_not.mpr hp).mono (fun neg => ?_))
      exact .of_forall fun _ => ite_eq_right neg
  · have ht := time_le pos hu.2
    have eq := arc.eq ht
    rw [tick_time] at eq
    have due := h.due (d := b.dimRate) p.hut (ht.trans_lt lt) eq
      (p.hut.radius (p.past_heart hz ht).1)
      (eq ▸ pass_ne s.motion (hz.2.2.1.lives _ ht)) s.motion a
    refine ⟨fold_tc pos (due_tc due), ?_⟩
    intro w nw
    have nw' := (nw.fst.map (cd_time (k := 0) (T := T) pos.ne').continuousAt).prodMk nw.snd
    refine vert_fold (nw.fst.ev (lt_mem_nhds pos)) (due_vert due nw') ?_
    simpa only [mul_one] using real_cost (nw.fst.tendsto.inv₀ pos.ne' |>.pow 2)

lemma Gentle.ripe (h : Gentle b v T f) (s : b.Spire) : Ripe b v T f where
  toGentle := h
  spire := s
  tcKernel hz lt _ hu := (h.fold_price s le_rfl hz lt hu).1
  vert hz lt _ hu _ hw := (h.fold_price s le_rfl hz lt hu).2 hw
  tcH hz lt u hu := by
    have m := (h.fold_price s (dimRate_pos s.pod).le hz lt hu).1
    have eq (f : Film e.θ) : Function.uncurry (f.H T) =
        fun x => fold T (f.price b.dimRate 0) (x.2.1,(x.1,0),x.2.2) :=
      funext fun x => f.H_price b.dimRate T _ _ _
    simp only [eq]
    exact (tc (contDiffAt_snd.fst.prodMk ((contDiffAt_fst.prodMk contDiffAt_const).prodMk
      contDiffAt_snd.snd))).andThen m

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope
