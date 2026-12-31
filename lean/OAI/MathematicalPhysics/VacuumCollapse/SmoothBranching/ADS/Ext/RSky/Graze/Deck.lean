module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Graze.Stem
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# The equatorial chart

Three parts: entrance using the inherited optical solution;
chart reversion, velocities and kinematic estimate; certified
low bounds. ADS, optical screening.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Graze

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KSolve ZoomCalc.ZMove

/-!
# Toric entrance into the equatorial chart

Work on either toric crossing sign with unit inclination
momentum magnitude. Compute physical chart displacements and their
estimates before reversion. Wages through `Breeze`; spatial
derivative error small; high accuracy for arbitrary angular and
time displacements.
-/

section
open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed

variable [Zoom]

theorem av3 {a b c : K → K} (ha : Arc a) (hb : Arc b) (hc : Arc c) :
    Arc (fun t => vec3 (a t) (b t) (c t)) := by
  apply arc_pi_iff.mpr; intro i; fin_cases i
  exact ha
  exact hb
  exact hc

theorem av4 {a b c d : K → K} (ha : Arc a) (hb : Arc b) (hc : Arc c) (hd : Arc d) :
    Arc (fun t => vec4 (a t) (b t) (c t) (d t)) := by
  apply arc_pi_iff.mpr; intro i; fin_cases i
  exact ha
  exact hb
  exact hc
  exact hd

attribute [local zmove] av3 av4

theorem high_same {q} (a : K) : High q (a-a) := by rw [sub_self]; exact .zero

/-- Signed latitude momentum. -/
def tip2 (x : X) := 1 - (-x 2 / K.cos (x 3))^2

abbrev mark (α : Type) [Field α] (b : Bool) : α := bif b then 1 else -1

def tip (b : Bool) (x : X) := mark K b * K.sqrt (tip2 x)

section

theorem priced {x : K} (h : |x| ≤ 1e10) : Price 0 x :=
  (show Price 0 (1e10:K) by zprice []).of_abs_le (h.trans (le_abs_self _))

theorem unitPrice {x : K} (h : 1e-10 ≤ x ∧ x ≤ 1e10) : ExactPrice 0 x :=
  ⟨priced (by ksolve [h]),
   (show Low 0 (1e-10:K) by zprice []).of_abs_le (by ksolve [h])⟩

theorem fleck {x : K} (h : High 0 x) : |x| < 1e-10 := by
  simpa only [abs_of_pos (show (0:K) < 1e-10 by ksolve [])] using
    h.abs_lt (show Low 0 (1e-10:K) by zprice [])

abbrev Room := Cabin 0.001

variable {x y : X} (h : Room x)
include h

theorem Room.cos : 0.999 ≤ K.cos (x 3) ∧ K.cos (x 3) ≤ 1 := by
  ksolve [h, K.abs_cos_sub_cos_le (x 3) 0, K.cos_zero, K.abs_cos_le_one (x 3)]

theorem Room.opt : 0.9 ≤ tip2 x ∧ tip2 x ≤ 1 := by
  unfold tip2
  have : |-x 2 / (x 3).cos| ≤ 0.25 := by ksolve [h,h.cos]
  ksolve [this]

theorem Room.opt_pos : 0 < tip2 x := by ksolve [h.opt]

theorem Room.root : 0.9 ≤ (tip2 x).sqrt ∧ (tip2 x).sqrt ≤ 1 := by
  ksolve [h.opt]

omit h in
theorem mark_opts (b : Bool) : mark K b = 1 ∨ mark K b = -1 := by
  cases b; right; rfl; left; rfl

theorem Room.tip_sq (b) : tip b x ^ 2 = tip2 x := by
  unfold tip
  rw [mul_pow,K.sq_sqrt h.opt_pos.le]
  cases b <;> simp [mark]

theorem Room.signed (b) : 0.9 ≤ mark K b * tip b x ∧ |tip b x| ≤ 1 := by
  unfold tip
  ksolve [h.root,mark_opts b]

omit h

theorem room {x} (hx : Cabin 0.0008 x) {y : X} (h : y ∈ disc 0 x) : Room y := by
  have h' (i : Fin 4) : |y i - x i| < 1e-10 := fleck ((show High 0 _ from h).apply i)
  ksolve [hx,h' 2,h' 3]

variable [ArcTheory] [ElemTheory]

theorem holTip (b) : Hol (tip b) {x | Room x} := by
  intro y ay hy
  have c {t} (ht : t ∈ delta) : ExactPrice 0 ((y t 3).cos) :=
    unitPrice (by ksolve [Room.cos (hy ht)])
  have o {t} (ht : t ∈ delta) : ExactPrice 0 (tip2 (y t)) :=
    unitPrice (by ksolve [Room.opt (hy ht)])
  have z := zero_mem_delta
  have u {t} (ht : t ∈ delta) : Price 0 (y t 3) :=
    priced (le_trans (hy ht).2 (by ksolve []))
  have ac := (ay.apply 3).cos (fun _ ht => (u ht).sub (u z))
  have atip := (Arc.const 1).sub (((ay.apply 2).neg.div ac
    (fun _ ht => (c ht).price) (c z).low).pow 2)
  exact (Arc.const (mark K b)).mul
    (atip.sqrt (o z).low fun _ ht => (o ht).price.sub (o z).price)

theorem moveTip (b) (hx : Cabin 0.0008 x) {q} (hq : 0 ≤ q)
    (hc : High q (y 2 - x 2)) (hy : High q (y 3 - x 3)) :
    High q (tip b y - tip b x) := by
  let w := vec4 (x 0) (x 1) (y 2) (y 3)
  have h : High q (w - x) := by
    apply high_pi_iff.mpr; intro i; fin_cases i
    · exact show High q (x 0 - x 0) by rw [sub_self]; exact .zero
    · exact show High q (x 1 - x 1) by rw [sub_self]; exact .zero
    exact hc
    exact hy
  change High q (tip b w - tip b x)
  simpa only [zero_add,sub_zero] using ((holTip b).mono (fun _ => room hx)).high_sub_disc
    (fun z hz => priced (le_trans ((room hx hz).signed b).2 (by ksolve [])))
    (h.mono hq) mem_disc_self h

end

/-- Product of size bounds in seven dimensions. -/
abbrev Seven (x : TS K) (r : K) :=
  |x.1| ≤ r ∧
  (|x.2.1 0| ≤ r ∧ |x.2.1 1| ≤ r ∧ |x.2.1 2| ≤ r) ∧
  (|x.2.2 0| ≤ r ∧ |x.2.2 1| ≤ r ∧ |x.2.2 2| ≤ r)

theorem seven [GenericTheory] {x : TS K} {r} : size x ≤ r ↔ Seven x r := by
  rw [size_le_iff]
  constructor
  · rintro ⟨-,h⟩
    have p (i : Fin 3) := h (Sum.inr (Sum.inl ⟨i,()⟩))
    have q (i : Fin 3) := h (Sum.inr (Sum.inr ⟨i,()⟩))
    exact ⟨h (Sum.inl ()), ⟨p 0,p 1,p 2⟩, q 0,q 1,q 2⟩
  · rintro ⟨a,⟨b,c,d⟩,e,f,g⟩
    refine ⟨(abs_nonneg _).trans a, ?_⟩
    rintro (_|⟨i,_⟩|⟨i,_⟩)
    · exact a
    · fin_cases i; exact b; exact c; exact d
    · fin_cases i; exact e; exact f; exact g

variable [Request] [Design] [Block]
variable [Bell] [AlmanacTables]

def torch (p : Port) (b : Bool) (x : X) : TS K :=
  (x 0 / p.slow,vec3 (x 1) 3 (x 3),vec3 (-x 2) 0 (tip b x))

def torchR [UIdx] (b : Bool) (x : V 4) : TS ℝ :=
  (x 0 / Bell.slow,vec3 (x 1) 3 (x 3),vec3 (-x 2) 0
    (mark ℝ b * √(1 - (-x 2 / Real.cos (x 3))^2)))

variable [Morn] [Shed] [Legacy] {p : Port} (g : Good p)
variable {x y : X}

section
omit [AlmanacTables] [Morn] [Shed] [Legacy]

theorem Room.i (p : Port) (b) (hx : Room x) : (torch p b x).I = 1 := by
  change K.sqrt ((-x 2 / (x 3).cos)^2 + tip b x ^ 2) = _
  rw [hx.tip_sq,tip2,add_sub_cancel,K.sqrt_one]

theorem Room.c (p : Port) (b) (hx : Room x) : (torch p b x).c = x 2 := by
  rw [TS.c,hx.i,div_one]
  exact neg_neg _

end

include g

theorem Room.mem (b) (hx : Room x) : torch p b x ∈ p.arcFoot := by
  refine ⟨?_,rfl,?_⟩
  · unfold Port.tube
    rw [mem_ofPred_eq,hx.i,hx.c]
    skies g [hx] unfolding torch
  · rw [hx.c]
    skies g [hx]

theorem Room.draw (b) (hx : Room x) :
    DrawsAt (torch p b) (p.atWorld (torchR b)) x := by
  have i := DrawsAt.id (a := x)
  refine ((i.apply 0).div (.const g.read_slow) g.slow_pos.ne').pair
    ((DrawsAt.pi ?_).pair (DrawsAt.pi ?_))
  · intro j; fin_cases j
    exact i.apply 1
    exact .const (.ofNat 3)
    exact i.apply 3
  · intro j; fin_cases j
    exact (i.apply 2).neg
    exact .const .zero
    have hb : Reads (mark K b) (mark ℝ b) := by cases b; exact Reads.one.neg; exact .one
    exact (DrawsAt.const hb).mul (((DrawsAt.const Reads.one).sub
      (((i.apply 2).neg.div (i.apply 3).cos (by ksolve [hx.cos])).pow 2)).sqrt hx.opt_pos)

omit g
section
omit [Request] [Design] [Block] [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

def az (x : X) := -x 2 / K.cos (x 3)^2
def key (x : X) := (x 2)^2 * K.sin (x 3) / K.cos (x 3)^3

def dTip (b : Bool) (x v : X) :=
  (az x * v 2 - key x * v 3) / tip b x

theorem Room.d_tip [ElemTheory] (hx : Room x) (b : Bool) (v : X) :
    HasDifZ (tip b) x v (dTip b x v) := by
  have c : K.cos (x 3) ≠ 0 := by ksolve [hx.cos]
  have i := HasDifZ.id (x := x) (v := v)
  have d := ((i.apply 2).neg.div (i.apply 3).cos c).pow 2
  have d2 : HasDifZ tip2 x v (2*(az x * v 2 - key x * v 3)) := by
    convert! (HasDifZ.const 1).sub d using 1
    simp only [az,key,Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  convert! (HasDifZ.const (mark K b)).mul (d2.sqrt hx.opt_pos) using 1
  unfold dTip tip
  rcases mark_opts b with h|h <;> rw [h] <;> ring

theorem Room.az_key (hx : Room x) :
    |az x| ≤ 1 ∧ |key x| ≤ 1 := by
  unfold az key
  have s : |(x 2)^2| ≤ 0.1 := by ksolve [hx]
  have : |(x 2)^2 * K.sin (x 3)| ≤ 0.1 :=
    (abs_mul ..).le.trans ((mul_le_of_le_one_right (abs_nonneg _)
      (K.abs_sin_le_one _)).trans s)
  ksolve [hx,hx.cos,this]

theorem Room.d_bound (hx : Room x) (b : Bool) {v : X}
    (v₂ : |v 2| ≤ 0.1) (v₃ : |v 3| ≤ 0.1) : |dTip b x v| ≤ 1 := by
  have hb : 0.9 ≤ |tip b x| := by ksolve [hx.signed b,mark_opts b]
  have h₁ : |az x * v 2| ≤ 0.1 := by ksolve [hx.az_key.1,v₂]
  have h₂ : |key x * v 3| ≤ 0.1 := by ksolve [hx.az_key.2,v₃]
  unfold dTip
  ksolve [hb,h₁,h₂]

end

def dTorch (p : Port) (b : Bool) (x v : X) : TS K :=
  (v 0 / p.slow,vec3 (v 1) 0 (v 3),vec3 (-v 2) 0 (dTip b x v))

omit [AlmanacTables] [Morn] [Shed] [Legacy] in
theorem Room.d_torch [ElemTheory] (hx : Room x) (b : Bool) (v : X) :
    HasDifZ (torch p b) x v (dTorch p b x v) := by
  have i := HasDifZ.id (x := x) (v := v)
  unfold dTorch torch
  refine HasDifZ.pair ?_ ((hasDifZ_pi_iff.mpr ?_).pair (hasDifZ_pi_iff.mpr ?_))
  · simpa [div_eq_mul_inv] using (i.apply 0).mul (HasDifZ.const p.slow⁻¹)
  · intro j; fin_cases j
    exact i.apply 1
    exact HasDifZ.const _
    exact i.apply 3
  · intro j; fin_cases j
    exact (i.apply 2).neg
    exact HasDifZ.const _
    exact hx.d_tip b v

/-! ## Local regularity -/
variable [ArcTheory] {z : TS K}

section
omit [AlmanacTables] [Morn] [Shed] [Legacy]

omit [ArcTheory] in
theorem deck (p : Port) (b) {t u : K} (ht : y 0 = x 0 + t)
    (hu : y 1 = x 1 + u) (h₂ : y 2 = x 2) (h₃ : y 3 = x 3) :
    torch p b y = Lens.send (torch p b x) (t / p.slow) u := by
  unfold torch tip tip2 Lens.send
  rw [ht,hu,h₂,h₃,add_div]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i
  fin_cases i
  · rfl
  · exact (add_zero _).symm
  · exact (add_zero _).symm

variable [ElemTheory]

omit [ArcTheory] [ElemTheory] in
theorem Room.sos (p : Port) (b) (hx : Room x) :
    let z := torch p b x
    (z.2.2 0 / K.cos (z.2.1 2)) ^ 2 + z.2.2 2 ^ 2 = 1 := by
  change (-x 2 / K.cos (x 3))^2 + tip b x ^ 2 = 1
  rw [hx.tip_sq,tip2,add_sub_cancel]

theorem Room.hol_i (p : Port) (b) (hx : Room x) :
    HolAt TS.I (torch p b x) := by
  have i := HolAt.id (x := torch p b x)
  unfold TS.I
  refine HolAt.comp ?_ (((i.snd.snd.apply 0).div
    (HolAt.comp ⟨_,hol_cos _⟩ (i.snd.fst.apply 2)) ?_).pow 2 |>.add
    ((i.snd.snd.apply 2).pow 2))
  · rw [hx.sos]
    exact ⟨_,hol_sqrt (show Low 0 (1:K) by zprice [])⟩
  · change K.cos (x 3) ≠ 0
    ksolve [hx.cos]

theorem Room.hol_c (p : Port) (b) (hx : Room x) :
    HolAt TS.c (torch p b x) :=
  (HolAt.id.snd.snd.apply 0).neg.div (hx.hol_i p b) (by rw [hx.i]; exact one_ne_zero)

end

include g

omit [ArcTheory] in
theorem Good.hol_base (hz : z ∈ p.tube) : HolAt p.lens.base z := by
  refine ⟨_,fun u a h => (g.optic.worthy.hol _ hz
    (a.pair (.const (0,0))) fun _ ht =>
      ⟨h ht,mem_disc_self,mem_disc_self⟩).congr ?_⟩
  intro t _
  have e : vec3 (0:K) 0 0 = 0 := by funext i; fin_cases i <;> rfl
  simp [Lens.send,e]

omit [ArcTheory] in
theorem Good.hol_shift (hz : z ∈ p.tube) : HolAt p.lens.shift z :=
  (g.hol_base hz).sub ((HolAt.const _).pair HolAt.id.snd)

theorem Good.hol_R (hz : z ∈ p.tube) : HolAt p.R z :=
  (((g.hol_base hz).snd.fst.apply 1).sub (.const _)).div (.const _) g.spin_pos.ne'

omit [ArcTheory] in
theorem Good.draw_base [TransferTheory] (hz : z ∈ p.tube) :
    DrawsAt p.lens.base (p.atWorld Legacy.lens.base) z :=
  (g.book.base _ hz).models_shadowZ.drawsAt (g.book.base _ hz)
    (disc_mem_nhdsZ _)

abbrev Nest := Cabin 0.0008

variable [ElemTheory]

omit g [AlmanacTables] [Morn] [Shed] [Legacy] in
theorem arcTorch (b) : Hol (torch p b) {x | Room x} := by
  intro y ay hy
  have a := holTip b ay hy
  unfold torch
  simp only [div_eq_mul_inv]
  zmove [ay,a]

theorem Good.wageBase (b) (hx : Nest x) :
    Hol (fun y => p.lens.base (torch p b y)) {y | Breeze p x y} := by
  have hr := room hx mem_disc_self
  have fee : p.fee (torch p b x).c ≤ deep p := by
    rw [hr.c,Port.fee,ite_eq_left (show x 2 ≤ 0.26 by skies g [hx])]
    unfold Port.w width
    price [g.dw]
  intro y ay hy
  let v (t : K) := vec4 (x 0) (x 1) (y t 2) (y t 3)
  have hv {t} (ht : t ∈ delta) : Room (v t) :=
    hx.grow g (y := y t) (hy ht) (R := 0.001) (by skies g)
  have av : Arc (fun t => torch p b (v t)) :=
    arcTorch (p := p) b (by unfold v; zmove [ay]) (fun _ => hv)
  refine (g.optic.worthy.hol _ (hr.mem g b).1
    (av.pair (((ay.apply 1).sub (.const (x 1))).pair
      ((ay.apply 0).sub (.const (x 0))))) ?_).congr ?_
  · intro t ht
    have h : Breeze p x (y t) := hy ht
    refine ⟨High.mono ?_ fee, ?_, ?_⟩
    · refine High.pair (high_same _) (High.pair (high_pi_iff.mpr ?_) (high_pi_iff.mpr ?_))
      · intro i; fin_cases i
        exact high_same (x 1)
        exact high_same 3
        exact h.lat
      · intro i; fin_cases i
        · exact show High (deep p) (-y t 2 - -x 2) from by
            simpa only [neg_sub'] using h.radius.neg
        exact high_same 0
        exact moveTip b hx (by price [g.dw]) h.radius h.lat
    · simpa [disc] using h.angle.mono (show p.azimuth ≤ light p by
        unfold Port.azimuth; price [g.dw])
    · simpa [disc] using h.time.mono (show p.delay ≤ light p by
        unfold Port.delay; price [g.dw])
  · intro t _
    exact congrArg p.lens.base (deck p b (x := v t) (y := y t)
      (add_sub_cancel ..).symm (add_sub_cancel ..).symm rfl rfl).symm

omit [ElemTheory] [ArcTheory] in
section

theorem Good.per (b) (hx : Room x) {v} (hr : Returns p v) :
    p.lens.shift (torch p b (x + v)) = p.lens.shift (torch p b x) := by
  obtain ⟨ht,⟨i,hi,e⟩,hc,hy⟩ := hr
  rw [deck p b (x := x) (y := x + v) (t := v 0) (u := v 1) rfl rfl
    (by skies g [hc]) (by skies g [hy]),e]
  exact g.optic.worthy.periods _ (hx.mem g b).1 _ _ ht hi

theorem Good.fly (b) (hx : Room x) (hc : x 2 = y 2) (hy : x 3 = y 3) :
    size (p.lens.shift (torch p b y) - p.lens.shift (torch p b x)) ≤
      p.pow (1.9 * s 800) := by
  rw [deck p b (add_sub_cancel ..).symm (add_sub_cancel ..).symm hc.symm hy.symm]
  exact g.optic.variation _ (hx.mem g b).1 _ _

end

variable [GenericTheory]

omit g [ElemTheory] [Request] [Design] [Block] [Bell] [AlmanacTables] [Morn] [Shed] [Legacy] in
theorem slope_by_small {f : Invoice} (hf : HolAt f x) {c : K}
    (h : ∀ v : X, v 0 = 0 → size v ≤ 0.1 → |difZ f x v| ≤ 0.1 * c)
    (v : X) (hv : v 0 = 0) :
    |difZ f x v| ≤ c * size v := by
  rcases (size_nonneg v).eq_or_lt with hz|hz
  · obtain rfl := size_eq_zero.mp hz.symm
    rw [difZ_dir_zero, ← hz,mul_zero,abs_zero]
  let q := 0.1 / size v
  have hq : 0 < q := by unfold q; positivity
  have ht := h (q • v) (by simp [hv]) (by
    rw [size_smul,abs_of_pos hq,show q * size v = 0.1 from div_mul_cancel₀ _ hz.ne'])
  rw [hf.difZ_dir_smul,smul_eq_mul,abs_mul,abs_of_pos hq] at ht
  apply le_of_mul_le_mul_left _ hq
  refine ht.trans ?_
  rw [mul_left_comm q,show q * size v = 0.1 from div_mul_cancel₀ _ hz.ne',mul_comm]

omit g [ElemTheory] [ArcTheory] [AlmanacTables] [Morn] [Shed] [Legacy] in
theorem smallTorch (p : Port) (b) (hx : Room x) (v : X) (hv : v 0 = 0) (hs : size v ≤ 0.1) :
    size (dTorch p b x v) ≤ 1 := by
  obtain ⟨-,v₁,v₂,v₃⟩ := four.mp hs
  rw [seven]
  refine ⟨?_,⟨?_,?_,?_⟩,?_,?_,hx.d_bound b v₂ v₃⟩
  · change |v 0 / p.slow| ≤ _
    rw [hv,zero_div,abs_zero]; exact zero_le_one
  · exact v₁.trans (by ksolve [])
  · exact show |(0:K)| ≤ 1 by ksolve []
  · exact v₃.trans (by ksolve [])
  · exact show |-v 2| ≤ 1 by ksolve [v₂]
  · exact show |(0:K)| ≤ 1 by ksolve []

variable [TransferTheory]

def shake (p : Port) (b : Bool) (i : Fin 3) : Invoice :=
  fun x => (p.lens.shift (torch p b x)).2.1 i

def shakeR (b : Bool) (i : Fin 3) : Raw :=
  fun x => (Legacy.lens.base (torchR b x)).2.1 i - (torchR b x).2.1 i

omit g [TransferTheory] [ElemTheory] [ArcTheory] [Request] [Design] [Block] [Bell]
    [AlmanacTables] [Morn] [Shed] [Legacy] in
theorem xyz {r} (hz : size z ≤ r) (i) : |z.2.1 i| ≤ r := by
  obtain ⟨a,b,c⟩ := (seven.mp hz).2.1
  fin_cases i; exact a; exact b; exact c

theorem Good.freshShake (b i) : Fresh p 0.0008 1 (shake p b i) (shakeR b i) := by
  have gl : Glint p Nest (shake p b i) (shakeR b i) := by
    constructor
    · intro x hx y ay hy
      have atorch := arcTorch (p := p) b ay
        (fun _ ht => hx.grow g (hy ht) (by skies g))
      exact ((g.wageBase b hx ay hy).snd.fst.apply i).sub (atorch.snd.fst.apply i)
    · intro x v hx hr
      unfold shake
      rw [g.per b (room hx mem_disc_self) hr]
    · intro x hx
      have hr := room hx mem_disc_self
      have d := hr.draw g b
      exact (((g.draw_base (hr.mem g b).1).comp d).snd.fst.apply i).sub (d.snd.fst.apply i)
  refine ⟨gl,?_,?_,?_⟩
  · intro x hx
    exact (xyz (g.optic.worthy.close _ ((room hx mem_disc_self).mem g b).1) i).trans (by skies g)
  · intro x v hx
    refine slope_by_small (gl.atZ g hx) ?_ v
    intro w hw hs
    have hr := room hx mem_disc_self
    have hz := (hr.mem g b).1
    unfold shake
    rw [(((hr.d_torch b w).comp (g.hol_shift hz)).snd.fst.apply i).difZ]
    exact (xyz (g.optic.worthy.close_dif _ hz _ (smallTorch p b hr w hw hs)) i).trans (by skies g)
  · intro x y hx hc hy
    rw [abs_sub_comm]
    exact (xyz (g.fly b (room hx mem_disc_self) hc hy) i).trans (by skies g)

def twitch (p : Port) (b : Bool) : Invoice :=
  fun x => p.R (torch p b x) - x 2

def twitchR (b : Bool) : Raw :=
  fun x => ((Legacy.lens.base (torchR b x)).2.1 1 - 3) / photonWidth - x 2

omit g [AlmanacTables] [Morn] [Shed] [ArcTheory] [GenericTheory] [TransferTheory] [ElemTheory] in
theorem twitch_eq (b) (x : X) :
    twitch p b x = shake p b 1 x / p.s - x 2 := rfl

theorem Good.freshTwitch (b) : Fresh p 0.0008 1 (twitch p b) (twitchR b) := by
  have gl : Glint p Nest (twitch p b) (twitchR b) := by
    have h := g.freshShake b 1
    constructor
    · intro x hx y ay hy
      simp only [twitch_eq,div_eq_mul_inv]
      exact ((h.wage x hx ay hy).mul (.const _)).sub (ay.apply 2)
    · intro x v hx hr
      rw [twitch_eq,twitch_eq,h.period _ _ hx hr, Pi.add_apply,hr.2.2.1,add_zero]
    · intro x hx
      exact ((h.draw x hx).div (.const g.read_spin) g.spin_pos.ne').sub (DrawsAt.id.apply 2)
  refine ⟨gl,?_,?_,?_⟩
  · intro x hx
    have hr := room hx mem_disc_self
    have h := g.optic.worthy.radial _ (hr.mem g b).1
    rw [hr.c] at h
    rw [twitch_eq,div_sub' g.spin_pos.ne',abs_div,abs_of_pos g.spin_pos]
    apply (div_le_iff₀ g.spin_pos).mpr
    rw [mul_comm (nib _)]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans h
  · intro x v hx
    refine slope_by_small (gl.atZ g hx) ?_ v
    intro w hw hs
    have hr := room hx mem_disc_self
    have hz := hr.mem g b
    have he : (fun y => p.R (torch p b y) - (torch p b y).c) =ᶠ[nhdsZ x] twitch p b := by
      filter_upwards [disc_mem_nhdsZ 0] with y hy
      rw [(room hx hy).c]; rfl
    rw [(((hr.d_torch b w).comp ((g.hol_R hz.1).sub (hr.hol_c p b))).congr he).difZ]
    exact (g.optic.first _ hz _ (smallTorch p b hr w hw hs) rfl rfl).trans (by skies g)
  · intro x y hx hc hy
    rw [abs_sub_comm,twitch_eq,twitch_eq,hc,sub_sub_sub_cancel_right,← sub_div,abs_div,
      abs_of_pos g.spin_pos]
    exact (div_le_iff₀ g.spin_pos).mpr ((xyz (g.fly b (room hx mem_disc_self) hc hy) 1).trans
      (by skies g))

end

/-!
# Equatorial chamber

Revert the inherited photon chart near the equator. Work
with three versions of a point (crossing sign fixed):
* toric `x` (θ, φ, c, y);
* `scene x`: φ,y replaced by their physical counterparts;
* also replacing c by physical radius.

One-to-one correspondence. Identify the radial shift in both
of the latter charts (`dip`, `dipAt`), and its regularity.
Also prove the kinematic estimate (see `Good.yaw`) via a barrier.
`L` gives radius as a function on the middle chart.
-/

section
open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed

abbrev eT {α : Type} [Field α] : Fin 4 → α := vec4 1 0 0 0
abbrev eP {α : Type} [Field α] : Fin 4 → α := vec4 0 1 0 0
abbrev eC {α : Type} [Field α] : Fin 4 → α := vec4 0 0 1 0
abbrev eY {α : Type} [Field α] : Fin 4 → α := vec4 0 0 0 1

section
variable [Zoom]

theorem readVec {a b c d : K} {x y z w : Hy ℝ}
    (ha : Reads a x) (hb : Reads b y) (hc : Reads c z) (hd : Reads d w) :
    Reads (vec4 a b c d) (vec4 x y z w) := by
  intro i; fin_cases i
  exact ha
  exact hb
  exact hc
  exact hd

variable {A} [Add A] [SMul K A]

theorem dVec {f g h i : A → K} {a b c d : K} {x v}
    (hf : HasDifZ f x v a) (hg : HasDifZ g x v b) (hh : HasDifZ h x v c) (hi : HasDifZ i x v d) :
    HasDifZ (fun t => vec4 (f t) (g t) (h t) (i t)) x v (vec4 a b c d) := by
  apply hasDifZ_pi_iff.mpr; intro j; fin_cases j
  exact hf
  exact hg
  exact hh
  exact hi

end

variable [Zoom] [Request] [Design] [Block]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]
variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [TransferTheory]

section
variable (p : Port) (b : Bool)

/-- From toric to middle chart. -/
def scene (x : X) :=
  x + shake p b 0 x • eP + shake p b 2 x • eY

def unP := retreat p eP (shake p b 0)
def unY := retreat p eY (fun x => shake p b 2 (unP p b x))

/-- From middle to toric. -/
def replay (x : X) := unP p b (unY p b x)

def dip (x : X) := twitch p b (replay p b x)
def L (x : X) := x 2 + dip p b x

/-- Middle to physical. -/
def display (x : X) := x + dip p b x • eC

def unC := retreat p eC (dip p b)
def dipAt (x : X) := dip p b (unC p b x)

variable [UIdx]

def unPR := retreatR eP (shakeR b 0)
def unYR := retreatR eY (fun x => shakeR b 2 (unPR b x))
def replayR (x : V 4) := unPR b (unYR b x)
def dipR (x : V 4) := twitchR b (replayR b x)
def LR (x : V 4) := x 2 + dipR b x
def unCR := retreatR eC (dipR b)
def dipAtR (x : V 4) := dipR b (unCR b x)
end

namespace Good

variable {p : Port} (g : Good p) (b : Bool)
include g

omit [IntegrationTheory] in
theorem turnP : Turn p 0.0008 1 (shake p b 0) (shakeR b 0) eP :=
  ⟨g.freshShake b 0, by ksolve [], four.mpr (by skies g),rfl⟩

theorem carryP {f : Invoice} {r : Raw} (h : Fresh p 0.0008 1 f r) :
    Fresh p 0.0007 2 (fun x => f (unP p b x)) (fun x => r (unPR b x)) :=
  (g.turnP b).fresh g (u := eP) (readVec .zero .one .zero .zero) h (by skies g) (by skies g)

theorem turnY : Turn p 0.0007 2 (fun x => shake p b 2 (unP p b x))
    (fun x => shakeR b 2 (unPR b x)) eY :=
  ⟨g.carryP b (g.freshShake b 2), by ksolve [], four.mpr (by skies g),rfl⟩

theorem freshDip : Fresh p 0.0006 4 (dip p b) (dipR b) :=
  (g.turnY b).fresh g (u := eY) (readVec .zero .zero .zero .one)
    (g.carryP b (g.freshTwitch b)) (by skies g) (by skies g)

theorem turnC : Turn p 0.0006 4 (dip p b) (dipR b) eC :=
  ⟨g.freshDip b, by ksolve [], four.mpr (by skies g),rfl⟩

theorem freshAt : Fresh p 0.0005 8 (dipAt p b) (dipAtR b) :=
  (g.turnC b).fresh g (u := eC) (readVec .zero .zero .one .zero)
    (g.freshDip b) (by skies g) (by skies g)

variable {x : X}

theorem from_scene (hx : Cabin 0.0006 x) : replay p b (scene p b x) = x := by
  let y := x + shake p b 0 x • eP
  have hy : Cabin 0.0006 y := by skies g [hx]
  have left : unP p b y = x :=
    (g.turnP b).left g (by skies g [hx]) (by skies g [hy])
  have e : scene p b x = y + shake p b 2 (unP p b y) • eY := by rw [left]; rfl
  have hz : Graze.cut p 0.0007 (scene p b x) := by
    skies g [hx,(g.freshShake b 2).tiny x (by skies g [hx])] unfolding scene
  rw [e] at hz ⊢
  unfold replay unY
  rw [(g.turnY b).left g (by skies g [hy]) hz,left]

theorem scene_from (hx : Cabin 0.0006 x) : scene p b (replay p b x) = x := by
  have hx' : Graze.cut p 0.0007 x := by skies g [hx]
  have hy : Cabin 0.0007 (unY p b x) := (g.turnY b).fits g hx'
  unfold scene replay unP
  rw [(g.turnP b).right g (by skies g [hy])]
  exact (g.turnY b).right g hx'

theorem replay_nest (hx : Cabin 0.0006 x) : Nest (replay p b x) := by
  have hy : Cabin 0.0007 (unY p b x) := (g.turnY b).fits g (by skies g [hx])
  exact (g.turnP b).fits g (by skies g [hy])

omit [IntegrationTheory] in
theorem scene_move (hx : Nest x) : size (scene p b x - x) ≤ nib p := by
  rw [four]
  skies g [(g.freshShake b 0).tiny _ hx,(g.freshShake b 2).tiny _ hx] unfolding scene

theorem replay_move (hx : Cabin 0.0006 x) : size (replay p b x - x) ≤ nib p := by
  have h := g.scene_move b (g.replay_nest b hx)
  rwa [g.scene_from b hx, ← size_neg, neg_sub] at h

theorem un_display (hx : Cabin 0.0005 x) : unC p b (display p b x) = x := by
  have h : Cabin 0.0006 x := by skies g [hx]
  exact (g.turnC b).left g h (by skies g [hx,(g.freshDip b).tiny _ h])

theorem display_un (hx : Cabin 0.0005 x) : display p b (unC p b x) = x :=
  (g.turnC b).right g (by skies g [hx])

theorem un_shift (hx : Cabin 0.0005 x) :
    unC p b x = x - dipAt p b x • eC := by
  rw [eq_sub_iff_add_eq]
  exact g.display_un b hx

theorem display_move (hx : Cabin 0.0006 x) : size (display p b x - x) ≤ nib p := by
  rw [four]
  skies g [(g.freshDip b).tiny _ hx] unfolding display

/-! ## Reading off the two sheets -/

end Good

/-- At a toric point `z` matching the middle coordinate `x`. -/
structure Matches (p : Port) (b : Bool) (z : TS K) (x : X) : Prop where
  foot : z ∈ p.arcFoot
  unit : z.I = 1
  up : 0 < mark K b * z.2.2 2
  c : z.c = x 2
  time : z.1 = x 0 / p.slow
  angle : p.lens.x z 0 = x 1
  lat : p.lens.x z 2 = x 3
  radius : p.R z = L p b x

namespace Good

variable {p : Port} (g : Good p) (b : Bool) {x : X}
include g

theorem scene_matches (hx : Cabin 0.0006 x) :
    Matches p b (torch p b x) (scene p b x) := by
  have hr : Room x := by skies g [hx]
  have e : scene p b x 2 = x 2 := by skies g unfolding scene
  refine ⟨hr.mem g _,hr.i _ _,?_,(hr.c ..).trans e.symm,?_,?_,?_,?_⟩
  · change 0 < mark K b * tip b x
    ksolve [hr.signed b]
  · rw [show scene p b x 0 = x 0 by skies g unfolding scene]; rfl
  · skies g unfolding Lens.x,scene,shake,Lens.shift,torch
  · skies g unfolding Lens.x,scene,shake,Lens.shift,torch
  · rw [L,dip,g.from_scene b hx,twitch,e,add_sub_cancel]

theorem matches_replay (hx : Cabin 0.0005 x) :
    Matches p b (torch p b (replay p b x)) x := by
  have h : Cabin 0.0006 x := by skies g [hx]
  have r : Cabin 0.0006 (replay p b x) := by
    skies g [hx,four.mp (g.replay_move b h)]
  have m := g.scene_matches b r
  rwa [g.scene_from b h] at m

omit [AlmanacTables] [Morn] [Shed] [ArcTheory] [ElemTheory] [GenericTheory]
  [IntegrationTheory] [TransferTheory] g in
theorem pair {u v : TS K}
    (h : Matches p true u x) (k : Matches p false v x) (hz : x 3 = 0) :
    p.Pair u v :=
  ⟨h.foot,k.foot,h.lat.trans hz,k.lat.trans hz,h.unit,k.unit,
   by simpa [mark] using h.up,by simpa [mark] using k.up,
   h.c.trans k.c.symm,h.time.trans k.time.symm,h.angle.trans k.angle.symm⟩

theorem L_split (hx : Cabin 0.0005 x) (hz : x 3 = 0) :
    |L p true x - L p false x| ≤ p.cutgap := by
  have a := g.matches_replay true hx
  have b := g.matches_replay false hx
  rw [← a.radius, ← b.radius]
  exact g.optic.split _ _ (pair a b hz)

theorem L_gap (hx : Cabin 0.0005 x) (hz : x 3 = 0)
    (ha : 1 - 1e-8 ≤ K.cos (x 1 - p.patch.2))
    (ht : 1 - p.pow (s 351) ≤ K.cos (x 0 - p.patch.1)) :
    L p true x + 0.0001 * p.cutgap < L p false x := by
  have a := g.matches_replay true hx
  have b := g.matches_replay false hx
  rw [← a.radius, ← b.radius]
  apply g.optic.gap_sign _ _ (pair a b hz)
  rw [Port.Favorable,a.angle,a.time,mul_div_cancel₀ _ g.slow_pos.ne']
  exact ⟨ha, ht⟩

/-- In the domain of this projection to physical latitude,
one of the sheets applies. -/
theorem project {z : TS K} (ha : z ∈ p.arcFoot) (hi : z.I = 1)
    (hc : |z.c - 0.24| ≤ 0.0005) (hy : |p.lens.x z 2| ≤ 0.0005) :
    ∃ b, Matches p b z
      (vec4 (p.slow * z.1) (p.lens.x z 0) z.c (p.lens.x z 2)) := by
  let x := vec4 (p.slow * z.1) (z.2.1 0) z.c (z.2.1 2)
  have h : |p.lens.x z 2 - z.2.1 2| ≤ p.pow (s 370) :=
    xyz (g.optic.worthy.close z ha.1) 2
  have hx : Cabin 0.0006 x := by
    exact ⟨hc.trans (by ksolve []), show |z.2.1 2| ≤ _ by skies g [hy,h]⟩
  have hc : -x 2 = z.2.2 0 := by
    change -z.c = _
    rw [TS.c,hi,div_one,neg_neg]
  have e : tip2 x = z.2.2 2 ^ 2 := by
    rw [tip2,hc,sub_eq_iff_eq_add,add_comm]
    have e : z.I^2 = 1 := by rw [hi,one_pow]
    rw [TS.I,K.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at e
    exact e.symm
  obtain ⟨b,hb⟩ : ∃ b, tip b x = z.2.2 2 := by
    simp only [tip,e,K.sqrt_sq_eq_abs]
    rcases le_total 0 (z.2.2 2) with t|t
    · exact ⟨true, by simp [mark,abs_of_nonneg t]⟩
    · exact ⟨false, by simp [mark,abs_of_nonpos t]⟩
  have a := g.scene_matches b hx
  have uz : torch p b x = z := by
    rw [torch,hc,hb,
      show x 0 / p.slow = z.1 from mul_div_cancel_left₀ _ g.slow_pos.ne']
    exact ha.2.1
  rw [uz] at a
  refine ⟨b,?_⟩
  have et : p.slow * z.1 = scene p b x 0 := by
    rw [a.time,mul_div_cancel₀ _ g.slow_pos.ne']
  rw [et,a.angle,a.lat,a.c]
  exact (show vec4 (scene p b x 0) _ _ _ = scene p b x from ext4 rfl rfl rfl rfl).symm ▸ a

theorem glintL : Glint p (Cabin 0.0006) (L p b) (LR b) := by
  constructor
  · exact fun _ hx => (Hol.id.apply 2).add ((g.freshDip b).wage _ hx)
  · intro x h hx hr
    rw [L,L,(g.freshDip b).period _ _ hx hr, Pi.add_apply,hr.2.2.1,add_zero]
  · exact fun _ hx => (DrawsAt.id.apply 2).add ((g.freshDip b).draw _ hx)

end Good
end

section
open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed

/-! ## Toric velocities

Compute the legacy transport on a sheet, including its
push through the toric parametrization `torch`.
-/

variable [Zoom] [Request] [Design] [Block]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

def spot (p : Port) (x : X) : K × K := (x 0 / p.slow,x 2)

def pace (p : Port) (x : X) := p.lens.speed (spot p x)

def whirl (p : Port) (x : X) :=
  p.lens.freq (spot p x) + pace p x * x 2

def flow (p : Port) (b : Bool) (x : X) :=
  vec4 p.slow (whirl p x * az x + pace p x) 0 (whirl p x * tip b x)

variable {p : Port} (g : Good p) (b : Bool) {x : X}
include g

theorem Good.freq_mem (hx : Room x) : spot p x ∈ p.freqDom :=
  by skies g [hx] unfolding Port.freqDom, spot

theorem Good.freqAt (hx : Room x) : HolAt p.lens.freq (spot p x) := by
  refine ⟨_,fun v a h => (g.optic.worthy.freq_hol _ (g.freq_mem hx)
    (a.pair (.const 0)) fun _ ht => ⟨h ht,mem_disc_self⟩).congr ?_⟩
  intro t _
  simp

theorem Good.whirl_bounds (hx : Room x) :
    whirl p x ∈ Icc 0.18 0.2 ∧ |pace p x| ≤ 0.001 := by
  have u : K.sqrt 27 ∈ Icc 5.19 5.2 := by skies g
  have w : weight ∈ Icc 0.19 0.195 := by skies g [u] unfolding weight
  have h := g.optic.worthy.freq_close _ (g.freq_mem hx)
  skies g [w,h,hx] unfolding whirl, pace

theorem Good.flow_bounds (hx : Room x) :
    |flow p b x 1| ≤ 1 ∧ |flow p b x 3| ≤ 1 ∧ 0.15 ≤ mark K b * flow p b x 3 := by
  constructor
  · skies g [g.whirl_bounds hx,hx.az_key.1] unfolding flow
  · have z := (hx.signed b)
    skies g [(g.whirl_bounds hx).1,z,mark_opts b] unfolding flow

variable [ArcTheory] [ElemTheory]

def dI (b : Bool) (x : X) (v : TS K) :=
  az x * v.2.2 0 + tip b x * v.2.2 2 + key x * v.2.1 2

omit g [ArcTheory] [AlmanacTables] [Morn] [Shed] [Legacy] in
theorem Room.d_i (p : Port) (hx : Room x) (v : TS K) :
    HasDifZ TS.I (torch p b x) v (dI b x v) := by
  have i := HasDifZ.id (x := torch p b x) (v := v)
  have c : K.cos (x 3) ≠ 0 := by ksolve [hx.cos]
  have a := (((i.snd.snd.apply 0).div (i.snd.fst.apply 2).cos c).pow 2).add
    ((i.snd.snd.apply 2).pow 2)
  convert! a.sqrt (by rw [hx.sos]; exact zero_lt_one) using 1
  rw [hx.sos,K.sqrt_one]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  have et : (torch p b x).2.2 0 = -x 2 := rfl
  have ey : (torch p b x).2.1 2 = x 3 := rfl
  have ep : (torch p b x).2.2 2 = tip b x := rfl
  rw [et,ey,ep,dI,az,key]
  field_simp
  ring

theorem Good.d_ham (hx : Room x) (v : TS K) (hv : v.1 = 0) :
    difZ p.lens.ham (torch p b x) v =
      whirl p x * dI b x v + pace p x * v.2.2 0 := by
  have d := hx.d_i b p v
  let a := -v.2.2 0 - x 2 * dI b x v
  let q (z : TS K) := (z.1,z.c)
  have e : q (torch p b x) = spot p x := by unfold q; rw [hx.c]; rfl
  have dq : HasDifZ q (torch p b x) v (v.1,a) := by
    have i := HasDifZ.id (x := torch p b x) (v := v)
    refine i.fst.pair ?_
    convert! (i.snd.snd.apply 0).neg.div d (by rw [hx.i]; exact one_ne_zero) using 1
    rw [hx.i,show (torch p b x).2.2 0 = -x 2 by rfl]
    simp [a]
  change difZ (fun z => z.I * p.lens.freq (q z)) _ _ = _
  have et : (v.1,a) = a • ((0,1):K×K) := by ext <;> simp [hv]
  rw [(d.mul (dq.comp (e.symm ▸ g.freqAt hx))).difZ,
    e,hx.i,et,(g.freqAt hx).difZ_dir_smul,smul_eq_mul]
  unfold a whirl pace Lens.speed
  ring

omit [AlmanacTables] [Morn] [Shed] g [ArcTheory] [ElemTheory] in
theorem dTip_flow (hx : Room x) :
    dTip b x (flow p b x) = -(whirl p x * key x) := by
  have h : tip b x ≠ 0 := by ksolve [hx.signed b,mark_opts b]
  change (_ * 0 - _ * (whirl p x * tip b x)) / _ = _
  rw [div_eq_iff h,mul_zero]
  ring

theorem Good.push (hx : Room x) :
    dTorch p b x (flow p b x) = p.lens.X (torch p b x) := by
  rw [dTorch,dTip_flow b hx]
  refine Prod.ext (div_self g.slow_pos.ne') (Prod.ext ?_ ?_)
  · funext i
    change vec3 (whirl p x * az x + pace p x) 0 (whirl p x * tip b x) i =
      difZ _ _ (0,0,Pi.single i 1)
    rw [g.d_ham b hx _ rfl,dI]
    fin_cases i <;> simp [vec3]
  · funext i
    change vec3 (-0) 0 _ i = -difZ _ _ (0,Pi.single i 1,0)
    rw [g.d_ham b hx _ rfl,dI]
    fin_cases i <;> simp [vec3]

theorem Good.forward (hx : Room x) :
    HasDifZ (torch p b) x (flow p b x) (p.lens.X (torch p b x)) := by
  rw [← g.push b hx]
  exact hx.d_torch b _

theorem Good.regular (hx : Room x) :
    HolAt (p.lens.transport p.R) (torch p b x) := by
  let z := torch p b x
  have h : HolAt p.lens.ham z := by
    apply (hx.hol_i p b).mul (HolAt.comp _ (HolAt.id.fst.pair (hx.hol_c p b)))
    rw [hx.c]
    exact g.freqAt hx
  have v : HolAt p.lens.X z :=
    (HolAt.const _).pair ((holAt_pi_iff.mpr (fun _ => h.holAt_difZ_const _)).pair
      (holAt_pi_iff.mpr (fun _ => (h.holAt_difZ_const _).neg)))
  exact ((g.hol_R (hx.mem g b).1).holAt_difZ _).comp
    (f := fun y => (y,p.lens.X y)) (HolAt.id.pair v)

def jet (p : Port) (b : Bool) (x : X) := p.lens.transport p.R (torch p b x)

theorem Good.jet_eq (hx : Room x) :
    difZ (twitch p b) x (flow p b x) = jet p b x := by
  have h := (g.forward b hx).comp (g.hol_R (hx.mem g b).1)
  unfold twitch
  rw [(h.sub (HasDifZ.id.apply 2)).difZ,show flow p b x 2 = 0 by rfl,sub_zero]
  rfl

variable [GenericTheory]

theorem Good.boundX (hx : Room x) : size (p.lens.X (torch p b x)) ≤ 1 := by
  rw [← g.push b hx,dTorch,dTip_flow b hx,seven]
  have ht : flow p b x 0 / p.slow = 1 := div_self g.slow_pos.ne'
  have hc : flow p b x 2 = 0 := rfl
  skies g [ht,hc,g.flow_bounds b hx,(g.whirl_bounds hx).1,hx.az_key.2]

theorem Good.coarse (hx : Nest x) : |jet p b x| ≤ nib p := by
  have r := room hx mem_disc_self
  have f := r.mem g b
  have e : (fun y => p.R (torch p b y) - (torch p b y).c) =ᶠ[nhdsZ x] twitch p b := by
    filter_upwards [disc_mem_nhdsZ 0] with y hy
    rw [(room hx hy).c]; rfl
  have h := (g.forward b r).comp ((g.hol_R f.1).sub (r.hol_c p b))
  rw [← g.jet_eq b r,(h.congr e).difZ]
  apply g.optic.first _ f _ (g.boundX b r) <;> rw [← g.push b r] <;> rfl

variable [TransferTheory]

omit [ArcTheory] [GenericTheory] [ElemTheory] in
theorem Good.liftPace : LiftsOn (pace p) {x | Room x} := by
  have l : LiftsOn p.lens.speed p.freqDom := by
    refine LiftsOn.neg ⟨fun q => fderiv ℝ (p.atWorld Legacy.lens.freq) q (0,1),
      fun z hz w h => ?_⟩
    have t := g.book.freq z hz
    exact (t.models_shadowZ.drawsAt t (disc_mem_nhdsZ _)).reads_difZ h
      (Reads.zero.pair Reads.one)
  exact l.comp (by unfold spot; zmove) (fun _ => g.freq_mem)

omit [ArcTheory] [GenericTheory] [ElemTheory] in
theorem Good.liftFlow : LiftsOn (flow p b) {x | Room x} := by
  have wh := (g.optic.worthy.freq_lifts.comp (by unfold spot; zmove) (fun _ => g.freq_mem)).add
    (g.liftPace.mul (LiftsOn.id.apply 2))
  have wh : LiftsOn (whirl p) {x | Room x} := wh
  unfold flow az tip tip2
  apply LiftsOn.pi
  intro j; fin_cases j <;> simp [vec4] <;> zmove [wh,g.liftPace]
  all_goals first
    | intro a ha; ksolve [Room.cos ha]
    | intro _ a ha; ksolve [Room.cos ha]

theorem Good.liftJet : LiftsOn (jet p b) {x | Nest x} := by
  obtain ⟨w,hw⟩ := g.liftFlow b
  refine ⟨fun x => fderiv ℝ (p.atWorld (twitchR b)) x (w x),fun x hx y hy => ?_⟩
  rw [← g.jet_eq b (room hx mem_disc_self)]
  exact ((g.freshTwitch b).draw x hx).reads_difZ hy (hw (room hx mem_disc_self) hy)

def spritz (p : Port) (b : Bool) (x : X) (i : Fin 3) :=
  (difZ p.lens.shift (torch p b x) (p.lens.X (torch p b x))).2.1 i

def waft (p : Port) (b : Bool) (x : X) : X :=
  flow p b x + spritz p b x 0 • eP + spritz p b x 2 • eY

omit [GenericTheory] [TransferTheory] in
theorem Good.d_scene (hx : Room x) :
    HasDifZ (scene p b) x (flow p b x) (waft p b x) := by
  have d := ((g.forward b hx).comp (g.hol_shift (hx.mem g b).1)).snd.fst
  unfold scene waft
  refine (HasDifZ.id.add ?_).add ?_
  · simpa using! (d.apply 0).smul (HasDifZ.const (eP : X))
  · simpa using! (d.apply 2).smul (HasDifZ.const (eY : X))

omit [TransferTheory] in
theorem Good.wind (hx : Room x) :
    let v := waft p b x
    |v 0| ≤ 1 ∧ |v 1| ≤ 2 ∧ v 2 = 0 ∧ 0.1 ≤ |v 3| := by
  have a (i) : |spritz p b x i| ≤ p.pow (s 259) :=
    xyz (g.optic.worthy.close_dif _ (hx.mem g b).1 _ (g.boundX b hx)) i
  obtain ⟨h₁,-,h₃⟩ := g.flow_bounds b hx
  refine ⟨?_,?_,?_,?_⟩
  · skies g unfolding waft,flow
  · skies g [a 0,h₁] unfolding waft
  · skies g unfolding waft,flow
  · skies g [a 2,h₃,mark_opts b] unfolding waft

end

section
open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed

/-! ## A barrier

The jet (radial velocity) is tiny at crossings. Bound it across
the cabin directly, by comparison with a cone in physical
latitude plus a cheap penalty localizing the maximum. Indeed
we control its derivative along a vector crossing the level
sets of that latitude; a point beating the cone could improve
moving towards the equator. This avoids integrating any flow.
-/

variable [Zoom] [GenericTheory]

theorem cube [IntegrationTheory] (x : X) {r : K} (hr : 0 ≤ r) :
    CompactZ {y | size (y - x) ≤ r} := by
  let c (i : Fin 4) := Icc (x i - r) (x i + r)
  have e : {y | size (y - x) ≤ r} = {y | ∀ i, y i ∈ c i} := by
    ext y
    have m (i) : y i ∈ c i ↔ |(y - x) i| ≤ r := by
      rw [Pi.sub_apply,abs_le]
      unfold c
      rw [mem_Icc]
      constructor <;> intro h <;> ksolve [h]
    simp only [mem_ofPred_eq,m]
    exact ⟨fun h i => (component ..).trans h, sup_le hr⟩
  rw [e]
  apply CompactZ.pi
  intro i
  unfold c
  rw [← Set.uIcc_of_le (by ksolve [hr]), ← boxZ_set_k]
  exact (boxZ ..).compact_set

omit [GenericTheory] in
private theorem tick {f : Invoice} {x v : X} {a r} (hf : HasDifZ f x v a) (hr : 0 < r) :
    ∃ q, ∀ t, Price q t → t ≠ 0 →
      |f (x + t • v) - f x - t*a| ≤ |t| * r := by
  obtain ⟨w,hw⟩ := exists_mon_lt hr
  obtain ⟨q,h⟩ := hf (w+1)
  refine ⟨q,fun t ht h0 => ?_⟩
  have k := ((h t ht h0).high (lt_add_one w)).abs_lt_mon.le.trans hw.le
  rw [smul_eq_mul] at k
  have h := mul_le_mul_of_nonneg_left k (abs_nonneg t)
  rwa [← abs_mul,mul_sub,mul_inv_cancel_left₀ h0] at h

theorem advance {x v : X} {f g : Invoice} {a b c r}
    (hf : HasDifZ f x v a) (hg : HasDifZ g x v b)
    (hv : size v ≤ 1)
    (hne : f x ≠ 0)
    (ha : 0.1 ≤ |a|)
    (hb : |b| ≤ c) (hc : 0 < c) (hr : 0 < r) :
    ∃ y l, 0 < l ∧ l ≤ r ∧ size (y - x) ≤ l ∧
      |f y| ≤ |f x| - l*0.05 ∧ |g x| ≤ |g y| + l*(2*c) := by
  obtain ⟨w,h1⟩ := tick hf (show (0:K) < 0.04 by ksolve [])
  obtain ⟨u,h2⟩ := tick hg hc
  let R := min r (|f x| / |a|)
  have hR : 0 < R := lt_min hr (div_pos (abs_pos.mpr hne) (by ksolve [ha]))
  obtain ⟨q,hq⟩ := exists_mon_lt hR
  obtain ⟨k,hk⟩ := exists_gt (max (max w u) q)
  obtain ⟨⟨hw,hu⟩,hqk⟩ := (show (w < k ∧ u < k) ∧ q < k by simpa using hk)
  let l := mon k
  have hl : 0 < l := mon_pos k
  have hlt := (le_abs_self l).trans (((Price.mon k).high hqk).abs_lt_mon.trans hq).le
  have hla : l * |a| ≤ |f x| :=
    (le_div_iff₀ (by ksolve [ha])).mp (hlt.trans (min_le_right ..))
  have dla : l*0.1 ≤ l * |a| := mul_le_mul_of_nonneg_left ha hl.le
  obtain ⟨t,ht,dt⟩ : ∃ t, |t| = l ∧ |f x + t*a| ≤ |f x| - l*0.1 := by
    have i : l * |a| = |l*a| := by rw [abs_mul,abs_of_pos hl]
    rw [i] at hla dla
    have h : |f x + l*a| ≤ |f x| - l*0.1 ∨ |f x + (-l)*a| ≤ |f x| - l*0.1 := by ksolve [hla,dla]
    rcases h with h|h
    · exact ⟨_, abs_of_pos hl,h⟩
    · exact ⟨_, (abs_neg l).trans (abs_of_pos hl),h⟩
  have ch : Price k t := (Price.mon k).of_abs_le (ht.le.trans (le_abs_self _))
  have nz : t ≠ 0 := abs_pos.mp (by rwa [ht])
  have d1 := h1 t (ch.mono hw.le) nz
  have d2 := h2 t (ch.mono hu.le) nz
  rw [ht] at d1 d2
  refine ⟨x+t • v,l,hl,hlt.trans (min_le_left ..),?_,?_,?_⟩
  · rw [add_sub_cancel_left,size_smul,ht]
    exact mul_le_of_le_one_right hl.le hv
  · ksolve [d1,dt,hl]
  · have h : |t*b| ≤ l*c := by rw [abs_mul,ht]; exact mul_le_mul_of_nonneg_left hb hl.le
    ksolve [d2,h]

variable [Request] [Design] [Block] [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]
variable [ArcTheory] [ElemTheory] [IntegrationTheory] [TransferTheory]

namespace Good
variable {p : Port} (g : Good p) (b : Bool) {x : X}
include g

theorem jet_bound (hx : Cabin 0.0005 x) :
    |jet p b x| ≤ p.pow (1.9 * s 800) + p.pow (s 288) * |scene p b x 3| := by
  let U := {y | size (y-x) ≤ 0.00005}
  have stay {y} (hy : y ∈ U) : Cabin 0.0006 y := by skies g [hx,four.mp hy]
  have inside {y} (hy : y ∈ U) : Nest y := by skies g [stay hy]
  have cU : CompactZ U := cube _ (by ksolve [])
  have xU : x ∈ U := show size (x-x) ≤ _ by rw [sub_self,size_zero]; ksolve []
  let Y (y : X) := scene p b y 3
  have ly : LiftsOn Y U := by
    have e (i) : LiftsOn (shake p b i) U := (g.freshShake b i).lift.mono (fun _ => inside)
    unfold Y scene; zmove [e]
  let f (y : X) := |jet p b y| - p.pow (s 288) * |Y y| - p.pow (s 289) * size (y - x)
  have lf : LiftsOn f U := by
    have l := (g.liftJet b).mono (fun _ => inside)
    unfold f; zmove [ly,l]
    exact lifts_size.comp (LiftsOn.id.sub (.const _)) (fun _ _ => trivial)
  obtain ⟨y,hy,m⟩ := cU.exists_isMaxOn ⟨_,xU⟩ lf
  by_contra! h
  have j : p.pow (1.9*s 800) < f y := by
    refine lt_of_lt_of_le ?_ (m xU)
    dsimp [f,Y]
    rw [sub_self,size_zero]
    ksolve [h]
  dsimp [f] at j
  have near : size (y-x) ≤ 0.00002 := by skies g [j,g.coarse b (inside hy)]
  have ny : Y y ≠ 0 := by
    intro e
    have a := g.scene_matches b (stay hy)
    have k : |jet p b y| ≤ p.pow (1.9*s 800) :=
      g.optic.crossing _ a.foot (a.lat.trans e)
    change False
    skies g [j,k,size_nonneg (y-x)]
  have r := room (inside hy) mem_disc_self
  have v : size (flow p b y) ≤ 1 := by
    rw [four]
    skies g [g.flow_bounds b r] unfolding flow
  have d := (g.forward b r).comp (g.regular b r)
  obtain ⟨z,l,pos,lt,step,eta,cost⟩ := advance (f := Y) (g := jet p b)
    ((g.d_scene b r).apply 3) d v ny (g.wind b r).2.2.2 (g.optic.second _ (r.mem g b))
    (by skies g) (show (0:K) < 0.00001 by ksolve [])
  have fuel : size (z-x) ≤ l + size (y-x) := by
    rw [← sub_add_sub_cancel z y x]
    exact (size_add_le ..).trans (add_le_add step le_rfl)
  have w := m (show z ∈ U from fuel.trans (by ksolve [near,lt]))
  change False
  change f z ≤ f y at w
  dsimp [f] at w
  skies g [w,eta,cost,pos,fuel]

theorem yaw (hx : Cabin 0.0004 x)
    (low : ∀ u : X, |u 0| ≤ 2 → |u 1| ≤ 2 → u 2 = 0 → u 3 = 0 →
      |difZ (L p b) x u| ≤ p.pow (1.82 * s 800)) :
    |difZ (L p b) x eY| ≤ p.pow (1.80 * s 800) + p.pow (s 287)*|x 3| := by
  let y := replay p b x
  have hx' : Cabin 0.0006 x := by skies g [hx]
  have hy : Cabin 0.0005 y := by skies g [hx,four.mp (g.replay_move b hx')]
  have hr : Room y := by skies g [hy]
  have xy : scene p b y = x := g.scene_from b hx'
  let v := waft p b y
  have hl := (g.glintL b).atZ g hx'
  have e : (fun z => L p b (scene p b z)) =ᶠ[nhdsZ y] fun z => p.R (torch p b z) := by
    filter_upwards [g.near y] with z bz
    exact (g.scene_matches b (hy.grow g bz (by skies g))).radius.symm
  have a : difZ (L p b) x v = jet p b y := by
    have h : HolAt (L p b) (scene p b y) := by rwa [xy]
    rw [← xy]
    -- Keep y fixed.
    exact (((g.d_scene b hr).comp h).congr e).uniq
      ((g.forward b hr).comp (g.hol_R (hr.mem g b).1))
  have t := g.jet_bound b hy
  rw [xy,← a] at t
  obtain ⟨h₀,h₁,h₂,h₃⟩ := g.wind b hr
  have z := low (v - v 3 • eY) (by skies g [h₀]) (by skies g [h₁])
    (by skies g [h₂]) (by skies g)
  rw [hl.difZ_dir_sub,hl.difZ_dir_smul,smul_eq_mul] at z
  apply le_of_mul_le_mul_left _ (show (0:K) < 0.1 by ksolve [])
  refine (mul_le_mul_of_nonneg_right (show 0.1 ≤ |v 3| from h₃) (abs_nonneg _)).trans ?_
  rw [← abs_mul]
  skies g [t,z]

end Good
end

/-!
# Low derivative certification

We want a few low estimates uniformly in the port. Prove
them by Cauchy at weight one. Via a test on the underlying
real functions, carry them over even where d need not be infinitesimal.
Use `Glint` to read all derivatives and values.

One test (with parameters) is enough for all the bounds we want.
Quantify in a rectangle (parametrized as an affine image of a cube,
for convenience passing to the test parameters).
Recover the bounds globally in the angles by periodicity.

Conclude with the certificates for the chamber coordinates.
-/

section
open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed

section
variable {R : Type} [Field R]
def stretch (m : R) (x : Fin 4 → R) : Fin 4 → R :=
  vec4 (10*m*x 0) (10*x 1) (0.24 + 0.0002*x 2) (0.0002*x 3)
def shade (ang : Bool) (x : Fin 4 → R) : Fin 4 → R :=
  bif ang then vec4 (x 0) (x 1) 0 0 else x
end

variable [Zoom] [Request] [Design] [Block]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

def checkOne (raw : Raw) (n : ℕ) (ang : Bool) (e : ℝ) : Hy Prop :=
  ∀ z : V 4, ‖z‖ ≤ 1 → ∀ v : Fin n → V 4, ‖v‖ ≤ 4 →
    |iteratedFDeriv ℝ n raw (stretch AlmanacTables.multiple z)
      (fun i => shade ang (v i))| ≤ d^e

abbrev Window := Cabin 0.0001
abbrev Double := Cabin 0.0002
abbrev Triple := Cabin 0.0003

def Test (p : Port) (f : Invoice) (n : ℕ) (ang : Bool) (e : ℝ) : Prop :=
  ∀ x, Double x → ∀ v : Fin n → X, size v ≤ 4 →
    |iterZ n f x (fun i => shade ang (v i))| < p.pow e

def Mark (p : Port) (f : Invoice) (n : ℕ) (ang : Bool) (e : ℝ) : Prop :=
  ∀ x, Window x → ∀ v : Fin n → X, size v ≤ 3 →
    |iterZ n f x (fun i => shade ang (v i))| ≤ p.pow e

section
omit [Request] [Design] [Block] [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

open OfScientific in
theorem readDec {m s e} :
    Reads (ofScientific m s e : K) (ofScientific m s e) :=
  (reads_reprK _).congr (reprK_ofScientific ..)

private theorem capture
    {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R] [HasSupNorm A R]
    {x : Hy R} {r : K} {q : Hy ℝ} (hr : Reads r q)
    (hx : Ev (‖x‖ ≤ q)) :
    ∃ z : A, Reads z x ∧ size z ≤ r := by
  obtain ⟨z,hz⟩ := (hr.moderate.of_bound (.of_le (.of_forall (norm_nonneg _)) hx)).exists_norm_value (A := A)
  exact ⟨z,hz,hz.size.le hr hx⟩

theorem πtiny : 0 < K.pi ∧ K.pi ≤ 4 :=
  ⟨K.pi_pos,Reads.pi_const.le (.ofNat 4) (.of_forall Real.pi_le_four)⟩

end

variable [GenericTheory] {p : Port} (g : Good p) {x : X}

include g

omit [GenericTheory] g [Request] [Design] [Block] [Bell] [AlmanacTables]
   [Morn] [Shed] [Legacy] in
private theorem packAngle (x : K) {m} (hm : 0 < m) :
    ∃ k z, IntK k ∧ |z| ≤ 0.6 ∧ 10 * m * z = x + k * (m * (2*K.pi)) := by
  let q := m * (2*K.pi)
  have qpos : 0 < q := mul_pos hm (by ksolve [πtiny])
  obtain ⟨i,hi,h⟩ := IntK.exists_nearest (x/q)
  let y := x/q-i
  refine ⟨-i,y*(2*K.pi)/10,hi.neg,?_,?_⟩
  · have u : |y| ≤ 1/2 := h
    ksolve [πtiny,u]
  · calc
      _ = y*q := by unfold q; ring
      _ = _ := by rw [show y = _-i from rfl, sub_mul,div_mul_cancel₀ _ qpos.ne', neg_mul,sub_eq_add_neg]

theorem Good.pack (hx : Window x) :
    ∃ z h, size z < 1 ∧ Returns p h ∧ stretch p.multiple z = x + h := by
  obtain ⟨k,a,hk,ha,ea⟩ := packAngle (x 0) (lt_of_lt_of_le zero_lt_one g.mult.2)
  obtain ⟨i,b,hi,hb,eb⟩ := packAngle (x 1) zero_lt_one
  let h := vec4 (k * (p.multiple * (2*K.pi))) (2*K.pi*i) 0 0
  refine ⟨vec4 a b ((x 2-0.24)/0.0002) (x 3 / 0.0002),h,
    lt_of_le_of_lt (four.mpr ?_) (show (0.6:K)<1 by ksolve []),?_,?_⟩
  · skies g [ha,hb,hx]
  · refine ⟨⟨k,hk,Or.inl ?_⟩,⟨i,hi,rfl⟩,rfl,rfl⟩
    unfold Port.period Port.step
    rw [← mul_div_assoc, ← mul_div_assoc]; rfl
  · refine ext4 ea ?_ ?_ ?_ <;> skies g [eb] unfolding stretch

variable [TransferTheory] {f : Invoice} {raw : Raw} {n : ℕ} {a : Bool} {e : ℝ}
    {D : X → Prop} (gl : Glint p D f raw) (wide : ∀ ⦃x⦄, Triple x → D x)
include gl wide

private theorem audit {z : X} {v : Fin n → X} {y : Hy (V 4)} {w : Hy (Fin n → V 4)}
    (hz : size z ≤ 1) (hzr : Reads z y) (hv : Reads v w) (ang) :
    Double (stretch p.multiple z) ∧
    Reads (|iterZ n f (stretch p.multiple z) (fun i => shade ang (v i))|)
      (|iteratedFDeriv ℝ n (p.atWorld raw) (stretch (p.atWorld AlmanacTables.multiple) y)
        (fun i => shade ang (w i))|) := by
  have h : Double (stretch p.multiple z) := by skies g [four.mp hz] unfolding stretch
  obtain ⟨_,near,m,t⟩ := gl.draw (stretch p.multiple z) (wide (by skies g [h]))
  refine ⟨h,(m.reads_iterZ t near ?_ ?_).abs⟩
  · exact readVec (((Reads.ofNat 10).mul g.read_mult).mul (hzr 0))
      ((Reads.ofNat 10).mul (hzr 1)) (readDec.add (readDec.mul (hzr 2))) (readDec.mul (hzr 3))
  · intro i; cases ang
    exact hv i
    exact readVec (hv i 0) (hv i 1) .zero .zero

theorem Glint.certify (test : Test p f n a e) : Ev (p.atWorld (checkOne raw n a e)) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ev_forall.mpr fun v => ev_imp.mpr fun hv => ?_
  obtain ⟨x,hx,xb⟩ := capture (A := X) Reads.one hz
  obtain ⟨w,hw,wb⟩ := capture (A := Fin n → X) (Reads.ofNat 4) hv
  obtain ⟨h,k⟩ := audit g gl wide xb hx hw a
  exact (k.ev_lt (g.reads_pow _) (test _ h _ wb)).mono fun h => h.le

theorem Glint.cash (check : Ev (p.atWorld (checkOne raw n a e))) : Mark p f n a e := by
  intro x hx v hv
  obtain ⟨z,h,b,hr,eq⟩ := g.pack hx
  have eh : (fun x => f (x+h)) =ᶠ[nhdsZ x] f := by
    filter_upwards [g.near x] with y hy
    exact gl.period _ _ (wide (hx.grow g hy (by skies g))) hr
  rw [← iterZ_congr eh,iterZ_add_const,← eq]
  obtain ⟨y,hy⟩ := exists_reads z
  obtain ⟨w,hw⟩ := exists_reads v
  refine (audit g gl wide b.le hy hw a).2.le (g.reads_pow _) ?_
  exact ev_imp.mp ((ev_imp.mp (check.all y)
    ((hy.size.ev_lt Reads.one b).mono fun h => h.le)).all w)
      ((hw.size.ev_lt (Reads.ofNat 4) (hv.trans_lt (show (3:K) < 4 by ksolve []))).mono fun h => h.le)

def checkFew (raw : Raw) (e : ℝ) : Hy Prop :=
  checkOne raw 0 false e ∧ checkOne raw 1 false e ∧
  checkOne raw 2 false e ∧ checkOne raw 3 false e

def Few (p : Port) (f : Invoice) (e : ℝ) : Prop :=
  ∀ n ≤ 3, ∀ x, Window x → ∀ v, size v ≤ 3 → |iterZ n f x v| ≤ p.pow e

theorem Glint.certifyFew [ArcTheory] (early : p.dw = 1) {q : ℝ}
    (ok : e < q - 3*deep p)
    (low : ∀ x, Triple x → Price q (f x)) :
    Ev (p.atWorld (checkFew raw e)) := by
  have cert (n : ℕ) (hn : n ≤ 3) : Ev (p.atWorld (checkOne raw n false e)) := by
    apply gl.certify g wide
    intro x hx v hv
    have hp : Price 0 v := price_size.mp ((Price.ofNat 4).of_le (size_nonneg _) hv)
    have ht := (gl.disc g (wide (x := x) (by skies g [hx]))).price_iterZ_disc'
      (fun y hy => low _ (hx.grow g (g.breeze hy) (by skies g))) mem_disc_self n hp
    exact g.lt' _ ht (by interval_cases n <;> price [early,ok])
  exact (cert 0 (by decide)).and
    ((cert 1 (by decide)).and ((cert 2 (by decide)).and (cert 3 le_rfl)))

theorem Glint.cashFew (c : Ev (p.atWorld (checkFew raw e))) : Few p f e := by
  intro n hn
  refine gl.cash g wide (a := false) ?_
  interval_cases n
  exact c.left
  exact c.right.left
  exact c.right.right.left
  exact c.right.right.right

omit g gl wide
omit [Request] [Design] [Block] [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]
    [TransferTheory] in
theorem stack {v : Fin n → X} {r : K} :
    size v ≤ r ↔ 0 ≤ r ∧ ∀ i, size (v i) ≤ r := by
  simp only [size_le_iff]
  constructor
  · rintro ⟨h,g⟩; exact ⟨h,fun i => ⟨h,fun j => g ⟨i,j⟩⟩⟩
  · rintro ⟨h,g⟩; exact ⟨h,fun ⟨i,j⟩ => (g i).2 j⟩

include g gl wide

theorem Glint.certifyAngle [ArcTheory] (early : p.dw = 1) {q : ℝ}
    (ok : e < q - deep p)
    (drift : ∀ x y : X, Double x → y 2 = x 2 → y 3 = x 3 → Price q (f y - f x)) :
    Ev (p.atWorld (checkOne raw 1 true e)) := by
  apply gl.certify g wide
  intro x hx w hw
  rw [iterZ_one]
  let v := vec4 (w 0 0) (w 0 1) (0:K) 0
  have sv : size v ≤ 4 := by
    rw [four]; skies g [four.mp ((stack.mp hw).2 0)]
  have pv : Price 0 v := price_size.mp ((Price.ofNat 4).of_le (size_nonneg _) sv)
  let u (t : K) := f (x + t • v) - f x
  have hd : D x := wide (by skies g [hx])
  have hol : Hol u (ZoomCalc.disc (deep p) 0) := by
    intro y ay hy
    refine ((gl.disc g hd) ((Arc.const x).add (ay.smul (.const v))) ?_).sub (.const _)
    intro t ht
    have h : High (deep p) (y t) := by
      simpa using show High _ (y t - 0) from hy ht
    change High _ (x + _ - x)
    simpa using h.smul_price pv
  have cents (t) : Price q (u t) := drift _ _ hx (by skies g) (by skies g)
  have d : HasDifZ u 0 1 (difZ f x v) := by
    simpa using (hasDifZ_line_iff.mpr ((gl.atZ g hd).hasDifZ v)).sub (HasDifZ.const (f x))
  have h := hol.price_difZ_disc (fun _ _ => cents _) mem_disc_self Price.one
  rw [d.difZ] at h
  exact g.lt' _ h (by price [ok,early])

def Angle (p : Port) (f : Invoice) (e : ℝ) : Prop :=
  ∀ x, Window x → ∀ v, size v ≤ 3 → v 2 = 0 → v 3 = 0 → |difZ f x v| ≤ p.pow e

theorem Glint.cashAngle (check : Ev (p.atWorld (checkOne raw 1 true e))) :
    Angle p f e := by
  intro x hx v hv h₂ h₃
  have h := gl.cash g wide check x hx (fun _ => v)
    (stack.mpr ⟨by skies g,fun _ => hv⟩)
  have e : shade true v = v := ext4 rfl rfl h₂.symm h₃.symm
  rwa [iterZ_one,e] at h

end

open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed

/-! ## The first certificate -/

variable [Zoom] [Request] [Design] [Block]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]
variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [TransferTheory]

abbrev cheap := -(s 610:ℝ)
abbrev glossy := 1.82 * (s 800:ℝ)

def pairCheck (r : Raw) : Hy Prop :=
  checkFew r cheap ∧ checkOne r 1 true glossy

def baseCheck : Hy Prop :=
  ∀ b : Bool, pairCheck (LR b) ∧ pairCheck (dipAtR b)

structure Steady (p : Port) : Prop extends Good p where
  lowL (b : Bool) : Few p (L p b) cheap
  lowAt (b : Bool) : Few p (dipAt p b) cheap
  shineL (b : Bool) : Angle p (L p b) glossy
  shineAt (b : Bool) : Angle p (dipAt p b) glossy

variable {p : Port} (g : Good p)

include g

theorem Good.buyBase (early : p.dw = 1) : Ev (p.atWorld baseCheck) := by
  have ok : cheap < 0 - 3 * deep p := by price [early]
  have ok' : glossy < p.dw * (1.87 * s 800) - deep p := by price [early]
  have l (b : Bool) : Ev (p.atWorld (pairCheck (LR b))) := by
    have gl := g.glintL b
    have w : ∀ ⦃x⦄, Triple x → Cabin 0.0006 x := fun x hx => by skies g [hx]
    refine (gl.certifyFew g w early ok ?_).and (gl.certifyAngle g w early ok' ?_)
    · intro x hx; apply priced
      skies g [hx,(g.freshDip b).tiny x (w hx)] unfolding L
    · intro x y hx h₂ h₃
      apply g.price
      skies g [h₂,(g.freshDip b).drift x y (by skies g [hx]) h₂.symm h₃.symm] unfolding L
  have u (b : Bool) : Ev (p.atWorld (pairCheck (dipAtR b))) := by
    have h := g.freshAt b
    have w : ∀ ⦃x⦄, Triple x → Cabin 0.0005 x := fun x hx => by skies g [hx]
    refine (h.certifyFew g w early ok ?_).and (h.certifyAngle g w early ok' ?_)
    · intro x hx; apply priced
      skies g [h.tiny x (w hx)]
    · intro x y hx h₂ h₃
      apply g.price
      skies g [h.drift x y (by skies g [hx]) h₂.symm h₃.symm]
  exact (((l true).and (u true)).and ((l false).and (u false))).mono (fun h b => by
    cases b; exact h.2; exact h.1)

theorem Good.steady (check : Ev (p.atWorld baseCheck)) : Steady p := by
  have w : ∀ ⦃x⦄, Triple x → Cabin 0.0006 x := fun x hx => by skies g [hx]
  have u : ∀ ⦃x⦄, Triple x → Cabin 0.0005 x := fun x hx => by skies g [hx]
  exact {
    toGood := g
    lowL b := (g.glintL b).cashFew g w ((check.all b).left.left)
    lowAt b := (g.freshAt b).cashFew g u ((check.all b).right.left)
    shineL b := (g.glintL b).cashAngle g w ((check.all b).left.right)
    shineAt b := (g.freshAt b).cashAngle g u ((check.all b).right.right)
  }

omit g

/-- Equator slope inherited from the photon velocity and acceleration
estimates, after reversion to physical latitude-longitude. -/
theorem Steady.tilt (h : Steady p) (b) {x} (hx : Window x) :
    |difZ (L p b) x eY| ≤ p.pow (1.80*s 800) + p.pow (s 287)*|x 3| := by
  apply h.yaw b (by skies h.toGood [hx])
  intro u u₀ u₁ u₂ u₃
  exact h.shineL b x hx u (four.mpr (by ksolve [u₀,u₁,u₂,u₃])) u₂ u₃

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Graze
