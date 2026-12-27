module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Pantry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.CompactBV.Allowance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.IArch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Fare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Margin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dial

/-! Clearance for the pair trials. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Double.CoverM

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 BSD.Bound Log Real

variable {α : Type} {R : Realization} [R.World] {N : Model R} {b : Budget α}
variable {P : Stage N} {B : α → AxBlock ℝ Ax}
variable (L : P.Pilot b B)

open Haul

namespace Stage
section
variable (P : Stage N)

def ρ := min 0.01 (P.η/100)

lemma ρ_pos : 0 < P.ρ := by have := P.η_pos; unfold ρ; positivity
lemma ρ_cap : P.ρ ≤ 0.01 := min_le_left ..
lemma ρ_η : P.ρ ≤ P.η/100 := min_le_right ..

def seed : Seed where
  θ := P.ρ / (1+N.cost plus)
  pos := div_pos P.ρ_pos (by linarith [N.cost_nonneg plus])
  small := by
    have := N.cost_nonneg plus
    rw [div_le_iff₀ (by positivity)]
    linarith [P.ρ_cap]

lemma paid : (1+N.cost plus) * P.seed.θ = P.ρ :=
  mul_div_cancel₀ _ (by linarith [N.cost_nonneg plus])

end

namespace Pilot

def n : α → ℝ := fun i => L.tip.n i
lemma n_lin : Lin b.u L.n := L.tip.lin

def τ (i : α) : Taper where
  ε := δ (L.tip.n i)
  pos := δ_pos _
  small := (le_min_iff.mp (L.tip.small i)).1

lemma small (i) : (L.τ i).ε ≤ P.η / 1000 := (le_min_iff.mp (L.tip.small i)).2

lemma crisp : ExpLin L.n fun i => (L.τ i).ε⁻¹ := by
  refine ((Lin.refl _).const_mul (log 2)).exp.congr ?_
  intro i
  rw [mul_comm, n, exp_nat_mul, exp_log (by norm_num)]
  simp [τ,δ]

def base (t : Topping) : Ctrl L.n Seam :=
  ⟨_, t.controlled P.seed L.crisp⟩

lemma glaze (t : Topping) : Glaze (L.base t) := t.glaze _ _

def layer (t : Topping) : Cut (Ctrl b.u Seam) :=
  ⟨roast L.n_lin L.tip.lin_lo L.c.lin (L.base t), map_nonneg _ (L.glaze t).nonneg⟩

lemma edge (t) : P2.edge (L.layer t).val :=
  roast_short _ _ _ (L.glaze t)

def seam (t : Topping) : Cut (OTb b Ax) :=
  seamCut z x (L.layer t)

lemma apply_layer (t i) :
    (L.layer t).val i = zoom (L.tip.lo i) (L.c i) (t.base P.seed (L.τ i)) := rfl

lemma dry : L.seam .dry = 0 := by
  have e : (L.layer .dry).val = 0 := map_zero (roast ..)
  apply Subtype.ext
  simp [seam, seamCut, e]

lemma ij : L.seam .ij = L.seam .i + L.seam .j := by
  have e : (L.layer .ij).val = (L.layer .i).val + (L.layer .j).val :=
    map_add (roast ..) (L.base .i) (L.base .j)
  apply Subtype.ext
  simp [seam, seamCut, e]

def width (t : Topping) (i : α) : ℝ := P.T + t.width P.seed (L.τ i)

lemma width_bound (t i) : P.T ≤ L.width t i ∧ L.width t i ≤ P.T + 2 :=
  ⟨le_add_of_nonneg_right (t.nonneg ..), add_le_add_right (t.cap ..) _⟩

def Upper (g : Recipe) (t : Topping) (r : ℝ) : Prop :=
  ∀ i, P.ρ + N.cost plus * g.size P.seed ≤ L.width t i - r

def Lower (g : Recipe) (t : Topping) (r : ℝ) : Prop :=
  ∀ i, P.ρ + N.cost plus * g.size P.seed ≤ r - L.width t i

lemma zero (g t) : L.Upper g t 0 := fun i => by
  nlinarith [g.cap P.seed, P.high, P.η_pos, P.ρ_cap, N.cost_nonneg plus, (L.width_bound t i).1]

lemma long (g t) : L.Lower g t P.long.val := fun i => by
  rw [show P.long.val = 2 * P.T from rfl]
  nlinarith [g.cap P.seed, P.high, P.η_pos, P.ρ_cap, N.cost_nonneg plus, (L.width_bound t i).2]

lemma short : L.Upper .tiny .pair P.short.val := fun i => by
  rw [show P.short.val = P.T + (2 - P.η) from rfl]
  dsimp [Recipe.size, Recipe.bake, Slice.size, width]
  linarith [L.small i, (Topping.pair_wide P.seed (L.τ i)).1, P.paid, P.ρ_η, P.η_pos]

lemma mid : L.Lower .tiny .pair P.mid.val := fun i => by
  rw [show P.mid.val = P.T + (2 + P.η) from rfl]
  dsimp [Recipe.size, Recipe.bake, Slice.size, width]
  linarith [(Topping.pair_wide P.seed (L.τ i)).2, P.paid, P.seed.pos, P.ρ_η, P.η_pos]

lemma cap (i) : exp (L.tip.lo i) ≤ P.d := by
  rw [L.tip.exp_lo]
  exact (L.tip.lr i).le.trans (L.tip.rd i)

def marker (r : Cut ℝ) : Cut (OTb b Ax) := iarch x (span L.c r)

lemma marker_val (r) : (L.marker r).val = heft _ x (L.c.times r.val) := iheft_eq ..

lemma rule (t) (r : Cut ℝ) :
    ∃ s : Short.Span b.u, Lin b.u s.val ∧ FrameRule (L.seam t) (L.marker r) (iarch z s) := by
  obtain ⟨s, hs, k⟩ := (L.glaze t).guard (P.a_pos.trans P.a_lt_d).le L.cap L.c r.property
  refine ⟨⟨Ctrl.const _ s, fun _ => hs⟩, Lin.const _ _, ?_⟩
  rw [marker, iarch_eq, iarch_eq, seam, ← seamCut_rev]
  exact Short.Guides.rule ⟨x,z,ne_xz⟩ k

lemma fork :
    ∃ s : Short.Span b.u, Lin b.u s.val ∧ FrameRule (L.seam .i) (L.seam .j) (iarch z s) := by
  let w := log 1.2 - log 0.8
  have hw : 0 ≤ w := sub_nonneg.mpr (log_le_log (by norm_num) (by norm_num))
  have dia : w < log 2 := by
    rw [show w = log (1.2 / 0.8) from (log_div (by norm_num) (by norm_num)).symm]
    exact log_lt_log (by norm_num) (by norm_num)
  have k (i) := Band.contact (F := Filling.i.band P.seed) (G := Filling.j.band P.seed)
    le_rfl dia (L.τ i) (L.tip.lo i) (L.c i)
  let t := fun i => exp (L.tip.lo i) * Band.tariff w (L.τ i)
  have ht (i) : 0 ≤ t i := mul_nonneg (exp_pos _).le (Band.tariff_nonneg hw _)

  have lin : Lin L.n t :=
    ((Band.tariff_lin hw L.crisp).const_mul P.d).of_le' fun i => by
      rw [abs_of_nonneg (ht i)]
      exact mul_le_mul_of_nonneg_right (L.cap i) (Band.tariff_nonneg hw _)
  have l : Lin b.u t := lin.mono L.n_lin
  refine ⟨⟨⟨_, l.expLin⟩, ht⟩, l, ?_⟩
  rw [seam, seam, ← seamCut_rev _ _ (L.layer .i), ← seamCut_rev _ _ (L.layer .j),
    iarch_eq, archMark_eq]
  exact .costEdges ne_xz (Seam.Short.rev (L.edge .i)) (Seam.Short.rev (L.edge .j))
    (fun i => (k i).1) (fun i => (k i).2)

/-- Individual seam chip in a layer at sensor scale. -/
def chip (w : Filling) (i : α) : Cut Seam :=
  ⟨zoom (L.tip.lo i) (L.c i) ((w.band P.seed).spread (L.τ i)),
    map_nonneg _ (Band.spread_nonneg _ _)⟩

lemma thin (w : Filling) (i) :
    Leg.Thin (L.chip w i).val (L.tip.lo i) (L.tip.hi i)
      (w.lo.offset P.seed (L.c i)) (w.hi.offset P.seed (L.c i)) := by
  rw [Slice.offset_eq, Slice.offset_eq]
  refine Band.thin (w.band P.seed) _ _ _ _ ?_
  have h := (L.τ i).pos
  rw [← exp_le_exp, exp_add, exp_log (by positivity), L.tip.exp_lo, L.tip.exp_hi]
  exact L.tip.tiny i

def zMass (t) := mass (L.layer t).val

lemma zm_nonneg (t) : 0 ≤ L.zMass t := map_nonneg _ (L.layer t).property

lemma zm_lin (t) : Lin L.n (L.zMass t) := by
  obtain ⟨C,k⟩ := (L.glaze t).mass_le L.cap L.c
  refine (Lin.const _ C).of_le' fun i => ?_
  rw [abs_of_nonneg (show 0 ≤ _ from L.zm_nonneg t i)]
  exact k i

lemma pay (t) :
    ∃ c d, Allowance (L.layer t).val c d ∧ Lin L.n c ∧ d ≤ L.c.times P.ρ := by
  have compact (w : Filling) :
      CompactBV (fun i => (w.band P.seed).spread (L.τ i)) :=
    .plateau (fun _ => log_le_log (Band.pos _) (Band.la ..).le)
      (fun _ => log_le_log (Band.dpos ..) (Band.dr ..).le)
  have : CompactBV (L.base t) := by
    cases t
    · exact .zero
    · exact (compact .b).add (compact .d)
    · exact compact .i
    · exact compact .j
    · exact (compact .i).add (compact .j)
  obtain ⟨_,_,h,k,l⟩ := CompactBV.allowance (p := rev (L.base t)) this.rev P.ρ_pos
  exact roast_allowance _ _ _ L.cap (Allowance.rev_iff.mp h) l k

end Pilot
end Stage

structure Tray where
  height : Ctrl b.u ℝ
  tall i : R.b/2 ≤ height i
  brace : Lin L.n height
  budget t : ∃ c d, Allowance (L.layer t).val c d ∧
    c ≤ height - Ctrl.const _ (R.b/2) - L.zMass t ∧ d ≤ L.c.times P.ρ

lemma Tray.height_lin {L : P.Pilot b B} (T : Tray L) : Lin b.u T.height :=
  T.brace.mono L.n_lin

instance : Nonempty (Tray L) := by
  classical
  choose c d h l k using L.pay
  let loss (t : Topping) (i : α) := |c t i + L.zMass t i|
  let ht (i) := R.b/2 + ∑ t, loss t i
  have ls (s : Finset Topping) : Lin L.n (fun i => ∑ t ∈ s, loss t i) := by
    induction s using Finset.induction_on with
    | empty => simpa using Lin.const L.n 0
    | @insert t s h ih =>
      simp only [Finset.sum_insert h]
      exact ((l t).add (L.zm_lin t)).abs.add ih
  have lin : Lin L.n ht := (Lin.const ..).add (ls _)
  refine ⟨⟨⟨_, (lin.mono L.n_lin).expLin⟩, fun _ =>
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _), lin,
    fun t => ⟨_, _, h t, fun i => ?_, k t⟩⟩⟩
  change c t i ≤ ht i - R.b/2 - L.zMass t i
  dsimp only [ht]
  rw [le_sub_iff_add_le, add_sub_cancel_left]
  exact (le_abs_self _).trans
    (Finset.single_le_sum (f := fun t => loss t i) (fun _ _ => abs_nonneg _) (Finset.mem_univ t))

end BSD.P4.Double.CoverM

namespace BSD.P4.Double.CoverM

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log Real

variable {α : Type} {R : Realization} [R.World] {N : Model R} {b : Budget α}
variable {P : Stage N} {B : α → AxBlock ℝ Ax}

namespace Stage.Pilot
variable (L : P.Pilot b B)

def endpt : Bool → α → ℝ
| false => L.tip.lo
| true => L.tip.hi

lemma endpt_lin (a) : Lin b.u (L.endpt a) := by
  cases a
  · exact L.tip.lin_lo
  · exact L.tip.lin_hi

lemma endpt_cap (a i) : exp (L.endpt a i) ≤ P.d := by
  cases a
  · exact L.cap i
  · simpa [endpt] using L.tip.rd i

abbrev Xword (g : Recipe) (i : α) : Wrd Ax :=
  g.word P.seed x (L.c i)

abbrev insert (a : Bool) (i : α) : Wrd Ax :=
  Wrd.ins plus z (L.endpt a i)

abbrev word (g : Recipe) (a : Bool) (i : α) : Wrd Ax :=
  L.insert a i * L.Xword g i

lemma valid_slice (v : Slice) : N.Valid b B (fun i => v.bun P.seed x (L.c i)) :=
  .ins L.light L.allow P.positive _ (v.lin _ L.c.lin)

lemma valid_ins (a) : N.Valid b B (L.insert a) :=
  .ins L.light L.allow P.positive _ (L.endpt_lin a)

lemma validX (g) : N.Valid b B (L.Xword g) :=
  Recipe.valid _ (N.station b B) _ _ L.valid_slice g

lemma valid (g a) : N.Valid b B (L.word g a) :=
  (L.valid_ins a).mul (L.validX g)

lemma margin (g a i k j) :
    (L.word g a i).margin k j =
      if z = j then k plus * exp (L.endpt a i) else k plus * g.size P.seed * exp (L.c i) := by
  rcases axes j with rfl|rfl <;> simp [word, insert, Xword, Recipe.margin]

lemma margin_z (g a i) : (L.valid g a).margin z i ≤ R.b/2 := by
  change (L.word g a i).margin _ _ ≤ _
  rw [margin, ite_eq_left rfl]
  exact (mul_le_mul_of_nonneg_left (L.endpt_cap ..) (N.cost_nonneg plus)).trans P.fee'

lemma margin_x (g a) : (L.valid g a).margin x =
    L.c.times (N.cost plus * g.size P.seed) := by
  ext i
  change (L.word g a i).margin _ _ = _
  rw [margin, ite_eq_right ne_zx]
  rfl

end Stage.Pilot

namespace Tray
variable {L : P.Pilot b B} (T : Tray L)

def center : OTb b Ax :=
  iheft z T.height + iheft x (L.c.times P.T)

def wire (t : Topping) : OTb b Ax :=
  match t with
  | .dry => T.center
  | _ => T.center + (L.seam t).val

lemma wire_eq (t) : T.wire t = T.center + (L.seam t).val := by
  cases t
  · simp [wire, L.dry]
  all_goals rfl

lemma wire_seam (t) : (T.wire t).seam = SeamTuple.pair z x (L.layer t).val := by
  simp [wire_eq, center, Stage.Pilot.seam, iheft_eq, seamCut]

lemma wire_z (t) : (T.wire t).width z = T.height + L.zMass t := by
  simp [wire_eq, center, Stage.Pilot.seam, iheft_eq, seamCut,
    Twist.width_pair ne_zx, Stage.Pilot.zMass]

lemma wire_x (t i) : (T.wire t).width x i = L.width t i * exp (L.c i) := by
  simp [wire_eq, center, Stage.Pilot.seam, iheft_eq, seamCut, Twist.width_pair ne_zx,
    L.apply_layer, ← Haul.zoom_rev, Haul.mass_zoom, Stage.Pilot.width,
    Response.Scale.times_apply, Topping.width]
  ring

def duration : Short.Span b.u :=
  ⟨T.height + T.height, fun i =>
    let h : 0 ≤ T.height i := (half_pos R.b_pos).le.trans (T.tall i)
    show 0 ≤ T.height i + T.height i from add_nonneg h h⟩

lemma duration_lin : Lin b.u T.duration.val := T.height_lin.add T.height_lin

def tape : Cut (OTb b Ax) := iarch z T.duration

open Short.Fare

def fee (t : Topping) : Ax → Ctrl b.u ℝ :=
  surcharge z x (T.height - Ctrl.const _ (R.b/2) - L.zMass t) (L.c.times P.ρ)

lemma fits (t) : (T.wire t).seam.Fits Set.univ (T.fee t) := by
  rw [wire_seam]
  exact pair (T.budget t) ne_zx

lemma low_z (g t a) :
    (T.fee t + (L.valid g a).margin + (T.wire t).width) z ≤ T.duration.val := by
  rw [Pi.add_apply, Pi.add_apply, fee, surcharge_left, wire_z, duration]
  intro i
  simp only [Ctrl.add_apply, Ctrl.sub_apply, Ctrl.const_apply]
  linarith [L.margin_z g a i]

private lemma high_z (g t a) :
    T.fee t z ≤ (T.wire t).width z - (L.valid g a).margin z := by
  rw [le_sub_iff_add_le, fee, surcharge_left, wire_z]
  intro i
  simp only [Ctrl.add_apply, Ctrl.sub_apply, Ctrl.const_apply]
  linarith [L.margin_z g a i, show 0 ≤ L.zMass t i from L.zm_nonneg t i]

private lemma fee_x (g t a) :
    T.fee t x + (L.valid g a).margin x =
      L.c.times (P.ρ + N.cost plus * g.size P.seed) := by
  rw [fee, surcharge_right ne_zx, L.margin_x, map_add]

variable {g : Recipe} {t : Topping}

lemma low_x {r : ℝ} (h : L.Lower g t r) (a) :
    (T.fee t + (L.valid g a).margin + (T.wire t).width) x ≤ L.c.times r := by
  rw [Pi.add_apply, Pi.add_apply, fee_x, ← le_sub_iff_add_le]
  intro i
  rw [Ctrl.sub_apply, wire_x, Response.Scale.times_apply, Response.Scale.times_apply, ← sub_mul]
  exact mul_le_mul_of_nonneg_right (h i) (exp_pos _).le

private lemma high_x {r : ℝ} (h : L.Upper g t r) (a) :
    T.fee t x ≤ (T.wire t).width x - L.c.times r - (L.valid g a).margin x := by
  rw [le_sub_iff_add_le, fee_x]
  intro i
  rw [Ctrl.sub_apply, wire_x, Response.Scale.times_apply, Response.Scale.times_apply, ← sub_mul]
  exact mul_le_mul_of_nonneg_right (h i) (exp_pos _).le

lemma wide (g t a) : (T.wire t).WideWith (L.valid g a).margin := by
  apply (T.fits t).mono
  intro j _
  rcases axes j with rfl|rfl
  · exact T.high_z g t a
  · simpa using T.high_x (L.zero g t) a

lemma wide_marker {r : Cut ℝ} (h : L.Upper g t r.val) (a) :
    (T.wire t - (L.marker r).val).WideWith (L.valid g a).margin := by
  rw [L.marker_val]
  simp only [Twist.WideWith,Twist.BigOn,Twist.seam_sub,seam_heft,sub_zero,Twist.width_sub]
  apply (T.fits t).mono
  intro j _
  rcases axes j with rfl|rfl
  · simpa using T.high_z g t a
  · simpa using T.high_x h a

end Tray
end BSD.P4.Double.CoverM

end OAI.NumberTheory.BirchSwinnertonDyer
