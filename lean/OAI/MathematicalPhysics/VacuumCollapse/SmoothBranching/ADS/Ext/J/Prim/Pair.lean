module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Prim.Audition
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# The balanced pair

ADS jbelt. Pair primitives and completion of the primitive theory.

* Compute the Ward moment. Here we need the projection identity
  of `Rejet` not just for density but for the rolled boundary current.
  We get the physical symplectic-current coefficient; via the
  slope identity in the profile theory, this reads a frequency
  derivative.
* Likewise the source measures a quadratic action insertion.
  We do this both plainly and differentiated, for the extra order
  with one velocity input. Algebra for the latter includes identifying
  the equation for a marked leaf (with infinitesimal phase).
* Compute prices and slopes by actual frequency variation. This
  includes commutation for jets of fields with a possibly fast phase,
  and identifying those marked coefficients by solver uniqueness.

See `Duet` in the `Score` namespace throughout. Use `true` for
the positive leaf.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Prim

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section

open ZoomCalc Pod Det Det.Code Soft
open scoped ZoomCalc.Tablet FastAdd

/-! ## Boundary coefficient

Algebra for the Ward current of a pair. -/

variable [Zoom]
variable {σ : Type} [Finite σ]

/-- Boundary expression on a sheet (two variation inputs). -/
def boundary (a : Sheet (Series σ KC)) :=
  EE.boundary a.vol a.up a.dg

/-- Constant-jet variation. -/
def vary (a : Sheet (Series σ KC)) (u : MF) (X : K4) :=
  boundary a ((u X).map Series.C) (fun j => (EE.Spot.dm u X j).map Series.C)

section

open Invoice (tip)

attribute [local irreducible] Series.invM Series.volM

variable {G : Rest} {u : Series σ MF}

/-- The cross coefficient with constant variation is the
first-variation current. Use the same tip map (first-order dual
number in a series variable) as in `Invoice.density_basis`. -/
theorem vary_basis [ProfileTheory] (h : G.Valid) (e : u 0 = G.gc)
    (v : MF) (X) (j) (i : σ) :
    vary (page G u X) v X j (MI.basis i) = G.bcur (u (MI.basis i)) v X j := by
  set a := page G u X
  set w := u (MI.basis i)
  have good : a.Good := page_good h e X
  have hg : EE.IsMetric (G.gc X) := ⟨(h.sym X).map _, (det_ne h X).isUnit⟩
  have frame : a.g.map (tip i) = EE.duoM (G.gc X) (w X) := by
    rw [← e]; rfl
  have slope k : (a.dg k).map (tip i) = EE.duoM (EE.Spot.dm G.gc X k) (EE.Spot.dm w X k) := by
    rw [← e]; rfl
  have up : a.up.map (tip i) = EE.duoM (G.gc X)⁻¹ (EE.linInv (G.gc X)⁻¹ (w X)) := by
    rw [← EE.inv_duoM hg.isUnit_det, ← frame]
    symm
    apply Matrix.inv_eq_right_inv
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
        Sheet.up, Series.mul_invM good, map_one]
  have c (z : KC) : tip i (Series.C z) = EE.duo z 0 := by
    rw [Invoice.tip_apply, Series.C_zero, Series.C_ne _ (MI.basis_ne_zero i)]
  have vol : tip i a.vol = EE.duo (G.mu X) (EE.linVol (G.mu X) (G.gc X)⁻¹ (w X)) := by
    have b : a.base = Series.C (G.mu X) := rfl
    have d : a.di = Series.C (G.gc X).det⁻¹ := rfl
    have vz : a.vol 0 = G.mu X := by rw [Sheet.vol, Series.volM_zero, b, Series.C_zero]
    have t : tip i a.vol = EE.duo (G.mu X) (a.vol (MI.basis i)) := by
      rw [Invoice.tip_apply, vz]
    rw [t]
    refine congrArg _ (EE.eq_linVol_of_duo_sq hg (h.field.mu_ne_zero X).isUnit
      (c := G.mu X * G.mu X * (G.gc X).det⁻¹) ?_)
    rw [← t, sq, ← map_mul, Sheet.vol, Series.volM_sq good EE.half_add_half, map_mul,
        RingHom.map_det, RingHom.mapMatrix_apply, frame, b, d, ← map_mul, ← map_mul, c]
  have C (r : Matrix (Fin 4) (Fin 4) KC) :
      (r.map Series.C).map (tip i) = EE.duoM r 0 :=
    Matrix.ext fun _ _ => c _
  have eq := EE.map_boundary (tip i) a.vol a.up a.dg ((v X).map Series.C)
    (fun k => (EE.Spot.dm v X k).map Series.C) j
  rw [← boundary, ← vary] at eq
  simp only [up, slope, vol, C] at eq
  rw [h.field.bcur_eq]
  rw [Invoice.tip_apply] at eq
  exact congrArg (fun z => z.snd) eq

end

omit [Zoom] in
private theorem blend {R : Type} [CommRing R] [Algebra ℚ R]
    (μ : R) (p : Matrix (Fin 4) (Fin 4) R)
    (q) (l r : R) (a b c d) (i : Fin 4) :
    EE.boundary μ p q (l • a + r • c) (l • b + r • d) i =
      l * EE.boundary μ p q a b i + r * EE.boundary μ p q c d i := by
  have h := EE.boundary_linear μ p q
  rw [h.add, h.smul, h.smul]
  rfl

open Series in
theorem vary_add (a : Sheet (Series σ KC)) (v : MJ (Series σ KC)) (I : MI σ)
    (X : K4) (l r : Series σ KC) (u w : MF)
    (g : ∀ i j, Agree {J | J ≤ I} (v.g i j)
        (l * C (u X i j) + r * C (w X i j)))
    (d : ∀ k i j, Agree {J | J ≤ I} (v.dg k i j)
        (l * C (EE.Spot.dm u X k i j) + r * C (EE.Spot.dm w X k i j))) (j) :
    a.current v j I = (l * vary a u X j + r * vary a w X j) I := by
  let R : EE.Rel (Series σ KC) (Series σ KC) :=
    { r := fun _ => Agree {J | J ≤ I}
      mono := fun h _ => h
      add := Agree.add
      neg := Agree.neg
      mul := Agree.mul (MI.down_le I)
      zero := .refl _
      one := .refl _
      half := .refl _ }
  rw [Sheet.current_eq]
  refine Eq.trans (b := EE.boundary a.vol a.up a.dg
    (l • (u X).map C + r • (w X).map C)
    (l • (fun k => (EE.Spot.dm u X k).map C) + r • (fun k => (EE.Spot.dm w X k).map C)) j I) ?_ ?_
  · apply R.boundary (p := 0)
    · exact .refl _
    · exact fun _ _ => .refl _
    · exact fun _ _ _ => .refl _
    · exact g
    · exact d
    · exact le_refl I
  rw [vary, vary, boundary, blend]

end

section
namespace Score

open ZoomCalc Pod Det Det.Code Soft
open scoped ZoomCalc.Tablet FastAdd

/-! ## Two-leaf scores -/

theorem split_war (j : Bool) : war = leg j + leg (!j) := by
  funext k
  cases j <;> rcases k with _|(_|_) <;> simp [war, leg, MI.basis]

theorem co_leg (j : Bool) : war - MI.basis (some j) = leg (!j) := by
  rw [split_war j, add_tsub_cancel_left]

theorem cases_war {I : Code Bool} (h : I ≤ war) :
    I = 0 ∨ I = leg true ∨ I = leg false ∨ I = war := by
  have t (j) : I (some j) = 0 ∨ I (some j) = 1 :=
    have : I (some j) ≤ 1 := h _
    by omega
  have m : I none = 0 := Nat.eq_zero_of_le_zero (h _)
  rcases t true with p|p <;> rcases t false with q|q
  · left; funext j; rcases j with _|(_|_) <;> assumption
  · right; right; left; funext j; rcases j with _|(_|_) <;> simp [p,q,m,leg,MI.basis]
  · right; left; funext j; rcases j with _|(_|_) <;> simp [p,q,m,leg,MI.basis]
  · right; right; right; funext j; rcases j with _|(_|_) <;> assumption

theorem letters : MI.letters Bool = {true, false} :=
  Finset.ext (fun j => by cases j <;> simp)

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book}

structure Duet (S : Score s b Bool) (i : b.Wave) : Prop where
  pos : S.atom true = (1, i)
  neg : S.atom false = (-1, i)

theorem duet [BookTheory] {π : Prism s b} (h : π.Valid) (i : b.Wave)
    {v} (l : Lifts v) :
    ∃ S : Score s b Bool, S.Duet i ∧ S.prism = π ∧ S.v = v := by
  obtain ⟨S,P,_,a,w⟩ := (concert_duo h i).score (fun j : Bool => (if j then 1 else -1, i))
    (by simp [letters, Ink.duo, Multiset.insert_eq_cons]) l
  exact ⟨S, ⟨by rw [a]; rfl, by rw [a]; rfl⟩, P, w⟩

namespace Duet

variable {S : Score s b Bool} {i} (h : S.Duet i)
include h

theorem ink : S.ink war = Ink.duo i := by
  simp [ink_war, letters, h.pos, h.neg, Ink.duo, Multiset.insert_eq_cons]

theorem word : (S.ink war).word = 0 := by simp [h.ink]

theorem side : S.side = b.side i := by rw [← S.same true, h.pos]

theorem cue_zero : S.cue = 0 :=
  S.music.valid.book.cue_of_word_zero S.music.valid.stage h.word

theorem dc : S.cue.1 = 0 := h.cue_zero ▸ rfl

theorem ear : S.listenAt = 0 := S.listenAt_zero.mpr h.dc

theorem note_pos : S.note true = S.prism.note i := by
  rw [Score.note, h.pos, Prism.played_pos]

theorem opp : S.note false = (S.note true).opp := by
  rw [h.note_pos, Score.note, h.neg, Prism.played_neg]

theorem leaf (u : ℤˣ) : (u,i) ∈ Set.range S.atom :=
  S.mem_war.mp (by rw [h.ink]; simp)

theorem pace : S.speed (leg true) = S.v i := by
  simp [speed, Drive.velocity, h.pos, Word.single_dot, h.side, sandbox]

theorem pace_neg : S.speed (leg false) = -S.v i := by
  simp [speed, Drive.velocity, h.neg, Word.single_dot, h.side, sandbox]

theorem square : S.Square bout := .inr (by
  simp [speed, Drive.velocity, bout, h.word])

/-! ## The current -/

def weight (j : Bool) (z : KC) : Keys Bool :=
  Series.C z * Series.X (some j)

open Series in
theorem variation (l : b.Wave → K) (f : Keys Bool) :
    let z := KC.I * l i
    Agree {J | J ≤ war} (S.tilt l f)
      (weight true z * C (f (leg true)) + weight false (-z) * C (f (leg false))) := by
  intro z I hi
  change rollBy b l (S.ink I) * f I = _
  simp only [weight, Series.add_apply, mul_assoc, C_mul_apply, X_mul_apply]
  rcases cases_war hi with rfl|rfl|rfl|rfl
  · simp [rollBy]
  · simp [leg, rollBy, h.pos, Word.single_dot, z]
    simp [MI.basis]
  · simp [leg, rollBy, h.neg, Word.single_dot, z]
    simp [MI.basis]
  · simp only [rollBy, h.word, Word.zero_dot]
    rw [co_leg, co_leg,
        C_ne _ (MI.basis_ne_zero _), C_ne _ (MI.basis_ne_zero _)]
    simp

omit h [Request] [Design] [Forecast] in
theorem weight_war (j : Bool) (z : KC) (f : Keys Bool) :
    (weight j z * f) war = z * f (leg (!j)) := by
  rw [weight, mul_assoc, Series.C_mul_apply, Series.X_mul_apply, co_leg,
      ite_eq_left (by exact Nat.zero_lt_one)]

end Duet

variable {S : Score s b Bool} {i}

def current (S : Score s b Bool) (l) :=
  S.tape.theta l S.side (S.degree war) (S.ink war) 0

namespace Duet
variable (h : S.Duet i)
include h

variable [ProfileTheory] [ColdTheory] [ElemTheory] [CargoTheory]
  [RecipeTheory] [GenericTheory] [Cal.Laws K KC]

attribute [local irreducible] vary Rest.bcur

theorem current_value {l} (hl : Rot s b l) :
    S.current l =
      (KC.I * l i) • S.pen.cur (S.play (leg false)) (S.play (leg true)) := by
  funext X j
  have e := S.theta hl le_rfl X j
  dsimp only at e
  have z : S.phase war X = 1 := by simp [phase, Prism.roll, h.word]
  rw [z, one_mul, vary_add _ _ _ X (weight true (KC.I * l i)) (weight false (-(KC.I * l i)))
        (S.play (leg true)) (S.play (leg false)) (fun _ _ => h.variation _ _)
        (fun _ _ _ => h.variation _ _),
      Series.add_apply, weight_war, weight_war] at e
  rw [vary_basis S.pen_valid S.head_play, vary_basis S.pen_valid S.head_play] at e
  rw [current, e]
  simp [Rest.cur, leg, mul_add, sub_eq_add_neg]

end Duet

omit [Request] [Design] [Forecast] in
private theorem bcur_zero [ProfileTheory] {G : Rest} (h : G.Valid) {v : MF} {X}
    (z : jet4 v X = 0) (u) :
    G.bcur u v X = 0 := by
  have m : EE.duoM (v X) 0 = 0 := by
    have e : v X = 0 := Matrix.ext fun i j => congrFun z (.v i j)
    rw [e]; rfl
  have d : (fun a => EE.duoM (EE.Spot.dm v X a) 0) = 0 := by
    funext a
    have e : EE.Spot.dm v X a = 0 := Matrix.ext fun i j => congrFun z (.d a i j)
    rw [e]; rfl
  funext j
  rw [h.field.bcur_eq]
  dsimp only
  rw [m, d, (EE.boundary_linear ..).zero]
  rfl

theorem outside (S : Score s b Bool) [ProfileTheory] [PlaneTheory] [BookTheory]
    [ColdTheory] [PrismTheory] (j : Bool) {X} (hx : X ∉ S.roost) :
    jet4 (S.play (leg j)) X = 0 := by
  rw [S.play_eq (.inl (leg_le_war j))]
  by_contra n
  exact hx (S.jet_roost (S.ticket (S.live_leg j) (S.loud_leg j) j)
    (S.hard (S.unmarked (leg_le_war j)) (S.loud_leg j)) n)

theorem moment (s : Stage) (c : KC) (v) :
    Drive.moment s 0 (c • v) =
      c * pave (fun X => ∑ j, ((Cal.D j s.frame.t X : K) : KC) * v X j) := by
  rw [Drive.moment, ← pave_const_mul]
  congr 1
  funext X
  simp [pulse, s.sound_zero, KC.smul_def, Fin.sum_univ_four, dt_eq, dt]
  ring

namespace Duet
variable (h : S.Duet i)
include h

variable [ProfileTheory] [ColdTheory] [ElemTheory] [CargoTheory]
  [RecipeTheory] [GenericTheory] [Cal.Laws K KC]
  [PlaneTheory] [BookTheory] [PrismTheory]

theorem wing_current {l} (hl : Rot s b l) (X) :
    wing s S.side (X 2) • S.current l X = S.current l X := by
  by_cases hx : X ∈ S.roost
  · have e : wing s S.side (X 2) = 1 := hx.2.2
    rw [e, one_smul]
  rw [h.current_value hl, Rest.cur, Pi.smul_apply, Pi.sub_apply,
      bcur_zero S.pen_valid (S.outside true hx), bcur_zero S.pen_valid (S.outside false hx),
      sub_zero, smul_zero, smul_zero]

theorem single {l} (hl : Rot s b l) :
    S.tape.ww (S.degree war) (S.ink war) 0 l = Drive.moment s 0 (S.current l) := by
  change Drive.ww s (S.tape.theta l) _ _ _ = _
  rw [Drive.ww, S.end_war.tone, ite_eq_left ⟨S.music.clear, h.dc⟩, h.cue_zero]
  rw [Finset.sum_eq_single_of_mem S.side (Finset.mem_univ _)]
  · exact congrArg _ (funext (h.wing_current hl))
  intro e _ ne
  have z : S.tape.theta l e (S.degree war) (S.ink war) 0 = 0 := by
    by_contra n
    apply ne
    exact S.end_war.private_side
      ((((S.barrel S.end_war.ok).theta l e hl).stock _ _ n).side (Degree.dry_empty _))
  simp [z, Drive.moment, pave_zero]

variable [ModeTheory]

attribute [local irreducible] Keyboard.X Rest.L

theorem slope {l} (hl : Rot s b l) :
    S.tape.ww (S.degree war) (S.ink war) 0 l =
      ((l i * S.keys.d' (S.note true) : K) : KC) := by
  have t := S.pen_valid.field
  have f := S.playing true
  have p := f.clean.profile
  have sym := f.clean.light.sym
  have e : S.current l = (l i : KC) •
      S.pen.cur (bar (S.keys.X (S.note true))) (KC.I • S.keys.X (S.note true)) := by
    rw [h.current_value hl, (S.leg_exact false).1, h.opp, f.X_opp, (S.leg_exact true).1,
        Rest.cur, Rest.cur, t.bcur_smul_left p.reg, t.bcur_smul_right p.reg,
        ← smul_sub, smul_smul, mul_comm]
  rw [h.single hl, e, moment, t.cur_strike p p sym sym, KC.ofK_mul]
  exact congrArg (_ * ·) f.speed

theorem ww (std : S.Standard) {l} (hl : Rot s b l) :
    (S.prism.brew (sandbox b)).ww (waves b (Ink.duo i)) (Ink.duo i) 0 l =
      ((l i * S.keys.d' (S.prism.note i) : K) : KC) := by
  rw [← std, ← h.ink, ← S.degree_bare le_rfl, ← h.note_pos]
  exact h.slope hl

end Duet

end Score
end

section
namespace Score

open ZoomCalc Pod Det Det.Code Soft
open scoped ZoomCalc.Tablet FastAdd

/-! ## Sources, including speed -/

abbrev tick (j : Bool) := leg j + mark

theorem finish (j : Bool) : bout = tick j + leg (!j) := by
  rw [bout, split_war j, tick, add_right_comm]

theorem tick_miss (j : Bool) : tick j (some (!j)) = 0 := by
  cases j <;> simp [tick, leg, mark, MI.basis]

theorem tick_mark (j : Bool) : tick j none = 1 := by
  simp [tick, leg, mark, MI.basis]

theorem tick_ne (j : Bool) : tick j ≠ 0 := by simp [tick, leg]

theorem tick_size (j : Bool) : (tick j).size = 2 := by simp [tick, leg, mark]

theorem tick_le (j : Bool) : tick j ≤ bout := finish j ▸ le_self_add

variable [Zoom]

section

open Classical in
private def skip (g : Duel Bool) (j : Bool) : Duel Bool :=
  ⟨fun I => if tick j ≤ I then 0 else g I⟩

private theorem skip_high (g : Duel Bool) (j : Bool) {I} (l : tick j ≤ I) :
    (skip g j).coeff I = 0 := ite_eq_left l

private theorem skip_low (g : Duel Bool) (j : Bool) {I} (l : ¬ tick j ≤ I) :
    (skip g j).coeff I = g I := ite_eq_right l

attribute [local irreducible] Rest.L Rest.D2 Rest.scrap

variable [Cal.ZoomTheory] {G : Rest}

private theorem skipped (h : G.Valid) {g : Duel Bool} (head : g 0 = G.gc) (j : Bool)
    (r : Reg (g (tick j))) (top : Reg (g bout)) :
    G.hit g bout =
      G.L (g bout) + G.D2 (g (leg (!j))) (g (tick j)) + G.hit (skip g j) bout := by
  have e := h.hit_sub_mark head (tick_ne j) (tick_miss j)
    (fun _ _ l => (skip_low g j l).symm) r
    (by rw [skip_high _ _ le_rfl]; exact Reg.const _)
    (finish j ▸ top)
    (by rw [skip_high _ _ le_self_add]; exact Reg.const _)
  rw [← show bout = tick j + MI.basis (some (!j)) from finish j,
      skip_high _ _ (tick_le j), skip_high _ _ le_rfl, sub_zero, sub_zero] at e
  exact sub_eq_iff_eq_add.mp e

private theorem hit_bout [ProfileTheory] (h : G.Valid) {g : Duel Bool}
    (head : g 0 = G.gc) (zero : g mark = 0)
    (r : ∀ j, Reg (g (tick j))) (top : Reg (g bout)) :
    G.hit g bout =
      G.L (g bout) + (G.D2 (g (leg false)) (g (tick true)) +
        G.D2 (g (leg true)) (g (tick false))) := by
  have t0 : ¬ tick true ≤ 0 := fun l => tick_ne true (le_antisymm l zero_le)
  have t1 : ¬ tick true ≤ tick false := by
    intro l
    simpa [tick, leg, mark, MI.basis] using l (some true)
  have tl (j) : ¬ tick true ≤ leg j := by
    intro l
    simpa [tick_mark, leg, MI.basis] using l none
  have z : G.hit (skip (skip g true) false) bout = 0 := by
    apply hit_vanish (a := none) _ _ (by simp [bout, war, mark])
    intro J l p
    by_cases f : tick false ≤ J
    · exact skip_high _ _ f
    rw [skip_low _ _ f]
    by_cases t : tick true ≤ J
    · exact skip_high _ _ t
    rw [skip_low _ _ t]
    rcases cases_bout l with b|⟨K,k,rfl⟩
    · exact absurd p (not_lt.mpr (b none))
    rcases cases_war k with rfl|rfl|rfl|rfl
    · rwa [zero_add]
    · exact (t le_rfl).elim
    · exact (f le_rfl).elim
    · exact (t (tick_le true)).elim
  rw [skipped h head true (r _) top,
      skipped h ((skip_low _ _ t0).trans head) false
        (by rw [skip_low _ _ t1]; exact r _)
        (by rw [skip_high _ _ (tick_le true)]; exact Reg.const _),
      z, add_zero, skip_high _ _ (tick_le true), h.field.L_zero, zero_add,
      skip_low _ _ t1, skip_low _ _ (tl _), add_assoc]
  rfl

end

variable [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} (S : Score s b Bool)

theorem end_bout : S.End bout :=
  ⟨⟨le_rfl, by rw [finish true, MI.size_add, tick_size, leg, MI.size_basis]
               eprice []⟩, by simp [bout]⟩

theorem tick_ok (j) : tick j ∈ S.range :=
  S.down.mem S.end_bout.ok (tick_le _)

theorem tick_loud (j) : S.Loud (tick j) := by
  simpa [Loud, tick] using S.loud_leg j

theorem tick_label (j) : S.label (tick j) = S.label (leg j) := by
  simp [label, tick]

theorem tick_pin (j) : S.pin (tick j) = S.pin (leg j) := by
  simp [pin, tick, dress]

theorem voice_reg [ElemTheory] [ColdTheory] {I} (ok : I ∈ S.range) (nz : I ≠ 0) :
    Reg (S.voice I) :=
  (S.phase_reg I).smul (S.tine ok nz).reg

theorem tick_reg [ElemTheory] [ColdTheory] (j) : Reg (S.play (tick j)) :=
  (funext (S.play_marked (leg j))).symm ▸
    (S.voice_reg (S.tick_ok _) (tick_ne _)).add ((S.shear_reg _).smul
      (S.voice_reg (S.unmarked (leg_le_war j)) (S.live_leg j).1))

attribute [local irreducible] Rest.L Rest.D2 Rest.scrap couple Keyboard.X

theorem tick_hit [ColdTheory] [ProfileTheory] (j) :
    S.sounder (tick j) = S.pen.L (S.play (tick j)) := by
  rw [sounder, tick, leg, mark, S.pen_valid.hit_pair S.head_play (by simp),
      S.pen_valid.field.D2_comm, S.play_mark, S.pen_valid.field.D2_zero, add_zero]

theorem tick_solution [ColdTheory] (j) :
    S.pen.Clean (S.label (leg j)) (S.pin (leg j)) (S.source (tick j)) 0
      (S.voice (tick j)) (S.residual (tick j)) := by
  have h := S.solution (S.tick_ok j) (S.tick_loud j)
  rwa [S.tick_label, S.tick_pin, S.goal_zero (by rw [tick_size]; decide)] at h

omit [Request] [Design] [Forecast] in
private theorem keepOff_at {f g : MF} {X} (e : f X = g X) :
    keepOff 1 f X = keepOff 1 g X := by simp [keepOff, e]

variable [ProfileTheory] [ColdTheory] [ElemTheory] [CargoTheory]
  [RecipeTheory] [GenericTheory] [Cal.Laws K KC]

/-- Pinned equation for a marked leaf. -/
theorem tick_equation (j) (X) :
    keepOff 1 (S.pen.L (S.play (tick j))) X =
      (S.residual (tick j) + S.shear (leg j) X * S.residual (leg j)) • S.pin (leg j) X := by
  have l := leg_le_war j
  have nz := (S.live_leg j).1
  have hit : S.pen.L (S.play (tick j)) X = ((S.pen.L (S.voice (tick j)) + S.source (tick j)) +
      S.shear (leg j) X • (S.pen.L (S.voice (leg j)) + S.source (leg j))) X := by
    rw [← S.tick_hit, S.hit_marked (S.tick_ok j) l nz,
        S.hit (S.unmarked l) nz (.inl l), S.play_eq (.inl l)]
    rfl
  rw [keepOff_at hit, keepOff_add, keepOff_smul, (S.tick_solution j).eqn,
      (S.solution (S.unmarked l) (S.loud_leg j)).eqn, smul_smul, ← add_smul]
  rfl

theorem pair_source :
    S.source war = S.pen.D2 (S.play (leg true)) (S.play (leg false)) := by
  apply add_left_cancel
  rw [← S.hit S.end_war.ok S.war_ne (.inl le_rfl), split_war true]
  exact S.pen_valid.hit_pair S.head_play (by decide)

theorem pair_source_speed [Cal.ZoomTheory] {i} (h : S.Duet i) :
    S.source bout =
      S.pen.D2 (S.play (leg false)) (S.play (tick true)) +
      S.pen.D2 (S.play (leg true)) (S.play (tick false)) := by
  apply add_left_cancel
  rw [← S.hit S.end_bout.ok S.end_bout.pos h.square]
  exact hit_bout S.pen_valid S.head_play S.play_mark S.tick_reg
    (by rw [S.play_eq h.square]; exact S.voice_reg S.end_bout.ok S.end_bout.pos)

end Score
end

section
namespace Score

open ZoomCalc Pod Det Det.Code Soft
open scoped ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} {S : Score s b Bool} {i}

/-! ## Measurements -/

namespace Duet
variable (h : S.Duet i)
include h

attribute [local irreducible] Rest.D2 Keyboard.a Keyboard.direct couple

theorem measure [ModeTheory] [Test] [ColdTheory] [ProfileTheory] [Edge] [PrismTheory]
    [BarkTheory] [GenericTheory] [RoundKit] {T z v}
    (t : S.End T) (pay : ∀ j, S.payment T (S.atom j) = z)
    (hs : ∀ X : K4, S.sign * X 2 < 0 → S.source T X = 0)
    (hv : TestIn s 0 v) :
    S.tested T v =
      couple (test s S.prism.G 0 v) (S.source T) +
      2 * S.keys.a (test s S.prism.G 0 v) (s.frame.reed (S.note true)) * z := by
  have a := (S.rules.at_reed S.music.valid.pilot hv i).opp
  rw [t.exact_measure (h.ear ▸ hv) (t.target hs) (fun n => (n h.dc).elim) pay,
      response, probe, h.ear, letters, Finset.sum_insert (by simp), Finset.sum_singleton,
      h.opp, h.note_pos, Frame.reed_opp, S.music.valid.reed_note, a, two_mul]

theorem paid_bout [GenericTheory] [BookTheory] (j) :
    S.payment bout (S.atom j) = S.residual (tick (!j)) := by
  rw [payment, S.pay S.end_bout.ink (by simpa using finish (!j)), ite_eq_left (by exact h.dc)]

omit h in
theorem d2_support [ProfileTheory] [PlaneTheory] [BookTheory] [ColdTheory] [PrismTheory]
    (j) (v) (X : K4) (hx : S.sign * X 2 < 0) :
    S.pen.D2 (S.play (leg j)) v X = 0 := by
  refine Matrix.ext fun _ _ => ?_
  simp [Rest.expand_D2, S.outside j (fun r => hx.not_gt r.2.1)]

variable [ProfileTheory] [ColdTheory] [ElemTheory] [CargoTheory]
  [RecipeTheory] [GenericTheory] [Cal.Laws K KC]
  [BookTheory] [ModeTheory]

theorem paid (j) :
    S.payment war (S.atom j) = (S.keys.d (S.note true) : KC) := by
  rw [payment, S.pay S.end_war.ink (by simpa using split_war (!j)), ite_eq_left (by exact h.dc),
      (S.leg_exact _).2]
  cases j
  · rfl
  · rw [Bool.not_true, h.opp, (S.playing true).d_opp]

theorem payment (std : S.Standard) (u) :
    S.prism.payment (Ink.duo i) (u, i) = (S.keys.d (S.prism.note i) : KC) := by
  obtain ⟨j, e⟩ := h.leaf u
  rw [← h.ink, ← std.payment, ← e, h.paid, h.note_pos]

variable [PlaneTheory] [Test] [Edge] [PrismTheory] [BarkTheory] [RoundKit]

theorem tested (std : S.Standard) {v} (hv : TestIn s 0 v) :
    S.prism.tested (Ink.duo i) v =
      S.keys.dVar (test s S.prism.G 0 v) (S.prism.note i) := by
  rw [← h.ink, ← std.tested, h.measure S.end_war h.paid _ hv,
      S.pair_source, (S.leg_exact true).1, (S.leg_exact false).1,
      h.opp, (S.playing true).X_opp]
  · rw [h.note_pos, Keyboard.dVar, Keyboard.direct, Rest.trio]
    rfl
  · rw [S.pair_source]; exact d2_support _ _

variable [Cal.ZoomTheory]

theorem measured_bout {z}
    (d : ∀ j, S.residual (tick j) = z)
    {v} (hv : TestIn s 0 v) :
    S.tested bout v =
      couple (test s S.prism.G 0 v) (S.source bout) +
      2 * S.keys.a (test s S.prism.G 0 v) (s.frame.reed (S.note true)) * z := by
  refine h.measure S.end_bout (fun j => by rw [h.paid_bout, d]) (fun X hx => ?_) hv
  rw [S.pair_source_speed h, Pi.add_apply, d2_support _ _ X hx, d2_support _ _ X hx, zero_add]

end Duet
end Score
end

section
namespace Score

open ZoomCalc Pod Det Det.Code Soft
open scoped ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book}
variable (S : Score s b Bool) (j : Bool)

/-! ## Frequency slide -/

abbrev radius (s : Stage) := s.ny (s.v 230.4501)

def arc (s : Stage) := ZoomCalc.disc (radius s) (0 : K)

def dir : K := if j then 1 else -1

def slide (δ) := S.keys.slide (dir j * δ) (S.note j)

def slip (δ : K) : MF := S.keys.X (S.slide j δ)

def baseWave (δ) := s.frame.modulate (-(dir j * δ)) (S.slip j δ)

def key (δ : K) : KC := S.keys.d (S.slide j δ)

variable {δ : K}

omit [Request] [Design] [Forecast] in
theorem direction : Price 0 (dir j) := by
  cases j
  · exact Price.one.neg
  · exact Price.one

theorem move (d : δ ∈ arc s) : Price (radius s) (dir j * δ) := by
  rw [arc, mem_disc, sub_zero] at d
  simpa using (direction j).mul d.price

theorem small (d : δ ∈ arc s) : dir j * δ ∈ disc s.slideR (0 : K) := by
  rw [mem_disc, sub_zero]
  exact (move j d).high (by eprice [s.weight_pos])

theorem tau : S.keys.τ ≠ 0 :=
  S.music.valid.stage.frame.drift.τ_pos.ne'

theorem plus (δ) : S.slide true δ = S.keys.slide δ (S.note true) := by
  simp [slide, dir]

theorem Duet.slide_opp {S} {i} (h : Duet (s := s) (b := b) S i) (δ) :
    S.slide false δ = (S.slide true δ).opp := by
  rw [S.plus, slide, h.opp, ← Frame.slide_opp]
  simp [dir]

theorem start : S.slide j 0 = S.note j := by rw [slide, mul_zero, Frame.slide_zero]

theorem slip_zero : S.slip j 0 = S.keys.X (S.note j) := by rw [slip, start]

theorem base_zero : S.baseWave j 0 = S.slip j 0 := by
  rw [baseWave, mul_zero, neg_zero, Frame.zero_modulate]

variable [BookTheory] [ModeTheory]

theorem on_slide (d : δ ∈ arc s) : s.Tuned (S.slide j δ) := by
  have k := (S.board.calibration (S.playing j).reed).play_iff
  rw [slide, S.keys.slide_eq_play _ S.tau, k, add_sub_right_comm]
  exact ((k _).mp (by rw [S.keys.play_reed]; exact S.tuned _)).add
    ((S.music.valid.stage.frame.drift.τ_price.mul (move j d)).mono (by eprice [s.weight_pos]))

theorem sliding (d : δ ∈ arc s) : Mode.Playing s S.keys (S.slide j δ) :=
  S.board.playing (S.on_slide j d)

theorem hol_baseWave (X) : Hol (fun δ => S.baseWave j δ X) (arc s) :=
  ((S.playing j).hol_X X).comp ((Hol.const (dir j)).mul Hol.id) (fun _ => small j)

attribute [local irreducible] Keyboard.d

theorem Duet.same_key {S} {i} (h : Duet (s := s) (b := b) S i) (d : δ ∈ arc s) :
    S.key false δ = S.key true δ := by
  rw [key, h.slide_opp, (S.sliding true d).d_opp]
  rfl

theorem hol_key : Hol (S.key j) (arc s) :=
  ((S.playing j).hol_d.comp ((Hol.const (dir j)).mul Hol.id) (fun _ => small j)).linear
    (Algebra.linearMap K KC)

variable [ArcTheory]

theorem Duet.slope_key {S} {i} (h : Duet (s := s) (b := b) S i) (j) :
    HasDifZ (S.key j) 0 1 (S.keys.d' (S.note true) : KC) := by
  have t : HasDifZ (S.key true) 0 1 (S.keys.d' (S.note true) : KC) := by
    unfold key
    simp_rw [S.plus]
    exact (((S.playing true).hol_d.at_disc mem_disc_self).hasDifZ 1).linear (Algebra.linearMap K KC)
  cases j
  · exact t.congr ⟨radius s, fun _ d => (h.same_key d).symm⟩
  · exact t

/-! ### The speed price -/

attribute [local irreducible] Keyboard.dVar Keyboard.direct Keyboard.P Keyboard.a

omit [ArcTheory] in
theorem hol_variation {H} (h : Profile 0 H) :
    Hol (fun δ => S.keys.dVar H (S.slide j δ)) (arc s) := by
  have v := S.board.insertions.note h.reg h.flo.still (S.tuned j)
  refine ((v.hol.comp ((Hol.const (dir j)).mul Hol.id) (fun _ => small j)).add
    ((Hol.const (2 * S.keys.a H (S.keys.reed (S.note j)))).mul (S.hol_key j))).congr
      (fun δ _ => ?_)
  rw [Keyboard.dVar, slide, Frame.reed_slide _ _ S.tau]
  rfl

theorem speed_bound {H p q} (h : Profile 0 H) (hp : Mode.CorePrice s p H) (q0 : 0 ≤ q)
    (hq : Price q (S.keys.bias (S.note true))) :
    Price (p+q - s.pinLoss - radius s) (S.keys.dVar' H (S.note true)) := by
  let P := S.keys.P H (S.keys.reed (S.note true))
  have k := S.hol_variation true h
  have dom : disc (radius s + q) 0 ⊆ arc s :=
    fun _ d => mem_disc.mpr ((mem_disc.mp d).mono (by eprice [q0]))
  have t (δ) (d : δ ∈ disc (radius s + q) 0) :
      Price (p + 2*q - s.pinLoss) (S.keys.dVar H (S.slide true δ) - P) := by
    have r := S.board.insertions.note h.reg h.flo.still (S.on_slide true (dom d))
    have a : Price q (S.keys.bias (S.slide true δ)) := by
      rw [S.plus, S.keys.bias_slide _ S.tau]
      rw [mem_disc, sub_zero] at d
      exact hq.add (d.price.mono (by eprice [s.weight_pos]))
    have reed : S.keys.reed (S.slide true δ) = S.keys.reed (S.note true) := by
      rw [S.plus, S.keys.reed_slide _ S.tau]
    unfold P
    rw [← reed]
    exact r.taylor a hp
  have pc := ((k.mono dom).sub (.const P)).price_difZ_disc t mem_disc_self Price.one
  rw [(k.at_disc mem_disc_self).difZ_sub (.const _), difZ_const, sub_zero] at pc
  simp_rw [S.plus] at pc
  exact pc.mono (by eprice [])

theorem Duet.speed_price [Test] {S} {i} (h : Duet (s := s) (b := b) S i)
    {v p q} (hv : TestIn s 0 v) (pv : Price p v)
    (hq : Price q (S.keys.bias (S.prism.note i))) :
    Price (p+q - s.ny (s.v 230.451)) (S.keys.dVar' (test s S.prism.G 0 v) (S.prism.note i)) := by
  rw [← h.note_pos] at hq ⊢
  obtain ⟨Q, z, le, b⟩ : ∃ Q, 0 ≤ Q ∧ q ≤ Q ∧ Price Q (S.keys.bias (S.note true)) := by
    rcases le_total 0 q with t|t
    · exact ⟨q, t, le_rfl, hq⟩
    · exact ⟨0, le_rfl, t, (S.playing true).bias.mono (by eprice [s.weight_pos])⟩
  have pc := (S.rules.tools.linear S.music.valid.pilot).price hv pv
  exact (S.speed_bound (S.rules.stationary S.music.valid.pilot hv)
    (fun X _ => pc X) z b).mono (by eprice [s.weight_pos, le])

end Score
end

/-!
## Taking slopes with a time phase

To differentiate the frequency response we'll need to commute the
derivative with solutions, densities and integrals. For fields with
a time phase the useful statement is:

* holomorphic locally around the reference frequency (jointly with
  position);
* on the section where time vanishes, holomorphic on a given
  frequency disc, jointly with position on a neighborhood.

The latter is important for integrated identities. This is a
variant of the local argument (`Bend`) for the pure counterterm.
-/

section

open ZoomCalc
open scoped ZoomCalc.Tablet FastAdd

variable [Zoom]

structure Scroll (r : ℝ) (U : Set K4) (f : K → K4 → KC) (g : K4 → KC) : Prop where
  joint (X) : HolAt (Function.uncurry f) (0, X)
  broad (X) : X ∈ U → ∃ p, Hol (Function.uncurry f) (disc r 0 ×ˢ disc p X)
  rate (X) : HasDifZ (fun z => f z X) 0 1 (g X)

namespace Scroll
variable {r U} {f : K → K4 → KC} {g : K4 → KC} (h : Scroll r U f g)
include h

theorem hol {X} (hx : X ∈ U) : Hol (fun z => f z X) (disc r 0) :=
  (h.broad X hx).choose_spec.comp (Hol.id.pair (.const X)) (fun _ d => ⟨d, mem_disc_self⟩)

theorem D [ArcTheory] (i) : Scroll r U (fun z => Cal.D i (f z)) (Cal.D i g) := by
  let a : K × K4 := (0, Pi.single i 1)
  let b : K × K4 := (1, 0)
  have partials : Function.uncurry (fun z => Cal.D i (f z)) = fun x => difZ (Function.uncurry f) x a :=
    funext fun ⟨x, y⟩ => difZ_congr_line (.of_forall (by simp [a]))
  have v X : difZ (Function.uncurry f) (0, X) b = g X :=
    (h.rate X).congr_line (.of_forall (by simp [b])) |>.difZ
  have j X := (h.joint X).holAt_difZ_const a
  refine ⟨by rw [partials]; exact j, ?_, ?_⟩
  · intro X hx
    rw [partials]
    exact ⟨_, (h.broad X hx).choose_spec.hol_difZ_const ((WideZ.disc ..).prod (.disc ..)) a⟩
  intro X
  have e : difZ (fun x => difZ (Function.uncurry f) x a) (0, X) b = Cal.D i g X := by
    rw [(h.joint X).difZ_comm]
    exact difZ_congr_line (.of_forall (by simp [a, v]))
  rw [← e]
  refine ((j X).hasDifZ b).congr_line (.of_forall (fun t => ?_))
  rw [← congrFun partials]
  simp [b]

end Scroll

private theorem dif_scale {f : K → KC} {x} (c : KC) (h : HasDifZ f 0 1 x) :
    HasDifZ (fun δ => c * f δ) 0 1 (c * x) := by
  simpa using (HasDifZ.const c).mul h

def Scrolls (r : ℝ) (U : Set K4) (u : K → MF) (g : MF) :=
  ∀ i j, Scroll r U (fun z X => u z X i j) (fun X => g X i j)

namespace Scrolls
variable [ArcTheory] {r U} {u v : K → MF} {g k}
variable (h : Scrolls r U u g)
include h

theorem jet (a) : Scroll r U (fun z X => jet4 (u z) X a) (fun X => jet4 g X a) := by
  cases a with
  | v i j => exact h i j
  | d k i j => exact (h i j).D k
  | dd k l i j => exact ((h i j).D l).D k

theorem L {G : Rest} (hg : G.Valid) (X i j) :
    HasDifZ (fun z => G.L (u z) X i j) 0 1 (G.L g X i j) := by
  simp only [hg.expand_L]
  exact .sum fun a _ => dif_scale _ ((h.jet a).rate X)

theorem D2 (t : Scrolls r U v k) (G : Rest) (X i j) :
    HasDifZ (fun z => G.D2 (u z) (v z) X i j) 0 1
      ((G.D2 g (v 0) + G.D2 (u 0) k) X i j) := by
  simp only [Pi.add_apply, Matrix.add_apply, Rest.expand_D2, ← Finset.sum_add_distrib]
  exact .sum fun a _ => .sum fun b _ =>
    (dif_scale _ ((h.jet a).rate X)).mul ((t.jet b).rate X)

theorem hol_D2 (t : Scrolls r U v k) (G : Rest) {X} (hx : X ∈ U) (i j) :
    Hol (fun z => G.D2 (u z) (v z) X i j) (disc r 0) := by
  simp only [Rest.expand_D2]
  exact .sum fun a _ => .sum fun b _ =>
    ((Hol.const _).mul ((h.jet a).hol hx)).mul ((t.jet b).hol hx)

end Scrolls

/-! ### Integrating the slope -/

variable [IntegrationTheory] [GenericTheory]

theorem pave_rate {f : K → K4 → KC} {g : K4 → KC} {r}
    (h : ∀ X, HasDifZ (fun z => f z X) 0 1 (g X))
    (a : ∀ X, Hol (fun z => f z X) (disc r 0))
    (reg : ∀ z ∈ disc r 0, Reg (f z))
    (sh : ∀ z ∈ disc r 0, Short (f z)) :
    HasDifZ (fun z => pave (f z)) 0 1 (pave g) := by
  let c := mon r
  have nz : c ≠ 0 := (mon_pos _).ne'
  have maps : Set.MapsTo (fun z => z*c) delta (disc r 0) := by
    intro z hz
    rw [mem_disc, sub_zero]
    simpa using (show High 0 z from hz).mul_price (Price.mon r)
  have hr := hasDifZ_pave_arc (F := fun z => f (z*c))
    (fun X => a X (Arc.id.mul (.const c)) maps)
    (fun _ m => (reg _ (maps m)).lifts) (fun _ m => sh _ (maps m))
    zero_mem_delta (c⁻¹)
  have d (X) : HasDifZ (fun z => f (z*c) X) 0 c⁻¹ (g X) :=
    (h X).congr_line (.of_forall (by simp [nz]))
  simp only [(d _).difZ] at hr
  exact hr.congr_line (.of_forall (by simp [nz]))

theorem couple_rate {u : K → MF} {g : MF} {r}
    (h : ∀ X i j, HasDifZ (fun z => u z X i j) 0 1 (g X i j))
    (a : ∀ X i j, Hol (fun z => u z X i j) (disc r 0))
    (reg : ∀ z ∈ disc r 0, Reg (u z))
    (sh : ∀ z ∈ disc r 0, Short (u z))
    {H : MF} (hr : Reg H) :
    HasDifZ (fun z => couple H (u z)) 0 1 (couple H g) :=
  pave_rate
    (fun X => .sum fun i _ => .sum fun j _ => dif_scale _ (h X i j))
    (fun X => .sum fun i _ => .sum fun j _ => (Hol.const _).mul (a X i j))
    (fun z d => hr.eePair (reg z d)) (fun z d => (sh z d).eePair_right _)

end

section
namespace Score

open ZoomCalc Pod Det Det.Code
open scoped ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} (S : Score s b Bool) (j : Bool)

/-- Slope after removing the sliding carrier. -/
def baseRate : MF := fun X => difZ (fun δ => S.baseWave j δ X) 0 1

variable {δ : K}
variable [BookTheory] [ModeTheory]

theorem wave_light (d : δ ∈ arc s) : Light (S.baseWave j δ) :=
  (S.sliding j d).clean.light.modulate _ _

theorem wave_price (d : δ ∈ arc s) : Price (-s.overhead) (S.baseWave j δ) :=
  s.frame.price_modulate _ (S.sliding j d).X_price

variable [ProfileTheory] [WF.HardTheory]

theorem hard_base (d : δ ∈ arc s) :
    s.hard (S.note j).lab (S.baseWave j δ) := by
  have t := S.on_slide j d
  have st := S.music.valid.stage.fieldStage
  have p : s.hard (S.slide j δ).lab (S.slip j δ) :=
    (S.hardRules.pinned t.valid.voice t).maps .zero .zero
      (fun z => False.elim (S.hardRules.pin_ne t z))
  have k := st.modulate t.audible ((move j d).neg.mono (by eprice [s.weight_pos])) p
  have neg : s.frame.lab (-(dir j * δ), 0) = -S.keys.lab (dir j * δ, 0) := by
    rw [← Frame.lab_neg, Prod.neg_mk, neg_zero]
    rfl
  rw [neg, slide, Frame.lab_slide, neg_add_cancel_left] at k
  exact k

variable [ArcTheory]

theorem hard_baseRate : s.hard (S.note j).lab (S.baseRate j) := by
  have k := S.music.valid.stage.fieldStage
  have a := (S.tuned j).audible
  refine k.hardLaw.of_approx a.top a.low (fun p => ?_)
  obtain ⟨q, hq⟩ := exists_gt (max (radius s) (p+s.overhead+2*radius s))
  obtain ⟨l, hp⟩ := max_lt_iff.mp hq
  let z := mon q
  have d : z ∈ arc s := by
    rw [arc, mem_disc, sub_zero]
    exact (Price.mon q).high l
  refine ⟨_, ((S.hard_base j d).sub (S.hard_base j mem_disc_self)).const_smul z⁻¹, fun X => ?_⟩
  have h := S.hol_baseWave j X
  have t := h.price_sub_difZ_disc (fun _ b => S.wave_price j b X) d
    (by rw [sub_zero]; exact Price.mon q)
  rw [sub_zero, (h.at_disc mem_disc_self).difZ_eq_smul] at t
  have c := (ExactPrice.mon q).low.inv.smul t
  rw [smul_sub, inv_smul_smul₀ (mon_pos q).ne'] at c
  exact c.sub_symm.mono (by linarith)

section
omit [ProfileTheory] [WF.HardTheory]

theorem rate_base (X) :
    HasDifZ (fun δ => S.baseWave j δ X) 0 1 (S.baseRate j X) :=
  ((S.hol_baseWave j X).at_disc mem_disc_self).hasDifZ _

theorem light_baseRate : Light (S.baseRate j) := by
  have r X a b := (S.rate_base j X).linear (Matrix.entryLinearMap K KC a b)
  constructor
  · intro X
    exact Matrix.ext fun a b => (r X b a).uniq ((r X a b).congr
      ⟨radius s, fun _ d => ((S.wave_light j d).sym X).apply b a⟩)
  · intro X b
    exact (r X 1 b).uniq ((HasDifZ.const 0).congr
      ⟨radius s, fun _ d => ((S.wave_light j d).row X b).symm⟩)

end

theorem listened [GenericTheory] [IntegrationTheory] :
    J.listen (S.keys.pin (S.note j)) (S.baseRate j) = 0 := by
  have rate : HasDifZ (fun δ => J.listen (S.keys.pin (S.note j)) (S.baseWave j δ)) 0 1
      (J.listen (S.keys.pin (S.note j)) (S.baseRate j)) :=
    couple_rate (fun X a b => (S.rate_base j X).linear (Matrix.entryLinearMap K KC a b))
      (fun X a b => (S.hol_baseWave j X).linear (Matrix.entryLinearMap K KC a b))
      (fun _ d => (S.hard_base j d).reg)
      (fun _ d => (S.hard_base j d).short)
      ((S.playing j).clean.slot.bar.reg)
  refine rate.uniq ((HasDifZ.const 1).congr ⟨radius s, fun δ d => ?_⟩)
  have p : S.keys.pin (S.slide j δ) = s.frame.modulate (dir j * δ) (S.keys.pin (S.note j)) :=
    (S.playing j).pin_slide _
  simp only [Set.mem_ofPred_eq]
  rw [← s.frame.listen_modulate (dir j * δ), ← p, baseWave, Frame.modulate_modulate,
      add_neg_cancel, Frame.zero_modulate]
  exact (S.sliding j d).clean.obs.symm

/-- Infinitesimal time phase. -/
def tiltRate (s : Stage) (j : Bool) (X : K4) : KC :=
  KC.I * (dir j * s.frame.t X : K)

/-- Slope of the actual field. -/
def slipRate : MF :=
  fun X => S.baseRate j X + tiltRate s j X • S.slip j 0 X

theorem reg_slipRate :
    Reg (S.slipRate j) :=
  (S.hard_baseRate j).reg.add
    (((Reg.const KC.I).mul
      (((Reg.const (dir j)).mul (Reg.id.linear s.frame.tLin)).ofK)).smul
      (S.sliding j mem_disc_self).clean.profile.reg)

variable [ElemTheory]

section
omit [BookTheory] [ModeTheory] [ProfileTheory] [WF.HardTheory] [ArcTheory]

theorem rate_phase (s : Stage) (X) :
    HasDifZ (fun δ => KC.phase (dir j * δ * s.frame.t X)) 0 1 (tiltRate s j X) := by
  have h := hasDifZ_phase 0 (dir j * s.frame.t X)
  rw [KC.phase_zero, one_mul] at h
  exact h.congr_line (.of_forall (by simp [mul_comm, mul_left_comm]))

omit [ElemTheory] in
theorem slip_eq :
    S.slip j = fun δ X =>
      KC.phase (dir j * δ * s.frame.t X) • S.baseWave j δ X := by
  funext δ
  change S.slip j δ = s.frame.modulate (dir j * δ) _
  rw [baseWave, Frame.modulate_modulate, add_neg_cancel, Frame.zero_modulate]
end

omit [ProfileTheory] [WF.HardTheory] in
theorem rate_slip (X) :
    HasDifZ (fun δ => S.slip j δ X) 0 1 (S.slipRate j X) := by
  have h := (rate_phase j s X).smul' (S.rate_base j X)
  rw [base_zero, mul_zero, zero_mul, KC.phase_zero, one_smul, add_comm] at h
  rw [slip_eq]
  exact h

private theorem broad {X} {r : ℝ} (hr : radius s ≤ r) (hx : Price (-r) (s.frame.t X)) :
    ∃ p, Hol (Function.uncurry (S.slip j)) (disc r 0 ×ˢ disc p X) := by
  obtain ⟨p,hp⟩ := (HolAt.id.linear s.frame.tLin).contAtZ (x := X) (-r)
  obtain ⟨q,hq⟩ := (NearZ.disc p X).inter (.disc (8*s.pitchR) _)
  have d : disc r 0 ⊆ arc s := fun _ m => mem_disc.mpr ((mem_disc.mp m).mono hr)
  have a : Hol (Function.uncurry (S.baseWave j)) (disc r 0 ×ˢ disc q X) := by
    refine hol_prod (fun _ m => ?_) (fun Y _ => (S.hol_baseWave j Y).mono d)
    exact ((S.music.valid.stage.fieldStage.uniform (S.tuned j).audible
      (S.hard_base j (d m))).hol X).mono (fun _ n => (hq n).2)
  rw [S.slip_eq]
  refine ⟨q, ((hol_phase 0).comp (((Hol.const (dir j)).mul Hol.id.fst).mul
    (Hol.id.snd.linear s.frame.tLin)) ?_).smul' a⟩
  rintro ⟨δ,Y⟩ ⟨d₁,d₂⟩
  have m := mem_disc.mp (hp (hq d₂).1)
  change High (-r) (s.frame.t Y - s.frame.t X) at m
  have t := m.price.add hx
  rw [sub_add_cancel] at t
  change dir j * δ * s.frame.t Y ∈ disc 0 0
  rw [mem_disc, sub_zero]
  change δ ∈ disc r 0 at d₁
  rw [mem_disc, sub_zero] at d₁
  simpa using ((direction j).mul_high d₁).mul_price t

theorem scrolls :
    Scrolls (radius s) {X | s.frame.t X = 0} (S.slip j) (S.slipRate j) := by
  intro a b
  refine ⟨?_, ?_, fun X => (S.rate_slip j X).linear (Matrix.entryLinearMap K KC a b)⟩
  · intro X
    obtain ⟨q,h⟩ := exists_price (s.frame.t X)
    let r := max (radius s) (-q)
    obtain ⟨p,g⟩ := S.broad j (show radius s ≤ r from le_max_left ..)
      (h.mono (neg_le.mp (le_max_right ..)))
    obtain ⟨_,d⟩ := (NearZ.disc r (0 : K)).prod (.disc p X)
    exact ⟨_, (g.mono d).linear (Matrix.entryLinearMap K KC a b)⟩
  · intro X hx
    change s.frame.t X = 0 at hx
    obtain ⟨_,g⟩ := S.broad j (X := X) le_rfl (hx ▸ Price.zero)
    exact ⟨_, g.linear (Matrix.entryLinearMap K KC a b)⟩

namespace Duet
variable {S} {i} (h : S.Duet i)
include h

attribute [local irreducible] Rest.L Keyboard.X Keyboard.d Keyboard.pin

theorem slide_equation (X) :
    keepOff 1 (S.pen.L (S.slipRate j)) X =
      (S.keys.d' (S.note true) + tiltRate s j X * S.key j 0) • S.keys.pin (S.note j) X := by
  refine Matrix.ext fun a b => ?_
  have l : HasDifZ (fun δ => keepOff 1 (S.pen.L (S.slip j δ)) X a b) 0 1
      (keepOff 1 (S.pen.L (S.slipRate j)) X a b) := by
    by_cases g : a = 1 ∨ b = 1
    · simp only [keepOff, Matrix.of_apply, ite_eq_left g]
      exact .const _
    · simp only [keepOff, Matrix.of_apply, ite_eq_right g]
      exact (S.scrolls j).L S.pen_valid X a b
  have r := ((h.slope_key j).mul (rate_phase j s X)).mul
    (HasDifZ.const (S.keys.pin (S.note j) X a b))
  rw [mul_zero, zero_mul, KC.phase_zero, mul_zero, add_zero, mul_one, mul_comm (S.key j 0)] at r
  refine l.uniq (r.congr ⟨radius s, fun δ d => ?_⟩)
  have e : keepOff 1 (S.pen.L (S.slip j δ)) =
      S.key j δ • s.frame.modulate (dir j * δ) (S.keys.pin (S.note j)) := by
    have t := (S.sliding j d).clean.eqn
    rw [add_zero, slide, (S.playing j).pin_slide] at t
    exact t
  simp only [Set.mem_ofPred_eq, e, Pi.smul_apply, Frame.modulate, smul_smul]
  rfl

variable [ColdTheory] [PrismTheory] [CargoTheory] [RecipeTheory]
  [GenericTheory] [Cal.Laws K KC] [IntegrationTheory]

/-- Uniqueness at the marked slot identifies both field and residual. -/
theorem ticking :
    S.play (tick j) = S.v i • S.slipRate j ∧
    S.residual (tick j) = S.v i * S.keys.d' (S.note true) := by
  let u := S.play (tick j) - S.v i • S.slipRate j
  let z := S.residual (tick j) - S.v i * S.keys.d' (S.note true)
  have ph (X) : S.shear (leg j) X = S.v i * tiltRate s j X := by
    cases j <;> simp [shear, h.pace, h.pace_neg, tiltRate, dir, mul_comm]
  have leaf : S.voice (leg j) = S.slip j 0 := by
    rw [← S.play_eq (.inl (leg_le_war j)), (S.leg_exact j).1, slip_zero]
  have f : u = S.voice (tick j) - S.v i • S.baseRate j := by
    funext X
    dsimp only [u, Pi.sub_apply, Pi.smul_apply]
    rw [tick, S.play_marked, ph, leaf, slipRate, smul_add, smul_smul, add_sub_add_right_eq_sub]
  have t := S.tuned j
  have sol := S.tick_solution j
  rw [S.pin_leg] at sol
  have hard : s.hard (S.note j).lab u := by
    rw [f]
    have v := S.hard (S.tick_ok j) (S.tick_loud j)
    rw [S.tick_label] at v
    have sy := S.syn (leg_le_war j)
    rw [Battle.label_leg] at sy
    exact (v.syn sy.symm).sub ((S.hard_baseRate j).const_smul _)
  have soln : S.pen.Solution (S.note j).lab (S.keys.pin (S.note j)) 0 0 u z := by
    refine ⟨hard.toProfile, ?_, ?_, ?_, fun e => (S.hardRules.pin_ne t e).elim⟩
    · rw [f]
      exact sol.light.sub ((S.light_baseRate j).smul (fun _ => S.v i))
    · have k := S.pen_valid.field
      have key : S.residual (leg j) = S.key j 0 := by
        rw [key, S.start]; exact (S.leg_exact j).2
      unfold u
      have r : Reg (S.v i • S.slipRate j) := (Reg.const (S.v i)).smul (S.reg_slipRate j)
      rw [add_zero, k.L_sub (S.tick_reg _) r,
          k.L_smul (S.reg_slipRate _), keepOff_sub, keepOff_smul]
      funext X
      rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
          S.tick_equation, S.pin_leg, h.slide_equation, ph, key, smul_smul, mul_add, mul_assoc,
          ← sub_smul, add_sub_add_right_eq_sub]
    · rw [f, listen_sub_right, sol.obs, listen_smul_right, S.listened, mul_zero, sub_zero]
  have e : (u,z) = (0,0) := by
    apply eq_of_price
    intro p
    rw [show ((0,0) : MF × KC) = 0 from rfl, sub_zero,
        ← add_sub_cancel_right p s.pinLoss]
    exact price_solve S.music.valid.stage S.music.valid.pilot.timber t.audible
      (S.hardRules.pinned t.valid.voice t) soln hard .zero .zero
  exact ⟨sub_eq_zero.mp (congrArg Prod.fst e), sub_eq_zero.mp (congrArg Prod.snd e)⟩

end Duet
end Score
end

section
namespace Score

open ZoomCalc Pod Det Det.Code Soft
open scoped ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} (S : Score s b Bool)

/-! ## Differentiated test -/

def pairField (δ) :=
  S.pen.D2 (S.slip true δ) (S.slip false δ)

def pairRate :=
  S.pen.D2 (S.slipRate true) (S.slip false 0) + S.pen.D2 (S.slip true 0) (S.slipRate false)

attribute [local irreducible] Rest.D2 Keyboard.X

private theorem era (v : s.Valid) (X) : ∃ y, s.frame.t (X + shift4 y 0 0) = 0 := by
  have n := mul_ne_zero v.frame.α_pos.ne' v.frame.drift.ct_ne
  refine ⟨-s.frame.t X / (s.frame.α * s.frame.ct), ?_⟩
  simp [Frame.t, shift4, mul_add]
  rw [mul_div_cancel₀ _ n]
  abel

namespace Duet
variable {S} {i} (h : S.Duet i)
include h

variable [ProfileTheory] [BookTheory] [ModeTheory]

theorem profile {δ} (d : δ ∈ arc s) : Profile 0 (S.pairField δ) := by
  have a := (S.sliding true d).clean.profile
  have b := (S.sliding false d).clean.profile
  have k := S.pen_valid.field
  refine ⟨k.reg_D2 a.reg b.reg, k.short_D2 a.reg a.short _, ?_⟩
  have z : (S.slide true δ).lab + (S.slide false δ).lab = 0 := by
    rw [h.slide_opp]
    exact add_neg_cancel _
  rw [← z]
  exact k.flo_D2 a.reg b.reg a.flo b.flo

attribute [local irreducible] Keyboard.direct Keyboard.dVar couple

omit [ProfileTheory] in
theorem field_var (H : MF) {δ} (d : δ ∈ arc s) :
    S.keys.dVar H (S.slide true δ) = couple H (S.pairField δ) +
      2 * S.keys.a H (s.frame.reed (S.note true)) * S.key true δ := by
  rw [Keyboard.dVar, Keyboard.direct, Rest.trio, pairField, slip, slip, h.slide_opp,
      (S.sliding true d).X_opp, key, slide, S.keys.reed_slide _ S.tau]
  rfl

variable [ArcTheory] [ElemTheory] [WF.HardTheory] [IntegrationTheory] [GenericTheory]

theorem slope_var {H} (hr : Reg H) :
    S.keys.dVar' H (S.note true) =
      couple H S.pairRate + 2 * S.keys.a H (s.frame.reed (S.note true)) * S.keys.d' (S.note true) := by
  have p : HasDifZ (fun δ => couple H (S.pairField δ)) 0 1 (couple H S.pairRate) := by
    refine couple_rate (r := radius s) ((S.scrolls true).D2 (S.scrolls false) S.pen)
      ?_ (fun _ d => (h.profile d).reg) (fun _ d => (h.profile d).short) hr
    intro X a b
    obtain ⟨y,hy⟩ := era S.music.valid.stage X
    exact ((S.scrolls true).hol_D2 (S.scrolls false) S.pen hy a b).congr fun δ d =>
      congrArg (fun v : KM => v a b) ((h.profile d).flo.still X y 0 0 IntK.zero)
  exact ((p.add (dif_scale _ (h.slope_key true))).congr
    ⟨radius s, fun δ d => (S.plus δ ▸ h.field_var H d).symm⟩).difZ

variable [ColdTheory] [Cal.Laws K KC] [CargoTheory] [RecipeTheory] [PrismTheory]
  [Cal.ZoomTheory]

theorem source_rate : S.source bout = S.v i • S.pairRate := by
  have xs (j) : S.play (leg j) = S.slip j 0 := by
    rw [(S.leg_exact j).1, slip_zero]
  have k := S.pen_valid.field
  rw [S.pair_source_speed h, k.D2_comm, k.D2_comm _ (S.play (tick false)),
      (h.ticking true).1, (h.ticking false).1, xs, xs,
      k.D2_smul (S.reg_slipRate true), k.D2_smul (S.reg_slipRate false),
      k.D2_comm (S.slipRate false), pairRate, smul_add]

variable [PlaneTheory] [Test] [Edge] [BarkTheory] [RoundKit]

theorem speed :
    let d := waves b (Ink.duo i) + Degree.ofToken (.pace (b.side i))
    (∀ u, S.tape.pay d (Ink.duo i) 0 (u, i) = S.v i * S.keys.d' (S.prism.note i)) ∧
    (∀ v, TestIn s 0 v →
      S.tape.tested s S.prism.G d (Ink.duo i) 0 v =
        S.v i * S.keys.dVar' (test s S.prism.G 0 v) (S.prism.note i)) := by
  have k : S.degree bout = waves b (Ink.duo i) + Degree.ofToken (.pace (b.side i)) := by
    rw [bout, S.degree_add, S.degree_bare le_rfl, h.ink, S.degree_mark, h.side]
  rw [← k, ← h.ink, ← h.note_pos]
  dsimp only
  constructor
  · intro u
    obtain ⟨j,e⟩ := h.leaf u
    change S.payment bout _ = _
    rw [← e, h.paid_bout, (h.ticking _).2]
  intro v hv
  change S.tested bout v = _
  rw [h.measured_bout (fun j => (h.ticking j).2) hv, h.source_rate,
      h.slope_var (S.rules.stationary S.music.valid.pilot hv).reg, couple_smul_right]
  rw [mul_add, mul_left_comm _ (S.v i)]

end Duet

variable [ProfileTheory] [BookTheory] [ModeTheory] [ArcTheory] [ElemTheory] [WF.HardTheory]
  [IntegrationTheory] [GenericTheory]
variable [ColdTheory] [Cal.Laws K KC] [CargoTheory] [RecipeTheory] [PrismTheory]
  [Cal.ZoomTheory]
variable [PlaneTheory] [Test] [Edge] [BarkTheory] [RoundKit]

theorem pair {π : Prism s b} (g : π.Valid) (i) : Pair π i := by
  obtain ⟨S,h,rfl,std⟩ := duet g i (v := 0) (.const _)
  refine ⟨h.payment std, h.tested std, h.ww std, fun c l => ?_, h.speed_price⟩
  obtain ⟨T,k,e,rfl⟩ := duet g i l
  rw [← e]
  exact k.speed

end Score
end

/-! ## Assembling the primitive theory -/

section

open ZoomCalc Pod Det Soft

theorem makePrimTheory [Request] [Design] [Forecast]
    [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]
    [Cal.ZoomTheory] [EE.Theory] [ElemTheory] [PlaneTheory] [ProfileTheory] [ModeTheory]
    [WF.HardTheory] [WF.PacketTheory] [WF.LongTheory] [Edge] [Test] [RoundKit]
    [CombatTheory] [LedgerTheory] [MajorityTheory] [CoreTheory] [BondTheory]
    [BookTheory] [BarkTheory] [PrismTheory] [∀ [Zoom], RecipeTheory]
    [CargoTheory] [ColdTheory] :
    PrimTheory where
  responses h := {
    pair := Score.pair h
    quartet := Score.quartet_of_fresh h
    lock := unison_lock h
    probe := unison_probe h
    renders := Prim.renders h }
  long := Prim.long

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Prim.makePrimTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Prim
