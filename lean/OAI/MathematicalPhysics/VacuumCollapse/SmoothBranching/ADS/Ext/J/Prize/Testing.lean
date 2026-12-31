module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Recognition
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Ribbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysDigits
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Ribbon testing spaces

ADS jbelt and janchor. Coordinates for the duals used in leveraged
inverse and discrepancy estimates for low seams. Either

* the reserve lock problem: testing at DC, real reversible, and above
  a cutoff, or
* the Tanner probe problem at a given digit layer: testing at all its
  needed tones, real at DC.

In both cases the coordinates of tests are free, and restricted to
a definite low box. The row count is cheap on the replication scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Prize

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Soft Det
open scoped ZoomCalc.Tablet FastAdd
open scoped Classical

variable [Zoom]

inductive Game
  | reserve (z : Zed)
  | layer (l : ℕ)

variable [Request] [Design] [Forecast]

def Play (s : Stage) : Game → Beat → Prop
  | .reserve _, i => i = 0
  | .layer l, i => s.Need l i

def Admit : Game → Soft.Mark → Prop
  | .reserve z, a => 0 ≤ a.key ∧ z < a.key
  | .layer _, _ => True

def Here (s : Stage) (g : Game) (i : Beat) (a : Soft.Mark) : Prop :=
  a ∈ LowMark s ∧ Free s (ear i) a ∧ Admit g a

structure Valid (s : Stage) (g : Game) (i : Beat) (v : Ribbon) : Prop where
  play : Play s g i
  lifts : Lifts v
  support (a) : v a ≠ 0 → Here s g i a
  reality : i = 0 → conjR v = v

variable {s : Stage} {g : Game} {i : Beat} {v w : Ribbon}
variable {D R : Type} [Reps D R] {U : Set D}

theorem Play.tick (h : Play s g i) : Tick s i := by
  cases g with
  | reserve z => rw [show i = 0 from h]; exact Stage.allows_zero
  | layer l =>
    change s.Need l i at h
    exact h.broad.mono (by eprice [s.weight_pos])

theorem tick_ear (hi : Tick s i) : Tick s (ear i) :=
  ⟨fun _ => rfl, hi.fst.neg, Price.zero⟩

theorem lifts_play {i : D → Beat} (h : LiftsOn i U) :
    LiftsOn (fun d => Play s g (i d)) U := by
  cases g with
  | reserve _ => exact h.eq (.const 0)
  | layer l => exact s.lifts_need (.const l) h

theorem lifts_here {i : D → Beat} {a : D → Soft.Mark} (h : LiftsOn i U) (k : LiftsOn a U) :
    LiftsOn (fun d => Here s g (i d) (a d)) U := by
  refine (liftsOn_box _ k).and ((liftsOn_free s (h.fst.neg.pair (.const 0)) k).and ?_)
  cases g with
  | reserve z => exact (Zed.lifts_le (.const 0) k.fst).and (Zed.lifts_lt (.const z) k.fst)
  | layer => exact .const _

theorem price_of_mem_low [Fourier] (hs : s.Valid) {a : Soft.Mark} (ha : a ∈ LowMark s) :
    Price (-freqLow s) a.key.val :=
  (Fourier.spool_spec hs).2.price.of_abs_le (by
    rw [← a.key.val_abs]
    exact le_trans ha (le_abs_self _))

namespace Valid

theorem van (h : Valid s g i v) {a} (ha : ¬Here s g i a) : v a = 0 :=
  by_contradiction fun n => ha (h.support a n)

theorem zero (hi : Play s g i) : Valid s g i 0 :=
  ⟨hi, .const _, fun _ h => (h rfl).elim, fun _ => conjR_zero⟩

theorem add (h : Valid s g i v) (k : Valid s g i w) : Valid s g i (v+w) := by
  refine ⟨h.play, h.lifts.add k.lifts, fun a n => by_contradiction fun m => n ?_, fun hi => ?_⟩
  · rw [Pi.add_apply, h.van m, k.van m, add_zero]
  · rw [conjR_add, h.reality hi, k.reality hi]

theorem smul (h : Valid s g i v) (c : K) : Valid s g i (c • v) := by
  refine ⟨h.play, (LiftsOn.const c).smul h.lifts,
    fun a n => by_contradiction fun m => n ?_, fun hi => ?_⟩
  · rw [Pi.smul_apply, h.van m, smul_zero]
  · rw [conjR_smulK, h.reality hi]

theorem smulC (h : Valid s g i v) (c : KC) (hi : i ≠ 0) : Valid s g i (c • v) := by
  refine ⟨h.play, (LiftsOn.const c).smul h.lifts,
    fun a n => by_contradiction fun m => n ?_, fun e => (hi e).elim⟩
  rw [Pi.smul_apply, h.van m, smul_zero]

theorem eligible [Fourier] (h : Valid s g i v) (hs : s.Valid) : Det.Eligible s (ear i) v :=
  ⟨tick_ear h.play.tick, rfl, ⟨h.lifts, fun a ha => price_of_mem_low hs (h.support a ha).1⟩,
   (keep_eq_iff ..).mpr fun _ ha => h.van fun b => ha b.2.1⟩

end Valid

/-! ## Row index -/

abbrev Place := Beat × Soft.Mark × Bool

def Use (s : Stage) (g : Game) (p : Place) : Prop :=
  Play s g p.1 ∧ Here s g p.1 p.2.1 ∧ (p.1 = 0 → p.2.2 = false)

theorem lifts_use {p : D → Place} (h : LiftsOn p U) :
    LiftsOn (fun d => Use s g (p d)) U :=
  (lifts_play h.fst).and ((lifts_here h.fst h.snd.fst).and
    ((h.fst.eq (.const 0)).imp (h.snd.snd.eq (.const false))))

abbrev Row (s : Stage) (g : Game) := Subtype (Use s g)

namespace Row

variable (r : Row s g)

abbrev tone := r.val.1
abbrev mark := r.val.2.1
abbrev imaginary := r.val.2.2

theorem play : Play s g r.tone := r.property.1
theorem here : Here s g r.tone r.mark := r.property.2.1

section

omit [Request] [Design] [Forecast] in
theorem subtype_bound {B S : Type} [Reps B S] [DiscreteZ B]
    [Tabular D] {f : D → B} {p : B → Prop} (hf : Lifts f) (hp : Lifts p)
    (hr : ∀ b, p b → b ∈ Set.range f) :
    TabBound (Subtype p) (tabCard D) := by
  let T := {x // p (f x)}
  let : Tabular T := Tabular.subtype (hf.post hp)
  have h : TabBound T (tabCard D) :=
    (TabBound.exact _).mono (tabCard_le_of_inj LiftsOn.id.val Subtype.val_injective)
  refine h.of_surj ((LiftsOn.id.val.post hf).subtype_mk fun x => x.property) ?_
  rintro ⟨b, hb⟩
  obtain ⟨x, rfl⟩ := hr b hb
  exact ⟨⟨x, hb⟩, rfl⟩

abbrev Box (s : Stage) := (s.topBeat.set × s.topBeat.set) × LowMark s × Bool

theorem bound : TabBound (Row s g) (tabCard (Box s)) := by
  have hf : Lifts (fun x : Box s => ((x.1.1.val, x.1.2.val), x.2.1.val, x.2.2)) :=
    (LiftsOn.id.fst.fst.val.pair LiftsOn.id.fst.snd.val).pair
      (LiftsOn.id.snd.fst.val.pair LiftsOn.id.snd.snd)
  refine subtype_bound hf (lifts_use .id) fun b hb => ?_
  have h := hb.1.tick.mem_beats (by eprice [s.weight_pos])
  exact ⟨((⟨_, h.1⟩, ⟨_, h.2⟩), ⟨_, hb.2.1.1⟩, _), rfl⟩

end

end Row

scoped instance : Tabular (Row s g) := Row.bound.tabular

theorem row_count [Fourier] (hs : s.Valid) (g : Game) :
    Price (-0.001 * repFee s) (tabCard (Row s g)) := by
  refine Price.of_le (b := tabCard (Row.Box s)) ?_ tabCard_nonneg Row.bound.bound
  have h : Price (s.fy (-35 * s.b')) (tabCard s.topBeat.set) :=
    Zed.count_floor_price (by eprice [s.weight_pos])
  have k : Price (-freqLow s) (tabCard (LowMark s)) :=
    Fourier.ribbon.price_card _ (by eprice [s.weight_pos]) (Fourier.spool_spec hs).2.price
  rw [tabCard_prod, tabCard_prod, tabCard_prod, tabCard_fintype (A := Bool)]
  exact ((h.mul h).mul (k.mul (.natCast _))).mono (by eprice [s.weight_pos])

/-! ## Coordinates -/

def ext0 (u : Row s g → K) (p : Place) : K :=
  if h : Use s g p then u ⟨p, h⟩ else 0

def pack (i : Beat) (u : Row s g → K) : Ribbon :=
  fun a => .mk (ext0 u (i, a, false)) (ext0 u (i, a, true))

def OnBlock (i : Beat) (u : Row s g → K) : Prop :=
  ∀ r, r.tone ≠ i → u r = 0

def coords (s : Stage) (g : Game) (i : Beat) (v : Ribbon) : Row s g → K :=
  fun r => if r.tone = i then if r.imaginary then (v r.mark).im else (v r.mark).re else 0

variable {u : Row s g → K}

theorem ext0_row (u : Row s g → K) (r : Row s g) : ext0 u r.val = u r :=
  dite_eq_left r.property

theorem pack_van (u : Row s g → K) {a} (ha : ¬Here s g i a) : pack i u a = 0 :=
  by
    have h (b : Bool) : ¬Use s g (i, a, b) := fun h => ha h.2.1
    apply KC.ext <;> simp [pack, ext0, h]

theorem pack_dc (u : Row s g → K) (a) : (pack 0 u a).im = 0 :=
  by
    have h : ¬Use s g (0, a, true) := fun h => Bool.noConfusion (h.2.2 rfl)
    simp [pack, ext0, h]

theorem lifts_ext0 {u : D → Row s g → K} {p : D → Place}
    (h : Rows u U) (k : LiftsOn p U) :
    LiftsOn (fun d => ext0 (u d) (p d)) U := by
  apply (lifts_use (s := s) (g := g) k).split
  · rw [liftsOn_iff_restrict]
    let V := {d ∈ U | Use s g (p d)}
    have m : Set.MapsTo (fun d : V => d.val) Set.univ U := fun d _ => d.property.1
    have l := k.comp LiftsOn.id.val m
    exact (h.evalOn LiftsOn.id.val (l.subtype_mk fun d => d.property.2) m).congr
      fun d _ => by rw [ext0, dite_eq_left d.property.2]
  · exact (LiftsOn.const 0).congr fun _ hd => by rw [ext0, dite_eq_right hd.2]

theorem rows_pack {u : D → Row s g → K} {i : D → Beat}
    (h : Rows u U) (hi : LiftsOn i U) :
    Rows (fun d => pack (i d) (u d)) U := by
  have c (b : Bool) : Rows (fun d a => ext0 (u d) (i d, a, b)) U :=
    lifts_ext0 (h.pull LiftsOn.id.fst fun _ hd => hd.1)
      ((Rows.ofLiftsOn hi).pair (LiftsOn.id.snd.pair (.const _)))
  exact (c false).mk (c true)

theorem valid_pack (hi : Play s g i) (hu : Lifts u) : Valid s g i (pack i u) where
  play := hi
  lifts := (rows_pack (Rows.rconst hu) (.const i)).eval .id
  support a h := by_contradiction fun m => h (pack_van u m)
  reality h := by
    subst i
    funext a
    exact KC.ext (KC.conj_re _) (by rw [conjR, KC.conj_im, pack_dc, neg_zero])

section
variable (i : Beat) (u u' : Row s g → K)

theorem pack_zero : pack i (0 : Row s g → K) = 0 := by
  funext a
  apply KC.ext <;> simp [pack, ext0]

theorem pack_add : pack i (u + u') = pack i u + pack i u' := by
  have h (p) : ext0 (u + u') p = ext0 u p + ext0 u' p := by
    unfold ext0
    split
    · rfl
    · exact (zero_add _).symm
  funext a
  apply KC.ext <;> simp [pack, h]

theorem pack_smul (c : K) : pack i (c • u) = c • pack i u := by
  have h (p) : ext0 (c • u) p = c * ext0 u p := by
    unfold ext0
    split
    · rfl
    · exact (mul_zero _).symm
  funext a
  apply KC.ext <;> simp [pack, h]

end

theorem OnBlock.smul (h : OnBlock i u) (c : K) : OnBlock i (c • u) := by
  intro r hr
  rw [Pi.smul_apply, h r hr, smul_zero]

theorem OnBlock.play (h : OnBlock i u) (hne : u ≠ 0) : Play s g i := by
  by_contra hh
  exact hne (funext fun r => h r fun he => hh (he ▸ r.play))

theorem lifts_coords (h : Lifts v) : Lifts (coords s g i v) :=
  let k : Lifts (fun r : Row s g => v r.mark) := LiftsOn.id.val.snd.fst.post h
  (LiftsOn.id.val.fst.eq (.const i)).if_then_else
    ((LiftsOn.id.val.snd.snd.eq (.const true)).if_then_else k.im k.re) (.const _)

theorem block_coords : OnBlock i (coords s g i v) :=
  fun _ hr => ite_eq_right hr

theorem OnBlock.coords_pack (h : OnBlock i u) : coords s g i (pack i u) = u := by
  funext r
  unfold coords
  split
  · subst i
    rcases r with ⟨⟨j, a, b⟩, hr⟩
    cases b <;> simp [Row.tone, Row.mark, Row.imaginary, pack, ext0, hr]
  · exact (h r ‹_›).symm

theorem OnBlock.pack_ne (h : OnBlock i u) (hne : u ≠ 0) : pack i u ≠ 0 := by
  intro hh
  apply hne
  rw [← h.coords_pack, hh]
  funext r
  simp [coords]

theorem Valid.pack_coords (h : Valid s g i v) : pack i (coords s g i v) = v := by
  funext a
  by_cases ha : Here s g i a
  · apply KC.ext
    · have r : Use s g (i, a, false) := ⟨h.play, ha, fun _ => rfl⟩
      simp [pack, ext0, r, coords, Row.tone, Row.imaginary, Row.mark]
    · by_cases hi : i = 0
      · subst i
        rw [pack_dc]
        exact (neg_eq_self.mp
          ((KC.conj_im _).symm.trans (congrArg KC.im (congrFun (h.reality rfl) a)))).symm
      · have r : Use s g (i, a, true) := ⟨h.play, ha, fun e => (hi e).elim⟩
        simp [pack, ext0, r, coords, Row.tone, Row.imaginary, Row.mark]
  · rw [pack_van _ ha, h.van ha]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Prize
