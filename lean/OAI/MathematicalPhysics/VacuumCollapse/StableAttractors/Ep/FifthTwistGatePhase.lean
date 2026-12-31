module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistGateMotion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Recipe
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthTwistScreenAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FarGeo.FifthFarShort

/-!
# Through a gate: merger phase

We verify the gate twist rule. The lit lanes
in any possible merger with nontrivial residual constrain the
interaction to the central region; there all active slots are lit.
On the active set we check a closure condition by word algebra.
Finally we get merger compatibility by expanding the residual into
row relations. True phases along the motion, plus frequency tags,
are compared with the ideal shifts row by row; by hypothesis this
gives a tiny arc modulo constants.

Also a variant for free motion with strong inputs. At the end,
application to the full gate and its priced step.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Price

-- Uniform Kit + gate interface assumptions.

set_option linter.unusedSectionVars false

section
namespace Twist
open scoped VDom

open scoped Accelerate
open Fifth Scale Cell Far

/-! ## Frames for active slots -/

abbrev Key (g : ℋ Gate) (k : ℋ Addr) := Ev (k ∈ g.recipe.keys)

abbrev row (g : Gate) := g.recipe.row

abbrev crew (g : Gate) (k : Addr) := (row g k).crew

abbrev Supported (S : Set Addr) (w : Word) := ∀ ⦃i⦄, i ∈ w.support → i ∈ S

/-- A closure criterion ensuring the active set suffices to
describe mergers of charges initially supported there. -/
structure Frame (g : Gate) (S : Set Addr) : Prop where
  proj {w : Word} : Supported S w → Supported S (g.recipe.proj w)
  harmonic {w : Word} {i : Addr} {n : ℤ} :
    Supported S w → n ≠ 0 → g.recipe.proj w = g.recipe.proj (Far.single i n) → i ∈ S

def pumps (g : Gate) : Set Addr := {i | i ∈ g.ins ∧ (g.consumes i).strong}

section

open Finset

variable {g : Gate} {S : Set Addr} {w v : Word} {i k : Addr}
variable (hf : g.recipe.WF g.ins g.outs)

theorem Frame.univ : Frame g Set.univ := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩

theorem Supported.sub (hw : Supported S w) (hv : Supported S v) : Supported S (w - v) :=
  fun _ h => (mem_union.mp (Finsupp.support_sub h)).elim (fun h => hw h) (fun h => hv h)

theorem supported_single (hi : i ∈ S) (n : ℤ) : Supported S (Far.single i n) := by
  intro j hj
  rwa [mem_singleton.mp (Finsupp.support_single_subset hj)]

include hf

theorem crew_frame (hu : g.recipe.Uniform) (hk : k ∈ g.recipe.keys) :
    Frame g (crew g k) where
  proj hw := hf.proj_crew hk hw
  harmonic hw hn he := hf.single_crew hu hk hw hn he

variable [Epoch]
variable [Cur] (hd : g.Discipline) (hz : g.zone ≠ .bank)
include hd hz

theorem pumps_pivot (hk : k ∈ g.recipe.keys) : g.recipe.pivot k ∉ pumps g := by
  intro h
  have hs := hd.pump hz _ h.1 h.2
  exact hf.in_ne_out h.1 (hf.row _ hk).out_mem (by simp [Recipe.pivot, hs])

theorem pumps_frame : Frame g (pumps g) where
  proj {w} hw := by
    have e : g.recipe.proj w = w :=
      Recipe.proj_of_pivot_zero _ fun k hk => by
        by_contra h
        exact pumps_pivot hf hd hz hk (hw (Finsupp.mem_support_iff.mpr h))
    rwa [e]
  harmonic {w i n} hw hn he := by
    have hs : w.support ⊆ g.ins := fun _ h => (hw h).1
    have hi := hf.single_mem (hs.trans subset_union_left) hn he
    rcases mem_union.mp hi with h | h
    · -- Nonempty strong input set; thus split
      have hne : w ≠ 0 := fun e =>
        hn (hf.single_eq_zero (by rw [← he, e, Recipe.proj_zero]))
      obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hne
      have hd' := hd.pump hz _ (hs hj) (hw hj).2
      apply hw
      rw [hf.proj_inj_split hd' hs (support_single h) he]
      simp [Far.single, hn]
    · obtain ⟨k, hk, _, hr⟩ := hf.requires_row hs h hn he
      -- The whole row is covered, so would use even a weak input.
      obtain ⟨j, hj⟩ := hd.row_weak hz k hk
      have hx := (hw (hr ((row g k).leaf_mem j))).2
      exact (Bool.false_ne_true (hj.symm.trans hx)).elim

end

variable [Epoch]

theorem Frame.reads [Cur] {g : Gate} {S : Set Addr} {c : Cell} {w : Word} {q : Charge}
    (hf : Frame g S) (hs : Reads c w q) (he : recipe c = g.recipe)
    (hw : Supported S w) : Supported S (word c q) := by
  rcases hs.kind with h | ⟨i, n, hn, h⟩
  · rw [h, he]
    exact hf.proj hw
  · have hp := hs.proj; rw [he, h] at hp
    rw [h]
    exact supported_single (hf.harmonic hw hn hp) _

variable [Kit]
variable {g : ℋ Gate} {i j k : ℋ Addr} {M : Mixer g} {c : ℋ Cell}
  {q₁ q₂ q₃ : ℋ Charge} {x : ℋ (X 4)}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.GateRoot.recipe_eq (hc : GateRoot c g) : Ev (recipe c = g.recipe) := by
  evt [hc.vertex, hc.board.get] with he h
  rw [recipe, he]
  exact congrArg Gate.recipe h

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.GateRoot.strong (hc : GateRoot c g) (i : ℋ Addr) :
    Ev (c.strong i = (g.consumes i).strong) := by
  evt [hc.vertex, hc.board.get] with he h
  simp [Cell.strong, he, h]

abbrev Mixer.Framed (M : Mixer g) := Ev (Frame g M.active)

namespace Spill

variable (hs : Spill c (M.lit c) x q₁ q₂ q₃) (hc : GateRoot c g)
include hs hc

theorem active : Ev (Supported M.active (word c q₁ + word c q₂)) := by
  refine Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr fun hi => ?_
  exact (hs.glows hi).2.1.congr (hc.name (hc.in_ports (hs.slot hi)))

variable (hf : M.Framed)
include hf

theorem merged : Ev (Supported M.active (word c q₃)) := by
  evt [hf, hs.sum, hc.recipe_eq, hs.active hc] with hf hs he hw
  exact hf.reads hs he hw

theorem on (hn : Ev (g.recipe.coeff (residual c q₁ q₂ q₃) k ≠ 0)) : M.On (g.recipe.pivot k) := by
  evt [hn, hs.active hc, hs.merged hc hf] with hn hw hv
  exact (hw.sub hv) (g.recipe.coeff_ne_zero.mp hn)

end Spill

theorem Mixer.Ok.saturated [GatePatches] [GateInterfaces]
    (hm : M.Ok) (hc : GateRoot c g) (hf : M.Framed) :
    Saturated (M.lit c) c := by
  intro x l r s hs i hi
  have hx := hs.here
  have he : Slot g i := hc.in_ports (by evt [hs.joins.res.support hx, hi] with h hi; exact h hi)
  have ha : M.On i := by evt [hs.merged hc hf, hi] with h hi; exact h hi
  exact hm.lit_center hc (hc.has he) (ha.congr ((hc.name he).mono Eq.symm))
    hx (hm.spill hc hs).1

/-! ## Tiny arcs -/

/-- A phase error suitable for exponentiation: power small and itself an arc. -/
structure Tiny (f : ℋ (ℝ → ℝ)) : Prop where
  plot : K.Plot .arc f
  fine (t : ℋ ℝ) : dom t → K.Fine 0 (f t)

namespace Tiny
open scoped Est

omit [Epoch] [Kit]

variable {f g : ℋ (ℝ → ℝ)}

theorem congr (hf : Tiny f) (he : ∀ t : ℋ ℝ, dom t → Ev (f t = g t)) : Tiny g :=
  ⟨hf.plot.congr he, fun t ht => (hf.fine t ht).congr (he t ht)⟩

theorem zero : Tiny 0 := ⟨Plot.zero, fun _ _ => Fine.zero⟩

theorem add (hf : Tiny f) (hg : Tiny g) : Tiny (fun t => f t + g t) :=
  ⟨hf.plot.add hg.plot, fun t ht => (hf.fine t ht).add (hg.fine t ht)⟩

theorem scale (hf : Tiny f) {b : ℋ ℝ} (hb : K.Bd 0 b) : Tiny (fun t => b * f t) where
  plot := by
    have hp := (Plot.const hb.modt).mul hf.plot
    exact hp
  fine t ht := by
    have := (hf.fine t ht).smul hb
    exact this

theorem phase {b : ℋ ℝ} (hf : Tiny (fun t => f t - b)) :
    K.Plot .arc (fun t => Carrier.cis (f t)) :=
  (plot_phase hf.plot hf.fine).congr fun _ _ => by evt []; rw [Carrier.cis, mul_comm]

theorem hsum {I : Type} {s : ℋ (Finset I)} {f : ℋ (I → ℝ → ℝ)}
    (hs : K.Bd 0 (s.card : ℋ ℝ)) (hf : ∀ i : ℋ I, Ev (i ∈ s) → Tiny (f i)) :
    Tiny (fun t => ∑ i ∈ s, f i t) where
  plot := Plot.hsum hs fun i hi => (hf i hi).plot
  fine t ht := by
    by_cases he : Ev s.Nonempty
    · obtain ⟨i, hi⟩ := Ev.exists_iff.mp
        (show Ev (∃ i ∈ s, ∀ j ∈ s, ‖f j t‖ ≤ ‖f i t‖) from by
          evt [he] with he; exact Finset.exists_max_image s (fun i => ‖f i t‖) he)
      obtain ⟨b, hb, h⟩ := ((hf i (by evt [hi] with hi; exact hi.1)).fine t ht).exists_bd
      refine fine_iff.mpr ⟨b, hb, Bd.hsum_zero hs fun j hj => h.mono_left ?_⟩
      evt [hi, hj] with hi hj
      exact hi.2 j hj
    · apply Fine.zero.congr
      evt [Ev.not_iff.mpr he] with h
      simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem of_tag {f : ℋ (ℝ → ℝ)} {b : ℋ ℝ} (hf : K.Plot .arc f)
    (hs : ∀ t : ℋ ℝ, dom t → K.Fine 0 (f t + t * b)) :
    Tiny (fun t => f t + t * b) := by
  -- Moderation for the linear coefficient is automatic from t = 1.
  have ht : dom 1 := by unfold dom; est
  have hm : K.Modt b := ((hs _ ht).bd.modt.sub (hf.modt ht)).congr (by evt []; simp)
  exact ⟨hf.add ((K.plot_id _).mul (Plot.const hm)), hs⟩

end Tiny

variable {h : ℋ (Leap (X 4))} {R : Rule}

local notation "W" => (residual c q₁ q₂ q₃)

theorem Merge.coeff (hm : Merge q₁ q₂ q₃ x) :
    K.Bd 0 (g.recipe.coeff W k : ℋ ℝ) := by
  have bound (q : ℋ Charge) (hq : Token q) :
      K.Bd 0 (word c q (g.recipe.pivot k) : ℋ ℝ) :=
    (FarGeo.word_short hq c.vertex).coeff _
  apply (((bound _ hm.inl.token).add (bound _ hm.inr.token)).sub (bound _ hm.res.token)).mono_left
  evt []
  rw [Recipe.coeff_pivot]
  split <;> simp [residual, abs_sub_comm]

namespace Rule

section
omit [Kit]
variable [Cur] (R : Rule) (c : Cell) (h : Leap (X 4))

/-- Increment of the adjusted phase across a leap. -/
def delta (w : Word) (t : ℝ) :=
  R.adjusted c h w t - R.adjusted c (.still h.x) w 0

def deltaHom (t : ℝ) : Word →+ ℝ where
  toFun w := R.delta c h w t
  map_zero' := by simp [delta, adjusted, omegaWord]
  map_add' := by
    intro w v
    simp only [delta, adjusted, omegaWord, eval_add, mul_add]
    abel

theorem expand (w : Word) (g : Gate) (he : g.recipe.proj w = 0) (t : ℝ) :
    ∑ k ∈ g.recipe.keys, (g.recipe.coeff w k : ℝ) * R.delta c h (row g k).rel t =
      R.delta c h w t := by
  have e := congrArg (R.deltaHom c h t) (Recipe.kernel_eq he)
  rw [map_sum] at e
  simp only [map_zsmul, zsmul_eq_mul] at e
  exact e.symm

omit [Epoch] [Cur] in
theorem eval_rel (r : Row) (f : Addr → ℝ) : eval f r.rel = r.blend f := by
  simp only [Row.rel, Row.leaves, eval_sub, eval_sum, eval_single, one_smul, Row.blend]

theorem delta_rel (r : Row) (t : ℝ) :
    R.delta c h r.rel t = GateRoot.actual c r (h.path t) - GateRoot.actual c r h.x +
      t * R.omegaWord c h.x r.rel := by
  simp only [delta, adjusted, Leap.still, eval_rel, GateRoot.actual_blend, zero_mul, add_zero]
  exact add_sub_right_comm ..

end
end Rule

/-- Summing in row coordinates. Only need control on active pivots. -/
theorem Spill.plot_phase (hs : Spill c (M.lit c) h.x q₁ q₂ q₃)
    (hc : GateRoot c g) (hf : M.Framed)
    (hp : ∀ k : ℋ Addr, Key g k → M.On (g.recipe.pivot k) →
      Tiny (R.delta c h (row g k).rel)) :
    K.Plot .arc (fun t => Carrier.cis (R.adjusted c h W t)) := by
  have pp : Tiny (fun t => ∑ k ∈ g.recipe.keys,
      (g.recipe.coeff W k : ℝ) * R.delta c h (row g k).rel t) := by
    apply Tiny.hsum hc.valid.keys
    intro k hk
    by_cases hz : Ev (g.recipe.coeff W k = 0)
    · exact Tiny.zero.congr fun _ _ => by evt [hz] with hz; simp [hz]
    · exact (hp k hk (hs.on hc hf (Ev.not_iff.mpr hz))).scale hs.joins.coeff
  have pd : Tiny (R.delta c h W) := by
    apply pp.congr
    intro t _
    evt [hs.sum, hc.recipe_eq] with hsum he
    exact R.expand c h W g (he ▸ hsum.kernel) t
  exact Tiny.phase (b := R.adjusted c (.still h.x) W 0) pd

/-! ## Ideal mismatch -/

variable {y : ℝ}

local notation "U" => (wide g c)

theorem Key.here (hk : Key g k) : Fifth.Gate.RowAt g (row g k) := by
  evt [hk] with hk
  exact ⟨_, hk, rfl⟩

theorem Cruise.error (hh : Cruise c y h) (hy : a ≤ y)
    {F : ℋ (X 4 → ℝ)} (hf : ∀ x : ℋ (X 4), Here c x → K.Sym a (-0.99) F x) :
    Tiny (fun t => F (h.path t) - F h.x) := by
  have hb := (hf _ hh.base).kval
  have hp := (hh.euler.mono hy).fixed fun x hx => hf x (hh.base.nudge le_rfl hx)
  refine ⟨hp.sub (Plot.const hb.modt), fun t ht => ?_⟩
  exact ((hf _ (hh.base.nudge hy (hh.euler.fine ht))).kval.sub hb).fine (by norm_num)

/-- Ideal phase plus tag has power-small increment across the leap. -/
def Cheap (R : Rule) (c : ℋ Cell) (g : ℋ Gate) (h : ℋ (Leap (X 4))) (k : ℋ Addr) :=
  ∀ t : ℋ ℝ, dom t → K.Fine 0
    (g.mismatch k (wide g c (h.path t)) - g.mismatch k (wide g c h.x) +
      t * R.omegaWord c h.x (row g k).rel)

theorem Cheap.tiny [GatePatches] [GateInterfaces] (hp : Cheap R c g h k) (hc : GateRoot c g)
    (hh : Cruise c y h) (hy : a ≤ y) (hb : K.Bd 0 (U h.x)) (hk : Key g k) :
    Tiny (R.delta c h (row g k).rel) := by
  have hw := (hc.wiggle hy hh).mono (sub_nonneg.mpr hy)
  have p : K.Plot .arc (fun t => g.mismatch k (U (h.path t)) - g.mismatch k (U h.x)) := by
    apply Plot.sub _ (Plot.const (hc.valid.mismatch_sym hk.here hc.valid.chirp hb).kval.modt)
    apply hw.fixed (f := g.mismatch k) (b := χ)
    intro x hx
    apply hc.valid.mismatch_sym hk.here hc.valid.chirp
    change K.Fine 0 (x - U h.x) at hx
    vdom [hx, hb]
  obtain ⟨n, e⟩ := hc.mismatch hk.here
  apply ((hh.error hy e).add (Tiny.of_tag p hp)).congr
  intro t _
  evt []
  rw [Rule.delta_rel]
  have combine (A B a b C v : ℝ) :
      (A - a - C) - (B - b - C) + (a - b + v) = A - B + v := by abel
  exact combine ..

namespace Mixer

/-- Complete validity criterion. Compatibility needed only on rows with active pivot. -/
structure Valid (M : Mixer g) : Prop extends M.Ok where
  frame : M.Framed
  steady {i : ℋ Addr} : Slot g i → K.StableFreq (M.ω i)
  twist {k : ℋ Addr} : Key g k → M.On (g.recipe.pivot k) →
    K.TwistRow (row g k) g.label g.chirp M.d M.ω

namespace Valid

variable (hm : M.Valid) (hc : GateRoot c g)
include hm hc

section
variable [GatePatches] [GateInterfaces]

theorem frequency (hi : Slot g i) (hx : Here c x) (hb : K.Bd 0 (U x)) :
    K.Fine 0
      ((M.rule c).freq (c.port i) ((c.tube (c.port i)).labels x) - M.ω i (pin g i (U x))) := by
  have he := hc.name hi
  have hn : K.Bd (-0.99) (band c (c.port i) x - pin g i (U x)) :=
    (hc.band_close (hc.has hi) hx).congr (by evt [he] with e; rw [e])
  have hs := (hm.steady hi).fine _ _ ((hc.pins hi).bd hb) (hn.fine (by norm_num))
  apply hs.congr
  change Ev (_ = M.ω (c.slot (c.port i)) (band c (c.port i) x) - _)
  evt [he] with e
  rw [e]

/-- The actual tag may use the ideal width projections. -/
theorem tag (hk : Key g k) (hx : Here c x) (hb : K.Bd 0 (U x)) :
    K.Fine 0 ((M.rule c).omegaWord c x (row g k).rel -
      (row g k).blend (fun i => M.ω i (pin g i (U x)))) := by
  have ht := hc.valid.on_blend hk.here (P := K.Fine 0) Fine.congr Fine.sub
    (f := fun i => (M.rule c).freq (c.port i) ((c.tube (c.port i)).labels x) - M.ω i (pin g i (U x)))
    (fun _ hi => hm.frequency hc hi hx hb)
  apply ht.congr
  evt []
  rw [Rule.omegaWord, Rule.eval_rel, Row.blend_sub]

/-- Thus in `Cheap` it suffices to have the ideal twist: one may
also use the straight shifted argument in place of the leap path here,
since that error too is power-small (ample precision in motion aim). -/
theorem cheap (hx : Here c h.x) (hb : K.Bd 0 (U h.x)) (ha : Aims (h.map U) M.d)
    (hk : Key g k) (hp : M.On (g.recipe.pivot k)) : Cheap (M.rule c) c g h k := by
  intro t ht
  have hd : K.Bd 0 (t • M.d) :=
    (hm.fine.smul ht).bd.mono (neg_nonpos.mpr (sub_nonneg.mpr hm.le))
  have hn : K.Bd (-0.4) (U (h.path t) - (U h.x + t • M.d)) :=
    (ha t ht).bd.congr (by evt []; rw [sub_add_eq_sub_sub]; rfl)
  have hm₁ : K.Fine 0 (g.mismatch k (U (h.path t)) - g.mismatch k (U h.x + t • M.d)) :=
    (hc.mismatch_near hk.here (hb.add hd) (by norm_num) hn).fine (by
      have : Ladder := inferInstance
      price)
  have hm₂ := hm.twist hk hp _ hb t ht
  have hm₃ := (hm.tag hc hk hx hb).smul ht
  apply ((hm₁.add hm₂).add hm₃).congr
  evt []
  rw [smul_sub, smul_eq_mul, smul_eq_mul]
  have combine (a b c u v : ℝ) :
      (a - b) + ((b - c) + u) + (v - u) = a - c + v := by abel
  exact combine ..

/-- Gate twist rule verified, for the joint induction. -/
theorem works : (M.rule c).Works (M.gate c) c where
  ok := hc.ok
  floor := hm.toOk.floor hc
  stable := hm.toOk.stable
  saturated := hm.toOk.saturated hc hm.frame
  lane hh _ hp _ hl := hm.toOk.lane hc hh hp hl
  perturb hh _ := hm.toOk.perturb hc hh
  bridge hp hl := hm.toOk.bridge hc hp hl
  merger hh _ _ _ hs := by
    change Spill c (M.lit c) _ _ _ _ at hs
    obtain ⟨hb, i, hi⟩ := hm.toOk.spill hc hs
    have ha := Shift.center hc hh.ok hi hb
    have hu := hb.mono (neg_nonpos.mpr hm.nonneg)
    exact hs.plot_phase hc hm.frame fun k hk hp =>
      (hm.cheap hc hh.base hu ha hk hp).tiny hc hh.toCruise hm.le hu hk

end

theorem load {u : ℋ (ℝ → Feed)}
    (hu : ∀ t : ℋ ℝ, dom t → disk c 0.051 (u t))
    (ht : ∀ i : ℋ Addr, In g i → K.TrTwists (pin g i M.d) (M.ω i) (fun t => u t i))
    (hl : ∀ t : ℋ ℝ, dom t → ∀ i : ℋ Addr, In g i → ∀ (n : ℋ ℤ) (w : ℋ (X 3)),
      ¬ K.Negl (u t i n w) → M.Mark i w) :
    (M.rule c).Load c u := by
  intro p hp hi
  have h := hc.input.mp hi
  exact hm.toOk.read hc.board hp (.all rfl) h.slot (fun t e => hu t e _ hi)
    (hm.steady h.slot) (ht _ h) (fun t e => hl t e _ h)

end Valid

variable {d : ℋ (X 4)} {ω : ℋ (Addr → X 3 → ℝ)}

theorem same_twist (he : Ev (row g j = row g k))
    (ht : K.TwistRow (row g k) g.label g.chirp d ω) :
    K.TwistRow (row g j) g.label g.chirp d ω := by
  intro x hx t hp
  apply (ht x hx t hp).congr
  evt [he] with h
  rw [h]

theorem relay_shift (hr : RelayLink g k i) (hs : ShiftRow g k d ω) : ShiftGate g d ω where
  twist hj := same_twist (by
    evt [hr.relay, hj] with hr hj
    exact hr.only _ ⟨_, hj, rfl⟩) hs.twist
  stable := hs.stable

theorem Ok.row (hm : M.Ok) (hg : OnBoard g) (hk : Key g k)
    (hu : Ev (M.active = (crew g k : Set Addr))) (hs : ShiftRow g k M.d M.ω) :
    M.Valid where
  toOk := hm
  frame := by
    evt [hk, hu, hg.valid.clear.wf, hg.valid.clear.uniform] with hk hu hf hi
    rw [hu]
    exact crew_frame hf hi hk
  steady := hs.stable
  twist hj hp := same_twist (by
    evt [hk, hj, hp, hu, hg.valid.clear.wf] with hk hj hp hu hf
    rw [hu] at hp
    rw [hf.crew_pivot hj hk hp]) hs.twist

/-- Default aperture radius and policy (not localized). -/
def basic (g : ℋ Gate) (y : ℝ) (d : ℋ (X 4)) (ω : ℋ (Addr → X 3 → ℝ))
    (active : ℋ (Set Addr)) : Mixer g :=
  ⟨y, 0, d, ω, active, False⟩

theorem basic_ok (hy : a ≤ y) (ht : y ≤ 0.051)
    (hd : K.Fine (y - a) d) (S : ℋ (Set Addr)) :
    (basic g y d ω S).Ok := ⟨hy, ht, le_rfl, sub_nonneg.mpr hy, hd, False.elim⟩

theorem basic_valid (hy : a ≤ y) (ht : y ≤ 0.051)
    (hd : K.Fine (y - a) d) (hs : ShiftGate g d ω) :
    (basic g y d ω Set.univ).Valid where
  toOk := basic_ok hy ht hd _
  frame := .all Frame.univ
  steady := hs.stable
  twist hk _ := hs.twist hk

theorem mark {S : ℋ (Set Addr)} (hi : Ev (i ∈ S)) {w : ℋ (X 3)} (hb : K.Bd 0 w) :
    (basic g y d ω S).Mark i w :=
  ⟨hi, show K.Bd (-0) w by simpa⟩

/-- Loading via input twists in the basic case with all slots active. -/
theorem Valid.load_full (hm : (basic g y d ω Set.univ).Valid) (hc : GateRoot c g)
    {u : ℋ (ℝ → Feed)} (hu : ∀ t : ℋ ℝ, dom t → disk c 0.051 (u t))
    (ht : ∀ i : ℋ Addr, In g i → K.TrTwists (pin g i d) (ω i) (fun t => u t i)) :
    ((basic g y d ω Set.univ).rule c).Load c u :=
  hm.load hc hu ht fun t hp i hi n w hw =>
    mark (by evt []; trivial) (tight (hu t hp i (hc.input.mpr hi)) n w hw).2

end Mixer

/-! ## Free motion: strong slots and slow phases -/

namespace free

theorem bank (hc : GateRoot c g) (hz : Ev (g.zone = .bank))
    (hk : Key g k) (hb : K.Bd 0 (U h.x)) (hw : Wiggle 0 (h.map U)) (hr : R.Quiet) :
    Cheap R c g h k := by
  intro t ht
  obtain ⟨b, hb', he⟩ := (hw.fine ht).exists_bd
  have he' : K.Bd (-b) (U (h.path t) - U h.x) := he
  have hl := width_lip
    (fun hx => (hc.valid.mismatch_sym hk.here (hc.valid.slow hz) hx).drift)
    hb (neg_nonpos.mpr hb'.le) he'
  apply (hl.fine (d := 0) (by price)).congr
  evt [hr.omega c h.x] with e
  rw [e, Pi.zero_apply, mul_zero, add_zero]
  rfl

theorem exists_gate (ho : Ev c.Ok) (hg : GateScene c) :
    ∃ g : ℋ Gate, GateRoot c g := by
  have he : Ev (∃ g ∈ layout, c.vertex = .gate g.addr) := by
    evt [ho, hg] with ho hg
    obtain ⟨hl, a, hv⟩ := hg
    change board.HasPiece ⟨c.vertex, c.leg⟩ at ho
    rw [hv, hl] at ho
    change a ∈ (Multiset.map Gate.addr layout).toFinset at ho
    obtain ⟨g, mg, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp ho)
    exact ⟨_, mg, hv⟩
  obtain ⟨g, h⟩ := Ev.exists_iff.mp he
  exact ⟨@g, Ev.and_iff.mp h |>.1, Ev.and_iff.mp h |>.2, hg.interaction⟩

/-- For the Plant reduction. Outside bank the active set just consists of the
pump slots, with *no* active pivots. Inside bank, all active, and the slow
chirps let us run the rule freely (without a shift constraint on motion). -/
theorem pump [GatePatches] [GateInterfaces] : Pump := by
  classical
  intro c y ho hg hy
  obtain ⟨g, hc⟩ := exists_gate ho hg
  let S : ℋ (Set Addr) := if g.zone = .bank then Set.univ else pumps g
  let M := Mixer.basic g y 0 0 S
  have hm : M.Ok := Mixer.basic_ok hy.1 hy.2.1 Fine.zero _
  have hf : M.Framed := by
    evt [hc.valid.clear.wf, hc.valid.discipline] with h d
    change Frame g (if _ then _ else _)
    split
    · exact Frame.univ
    · exact pumps_frame h d ‹_›
  refine ⟨M.lit c, works ho hy hm.stable (hm.saturated hc hf) ?_, ?_⟩
  · intro h hh _ _ _ hs
    have hb := (hm.spill hc hs).1.mono (neg_nonpos.mpr hm.nonneg)
    apply hs.plot_phase hc hf
    intro k hk hp
    apply Cheap.tiny _ hc hh hy.1 hb hk
    refine bank hc ?_ hk hb ((hc.wiggle hy.1 hh).mono (sub_nonneg.mpr hy.1)) quiet
    evt [hk, hp, hc.valid.clear.wf, hc.valid.discipline] with hk hp h d
    by_contra e
    exact pumps_pivot h d e hk (by simpa [M, Mixer.basic, S, e] using hp)
  · intro p hp hi h w hw
    refine ⟨hp.vertex, ?_, ?_⟩
    · evt [hc.input.mp hi, h, hc.strong (c.slot p)] with hi h e
      show c.slot p ∈ S
      unfold S
      split
      · trivial
      · exact ⟨hi, e ▸ h⟩
    · exact (hp.vertex.up hw).mono (show (0 : ℝ) ≤ -0 by simp)

end free
end Twist
end

/-! ## Full gate -/

open scoped Accelerate
open Fifth Scale Cell Twist

variable [Epoch] [Kit] [GatePatches] [GateInterfaces]
  {g : ℋ Gate} {c : ℋ Cell} {y : ℝ}
  {d : ℋ (X 4)} {ω : ℋ (Addr → X 3 → ℝ)} {i : ℋ Addr}

namespace GateMoves

variable {f : ℋ (ℝ → LF)} {u : ℋ (ℝ → Feed)} (h : GateMoves y g f u d ω)
include h

local notation "M" => (Mixer.basic g y d ω Set.univ)

theorem valid : (M).Valid := Mixer.basic_valid h.range.1 h.le h.fine h.shifts

theorem board : OnBoard g := by
  obtain ⟨_, ht⟩ := h.data _ dom_zero
  exact ht.gate

theorem regime (hc : OverGate c g) : 1.1 * z ≤ y ∨ Ev c.zone.Supply := by
  rcases h.range.2 with hz | hs
  · exact .inl hz
  right
  evt [hc.zone, hs] with e hs
  rwa [e]

theorem slow {P : Policy} : ((M).rule c).Slow P c f :=
  Rule.slow h.range.1 h.lf h.plot

theorem gate (hc : GateRoot c g) : ((M).rule c).Install ((M).gate c) c f where
  toWorks := h.valid.works hc
  slow := h.slow
  pels := by
    rcases h.regime hc.over with hz | hs
    · exact h.valid.toOk.gate_pels hc rfl hz
    · exact Rule.pels_supply hs

theorem leg (hc : GateLeg c g i) (hy : Floor c y) :
    ((M).rule c).Install ((M).leg c) c f where
  toWorks := h.valid.toOk.leg_works hc.leg hc.ok hy
  slow := h.slow
  pels := by
    rcases h.regime hc.over with hz | hs
    · exact Mixer.leg_pels hc.leg hc.has rfl hy hz
    · exact Rule.pels_supply hs

variable [PriceCells]

/-- Full induction for the unpriced inputs; covers also the leg. -/
theorem run {P : Policy} (ho : OverGate c g)
    (hc : ((M).rule c).Install P c f) (r : ℋ FieldTag) :
    ((M).rule c).Complete P c (fun t => c.run (f t) (g.unprice (u t)) r) := by
  have hr : GateRoot c.root g := ⟨ho.gate, ho.vertex, Ev.all rfl⟩
  have hl : ∀ t : ℋ ℝ, dom t → Running c 0.051 (f t) (g.unprice (u t)) := by
    intro t ht
    obtain ⟨_, hd⟩ := h.data t ht
    exact gate_running ho hd
  refine hc.run (h.gate hr) hl ?_ r
  exact h.valid.load_full hr (fun t ht => (hl t ht).disk_input)
    fun i hi => (h.inputs hi).smul (h.board.consumes hi).core_raw.modt

variable (j : ℋ ℤ)

theorem gate_run (r : ℋ FieldTag) :
    let G : ℋ Cell := .gate g j
    ((M).rule G).Complete ((M).gate G) G (fun t => G.run (f t) (g.unprice (u t)) r) :=
  have hc := GateRoot.cell h.board j
  h.run hc.over (h.gate hc) r

theorem leg_run (hc : GateLeg c g i) (hy : Floor c y) (r : ℋ FieldTag) :
    ((M).rule c).Complete ((M).leg c) c (fun t => c.run (f t) (g.unprice (u t)) r) :=
  h.run hc.over (h.leg hc hy) r

theorem twist_launch (hi : Slot g i) : K.TrTwists (pin g i d) (ω i)
    (fun t => launch (f t) g j (g.unprice (u t)) i) :=
  h.valid.toOk.local_twists (GateRoot.cell h.board j) hi (h.gate_run j .act)

theorem twist_step {y₀ : ℝ} {T B : ℋ (X 3 → X 3)}
    (hr : Receipt g i y₀ T B) : K.TrTwists (T (pin g i d)) (fun w => ω i (B w))
      (fun t => step (f t) g j (g.unprice (u t)) i) :=
  have hc := GateLeg.flight h.board hr.out j
  have hy := hr.floor hc (hr.range h.board h.range) h.le
  h.valid.toOk.far_twists hc hr (h.leg_run hc hy .act)

theorem law : GateTwistLaw y g f u d ω j where
  twist_launch := h.twist_launch j
  twist_step := h.twist_step j
  twist_priced hi := (h.twist_step j (.link hi)).smul (h.board.sends hi).core_priced.modt
  gate_plot r {x} hx := by
    have h := h.valid.toOk.gate_plot (GateRoot.cell h.board j) id
      (h.gate_run j r).slow hx
    exact h
  gate_extra r {x} hx ho {v} hv hp := by
    have h := h.valid.toOk.extra (GateRoot.cell h.board j) id
      (h.gate_run j r).slow hx ho hv hp
    exact h
  leg_plot hy r {i} hi {b} hb {x} := by
    intro _ hx
    have hz : z ≤ y := by have : Ladder := inferInstance; price
    have hc := (GateRoot.cell h.board j).sail hi
    exact h.valid.toOk.leg_plot hc hz (h.leg_run hc (.high hz h.le) r).slow hx hb

end GateMoves

/-! ### Cap recovery -/

namespace Twist

variable {τ : ℋ (X 4)} {v : ℋ (X 3)}

structure Tangent (y : ℝ) (τ d : ℋ (X 4)) : Prop where
  fine : K.Fine y d
  dot : Ev (dotProduct τ d = 0)

theorem Tangent.zero : Tangent y τ 0 := ⟨Fine.zero, Ev.all (by simp)⟩

theorem speed (hg : OnBoard g) (hi : Slot g i) (hd : K.Fine y d) :
    K.Fine y (pin g i d) := ((GateRoot.cell hg 0).pins hi).fine hd

theorem tangent (hs : ScreenOK g τ) (hg : OnBoard g) (hi : Slot g i) (hv : K.Fine y v) :
    ∃ d : ℋ (X 4), Tangent y τ d ∧ Ev (pin g i d = v) :=
  let ⟨_, hd, ht, he⟩ := hs.lift hg.valid hi hv
  ⟨_, ⟨hd, ht⟩, he⟩

theorem Turn.tangent {T B : ℋ (X 3 → X 3)} (ht : Turn T B) (hs : ScreenOK g τ)
    (hg : OnBoard g) (hi : Slot g i) (hv : K.Fine y v) :
    ∃ d : ℋ (X 4), Tangent y τ d ∧ Ev (T (pin g i d) = v) := by
  obtain ⟨w, hw, e⟩ := ht.lift hv
  obtain ⟨d, hd, he⟩ := Twist.tangent hs hg hi hw
  exact ⟨_, hd, by evt [e, he]; rwa [he]⟩

/-- Off center, one tangent vector can serve for all relevant slots:
there is at most one such slot. -/
theorem tangent_extra (hs : ScreenOK g τ) (hg : OnBoard g) {x : ℋ (X 4)}
    (ho : ¬ K.Bd 0 x) (hd : K.Fine y d) :
    ∃ d' : ℋ (X 4), Tangent y τ d' ∧ ∀ i : ℋ Addr, Slot g i → K.Bd 0 (pin g i x) →
      Ev (pin g i d = pin g i d') := by
  by_cases h : ∃ i : ℋ Addr, Slot g i ∧ K.Bd 0 (pin g i x)
  · obtain ⟨i, hi, hx⟩ := h
    obtain ⟨d', hd', e⟩ := tangent hs hg hi (speed hg hi hd)
    refine ⟨_, hd', fun j hj hy => ?_⟩
    have he : Ev (i = j) := by
      by_contra hn
      exact ho ((GateRoot.cell hg 0).two hi hj (Ev.not_iff.mpr hn) hx hy)
    evt [e, he]
    rw [← he, e]
  · exact ⟨_, Tangent.zero, fun _ hi hx => (h ⟨_, hi, hx⟩).elim⟩

variable {p : ℝ} {f : ℋ LF} {u : ℋ Feed}

theorem lf (h : StepData y p g f u) : LFGood y 1.001 f :=
  h.lf.mono le_rfl le_rfl (by norm_num)

/-- Setup to recover caps. -/
structure GlideScene (y : ℝ) (g : ℋ Gate) (f : ℋ LF) (u : ℋ Feed) (τ : ℋ (X 4)) : Prop where
  data : ∃ p, StepData y p g f u
  range : TwistRange g y
  glide : Glide (y - a) g τ

namespace GlideScene

variable (h : GlideScene y g f u τ)
include h

/-- Apply gate result (twisting with zero frequencies) in tangent directions. -/
theorem moves (hd : Tangent (y - a) τ d) :
    GateMoves y g (fun _ => f) (fun _ => u) d 0 := by
  obtain ⟨_, hu⟩ := h.data
  refine ⟨hu.cap, h.range, fun _ _ => ⟨_, hu.core_top⟩, fun _ _ => lf hu,
    low_constant h.range.1 hu.lf, hd.fine, h.glide.shift hd.fine hd.dot, ?_⟩
  intro i hi
  exact (hu.input hi).trTwists (sub_nonneg.mpr h.range.1)
    (speed hu.gate (In.slot hi) hd.fine)

theorem board : OnBoard g := h.data.elim fun _ hu => hu.gate

theorem trace {T B : ℋ (X 3 → X 3)} {s : ℋ HTrace} {b c : ℝ}
    (ht : Turn T B) (hi : Slot g i)
    (hp : ∀ d : ℋ (X 4), Tangent (y - a) τ d →
      K.TrTwists (T (pin g i d)) 0 (fun _ => s))
    (hs : Safe b c s) : Safe (y - a) c s := by
  apply hs.of_trTwists (sub_nonneg.mpr h.range.1)
  intro v hv
  obtain ⟨_, hd, e⟩ := ht.tangent h.glide.toScreenOK h.board hi hv
  exact (hp _ hd).vel e

variable [PriceCells] (j : ℋ ℤ)

theorem gate_plot (r : ℋ FieldTag) {x : ℋ (X 4)} (hx : Here (Cell.gate g j) x)
    (hd : K.Fine (y - a) d) (hp : K.Bd 0 (minkWidth g j x) → Ev (dotProduct τ d = 0)) :
    K.Plot .arc (fun t => LFRun g f u (Cell.gate g j) r (minkMove g j x (t • d))) := by
  by_cases hb : K.Bd 0 (minkWidth g j x)
  · exact ((h.moves ⟨hd, hp hb⟩).law j).gate_plot r hx
  obtain ⟨_, ht, he⟩ := tangent_extra h.glide.toScreenOK h.board hb hd
  exact ((h.moves ht).law j).gate_extra r hx hb hd he

theorem law : GateCapLaw y g f u τ j where
  cap_launch hi :=
    h.trace .refl hi fun _ hd => (h.moves hd).twist_launch j hi
  cap_step hr :=
    h.trace (hr.turn h.board) hr.out.slot fun _ hd => (h.moves hd).twist_step j hr
  cap_priced hi :=
    have hr := Receipt.link hi
    h.trace (hr.turn h.board) hr.out.slot fun _ hd => ((h.moves hd).law j).twist_priced hi
  gate_plot r {x} hx _ hd hp := h.gate_plot j r hx hd hp
  gate_cap r := by
    refine (GateRoot.cell h.board j).cap ?_ h.range.1 ?_
    · exact ((h.moves .zero).gate_run j r).coarse dom_zero Token.low
    · intro x hx ho d hd
      exact h.gate_plot j r hx hd fun hb => (ho hb).elim
  leg_cap hy r {i} hi := by
    have hc := (GateRoot.cell h.board j).sail hi
    have hz : z ≤ y := by have : Ladder := inferInstance; price
    have hm := h.moves .zero
    refine hc.cap ?_ hz ?_
    · exact (hm.leg_run hc (.high hz hm.le) r).coarse dom_zero Token.low
    · intro x hx v b hv hb
      obtain ⟨d, hd, e⟩ := tangent h.glide.toScreenOK h.board hi hv
      apply (((h.moves hd).law j).leg_plot hy r hi hb hx).congr
      intro t _
      evt [e]
      rw [← e]

end GlideScene

theorem gateTwist [PriceCells] : GateTwist where
  law h := h.law
  cap {_ _ _ _ _} h hr {_} ht := GlideScene.law ⟨⟨_, h⟩, hr, ht⟩

end Twist

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
