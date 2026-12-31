module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Rule
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawClock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BLogicAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Linking effective-kernel grammars

Continuing the DSL (see `Core`, `Rule` and references there).
Here are basic tools for splicing grammars and using the
resulting stack. In particular we bridge to the positive-degree
WKB solver's `Logic.Master`.

* `Link.trans`: can chain across cuts.
* `Sound.master`: descend to master grammar on the sliced
  profiles given closure under means; in particular
  `Sound.master_of_link` if linked to a terminal grammar.
* `Sheet.normal_before` etc.: tools to reduce grammar closure
  to generators by linearity.
* `Pivot`: step for disjoint, oscillating atoms, with its ticket
  bookkeeping. In particular insert into a ticket theory and
  obtain link on counted grammars.
* `GroundTheory.raise`: insert clocks in a terminal theory.

For solver operations supported on some axes: if we want to check
an operation belonging to a packet, mapping fields of a particular
axis, they can already be lowered there because they are free of
all clocks in the preceding cut. See `Link.of_free` etc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL

set_option autoImplicit false

@[expose] public section

noncomputable section

open Hull ZoomCalc

variable [Zoom]
variable {α β σ ρ : Type} {ι : α → Type}

section Clocks

variable [LinearOrder α] [Finite α] [∀ a, Finite (ι a)]
variable {s t u : Set α} {D : Set (MI σ)} {G H J : Grammar σ β ι ρ}
variable {d : MI σ} {f : Sheet β ι ρ}

namespace Sheet

def mean (a : α) (f : Sheet β ι ρ) : Sheet β ι ρ :=
  fun b => Clocks.mean a (f b)

def Free (s : Set α) (f : Sheet β ι ρ) : Prop := ∀ b, Clocks.Free s (f b)

omit [Finite α] [∀ a, Finite (ι a)] in
theorem Free.mono (h : f.Free t) (hs : s ⊆ t) : f.Free s := fun b => (h b).mono hs

theorem before_eq_iff : before s f = f ↔ f.Free s :=
  ⟨fun e b => Clocks.before_eq_iff.mp (congrFun e b),
    fun h => funext fun b => Clocks.before_eq_iff.mpr (h b)⟩

theorem Free.before_eq (h : f.Free s) : before s f = f := before_eq_iff.mpr h

theorem free_before (s) (f : Sheet β ι ρ) : (before s f).Free s :=
  fun _ => Clocks.free_before _ _

theorem before_before_left (hs : IsLowerSet s) (h : s ⊆ t) (f : Sheet β ι ρ) :
    before t (before s f) = before t f :=
  funext fun _ => Clocks.before_before_left hs h _

@[simp] theorem before_empty (f : Sheet β ι ρ) : before ∅ f = f :=
  funext fun _ => Clocks.before_empty _

theorem before_insert {a : α} (f : Sheet β ι ρ) (h : s ⊆ Set.Iio a) :
    before (insert a s) f = mean a (before s f) :=
  funext fun _ => Clocks.before_insert _ h

theorem proj_eq (a) (f : Sheet β ι ρ) :
    proj a f = before (Set.Iio a) f - before (Set.Iic a) f :=
  funext fun _ => Clocks.proj_eq ..

theorem proj_eq_iff (a) (f : Sheet β ι ρ) :
    proj a f = f ↔ ∀ b, Clocks.Only a (f b) :=
  ⟨fun e b => Clocks.proj_eq_iff.mp (congrFun e b),
    fun h => funext fun b => Clocks.proj_eq_iff.mpr (h b)⟩

theorem gather_before (s) (F : β × (ρ → K) → Clocks ι × K4 → KC) :
    gather (fun c => Clocks.before s (F c)) = before s (gather F) := by
  funext b ⟨θ, v, x⟩
  exact Clocks.before_congr (fun _ _ => rfl)

theorem gather_proj (a) (F : β × (ρ → K) → Clocks ι × K4 → KC) :
    gather (fun c => Clocks.proj a (F c)) = proj a (gather F) := by
  funext b ⟨θ, v, x⟩
  exact Clocks.proj_congr (fun _ _ => rfl)

end Sheet

open Sheet

omit [Zoom] [Finite α] in
private theorem nested (hs : IsLowerSet s) (ht : IsLowerSet t) :
    s ⊆ t ∨ t ⊆ s := by
  by_cases h : s ⊆ t
  · left; exact h
  right
  obtain ⟨x, hx, hn⟩ := Set.not_subset.mp h
  intro y hy
  exact hs (le_of_not_ge fun l => hn (ht l hy)) hx

theorem Sound.link_refl (h : Sound D s G) : Link D s s G G where
  sub := .rfl
  lift _ hf := hf
  lower hd hf := by rw [before_eq_iff.mpr (h.free hd hf)]; exact hf
  before _ l r hd hf := by rw [r.antisymm l, before_eq_iff.mpr (h.free hd hf)]; exact hf

theorem Link.trans (h : Link D s t G H) (k : Link D t u H J) (ht : IsLowerSet t) :
    Link D s u G J where
  sub := h.sub.trans k.sub
  lift hd hf := h.lift hd (k.lift hd hf)
  lower hd hf := by
    rw [← before_before_left ht k.sub]
    exact k.lower hd (h.lower hd hf)
  before low l r hd hf := by
    rcases nested low ht with j | j
    · exact h.before low l j hd hf
    rw [← before_before_left ht j]
    exact h.lift hd (k.before low j r hd (h.lower hd hf))

theorem Link.of_free (h : Link D s t G H) (hd : d ∈ D) (hf : G d f) (fr : f.Free t) :
    H d f := by
  rw [← fr.before_eq]
  exact h.lower hd hf

theorem Link.mem_iff (h : Link D s t G H) (k : Sound D t H) (hd : d ∈ D) :
    H d f ↔ G d f ∧ f.Free t :=
  ⟨fun hf => ⟨h.lift hd hf, k.free hd hf⟩, fun ⟨hf, fr⟩ => h.of_free hd hf fr⟩

theorem Link.sliced_lift (h : Link D s t G H) {F} (hd : d ∈ D) (hf : H.sliced d F) :
    G.sliced d F := h.lift hd hf

theorem Link.sliced_lower (h : Link D s t G H) {F} (hd : d ∈ D) (hf : G.sliced d F) :
    H.sliced d (fun c => Clocks.before t (F c)) := by
  rw [Grammar.sliced, gather_before]
  exact h.lower hd hf

theorem Link.sliced_of_free (h : Link D s t G H) {F} (hd : d ∈ D) (hf : G.sliced d F)
    (fr : ∀ c, Clocks.Free t (F c)) : H.sliced d F := by
  have := h.sliced_lower hd hf
  rwa [funext (fun c => (fr c).before_eq)] at this

theorem Link.ok_lift (h : Link D s t G H) {F} (hd : d ∈ D)
    (hf : Logic.OK H.sliced d F) : Logic.OK G.sliced d F :=
  fun i j => h.sliced_lift hd (hf i j)

theorem Link.ok_lower (h : Link D s t G H) {F} (hd : d ∈ D)
    (hf : Logic.OK G.sliced d F) :
    Logic.OK H.sliced d (fun c => Clocks.before t (F c)) := by
  intro i j
  simp only [Clocks.before_apply_apply]
  exact h.sliced_lower hd (hf i j)

theorem Link.ok_of_free (h : Link D s t G H) {F} (hd : d ∈ D)
    (hf : Logic.OK G.sliced d F) (fr : ∀ c, Clocks.Free t (F c)) :
    Logic.OK H.sliced d F := by
  have := h.ok_lower hd hf
  rwa [funext (fun c => (fr c).before_eq)] at this

variable {w : ℝ}

omit [LinearOrder α] [Finite α] [∀ a, Finite (ι a)] in
theorem Sheet.uniform_slice (hf : ∀ b, UniformZ w (f b)) (c) :
    UniformZ w (f.slice c) where
  lifts := (hf _).lifts.comp (LiftsOn.id.fst.pair ((LiftsOn.const c.2).pair LiftsOn.id.snd)) (by
    intro _ _; trivial)
  hol z _ h d := by
    refine (hf c.1).hol (z.1, c.2, z.2) (h.fst.pair ((Arc.const c.2).pair h.snd)) ?_
    intro t ht
    have := d ht
    rw [disc_prod] at this
    rw [disc_prod, disc_prod]
    exact ⟨this.1, mem_disc_self, this.2⟩

omit [LinearOrder α] [Finite α] [∀ a, Finite (ι a)] in
theorem Alg.sliced_lim (h : Alg D G) {v F} (hd : d ∈ D)
    (hv : ∀ k, G.sliced d (v k)) (hf : Convs v F) :
    G.sliced d F :=
  (h.stable hd).lim (F := fun k => gather (v k))
    (fun _ p _ => (hf p).mono fun _ hk _ _ => hk _ _) hv

theorem Sound.master (h : Sound D s G)
    (hu : ∀ ⦃d f⦄, d ∈ D → G d f → ∀ b, UniformZ w (f b))
    (hb : ∀ ⦃t d f⦄, IsLowerSet t → d ∈ D → G d f → G d (before t f)) :
    Logic.Master D G.sliced w where
  down := h.down
  uniform hd hf := uniform_slice (hu hd hf)
  zero hd := (h.stable hd).zero
  one := h.one
  half := h.coeffs.const _
  neg hd hf := (h.stable hd).neg hf
  add hd hf hg := (h.stable hd).add hf hg
  mul hd hf hg := h.mul hd hf hg
  dx hd hf i := h.dx hd hf i
  mean hd hf := by
    rw [Grammar.sliced, gather_before]
    exact hb isLowerSet_univ hd hf
  proj hd hf a := by
    rw [Grammar.sliced, gather_proj, proj_eq]
    exact (h.stable hd).sub (hb (isLowerSet_Iio _) hd hf) (hb (isLowerSet_Iic _) hd hf)
  lim hd hv hf := h.sliced_lim hd hv hf

theorem Sound.master_of_link (h : Sound D s G)
    (hu : ∀ ⦃d f⦄, d ∈ D → G d f → ∀ b, UniformZ w (f b))
    (k : Link D s Set.univ G H) :
    Logic.Master D G.sliced w := by
  refine h.master hu ?_
  intro t d f ht hd hf
  rcases nested ht h.cut with l | l
  · have fr : f.Free s := h.free hd hf
    rwa [(fr.mono l).before_eq]
  · exact k.before ht l (Set.subset_univ _) hd hf

end Clocks

section Normal

variable [Finite α] [∀ a, Finite (ι a)] [Finite ρ]

namespace Sheet

omit [Finite α] [∀ a, Finite (ι a)] [Finite ρ] in
theorem dx_joint (i : Fin 4) (f : Sheet β ι ρ) :
    dx i f = fun b z => difZ (f b) z (0, 0, Pi.single i 1) := by
  funext b ⟨θ, v, x⟩
  unfold dx
  apply difZ_congr_line
  exact Filter.Eventually.of_forall (fun _ => by simp)

theorem normalOn_dx [HullTheory] {P : Sheet β ι ρ → Prop} {w : ℝ} (s : Stable P)
    (hu : ∀ f, P f → ∀ b, UniformZ w (f b)) (i) :
    NormalOn P (dx i) :=
  (s.normalOn_difZ _ hu).congr fun _ _ => (dx_joint _ _).symm

variable [LinearOrder α] [HullTheory] [IntegrationTheory]

theorem normal_mean (a : α) :
    IsNormal (mean a : Sheet β ι ρ → Sheet β ι ρ) := by
  let u : Site ι ρ × Clock (ι a) → Site ι ρ :=
    fun p => (Function.update p.1.1 a p.2, p.1.2)
  have hu : Lifts u := by
    have h := LiftsOn.id (A := Site ι ρ × Clock (ι a)) (U := Set.univ)
    refine LiftsOn.pair (LiftsOn.pi fun i => ?_) h.fst.snd
    by_cases e : i = a
    · subst i
      simpa only [Function.update_self] using h.snd
    · simpa only [Function.update_of_ne e] using h.fst.fst.apply i
  exact (normal_integral unitZ).seq (normal_pull id (fun _ => hu))

theorem normal_before (s : Set α) :
    IsNormal (before s : Sheet β ι ρ → Sheet β ι ρ) := by
  induction s using Clocks.setInduction with
  | empty => exact isNormal_id.congr fun _ _ => (before_empty _).symm
  | insertMax _ _ ha ih =>
    exact ((normal_mean _).seq ih).congr fun _ _ => (before_insert _ ha).symm

theorem normal_proj (a : α) :
    IsNormal (proj a : Sheet β ι ρ → Sheet β ι ρ) :=
  ((normal_before _).sub (normal_before _)).congr fun _ _ => (proj_eq _ _).symm

theorem stable_free (s : Set α) :
    Stable (fun f : Sheet β ι ρ => Good f ∧ f.Free s) :=
  (stable_good.comap_eq (normal_before s) isNormal_id).congr
    fun _ => and_congr_right (fun _ => before_eq_iff)

end Sheet

/-! ## Raising a terminal theory -/

variable [HullTheory]

theorem normal_inert :
    IsNormal (Ground.inert : Ground β ρ → Sheet β ι ρ) :=
  normal_pull id (fun _ => LiftsOn.id.snd)

theorem normal_rest :
    IsNormal (Sheet.rest : Sheet β ι ρ → Ground β ρ) :=
  normal_pull id (fun _ => (LiftsOn.const 0).pair LiftsOn.id)

theorem GroundGrammar.stable_raise {G : GroundGrammar σ β ρ} {d}
    (h : Stable (G d)) :
    Stable (G.raise (ι := ι) d) := by
  have hd : Stable (fun f : Sheet β ι ρ => Good f ∧ f.rest.inert = f) :=
    stable_good.comap_eq (normal_inert.seq normal_rest) isNormal_id
  refine (hd.comap h (normal_rest.on hd)).congr ?_
  intro f
  constructor
  · rintro ⟨⟨-, e⟩, hf⟩
    exact ⟨_, hf, e⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨normal_inert.good (h.good hg), rfl⟩, hg⟩

variable [LinearOrder α]
variable {C : Type} [LinearOrder C] {N : ℕ} {p : C → Palette β ρ} {D : Set (MI σ)}
variable {G : Ticket C N → GroundGrammar σ β ρ}

theorem GroundTheory.raise (h : GroundTheory D p G) :
    Theory D Set.univ (fun i => (p i).edges (ι := ι))
      (fun t => (G t).raise) where
  sound t := {
    cut := isLowerSet_univ
    down := (h.alg t).down
    stable hd := GroundGrammar.stable_raise ((h.alg t).stable hd)
    one := ⟨_, (h.alg t).one, rfl⟩
    mul hd hf hg := by
      obtain ⟨_, hf, rfl⟩ := hf
      obtain ⟨_, hg, rfl⟩ := hg
      exact ⟨_, (h.alg t).mul hd hf hg, rfl⟩
    free _ hf b := by
      obtain ⟨_, -, rfl⟩ := hf
      exact fun _ _ _ _ _ => rfl
    dx hd hf i := by
      obtain ⟨_, hf, rfl⟩ := hf
      exact ⟨_, h.dx hd hf i, rfl⟩ }
  mono le hd hf := by
    obtain ⟨_, hf, rfl⟩ := hf
    exact ⟨_, h.mono le hd hf, rfl⟩
  edge en ho hd hf := by
    obtain ⟨_, hm, rfl⟩ := ho
    obtain ⟨_, hf, rfl⟩ := hf
    exact ⟨_, h.edge en hm hd hf, rfl⟩

end Normal

/-! ## Pivot

Here's an insertion rule for a grammar stack, to be used in
particular at chirp packets. Suppose we already have a theory on
the slower side. We want one here (respecting all earlier edges),
with a link to the slower one on the counted grammars.

In addition to the old grammar we'll have oscillating atoms, or
**hot atoms**, in one of some disjoint supports (think of multiple
wings). Each support has a color. Crucially we'll only need hot
atoms at tickets where their color is **active**. In application
we'll be able to use the slow-side operations at the active ticket,
including unlimited motion in that color, to build them. They'll
be included in our new grammar by using a count of that color.

Old edges on these atoms will satisfy a transmission with no ticket
change. Multiplication with the old grammar only needs to work if
its ticket is strictly smaller. (This helps if there's some bandwidth
loss incurred, paid for by ticket difference.)
-/

set_option genSizeOf false in
set_option genInjectivity false in
/-- Pivot data. `U` is a suffix of colors including the current ones,
`T` the slow-side grammar. `I` indexes wings, `A` gives hot atoms. -/
structure Pivot (C I : Type) (N : ℕ) (σ β : Type) (ι : α → Type) (ρ : Type) where
  w : MI σ → C → ℕ
  U : Set C
  color : I → C
  T : Ticket C N → Grammar σ β ι ρ
  A : I → Ticket C N → Grammar σ β ι ρ

namespace Pivot

open Sheet Ticket

variable {C I : Type} {N : ℕ}
variable (p : Pivot C I N σ β ι ρ)

/-- Refilling the suffix. -/
def even (t : Ticket C N) (d : MI σ) : Ticket C N := refill t p.U (p.w d)

/-- A count available. -/
def Pay (i : I) (d : MI σ) : Prop := 0 < p.w d (p.color i)

variable [LinearOrder C]

/-- Spending it. -/
def odd (i : I) (t : Ticket C N) (d : MI σ) : Ticket C N :=
  step (p.even t d) (p.color i)

/-- Joining atoms at one ticket. -/
def blend (i : I) (q : Ticket C N) (d : MI σ) :=
  Hull (fun f => p.T q d f ∨ p.A i q d f)

/-- Atoms for the new grammar. -/
def row (t : Ticket C N) (d : MI σ) (f : Sheet β ι ρ) : Prop :=
  p.T (p.even t d) d f ∨
    ∃ i : I, p.Pay i d ∧ p.A i (p.odd i t d) d f

/-- The new grammar. -/
def mix (t : Ticket C N) : Grammar σ β ι ρ :=
  fun d => Hull (p.row t d)

/-- Its counted version. -/
abbrev fast : Grammar σ β ι ρ := counted p.w p.mix

variable [LinearOrder α] [Finite α] [∀ a, Finite (ι a)]

/-- The obligations, for cuts `s` to `u`. `E` are the earlier edges.
`W` is some regularity width (to use the differentiation operator). -/
structure Valid (D : Set (MI σ)) (s u : Set α)
    (E : C → Set (Sheet β ι ρ → Sheet β ι ρ)) (W : ℝ) : Prop where
  counts : Counts D N p.w
  suffix_U : IsUpperSet p.U
  current (i) : p.color i ∈ p.U
  cut : IsLowerSet s
  sub : s ⊆ u
  theory : Theory D u E p.T
  normal {j op} : op ∈ E j → IsNormal op
  earlier {j op} : op ∈ E j → j ∉ p.U

  uniform_T {q d f} : d ∈ D → p.T q d f → ∀ b, UniformZ W (f b)
  uniform_A {i q d f} : Active q (p.color i) → d ∈ D → p.A i q d f → ∀ b, UniformZ W (f b)
  free_A {i q d f} : Active q (p.color i) → d ∈ D → p.A i q d f → f.Free s
  osc_A {i q d f} : Active q (p.color i) → d ∈ D → p.A i q d f → before u f = 0
  mono_A {i q r d f} : Active q (p.color i) → Active r (p.color i) → q ≤ r →
    d ∈ D → p.A i q d f → p.A i r d f
  mul_self {i q d e f g} : Active q (p.color i) →
    d + e ∈ D → p.A i q d f → p.A i q e g → p.blend i q (d + e) (f * g)
  mul_T {i q r d e f g} : Active q (p.color i) → r < q →
    d + e ∈ D → p.T r d f → p.A i q e g → p.blend i q (d + e) (f * g)
  mul_other {i j q r d e f g} : i ≠ j → Active q (p.color i) → Active r (p.color j) →
    d + e ∈ D → p.A i q d f → p.A j r e g → f * g = 0
  dx_A {i q d f} : Active q (p.color i) →
    d ∈ D → p.A i q d f → ∀ k, p.blend i q d (Sheet.dx k f)
  edge_A {j op i q d f} : op ∈ E j → Active q (p.color i) →
    d ∈ D → p.A i q d f → p.blend i q d (op f)
  before_A {v i q d f} : IsLowerSet v → s ⊆ v → v ⊆ u → Active q (p.color i) →
    d ∈ D → p.A i q d f → p.blend i q d (before v f)

variable {p}
variable {i : I} {t t' : Ticket C N} {d e : MI σ}

section
omit [LinearOrder α] [Finite α] [∀ a, Finite (ι a)]

theorem odd_mono (l : t ≤ t') (w : p.w d ≤ p.w e) :
    p.odd i t d ≤ p.odd i t' e :=
  step_mono (refill_mono l w) _

omit [LinearOrder C] in
theorem even_fresh :
    p.even (fresh N (p.w d)) d = fresh N (p.w d) :=
  refill_fresh

theorem odd_fresh :
    p.odd i (fresh N (p.w d)) d = step (fresh N (p.w d)) (p.color i) := by
  rw [odd, even_fresh]

end

namespace Valid

variable {D : Set (MI σ)} {s u : Set α} {W : ℝ}
  {E : C → Set (Sheet β ι ρ → Sheet β ι ρ)}
  (h : p.Valid D s u E W) {f g : Sheet β ι ρ}

include h

theorem active (hd : d ∈ D) (pay : p.Pay i d) :
    Active (p.odd i t d) (p.color i) :=
  (refill_enabled_of_mem (h.current i) pay (h.counts.bound hd _)).active_step

theorem lift_even (hd : d ∈ D) (hf : p.T (p.even t d) d f) :
    p.mix t d f :=
  Hull.mem (.inl hf) (((h.theory.sound _).stable hd).good hf)

theorem lift_zero (hd : d ∈ D) (hf : p.T 0 d f) :
    p.mix 0 d f :=
  h.lift_even hd (h.theory.mono (fun _ => Fin.zero_le _) hd hf)

theorem of_A (hd : d ∈ D) (pay : p.Pay i d) (hf : p.A i (p.odd i t d) d f) :
    p.mix t d f :=
  Hull.mem (.inr ⟨i, pay, hf⟩) (fun _ => (h.uniform_A (h.active hd pay) hd hf _).lifts)

variable [Finite ρ] [HullTheory]

theorem of_blend (hd : d ∈ D) (pay : p.Pay i d) (hf : p.blend i (p.odd i t d) d f) :
    p.mix t d f := by
  refine Hull.elim hf stable ?_
  rintro f (hf|hf) -
  · exact h.lift_even hd (h.theory.mono (step_le _ _) hd hf)
  · exact h.of_A hd pay hf

theorem uniform (hd : d ∈ D) (hf : p.mix t d f) :
    ∀ b, UniformZ W (f b) := by
  refine Hull.elim hf (stable_uniform W) ?_
  rintro f (hf|⟨i, pay, hf⟩) -
  · exact h.uniform_T hd hf
  · exact h.uniform_A (h.active hd pay) hd hf

theorem mono (l : t ≤ t') (hd : d ∈ D) (hf : p.mix t d f) :
    p.mix t' d f := by
  refine Hull.elim hf stable ?_
  rintro f (hf|⟨i, pay, hf⟩) -
  · exact h.lift_even hd (h.theory.mono (refill_mono l le_rfl) hd hf)
  · exact h.of_A hd pay (h.mono_A (h.active hd pay) (h.active hd pay)
      (odd_mono l le_rfl) hd hf)

/-- Transport principle: if a normal map sends the old grammar into
the old grammar at the corresponding even tickets, it suffices on
hot atoms to work inside `blend`. -/
theorem map {U : Sheet β ι ρ → Sheet β ι ρ}
    (hd : d ∈ D) (l : t ≤ t')
    (hu : NormalOn (p.mix t d) U)
    (old : ∀ f, p.T (p.even t d) d f → p.T (p.even t' d) d (U f))
    (new : ∀ {i q}, p.Pay i d → Active q (p.color i) →
      ∀ f, p.A i q d f → p.blend i q d (U f))
    (hf : p.mix t d f) : p.mix t' d (U f) := by
  refine Hull.mapOn hf hu ?_
  rintro f (hf|⟨i, pay, hf⟩) -
  · exact h.lift_even hd (old _ hf)
  · exact h.mono l hd (h.of_blend hd pay (new pay (h.active hd pay) _ hf))

theorem edge {j op} (en : Enabled t j) (ho : op ∈ E j) (hd : d ∈ D)
    (hf : p.mix (step t j) d f) : p.mix t d (op f) := by
  have hj := h.earlier ho
  refine h.map hd (step_le _ _) ((h.normal ho).on stable) ?_
    (fun _ act _ => h.edge_A ho act hd) hf
  intro g hg
  exact h.theory.edge (refill_enabled_of_notMem hj en) ho hd
    (by rw [even, step_refill hj]; exact hg)

omit [Finite ρ] [HullTheory] in
/-- The old factor is placed strictly below the ticket for the product. -/
theorem even_lt_odd (hde : d + e ∈ D) (pay : p.Pay i e) :
    p.even t d < p.odd i t (d + e) :=
  refill_lt_step h.suffix_U (h.current i) (h.counts.left hde)
    (by rw [h.counts.add hde]; exact Nat.lt_add_of_pos_right pay) (h.counts.bound hde _)

theorem mixed (hde : d + e ∈ D) (pay : p.Pay i e)
    (hf : p.T (p.even t d) d f) (hg : p.A i (p.odd i t e) e g) :
    p.mix t (d + e) (f * g) := by
  have le := h.counts.right hde
  have pay' := lt_of_lt_of_le pay (le _)
  have he : e ∈ D := (h.theory.sound 0).down.mem hde (fun _ => Nat.le_add_left ..)
  exact h.of_blend hde (i := i) pay'
    (h.mul_T (h.active hde pay') (h.even_lt_odd hde pay) hde hf
      (h.mono_A (h.active he pay) (h.active hde pay') (odd_mono le_rfl le) he hg))

theorem mul (hde : d + e ∈ D)
    (hf : p.mix t d f) (hg : p.mix t e g) :
    p.mix t (d + e) (f * g) := by
  have hd : d ∈ D := (h.theory.sound 0).down.mem hde (fun _ => Nat.le_add_right ..)
  have he : e ∈ D := (h.theory.sound 0).down.mem hde (fun _ => Nat.le_add_left ..)
  have ld := h.counts.left hde
  have le := h.counts.right hde
  refine Hull.mul hf hg ?_
  rintro f g (hf|⟨i, pay, hf⟩) (hg|⟨j, pay', hg⟩) - -
  · exact h.lift_even hde ((h.theory.sound _).mul hde
      (h.theory.mono (refill_mono le_rfl ld) hd hf)
      (h.theory.mono (refill_mono le_rfl le) he hg))
  · exact h.mixed hde pay' hf hg
  · rw [mul_comm, add_comm]
    exact h.mixed (by rwa [add_comm]) pay hg hf
  · by_cases hij : i = j
    · subst j
      have pde : p.Pay i (d + e) := lt_of_lt_of_le pay (ld _)
      exact h.of_blend hde pde (h.mul_self (h.active hde pde) hde
        (h.mono_A (h.active hd pay) (h.active hde pde) (odd_mono le_rfl ld) hd hf)
        (h.mono_A (h.active he pay') (h.active hde pde) (odd_mono le_rfl le) he hg))
    · rw [h.mul_other hij (h.active hd pay) (h.active he pay') hde hf hg]
      exact Hull.zero

variable [IntegrationTheory]

/-- The faster grammar works for all earlier edges. -/
theorem theory_mix : Theory D s E p.mix where
  sound t := {
    down := (h.theory.sound 0).down
    stable _ := stable
    one := h.lift_even (h.theory.sound 0).down.zero (h.theory.sound _).one
    mul := h.mul
    cut := h.cut
    free hd hf := by
      refine (Hull.elim hf (stable_free s) ?_).2
      rintro f (hf|⟨i, pay, hf⟩) good
      · exact ⟨good, Free.mono ((h.theory.sound _).free hd hf) h.sub⟩
      · exact ⟨good, h.free_A (h.active hd pay) hd hf⟩
    dx hd hf k :=
      h.map hd le_rfl (normalOn_dx stable (fun _ => h.uniform hd) k)
        (fun _ hf => (h.theory.sound _).dx hd hf k)
        (fun _ act _ hf => h.dx_A act hd hf k) hf }
  mono := h.mono
  edge := h.edge

theorem lower (hd : d ∈ D) (hf : p.mix t d f) :
    p.T (p.even t d) d (before u f) := by
  refine Hull.mapElim hf ((h.theory.sound _).stable hd) (normal_before u) ?_
  rintro f (hf|⟨i, pay, hf⟩) -
  · rwa [Free.before_eq ((h.theory.sound _).free hd hf)]
  · rw [h.osc_A (h.active hd pay) hd hf]
    exact ((h.theory.sound _).stable hd).zero

theorem lower_top (hd : d ∈ D) (hf : p.mix t d f) :
    p.T ⊤ d (before u f) :=
  h.theory.mono le_top hd (h.lower hd hf)

theorem link : Link D s u p.fast (counted p.w p.T) where
  sub := h.sub
  lift hd hf := h.lift_even hd (by rw [even_fresh]; exact hf)
  lower hd hf := by
    have := h.lower hd hf
    rwa [even_fresh] at this
  before low l r hd hf := by
    refine h.map hd le_rfl ((normal_before _).on stable) ?_
      (fun _ act _ => h.before_A low l r act hd) hf
    intro _ hg
    rwa [(Free.mono ((h.theory.sound _).free hd hg) r).before_eq]

/-- After subtracting the mean only oscillating atoms are left.
One can impose support, regularity or profile conditions just there. -/
theorem spill (hd : d ∈ D) (hf : p.mix t d f) :
    Hull (fun F => ∃ i, p.Pay i d ∧ p.A i (p.odd i t d) d F)
      (f - before u f) := by
  refine Hull.map (T := fun x => x - before u x) hf (isNormal_id.sub (normal_before u)) ?_
  rintro f (hf|⟨i, pay, hf⟩) good
  · rw [Free.before_eq ((h.theory.sound _).free hd hf), sub_self]
    exact Hull.zero
  · rw [h.osc_A (h.active hd pay) hd hf, sub_zero]
    exact Hull.mem ⟨_, pay, hf⟩ good

omit [IntegrationTheory] in
theorem fast_blend (hd : d ∈ D) (pay : p.Pay i d)
    (hf : p.blend i (step (fresh N (p.w d)) (p.color i)) d f) :
    p.fast d f :=
  h.of_blend hd pay (by rwa [odd_fresh])

theorem fast_iff_osc (hd : d ∈ D) (hz : before u f = 0) :
    p.fast d f ↔ Hull (fun F => ∃ i, p.Pay i d ∧
      p.A i (step (fresh N (p.w d)) (p.color i)) d F) f := by
  simp only [← odd_fresh (p := p)]
  constructor
  · intro hf
    have := h.spill hd hf
    rwa [hz, sub_zero] at this
  · intro ho
    refine ho.elim stable ?_
    rintro g ⟨i, pay, hg⟩ -
    exact h.of_A hd pay hg

end Valid

omit [LinearOrder α] in
theorem fast_agree [Finite ρ] [HullTheory] {a b x}
    (old : Agree (counted p.w p.T d) a b x)
    (new : ∀ i, p.Pay i d →
      Agree (p.A i (step (fresh N (p.w d)) (p.color i)) d) a b x) :
    Agree (p.fast d) a b x := by
  intro f hf θ
  refine (Hull.elim hf (stable_eqAt ..) ?_).2
  rintro f (hf|⟨i, pay, hf⟩) good
  · rw [even_fresh] at hf
    exact ⟨good, old hf θ⟩
  · rw [odd_fresh] at hf
    exact ⟨good, new i pay hf θ⟩

end Pivot

/-! ## Extracting basis ring and modules -/

variable [LinearOrder α] [Finite α] [∀ a, Finite (ι a)] [Finite ρ] [HullTheory]
  {D : Set (MI σ)} {s : Set α} {G : Grammar σ β ι ρ} {w : ℝ}

theorem Sound.basisSet (h : Sound D s G)
    (hu : ∀ f, G 0 f → ∀ b, UniformZ w (f b)) :
    BasisSet G.base where
  toStable := (stable_good.comap (h.stable h.down.zero) normal_inert).congr fun _ =>
    ⟨And.right, fun hf => ⟨normal_rest.good ((h.stable h.down.zero).good hf), hf⟩⟩
  one := h.one
  mul hc hf := h.coeffs.mul hc hf
  dx hf i := h.dx h.down.zero hf i
  hol {f} hf b z := by
    have hh := (hu (Ground.inert f) hf b).hol (0, z)
    suffices hs : Hol (f b) (disc w z) by
      exact ⟨w, hs⟩
    intro _ ha hm
    refine hh ((Arc.const 0).pair ha) ?_
    rw [disc_prod]
    exact fun _ ht => ⟨mem_disc_self, hm ht⟩

omit [Finite α] [∀ a, Finite (ι a)] [Finite ρ] [HullTheory] in
theorem Sound.crew (h : Sound D s G) {d} (hd : d ∈ D)
    (hu : ∀ f, G d f → ∀ b, UniformZ w (f b)) :
    Crew G.base (G d) where
  toStable := h.stable hd
  mul hc hf := h.coeff_mul hd hc hf
  dx hf i := h.dx hd hf i
  hol hf b z := ⟨w, (hu _ hf b).hol z⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL
