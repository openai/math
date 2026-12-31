module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Station
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Building a browser

A lens is a filter and relation through which some sample values converge
toward a target. We bind this filter with the seed filter to get a browser
filter. Raw arrays give a point in the browser when they eventually agree
with a witness admitting a link for which this lens applies. To allow full
ambient actions we permit a frame (row iso), held in the tag.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Node

open MeasureTheory ProbabilityTheory Filter Meters LMS
open scoped Topology SG

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]

open Raw
variable {P : Raw I C} {L : LabelCat C P.stack} [L.Law] {i : I}
variable {R : Printer P L}

variable {D : Ac.{0}} [Tensor D] [Rows D]

structure Lens (S : Station P L) (i : I) (F : RowFun L.cat D) (M : LMS D) extends
    (S.T i).Rel (M.pull F) where
  meet {A} {x y : S.T i A} {u v} : has x u → has y v → has (x ⊓ y) (u ⊓ v)
  base : Filter (P.Sample i)
  [neBot : base.NeBot]
  le : base ≤ ae (P.ν i)
  dist_sample {A} {x y : S.T i A} {u v} : has x u → has y v →
    Tendsto (fun e => dist ((S.D i).d.rep x e) ((S.D i).d.rep y e)) base (𝓝 (dist u v))
  gap_sample {A} {x y : S.T i A} {u v} : has x u → has y v →
    Tendsto (fun e => gap ((S.D i).d.rep x e) ((S.D i).d.rep y e)) base (𝓝 (gap u v))

attribute [instance] Lens.neBot

namespace Lens
variable {S : Station P L} {F : RowFun L.cat D} {M : LMS D} (d : Lens S i F M)

def filter : Filter (P.Ix i) := d.base.bind fun e => Filter.map (seed e) P.V.f

instance : d.filter.NeBot := by
  refine ⟨fun h => ?_⟩
  have : ∀ᶠ _j in d.filter, False := by simp [h]
  rw [filter, eventually_bind] at this
  obtain ⟨_, he⟩ := this.exists
  exact he.exists.choose_spec

theorem filter_le : d.filter ≤ P.big i :=
  fun _ h => eventually_bind.mpr (Eventually.of_forall fun e => seed_tendsto e h)

theorem passes {raw : P.Ix i → ℝ} {g : P.Sample i → ℝ} {r}
    (h : ∀ᵐ e ∂P.ν i, Tendsto (fun a => raw (seed e a)) P.V.f (𝓝 (g e)))
    (hg : Tendsto g d.base (𝓝 r)) : Tendsto raw d.filter (𝓝 r) := by
  intro s hs
  change ∀ᶠ j in d.filter, raw j ∈ s
  rw [filter, eventually_bind]
  filter_upwards [hg.eventually (eventually_eventually_nhds.mpr hs), h.filter_mono d.le]
    with e he he'
  exact he' he

/-- Tag: row representative, and frame **from** ambient. -/
structure Tag (S : Station P L) (F : RowFun L.cat D) (a : P.Table) (A : Row D) where
  row : Row L.cat
  ticket : S.reg.Rep a row
  frame : A.Iso (F.row row)

variable {a b : P.Table} {A B : Row D}

def Tag.after (k : Tag S F a A) (e : A.Iso B) : Tag S F a B :=
  ⟨k.row, k.ticket, e.symm.trans k.frame⟩

def Tag.mul (k : Tag S F a A) (l : Tag S F b B) :
    Tag S F (fun n => a n * b n) (A * B) :=
  ⟨_, S.reg.rep_mul k.ticket l.ticket, (k.frame.mul l.frame).trans (F.mulIso ..)⟩

def Sees (k : Tag S F a A) (x : P.Data i a) (u : M A) : Prop :=
  ∃ w z, (S.D i).Link k.ticket w z ∧
    d.has z (M.act k.frame u) ∧ ∀ᶠ j in d.filter, w j = x j

theorem sees_ref (k : Tag S F a A) : d.Sees k (fun j => j.ref _) 0 :=
  ⟨_, _, (S.D i).ref _, by rw [M.act_zero]; exact d.zero _, Eventually.of_forall fun _ => rfl⟩

namespace Sees
variable {d} {k : Tag S F a A} {x y : P.Data i a} {u v : M A}

theorem dist_tends (hx : d.Sees k x u) (hy : d.Sees k y v) :
    Tendsto (fun j => dist (x j) (y j)) d.filter (𝓝 (dist u v)) := by
  obtain ⟨w, _, h, p, g⟩ := hx
  obtain ⟨w', _, h', p', g'⟩ := hy
  rw [← M.dist_act k.frame]
  refine (d.passes (raw := fun j => dist (w j) (w' j))
    ((S.D i).sample_dist h h') (d.dist_sample p p')).congr' ?_
  filter_upwards [g, g'] with j hj hj' using congrArg₂ dist hj hj'

theorem gap_tends (hx : d.Sees k x u) (hy : d.Sees k y v) :
    Tendsto (fun j => gap (x j) (y j)) d.filter (𝓝 (gap u v)) := by
  obtain ⟨w, _, h, p, g⟩ := hx
  obtain ⟨w', _, h', p', g'⟩ := hy
  rw [← M.gap_act k.frame]
  refine (d.passes (raw := fun j => gap (w j) (w' j))
    (h.gap h') (d.gap_sample p p')).congr' ?_
  filter_upwards [g, g'] with j hj hj' using congrArg₂ gap hj hj'

theorem congr (hx : d.Sees k x u) (he : ∀ᶠ j in d.filter, x j = y j) : d.Sees k y u := by
  obtain ⟨_, _, h, p, g⟩ := hx
  exact ⟨_, _, h, p, g.mp (he.mono fun _ a b => b.trans a)⟩

theorem move (hx : d.Sees k x u) (t : ℝ) :
    d.Sees k (fun j => shift (x j) t) (shift u t) := by
  obtain ⟨_, _, h, p, g⟩ := hx
  refine ⟨_, _, (S.D i).move h t, ?_, g.mono fun j hj => by rw [hj]⟩
  rw [M.act_shift]
  exact d.shift p t

theorem meet (hx : d.Sees k x u) (hy : d.Sees k y v) :
    d.Sees k (fun j => x j ⊓ y j) (u ⊓ v) := by
  obtain ⟨_, _, h, p, g⟩ := hx
  obtain ⟨_, _, h', p', g'⟩ := hy
  refine ⟨_, _, (S.D i).meet h h', ?_, ?_⟩
  · rw [M.act_inf]
    exact d.meet p p'
  · filter_upwards [g, g'] with j hj hj'
    rw [hj, hj']

theorem after (hx : d.Sees k x u) (e : A.Iso B) :
    d.Sees (k.after e) x (M.act e u) := by
  obtain ⟨_, _, h, p, g⟩ := hx
  refine ⟨_, _, h, ?_, g⟩
  unfold Tag.after
  simp only [M.act_trans, M.act_symm_act]
  exact p

theorem mul (hx : d.Sees k x u) {l : Tag S F b B} {y' v'} (hy : d.Sees l y' v') :
    d.Sees (k.mul l) (fun j => j.src.mul (x j) (y' j)) (M.mul u v') := by
  obtain ⟨_, _, h, p, g⟩ := hx
  obtain ⟨_, _, h', p', g'⟩ := hy
  refine ⟨_, _, (S.D i).mul h h', ?_, ?_⟩
  · unfold Tag.mul
    simp only [M.act_trans, M.act_mul]
    exact d.mul p p'
  · filter_upwards [g, g'] with j hj hj'
    rw [hj, hj']

end Sees

def Tag.here {A} (r : S.reg.Rep a A) : Tag S F a (F.row A) :=
  ⟨A, r, .refl _⟩

theorem sees_here {A} (r : S.reg.Rep a A) (x u) :
    d.Sees (.here r) x u ↔
      ∃ w z, (S.D i).Link r w z ∧ d.has z u ∧ ∀ᶠ j in d.filter, w j = x j := by
  simp only [Sees, Tag.here, M.act_refl]

theorem map_here {A B} {ra : S.reg.Rep a A} (rb : S.reg.Rep b B)
    {x u} (hx : d.Sees (.here ra) x u)
    (e : A.Iso B) {y : P.Data i b}
    (hy : ∀ᶠ j in d.filter, ∃ f, S.reg.Mark e j.n f ∧ j.src.act f (x j) = y j) :
    d.Sees (.here rb) y ((M.pull F).act e u) := by
  rw [sees_here] at hx ⊢
  obtain ⟨w, _, h, p, g⟩ := hx
  let v : P.Data i b := fun j => Classical.epsilon fun z =>
    ∃ f, S.reg.Mark e j.n f ∧ j.src.act f (w j) = z
  have he := (P.big_stage i).eventually (S.reg.ae_mark ra rb e)
  have hv : ∀ᶠ j in P.big i, ∃ f, S.reg.Mark e j.n f ∧ j.src.act f (w j) = v j := by
    filter_upwards [he] with j hj
    obtain ⟨f, hf, -⟩ := hj
    apply Classical.epsilon_spec
      (p := fun z : j.src (b j.n) => ∃ f, S.reg.Mark e j.n f ∧ j.src.act f (w j) = z)
    exact ⟨_, f, hf, rfl⟩
  refine ⟨v, _, (S.D i).act rb h e hv, d.act p e, ?_⟩
  filter_upwards [he.filter_mono d.filter_le, hv.filter_mono d.filter_le, hy, g]
    with j h₀ h₁ h₂ h₃
  obtain ⟨f, hf, hj⟩ := h₁
  obtain ⟨f', hf', hj'⟩ := h₂
  rw [← hj, ← hj', h₃, h₀.unique hf hf']

open Jensen

def flue : Flue.{0,0,0,0,0} (D := fun n => (P.K n).cat) d.filter Ix.n Ix.src M where
  Link := Tag S F
  Rel := d.Sees

/-- A lens suitable at an evaluation yields a browser. -/
def browser {B : LMS D} {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {fiber : Ω → LMS D}
    (loc : (S.T i).Rel (B.pull F)) (sec : B.Sections μ fiber) (e : Ω)
    (r : Lens S i F (fiber e))
    (h : ∀ {a A} {ra : S.reg.Rep a A} {x z y}, (S.D i).Link ra x z → loc.has z y →
      sec.Good y ∧ r.has z (sec.rep y e)) :
    S.world.Browser i loc sec e where
  filter := r.filter
  eventually hp := hp.eventually.filter_mono r.filter_le
  flue := r.flue
  ref := r.sees_ref
  dist := Sees.dist_tends
  gap := Sees.gap_tends
  shift := Sees.move
  inf := Sees.meet
  mul k l := ⟨Tag.mul k l, fun _ _ _ _ hx hy => Sees.mul hx hy⟩
  act k g := ⟨Tag.after k g, fun _ _ hx => Sees.after hx g⟩
  congr := Sees.congr
  old A := Tag.here (S.reg.old A)
  sensor s := Tag.here (S.reg.sensor s)
  rel_old x hx _ hy := by
    have p := S.report x hx
    obtain ⟨h₀, h₁⟩ := h p hy
    exact ⟨h₀, (r.sees_here ..).mpr ⟨_, _, p, h₁, Eventually.of_forall fun _ => rfl⟩⟩
  rel_take x hx _ hy := by
    have p := (S.D i).link_take x hx
    obtain ⟨h₀, h₁⟩ := h p hy
    exact ⟨h₀, (r.sees_here ..).mpr ⟨_, _, p, h₁, Eventually.of_forall fun _ => rfl⟩⟩
  sensorGate g hx hy := by
    refine r.map_here _ hx (L.sensorMap g) ?_
    filter_upwards [hy] with j hj
    obtain ⟨_, hg, hxy⟩ := hj
    exact ⟨_, S.reg.sensor_map g hg, hxy⟩
  sensorMul := by
    intro s t x y u v hx hy
    obtain ⟨_, _, h, p, g⟩ := (r.sees_here ..).mp hx
    obtain ⟨_, _, h', p', g'⟩ := (r.sees_here ..).mp hy
    apply (r.sees_here ..).mpr
    refine ⟨_, _, (S.D i).sensor_mul h h', r.act (r.mul p p') _, ?_⟩
    filter_upwards [g, g'] with j hj hj'
    rw [hj, hj']

end Lens
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Node
