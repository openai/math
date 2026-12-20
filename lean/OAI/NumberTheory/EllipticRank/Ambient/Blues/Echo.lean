module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Amplifier
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.LinePress

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open NSA HX Growth ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
namespace Run
variable (z : Run)

/-- Playing Pin. -/
abbrev Note := z.C.Pin ⊤ z.String

namespace Bench
variable {z} (b : z.Bench)

open scoped Classical in
/-- Any available mild reading of the pin. -/
def read (a : z.Note) : z.Via b.R z.String :=
  if h : ∃ f, b.Mild f ∧ z.C.act f b.a = a then h.choose else 0

lemma read_spec {f} (h : b.Mild f) :
    b.Mild (b.read (z.C.act f b.a)) ∧ z.C.act (b.read (z.C.act f b.a)) b.a = z.C.act f b.a :=
  by
    have ex : ∃ g, b.Mild g ∧ z.C.act g b.a = z.C.act f b.a := ⟨f,h,rfl⟩
    rw [read,dite_eq_left ex]
    exact ex.choose_spec

variable [PrismAPI]

/-- Color reading at a string pin. Read it with a mild listener if possible,
 taking the class in `Dye`. On axis pins (in range) we'll have listeners for sufficiently
 high benches (`axis_read`, `short_cube`), forcing this reading (`echo_spec`). -/
def echo (s : Slot) (a : z.Note) : b.Dye s :=
  b.paint s (b.dye (b.read a))

@[simp]
lemma echo_zero (s) : b.echo s 0 = 0 := by
  rw [echo,paint_zero]
  apply b.dye_soaked
  unfold read; split
  · next h => exact h.choose_spec.2
  · exact HX.act_zero_map _

lemma echo_mono {s t : Slot} (le : t ≤ s) {a a'}
    (h : b.echo s a = b.echo s a') : b.echo t a = b.echo t a' :=
  b.paint_eq.mpr (b.soaked_mono le (b.paint_eq.mp h))

lemma echo_tint_mono {s t : Slot} (le : t ≤ s) {a a' A}
    (h : b.echo s a' = b.tint s A (b.echo s a)) :
    b.echo t a' = b.tint t A (b.echo t a) := by
  simp only [echo,tint_paint,paint_eq] at h ⊢
  exact b.soaked_mono le h

variable [z.toPlayhouse.OffBook]

lemma echo_spec (s) {f} (h : b.Mild f) :
    b.echo s (z.C.act f b.a) = b.paint s (b.dye f) :=
  b.paint_match _ (b.read_spec h).1 h (b.read_spec h).2

lemma echo_diff (s) {f g} (h : b.Short f) (k : b.Short g) :
    b.echo s (z.C.act f b.a - z.C.act g b.a) =
      b.echo s (z.C.act f b.a) - b.echo s (z.C.act g b.a) := by
  obtain ⟨d,e⟩ := b.tight_diff (by trop only [z.facts]) h k
  rw [←HX.act_sub_map, b.echo_spec _ (b.mild h), b.echo_spec _ (b.mild k),
    b.echo_spec _ (b.tight_mono (by trop only [z.facts]) d), e, map_sub]

lemma echo_track (s) {x y A f} (ok : z.cfg.Pass x y A) (h : b.Short f) :
    b.echo s (z.C.act (z.base.track A) (z.C.act f b.a)) =
      b.tint s (z.cfg.vert A) (b.echo s (z.C.act f b.a)) := by
  obtain ⟨d,e⟩ := b.dye_track ok h
  rw [←HX.act_comp, b.echo_spec _ (b.mild h), b.echo_spec _ d, e, tint_paint]

end Bench

variable [PrismAPI] [z.toPlayhouse.OffBook]
open Filter

lemma axis_read {x} {a : z.Note} (ha : a ∈ₕ z.axis x) :
    ∀ᶠ b : z.Bench in atTop, ∃ g, z.Projects b.x (z.lot (z.cubeKey x)) g ∧
      z.C.act (z.pull.comp g) b.a = a := by
  obtain ⟨m,h,rfl⟩ := Zone.mem_image.mp ha
  filter_upwards [Bench.lot h] with b q
  obtain ⟨g,pr,e⟩ := q
  exact ⟨g,pr,by rw [HX.act_comp,e]⟩

variable {z} in
lemma Bench.short_cube (b : z.Bench) {x g} (hx : z.Size x)
    (pr : z.Projects b.x (z.lot (z.cubeKey x)) g) : b.Short (z.pull.comp g) :=
  b.short_spool pr (z.cube_print hx) (by rw [z.cube_width]; exact hx)

lemma axis_diff (s) {x} {a a' : z.Note} (hx : z.Size x) (ha : a ∈ₕ z.axis x)
    (ha' : a' ∈ₕ z.axis x) :
    ∀ᶠ b : z.Bench in atTop, b.echo s (a-a') = b.echo s a - b.echo s a' := by
  filter_upwards [z.axis_read ha, z.axis_read ha'] with b f g
  obtain ⟨_,f,rfl⟩ := f; obtain ⟨_,g,rfl⟩ := g
  exact b.echo_diff _ (b.short_cube hx f) (b.short_cube hx g)

lemma axis_plus (s) {x} {a a' : z.Note} (hx : z.Size x) (ha : a ∈ₕ z.axis x)
    (ha' : a' ∈ₕ z.axis x) :
    ∀ᶠ b : z.Bench in atTop, b.echo s (a+a') = b.echo s a + b.echo s a' := by
  filter_upwards [z.axis_diff s hx (Zone.add_mem _ ha ha') ha'] with b e
  rw [add_sub_cancel_right] at e
  exact (eq_sub_iff_add_eq.mp e).symm

lemma echo_track (s) {x y A} {a : z.Note} (ok : z.cfg.Pass x y A)
    (ha : a ∈ₕ z.axis x) :
    ∀ᶠ b : z.Bench in atTop, b.echo s (z.C.act (z.base.track A) a) =
      b.tint s (z.cfg.vert A) (b.echo s a) := by
  filter_upwards [z.axis_read ha] with b f
  obtain ⟨_,f,rfl⟩ := f
  exact b.echo_track _ ok (b.short_cube (z.width_size z.v ok.left) f)
