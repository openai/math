module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Quarry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraHalo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Patch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Visible peeling in a detuning

A lemma of transfer from ordinary slot calculus to the cut data
used in the clean-ray estimates (see Hb4 and Ci).
Given a reader passing in the reference, the *same* reader
works in the detuning, jointly on a patch. Thus we can write
the phase into a face. The fact that we can read the same face
from *any* standard deeper seam in the tail lets us give it
peelers and use it for many crossings and aims.

* `Stencil` uses a reader `M` at a particular event `z`. Use it again
  at `v`, infinitesimally close to `z`, in the detuning (see `stencil`).
  We have regularity through 2J here.
* `Slot` includes another choice of seam j: standard,
  deeper than the reader's and suitable for peeling.
  On bud events like `v`, we can read at M *or on this seam*.
  Reason: detuned addresses can also be shifted from M to j,
  without changing the reading (`Shift`). The address we obtain
  on j is unique-on-branch: unique among those near the one we
  see in the reference (see `Deep.unique`). Thus
  every address near this one has the expected reading; we needn't
  check directly that it can be shifted back.
* `Ink`: we are given a sharp face at `v` (actually: its copy
  at any echo), displaying the phase, i.e. the function of the
  reader with suitable scaling and offset. Thus we also know
  the momentum relation.
  We can now extract a peeler at j.
* `Print`: includes that the ray inwards from the
  cut stays strictly within a smaller tube in the reference;
  hence every sufficiently deep seam is suitable. Can use to
  coordinate choices between faces (`PairPeels`).
* `Print.page`: take seams sufficiently deep in the reference
  also for using passage dynamics (box radius condition).
  Thus we also get a `Ticket`. The anchor is the echo of the ink
  (which needn't be standard), and we see the same sample through
  the reader and through the ticket.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.UPar

open Ultra Param Set Filter Bichar
open Hb hiding Phase
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ## Buds: nonstandard approach to a standard limit -/

abbrev Bud {E : Type*} [TopologicalSpace E] (x₀ x : Hy E) : Prop := NearStd YY x₀ x

namespace Bud
section
variable {E : Type*} [TopologicalSpace E] {x₀ x₁ x : Hy E}

lemma fiber (h : Bud x₀ x) : Ev (Tendsto @x (onFiber YY) (𝓝 x₀)) :=
  (fiber_near (h.std.map _)).mpr h.near

lemma make (s : Std YY x₀) (f : Ev (Tendsto @x (onFiber YY) (𝓝 x₀))) :
    Bud x₀ x :=
  ⟨s, (fiber_near (s.map _)).mp f⟩

lemma rename (h : Bud x₀ x) (e : Ev (x₀ = x₁)) : Bud x₁ x :=
  make (h.std.congr e) (filter_all _ => ¡e ▸ ¡(h.fiber))

end

lemma limit {E : Type*} [NormedAddCommGroup E] {x₀ x : Hy E} (h : Bud x₀ x) :
    Close .fine x x₀ := by
  simpa only [dist_eq_norm] using! h.close

lemma join {E : Type*} [NormedAddCommGroup E] {x₀ x y : Hy E} (h : Bud x₀ x)
    (c : Close .fine y x) : Bud x₀ y :=
  h.of_close (by simpa only [dist_eq_norm] using c.tiny)

lemma gt {x₀ x : Hy ℝ} (h : Bud x₀ x) (e : Ev (0 < x₀)) : Ev (0 < x) :=
  h.ev (.const (0 < ·)) (e.mono fun g => Ioi_mem_nhds g)

lemma lt {x₀ x y₀ y : Hy ℝ} (h : Bud x₀ x) (g : Bud y₀ y) (e : Ev (x₀ < y₀)) : Ev (x < y) :=
  (h.prod g).ev (.const (fun z : ℝ × ℝ => z.1 < z.2))
    (e.mono fun a => isOpen_lt continuous_fst continuous_snd |>.mem_nhds (x := (x₀, y₀)) a)

variable {a₀ a : Hy Address}

lemma x (h : Bud a₀ a) : Bud a₀.x a.x :=
  h.map_const Address.continuous_x

lemma i (h : Bud a₀ a) : Ev (a.i = a₀.i) :=
  h.ev (h.std.map fun b c => c.i = b.i) (.of_forall (Address.same_seam _))

lemma address (s : Std YY a₀) (g : Ev (a.i = a₀.i)) (m : Bud a₀.x a.x) : Bud a₀ a := by
  apply make s
  filter_upwards [s.fiber_eq, g.fiber YY, m.fiber] with _ e f x
  exact Address.tendsto_iff.mpr ⟨(e.and f).mono fun _ h => h.1 ▸ h.2, x⟩

end Bud

lemma ball {E : Type*} [NormedAddCommGroup E] {x : Hy E} (p : Hy (E → Prop))
    (h : ∀ y : Hy E, Close .fine y x → Ev (p y)) :
    ∃ ρ : Hy ℝ, Std YY ρ ∧ Ev (0 < ρ) ∧ Ev (∀ y, ‖y - x‖ ≤ ρ → p y) := by
  obtain ⟨ρ, s, g, j⟩ := OnPatch.of_ev (p := p) (x := x) (k := YY) h
  exact ⟨ρ, s, g, ev_forall.mpr fun y => ev_imp.mpr (j y)⟩

namespace Reel
variable (r : Reel)

def origin (e : End) (M : Reader) := M.address r.base r.P r.ref e
def select (e : End) (M : Reader) := M.address r.cell r.P r.g e

def slide (e : End) (j : ℤ) (a : Address) := a.shift r.base r.P r.ref e j
def pan (e : End) (j : ℤ) (a : Address) := a.shift r.cell r.P r.g e j

end Reel

/-! ## The stencil -/

structure Stencil (r : Hy Reel) (e : End) (M : Hy Reader) (z : Hy (V 4)) : Prop where
  reader : Std YY M
  center : Std YY z
  pass : Ev (M.Pass r.base r.P r.ref e z)
  within : Ev (M.within r.base r.P r.ref e (tube 0.1327))

variable {r : Hy Reel} {e : End} {M : Hy Reader} {z v : Hy (V 4)}
  {b₀ b : Hy Address}

lemma tube_interior (R : ℝ) : interior (tube R) = tube R := (open_tube R).interior_eq

lemma high_enough : Ev (1 ≤ 2 * J) := by upar

lemma probe {E : Type*} [TopologicalSpace E] {a x : Hy E} (h : Bud a x) :
    Ev (Tendsto (fun j => (j, (0 : ℝ), @x j)) (onFiber YY)
      ((onFiber YY) ×ˢ 𝓝 ((0 : ℝ), a))) :=
  h.fiber.mono fun g => tendsto_id.prodMk (tendsto_const_nhds.prodMk_nhds g)

namespace Stencil

variable [Scale] (h : Stencil r e M z) (g : SharpReel r)
include h g

lemma std_origin : Std YY (r.origin e M z) := by
  unfold Reel.origin
  ustd [g.std_base, g.std_ref, g.std_P, h.reader, h.center]

variable [CellAPI]

lemma plot : Ev (M.Plot e (2 * J) (onFiber YY)
    (fun _ : UIdx => fun _ : ℝ => r.cell) (fun _ => r.base) r.P
    (fun _ : UIdx => fun _ => r.g) (fun _ => r.ref) 0 (tube 0.1327) z) := by
  filter_upwards [g.cell_high, g.base_valid, g.plot, h.pass, h.within, high_enough]
    with _ c b reg p w m
  apply c.readerPlot m b _ p (by rwa [tube_interior])
  push_cast at reg ⊢
  exact reg

lemma stencil (nv : Bud z v) : Ev (M.Pass r.cell r.P r.g e v) := by
  apply (fiber_ev YY).mp
  filter_upwards [h.plot g, probe nv, g.std_P.fiber_eq, h.reader.fiber_eq] with i a t p m
  filter_upwards [t.eventually a.pass, p, m] with j s p m
  rwa [p, m]

lemma address (nv : Bud z v) : Bud (r.origin e M z) (r.select e M v) := by
  refine Bud.make (h.std_origin g) ?_
  filter_upwards [h.plot g, probe nv, g.std_P.fiber_eq, h.reader.fiber_eq] with i a t p m
  refine (a.address.comp t).congr' ?_
  filter_upwards [p, m] with j p m
  dsimp [Reel.select]
  rw [p, m]

lemma screen (nv : Bud z v) :
    Bud ((r.origin e M z).screen r.base r.P r.ref e) (r.screen e (r.select e M v)) := by
  refine Bud.make (by ustd [g.std_base, g.std_P, g.std_ref, h.std_origin g]) ?_
  filter_upwards [h.plot g, probe nv, g.std_P.fiber_eq, h.reader.fiber_eq] with i a t p m
  refine (a.screen.tendsto.comp t).congr' ?_
  filter_upwards [p, m] with j p m
  dsimp [Reel.screen, Reel.select]
  rw [p, m]

lemma direction (nv : Bud z v) :
    Bud ((r.origin e M z).direction r.base r.P r.ref e)
      ((r.select e M v).direction r.cell r.P r.g e) := by
  refine Bud.make (by ustd [g.std_base, g.std_P, g.std_ref, h.std_origin g]) ?_
  filter_upwards [h.plot g, probe nv, g.std_P.fiber_eq, h.reader.fiber_eq] with i a t p m
  refine (a.direction.tendsto.comp t).congr' ?_
  filter_upwards [p, m] with j p m
  dsimp [Reel.select]
  rw [p, m]

lemma invert (nv : Bud z v) (n : Bud (r.origin e M z) b) (a : Ev (r.event e b = v)) :
    Ev (b = r.select e M v) := by
  have d := Bud.lt ((n.x.prod (.refl (h.reader.map Reader.center))).map_const
      (continuous_fst.dist continuous_snd))
    (.refl (h.reader.map Reader.r)) (h.pass.mono Reader.Pass.near)
  exact filter_all _ => (¡(h.stencil g nv)).invert ¡(n.i) (¡d).le ¡a

omit g [CellAPI] [Scale] in
lemma mem : Ev (z ∈ tube 0.1327) := by
  filter_upwards [h.pass, h.within] with _ p w
  rw [← p.event]
  exact (w _ p.near.le).mem _ right_mem_uIcc

end Stencil

/-! ## Re-addressing deep -/

/-- A reference address at which one could peel the cut. -/
structure Deep (r : Hy Reel) (e : End) (b₀ : Hy Address) : Prop where
  std : Std YY b₀
  visible : Ev (b₀.Visible r.base r.P r.ref e)
  within : Ev (b₀.within r.base r.P r.ref e (tube 0.1282))
  later : Ev (0 < signed e (r.seam b₀.i - b₀.x.1))

lemma tube_deep : tube 0.1282 ⊆ tube 0.1327 := fun _ h =>
  lt_trans (b := (0.1282 : ℝ)) (c := 0.1327) h (by norm_num)

namespace Deep

variable [Scale] [CellAPI] (d : Deep r e b₀) (g : SharpReel r)
include d g

lemma plot : Ev (b₀.Plot e (2 * J) (onFiber YY)
    (fun _ : UIdx => fun _ : ℝ => r.cell) (fun _ => r.base) r.P
    (fun _ : UIdx => fun _ => r.g) (fun _ => r.ref) 0 (tube 0.1282)) := by
  filter_upwards [g.cell_high, g.base_valid, g.plot, d.visible, d.within, high_enough]
    with _ c b reg p w m
  apply c.addressPlot m b _ p.valid.good (by rwa [tube_interior])
  push_cast at reg ⊢
  exact fun x hx => reg x (tube_deep hx)

lemma in_tube (n : Bud b₀ b) :
    Ev (b.within r.cell r.P r.g e (tube 0.1282)) := by
  apply (fiber_ev YY).mp
  filter_upwards [d.plot g, probe n, g.std_P.fiber_eq] with _ a t p
  filter_upwards [t.eventually a.good, p] with _ q p
  rw [p]; exact q.2

lemma approach (n : Bud b₀ b) : Bud (b₀.event r.base r.P r.ref e) (r.event e b) := by
  refine Bud.make (by ustd [g.std_base, g.std_P, g.std_ref, d.std]) ?_
  filter_upwards [d.plot g, probe n.x, n.fiber, g.std_P.fiber_eq] with _ a t f p
  refine (a.event.tendsto.comp t).congr' ?_
  filter_upwards [(Address.tendsto_iff.mp f).1, p] with _ j p
  dsimp [Reel.event]
  rw [← j, p]

lemma unique {a : Hy Address} (na : Bud b₀ a) (nb : Bud b₀ b)
    (eq : Ev (r.event e a = r.event e b)) : Ev (a = b) := by
  have ex := filter_all _ => ((¡(g.base_valid)).facts.visible ¡(d.visible)).exists_reader
    (U := tube 0.1327) (by rw [tube_interior]; exact Through.mono ¡(d.within) tube_deep)
  change Ev _ at ex
  rw [Std.ev_exists (k := YY)] at ex
  · obtain ⟨M, sm, h⟩ := ex
    have ev := d.approach g nb
    have s : Stencil r e M (b₀.event r.base r.P r.ref e) :=
      ⟨sm, ev.std, h.left, h.right.left⟩
    have h' := h.right.right.mono fun t => t.symm
    have l := s.invert g ev (na.rename h') eq
    have k := s.invert g ev (nb.rename h') (.of_forall rfl)
    exact filter_all _ => (¡l).trans (¡k).symm
  · ustd [g.std_base, g.std_P, g.std_ref, d.std]

end Deep

variable {i j : Hy ℤ}

namespace Raw
variable [Scale] (g : Raw r)
include g

lemma turn : Ev (r.D ∈ Icc 0 r.cell.win.bound) :=
  g.opening.mono fun h => ⟨h.1.le, h.2⟩

lemma shift [TailAPI] (h : Ev (b.Travels r.cell r.P r.g e j)) :
    Ev (b.Shift r.cell r.P r.g e r.D j) :=
  filter_all _ => (¡(g.valid)).shift ¡(g.periodic) ¡(g.detune) ¡(g.turn) ¡h

lemma pan [TailAPI] (sj : Std YY j) (h : Ev (b₀.Travels r.base r.P r.ref e j))
    (n : Bud b₀ b) (hb : Ev (b.Valid r.cell r.P r.g e)) :
    Bud (r.slide e j b₀) (r.pan e j b) ∧ Ev (b.Travels r.cell r.P r.g e j) := by
  have a := (g.valid.and (g.periodic.and hb)).fiber YY
  have ex : Ev (Tendsto (fun _ : UIdx => r.pan e j b) (onFiber YY) (𝓝 (r.slide e j b₀)) ∧
      ∀ᶠ _ : UIdx in onFiber YY, b.Travels r.cell r.P r.g e j) := by
    filter_upwards [a, g.box, g.pinned, g.std_P.fiber_eq, sj.fiber_eq, n.fiber, h]
      with _ q c k p s f h
    obtain ⟨w, t⟩ := k.valid.travels_stable (G := fun _ : UIdx => r.g)
      k.per h (by
        filter_upwards [q, p] with _ q p
        rwa [p] at q)
      (c.of_le (by decide)) f
    constructor
    · refine t.congr' ?_
      filter_upwards [p, s] with _ p s
      simp only [Reel.pan, p, s]
    · filter_upwards [p, s, w] with _ p s w
      rwa [p, s]
  refine ⟨Bud.make ?_ ex.left, (fiber_ev YY).mp ex.right⟩
  unfold Reel.slide
  ustd [g.std_base, g.std_P, g.std_ref, sj, n.std]

end Raw

/-! ## A particular slot of the stencil -/

def Reel.slot (r : Reel) (e : End) (M : Reader) (z : V 4) (j : ℤ) :=
  r.slide e j (r.origin e M z)

def Reel.pick (r : Reel) (e : End) (M : Reader) (z : V 4) (j : ℤ) :=
  r.pan e j (r.select e M z)

/-- A standard seam, later than the reader's, deep enough and
accessible in a smaller tube. -/
structure Slot (r : Hy Reel) (e : End) (M : Hy Reader) (z : Hy (V 4))
    (j : Hy ℤ) : Prop extends Stencil r e M z where
  std : Std YY j
  later : Ev (e.later M.i j)
  deep : Deep r e (r.slot e M z j)

namespace Slot

variable [Scale] [TailAPI] (d : Slot r e M z j) (g : SharpReel r)
include d g

lemma shift :
    Ev ((r.origin e M z).Shift r.base r.P r.ref e 0 j) :=
  filter_all _ => ((¡(g.pinned)).tail.peeled (¡(d.pass)).visible.valid).shift ¡(d.later)

lemma event :
    Ev ((r.slot e M z j).event r.base r.P r.ref e = z) :=
  filter_all _ => (¡(d.shift g)).event.trans (¡(d.pass)).event

variable [CellAPI]

lemma pick (nv : Bud z v) :
    Bud (r.slot e M z j) (r.pick e M v j) ∧
      Ev ((r.select e M v).Travels r.cell r.P r.g e j) := by
  refine g.pan d.std ?_ (d.address g nv) ((d.stencil g nv).mono fun p => p.visible.valid)
  exact filter_all _ => ((¡(g.pinned)).tail.peeled (¡(d.pass)).visible.valid).travels ¡(d.later)

lemma step (nv : Bud z v) :
    Ev ((r.select e M v).Shift r.cell r.P r.g e r.D j) :=
  g.shift (d.pick g nv).2

lemma witness (nv : Bud z v) :
    Ev ((r.pick e M v j).Reads r.cell r.P r.g e r.D (M.phase r.cell r.P r.g e r.D)
      ∧ r.event e (r.pick e M v j) = v) := by
  filter_upwards [g.valid, d.step g nv, d.stencil g nv] with _ k s p
  exact ⟨s.reads.mpr ((k.facts.reader p).reads _), s.event.trans p.event⟩

/-- Thus the stencil gives a reader even on the deep seam. -/
lemma reads (n : Bud (r.slot e M z j) b) :
    Ev (b.Reads r.cell r.P r.g e r.D (M.phase r.cell r.P r.g e r.D)) := by
  have a := (d.deep.approach g n).rename (d.event g)
  have q := d.witness g a
  have eq := d.deep.unique g (d.pick g a).1 n q.right
  filter_upwards [q, eq] with _ w e
  exact e ▸ w.1

end Slot

/-! ## Moving between echoes -/

def Reel.lift (r : Reel) (i : ℤ) := tx (r.seam i) (0 : V 3)
def Reel.basepoint (r : Reel) (a : Address) := Address.mk 0 (r.reduced a)

lemma basepoint_eq (r : Reel) (a : Address) :
    r.basepoint a = a.echo r.P (-a.i) := by
  simp [Reel.basepoint, Reel.reduced, Address.echo, sub_eq_add_neg]

lemma lower_echo (r : Reel) (a : Address) (i : ℤ) :
    r.reduced (a.echo r.P i) = r.reduced a := by
  simp [Reel.reduced, Address.echo, add_mul]

lemma tube_add (r s : ℝ) (x : V 4) : x + tx s 0 ∈ tube r ↔ x ∈ tube r := by
  simp [tube, sp_add]

structure Repeat (c : Cell) (P : ℝ) (g : Met) (e : End) (a : Address) (i : ℤ) : Prop where
  event : (a.echo P i).event c P g e = a.event c P g e + tx (i*P) 0
  visible : (a.echo P i).Visible c P g e
  momentum (D) : (a.echo P i).momentum c P g e D = a.momentum c P g e D
  screen : (a.echo P i).screen c P g e = a.screen c P g e
  within {R} : a.within c P g e (tube R) → (a.echo P i).within c P g e (tube R)

lemma repeat_of [CellAPI] {c : Cell} {P : ℝ} {g : Met} {a : Address}
    (k : c.Valid P g) (p : Function.Periodic g (tx P 0))
    (v : a.Visible c P g e) (i : ℤ) : Repeat c P g e a i := by
  obtain ⟨-, d, l, s, b⟩ := (k.facts.good v.valid.good).echo p i
  refine ⟨?_, b v, fun D => congrArg Prod.snd (l D), s, ?_⟩
  · rw [Address.event, Address.event, d, ← tx_add, add_zero]
    rfl
  · intro R h
    change Through g _ ((↑(a.i+i) : ℝ) * P) (a.start c e) (a.x.1 + i*P)
    rw [Int.cast_add, add_mul, ← through_shift _ (fun x => (tube_add _ _ _).symm),
      Echo.shift (funext p)]
    exact h

namespace Raw
variable [Scale] [CellAPI] (g : Raw r)
include g

lemma repeat_echo (hv : Ev (b.Visible r.cell r.P r.g e)) (i : Hy ℤ) :
    Ev (Repeat r.cell r.P r.g e b i) :=
  filter_all _ => repeat_of ¡(g.valid) ¡(g.periodic) ¡hv i

omit [CellAPI] in
lemma reduce (n : Bud b₀ b) : Bud (r.reduced b₀) (r.reduced b) := by
  have h : Bud (b₀.i*r.P) (b.i*r.P) :=
    (.refl (by ustd [g.std_P, n.std]) : Bud (b₀.i*r.P) _).congr
      (n.i.mono fun e => by rw [e])
  exact ((n.x.fst.prod h).map_const (continuous_fst.sub continuous_snd)).prod n.x.snd

end Raw

/-! ## Inking the stencil -/

def Reel.caption (r : Reel) (e : End) (M : Reader) := M.phase r.cell r.P r.g e r.D

def Caption (r : Reel) (e : End) (M : Reader) (i : ℤ) (x : Sash) : Prop :=
  ∀ v, x.face.phase (v + r.lift i) =
    r.μ * (r.caption e M v + r.P * (r.offset e + i)) - x.val

structure Ink (r : Hy Reel) (e : End) (M : Hy Reader) (z v : Hy (V 4)) (i : Hy ℤ)
    (x : Hy Sash) : Prop extends Stencil r e M z where
  bud : Bud z v
  sharp : SharpFace x.face
  center_eq : Ev (x.face.center = v + r.lift i)
  caption : Ev (Caption r e M i x)

namespace Caption
variable {r : Reel} {M : Reader} {i : ℤ} {x : Sash}
  (h : Caption r e M i x)
include h

lemma slope (v : V 4) :
    grad x.face.phase (v + r.lift i) = r.μ • grad (r.caption e M) v := by
  funext k
  simp only [grad, pd, Pi.smul_apply]
  rw [← fderiv_comp_add_right, funext h, fderiv_sub_const]
  change fderiv ℝ (r.μ • fun y => r.caption e M y + r.P * (r.offset e + i)) _ _ = _
  rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_add_const]
  rfl

variable [CellAPI] (k : r.cell.Valid r.P r.g)
  (d : r.D ∈ Icc 0 r.cell.win.bound) {a : Address}
  (u : a.Reads r.cell r.P r.g e r.D (r.caption e M))
include k d u

lemma momentum :
    sp (grad x.face.phase (r.event e a + r.lift i)) =
      r.μ • a.momentum r.cell r.P r.g e r.D := by
  rw [h.slope, Reel.event, (k.facts.visible u.visible).grad d u, sp_smul, sp_cov]
  rfl

lemma echo_read (c : Repeat r.cell r.P r.g e a i) :
    let b := a.echo r.P i
    r.label e b = x.val + x.face.phase (r.event e b) ∧
      sp (grad x.face.phase (r.event e b)) = r.μ • b.momentum r.cell r.P r.g e r.D := by
  have ev : r.event e (a.echo r.P i) = r.event e a + r.lift i := c.event
  have v : r.caption e M (r.event e a) = a.value r.cell r.P e r.D := u.agree.self_of_nhds
  dsimp only
  rw [ev, c.momentum, h.momentum k d u, h _, v]
  refine ⟨?_, rfl⟩
  simp only [Address.value, Reel.label, Reel.tag, Address.echo, Int.cast_add]
  ring

lemma glyph_dir (pos : 0 < r.μ)
    (cen : x.face.center = r.event e a + r.lift i) (t : ℝ) :
    (glyph x.face).dir t = a.direction r.cell r.P r.g e := by
  let w := u.visible.valid
  have ang := (k.facts.good w.good).normed_loaded (w.onClock d)
  change normed (sp x.face.center, sp (grad x.face.phase x.face.center)) = _
  rw [cen, h.momentum k d u, Reel.lift, sp_add, sp_tx, add_zero]
  refine Eq.trans ?_ ((normed_rescale pos _).trans ang)
  rw [Reel.event, Address.event, sp_tx]
  rfl

lemma clamp (pos : 0 < r.μ) {b : ℝ} (p : 0 < b)
    (eq : r.clamp (r.event e a + r.lift i) = b • r.g (r.event e a)) :
    Optical r.clamp x.face.phase (r.event e a + r.lift i) := by
  have o : Optical r.g (r.caption e M) (r.event e a) :=
    (k.facts.visible u.visible).optical d u
  rw [Optical, h.slope, eq, mat_inv_real_smul, smul_bil, bil_smul_smul, o.1, mul_zero, mul_zero,
      Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply]
  exact ⟨rfl, mul_neg_of_pos_of_neg (inv_pos.mpr p) (mul_neg_of_pos_of_neg pos o.2)⟩

end Caption

namespace Ink

variable [Scale] [CellAPI] {x : Hy Sash}
  (h : Ink r e M z v i x) (g : SharpReel r)
include h g

lemma read {w : Hy (V 4)} (n : Bud z w) :
    Ev ((r.select e M w).Reads r.cell r.P r.g e r.D (r.caption e M) ∧
      r.event e (r.select e M w) = w) :=
  filter_all _ =>
    let p := ¡(h.stencil g n)
    ⟨((¡(g.valid)).facts.reader p).reads _, p.event⟩

lemma glyph (t : Hy ℝ) :
    Ev ((glyph x.face).dir t = (r.select e M v).direction r.cell r.P r.g e) := by
  filter_upwards [h.caption, g.valid, g.turn, g.speed_pos, h.read g h.bud, h.center_eq]
    with _ c k d p w s
  exact c.glyph_dir k d w.1 p (by rwa [w.2]) _

lemma optical (y : Hy (V 4)) (a : Close .fine y x.face.center) :
    Ev (Optical r.clamp x.face.phase y) := by
  have n : Bud z (y - r.lift i) := h.bud.join (a.val.congr (by
    filter_upwards [h.center_eq] with _ e; rw [e, add_comm v, ← sub_sub]))
  have t := n.ev (.const (· ∈ tube 0.1327)) (h.mem.mono fun a => (open_tube _).mem_nhds a)
  filter_upwards [h.caption, g.valid, g.turn, g.speed_pos, h.read g n, t, g.conformal, g.periodic]
    with _ c k d p w t f per
  rw [← w.2] at t
  let u := r.event e (r.select e M (y - r.lift i))
  obtain ⟨_, pos, eq⟩ := f (u + r.lift i) ((tube_add ..).mpr t)
  have P : r.g (u + r.lift i) = r.g u := congrFun (Echo.shift (funext per) i) u
  rw [P] at eq
  simpa only [w.2, sub_add_cancel] using c.clamp k d w.1 p pos eq

end Ink

/-! ## Extracting a peeler -/

lemma reduce_event [CellAPI] {r : Reel} (p : r.base.Pinned r.P r.ref) {a : Address}
    (v : a.Visible r.base r.P r.ref e)
    {R : ℝ} (w : a.within r.base r.P r.ref e (tube R)) :
    (r.basepoint a).Visible r.base r.P r.ref e ∧
    (r.basepoint a).within r.base r.P r.ref e (tube R) ∧
    (r.basepoint a).event r.base r.P r.ref e =
      a.event r.base r.P r.ref e - r.lift a.i := by
  have c := repeat_of p.valid p.per v (-a.i)
  rw [basepoint_eq]
  refine ⟨c.visible, c.within w, ?_⟩
  rw [c.event, Reel.lift, sub_eq_add_neg, ← tx_neg, neg_zero, Int.cast_neg, neg_mul]
  rfl

lemma lift_add (r : Reel) (i j : ℤ) : r.lift (i+j) = r.lift i + r.lift j := by
  simp [Reel.lift, Reel.seam, add_mul, ← tx_add]

def gap (r : Reel) (a : Address) := r.seam a.i - a.x.1

def copy (b : Address) (d : ℝ × Wing) : Address := ⟨b.i, b.x+d⟩

lemma copy_echo (b : Address) (P : ℝ) (i : ℤ) (y : ℝ × Wing) :
    (copy b (y - (b.echo P i).x)).echo P i = Address.mk (b.echo P i).i y := by
  refine Address.ext rfl (Prod.ext ?_ ?_)
  · simp only [copy, Address.echo, Prod.fst_add, Prod.fst_sub]
    abel
  · simp [copy, Address.echo]

lemma copy_bud (n : Bud b₀ b) {u v : Hy (ℝ × Wing)} (c : Close .fine u v) :
    Bud b₀ (copy b (u - v)) := by
  refine Bud.address n.std n.i (n.x.join ?_)
  simpa only [Close, copy, add_sub_cancel_left] using c

lemma signed_nonzero {t : ℝ} (h : 0 < signed e t) : t ≠ 0 := by
  rintro rfl; simp at h

def Pages (r : Reel) (e : End) (x : Sash) (b : Address) : Prop :=
  r.label e b = x.val + x.face.phase (r.event e b) ∧
    sp (grad x.face.phase (r.event e b)) = r.μ • b.momentum r.cell r.P r.g e r.D

namespace Ink

variable [Scale] [CellAPI] [TailAPI] {x : Hy Sash}
  (h : Ink r e M z v i x) (g : SharpReel r)
  (d : Slot r e M z j)
include h g d

lemma pages (n : Bud (r.slot e M z j) b) :
    Ev (Pages r e x (b.echo r.P i)) := by
  have u := d.reads g n
  have R := g.repeat_echo (u.mono fun p => p.visible) i
  exact filter_all _ => (¡(h.caption)).echo_read ¡(g.valid) ¡(g.turn) ¡u ¡R

lemma peeler :
    Peeler r e x ((r.pick e M v j).echo r.P i) := by
  let a₀ : Hy Address := r.slot e M z j
  let b : Hy Address := r.pick e M v j
  let c : Hy Address := b.echo r.P i
  have n : Bud a₀ b := (d.pick g h.bud).1
  have nd : Bud (r.reduced a₀) (r.reduced c) :=
    (g.reduce n).congr (.of_forall (lower_echo ..).symm)
  have gap : Bud (gap r a₀) (gap r c) := by
    simpa only [Reel.reduced, neg_sub] using! (nd.fst.map_const continuous_neg)
  have w := d.witness g h.bud
  have R := g.repeat_echo (w.mono fun a => a.1.visible) i
  refine {
    sharp := h.sharp
    beyond := Bud.gt (gap.map_const (continuous_signed e)) d.deep.later
    gap := gap.order_one (d.deep.later.mono ?_)
    far := n.x.snd.fst.order_one (d.deep.visible.mono ?_)
    visible := R.mono Repeat.visible
    center := filter_all _ => (¡R).event.trans
      ((congrArg (· + r.lift i) (¡w).2).trans (¡(h.center_eq)).symm)
    within := filter_all _ => (¡R).within ¡(d.deep.in_tube g n)
    limit := ?_
    reads := ball (x := c.x) (fun y => Pages r e x (.mk c.i y)) ?_
    optical := ball _ (h.optical g)
  }
  · exact fun p => signed_nonzero p
  · exact fun p => signed_nonzero p.valid.sign
  · have re := filter_all _ => reduce_event ¡(g.pinned) ¡(d.deep.visible) ¡(d.deep.within)
    change Ev _ at re
    refine ⟨r.reduced a₀, nd.std, nd.limit.tiny, re.left, re.right.left,
      (h.bud.limit.val.congr ?_).tiny⟩
    filter_upwards [re, d.event g, h.center_eq] with _ p q s
    change ‖v - z‖ = ‖x.face.center - r.lift (j+i) - (r.basepoint _).event _ _ _ _‖
    rw [s, lift_add, p.2.2, q]
    change ‖v - z‖ = ‖_ - (z - r.lift j)‖
    congr 1
    abel
  · intro y hy
    simpa only [c, copy_echo] using h.pages g d (copy_bud n hy)

end Ink

/-! ## As deep as desired -/

def Late (e : End) (p : Hy ℤ → Prop) : Prop :=
  ∃ a : Hy (ℤ → Prop), Std YY a ∧ Ev (∀ᶠ j in e.towards, a j) ∧
    ∀ j : Hy ℤ, Std YY j → Ev (a j) → p j

namespace Late
variable {p q : Hy ℤ → Prop}

lemma get (h : Late e p) : ∃ j, p j := by
  obtain ⟨a, s, f, g⟩ := h
  obtain ⟨j, sj, z⟩ := s.ev_exists.mp (f.mono fun t => t.exists)
  exact ⟨_, g j sj z⟩

lemma and (h : Late e p) (g : Late e q) : Late e (fun j => p j ∧ q j) := by
  obtain ⟨a, sa, f, u⟩ := h
  obtain ⟨b, sb, r, v⟩ := g
  exact ⟨fun j => a j ∧ b j, by ustd [sa, sb], filter_all _ => (¡f).and ¡r,
    fun j sj z => ⟨u j sj z.left, v j sj z.right⟩⟩

end Late

def OpenDeep (c : Cell) (P : ℝ) (g : Met) (e : End) (a : Address) : Prop :=
  ∀ t : ℝ, signed e a.x.1 ≤ signed e t →
    Through g (tube 0.1282) a.x.1 (a.direction c P g e) t

/-- The reader stencil at the cut has been inked onto the face
and the segment inwards stays in a smaller tube. -/
structure Print (r : Hy Reel) (e : End) (M : Hy Reader) (z v : Hy (V 4)) (i : Hy ℤ)
    (x : Hy Sash) : Prop extends Ink r e M z v i x where
  inward : Ev (OpenDeep r.base r.P r.ref e (r.origin e M z))

lemma open_shift [CellAPI] {c : Cell} {P : ℝ} {g : Met} {a : Address}
    (k : c.Valid P g) (p : OpenDeep c P g e a) {j}
    (h : a.Shift c P g e 0 j)
    (d : 0 < signed e (j*P-a.x.1)) :
    (a.shift c P g e j).within c P g e (tube 0.1282) := by
  have th := p (j*P) (by
    cases e
    · exact (sub_pos.mp d).le
    · exact neg_le_neg (sub_neg.mp (neg_pos.mp d)).le)
  rw [← h.direction] at th
  have s := (k.facts.good h.valid.good).seam
  rw [Address.within, ← s]
  exact th.p_rev

variable {x : Hy Sash} {ρ : Hy ℝ}

lemma Print.slot [Scale] [TailAPI] [CellAPI] (h : Print r e M z v i x)
    (g : SharpReel r) (s : Std YY ρ) (p : Ev (0 < ρ)) :
    Late e (fun j => Slot r e M z j ∧ Ev (‖(r.slot e M z j).x.2‖ < ρ)) := by
  let a : Hy Address := r.origin e M z
  have sa := h.std_origin g
  refine ⟨fun j => e.later M.i j ∧ 0 < signed e (j*r.P-a.x.1) ∧ ‖(r.slot e M z j).x.2‖ < ρ,
    ?_, ?_, ?_⟩
  · unfold a Reel.slot Reel.slide
    ustd [sa, h.reader, g.std_P, g.std_base, g.std_ref, s]
  · filter_upwards [h.pass, g.pinned, p] with _ b k t
    have l := (k.tail.stays b.visible.valid.stays).zero
    exact (e.eventually_later M.i).and ((inset_late e k.valid.pos _).and
      (l.eventually (show ∀ᶠ w : Wing in 𝓝 0, ‖w‖ < ρ from
        continuous_norm.continuousAt.eventually (Iio_mem_nhds (by simpa)))))
  · intro j sj d
    have shift := filter_all _ => ((¡(g.pinned)).tail.peeled (¡(h.pass)).visible.valid).shift (¡d).1
    change Ev _ at shift
    refine ⟨⟨h.toStencil, sj, d.left, ?_, ?_, ?_, d.right.left⟩, d.right.right⟩
    · unfold Reel.slot Reel.slide
      ustd [sa, g.std_P, g.std_base, g.std_ref, sj]
    · exact filter_all _ => (¡shift).visible.mpr (¡(h.pass)).visible
    · exact filter_all _ => open_shift ¡(g.base_valid) ¡(h.inward) ¡shift (¡d).2.1

def Reel.stencilAddr (r : Reel) (e : End) (M : Reader) (v : V 4) (i j : ℤ) :=
  (r.pick e M v j).echo r.P i

namespace Print

variable [Scale] [TailAPI] [CellAPI] (h : Print r e M z v i x)
    (g : SharpReel r)
include h g

lemma small (s : Std YY ρ)
    (d : Slot r e M z j)
    (e' : Ev (‖(r.slot e M z j).x.2‖ < ρ)) :
    Ev (‖(r.stencilAddr e M v i j).x.2‖ ≤ ρ) :=
  (Bud.lt ((d.pick g h.bud).1.x.snd.map_const continuous_norm) (.refl s) e').mono fun k => k.le

lemma peels : Peels r e x := by
  intro ρ s p
  obtain ⟨_, d, a⟩ := (h.slot g s p).get
  exact ⟨_, h.peeler g d, h.small g s d a⟩

lemma screen_echo (d : Slot r e M z j) :
    Ev (r.screen e (r.stencilAddr e M v i j) = r.screen e (r.pick e M v j)) :=
  (g.repeat_echo ((d.witness g h.bud).mono fun p => p.1.visible) i).mono Repeat.screen

lemma pair {M' : Hy Reader} {z' v' : Hy (V 4)} {y : Hy Sash} {A B : Hy Spin.Pair}
    (k : Print r e M' z' v' i y)
    (same : Ev (M.i = M'.i ∧ x.val = y.val))
    (l : Ev (r.screen e (r.select e M v) = A))
    (l' : Ev (r.screen e (r.select e M' v') = B)) :
    PairPeels r e x y A B := by
  intro ρ s p
  obtain ⟨j, ⟨d, a⟩, d', a'⟩ := ((h.slot g s p).and (k.slot g s p)).get
  refine ⟨_, _, h.peeler g d, k.peeler g d',
    (h.small g s d a).and ((k.small g s d' a').and (.of_forall (Eq.refl (j+i)))), ?_⟩
  intro eq
  have val : Ev (r.caption e M v = r.caption e M' v') := by
    filter_upwards [same, h.caption, k.caption, h.center_eq, k.center_eq, g.speed_pos, eq]
      with _ a c c' b b' n e
    rw [b, b', c _, c' _, a.2] at e
    exact add_right_cancel (mul_left_cancel₀ n.ne' (sub_left_inj.mp e))
  suffices e : Ev (∃ w : ℂ, ‖w‖ = 1 ∧
      r.screen e (r.stencilAddr e M v i j) = Spin.rot A w ∧
      r.screen e (r.stencilAddr e M' v' i j) = Spin.rot B w) from ev_exists.mp e
  filter_upwards [g.spin, d.step g h.bud, (d.pick g h.bud).2, (d'.pick g k.bud).2,
    val, same, l, l', h.screen_echo g d, k.screen_echo g d'] with _ w step t t' v_eq i_eq l l' e1 e2
  rw [e1, e2, ← l, ← l']
  obtain ⟨_, p, ok⟩ := step.spin w
  exact ⟨_, p, ok _ rfl t rfl, ok _ i_eq.1.symm t' v_eq.symm⟩

end Print

/-! ## Getting a page -/

open Stab (Venue Bench Stock Scope)
open Code Generic

variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone] [Scope]
  {τ : Hy Trial} {n : Hy Node}

/-- Metadata for a page. The actual shot on the page has possibly a
different seam from the reader's. -/
structure Photo [UIdx] (e : End) (n : Node) (M : Reader) (z : V 4)
    (i : ℤ) (x : Sash) (p : Page) : Prop where
  sash : p.sash = x
  anchor : p.still.anchor = i
  node : p.still.shot.node = n
  event : sky.event e p.still.shot = z
  label : sky.label e p.still.shot =
    M.phase (sky.cell n) cal.P sky.g e 0 z / cal.P + sky.offset n e
  dir : sky.dir e p.still.shot =
    (M.address (sky.cell n) cal.P sky.g e z).direction (sky.cell n) cal.P sky.g e
  far : sky.Far e p.still.shot
  reads : p.still.shot.a.Reads (sky.cell n) cal.P sky.g e 0 (M.phase (sky.cell n) cal.P sky.g e 0)

variable [Scale] [Sky] [ReelAPI] [TailAPI] [CellAPI]

theorem Print.page
    (h : Print (reel τ n) e M z v i x)
    (g : SharpReel (reel τ n))
    (m : Ev (n ∈ circuit.nodes)) :
    ∃ p : Hy Page, Seal e τ n p ∧ Ev (Photo e n M z i x p) := by
  obtain ⟨ρ, s, k, l⟩ := ReelAPI.box g.toRaw
  obtain ⟨j, d, a⟩ := (h.slot g s k).get
  let p : Hy Page := ⟨⟨i, n, (reel τ n).slot e M z j⟩, x, (reel τ n).stencilAddr e M v i j⟩
  have ev : Ev (sky.event e p.still.shot = z) := d.event g
  have f : Ev (Photo e n M z i x p) := by
    filter_upwards [m, ev, d.shift g, d.deep.visible, g.base_valid, h.pass, h.mem]
      with _ m ev w v k b t
    have l : sky.label e p.still.shot = _ := congrArg (fun t => t / cal.P + sky.offset n e) w.value
    rw [← ev, Scene.event, tube, mem_ofPred, sp_tx] at t
    exact ⟨rfl, rfl, rfl, ev, l, w.direction, ⟨m, v.valid, t.le.trans (by norm_num)⟩,
      w.reads.mpr ((k.facts.reader b).reads _)⟩
  have sn : Std YY n := (Sky.std.map (fun d => (d.c.nodes : Set Node))).of_mem_finite
    (.of_forall (Finset.finite_toSet _)) m
  have st : Std YY p.still.shot := sn.map₂ d.deep.std Shot.mk
  refine ⟨p, {
    ticket := ⟨st, .of_forall rfl, f.mono (fun q => q.far.peels), d.deep.later, ρ, ⟨s, k, l⟩, a⟩
    opened := d.deep.visible.mono fun q => signed_nonzero q.valid.sign
    shows := ?_
    peels := h.peels g
    read := h.peeler g d
    index := .of_forall (add_comm j i)
    echo := Bud.limit (d.pick g h.bud).1.x.snd
  }, f⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold Still.sight
    ustd [st, Sky.std]
  · have c : Close .fine (p.time - i * cal.P) p.still.shot.time := by
      refine Close.trans (Close.of_eq ?_) (h.bud.limit.time.trans (Close.of_eq ?_))
      · filter_upwards [h.center_eq] with _ e
        change x.face.center 0 - _ = _
        rw [e, Pi.add_apply, Reel.lift, tx_zero]
        exact add_sub_cancel_right ..
      · filter_upwards [ev] with _ e
        rw [← e, Scene.event, tx_zero]
    exact c.real
  · exact Close.trans (Close.of_eq (h.glyph g _))
      ((h.direction g h.bud).limit.trans (Close.of_eq (f.mono fun q => q.dir.symm)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo
