module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Sound

/-!
# Transition oscillator: preservation criterion

An algebraic interface for the oscillator's action on wave grammar.
We give an invariance criterion for arbitrary spaces V of families of mode
entries (such as ones obtained from all expressions in a grammar). We can work
a sector of modes at a time:

* peg labels fixed (knots);
* which colors play fixed;
* whether using the extra clock fixed.

Invariance requires a short list of multiplier actions and, in the pure
case, the scalar version of the ruling step. For **trimmed** operators we
don't even need the last. There is an inverse in the virtual multiplier
criterion (can use power series since we control it perturbatively).

We allow working just at present opportunities ("stamps").
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra DSL D.Geo DSL.Geo Head Axis
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] {m : Menu} [E.Size]

/-- The family and opportunities. -/
structure Cipher (m : Menu) (A : Type) where
  skin : Skin m
  key : A → Mode m K
  scope : A → Set (Coord K)

namespace Cipher

variable {A : Type} (c : Cipher m A)

/-- A present opportunity. -/
structure Stamp where
  i : A
  a : Coord K
  mem : a ∈ c.scope i

abbrev kit := c.skin.kit
abbrev r (i : A) := score (c.key i)
abbrev η (i : A) := whistle (c.key i)

namespace Stamp

variable {c} (p : c.Stamp)

abbrev kit (_p : c.Stamp) := c.kit
abbrev r := c.r p.i
abbrev η := c.η p.i
abbrev h := p.r.anchor
abbrev x := p.kit.atCoord (c.key p.i) p.a
abbrev cell := p.kit.cell p.r p.a
abbrev socket := p.kit.plug p.r p.η p.a
abbrev jac := p.kit.b.jac p.h p.a
abbrev frame := p.kit.frame p.r p.a
abbrev lower := p.kit.lower p.r p.a
abbrev quarter := p.kit.quarter p.r p.a
abbrev cut := p.kit.cut p.x
abbrev q := p.kit.q p.r p.a

end Stamp

structure Issued : Prop where
  issued : c.skin.Issued
  has (i) : c.skin.plan.Has (c.key i)
  patches (i) : c.scope i ⊆ c.skin.patches (c.r i) (c.η i)

abbrev VType := Submodule KC (c.Stamp → KC)

abbrev Pure := ∀ i, Kit.pure (c.r i) (c.η i)
abbrev Sec := ∀ i, (c.r i).sec

variable {c} (V : c.VType)

/-- Action by multiplication. -/
def Mult (f : c.Stamp → KC) : Prop :=
  ∀ ⦃g : c.Stamp → KC⦄, g ∈ V → (fun p => f p * g p) ∈ V

abbrev MultK (f : c.Stamp → K) : Prop := Mult V fun p => f p

abbrev AllM (f : c.Stamp → KM) : Prop :=
  ∀ i j, (fun p => f p i j) ∈ V

abbrev Test (y : A → MF) : Prop :=
  AllM V (fun p => y p.i p.x)

/-- Scalar ruling operation. Includes output taper. -/
def Stream : Prop :=
  c.Pure → ∀ o, ∀ f : A → Coord K → KC,
    (fun p => f p.i p.a) ∈ V →
    (fun p => p.kit.carry p.r o (f p.i) p.a) ∈ V

abbrev MultM (f : c.Stamp → KM) : Prop :=
  ∀ i j, Mult V (fun p => f p i j)
abbrev MultV (f : c.Stamp → SW.Vec KC) : Prop :=
  ∀ i, Mult V (fun p => f p i)

/-- A sufficient list of multipliers. A more primitive list will be given. -/
structure Keys : Prop where
  pure (i) : Kit.pure (c.r i) (c.η i) → c.Pure
  sec (i) : (c.r i).sec → c.Sec
  cut : MultK V Stamp.cut
  jac : MultM V fun p => p.cell.jac
  ijac : MultM V fun p => p.cell.ijac
  scale : Mult V fun p => p.cell.scale
  iscale : Mult V fun p => p.cell.iscale
  m : MultM V fun p => p.cell.m
  u : MultM V fun p => p.cell.u
  p : MultV V fun p => p.cell.p
  v : MultV V fun p => p.cell.v
  iq : ¬ c.Sec → Mult V fun p => p.cell.iq
  h (i) : MultM V fun p => p.cell.h i
  amp : Mult V fun p => p.cell.amp
  iamp : Mult V fun p => p.cell.iamp
  b : c.Sec → Mult V fun p => p.cell.b
  factor : Mult V fun p => p.cell.factor
  n1 : Mult V fun p => p.cell.n1
  n2 : Mult V fun p => p.cell.n2
  socket : c.Sec → ¬ c.Pure → Mult V Stamp.socket

variable (c)

abbrev run (o : Use) (y : A → MF) (i : A) := c.kit.run (c.key i) o (y i)
abbrev buzz (y : A → MF) (i : A) := c.kit.buzz (c.key i) (y i)

namespace Mult

variable {c V}
variable {f g : c.Stamp → KC}

theorem const (k : KC) : Mult V (fun _ => k) :=
  fun _ h => V.smul_mem _ h

theorem add (hf : Mult V f) (hg : Mult V g) : Mult V (fun i => f i + g i) := by
  intro b hb
  simp only [add_mul]
  exact V.add_mem (hf hb) (hg hb)

theorem sub (hf : Mult V f) (hg : Mult V g) : Mult V (fun i => f i - g i) := by
  intro b hb
  simp only [sub_mul]
  exact V.sub_mem (hf hb) (hg hb)

theorem neg (hf : Mult V f) : Mult V (fun i => -f i) := by
  intro b hb
  simp only [neg_mul]
  exact V.neg_mem (hf hb)

theorem mul (hf : Mult V f) (hg : Mult V g) : Mult V (fun i => f i * g i) := by
  intro b hb
  simp only [mul_assoc]
  exact hf (hg hb)

theorem sum {ι : Type} [Fintype ι] {f : c.Stamp → ι → KC}
    (h : ∀ i, Mult V (fun p => f p i)) : Mult V (fun p => ∑ i, f p i) := by
  intro b hb
  simp only [Finset.sum_mul]
  have := V.sum_mem (t := Finset.univ) fun i _ => h i hb
  convert this using 1
  funext p
  simp

end Mult

namespace AllM

variable {c V} {y z : c.Stamp → KM}

theorem add (hy : AllM V y) (hz : AllM V z) : AllM V (fun p => y p + z p) :=
  fun i j => V.add_mem (hy i j) (hz i j)

theorem sub (hy : AllM V y) (hz : AllM V z) : AllM V (fun p => y p - z p) :=
  fun i j => V.sub_mem (hy i j) (hz i j)

theorem congr (hy : AllM V y) (e : ∀ p, y p = z p) : AllM V z := funext e ▸ hy

theorem scale {f} (hf : Mult V f) (hy : AllM V y) : AllM V (fun p => f p • y p) :=
  fun i j => hf (hy i j)

theorem zero : AllM V (fun _ => 0) := fun _ _ => V.zero_mem

/-- To verify preservation for a linear formula, only need
that it sends constants to multipliers. -/
theorem on_basis (f : c.Stamp → KM → KC) (hl : ∀ p, IsLinearMap KC (f p))
    (hy : AllM V y) (hf : ∀ b, Mult V (fun p => f p b)) :
    (fun p => f p (y p)) ∈ V := by
  let b (i j) : KM := Matrix.single i j 1
  have := V.sum_mem (t := Finset.univ) fun i _ =>
    V.sum_mem (t := Finset.univ) fun j _ => hf (b i j) (hy i j)
  convert this using 1
  funext p
  have e : y p = ∑ i, ∑ j, y p i j • b i j := by
    simp only [b, Matrix.smul_single, smul_eq_mul, mul_one]
    exact Matrix.matrix_eq_sum_single _
  change (hl p).mk' _ (y p) = _
  conv_lhs => rw [e]
  simp [mul_comm]

theorem via (f : c.Stamp → KM → KM) (hl : ∀ p, IsLinearMap KC (f p)) (hy : AllM V y)
    (hf : ∀ b i j, Mult V (fun p => f p b i j)) :
    AllM V (fun p => f p (y p)) := by
  intro i j
  refine on_basis (fun p b => f p b i j) ?_ hy (fun _ => hf _ i j)
  exact fun p => linear_comp (h := fun a : KM => a i j)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (hl p)

end AllM

variable {c V}

section

variable {f g : c.Stamp → KM} {u v : c.Stamp → SW.Vec KC}

namespace MultM

theorem const (b) : MultM V (fun _ => b) :=
  fun _ _ => Mult.const _

theorem sub (hf : MultM V f) (hg : MultM V g) : MultM V (fun p => f p - g p) :=
  fun i j => (hf i j).sub (hg i j)

theorem add (hf : MultM V f) (hg : MultM V g) : MultM V (fun p => f p + g p) :=
  fun i j => (hf i j).add (hg i j)

theorem scale (hf : MultM V f) {s} (hs : Mult V s) : MultM V (fun p => s p • f p) :=
  fun i j => hs.mul (hf i j)

theorem tr (hf : MultM V f) : MultM V (fun p => (f p)ᵀ) :=
  fun i j => hf j i

theorem mul (hf : MultM V f) (hg : MultM V g) : MultM V (fun p => f p * g p) :=
  fun i j => Mult.sum fun k => (hf i k).mul (hg k j)

theorem symm (hf : MultM V f) : MultM V (fun p => SW.symm (f p)) :=
  (hf.add hf.tr).scale (Mult.const _)

theorem vec (hf : MultM V f) (hu : MultV V u) : MultV V (fun p => f p *ᵥ u p) :=
  fun i => Mult.sum fun k => (hf i k).mul (hu k)

theorem sq (hf : MultM V f) (hu : MultV V u) : Mult V (fun p => SW.sq (f p) (u p)) :=
  Mult.sum fun k => (hu k).mul (hf.vec hu k)

theorem pair (hf : MultM V f) (hg : MultM V g) : Mult V (fun p => EE.pair (f p) (g p)) :=
  Mult.sum fun i => Mult.sum fun j => (hf i j).mul (hg i j)

end MultM

theorem MultV.outer (hu : MultV V u) (hv : MultV V v) :
    MultM V (fun p => Matrix.vecMulVec (u p) (v p)) :=
  fun i j => (hu i).mul (hv j)

theorem MultV.sym (hu : MultV V u) (hv : MultV V v) :
    MultM V (fun p => EE.sym (u p) (v p)) :=
  fun i j => ((hu i).mul (hv j)).add ((hv i).mul (hu j))

end

namespace Keys

variable (k : Keys V) {y : c.Stamp → KM}
include k

theorem Y (b) : MultM V (fun p => p.cell.Y b) :=
  ((k.jac.tr.mul (.const b)).mul k.jac).scale k.scale

theorem back (h : MultM V y) : MultM V (fun p => p.cell.back (y p)) :=
  ((k.ijac.tr.mul h).mul k.ijac).scale k.iscale

theorem load (b) : MultM V (fun p => p.cell.load b) :=
  ((k.ijac.mul (.const b)).mul k.ijac.tr).scale k.factor

theorem proj : MultM V (fun p => SW.proj p.cell.p p.cell.v) :=
  (MultM.const 1).sub (k.v.outer k.p)

theorem project (h : MultM V y) :
    MultM V (fun p => SW.cut p.cell.p p.cell.v (y p)) :=
  (k.proj.tr.mul h.symm).mul k.proj

theorem test (b) :
    MultM V (fun p => SW.test p.cell.p p.cell.v (p.cell.load b)) :=
  (k.proj.mul (k.load b).symm).mul k.proj.tr

theorem slice (hy : AllM V y) : AllM V (fun p => p.cell.slice (y p)) :=
  AllM.via _ (fun p => p.cell.linear_slice) hy (fun b => k.back (k.project (k.Y b)))

theorem invert (hs : ¬ c.Sec) (hy : AllM V y) : AllM V (fun p => p.cell.invert (y p)) := by
  refine AllM.via _ (fun p => p.cell.linear_invert) hy (fun b => ?_)
  have z := k.test b
  have r := ((k.m.mul z).mul k.m).sub (k.m.scale ((Mult.const EE.half).mul (k.m.pair z)))
  exact (k.back ((k.project r).scale (k.iq hs))).scale k.n2

theorem comp (hy : AllM V y) : AllM V (fun p => p.cell.comp (y p)) := by
  refine AllM.via _ (fun p => p.cell.linear_compField) hy (fun b => ?_)
  have z := k.test b
  have half := Mult.const (V := V) EE.half
  have r : MultV V (fun p => SW.partner p.cell.m p.cell.p p.cell.v) := fun i =>
    (k.m.vec k.v i).sub ((half.mul (k.m.sq k.v)).mul (k.p i))
  have e := k.m.sub (k.p.sym r)
  have a := (r.outer r).scale (half.mul (e.pair z))
  have d := a.sub (r.sym (e.vec (z.vec r)))
  exact (k.back (k.project (d.add (e.scale (half.mul (z.sq r)))))).scale k.n2

theorem label (hy : AllM V y) (i) : (fun p => p.cell.label (y p) i) ∈ V := by
  refine AllM.on_basis (fun p b => p.cell.label b i)
    (fun p => linear_comp (h := fun t : SW.Lane KC => t i)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ p.cell.linear_label) hy ?_
  exact fun b => k.iamp.mul ((Mult.const _).mul ((((k.u.mul (k.h i)).mul k.u).pair (k.Y b))))

theorem make (hs : c.Sec) (hy : AllM V y) (i) : (fun p => p.cell.make (y p) i) ∈ V := by
  refine AllM.on_basis (fun p b => p.cell.make b i)
    (fun p => linear_comp (h := fun t : SW.Lane KC => t i)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ p.cell.linear_make) hy ?_
  have h := (k.n1.mul (.const EE.half)).mul (.const EE.half)
  exact fun b => ((h.mul k.iamp).mul (k.b hs)).mul ((k.h i).pair (k.load b))

theorem emit {t : c.Stamp → SW.Lane KC} (ht : ∀ i, (fun p => t p i) ∈ V) :
    AllM V (fun p => p.cell.emit (t p)) := by
  unfold Pixel.emit SW.writeTT
  have back : ∀ x : c.Stamp → KM, AllM V x → AllM V (fun p => p.cell.back (x p)) :=
    fun _ hx => AllM.via _ (fun p => p.cell.linear_back) hx (fun _ => k.back (.const _))
  apply back
  refine AllM.scale k.amp ?_
  have h (j) : AllM V (fun p => t p j • p.cell.h j) := by
    intro a b
    simp only [Matrix.smul_apply, smul_eq_mul]
    simpa only [mul_comm] using k.h j a b (ht j)
  simp only [Fin.sum_univ_two]
  exact (h 0).add (h 1)

variable {y : A → MF}

theorem not_pure (hp : ¬ c.Pure) (i) : Kit.pure (c.r i) (c.η i) = false :=
  Bool.eq_false_iff.mpr (fun h => hp (k.pure i h))

/-- The pointwise part preserves. -/
theorem spot (o) (hy : Test V y) :
    AllM V (fun p => c.kit.spot (c.key p.i) o (y p.i) p.a) := by
  refine AllM.scale k.cut ?_
  change AllM V (fun p => (c.kit.pulse p.r p.η p.a).point o (y p.i p.x))
  by_cases hp : c.Pure
  · simp_rw [Kit.pulse_along _ _ _ _ (hp _)]
    cases o
    · exact k.slice hy
    · exact k.comp hy
  by_cases hs : c.Sec
  · simp_rw [Kit.pulse_plugged _ _ _ _ (hs _) (k.not_pure hp _)]
    cases o
    · exact k.slice hy
    · have h (i) : (fun p => (p.socket • p.cell.make (y p.i p.x)) i) ∈ V :=
        k.socket hs hp (k.make hs hy i)
      exact (k.comp hy).add (k.emit h)
  · have n (p : c.Stamp) : p.r.sec = false :=
      Bool.eq_false_iff.mpr (fun h => hs (k.sec p.i h))
    simp_rw [Kit.pulse_virtual _ _ _ _ (n _)]
    cases o
    · exact k.slice hy
    · exact k.invert hs hy

/-- Action on the pure TT projection. -/
theorem buzz (g : c.Issued) (hy : Test V y) : Test V (c.buzz y) := by
  by_cases hp : c.Pure
  · refine (k.emit (k.label hy)).congr ?_
    intro p
    exact ((g.issued.responds _ (g.has p.i)).tap (hp _) _ (g.patches _ p.mem) _).symm
  · simp only [Test, Cipher.buzz, Kit.buzz_zero _ _ (k.not_pure hp _)]
    exact AllM.zero

theorem local_run (g : c.Issued) (hp : ¬ c.Pure) (hy : Test V y) (hl : ∀ i, Lifts (y i)) (o) :
    Test V (c.run o y) :=
  (k.spot o hy).congr (fun p =>
    (g.issued.run_local (g.has _) (k.not_pure hp _) (g.patches _ p.mem) o (hl _)).symm)

/-- Responses trimmed of their pure TT output. -/
theorem trim (g : c.Issued) (hy : Test V y) (hl : ∀ i, Lifts (y i)) (o) :
    Test V (c.run o y - c.buzz (c.run o y)) := by
  by_cases hp : c.Pure
  · have h := k.spot o hy
    refine (h.sub (k.emit (k.label h))).congr ?_
    exact fun p => (g.issued.pure_trim (g.has _) (hp _) (g.patches _ p.mem) o (hl _)).symm
  · have h := k.local_run g hp hy hl o
    exact AllM.sub h (k.buzz g h)

/-- Full responses. -/
theorem run (g : c.Issued) (s : Stream V) (hy : Test V y) (hl : ∀ i, Lifts (y i)) (o) :
    Test V (c.run o y) := by
  by_cases hp : c.Pure
  swap; · exact k.local_run g hp hy hl o
  have h (j) : (fun p => c.kit.trip (c.key p.i) o (y p.i) p.a j) ∈ V := by
    have a := s hp o (fun i r => c.kit.sent (c.key i) o (y i) r j)
    cases o with
    | C => exact V.neg_mem (a (k.label hy j))
    | T => exact a (k.make (fun i => Skin.pure_sec (hp i)) hy j)
  refine ((k.spot o hy).add (k.emit h)).congr ?_
  exact fun p => (g.issued.run_pure (g.has _) (hp _) (g.patches _ p.mem) o (hl _)).symm

end Keys

/-! ## A sector criterion -/

structure Alike (r s : Head.Score m K) : Prop where
  knots (h) : (r.hard h).knot = (s.hard h).knot
  play (h) : (r h).play = (s h).play

structure Static (c : Cipher m A) : Prop where
  alike (i j) : Alike (c.r i) (c.r j)
  whistle (i j) : c.η i = 0 → c.η j = 0

/-- Primitive list. The inverse-square entry need only be supplied
for a fixed representative of a sector; see `Alike.q`. -/
structure KeysBase (V : c.VType) : Prop where
  cut : MultK V Stamp.cut
  jac (i j) : MultK V (fun p => p.jac i j)
  inv (i j) : MultK V (fun p => p.jac⁻¹ i j)
  det : MultK V (fun p => |p.jac.det|)
  frame (i j) : MultK V (fun p => p.frame i j)
  lower (i j) : MultK V (fun p => p.lower i j)
  quarter : MultK V Stamp.quarter
  quarterInv : MultK V (fun p => p.quarter⁻¹)
  sq : ¬ c.Sec → MultK V (fun p => p.q⁻¹)
  harmonic (h) : (∀ i, (c.r i h).play ∧ h ∉ (c.r i).pegs) →
    MultK V (fun p => (p.r.mask h)⁻¹)
  torque : c.Sec → (∀ i, c.η i ≠ 0) → (∀ i, (c.r i).driver = none) →
    MultK V (fun p => (p.η * p.kit.torque p.h p.a)⁻¹)

section

omit [E.Size]

variable {r s : Head.Score m K}

theorem anchor_pegs (h : r.pegs.Nonempty) : r.anchor ∈ r.pegs := by
  by_cases n : r.horns.Nonempty
  · have v : r.anchor ∈ r.horns := by
      rw [Head.Score.anchor, Head.first, dite_eq_left n]
      exact Finset.min'_mem ..
    exact (Finset.mem_filter.mp v).1
  · rw [Head.Score.anchor, Head.first, dite_eq_right n, Head.first, dite_eq_left h]
    exact Finset.min'_mem ..

private theorem masks (r : Head.Score m K) (h : Hue m) (n : h ∉ r.pegs) :
    h ∈ r.masks ↔ (r h).play := by
  have : (r.hard h).play = false := by simpa [Head.Score.pegs] using n
  unfold Head.Score.hard at this
  simp [Head.Score.masks, Head.Score.mask, Row.play, this]

theorem anchor_play (h : r.play) : (r r.anchor).play := by
  simp only [Head.Score.play, decide_eq_true_eq] at h
  by_cases n : r.pegs.Nonempty
  · exact Bool.or_eq_true _ _ |>.mpr (.inl (Finset.mem_filter.mp (anchor_pegs n)).2)
  · have nh : ¬r.horns.Nonempty := fun ⟨x, hx⟩ => n ⟨x, (Finset.mem_filter.mp hx).1⟩
    refine (masks _ _ (fun h => n ⟨_, h⟩)).mp ?_
    rw [Head.Score.anchor, Head.first, dite_eq_right nh, Head.first, dite_eq_right n,
      Head.first, dite_eq_left (h.resolve_left n)]
    exact Finset.min'_mem ..

theorem pegs_soft (h : r.pattern = .soft) : r.pegs = ∅ := by
  unfold Head.Score.pattern at h
  contrapose h
  rw [ite_eq_right (mt Finset.card_eq_zero.mp h)]
  split_ifs <;> intro e <;> cases e

theorem sec_pegs (h : r.sec) : r.pegs = {r.anchor} := by
  have hp : r.pattern = .single := by simpa using (Bool.and_eq_true _ _ |>.mp h).1
  have ho : r.pegs.card = 1 := by
    unfold Head.Score.pattern at hp
    split_ifs at hp
    cases hp
    assumption
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp ho
  have ha := anchor_pegs (r := r) (by rw [hx]; exact Finset.singleton_nonempty x)
  rw [hx, Finset.mem_singleton] at ha
  rw [ha]
  exact hx

theorem driver_play (h : r.sec) {x} (e : r.driver = some x) : (r x).play ∧ x ∉ r.pegs := by
  dsimp only [Head.Score.driver] at e
  split at e <;> cases e
  rename_i h'
  have m := Finset.mem_filter.mp (Finset.min'_mem _ h')
  rw [← masks _ _ _]
  all_goals simp only [sec_pegs h, Finset.mem_singleton]
  · exact m
  · exact m.2

namespace Alike

theorem pegs (h : Alike r s) : r.pegs = s.pegs := by
  ext
  simp [Head.Score.pegs, Hard.play, h.knots]

theorem exc_at (h : Alike r s) (i) : (r.hard i).exc = (s.hard i).exc := by
  simp only [Hard.exc, Hard.label, Hard.pool, h.knots]

theorem horns (h : Alike r s) : r.horns = s.horns := by
  ext
  simp [Head.Score.horns, h.pegs, h.exc_at]

theorem pattern (h : Alike r s) : r.pattern = s.pattern := by
  simp only [Head.Score.pattern, h.pegs, h.horns]

theorem anchor (h : Alike r s) : r.anchor = s.anchor := by
  simp only [Head.Score.anchor, h.horns, h.pegs]
  by_cases n : s.pegs.Nonempty
  · simp only [Head.first, dite_eq_left n]
  · have : r.masks = s.masks := by
      ext i
      have hs : i ∉ s.pegs := fun e => n ⟨_, e⟩
      rw [masks r i (by rw [h.pegs]; exact hs), masks s i hs, h.play]
    rw [this]

theorem exc (h : Alike r s) : r.exc = s.exc := by
  simp only [Head.Score.exc, h.anchor, h.pattern, h.exc_at]

theorem sec (h : Alike r s) : r.sec = s.sec := by
  apply Bool.eq_iff_iff.mpr
  simp only [Head.Score.sec, Bool.and_eq_true, Hard.sec, decide_eq_true_eq]
  simp only [h.anchor, h.pattern, Hard.vertex, Hard.label, Hard.pool, h.knots]

theorem driver (h : Alike r s) (g : r.sec) : r.driver = s.driver := by
  have f : r.masks.filter (· ≠ r.anchor) = s.masks.filter (· ≠ s.anchor) := by
    rw [← h.anchor]
    ext i
    simp only [Finset.mem_filter]
    refine and_congr_left fun n => ?_
    have nr : i ∉ r.pegs := by rwa [sec_pegs g, Finset.mem_singleton]
    rw [masks r i nr, masks s i (by rwa [← h.pegs]), h.play]
  unfold Head.Score.driver
  rw [f]

theorem vel (h : Alike r s) (k : Kit m K) : k.vel r = k.vel s := by
  simp only [Kit.vel, h.anchor, Hard.vertex, Hard.label, Hard.pool, h.knots]

variable (b : Roll m K)

theorem yawHard (h : Alike r s) (i j) :
    b.yawHard i (r.hard j) = b.yawHard i (s.hard j) := by
  funext
  simp only [Roll.yawHard, h.exc_at, Roll.vote, Hard.label, Hard.pool, h.knots]

theorem pitchNormal (h : Alike r s) : b.pitchNormal r = b.pitchNormal s := by
  funext
  simp only [Roll.pitchNormal, h.horns, h.yawHard]

theorem pitchExc (h : Alike r s) : b.pitchExc r = b.pitchExc s := by
  funext
  simp only [Roll.pitchExc, h.pegs, h.exc_at, h.yawHard]

theorem model (h : Alike r s) : b.model r = b.model s := by
  funext
  simp only [Roll.model, h.anchor, h.pattern, h.pitchNormal, h.pitchExc,
    Roll.plane, Roll.vote, Hard.label, Hard.pool, h.knots]

theorem listen (h : Alike r s) (n : r.pegs.Nonempty) : b.listen r = b.listen s := by
  funext
  simp only [Roll.listen, ← h.pegs, h.horns, ite_eq_left n, h.pitchNormal, h.pitchExc]

theorem beta (h : Alike r s) : b.beta r = b.beta s := by
  simp only [Roll.beta, h.pattern]

variable (k : Kit m K)

theorem q (h : Alike r s) : k.q r = k.q s := by
  funext
  simp only [Kit.q, Kit.p, h.model, Kit.upper, Kit.frame, Kit.wing, h.anchor]

end Alike
end

/-! ## Primitive multipliers suffice -/

namespace Static

theorem sec (g : c.Static) (i) (h : (c.r i).sec) : c.Sec :=
  fun j => by rw [(g.alike j i).sec]; exact h

theorem pure (g : c.Static) (i) (h : Kit.pure (c.r i) (c.η i)) : c.Pure := by
  intro j
  simp only [Kit.pure, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨⟨g.sec i h.1.1 j, by rw [← (g.alike i j).driver h.1.1]; exact h.1.2⟩, g.whistle i j h.2⟩

end Static

abbrev MK {n : Type} (V : c.VType) (f : c.Stamp → Matrix n n K) : Prop :=
  ∀ i j, MultK V (fun p => f p i j)

abbrev VK {n : Type} (V : c.VType) (f : c.Stamp → n → K) : Prop :=
  ∀ i, MultK V (fun p => f p i)

namespace MultK

variable {f g : c.Stamp → K}

theorem const (b) : MultK V (fun _ => b) :=
  Mult.const _

theorem mul (hf : MultK V f) (hg : MultK V g) :
    MultK V (fun p => f p * g p) := by
  simpa [MultK] using Mult.mul hf hg

theorem add (hf : MultK V f) (hg : MultK V g) :
    MultK V (fun p => f p + g p) := by
  simpa [MultK] using Mult.add hf hg

theorem neg (hf : MultK V f) : MultK V (fun p => -f p) := by
  simpa [MultK] using Mult.neg hf

theorem sub (hf : MultK V f) (hg : MultK V g) :
    MultK V (fun p => f p - g p) := by
  simpa [MultK] using Mult.sub hf hg

theorem sum {n : Type} {t : Finset n} {x : c.Stamp → n → K}
    (h : ∀ i, MultK V (fun p => x p i)) : MultK V (fun p => ∑ i ∈ t, x p i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i s n ih =>
    simp only [Finset.sum_insert n]
    exact add (h i) ih

end MultK

namespace MK

variable {n : Type} {f g : c.Stamp → Matrix n n K}

theorem const (b : Matrix n n K) : MK V (fun _ => b) := fun _ _ => MultK.const _

theorem tr (h : MK V f) : MK V (fun p => (f p)ᵀ) := fun i j => h j i

variable [Fintype n]

theorem mul (h : MK V f) (k : MK V g) : MK V (fun p => f p * g p) :=
  fun i j => MultK.sum fun l => (h i l).mul (k l j)

theorem vec (h : MK V f) {x} (k : VK V x) : VK V (fun p => f p *ᵥ x p) :=
  fun i => MultK.sum fun l => (h i l).mul (k l)

end MK

open SW.Rosen

private theorem vk4 {a b d e} (i : MultK V a) (j : MultK V b) (k : MultK V d) (l : MultK V e) :
    VK V (fun p => ![a p, b p, d p, e p]) := by
  intro t
  fin_cases t
  · exact i
  · exact j
  · exact k
  · exact l

private theorem mkmetric {f} (h : MK V f) : MK V (fun p => metric (f p)) := by
  intro i
  fin_cases i
  · exact fun _ => MultK.const _
  · exact vk4 (MultK.const 0) (h 0 0) (h 0 1) (MultK.const 0)
  · exact vk4 (MultK.const 0) (h 1 0) (h 1 1) (MultK.const 0)
  · exact fun _ => MultK.const _

private theorem mkmodel (r : Head.Score m K) {f} (h : MK V f) :
    VK V (fun p => c.kit.b.model r (f p)) := by
  simp only [Roll.model]
  cases r.pattern
  case single =>
    intro i
    simp only [Roll.plane, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine MultK.sum (fun j => (MultK.const _).mul ?_)
    let v := c.kit.b.vel (r.hard r.anchor).pool j
    change MultK V (fun p => Roll.ray (f p) v i)
    simp only [Roll.ray, div_eq_mul_inv]
    have hdot : MultK V (fun p => v ⬝ᵥ (f p *ᵥ v)) :=
      MultK.sum (fun s => (MultK.const _).mul (h.vec (x := fun _ => v) (fun _ => .const _) s))
    exact vk4 (.const 1) (.const (v 0)) (.const (v 1)) (hdot.mul (.const 2⁻¹)) i
  all_goals exact fun _ => MultK.const _

omit [Zoom] [E.Size] in
theorem model_zero {R : Type} [Field R] (b : Roll m R) (r : Head.Score m R) (a d : Sym R) :
    b.model r a 0 = b.model r d 0 := by
  simp only [Roll.model]
  cases r.pattern
  case single =>
    simp only [Roll.plane, Finset.sum_apply, Pi.smul_apply]
    rfl
  all_goals rfl

theorem Issued.free (g : c.Issued) (p : c.Stamp) :
    c.kit.Free p.r p.η p.a c.skin.fee :=
  (g.issued.responds _ (g.has _)).free _ (g.patches _ p.mem)

private theorem uniform {f : c.Stamp → K}
    (h : ∀ p q, f p = f q) : MultK V f := by
  cases isEmpty_or_nonempty c.Stamp with
  | inl e => rw [show f = fun _ => 0 from funext fun p => isEmptyElim p]; exact .const _
  | inr e =>
    obtain ⟨p⟩ := e
    rw [show f = fun _ => f p from funext (fun q => h q p)]
    exact .const _

namespace Static

variable (s : Static c)

include s

theorem stretch (i j) : c.kit.stretch (c.r i) = c.kit.stretch (c.r j) := by
  simp only [Kit.stretch, (s.alike i j).beta]

theorem p0 (p q : c.Stamp) : c.kit.p p.r p.a 0 = c.kit.p q.r q.a 0 := by
  simp only [Kit.p]
  have e : c.kit.b.model p.r = c.kit.b.model q.r := (s.alike _ _).model _
  rw [e]
  exact model_zero ..

end Static

namespace Stamp

variable (p : c.Stamp)

abbrev upper := c.kit.upper p.r p.a
abbrev vec := c.kit.p p.r p.a
abbrev velocity := c.kit.vel p.r
abbrev base := c.kit.b.base p.r
abbrev drive := c.kit.drive p.r p.η p.a
abbrev boost := Matrix.diagonal (c.kit.stretch p.r)
abbrev J := c.kit.jacobian p.r p.jac

end Stamp

namespace KeysBase

variable (k : KeysBase V) (g : c.Issued) (s : Static c)
include k

theorem upper : MK V Stamp.upper :=
  MK.mul k.frame (MK.tr k.frame)

include s

theorem vec : VK V Stamp.vec := by
  rcases isEmpty_or_nonempty A with h | ⟨⟨i⟩⟩
  · exact fun _ => uniform (fun p => isEmptyElim p.i)
  · have e : Stamp.vec = fun p : c.Stamp => c.kit.b.model (c.r i) p.upper := by
      funext p
      change c.kit.b.model (c.r p.i) p.upper = _
      rw [(s.alike p.i i).model]
    rw [e]
    exact mkmodel _ k.upper

theorem J : MK V Stamp.J :=
  MK.mul k.jac (show MK V Stamp.boost from fun _ _ =>
    uniform (by
      intro p q
      simp only [Stamp.boost, Stamp.r, s.stretch p.i q.i]))

theorem J_inv : MK V (fun p => p.J⁻¹) := by
  simp only [Stamp.J, Kit.jacobian, Matrix.mul_inv_rev]
  refine MK.mul ?_ k.inv
  exact fun _ _ => uniform (by intro p q; simp only [Stamp.r, s.stretch p.i q.i])

theorem J_abs : MultK V (fun p => |p.J.det|) := by
  simp only [Stamp.J, Kit.jacobian, Matrix.det_mul, abs_mul]
  exact k.det.mul (uniform (by intro p q; simp only [Stamp.r, s.stretch p.i q.i]))

private theorem coframe (j) : VK V (fun p => co p.lower p.frame p.velocity j) := by
  have e : VK V Stamp.velocity := fun _ => uniform (by
    intro p q
    simp only [Stamp.velocity, Stamp.r, (s.alike p.i q.i).vel])
  have w : VK V (fun p => p.frameᵀ j) := fun i => k.frame i j
  have x := MK.vec k.lower w
  have d : MultK V (fun p => p.frameᵀ j ⬝ᵥ p.velocity) := MultK.sum fun i => (w i).mul (e i)
  exact vk4 (.const _) (x 0) (x 1) d

theorem pol (i) : MK V (fun p => c.kit.h p.r p.a i) := by
  intro j l
  have a := k.coframe s 0
  have b := k.coframe s 1
  simp only [Kit.h, SW.pols]
  fin_cases i
  · exact ((a j).mul (a l)).sub ((b j).mul (b l))
  · exact ((a j).mul (b l)).add ((b j).mul (a l))

include g

theorem gauge : VK V (fun p => c.kit.v p.r p.a) := by
  simp only [Kit.v]
  by_cases h : ∃ i, (c.r i).exc
  · obtain ⟨i, hi⟩ := h
    have hx (p : c.Stamp) : p.r.exc := ((s.alike p.i i).exc).trans hi
    have hv : ¬ c.Sec := by
      intro hs
      have := (g.issued.responds _ (g.has i)).regular (hs i)
      simp [r] at hi
      rw [hi] at this
      contradiction
    simp only [ite_eq_left (hx _), (g.free _).square]
    exact fun j => (k.sq hv).mul ((mkmetric k.upper).vec (k.vec s) j)
  · have hx (p : c.Stamp) : ¬p.r.exc := fun e => h ⟨_, e⟩
    simp only [ite_eq_right (hx _)]
    exact fun j => uniform (by intro p q; simp only [s.p0 p q])

theorem inv_base : MultK V (fun p => p.base⁻¹) := by
  rcases isEmpty_or_nonempty A with h | ⟨⟨i⟩⟩
  · exact uniform (fun p => isEmptyElim p.i)
  simp only [Stamp.base, Stamp.r, Roll.base]
  have pat (p : c.Stamp) := (s.alike p.i i).pattern
  have ang (p : c.Stamp) := (s.alike p.i i).anchor
  simp only [pat, ang]
  cases e : (c.r i).pattern
  case soft =>
    have q := k.harmonic (c.r i).anchor (by
      intro j
      rw [(s.alike i j).anchor]
      have play := (show c.skin.Legal _ from (g.has j).mem).play
      exact ⟨anchor_play play,
        by simp [(s.alike j i).pegs, pegs_soft e]⟩)
    simp only [mul_inv_rev]
    exact (MultK.const _).mul ((MultK.const _).mul (q.mul (.const _)))
  all_goals exact uniform (fun _ _ => rfl)

omit g in
theorem inv_drive (h : c.Sec) (n : ¬c.Pure) : MultK V (fun p => p.drive⁻¹) := by
  rcases isEmpty_or_nonempty A with h' | ⟨⟨i⟩⟩
  · exact uniform (fun p => isEmptyElim p.i)
  have d (p : c.Stamp) := (s.alike p.i i).driver (h _)
  simp only [Stamp.drive, Stamp.r, Kit.drive, Roll.driver, d]
  cases e : (c.r i).driver with
  | none =>
    have hn (j) : (c.r j).driver = none := ((s.alike j i).driver (h j)).trans e
    exact k.torque h (fun j he => n (s.pure j (by simp [Kit.pure, h j, hn j, he]))) hn
  | some x =>
    have a (p : c.Stamp) := (s.alike p.i i).anchor
    have q := k.harmonic x (fun j => driver_play (h _) (((s.alike j i).driver (h j)).trans e))
    simp only [Option.isSome_some, ite_true, Option.elim, mul_inv_rev, a]
    exact (MultK.const _).mul q

omit k g s [Request] [Design] [Forecast] [E.Size] in
private theorem volume_id (x y : K) :
    x * (x⁻¹ * |x| * y^2)⁻¹ = |x| * (y⁻¹ * y⁻¹) := by
  rw [mul_inv, mul_inv, inv_inv, ← mul_assoc, pow_two, mul_inv, ← mul_assoc x x]
  congr 1
  rw [← pow_two, ← sq_abs, pow_two, mul_assoc]
  by_cases h : |x| = 0 <;> simp [h]

private theorem factor : MultK V (fun p => p.J.det *
    clipInv c.kit.tiny (c.kit.vol p.r p.a p.jac)) := by
  have h (p : c.Stamp) : p.J.det * clipInv c.kit.tiny (c.kit.vol p.r p.a p.jac)
      = |p.J.det| * (p.quarter⁻¹ * p.quarter⁻¹) := by
    have e := (g.free p).vol
    dsimp only at e
    change clipInv _ (c.kit.vol _ _ p.jac) = _ at e
    have d : clipInv c.kit.tiny (c.kit.jacobian p.r p.jac).det = _ := (g.free p).det.2.1
    rw [e, Kit.vol]
    erw [d]
    exact volume_id ..
  simp only [h]
  exact (k.J_abs s).mul (k.quarterInv.mul k.quarterInv)

/-- The primitives unlock all actions of the cipher. -/
theorem keys : Keys V := by
  have n : MultK V (fun p => clipInv c.kit.tiny p.base) := by
    have e (p : c.Stamp) : clipInv c.kit.tiny p.base = p.base⁻¹ := (g.free p).base
    simp only [e]
    exact k.inv_base g s
  exact {
    pure := s.pure
    sec := s.sec
    cut := k.cut
    jac := k.J s
    ijac := by
      change MK V (fun p => clipMat c.kit.tiny p.J)
      have e (p : c.Stamp) : clipMat c.kit.tiny p.J = p.J⁻¹ := (g.free p).det.2.2
      simp only [e]
      exact k.J_inv s
    scale := uniform (f := fun p => clipInv c.kit.tiny (c.kit.size p.r)) (by
      intro p q; simp only [Kit.size, Stamp.r, (s.alike p.i q.i).beta])
    iscale := uniform (f := fun p => c.kit.size p.r) (by
      intro p q; simp only [Kit.size, Stamp.r, (s.alike p.i q.i).beta])
    m := mkmetric k.lower
    u := mkmetric k.upper
    p := k.vec s
    v := k.gauge g s
    iq := by
      intro hs
      change MultK V (fun p => clipInv c.kit.tiny p.q)
      have e (p : c.Stamp) : clipInv c.kit.tiny p.q = p.q⁻¹ := (g.free p).square
      simp only [e]
      exact k.sq hs
    h := k.pol s
    amp := by
      change MultK V (fun p => clipInv c.kit.tiny p.quarter)
      have e (p : c.Stamp) : clipInv c.kit.tiny p.quarter = p.quarter⁻¹ := (g.free p).quarter
      simp only [e]
      exact k.quarterInv
    iamp := k.quarter
    b := fun _ =>
      uniform (f := fun p => -clipInv c.kit.tiny (c.kit.p p.r p.a 0)) (by
        intro p q; rw [s.p0 p q])
    factor := k.factor g s
    n1 := (Mult.const KC.I).mul n
    n2 := by
      change Mult V (fun p => (↑(clipInv c.kit.tiny p.base) : KC)^2)
      simp only [pow_two]
      exact Mult.mul n n
    socket := by
      intro h hn
      change Mult V (fun p => -KC.I * (↑(clipInv c.kit.tiny p.drive) : KC))
      have e (p : c.Stamp) : clipInv c.kit.tiny p.drive = p.drive⁻¹ :=
        (g.free p).socket (h _) (Bool.eq_false_iff.mpr (mt (s.pure _) hn))
      simp only [e]
      exact (Mult.const _).mul (k.inv_drive s h hn)
  }

end KeysBase

end Cipher

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre
