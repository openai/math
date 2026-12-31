module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Blend
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Stage -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.BlendAPI

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

-- internal

set_option autoImplicit false

noncomputable section

/-!
# Interpolation of matching solutions ([V] K)

The aim in a parameter family is to solve at finitely many interpolation nodes
and then recover solutions at arbitrary parameters from a blend.
We use through-the-tick compatibility `Blend.RowsTo`: the coefficients
across the nodes satisfy the level relations at each tone (as for values
of a polynomial of prescribed degree), with a particular weighted-average
interpolant. This relation propagates through the equations. And all
other conditions, notably matching of the two expansions, are preserved by
affine combinations, given weight bounds.
-/

open ER Veil Focus Focus.Rows

variable {h : Hub} {K : Scale} {ι : Type} [Fintype ι] {b : ℋ (Blend ι)}
  {c : ℋ (ι → Coil)} {d : ℋ Coil} {z : Tick}

-- begin internal

section
open scoped Accelerate

variable {f : Face} {l : Front} {B : Branch} {n m : ℕ} {i : Tone}

namespace Weave
open scoped Price

variable {b : Blend ι} {S : Set Pt} {x : Pt}

/-- Local version of blend compatibility (in the domain variables),
including smoothness. -/
structure Web (b : Blend ι) (S : Set Pt) (z : Tick)
    (u : ι → Sheet) (v : Sheet) : Prop where
  left (j : ι) : Soft S z (u j)
  right : Soft S z v
  rel (x : Pt) (_ : x ∈ S) : b.RowsTo z (fun j => atPt x (u j)) (atPt x v)

variable {u u' : ι → Sheet} {v v' : Sheet}

theorem Web.add (p : Web b S z u v) (q : Web b S z u' v') :
    Web b S z (fun j => u j + u' j) (v+v') where
  left j := (p.left j).add (q.left j)
  right := p.right.add q.right
  rel x hx := (p.rel x hx).add (q.rel x hx)

theorem Web.mul (p : Web b S z u v) (q : Web b S z u' v') (hz : z ≤ b.cap) :
    Web b S z (fun j => u j * u' j) (v*v') where
  left j := (p.left j).mul (q.left j)
  right := p.right.mul q.right
  rel x hx := by
    simp only [atPt_mul]
    exact (p.rel x hx).mul (q.rel x hx) hz

theorem Web.vec (p : Web b (f.zone h) z u v) (s : Fin 4) :
    Web b (f.zone h) z (fun j => f.vec s (u j)) (f.vec s v) where
  left j := (p.left j).vec s
  right := p.right.vec s
  rel x hx i hi := by
    simp only [coef_atPt, coef_vec, Z]
    exact (Blend.Rel.pd
      (Face.open_zone.eventually_mem hx |>.mono fun y hy => p.rel y hy i hi)
      (fun j => (p.left j i hi x hx).diff le_top)
      ((p.right i hi x hx).diff le_top) s).smul _

theorem Web.ang (p : Web b S z u v) :
    Web b S z (fun j => angDer (u j)) (angDer v) where
  left j := (p.left j).ang
  right := p.right.ang
  rel x hx i hi := (p.rel x hx i hi).map (timesCLM (Complex.I*i.k)).toLinearMap

theorem pass (hh : h.Good) (hz : z ≤ b.cap) :
    Pass h (fun _ : Option ι => f) (fun s =>
      Web b (f.zone h) z (fun j => s (some j)) (s none)) where
  atom r := ⟨fun _ => .atom hh r, .atom hh r, fun _ _ _ _ => .const _⟩
  add := Web.add
  mul p q := p.mul q hz
  vec s _ p := p.vec s
  ang := Web.ang

variable {w : ι → W} {v₀ : W}

theorem meanD_rel (p : ∀ x ∈ h.dom, b.Rel z (fun j => w j x) (v₀ x))
    (qw : ∀ j, AllSmooth h.dom (w j)) (qv : AllSmooth h.dom v₀)
    (s : Fin 3) (hx : x ∈ h.dom) :
    b.Rel z (fun j => meanD s (w j) x) (meanD s v₀ x) := by
  have mem {t : ℝ} (ht : t ∈ Set.uIcc 0 1) : dilate t x ∈ h.dom := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact Hub.dilate_dom (by price) hx
  apply Blend.Rel.of_equation; intro r a e
  unfold meanD
  simp only [← intervalIntegral.integral_smul]
  rw [← intervalIntegral.integral_finsetSum]
  · apply intervalIntegral.integral_congr
    intro t ht
    exact (Blend.Rel.pd
      (h.open_dom.eventually_mem (mem ht) |>.mono fun y hy => p y hy)
      (fun j => ((qw j).cOn _ (mem ht)).diff le_top)
      ((qv.cOn _ (mem ht)).diff le_top) s.succ).equation e
  · intro j _
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have a := (((qw j).cOn _ (mem ht)).pd (l := ⊤) s.succ le_top).continuousAt
    have d : ContinuousAt (fun t => dilate t x) t := by unfold dilate; fun_prop
    exact (continuousAt_const.smul (a.comp (f := fun t => dilate t x) d)).continuousWithinAt

theorem smooth_meanD (p : AllSmooth h.dom v₀) (s : Fin 3) : AllSmooth h.dom (meanD s v₀) :=
  Ev.const_iff.mp ((p.regular (G := ordinary)).meanD s).smooth

/-- Compatibility for spatial Taylor coefficients. -/
theorem spatial_rel (p : ∀ x ∈ h.dom, b.Rel z (fun j => w j x) (v₀ x))
    (qw : ∀ j, AllSmooth h.dom (w j)) (qv : AllSmooth h.dom v₀)
    (hx : x ∈ h.cyl) (n : ℕ) :
    b.Rel z (fun j => spatial n (w j) x) (spatial n v₀ x) := by
  induction n generalizing w v₀ with
  | zero =>
    simp only [spatial_zero]
    exact p _ (Hub.center_dom hx)
  | succ n ih =>
    simp only [spatial]
    exact .sum fun s _ => (ih (fun _ => meanD_rel p qw qv s)
      (fun j => smooth_meanD (qw j) s) (smooth_meanD qv s)).smul _

theorem cell_rel (p : b.RowsTo z u v) {δ : Bool}
    (s : Tick.mk n δ ≤ z) (k : ℤ) :
    b.Rel ⟨n, δ⟩ (fun j => cell n k δ (u j)) (cell n k δ v) := by
  rcases scheduled n k δ with ⟨i, rfl, rfl, rfl⟩|bad
  · simp only [cell_self]; exact p i s
  · simp only [cell_nil bad]; exact .const _

theorem lift (hh : h.Good) (qu : ∀ j, Tame h.dom z (u j)) (qv : Tame h.dom z v)
    (p : b.RowsTo z u v) (f : Face) :
    Web b (f.zone h) z (fun j => f.ofSmooth (u j)) (f.ofSmooth v) where
  left j := ((qu j).lift hh f).soft
  right := (qv.lift hh f).soft
  rel x hx i hi := by
    cases f with
    | outer => exact Blend.rel_pi.mp (p i hi) x
    | inner =>
      simp only [coef_atPt, Face.ofSmooth]
      simp only [← cell_self, inset_cell, Finset.sum_apply]
      apply Blend.Rel.sum; intro n _
      have l : Tick.mk (i.n-4*n) i.δ ≤ i.tick := ⟨Nat.sub_le .., le_rfl⟩
      exact (spatial_rel
        (fun x _ => Blend.rel_pi.mp (cell_rel p (l.trans hi) _) x)
        (fun j => (Silk.cellwise (qu j) (l.trans hi)).estimates)
        ((Silk.cellwise qv (l.trans hi)).estimates) hx n).mono l

theorem weave (hh : h.Good) (hz : z ≤ b.cap) {c : ι → Coil} {d : Coil}
    (a : ∀ j, Bare h f z (c j)) (t : Bare h f z d)
    (p : ∀ l, b.RowsTo z (fun j => c j l) (d l)) (r : Read) :
    Web b (f.zone h) z (fun j => (c j).read h f r) (d.read h f r) :=
  (pass hh hz).read (fun i => i.elim d c)
    (fun l => lift hh (fun j => (a j).bg l) (t.bg l) (p _) f)
    (fun l => ⟨fun j => ((a j).front l).soft, (t.front l).soft,
      fun x _ i hi => Blend.rel_pi.mp (p (.front f l) i hi) x⟩)
    r

theorem rel_constant {E : Type*} [AddCommGroup E] [Module ℝ E]
    {w : ι → E} {v₀ a : E} (p : b.Rel z w v₀) (e : ∀ j, w j = a) :
    v₀ = a := by
  rw [← p.eq, show w = fun _ => a from funext e]
  exact (Blend.Rel.const (B := b) (t := z) _).eq

theorem van (p : b.RowsTo z u v) (hi : i.tick ≤ z)
    (e : ∀ j, Vanishes S (u j) i) : Vanishes S v i :=
  fun x hx => rel_constant (Blend.rel_pi.mp (p i hi) x) fun j => e j x hx

theorem real (p : b.RowsTo z u v) (hi : i.tick ≤ z)
    (e : ∀ j, RealTone S (u j) i) : RealTone S v i := by
  intro x hx
  rw [← (Blend.rel_pi.mp (p i.opp (by simpa)) x).eq,
    ← (Blend.rel_pi.mp (p i hi) x).eq]
  simp only [Blend.avg, fun j => e j x hx, star_sum, star_smul, star_trivial]

theorem joint_avg {w w' : ι → W} {a : ℝ}
    (p : ∀ j, Joint h a n m (w j) (w' j)) :
    Joint h a n m (b.avg w) (b.avg w') :=
  Finset.sum_hom_rel Joint.zero fun j _ _ => ((p j).rsmul _).add

theorem win_avg (p : ∀ j, Plain h f n (w j) ∧ Win h f n (w j))
    (e : Set.EqOn (b.avg w) v₀ (f.zone h)) : Win h f n v₀ := by
  suffices Plain h f n (b.avg w) ∧ Win h f n (b.avg w) from this.2.congr this.1 e
  refine Finset.sum_induction _ (fun v => Plain h f n v ∧ Win h f n v) ?_ ?_ ?_
  · rintro _ _ ⟨pu, qu⟩ ⟨pv, qv⟩
    exact ⟨pu.add pv, qu.add qv pu pv⟩
  · exact ⟨.zero, .vanish .zero (by intro x _; rfl)⟩
  · intro j _
    let L := b.wt j • ContinuousLinearMap.id ℝ ℂ
    exact ⟨(p j).1.clm L, (p j).2.clm (p j).1 L⟩

end Weave

namespace Weave

structure Panel (h : Hub) (K : Scale) (z : Tick)
    (b : ℋ (Blend ι)) (c : ℋ (ι → Coil)) (d : ℋ Coil) : Prop where
  good : h.Good
  scenes (j : ι) : Scene h K (through z) (c j)
  cap : Ev (z ≤ b.cap)
  wt (j : ι) : K.Bd 0 (b.wt j)
  rel : Ev (∀ l, b.RowsTo z (fun j => c j l) (d l))

namespace Panel
variable (p : Panel h K z b c d)
include p

theorem dom (j : ι) : K.g.Dom (b.wt j) 1 := Scale.Bd.zero_iff.mp (p.wt j)

theorem regular_avg {w : ℋ (ι → W)}
    (q : ∀ j, Regular K.g h.dom (w j)) : Regular K.g h.dom (b.avg w) :=
  Regular.sum _ fun j _ => (Regular.const (p.dom j)).smul (q j)

theorem imprint_avg {w : ℋ (ι → W)}
    (q : ∀ j, Imprint h K f l n (w j)) : Imprint h K f l n (b.avg w) := by
  unfold Blend.avg
  refine Imprint.sum _ (r := fun j => b.wt j • w j) fun j => ?_
  have a : K.g.Dom (Complex.ofReal (b.wt j)) 1 := by
    apply Scale.Bd.zero_iff.mp
    intro t ht
    simpa using p.wt j t ht
  exact (q j).smul p.good a

theorem bg (hi : i.tick ≤ z) : Coil.Background h K d i where
  regular l := by
    apply (p.regular_avg (w := fun j => coef i (c j (.bg l)))
      fun j => ((p.scenes j).bg i hi).regular l).congr h.open_dom
    evt [p.rel] with r
    exact fun x _ => congrFun (r (.bg l) i hi).eq x
  slot l := by
    evt [p.rel, Ev.forall_finite.mpr fun j => ((p.scenes j).bg i hi).slot l] with r q
    exact ⟨real (r _) hi fun j => (q j).1, fun s => van (r _) hi fun j => (q j).2 s⟩
  base l e := by
    evt [p.rel, Ev.forall_finite.mpr fun j => ((p.scenes j).bg i hi).base l e] with r q
    exact fun x hx => rel_constant (Blend.rel_pi.mp (r (.bg l) i hi) x) fun j => q j x hx

theorem stamps (f : Face) (hi : i.tick ≤ z) : Stamps h K f i d := by
  intro l
  have q := fun j => (p.scenes j).stamps f i hi l
  constructor
  · apply (p.imprint_avg (w := fun j => coef i (c j (.front f l)))
      fun j => (q j).toImprint).congr
    evt [p.rel] with r
    exact fun x _ => congrFun (r (.front f l) i hi).eq x
  · intro S w s
    evt [p.rel, Ev.forall_finite.mpr fun j => (q j).pin s] with r a
    exact fun x hx => rel_constant (Blend.rel_pi.mp (r (.front f l) i hi) x) fun j => a j hx

theorem layout : Layout h K (through z) d where
  bg _ := p.bg
  stamps f _ := p.stamps f
  seam n m δ s t k l := by
    evt [p.rel, Ev.forall_finite.mpr fun j => (p.scenes j).seam n m δ s t k l] with r q
    rw [← (cell_rel (r _) s k).eq, ← (cell_rel (r _) t k).eq]
    exact joint_avg q

theorem web (f : Face) (r : Read) :
    Ev (Web b (f.zone h) z (fun j => (c j).read h f r) (d.read h f r)) := by
  have s : (through z).has f z := le_rfl
  evt [p.cap, p.rel, (p.layout.cast s).fabric.bare,
    Ev.forall_finite.mpr fun j => ((p.scenes j).cast s).fabric.bare] with q u v a
  exact weave p.good q a v u r

theorem scene : Scene h K (through z) d where
  toLayout := p.layout
  honest f i s l := by
    evt [p.rel, Ev.forall_finite.mpr fun j => (p.scenes j).honest f i s l] with r q
    exact real (r _) s q
  wave f i s _ l := by
    evt [p.web f (f.live l), Ev.forall_finite.mpr fun j => (p.scenes j).fullWave f s l] with r q
    exact fun x hx => rel_constant (r.rel x hx i s) fun j => q j x hx
  eik f i s B := by
    evt [p.web f (.eik B), Ev.forall_finite.mpr fun j => (p.scenes j).eik f i s B,
      Ev.forall_finite.mpr fun j => ((p.scenes j).read p.good s (.eik B)).plain] with r q a
    refine win_avg (b := b) (fun j => ⟨a j, q j⟩) fun x hx => ?_
    simpa only [Blend.avg, Finset.sum_apply, Pi.smul_apply, coef_atPt] using (r.rel x hx i s).eq

end Panel

theorem rowsTo (hz : Ev (z ≤ b.cap)) (rel : Ev (∀ l, b.RowsRel (fun i => c i l) (d l))) :
    Ev (∀ l, b.RowsTo z (fun i => c i l) (d l)) := by
  evt [hz, rel] with hz rel
  exact fun l i hi => rel l i (hi.trans hz)

end Weave

theorem liftTip_avg (b : Blend ι) {u : ι → Trace} {v : Trace}
    (hh : h.Good) (e : Set.EqOn (b.avg u) v h.unit) {x : Pt} (hx : x ∈ h.punct) (l : IdS) :
    liftTip h B v x l = b.avg (fun j => liftTip h B (u j) x l) := by
  simp only [liftTip_apply, ← e (hh.label_unit B hx)]
  simp only [Blend.avg, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul]

end

-- end internal

namespace Coil
open Weave -- internal

/-- Interpolation for solutions through a fixed order. -/
public theorem interpolate (hh : h.Good) (hc : ∀ i : ι, Works h K (c i) z)
    (hz : Ev (z ≤ b.cap)) (wt : ∀ i : ι, K.Bd 0 (b.wt i))
    (rel : Ev (∀ l, b.RowsRel (fun i => c i l) (d l))) :
    Works h K d z := /-impl-/
  (Panel.scene ⟨hh, fun j => (hc j).scene, hz, wt, rowsTo hz rel⟩).spec

/-- The leading insertion condition also interpolates, provided
the tip data are averaged as well. -/
public theorem Starts.interpolate {s : ℋ (ι → Tip)} {t : ℋ Tip}
    (hc : ∀ i : ι, Starts h (c i) z (s i))
    (hz : Ev (z ≤ b.cap)) (rel : Ev (∀ l, b.RowsRel (fun i => c i l) (d l)))
    (tip : Ev (∀ j : Tone, j.tick = z →
      Set.EqOn (b.avg fun i => s i j.k) (t j.k) h.unit)) (hh : h.Good) :
    Starts h d z t := /-impl-/
  { lower l i hi := by
      evt [rowsTo hz rel, Ev.forall_finite.mpr fun j => (hc j).lower l i hi] with r a
      exact fun x hx => rel_constant (Blend.rel_pi.mp (r l i hi.le) x) fun j => a j hx
    quiet l e i hi := by
      evt [rowsTo hz rel, Ev.forall_finite.mpr fun j => (hc j).quiet l e i hi] with r a
      exact fun x hx => rel_constant (Blend.rel_pi.mp (r l i hi.le) x) fun j => a j hx
    wave l i hi := by
      evt [rowsTo hz rel, Ev.forall_finite.mpr fun j => (hc j).wave l i hi, tip] with r a e
      intro x hx
      have q := (Blend.rel_pi.mp (r (.front .outer (.amp l)) i hi.le) x).eq.symm
      refine q.trans ?_
      change b.avg (fun j => coef i ((c j).amp .outer l) x) = _
      rw [liftTip_avg b hh (e i hi) hx, liftTip_avg b hh (e i hi) hx]
      simp only [fun j => a j x hx, Blend.avg, smul_sub, Finset.sum_sub_distrib] }

end Coil

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
