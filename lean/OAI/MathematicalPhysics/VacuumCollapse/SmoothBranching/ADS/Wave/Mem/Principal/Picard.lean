module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapGal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Compact contraction in longitude

Both the principal modulation and the scalar Schur solve use
fixed points on spaces of Lipschitz curves. The contraction can
come from the large logarithm: a gain better than haze, not
necessarily of power type. We use compactness; shelves of curves
with bounds on size and Lipschitz constant are compact in the sense
of `CompactZ`. We can apply a projection (for symmetry or mean
conditions) to get a candidate for iteration. Minimizing the sup
residual then gives exact solution in K.

We also need liftability of this solution with parameters. To avoid
any uniform Lipschitz hypotheses we use a countable search over
shelves and detection of inequalities via shrinkage of residuals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

open scoped ZoomCalc.KGrow

set_option linter.unusedSectionVars false

variable [Zoom]

abbrev Profile (I : Type) := I → K → K × K

variable {I : Type} [Finite I]
variable [IntegrationTheory] [GenericTheory] [GalTheory]

structure Ink (x : Profile I) : Prop where
  per (i) : PeriodicAngle (x i)
  lifts (i) : Lifts (x i)
  lip (i) : ∃ L, ∀ s t, Cart.size (x i s - x i t) ≤ L * |s-t|

def Flow {P R : Type} [Reps P R] (x : P → Profile I) : Prop :=
  ∀ i, Lifts fun z : P × K => x z.1 i z.2

def Peek (b : Budget) (M : K) (x : Profile I) : Prop :=
  ∀ i t, Cart.size (x i t) ≲ₖ[b] M

structure Slant (b : Budget) (M a e : K) (x : Profile I) : Prop where
  peek : Peek b M x
  diff (i t) : Cart.size (x i (t+a) - x i t) ≲ₖ[b] M*e

/-- Contraction in the profile sup norm on a possibly restricted domain. -/
structure Shrinks (V : Profile I → Prop) (T : Profile I → Profile I) : Prop where
  ink {x} : V x → Ink x
  next {x} : V x → V (T x)
  shrink {x y M} : V x → V y → Peek haze M (x-y) →
    ∃ c, c ≺ₖ[haze] (1:K) ∧ Peek haze (c*M) (T x - T y)

/-- The shelf argument. We have a sequence of sup radii `A n`.
On any of these scales `pi` projects to the domain; on one of them we can
control size and Lipschitz on our own scales (`D`: angular speed)
and then the iteration improves the bounds by a tiny factor. -/
structure Pier (A : ℕ → K) (V : Profile I → Prop)
    (pi T : Profile I → Profile I) : Prop extends Shrinks V T where
  project {x n} : Ink x → Peek haze (A n) x → V (pi x)
  keep {x} : V x → pi x = x
  berth : ∃ (n : ℕ) (D : K), ∀ {x a e}, Ink x →
    D*a ≲ₖ[haze] e → e ≲ₖ[haze] 1 → Slant haze (A n) a e x →
      ∃ c, c ≺ₖ[haze] 1 ∧ Slant haze (c*A n) a e (T (pi x))

/-- Pier with parameters; note no uniformity in the choice of berth. -/
structure Harbor {P R : Type} [Reps P R] (A : ℕ → K)
    (V : P → Profile I → Prop) (pi T : P → Profile I → Profile I) : Prop where
  pier (p) : Pier A (V p) (pi p) (T p)
  project {X S} [Reps X S] {p : X → P} {x} :
    Lifts p → Flow x → (∀ z, Ink (x z)) → Flow (fun z => pi (p z) (x z))
  step {X S} [Reps X S] {p : X → P} {x} :
    Lifts p → Flow x → (∀ z, V (p z) (x z)) → Flow (fun z => T (p z) (x z))

variable {x y : Profile I} {b : Budget} {M N : K}

open ZoomCalc.Cart

theorem pair_cost {z : K × K} :
    size z ≲ₖ[b] M ↔ z.1 ≲ₖ[b] M ∧ z.2 ≲ₖ[b] M := by
  rw [fog_size_iff]
  exact ⟨fun h => ⟨h (.inl ()),h (.inr ())⟩, fun h j => by
    cases j
    · exact h.1
    · exact h.2⟩

theorem pair_size (z : K × K) : size z ≤ M ↔ |z.1| ≤ M ∧ |z.2| ≤ M := by
  rw [size_le_iff]
  exact ⟨fun h => ⟨h.2 (.inl ()),h.2 (.inr ())⟩, fun h =>
    ⟨(abs_nonneg _).trans h.1, fun j => by
      cases j
      · exact h.1
      · exact h.2⟩⟩

/-! ## Sup -/

def frame := (boxZ (-K.pi) K.pi).set
private theorem fixed : CompactZ frame := MeasureZ.compact_set _
private theorem wrap (t : K) : wrapAngle t ∈ frame := by
  rw [frame, boxZ_set_k]
  exact Set.Icc_subset_uIcc (abs_le.mp (abs_wrapAngle_le_pi t))

def levelAt (x : Profile I) (t : K) := size (fun i => x i t)
def level (x : Profile I) := Classical.epsilon (IsGreatest (levelAt x '' frame))

namespace Ink

variable (h : Ink x)
include h

private theorem spec : IsGreatest (levelAt x '' frame) (level x) := by
  obtain ⟨t,ht,m⟩ := fixed.exists_isMaxOn ⟨_,wrap 0⟩
    ((LiftsOn.pi fun i => h.lifts i).post lifts_size |>.restrict _)
  rw [level]
  apply Classical.epsilon_spec
  refine ⟨_,⟨_,ht,rfl⟩,?_⟩
  rintro _ ⟨_,ht',rfl⟩
  exact m ht'

theorem lower (t) : levelAt x t ≤ level x :=
  h.spec.2 ⟨_,wrap t,((PeriodicAngle.pi h.per).post size).wrapAngle_eq t⟩

theorem nn : 0 ≤ level x := (size_nonneg _).trans (h.lower 0)

theorem le (i t) : size (x i t) ≤ level x :=
  size_le_iff.mpr ⟨h.nn,fun j => (size_le_iff.mp (h.lower t)).2 ⟨i,j⟩⟩

theorem peek : Peek b M x ↔ level x ≲ₖ[b] M := by
  refine ⟨fun le => ?_,fun r i t => (.trans (.of_le (size_nonneg _) (h.le i t)) r)⟩
  obtain ⟨t,-,e⟩ := h.spec.1
  rw [←e,levelAt,fog_size_iff]
  rintro ⟨i,j⟩
  exact fog_size_iff.mp (le i t) j

theorem nonpos (n : level x ≤ 0) : x = 0 :=
  funext fun i => funext fun t => size_eq_zero.mp (((h.le i t).trans n).antisymm (size_nonneg _))

theorem sub (g : Ink y) : Ink (x - y) where
  per i := (h.per i).sub (g.per i)
  lifts i := (h.lifts i).sub (g.lifts i)
  lip i := by
    obtain ⟨L,l⟩ := h.lip i
    obtain ⟨J,j⟩ := g.lip i
    refine ⟨L+J,fun t s => ?_⟩
    simp only [Pi.sub_apply]
    rw [sub_sub_sub_comm, sub_eq_add_neg, add_mul]
    apply (size_add_le ..).trans
    rw [size_neg]
    exact add_le_add (l t s) (j t s)

theorem level_le {y z : Profile I} (g : Ink y) (f : Ink z) (e : x = y + z) :
    level x ≤ level y + level z := by
  obtain ⟨t,-,et⟩ := h.spec.1
  rw [←et,e]
  exact (size_add_le ..).trans (add_le_add (g.lower t) (f.lower t))

end Ink

variable {P R : Type} [Reps P R]

theorem Flow.sub {x y : P → Profile I} (h : Flow x) (g : Flow y) : Flow (fun p => x p - y p) :=
  fun i => (h i).sub (g i)

theorem Flow.level {x : P → Profile I} (h : Flow x) (g : ∀ p, Ink (x p)) :
    Lifts (fun p => level (x p)) :=
  LiftsOn.maxOn (f := fun p => levelAt (x p))
    (((LiftsOn.pi h).post lifts_size).restrict _) fixed (fun p _ => (g p).spec)

/-! ## Stability -/

private theorem cut {c x y : K} (g : x ≲ₖ[haze] c*y) (h : c ≺ₖ[haze] 1) :
    |x| ≤ |y|/2 := by
  by_cases e : y=0
  · rw [e,mul_zero,kbound_zero_iff] at g
    rw [e,g]; simp
  have : x ≺ₖ[haze] y/2 := by kgrow [h,g,e]
  simpa [abs_div] using this.lt.le

variable {V : Profile I → Prop} {pi T : Profile I → Profile I} {A : ℕ → K}

namespace Shrinks

variable (h : Shrinks V T)
include h

theorem half (a : V x) (b : V y) : level (T x - T y) ≤ level (x-y)/2 := by
  have i := (h.ink a).sub (h.ink b)
  have t := (h.ink (h.next a)).sub (h.ink (h.next b))
  obtain ⟨_,c,p⟩ := h.shrink a b (i.peek.mpr .rfl)
  simpa only [abs_of_nonneg i.nn,abs_of_nonneg t.nn] using cut (t.peek.mp p) c

theorem stability (a : V x) (b : V y) :
    level (x-y) ≤ 2 * level (x - T x - (y - T y)) := by
  have j := h.ink (h.next a)
  have k := h.ink (h.next b)
  have t := ((h.ink a).sub (h.ink b)).level_le
    (((h.ink a).sub j).sub ((h.ink b).sub k)) (j.sub k) (by abel)
  linarith [h.half a b]

theorem unique (a : V x) (b : V y) (e : T x = x) (f : T y = y) : x = y := by
  have c := h.half a b
  rw [e,f] at c
  exact sub_eq_zero.mp (((h.ink a).sub (h.ink b)).nonpos (by linarith))

theorem pay (a : V x) (g : V y) (d : Peek b M (x - T x - (y - T y))) :
    Peek b M (x-y) := by
  have i := (h.ink a).sub (h.ink g)
  rw [(((h.ink a).sub (h.ink (h.next a))).sub
    ((h.ink g).sub (h.ink (h.next g)))).peek] at d
  exact i.peek.mpr ((KBound.of_le i.nn (h.stability a g)).trans (by kgrow [d]))

end Shrinks

theorem level_zero : level (0 : Profile I) = 0 := by
  have h : Ink (0 : Profile I) := {
    per := fun _ => .const _
    lifts := fun _ => .const _
    lip := fun _ => ⟨0,by simp [size_zero]⟩ }
  obtain ⟨_,_,e⟩ := h.spec.1
  rw [←e]
  exact size_zero

/-! ## Compact shelves -/

namespace Rack

private abbrev Slot (I : Type) := I → MapZ K K × MapZ K K
private def out (w : Slot I) : Profile I := fun i t => ((w i).1 t, (w i).2 t)
private def boxK (M L : K) : Set (MapZ K K) :=
  {f | PeriodicAngle f ∧ (∀ t, |f t| ≤ |M|) ∧ ∀ s t, |f s - f t| ≤ |L| * |s-t|}
private def box (M L : K) : Set (Slot I) :=
  {w | ∀ i, w i ∈ boxK M L ×ˢ boxK M L}

private structure On (M L : K) (x : Profile I) : Prop where
  ink : Ink x
  size (i t) : size (x i t) ≤ |M|
  lip (i s t) : Cart.size (x i s - x i t) ≤ |L| * |s-t|

variable {L : K}

private theorem compact : CompactZ (box (I := I) M L) :=
  CompactZ.pi fun _ => (compact_scalar_curve ..).prod (compact_scalar_curve ..)

private theorem nonempty : (box (I := I) M L).Nonempty := by
  let z : MapZ K K := ⟨_, .const 0⟩
  have hz : z ∈ boxK M L := ⟨.const _, by simp [z], fun s t => by
    simp only [z, sub_self, abs_zero]; positivity⟩
  exact ⟨fun _ => (z,z),fun _ => ⟨hz,hz⟩⟩

private theorem unpack {w : Slot I} (h : w ∈ box M L) : On M L (out w) := by
  have lip i s t : size (out w i s - out w i t) ≤ |L| * |s-t| :=
    (pair_size _).mpr ⟨(h i).1.2.2 s t,(h i).2.2.2 s t⟩
  exact ⟨⟨fun i => (h i).1.1.pair (h i).2.1,
    fun i => (w i).1.lifts.pair (w i).2.lifts,
    fun i => ⟨_,lip i⟩⟩, fun i t =>
      (pair_size _).mpr ⟨(h i).1.2.1 t, (h i).2.2.1 t⟩, lip⟩

private theorem On.pack (h : On M L x) : ∃ w ∈ box M L, out w = x := by
  refine ⟨fun i => (⟨_,(h.ink.lifts i).fst⟩, ⟨_,(h.ink.lifts i).snd⟩), fun i =>
    ⟨⟨(h.ink.per i).post Prod.fst, ?_,?_⟩, ⟨(h.ink.per i).post Prod.snd,?_,?_⟩⟩, rfl⟩
  · exact fun t => ((pair_size _).mp (h.size i t)).1
  · exact fun s t => ((pair_size _).mp (h.lip i s t)).1
  · exact fun t => ((pair_size _).mp (h.size i t)).2
  · exact fun s t => ((pair_size _).mp (h.lip i s t)).2

private theorem flow {w : P → Slot I} (hw : Lifts w) : Flow (fun p => out (w p)) := by
  intro i
  have g := ((LiftsOn.id (A := P × K) (U := Set.univ)).fst.post hw).apply i
  exact (MapZ.apply g.fst (.snd .id)).pair (MapZ.apply g.snd (.snd .id))

private theorem On.peek (h : On M L x) : Peek haze M x := fun i t =>
  .of_abs_le (by rw [abs_of_nonneg (size_nonneg _)]; exact h.size i t)

/-- The berth condition maps some shelf into itself (after projection). -/
private theorem maps (h : Pier A V pi T) :
    ∃ n L, ∀ x, On (A n) L x → On (A n) L (T (pi x)) := by
  obtain ⟨n,D,good⟩ := h.berth
  refine ⟨n,A n*D,fun x u => ?_⟩
  have pass (a : K) (r : D*a ≲ₖ[haze] 1) := good (a:=a) u.ink .rfl r
    ⟨u.peek, fun i t => KBound.of_abs_le (by
      rw [abs_of_nonneg (size_nonneg _), ← mul_assoc, abs_mul]
      simpa only [add_sub_cancel_left] using u.lip i (t+a) t)⟩
  obtain ⟨_,k,p⟩ := pass 0 (by rw [mul_zero]; exact .zero)
  have small {z m c : K} (k : c ≺ₖ[haze] 1) (g : z ≲ₖ[haze] c*m) : z ≤ |m| :=
    (le_abs_self _).trans ((cut g k).trans (half_le_self (abs_nonneg _)))
  refine ⟨h.ink (h.next (h.project u.ink u.peek)), fun i t => small k (p.peek i t),fun i s t => ?_⟩
  rw [← abs_mul]
  by_cases e : D*(s-t) ≲ₖ[haze] 1
  · obtain ⟨_,k',p'⟩ := pass _ e
    have := p'.diff i t
    rw [add_sub_cancel] at this
    exact small k' (by kgrow [this])
  · have ez : (1:K) ≲ₖ[haze] D*(s-t) := by kgrow [e]
    apply small k
    rw [fog_size_iff]
    intro j
    rw [map_sub, Pi.sub_apply]
    have d := (fog_size_iff.mp (p.peek i s) j).sub (fog_size_iff.mp (p.peek i t) j)
    exact d.trans (by kgrow [ez])

end Rack

/-! ## Test families

We often state lift lemmas using arbitrary global test families without
domain restriction. This costs nothing.
-/

omit [Zoom] [IntegrationTheory] [GenericTheory] [GalTheory] in
theorem lift_test {B S : Type} [Reps B S] {f : P → B} {s : Set P}
    (h : ∀ {X D} [Reps X D] {x : X → P}, Lifts x → (∀ i, x i ∈ s) → Lifts (fun i => f (x i))) :
    LiftsOn f s := by
  let := Reps.subtype (· ∈ s)
  have l : Lifts (Subtype.val : s → P) := ⟨id, fun _ _ _ hr => hr⟩
  obtain ⟨g,hg⟩ := h l fun i => i.property
  exact ⟨g,fun p hp _ hr => hg (Set.mem_univ (⟨p,hp⟩:s)) hr⟩

omit [Zoom] [IntegrationTheory] [GenericTheory] [GalTheory] in
theorem lift_app {A Q B S : Type} [Reps A Q] [Reps B S] {x : P → A} {f : A → B} {s : Set A}
    (h : LiftsOn f s) (l : Lifts x) (r : ∀ p, x p ∈ s) : Lifts (fun p => f (x p)) :=
  h.comp l (fun _ _ => r _)

open Rack

namespace Harbor

variable {V : P → Profile I → Prop} {pi T : P → Profile I → Profile I}
variable (h : Harbor A V pi T)
include h

private theorem residual {X D} [Reps X D] {p : X → P} {x}
    (l : Lifts p) (g : Flow x) (v : ∀ z, V (p z) (x z)) :
    Lifts (fun z => level (T (p z) (x z) - x z)) :=
  ((h.step l g v).sub g).level fun z =>
    let j := h.pier (p z)
    (j.ink (j.next (v z))).sub (j.ink (v z))

private theorem root (p : P) :
    ∃ x, V p x ∧ T p x = x ∧ ∃ n L, On (A n) L x := by
  let j := h.pier p
  obtain ⟨n,L,m⟩ := maps j
  let y (w : Slot I) := pi p (out w)
  let R (x) := level (T p x - x)
  have v w (g : w ∈ box (A n) L) : V p (y w) := j.project (unpack g).ink (unpack g).peek
  have l : LiftsOn (fun w => R (y w)) (box (A n) L) :=
    lift_test fun g k => h.residual (.const p)
      (h.project (.const p) (flow g) (fun z => (unpack (k z)).ink))
      (fun z => v _ (k z))
  obtain ⟨w,hw,mn⟩ := compact.exists_isMinOn Rack.nonempty l
  have a := v _ hw
  have b := j.next a
  have i : On (A n) L (T p (y w)) := m _ (unpack hw)
  obtain ⟨u,hu,eu⟩ := i.pack
  have eq : y u = T p (y w) := (congrArg (pi p) eu).trans (j.keep b)
  have d : R (y w) ≤ R (y u) := mn hu
  rw [eq] at d
  have s : R (T p (y w)) ≤ R (y w)/2 := j.half b a
  have e : T p (y w) = y w :=
    sub_eq_zero.mp (((j.ink b).sub (j.ink a)).nonpos (show R (y w) ≤ 0 by linarith))
  rw [e] at i
  exact ⟨_,a,e,n,L,i⟩

theorem exists_fixed (p : P) : ∃ x, V p x ∧ T p x = x :=
  let ⟨_,a,e,_⟩ := h.root p
  ⟨_,a,e⟩

variable {x : P → Profile I} (v : ∀ p, V p (x p)) (e : ∀ p, T p (x p) = x p)
include v e

private theorem packed (p : P) :
    ∃ (n j : ℕ), On (A n) (mon (-j)) (x p) := by
  obtain ⟨_,a,b,n,L,k⟩ := h.root p
  rw [(h.pier p).unique a (v p) b (e p)] at k
  obtain ⟨q,c⟩ := exists_price L
  obtain ⟨j,r⟩ := exists_nat_gt (-q)
  have d : High (-j) L := ⟨_,by linarith,c⟩
  refine ⟨n,j,k.ink,k.size,fun i s t => (k.lip i s t).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (high_iff_kstrict.mp d).lt.le (abs_nonneg _)

omit h v e in
private theorem project_detect {X D Y S : Type} [Reps X D] [Reps Y S] {U : Set Y}
    {F : X × Y → Prop} (c : CompactZ U) (d : DetectOn (Set.univ ×ˢ U) F) :
    DetectOn Set.univ (fun x => ∃ y ∈ U, F (x,y)) := by
  obtain ⟨_,m⟩ := c
  refine d.exists_compact _ (fun _ a => m.sound a) (fun _ a => ?_)
  obtain ⟨_,b,c⟩ := m.complete a
  exact ⟨_,c,b⟩

/-- Search for a witness to a strict inequality about a solution coordinate.
It is safe to try each compact shelf. -/
private theorem detect (i : I) (l : Index (K × K))
    (F : K → K → K) (lF : Lifts (Function.uncurry F))
    (dF : ∀ a s t, F a t ≤ F a s + |s-t|) :
    DetectOn Set.univ (fun z : (P × K) × K => 0 < F z.2 (coord (x z.1.1 i z.1.2) l)) := by
  let D (z : (P × K) × K) (y : Profile I) :=
    F z.2 (coord (y i z.1.2) l) - 2 * level (T z.1.1 y - y)
  have r (n j : ℕ) : DetectOn Set.univ
      (fun z => ∃ w ∈ box (A n) (mon (-j)), 0 < D z (pi z.1.1 (out w))) := by
    refine project_detect (F := fun a => 0 < D a.1 (pi a.1.1.1 (out a.2)))
      compact (.lt (.const 0) (lift_test ?_))
    intro X S _ w lw k
    have c z := unpack (k z).2
    have lp := lw.fst.fst.fst
    have y := h.project lp (flow lw.snd) (fun z => (c z).ink)
    have a := ((LiftsOn.id.pair lw.fst.fst.snd).post (y i)).coord.apply l
    exact ((lw.fst.snd.pair a).post lF).sub
      ((LiftsOn.const _).mul (h.residual lp y (fun z =>
        (h.pier _).project (c z).ink (c z).peek)))
  apply (DetectOn.exists_countable (fun n => DetectOn.exists_countable (r n))).congr
  rintro ⟨⟨p,t⟩,a⟩ _
  let g := h.pier p
  simp only [D, sub_pos]
  constructor
  · rintro ⟨_,_,w,b,f⟩
    let y := pi p (out w)
    have u : V p y := g.project (unpack b).ink (unpack b).peek
    have st := g.stability (v p) u
    rw [e, sub_self, zero_sub, neg_sub] at st
    have d := (size_le_iff.mp (((g.ink (v p)).sub (g.ink u)).le i t)).2 l
    rw [Pi.sub_apply,Pi.sub_apply,map_sub,Pi.sub_apply] at d
    change 2 * level (T p y - y) < F a (coord (y i t) l) at f
    linarith [dF a (coord (x p i t) l) (coord (y i t) l)]
  · intro d
    obtain ⟨n,j,k⟩ := h.packed v e p
    obtain ⟨w,b,f⟩ := k.pack
    exact ⟨n,j,w,b,by rwa [f,g.keep (v p),e,sub_self,level_zero,mul_zero]⟩

theorem joint : Flow x := by
  refine fun i => .of_coord (.pi (fun l => liftsOn_iff_graph.mpr ?_))
  rw [Set.univ_prod_univ]
  exact ⟨(h.detect v e i l (fun a t => t-a) (.sub (.snd .id) (.fst .id))
      (fun _ s t => by linarith [neg_le_abs (s-t)])).congr (fun _ _ => sub_pos),
    (h.detect v e i l (fun a t => a-t) (.sub (.fst .id) (.snd .id))
      (fun _ s t => by linarith [le_abs_self (s-t)])).congr (fun _ _ => sub_pos)⟩
end Harbor

/-! ## Pointwise edge tests -/

section
variable {X R : Type} [Reps X R]
variable {b : Budget} [Wispy b] (hb : haze ≤ b)
variable {e : K} (he : e ≲ₖ[b] 1)

/-- Spot with two points and a tilt, without higher parameter tests. -/
def edge (x y : X) (a : K) : Spot X where
  b := b
  hb := hb
  n := 0
  cost := e
  small := he
  see i _ := if i then y else x
  tilt i _ := if i then a else 0

open ZoomCalc.Cart
variable {x y : X} {a : K}
variable {A D : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A D]
variable [ArcTheory] {f : X → K → A}

theorem gem_edge (l : Lifts (Function.uncurry f)) (p : ∀ x, PeriodicAngle (f x))
    (h : ∀ t, size (f x t) ≲ₖ[b] M)
    (g : ∀ t, size (f y t) ≲ₖ[b] M)
    (d : ∀ t, size (f y (t+a) - f x t) ≲ₖ[b] e*M) : Gem (edge hb he x y a) M f := by
  refine ⟨p,l,fun t => ⟨fun i => ?_,?_⟩⟩
  · cases i
    · exact Fog.const (h (t+0))
    · exact Fog.const (g (t+a))
  · change Fog b 0 (e*M) (fun _ => f y (t+a) - f x (t+0))
    rw [add_zero]
    exact Fog.const (d t)

variable {hb he}

theorem Gem.start (h : Gem (edge hb he x y a) M f) (t) : size (f x t) ≲ₖ[b] M :=
  h.bound false zero_mem_delta _

theorem Gem.edge (h : Gem (edge hb he x y a) M f) (t) :
    size (f y (t+a) - f x t) ≲ₖ[b] e*M := by
  have c : size (f y (t+a) - f x (t+0)) ≲ₖ[b] e*M := (h.streak t).diff.center
  rwa [add_zero] at c

end

/-- Parameters on which we don't test for jointness. -/
structure Ice (X : Type) where val : X

section
omit [Zoom] [IntegrationTheory] [GenericTheory] [GalTheory]
variable {X : Type}

instance : Reps (Ice X) (Ice X) where
  Reads a x := Ev (x = a)
  exists_reads a := ⟨a, .of_forall rfl⟩
  unique h g := by
    have ⟨_,e,d⟩ := (h.and g).exists
    exact e.symm.trans d
  congr h g := (h.and g).mono fun ⟨e,d⟩ => d.symm.trans e

variable {B S : Type} [Reps B S]

theorem over_ice {f : Ice X → P → B} (h : ∀ x, Lifts (f x)) :
    Lifts (Function.uncurry f) := by
  choose g m using h
  refine ⟨fun p => g p.1 p.2, ?_⟩
  rintro ⟨x,p⟩ _ w hw
  refine (m x (Set.mem_univ p) hw.2).congr ?_
  have e : Ev (w.1 = x) := hw.1
  filter_upwards [e] using fun i e => by rw [e]

theorem ice (f : Ice X → B) : Lifts f := by
  choose g m using (fun x => exists_reads (f x))
  exact ⟨fun x => g x, fun x _ _ h => (m x).congr
    ((show Ev (_ = x) from h).mono fun e => by rw [← e])⟩

end

section Projection

variable [ArcTheory]

structure Form (r : I → I) (x : Profile I) extends Ink x where
  twist (i t) : x (r i) (t + K.pi) = x i t
  mean (i) : integralZ circleZ (x i) = 0

def unmean (x : Profile I) : Profile I :=
  fun i t => x i t - integralZ circleZ (x i)

def window (r : I → I) (x : Profile I) : Profile I :=
  unmean (fun i t => (2:K)⁻¹ • (x i t + x (r i) (t + K.pi)))

def shiftProfile (x : Profile I) (a : K) : Profile I := fun i t => x i (t+a)

namespace Ink

theorem constant (c : I → K × K) : Ink (fun i _ => c i) where
  per i := .const _
  lifts i := .const _
  lip i := ⟨0,fun _ _ => by rw [sub_self,size_zero,zero_mul]⟩

theorem zero : Ink (0 : Profile I) := constant _

theorem neg (h : Ink x) : Ink (-x) := by rw [← zero_sub]; exact zero.sub h
theorem add (h : Ink x) (g : Ink y) : Ink (x+y) := by rw [← sub_neg_eq_add]; exact h.sub g.neg

theorem smul (h : Ink x) (c : K) : Ink (c • x) where
  per i := (h.per i).post (c • ·)
  lifts i := (LiftsOn.const c).smul (h.lifts i)
  lip i := by
    obtain ⟨L,g⟩ := h.lip i
    refine ⟨|c| * L, fun s t => ?_⟩
    change size (c • x i s - c • x i t) ≤ _
    rw [← smul_sub,size_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (g s t) (abs_nonneg _)

theorem shift (h : Ink x) (a : K) : Ink (shiftProfile x a) where
  per i := (h.per i).translate _
  lifts i := (LiftsOn.id.add (.const a)).post (h.lifts i)
  lip i := by
    obtain ⟨L,l⟩ := h.lip i
    exact ⟨L, fun s t => by simpa only [shiftProfile,add_sub_add_right_eq_sub] using l (s+a) (t+a)⟩

theorem reindex (h : Ink x) (r : I → I) : Ink (x ∘ r) :=
  ⟨fun _ => h.per _,fun _ => h.lifts _,fun _ => h.lip _⟩

theorem unmean (h : Ink x) : Ink (unmean x) := h.sub (constant _)

theorem window (h : Ink x) (r : I → I) : Ink (window r x) :=
  ((h.add ((h.shift K.pi).reindex r)).smul _).unmean
end Ink

variable {r : I → I}

namespace Form

theorem sub (h : Form r x) (g : Form r y) : Form r (x-y) where
  toInk := h.toInk.sub g.toInk
  twist i t := congrArg₂ (· - ·) (h.twist i t) (g.twist i t)
  mean i := (integralZ_sub _ (x i) (y i)).trans (by rw [h.mean,g.mean,sub_self])

theorem zero : Form r 0 := ⟨.zero,fun _ _ => rfl,fun _ => integralZ_zero _⟩
theorem neg (h : Form r x) : Form r (-x) := by rw [← zero_sub]; exact zero.sub h
theorem add (h : Form r x) (g : Form r y) : Form r (x+y) := by rw [← sub_neg_eq_add]; exact h.sub g.neg

theorem smul (h : Form r x) (c : K) : Form r (c • x) where
  toInk := h.toInk.smul _
  twist i t := congrArg (c • ·) (h.twist i t)
  mean i := (integralZ_smul _ c (x i)).trans (by rw [h.mean,smul_zero])

theorem shift (h : Form r x) (a : K) : Form r (shiftProfile x a) where
  toInk := h.toInk.shift _
  twist i t := by unfold shiftProfile; rw [add_right_comm,h.twist]
  mean i := (circleZ_translate a (h.per i) (h.lifts i)).trans (h.mean i)

theorem unmean_eq (h : Form r x) : unmean x = x :=
  funext fun i => funext fun t => by rw [unmean,h.mean,sub_zero]

theorem window_eq (h : Form r x) : window r x = x := by
  refine (congrArg unmean (funext fun i => funext fun t => ?_)).trans h.unmean_eq
  rw [h.twist,← two_smul K, inv_smul_smul₀ (by norm_num : (2:K) ≠ 0)]

end Form

theorem form_unmean (h : Ink x) (t : ∀ i t, x (r i) (t + K.pi) = x i t) :
    Form r (unmean x) where
  toInk := h.unmean
  twist i a := by
    rw [unmean,t,←circleZ_translate K.pi (h.per (r i)) (h.lifts _),funext (t i)]
    rfl
  mean i := by unfold unmean; rw [integralZ_sub,integralZ_const,circleZ_mass,one_smul,sub_self]

theorem form_window (h : Ink x) (inv : Function.Involutive r) :
    Form r (window r x) := by
  apply form_unmean ((h.add ((h.shift K.pi).reindex r)).smul _)
  intro i t
  change (2:K)⁻¹ • (x (r i) _ + x (r (r i)) (t + K.pi + K.pi)) =
    (2:K)⁻¹ • (x i t + x (r i) _)
  rw [inv,add_assoc,←two_mul, (h.per i).step,add_comm]

variable {s : Spot P}

def Shimmer (s : Spot P) (M : K) (x : P → Profile I) : Prop :=
  ∀ i, Gem s M (fun p => x p i)

theorem Shimmer.unmean {x : P → Profile I} (h : Shimmer s M x) :
    Shimmer s M (fun p => unmean (x p)) :=
  fun i => (h i).sub (h i).mean

theorem Shimmer.window {x : P → Profile I} (h : Shimmer s M x) (r) :
    Shimmer s M (fun p => window r (x p)) := by
  unfold Principal.window
  apply Shimmer.unmean
  intro i
  have c : (2:K)⁻¹ ≲ₖ[s.b] 1 := by kgrow []
  simpa only [one_mul,sub_neg_eq_add] using
    (Gem.constK c).smul ((h i).add ((h (r i)).shift (-K.pi)))

variable {a e : K}

theorem Shimmer.slant {x : P → Profile I} {p : P} [Wispy b] {hb : haze ≤ b}
    {he : e ≲ₖ[b] 1} (h : Shimmer (edge hb he p p a) M x) : Slant b M a e (x p) :=
  ⟨fun i => (h i).start,fun i t => mul_comm e M ▸ (h i).edge t⟩

theorem slant_shimmer [Wispy b] (hb : haze ≤ b) (he : e ≲ₖ[b] 1) (p : P)
    (h : Ink x) (g : Slant b M a e x) :
    Shimmer (edge hb he p p a) M (fun _ => x) :=
  fun i => gem_edge hb he ((LiftsOn.id.snd).post (h.lifts i)) (fun _ => h.per i)
    (g.peek i) (g.peek i) (mul_comm M e ▸ g.diff i)

theorem Slant.window (g : Slant haze M a e x) (h : Ink x) (he : e ≲ₖ[haze] 1) (r) :
    Slant haze M a e (window r x) :=
  ((slant_shimmer le_rfl he (0:K) h g).window r).slant

theorem Peek.slant (g : Peek b M x) : Slant b M 0 1 x :=
  ⟨g, fun _ _ => by rw [add_zero,sub_self,size_zero]; exact .zero⟩

theorem Peek.window (g : Peek haze M x) (h : Ink x) (r) :
    Peek haze M (window r x) :=
  (g.slant.window h .rfl r).peek

theorem Shimmer.flow {x : P → Profile I} (h : Shimmer s M x) : Flow x :=
  fun i => (h i).lifts

theorem Flow.window {x : P → Profile I} (h : Flow x) (g : ∀ p, Ink (x p)) (r) :
    Flow (fun p => window r (x p)) := by
  rcases isEmpty_or_nonempty P with h0|⟨⟨p⟩⟩
  · exact fun _ => ⟨0,fun z => isEmptyElim z.1⟩
  let M := Principal.level (x p)
  have pe : Peek haze M (x p) := (g p).peek.mpr .rfl
  have sh : Shimmer (edge le_rfl (.refl 1) p p 0) M x :=
    fun i => gem_edge _ _ (h i) (fun z => (g z).per i) (pe i) (pe i)
      (fun _ => by rw [add_zero,sub_self,size_zero]; exact .zero)
  exact (sh.window r).flow

end Projection

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal
