module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Recovery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Chamber

/-!
# Closing the carrier solve by a contraction

On the normalized profiles we have an affine map whose linear part is
a contraction on all scales, including sup-and-step scales (angular
translation, step cost controlled in terms of the pace of the camp).
We use the internal compact-shelf argument of Picard. This produces
joint solutions without assuming a topological Banach fixed point
theorem for external functions.

We can test the sharp a priori bounds on solutions given in quite
a weak class (`Tray.Room`; a lifts condition along angles, not
requiring even an angular Lipschitz bound). In particular
the angular step estimate bootstraps
directly on a chosen step. The contraction only needs to be tested at
haze budget, even when the step estimates are at a different budget:
compare a maximizing error to the target.

* `Thinner.control`: this a priori argument for contracting maps.
* `Tune`: pointwise inversion assumptions.
* `Unison`: jointness and angular bounds enabling us to get existence
  and liftability over parameters (`Unison.solution`).
* `Tune.drop`: sharp bounds for the reconstructed solution.
* `chamberProvider`: assembling the results needed for venue inversion.
* Also ordinary estimates, for the probe analysis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc Ultra

open scoped ZoomCalc.KGrow
open Pack Hart
open Classical

set_option genSizeOf false
set_option genInjectivity false
set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Loom] [Selection] [Limit] [Hart.Theory]
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [FogTrapTheory] [QuadTheory] [ElemTheory] [GalTheory] [CLogTheory]
  [Tied] [ModeTheory] [LinChangeTheory] [FourierTheory]

open ZoomCalc.Cart Filter

variable {x y : PairProfile} {A B D a e : K} {b : Budget}

private theorem peak (p : ∀ i, PeriodicAngle (x i)) (l : ∀ i, Lifts (x i)) :
    ∃ i t, Peek haze (size (x i t)) x := by
  have c : CompactZ frame := MeasureZ.compact_set _
  have w t : wrapAngle t ∈ frame := by
    rw [frame,boxZ_set_k]
    exact Set.Icc_subset_uIcc (abs_le.mp (abs_wrapAngle_le_pi t))
  choose u _ h using fun i => c.exists_isMaxOn ⟨_,w 0⟩
    (((l i).post lifts_size).restrict frame)
  let := Fintype.ofFinite Index
  obtain ⟨i,_,k⟩ := Finset.exists_max_image Finset.univ
    (fun i => size (x i (u i))) Finset.univ_nonempty
  refine ⟨i,u i, fun j t => .of_le (size_nonneg _) ?_⟩
  rw [←(p j).wrapAngle_eq t]
  exact (h j (w t)).trans (k j (Finset.mem_univ _))

private theorem peak_sub (s : Sheet x) (a) :
    ∃ i t, ∀ j v, size (x j (v+a)-x j v) ≲ₖ[haze] size (x i (t+a)-x i t) :=
  peak (x := fun j v => x j (v+a)-x j v)
    (fun j => ((s.per j).translate _).sub (s.per j))
    (fun j => ((LiftsOn.id.add (.const a)).post (s.lifts j)).sub (s.lifts j))

private theorem pair_triangle {z u v : K × K} (e : z = u+v) :
    size z ≲ₖ size u + size v := e ▸ .of_le (size_nonneg _) (size_add_le ..)

theorem Peek.weaken (h : Peek haze A x) (hb : haze ≤ b) :
    Peek b A x := fun _ _ => (h ..).mono hb

theorem Peek.diff (h : Peek b A x) (i t a) :
    size (x i (t+a)-x i t) ≲ₖ[b] A := by
  rw [sub_eq_add_neg]
  refine (KBound.of_le (size_nonneg _) (size_add_le ..)).trans ?_
  rw [size_neg]; exact (h ..).add (h ..)

theorem Slant.increase (h : Slant b A a e x) (k : A ≲ₖ[b] B) :
    Slant b B a e x :=
  ⟨h.peek.mono k, fun _ _ => (h.diff ..).trans (k.mul .rfl)⟩

theorem Slant.plus (h : Slant b A a e x) (k : Slant b A a e y) :
    Slant b A a e (x+y) where
  peek i t := (KBound.of_le (size_nonneg _) (size_add_le ..)).trans
    ((h.peek i t).add (k.peek i t))
  diff i t := by
    simp only [Pi.add_apply,add_sub_add_comm]
    exact (KBound.of_le (size_nonneg _) (size_add_le ..)).trans
      ((h.diff i t).add (k.diff i t))

/-- A map on sheets, contracting on each paid step. -/
structure Thinner (D c : K) (L : PairProfile → PairProfile) : Prop where
  pace : 1 ≲ₖ[haze] D
  nz : c ≠ 0
  tiny : c ≺ₖ[haze] 1
  send {x : PairProfile} : Sheet x → Sheet (L x)
  sub {x y : PairProfile} : Sheet x → Sheet y → L (x-y) = L x - L y
  shrink {x : PairProfile} {a e M : K} : Sheet x → D*a ≲ₖ[haze] e → e ≲ₖ[haze] 1 →
    Slant haze M a e x → Slant haze (c*M) a e (L x)

namespace Thinner
variable {c : K} {L : PairProfile → PairProfile} (h : Thinner D c L)
include h

theorem zero : L 0 = 0 := by simpa using h.sub .zero .zero

theorem peek (s : Sheet x) (p : Peek haze A x) : Peek haze (c*A) (L x) :=
  (h.shrink s (by kgrow []) .rfl p.slant).peek

variable (hb : haze ≤ b) (s : Sheet x) (fixed : x = y + L x)
include hb s fixed

theorem sup (k : Peek b A y) : Peek b A x := by
  obtain ⟨i,t,p⟩ := peak s.per s.lifts
  have u := (h.peek s p) i t
  have e : x i t = y i t + L x i t := congrFun (congrFun fixed i) t
  have d : size (x i t) ≲ₖ[haze] size (y i t) := by
    kgrow [pair_triangle e,u,h.tiny]
  exact (p.weaken hb).mono ((d.mono hb).trans (k ..))

/-- A priori step estimate, allowing a looser budget for the
solution than we use for the contraction factor. Divide the
sup-difference by the sup to get a candidate step cost at haze. If
challenging the target cost then this pays for the contraction
estimate; so the difference must be controlled by that of the
forcing. -/
theorem control (fee : D*a ≲ₖ[b] e) (k : Slant b A a e y) :
    Slant b A a e x := by
  have u := h.sup hb s fixed k.peek
  obtain ⟨i,t,p⟩ := peak s.per s.lifts
  obtain ⟨j,v,q⟩ := peak_sub s a
  let M := size (x i t)
  let N := size (x j (v+a)-x j v)
  have ma : M ≲ₖ[b] A := u i t
  have nm : N ≲ₖ[haze] M := p.diff j v a
  suffices N ≲ₖ[b] A*e from ⟨u,fun _ _ => ((q ..).mono hb).trans this⟩
  by_contra n
  have m : M ≠ 0 := by kgrow [nm,n,hb]
  have e' : D*a ≲ₖ[haze] N/M := by kgrow [ma,fee,n,m,hb]
  have r : Slant haze M a (N/M) x := ⟨p,fun l w => by rw [mul_div_cancel₀ _ m]; exact q l w⟩
  have le := (h.shrink s e' (by kgrow [nm]) r).diff j v
  rw [mul_assoc,mul_div_cancel₀ _ m] at le
  have d : x j (v+a)-x j v = (y j (v+a)-y j v)+(L x j (v+a)-L x j v) := by
    conv => lhs; rw [fixed]
    exact add_sub_add_comm ..
  have echo : N ≲ₖ[haze] size (y j (v+a)-y j v) := by
    unfold N at *
    kgrow [pair_triangle d,le,h.tiny]
  exact n ((echo.mono hb).trans (k.diff j v))
end Thinner

/-! ### Producing solutions when the forcing has angular Lip -/

def backdrops (n : ℕ) := mon (-n)

theorem backdrop (w : K) : ∃ n, w ≲ₖ[haze] backdrops n := by
  obtain ⟨q,c⟩ := exists_price w
  obtain ⟨n,k⟩ := exists_nat_gt (-q)
  have e : High (-n) w := ⟨_,by linarith,c⟩
  exact ⟨n, by unfold backdrops; kgrow [high_iff_kstrict.mp e,haze_le_thin]⟩

private theorem rich_lip (h : Ink x) (d : 1 ≲ₖ[haze] D) :
    ∃ M, ∀ a e, D*a ≲ₖ[haze] e → Slant haze M a e x := by
  choose L k using h.lip
  let := Fintype.ofFinite Index
  obtain ⟨i,-,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => |L i|) Finset.univ_nonempty
  let M := |L i| + level x
  refine ⟨M,fun a e c => ⟨h.peek.mpr (.of_le h.nn (le_add_of_nonneg_left (abs_nonneg _))),
    fun j t => ?_⟩⟩
  have v := k j (t+a) t
  rw [add_sub_cancel_left] at v
  have l : |L j| ≤ M := (hi j (Finset.mem_univ _)).trans (le_add_of_nonneg_right h.nn)
  exact (KBound.of_le (size_nonneg _) v).trans (by kgrow [d,c,l])

theorem Sheet.dye [Wispy b] (s : Sheet x) (hb : haze ≤ b) {r : Slide b}
    (h : Slant b A r.a r.e x) : Dye (r.test hb) A (fun _ => x) :=
  ⟨fun _ => s,fun i =>
    gem_edge hb _ ((LiftsOn.id.snd).post (s.lifts i)) (fun _ => s.per i)
      (h.peek i) (h.peek i) (mul_comm A r.e ▸ h.diff i)⟩

theorem form_dye [Wispy b] (D) {hb : haze ≤ b}
    (h : ∀ r : Slide b, r.Pays D → Dye (r.test hb) A (fun _ => x)) :
    Form swap x :=
  ((h _ flat_pays).sheet 0).form (sliding_ink (D := D) (hb := hb)
    (fun i r k => (h r k).shimmer i))

namespace Thinner
variable {c : K} {L : PairProfile → PairProfile} (h : Thinner D c L)
include h

theorem pigment (f : Form swap x) : Form swap (L x) := by
  obtain ⟨M,k⟩ := rich_lip f.toInk h.pace
  exact form_dye D fun r a =>
    (h.send f.sheet).dye le_rfl (h.shrink f.sheet a r.small (k _ _ a))

theorem pier (w : Form swap y) :
    Pier backdrops (Form swap) (window swap) (fun x => y + L x) where
  ink a := a.toInk
  next f := w.add (h.pigment f)
  shrink f g p := by
    rw [add_sub_add_left_eq_sub,←h.sub f.sheet g.sheet]
    exact ⟨c,h.tiny,h.peek (f.sub g).sheet p⟩
  project k _ := form_window k swap_swap
  keep f := f.window_eq
  berth := by
    obtain ⟨M,k⟩ := rich_lip w.toInk h.pace
    obtain ⟨n,d⟩ := backdrop (M/c)
    have e : M ≲ₖ[haze] c * backdrops n := by kgrow [d,h.nz]
    exact ⟨n,D,fun f p q g => ⟨c,h.tiny,
      ((k _ _ p).increase e).plus
        (h.shrink (form_window f swap_swap).sheet p q (g.window f q swap))⟩⟩

theorem unique (s : Sheet x) (t : Sheet y) (w)
    (u : x = w + L x) (v : y = w + L y) : x = y := by
  have e : x-y = 0 + L (x-y) := by
    rw [zero_add,h.sub s t]
    exact (congrArg₂ (·-·) u v).trans (add_sub_add_left_eq_sub ..)
  have p : Peek haze 0 (x-y) :=
    h.sup le_rfl (s.sub t) e (fun _ _ => by rw [Pi.zero_apply,Pi.zero_apply,size_zero])
  apply sub_eq_zero.mp
  funext i ψ
  exact size_eq_zero.mp (show size ((x-y) i ψ) = 0 by kgrow [p i ψ])

end Thinner

/-! ### Applying the contraction -/

open Camp
variable {T : Troupe} {U : Tray T} {g : Record} {l : Bool}
variable {P R : Type} [Reps P R] {k : Skid P}

theorem dye_of_slant {X : P → PairProfile}
    (f : Flow X) (s : ∀ v, Sheet (X v)) (n : Slant k.b A k.run.a k.run.e (X k.x)) :
    Dye k.spot A X :=
  ⟨s,fun i => gem_edge _ _ (f i) (fun v => (s v).per i)
    (n.peek i) (n.peek i) (mul_comm A k.run.e ▸ n.diff i)⟩

theorem dye_eventually {X : P → PairProfile}
    (f : Flow X) (s : ∀ v, Sheet (X v)) (d : k.run.a = 0) :
    ∀ᶠ M in atTop, Dye k.spot M X := by
  obtain ⟨i,t,r⟩ := peak (s k.x).per (s k.x).lifts
  filter_upwards [eventually_bound k.b (size (X k.x i t)) one_ne_zero] with M h
  rw [mul_one] at h
  exact dye_of_slant f s ⟨(r.weaken k.hb).mono h,fun _ _ => by
    rw [d,add_zero,sub_self,size_zero]; exact .zero⟩

theorem Money.apron {s : Spot P} {q y} (h : Money U s q A A A y)
    (d : s.b = thin) : Apron U s q A y := by
  have a : A ≲ₖ[s.b] A*T.low := by rw [d]; kgrow [T.ledger 0]
  exact h.mono a a (by rw [d]; unfold tax; kgrow [])

theorem Run.blank {p : P → Camp T} (r : Run k p) (lock : l ≤ !T.primary) :
    Casting U k p l 0 1 A (fun _ => 0) :=
  ⟨r,lock,.zero r.scene.toShade,fun _ => .zero,Money.zero⟩

/-- Point conditions. -/
structure Tune (p : Camp T) (D : K) (g : Record) (l : Bool) : Prop
    extends p.Pace D where
  green : p.RegularStatic g
  lock : l ≤ !T.primary

section
variable {p : Camp T} {w z : Vars}
namespace Tune
variable (t : Tune p D g l)
include t

theorem run (h : k.run.Pays D) : Run k (fun _ => p) :=
  ⟨joint_const _ _ t.toStandard,D,t.toPace,h⟩

theorem qualitative (r : U.Room 1 w) (s : Sheet x) :
    U.Cutout p l w x (U.candidate p l w x) ∧ Sheet (U.step p g l w x) := by
  obtain ⟨M,m,d⟩ := ((r.dry_money one_ne_zero).and
    (dye_eventually (k := dry) (fun i => LiftsOn.id.snd.post (s.lifts i)) (fun _ => s) rfl)).exists
  rw [mul_one] at m
  have a := t.run (k := dry) (by change D*0 ≲ₖ[thin] 0; rw [mul_zero])
  have c : Casting U dry (fun _ => p) l 1 (tix 1) M (fun _ => w) :=
    ⟨a,t.lock,.one a.scene.toShade rfl .rfl,fun _ => r,m.apron rfl⟩
  exact ⟨(c.take d).cert 0,(c.shrink d t.green).sheet 0⟩

theorem thinner : Thinner D p.eps (U.step p g l 0) where
  pace := t.lower
  nz := t.eps_ne
  tiny := t.eps
  send s := (t.qualitative .zero s).2
  sub s u := by
    simpa using (t.qualitative (U := U) .zero s).1.step_sub
      (t.qualitative .zero u).1 t.toStandard g
  shrink {x a e M} s fee small sl := by
    let b : Slide haze := ⟨a,e,small⟩
    have c := (t.run (k := b.skid le_rfl) fee).blank (A := M) (U := U) t.lock
    have d := c.shrink (s.dye (r := b) le_rfl sl) t.green
    rw [mul_comm]
    have h := d.shimmer.slant
    rw [one_pow,mul_one] at h
    exact h

theorem affine (r : U.Room 1 w) (s : Sheet x) :
    U.step p g l w x = U.step p g l w 0 + U.step p g l 0 x := by
  have h := (t.qualitative r s).1.step_sub (t.qualitative r .zero).1 t.toStandard g
  rw [sub_self,sub_zero] at h
  rw [h,add_sub_cancel]

theorem equation (a : U.Answer p l w z) :
    U.profile p w z = U.step p g l w 0 + U.step p g l 0 (U.profile p w z) := by
  rw [←t.affine (a.data t.toStandard) a.sheet,a.fixed t.toStandard t.green]

theorem unique (a : U.Answer p l w z) {z'} (b : U.Answer p l w z') : z = z' := by
  have e := t.thinner.unique a.sheet b.sheet _ (t.equation a) (t.equation b)
  have c := a.cutout t.toStandard
  rw [e] at c
  exact c.unique (b.cutout t.toStandard) t.toStandard

theorem solve (r : U.Room 1 w) (s : Sheet x)
    (e : U.step p g l w 0 + U.step p g l 0 x = x) :
    U.Answer p l w (U.candidate p l w x) :=
  (t.qualitative r s).1.fixed t.toStandard r t.green s ((t.affine r s).trans e)

end Tune
end

variable {q : Timbre} {E : K}

theorem Script.joint {s : Spot P} {p : P → Camp T} {z}
    (h : Script U s p q A z) (r : ∀ v, U.Holds (z v)) :
    Vars.Joint z Set.univ := by
  suffices ∀ᶠ M in atTop, Money U s q M M M z by
    obtain ⟨_,k⟩ := this.exists; exact k.joint r
  have a (f : Clr → K) : ∀ᶠ M in atTop, ∀ i, f i ≲ₖ[s.b] M :=
    eventually_all.mpr fun i => by simpa using eventually_bound s.b (f i) one_ne_zero
  let F := (p s.eye).F
  filter_upwards [a (fun i => A*T.mat i*F i^2),a (fun i => A*F i),a (fun i => A*F i^2),
    a (fun i => A*T.pit i*F i),a (fun i => A*T.pit i),a (fun _ => A*T.low)] with
    M m f u n g w
  exact ⟨fun hi j => (h.m hi j).mono (m _),fun hi j => (h.f hi j).mono (f _),
    fun hi j => (h.u hi j).mono (u _),fun hi => (h.nu hi).mono (n _),
    fun hi j => (h.geo (U.pinned hi) j).mono (g _),h.b.mono (w 0)⟩

abbrev onSkid {b : Budget} [Wispy b] (hb : haze ≤ b) (v : P) (r : Slide b) : Skid P :=
  ⟨b,hb,v,r⟩

/-- Ready for solving, over a parameter family. Sup and angular
step bounds on the data are assumed (in a common budget). -/
structure Unison (U : Tray T) {b : Budget} [Wispy b] (hb : haze ≤ b)
    (p : P → Camp T) (D : P → K) (g : Record) (l : Bool)
    (q : Timbre) (E : K) (y : P → Vars) : Prop where
  tune (v) : Tune (p v) (D v) g l
  cast (v) : ∃ A, ∀ r : Slide b, r.Pays (D v) →
    Casting U (onSkid hb v r) p l q E A y

section
variable {p : P → Camp T} {X : P → PairProfile}

theorem Flow.empty [IsEmpty P] : Flow X :=
  fun _ => ⟨0,fun w => isEmptyElim w.1⟩

theorem Flow.plus (h : Flow X) {Y} (k : Flow Y) : Flow (fun v => X v + Y v) :=
  fun i => (h i).add (k i)

theorem Flow.pull (h : Flow X) {Q S : Type} [Reps Q S] {f : Q → P} (m : Lifts f) :
    Flow (fun v => X (f v)) :=
  fun i => (((LiftsOn.id.fst.post m).pair LiftsOn.id.snd).post (h i))

variable {D' : P → K}

theorem step_flow (j : Camp.Joint p) (t : ∀ v, Tune (p v) (D' v) g l)
    (f : Flow X) (s : ∀ v, Sheet (X v)) :
    Flow (fun v => U.step (p v) g l 0 (X v)) := by
  rcases isEmpty_or_nonempty P with h|⟨⟨v⟩⟩
  · exact .empty
  let k := onSkid le_rfl v (flat haze)
  obtain ⟨_,d⟩ := (dye_eventually (k := k) f s rfl).exists
  have a : Run k p := ⟨j,D' v,(t v).toPace,flat_pays⟩
  exact ((a.blank (t v).lock).shrink d (t v).green).shimmer.flow

namespace Unison
variable [Wispy b] {hb : haze ≤ b} {w : P → Vars}
variable (u : Unison U hb p D' g l q E w)
include u

theorem flat_cast (v) :
    ∃ M, Casting U (onSkid hb v (flat b)) p l q E M w :=
  let ⟨_,a⟩ := u.cast v; ⟨_,a _ flat_pays⟩

theorem forced (v) : Form swap (U.step (p v) g l (w v) 0) := by
  obtain ⟨M,a⟩ := u.cast v
  refine form_dye (hb := hb) (A := M*E^24*(p v).eps) (D' v) fun r h => ?_
  have d := (a r h).shrink .zero (u.tune v).green
  exact (d.sheet v).dye hb d.shimmer.slant

theorem harbor :
    Harbor backdrops (fun _ : P => Form swap) (fun _ => window swap)
      (fun v x => U.step (p v) g l (w v) 0 + U.step (p v) g l 0 x) where
  pier v := (u.tune v).thinner.pier (u.forced v)
  project _ f h := f.window h _
  step {Q _ _ jo _} _f f h := by
    rcases isEmpty_or_nonempty Q with e|⟨⟨z⟩⟩
    · exact .empty
    obtain ⟨_,c⟩ := u.flat_cast (jo z)
    exact ((c.shrink .zero (u.tune _).green).shimmer.flow.pull _f).plus
      (step_flow (c.joint.comp _f) (fun _ => u.tune _) f fun v => (h v).sheet)

theorem candidate_joint (f : Flow X) (s : ∀ v, Sheet (X v)) :
    Vars.Joint (fun v => U.candidate (p v) l (w v) (X v)) Set.univ := by
  rcases isEmpty_or_nonempty P with h|⟨⟨v⟩⟩
  · constructor <;> intros <;> exact ⟨0,fun t => isEmptyElim t⟩
  obtain ⟨M,c⟩ := u.flat_cast v
  obtain ⟨N,d,k⟩ := ((dye_eventually (k := onSkid hb v (flat b)) f s rfl).and
    (eventually_bound b M one_ne_zero)).exists
  rw [mul_one] at k
  have j := (c.mono k).take d
  exact j.script.joint fun z => (j.room z).toHolds

theorem solution :
    let W v := U.answer (p v) l (w v)
    (∀ v, U.Answer (p v) l (w v) (W v)) ∧ Vars.Joint W Set.univ := by
  choose X s e using u.harbor.exists_fixed
  have a (v) : U.Answer (p v) l (w v) (U.candidate (p v) l (w v) (X v)) :=
    let ⟨_,c⟩ := u.flat_cast v
    (u.tune v).solve (c.room v) (s v).sheet (e v)
  intro W
  have d : W = (fun v => U.candidate (p v) l (w v) (X v)) :=
    funext fun v => (u.tune v).unique (Classical.epsilon_spec ⟨_,a v⟩) (a v)
  rw [d]
  exact ⟨a,u.candidate_joint (u.harbor.joint s e) (fun v => (s v).sheet)⟩

end Unison
end

/-! ### Sharp a priori estimate on one point -/

section
variable [Wispy b] {p : Camp T} {w z : Vars} {r : Slide b} {hb : haze ≤ b}

/-- Slot estimate after reconstruction. -/
structure Drop (U : Tray T) (hb : haze ≤ b) (r : Slide b)
    (p : Camp T) (q : Timbre) (B : K) (w z : Vars) : Prop
    extends Script U (r.test hb) (fun _ => p) q B (fun _ => z) where
  room : U.Room q z
  increment {i} : U.has i → ∀ j, Gem (r.test hb) (B*p.eps*T.mat i*p.F i^2)
    (fun _ ψ => z.m i j ψ - w.nu i / 2)
  frequency {i} : U.has i → ∀ j, Gem (r.test hb) (B*p.eps*p.F i) (fun _ => z.f i j)

namespace Tune
variable (t : Tune p D g l) (fee : r.Pays D)
variable (h : U.Answer p l w z)
variable (f : Fare U (r.test hb) (fun _ => p) q E)
variable (pad : Apron U (r.test hb) q A (fun _ => w))
include t fee h f pad

theorem cast :
    Casting U (r.skid hb) (fun _ => p) l q E A (fun _ => w) :=
  ⟨t.run fee,t.lock,f,fun _ => h.data t.toStandard,pad⟩

theorem dye :
    Dye (r.test hb) (A*E^24*p.eps) (fun _ => U.profile p w z) :=
  h.sheet.dye hb (t.thinner.control hb h.sheet (t.equation h) fee
    ((t.cast fee h f pad).shrink .zero t.green).shimmer.slant)

theorem drop : Drop U hb r p q (A*E^48) w z := by
  have d := t.dye fee h f pad
  have c := t.cast fee h f pad
  have x : A ≲ₖ[(r.test hb).b] A*E^24 := by kgrow [f.unit]
  have take := (c.mono x).take (d.mono (by
    change _ ≲ₖ[b] _; kgrow [t.eps,hb]))
  have u := h.cutout t.toStandard
  rw [u.candidate t.toStandard,show A*E^24*E^24 = A*E^48 by ring] at take
  refine ⟨take.script,take.room 0,?_,?_⟩
  · intro i hi j; rw [u.m]
    exact (d.weight (y := fun _ => w) take.scene.toShade hi j).mono (by
      kgrow [f.unit])
  · intro i hi j; rw [u.f]
    exact (d.frequency take.scene.toShade hi j).mono (by
      kgrow [f.unit])

end Tune

theorem Script.rough (d : Script U (r.test hb) (fun _ => p) q (A*E^48) (fun _ => z))
    (k : 1 ≲ₖ[(r.test hb).b] E)
    (f : ∀ {i}, U.has i → p.F i ≲ₖ[(r.test hb).b] E^4) :
    Money U (r.test hb) q (A*E^60) (A*E^60) (A*E^60) (fun _ => z) where
  m {i} hi j := (d.m hi j).mono (by kgrow [T.ledger i,f hi,k])
  f hi j := (d.f hi j).mono (by kgrow [f hi,k])
  u hi j := (d.u hi j).mono (by kgrow [f hi,k])
  nu {i} hi := (d.nu hi).mono (by kgrow [T.ledger i,f hi,k])
  geo {i} hi j := (d.geo (U.pinned hi) j).mono (by kgrow [T.ledger i,k])
  b := d.b.mono (by kgrow [T.ledger 0,k])

theorem Drop.sharp (d : Drop U hb r p q (A*E^48) w z)
    (k : 1 ≲ₖ[(r.test hb).b] E)
    (f : ∀ {i}, U.has i → p.F i ≲ₖ[(r.test hb).b] E^4)
    (taxed : ∀ {i}, U.has i → Token (r.test hb) (A*p.eps) (fun _ => w.nu i)) :
    Money U (r.test hb) q (A*E^60) (A*E^60*p.eps) (A*E^60) (fun _ => z) :=
  { d.rough k f with
    f := fun hi j => (d.frequency hi j).mono (by kgrow [f hi,k])
    m := fun {i} hi j => (Gem.add
      ((d.increment hi j).mono (by kgrow [T.ledger i,f hi,k]))
      ((taxed hi).half.mono (by kgrow [k]))).congr fun _ _ => sub_add_cancel .. }

end

/-! ### Joining point estimates -/

theorem Gem.pool (k : Skid P) {f : P → K → K}
    (h : Gem (k.run.test k.hb) A (fun _ => f k.x))
    (l : Lifts (Function.uncurry f)) (p : ∀ v, PeriodicAngle (f v)) :
    Gem k.spot A f :=
  gem_edge _ _ l p h.start h.start h.edge

theorem pool_token (k : Skid P) {f : P → K}
    (h : Token (k.run.test k.hb) A (fun _ => f k.x)) (l : Lifts f) :
    Token k.spot A f :=
  Gem.pool k h (LiftsOn.id.fst.post l) (fun _ => .const _)

theorem Orb.pool (k : Skid P) {q : ℝ} (n : k.b ≠ ZoomCalc.thin → q = 0)
    {f : P → K → Orbital}
    (h : Orb (k.run.test k.hb) q A (fun _ => f k.x))
    (c : Clear q (Function.uncurry f)) (p : ∀ v, PeriodicAngle (f v)) :
    Orb k.spot q A f :=
  skid_orb k n c p (fun ψ _ => h.start (k := k.run.skid k.hb) ψ)
    (fun ψ _ => h.change (k := k.run.skid k.hb) ψ)

theorem pool_money (k : Skid P) {C z}
    (n : k.b ≠ thin → ∀ i, q i = 0)
    (h : Money U (k.run.test k.hb) q A B C (fun _ => z k.x))
    (j : Vars.Joint z Set.univ) (r : ∀ v, U.Room q (z v)) :
    Money U k.spot q A B C z where
  m hi _ := Gem.pool k (h.m hi _) (j.m _ _) (fun v => (r v).pm _ _)
  f hi _ := Gem.pool k (h.f hi _) (j.f _ _) (fun v => (r v).pf _ _)
  u hi _ := Orb.pool k (fun a => n a _) (h.u hi _)
    ⟨(j.u _ _).comp
      (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id))) (fun _ _ => trivial),
      fun _ _ => (r _).band ..⟩
    (fun v => ((r v).lace _ _).periodic)
  nu hi := pool_token k (h.nu hi) (j.nu.apply _)
  geo hi _ := pool_token k (h.geo hi _) ((j.geo.apply _).apply _)
  b := pool_token k h.b j.b

theorem for_reach {p : P → Camp T} {z g}
    (j : Camp.Joint p) (a : ∀ v, (p v).Pace 1) (c : ∀ v, (p v).RegularStatic g)
    (k : l ≤ !T.primary) (f : Vars.Joint z Set.univ) (h : ∀ v, Reachable U (z v)) :
    Unison U haze_le_thin p (fun _ => 1) g l 1 (tix 1) z where
  tune v := ⟨a v,c v,k⟩
  cast v := by
    obtain ⟨M,m⟩ := (h v).2
    refine ⟨M, fun r e => ?_⟩
    have run : Run (onSkid haze_le_thin v r) p := ⟨j,1,a v,e⟩
    have r' := fun v' => (h v').1
    exact ⟨run,k,.one run.scene.toShade rfl .rfl,r',
      (pool_money _ (fun n => (n rfl).elim) (m _ e) f r').apron rfl⟩

theorem for_fee {p : Camp T} {r : Slide thin} {y z : Vars}
    (t : Tune p 1 g l) (h : r.Pays 1)
    (m : Market U (r.test haze_le_thin) (fun _ => p) q E)
    (u : U.Answer p l y z)
    (n : Money U (r.test haze_le_thin) q A A (A*p.eps) (fun _ => y)) :
    Money U (r.test haze_le_thin) q (A*E^60) (A*E^60*p.eps) (A*E^60) (fun _ => z) := by
  have c := (n.mono .rfl .rfl (show A*p.eps ≲ₖ[thin] A by kgrow [t.eps])).apron rfl
  exact (t.drop h u m.toFare c).sharp m.unit m.freq n.nu

/-- Carrier solve for rough leading venues. -/
theorem chamberProvider : ChamberTheory where
  unique a c k h u := Tune.unique ⟨a,c,k⟩ h u
  fee a c k := for_fee ⟨a,c,k⟩
  reach j a c k f h := (for_reach j a c k f h).solution

/-! ### Ordinary specialization -/

theorem Tray.Room.restrictTray {z} (h : U.Room q z) (V : Tray T) :
    V.Room q (V.clip z) where
  toTwist := twist_of (h.toHolds.clip V)
    (fun _ hi => by rw [V.clip_m _ hi]; exact h.m _)
    (fun _ hi => by rw [V.clip_f _ hi]; exact h.f _)
    (fun _ hi => by rw [V.clip_u _ hi]; exact h.u _)
    (fun _ hi => by rw [V.clip_f _ hi]; exact h.mean _)
  pm i j := by unfold clip onLane; dsimp only; split; exact h.pm i j; exact .const _
  pf i j := by unfold clip onLane; dsimp only; split; exact h.pf i j; exact .const _
  lm i j := by unfold clip onLane; dsimp only; split; exact h.lm i j; exact .const _
  lf i j := by unfold clip onLane; dsimp only; split; exact h.lf i j; exact .const _
  lace i j := by
    unfold clip onLane; dsimp only; split
    · exact h.lace i j
    · exact ⟨.const _,.const _,fun _ => .zero⟩

theorem Tray.Answer.castOnly {p : Camp T} {w z} (h : U.Answer p l w z) :
    T.castOnly.Answer p l (T.castOnly.clip w) (T.castOnly.clip z) where
  room := h.room.restrictTray _
  eq := by
    rw [mark_clip,←h.eq,mark,mark]
    symm
    refine (cut ..).ext (cut ..) ?_ ?_ ?_ ?_ rfl rfl
    · intro _ hi; simp [clip_m _ _ hi,clip_m _ _ (U.earn hi)]
    · intro _ hi; simp [clip_f _ _ hi,clip_f _ _ (U.earn hi)]
    · intro _ hi; simp [clip_u _ _ hi,clip_u _ _ (U.earn hi)]
    · intro _ hi; simp [clip_nu _ _ hi,clip_nu _ _ (U.earn hi)]

variable {s : Spot P} {Z : P → Vars}

theorem money_clip {C} :
    Money U s q A B C (fun v => U.clip (Z v)) ↔ Money U s q A B C Z := by
  constructor
  · exact fun h =>
      ⟨fun hi j => by simpa [U.clip_m _ hi] using h.m hi j,
       fun hi j => by simpa [U.clip_f _ hi] using h.f hi j,
       fun hi j => by simpa [U.clip_u _ hi] using h.u hi j,
       fun hi => by simpa [U.clip_nu _ hi] using h.nu hi,
       h.geo,h.b⟩
  · exact fun h =>
      ⟨fun hi j => by simp [U.clip_m _ hi]; exact h.m hi j,
       fun hi j => by simp [U.clip_f _ hi]; exact h.f hi j,
       fun hi j => by simp [U.clip_u _ hi]; exact h.u hi j,
       fun hi => by simp [U.clip_nu _ hi]; exact h.nu hi,
       h.geo,h.b⟩

theorem flash_money {q : ℝ} :
    Flash U s q A B Z ↔ Money U s (fun _ => q) A A B Z :=
  ⟨fun h => ⟨h.m,h.f,h.u,h.nu,h.geo,h.b⟩,fun h => ⟨h.m,h.f,h.u,h.nu,h.geo,h.b⟩⟩

theorem Money.ordinary (h : Money U s q A A (tax A) Z) (o : T.primary = false) :
    Apron U s q A Z := by unfold Apron; rw [(T.ord o 0).2.2,mul_one]; exact h

theorem Camp.Pace.tune {p : Camp T} (t : p.Pace D) (o : T.primary = false) (l) :
    Tune p D 0 l :=
  ⟨t,p.automatic (.inl o),by simp [o]⟩

section
variable {p : Camp T} {z w : Vars} [Wispy b] {hb : haze ≤ b} {r : Slide b}
local notation "s₀" => r.test hb
local notation "L" => T.castOnly

theorem cast_estimate (o : T.primary = false) (t : p.Pace D) (fee : r.Pays D)
    (n : RangeOK s₀ q) (h : U.Answer p l w z)
    (m : Money L s₀ q A A (tax A) (fun _ => w)) :
    Money L s₀ q A A A (fun _ => z) ∧
    ((∀ i, T.Live i → w.nu i = 0) → Money L s₀ q A (A*p.eps) A (fun _ => z)) := by
  have d := (t.tune o l).drop fee h.castOnly n.castOnly
    ((money_clip.mpr m).ordinary o)
  have f (i) (hi : (L).has i) : p.F i ≲ₖ[(s₀).b] (1 : K)^4 := by
    rw [one_pow]; exact (t.F_live hi).1.mono hb
  constructor
  · have k := d.rough .rfl (f _)
    rw [one_pow,mul_one] at k
    exact money_clip.mp k
  · intro u
    have k := d.sharp .rfl (f _) (fun hi => by rw [(L).clip_nu _ hi,u _ hi]; exact .zero)
    rw [one_pow,mul_one] at k
    exact money_clip.mp k

theorem for_flash {q : ℝ} (o : T.primary = false) (t : p.Pace D) (fee : r.Pays D)
    (n : Bandwidth q) (k : b ≠ thin → q = 0)
    (h : U.Answer p l w z)
    (m : Flash L s₀ q A (tax A) (fun _ => w)) :
    Flash L s₀ q A A (fun _ => z) :=
  flash_money.mpr (cast_estimate o t fee ⟨fun _ => n,fun _ e => k e⟩
    h (flash_money.mp m)).1

end

theorem for_detune {p : Camp T} {w z : Vars} {i}
    (o : T.primary = false) (t : p.Pace D) (h : U.Answer p l w z)
    (m : Flash U stillSkid.spot 0 A (tax A) (fun _ => w)) (hi : U.has i) :
    z.nu i ≲ₖ[haze] A * p.F i := by
  have f : Fare U stillSkid.spot (fun _ => p) 0 1 := .zero t.shade
  have k : stillSkid.run.Pays D := by change D*0 ≲ₖ[haze] 0; rw [mul_zero]
  have d := (t.tune o l).drop (hb := le_refl haze) (r := stillSkid.run) k h f
    ((flash_money.mp m).ordinary o)
  rw [one_pow,mul_one] at d
  have e : z.nu i ≲ₖ[haze] A*T.pit i*p.F i := still_bound (d.nu hi) 0
  exact e.trans (by kgrow [T.pit_small i])

theorem for_carriers {p : P → Camp T} {D : P → K}
    (o : T.primary = false) (j : Camp.Joint p) (t : ∀ v, (p v).Pace (D v))
    (r : ∀ v, U.Twist (Z v))
    (m : ∀ v, ∀ a : Slide haze, a.Pays (D v) →
      Flash U (onSkid le_rfl v a).spot 0 A (tax A) Z)
    (l : Bool) :
    Unison U (le_refl haze) p D 0 l 0 1 Z where
  tune v := (t v).tune o _
  cast v := by
    refine ⟨A,fun a e => ?_⟩
    have run : Run (onSkid le_rfl v a) p := ⟨j,D v,t v,e⟩
    have w := (flash_money.mp (m v a e)).ordinary o
    exact ⟨run,((t v).tune o l).lock,.zero run.scene.toShade,
      fun _ => (w.room r _).widen (fun _ => zero_le_one),w⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Principal.chamberProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal
