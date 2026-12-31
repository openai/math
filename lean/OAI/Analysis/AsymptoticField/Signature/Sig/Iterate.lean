module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.Analysis.AsymptoticField.Signature.Sig.Schedule
import OAI.Analysis.AsymptoticField.Signature.Sig.Picard
import OAI.Analysis.AsymptoticField.Trapezoid
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
import OAI.Analysis.AsymptoticField.Signature.Sig.Tower
import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
import OAI.Analysis.AsymptoticField.NI

/-!
# Endpoint symmetrization

The main dynamical argument, proving `SymTheory`:

* On a grid: average a periodic observable to get exact invariance.
* On a word: play an atom on the field space via discrete Picard.
* Compare endpoints across shifts of labels: the move (displacement)
  and its defect under shifts have Lipschitz gains by analyticity.
* Hence concatenating copies according to the grid raises
  the order of smallness of the defect.
* Thus the final word in the tower gives endpoint symmetry.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

noncomputable section

namespace Signature.Sig

open Filter Set
open StepCount (total total_zero)
open scoped FastCol Topology

section
variable [Scale] {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {Y₀ : ℕ → Type} [Model Y Y₀] [ModelVectorSpace Y Y₀]

/-!
## Exact averaging on a dihedral grid

An NI periodic function locally preserving discs, when averaged on a fine grid,
becomes constant by the exact trapezoidal rule.
-/

theorem circle_grid {f : 𝓡 → Y} (n : NearlyInternal f) (d : ∀ x, Disc (fun z => f (x + z)))
    {b} (p : Function.Periodic f b) (hb : ‖b‖ = 1) {m : StepCount} (hm : 1 < ‖m.n‖) (x y) :
    isum 0 (m.n - 1) (fun i => f (x + b * phase m.n i)) =
    isum 0 (m.n - 1) (fun i => f (y + b * phase m.n i)) := by
  have hb' : b ≠ 0 := norm_pos_iff.mp (by rw [hb]; exact zero_lt_one)
  have hd := div_ne_zero hb' m.pos.ne'
  have gap : ‖b / m.n‖ < ‖(1 : 𝓡)‖ := by
    rwa [norm_div, hb, norm_one, div_lt_one (norm_pos_iff.mpr m.pos.ne')]
  have e x i : x + b * phase m.n i = i * (b / m.n) + (x + b * ((1 - m.n) / m.n)) := by
    unfold phase
    ring
  have t := Trapezoid.periodic m.int m.pos.le (mul_div_cancel₀ _ m.pos.ne') hd gap n p
    (by simpa only [mul_one] using d)
  apply smul_right_injective Y hd
  simp only [e, t]

theorem four {f : 𝓡 → Y} (n : NearlyInternalOn f (irange 0 (4 - 1))) :
    isum 0 (4 - 1) f = (f 0 + f 1) + (f 2 + f 3) := by
  obtain ⟨g, _, h, e⟩ := (niOn_and_isum_half_open (zero_mem _) (by simp) (by norm_num)).mp ⟨n, rfl⟩
  rw [← e, ← h 0, ← h 1, ← h 2, ← h 3]
  · norm_num
  all_goals exact ⟨by simp, by norm_num, by norm_num⟩

namespace Grid

/-- The contribution to an unshifted grid sum, at a fixed pair of flags. -/
def sample (m : StepCount) (f : Label → Y) (a b : Bool) :=
  isum 0 (m.n - 1) (fun i => f (join (flags a b) (rot (phase m.n i))))

variable {m : StepCount} {w : Word} (g : Grid w m) {f : Label → Y}
variable (n : NearlyInternal f)
variable (d : ∀ k, Disc (fun z => f (join (rot z) k)))
variable (p : ∀ k, f (join (rot 1) k) = f k)

include n d p

-- Arbitrary initial shift: only its flags matter.
theorem block (hm : 1 < ‖m.n‖) (k : Label) :
    isum 0 (m.n - 1) (fun i => f (join k (rot (phase m.n i)))) =
    sample m f k.1.flip k.2 := by
  let l x : Label := (⟨x, k.1.flip⟩, k.2)
  let h x := f (l x)
  have c (x z) : join (rot z) (l x) = l (x + z) := by
    ext <;> simp [join, rot, l, add_comm]
  have nh : NearlyInternal h := n.after (by unfold l; fun_prop)
  have dh (x) : Disc (fun z => h (x + z)) := by
    simpa only [c] using d (l x)
  have ph : Function.Periodic h 1 := fun x => by
    unfold h
    rw [← c, p]
  have b : Function.Periodic h k.1.sign := by
    rcases k.1.sign_cases with hs | hs
    · exact hs.symm ▸ ph
    · rw [hs]
      exact ph.neg
  have j (x z) : f (join (l x) (rot z)) = h (x + k.1.sign * z) := by
    unfold h
    congr 1
    ext <;> simp [join, rot, l, O2.sign]
  change isum _ _ (fun i => f (join (l k.1.turn) _)) =
    isum _ _ (fun i => f (join (l 0) _))
  simp only [j]
  exact circle_grid nh dh b k.1.norm_sign hm _ _

include g

theorem all_blocks (k : Label) :
    isum 0 (w.n - 1) (fun i => f (join k (w.k i))) =
    (sample m f true true + sample m f true false) +
    (sample m f false true + sample m f false false) := by
  have hf := n.after (ni_join (NearlyInternalOn.const k) w.nk)
  unfold StepCount.idx at hf
  rw [g.len] at hf ⊢
  rw [isum_blocks (by simp) m.int (by norm_num) m.pos.le hf, four]
  · have b j a b (hj : ∀ i ∈ m.idx,
        w.k (j * m.n + i) = join (flags a b) (rot (phase m.n i))) :
        isum 0 (m.n - 1) (fun i => f (join k (w.k (j * m.n + i)))) =
        sample m f (xor k.1.flip a) (xor k.2 b) := by
      refine Eq.trans (isum_congr ?_) (block n d p g.fine (join k (flags a b)))
      intro i hi
      dsimp only
      rw [hj i hi, join_assoc]
    rw [b _ _ _ (fun i hi => (g.cells i hi).1),
      b _ _ _ (fun i hi => (g.cells i hi).2.1),
      b _ _ _ (fun i hi => (g.cells i hi).2.2.1),
      b _ _ _ (fun i hi => (g.cells i hi).2.2.2)]
    cases k.1.flip <;> cases k.2 <;> simp [add_comm]
  · exact NearlyInternalOn.isum (hf.comp
      ((NearlyInternalOn.id.fst.mul (NearlyInternalOn.const _)).add NearlyInternalOn.id.snd)
      fun _ hp => mem_irange_mul_add m.int hp.1 hp.2)

/-- Sum over a grid independent of the left multiplier. -/
theorem average (k k' : Label) :
    isum 0 (w.n - 1) (fun i => f (join k (w.k i)) - f (join k' (w.k i))) = 0 := by
  rw [isum_sub (n.after (ni_join (NearlyInternalOn.const k) w.nk))
    (n.after (ni_join (NearlyInternalOn.const k') w.nk)),
    g.all_blocks n d p, g.all_blocks n d p, sub_self]

end Grid

/-!
## Playing a word

From an admissible atom, play any word within the budget. Existence,
uniqueness, smallness and plot preservation, via `Sig.Picard`.
-/

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]

open Picard

/-- Bundle the setting. -/
structure Game (X Y : Type) [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀] [ModelVectorSpace Y Y₀] where
  S : Set X
  B : (X → Y) → Prop
  δ : 𝓡
  A : Atom X Y
  adm : Admissible S B δ A
  q : 𝓡
  small : ‖q‖ < 1

namespace Game

attribute [local instance 5] ModelVectorSpace.ultraDist ModelVectorSpace.complete

variable (G : Game X Y)

/-- Summation loss (length) times atom smallness. -/
def cost (u : Word) : ℝ := ‖u.n * G.δ‖

/-- One step: transform the label by `k`, duration parameter with base `t`. -/
def slot (u : Word) (k : Label) (t : 𝓡) (i : 𝓡) : Op X Y :=
  let l := join k (u.k i)
  G.A l.1 l.2 (t + u.w i * G.q)

def rhs (u : Word) (k : Label) (t : 𝓡) : RHS X Y :=
  fun i a => G.slot u k t i a - a

-- Opacity barrier: avoid reducing the Picard limit when checking
-- repackaged families for definitional equality.
opaque played : {p // p = fun u k t a => sol (fun i f => StepCount.total f i) (G.rhs u k t) a} :=
  ⟨_, rfl⟩

/-- Dynamics from prescribed input, via discrete Picard. -/
def play := G.played.1

theorem play_eq : G.play = fun u k t a => sol (fun i f => StepCount.total f i) (G.rhs u k t) a :=
  G.played.2

abbrev Trace (u : Word) (k : Label) (t : 𝓡) :=
  IsTrace G.S G.B u.n (G.slot u k t)

/-- Displacement over one word. -/
def move (u : Word) (k : Label) (t : 𝓡) (a : X → Y) :=
  G.play u k t a u.n - a

section

theorem cost_nn (u) : 0 ≤ G.cost u := norm_nonneg _

theorem box : LocalBox G.S G.B := G.adm.box

variable {u : Word} {k : Label} {t : 𝓡} {a : X → Y} {p : 𝓡 → X → Y}

theorem panel : (Panel.field G.S Y).Box G.B := G.box.toBoxOn.panel

theorem kernel (hc : G.cost u < 1) :
    KernelOK u.times u.idx G.δ (u.n * G.δ) ((fun i f => StepCount.total f i) : Kernel Y) where
  sub := u.sub
  gain := ⟨mul_ne_zero u.pos.ne' G.adm.gain.ne, hc⟩
  ni := by intro Z Z₀ _ D t v m nt nv; exact u.ni_total nv nt m
  disc i hi _ p n := Disc.isum (fun j hj => p j (u.init' hi hj))
    (fun z hz => (n z hz).mono (u.init' hi))
  avg := by
    intro X X₀ _ S B b v hv n i hi
    refine b.avg_isum (fun j hj => ?_) (n.mono (prod_mono (u.init' hi) Subset.rfl))
    rw [mul_inv_rev, mul_assoc, mul_comm, mul_smul]
    refine b.smul ?_ (hv j (u.init' hi hj))
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr u.pos.ne'), mul_one]
    exact norm_mono hi.2.1 hi.2.2

theorem shift {i} (ht : ‖t‖ ≤ 1) (hi : i ∈ u.idx) : ‖t + u.w i * G.q‖ ≤ 1 := by
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ht ?_)
  rw [norm_mul]
  exact ProductBound.le_one (u.bound i hi) (norm_nonneg _) G.small.le

theorem plot_rhs {θ t : 𝓡 → 𝓡} (pθ : Disc θ) (pt : Disc t)
    (hθ : ∀ z, ‖z‖ < 1 → ‖θ z‖ < 1) (ht : ∀ z, ‖z‖ < 1 → ‖t z‖ ≤ 1)
    (i) (hi : i ∈ u.idx) {v} (hv : ∀ z, ‖z‖ < 1 → G.B (v z)) (pv : Plot G.S v) :
    Plot G.S (fun z => G.rhs u (join (rot (θ z)) k) (t z) i (v z)) := by
  intro x hx
  simp only [rhs, slot, mul_assoc, rot, join, Pi.sub_apply]
  exact (G.adm.plot _ _ pθ (pt.add (Disc.const _)) pv
      (fun z hz => ⟨hθ z hz, G.shift (ht z hz) hi, hv z hz⟩) x hx).sub (pv x hx)

theorem ni_rhs {Z} {Z₀ : ℕ → Type} [Model Z Z₀] {D : Set Z}
    {l : Z → Label} (nl : NearlyInternalOn l D) (ht : ‖t‖ ≤ 1) {i : Z → 𝓡}
    (m : MapsTo i D u.idx) (n : NearlyInternalOn i D)
    {v : Z → X → Y} (hv : ∀ z ∈ D, G.B (v z))
      (nv : NearlyInternalOn (fun p => v p.1 p.2) (D ×ˢ G.S)) :
    NearlyInternalOn (fun p => G.rhs u (l p.1) t (i p.1) (v p.1) p.2) (D ×ˢ G.S) := by
  have nj := ni_join nl (u.nk.comp n m)
  exact (G.adm.ni nj.fst nj.snd
    ((NearlyInternalOn.const t).add ((u.nw.comp n m).mul (NearlyInternalOn.const _))) nv
    (fun z hz => ⟨G.shift ht (m hz), hv z hz⟩)).sub nv

theorem ok (ht : ‖t‖ ≤ 1) : RHSOK u.idx G.S G.B G.δ (G.rhs u k t) where
  box := G.box
  small i hi _ hv := G.adm.small _ _ (G.shift ht hi) hv
  ni _ hv := G.ni_rhs (NearlyInternalOn.const _) ht (mapsTo_id _) NearlyInternalOn.id hv.mem hv.ni
  plot i hi _ hv pv := by
    simpa only [join_rot_zero] using G.plot_rhs (k := k) (Disc.const 0) (Disc.const t)
      (by simp) (fun _ _ => ht) i hi hv pv

theorem fixed_of_trace (hp : G.Trace u k t p) (e : EqOn (p 0) a G.S) :
    Fixed u.times G.S G.B (fun i f => StepCount.total f i) (G.rhs u k t) a p where
  mem := hp.mem
  ni := hp.ni
  eqn i hi x hx := by
    have n : NearlyInternalOn (fun j => p j x) u.times := hp.ni.holdRight hx
    rw [step, u.total_diff n _ hi]
    · rw [e hx, add_sub_cancel]
    intro j hj
    rw [hp.step j hj hx]
    rfl

theorem trace_of_fixed (ht : ‖t‖ ≤ 1)
    (hp : Fixed u.times G.S G.B (fun i f => StepCount.total f i) (G.rhs u k t) a p) :
    G.Trace u k t p where
  mem := hp.mem
  ni := hp.ni
  step i hi x hx := by
    have n := ((G.ok (k := k) ht).ni (hp.toGood.mono u.sub)).holdRight hx
    rw [hp.eqn _ (u.succ hi) hx, step, u.total_step n hi, ← add_assoc]
    change step (fun i f => StepCount.total f i)
      (G.rhs u k t) a p i x + (G.slot u k t i (p i) x - p i x) = _
    rw [← hp.eqn _ (u.sub hi) hx, add_sub_cancel]

section
variable (hc : G.cost u < 1) (ht : ‖t‖ ≤ 1) (ha : G.B a)
include hc ht ha

theorem play_fixed :
    Fixed u.times G.S G.B (fun i f => StepCount.total f i) (G.rhs u k t) a (G.play u k t a) :=
  G.play_eq.symm ▸ Picard.fixed (G.kernel hc) (G.ok ht) ha

theorem trace (k) : G.Trace u k t (G.play u k t a) :=
  G.trace_of_fixed ht (G.play_fixed hc ht ha)

theorem start (k) : EqOn (G.play u k t a 0) a G.S := by
  intro x hx
  rw [(G.play_fixed hc ht ha).eqn _ u.zero hx, step, StepCount.total_zero, add_zero]

theorem endpoint (hp : G.Trace u k t p) (e : EqOn (p 0) a G.S) :
    EqOn (p u.n) (G.play u k t a u.n) G.S :=
  Picard.unique (G.kernel hc) (G.ok ht) ha (G.fixed_of_trace hp e)
    (G.play_fixed hc ht ha) _ u.top

theorem near (k) {i} (hi : i ∈ u.times) :
    Within G.B (G.cost u) (G.play u k t a i - a) :=
  G.panel.within_of_scale (G.kernel hc).gain.ne
    ((G.play_fixed hc ht ha).small (G.kernel hc) (G.ok ht) i hi)

theorem move_small (k) : Within G.B (G.cost u) (G.move u k t a) :=
  G.near hc ht ha k u.top

theorem move_periodic (k) :
    EqOn (G.move u (join (rot 1) k) t a) (G.move u k t a) G.S := by
  have hp := G.trace hc ht ha (join (rot 1) k)
  have h : G.Trace u k t (G.play u (join (rot 1) k) t a) := by
    refine ⟨hp.mem, hp.ni, fun i hi => (hp.step i hi).trans ?_⟩
    rw [slot, slot, join_assoc]
    have m := hp.mem i (u.sub hi)
    simp only [rot, join, Bool.false_xor] at m ⊢
    exact G.adm.periodic _ _ (G.shift ht hi) m
  intro x hx
  exact congrArg (· - a x) (G.endpoint hc ht ha h (G.start hc ht ha _) hx)

theorem move_ni :
    NearlyInternalOn (fun p => G.move u p.1 t a p.2) (univ ×ˢ G.S) := by
  obtain ⟨C, b⟩ := G.box.bound
  have na : NearlyInternalOn (fun p => a p.2) ((univ : Set Label) ×ˢ G.S) :=
    (G.box.ni ha).liftRight
  have h : FamilyNI u.times univ (fun _ => G.S) (fun k => G.play u k t a) := by
    rw [G.play_eq]
    refine Picard.ni_solution (G.kernel hc) (fun k _ => G.ok ht)
      ⟨C, fun _ _ => b⟩ (fun _ _ => ha) na ?_
    intro v hv nv
    unfold FamilyNI at nv ⊢
    have r := G.ni_rhs (D := univ ×ˢ u.idx) NearlyInternalOn.id.fst ht
      (fun _ h => h.2) NearlyInternalOn.id.snd
      (fun _ h => hv _ h.1 _ (u.sub h.2))
      (nv.assocLeft.mono (fun _ h => ⟨⟨h.1.1, u.sub h.1.2⟩, h.2⟩))
    exact r.assocRight
  unfold FamilyNI at h
  exact (h.compRight ((NearlyInternalOn.const u.n).prod NearlyInternalOn.id)
    (fun _ hp => ⟨u.top, hp⟩)).sub na

end

theorem move_plot (hc : G.cost u < 1) (k) {θ t : 𝓡 → 𝓡} {v}
    (pθ : Disc θ) (pt : Disc t) (pv : Plot G.S v)
    (hθ : ∀ z, ‖z‖ < 1 → ‖θ z‖ < 1)
    (h : ∀ z, ‖z‖ < 1 → ‖t z‖ ≤ 1 ∧ G.B (v z)) :
    Plot G.S (fun z => G.move u (join (rot (θ z)) k) (t z) (v z)) := by
  have ht := fun z hz => (h z hz).1
  intro x hx
  simp only [move, G.play_eq]
  exact (Picard.plot_solution (G.kernel hc) (fun z hz => G.ok (ht z hz))
    (fun z hz => (h z hz).2) pv (G.plot_rhs pθ pt hθ ht) _ u.top x hx).sub (pv x hx)

end

/-!
## Comparing two plays

Tools for quantitative symmetry:
* `GainAt` is the defect bound to be iterated;
* `lip`, `lip_defect`: move and defect inherit their smallness
  as Lipschitz constants;
* `block`: identification over a block by uniqueness;
* `accumulate`: summing errors with box gauges.
-/

open Panel

variable {u w v : Word} {a : X → Y} {t : 𝓡} {c : ℝ} {j : ℕ}

def defect (v : Word) (k k' : Label) (t : 𝓡) (a : X → Y) :=
  G.move v k t a - G.move v k' t a

/-- Defect under label shifts has additional small factor `c ^ j`. -/
def GainAt (v : Word) (c : ℝ) (j : ℕ) : Prop :=
  ∀ k k', ∀ ⦃t⦄, ‖t‖ ≤ 1 → ∀ ⦃a⦄, G.B a →
    Within G.B (G.cost v * c ^ j) (G.defect v k k' t a)

theorem gain_zero (hv : G.cost v < 1) : G.GainAt v c 0 := by
  intro k k' t ht a ha
  rw [pow_zero, mul_one]
  exact (G.move_small hv ht ha k).sub G.panel (G.move_small hv ht ha k')

theorem rig (hv : G.cost v < 1) (k) :
    ((single 𝓡).prod (field G.S Y)).Rig (field G.S Y)
      (fun p => ‖p.1‖ ≤ 1 ∧ G.B p.2) (fun p => G.move v k p.1 p.2) := by
  intro f h p
  simp only [prod_plot, single_plot, field_plot] at p ⊢
  simpa only [join_rot_zero] using
    G.move_plot hv k (Disc.const 0) p.1 p.2 (by simp) h

theorem lip (hv : G.cost v < 1) (k) (ht : ‖t‖ ≤ 1)
    {a' r} (ha : G.B a) (ha' : G.B a') (h : Within G.B r (a - a')) :
    Within G.B (G.cost v * r) (G.move v k t a - G.move v k t a') :=
  (G.rig hv k).lip (box_ball.prod G.panel) G.panel
    (fun _ hp => G.move_small hv hp.1 hp.2 k)
    (x := (t, a)) (y := (t, a')) ⟨ht, ha⟩ ⟨ht, ha'⟩
    ((within_ball (show ‖t - t‖ ≤ r by simpa using h.nonneg)).prod h)

theorem lip_defect (hv : G.cost v < 1) (hg : G.GainAt v c j) (k k')
    {t' a' r} (ht : ‖t‖ ≤ 1) (ht' : ‖t'‖ ≤ 1) (ha : G.B a) (ha' : G.B a')
    (d : ‖t - t'‖ ≤ r) (h : Within G.B r (a - a')) :
    Within G.B (G.cost v * c ^ j * r) (G.defect v k k' t a - G.defect v k k' t' a') := by
  exact Rig.lip (f := fun p => G.defect v k k' p.1 p.2)
    (fun _ hp pp => (G.rig hv k hp pp).sub (G.rig hv k' hp pp))
    (box_ball.prod G.panel) G.panel (fun _ hp => hg k k' hp.1 hp.2)
    (x := (t, a)) (y := (t', a')) ⟨ht, ha⟩ ⟨ht', ha'⟩ ((within_ball d).prod h)

theorem block (l : Tile u w v) (hv : G.cost v < 1)
    {k} (ht : ‖t‖ ≤ 1) {p} (hp : G.Trace u k t p)
    {i} (hi : i ∈ w.idx) :
    EqOn (p ((i + 1) * v.n) - p (i * v.n))
      (G.move v (join k (w.k i)) (t + w.w i * G.q) (p (i * v.n))) G.S := by
  have tr : G.Trace v (join k (w.k i)) (t + w.w i * G.q) (fun j => p (i * v.n + j)) := by
    refine ⟨fun j hj => hp.mem _ (l.time hi hj), ?_, ?_⟩
    · exact hp.ni.compLeft ((NearlyInternalOn.const _).add NearlyInternalOn.id)
        (fun _ hj => l.time hi hj)
    intro j hj
    rw [← add_assoc]
    refine (hp.step _ (l.point hi hj)).trans ?_
    obtain ⟨e, d⟩ := l.cell i hi j hj
    rw [slot, slot, e, d, add_mul, add_assoc, join_assoc]
    exact fun _ _ => rfl
  rw [add_one_mul]
  intro x hx
  have ha := hp.mem _ (l.start (w.sub hi))
  exact congrArg (· - p (i * v.n) x) (G.endpoint hv (G.shift ht hi) ha tr (fun _ _ => by simp) hx)

theorem prefix_bound (m : StepCount) {r} {f : 𝓡 → X → Y}
    (nf : NearlyInternalOn (fun p => f p.1 p.2) (m.idx ×ˢ G.S))
    (hf : ∀ i ∈ m.idx, Within G.B r (f i)) {i} (hi : i ∈ m.times) :
    Within G.B (‖m.n‖ * r) (fun x => StepCount.total (fun j => f j x) i) := by
  have hr := (hf _ m.zero_idx).nonneg
  have h := mul_nonneg (norm_nonneg m.n) hr
  refine ⟨h, fun a ha => G.box.avg_isum (fun j hj => ?_)
    (nf.mono (prod_mono (m.init' hi) Subset.rfl))⟩
  refine ((hf j (m.init' hi hj)).smul G.panel _).mem ?_
  rw [norm_mul, norm_inv, mul_comm, mul_assoc, inv_mul_lt_iff₀ (h.trans_lt ha), mul_one]
  exact (mul_le_mul_of_nonneg_right (norm_mono hi.2.1 hi.2.2) hr).trans_lt ha

/-- If increments are estimated up to a leading term with vanishing
sum, only pay the summation loss on the error. -/
theorem accumulate (m : StepCount) {r} {d f : 𝓡 → X → Y}
    (nd : NearlyInternalOn (fun p => d p.1 p.2) (m.times ×ˢ G.S))
    (z : EqOn (d 0) 0 G.S)
    (nf : NearlyInternalOn (fun p => f p.1 p.2) (m.idx ×ˢ G.S))
    (h : ∀ j ∈ m.idx, Within G.B r (d (j + 1) - d j - f j))
    {i} (hi : i ∈ m.times) (e : ∀ x ∈ G.S, StepCount.total (fun j => f j x) i = 0) :
    Within G.B (‖m.n‖ * r) (d i) := by
  let g j := d (j + 1) - d j
  have ng : NearlyInternalOn (fun p => g p.1 p.2) (m.idx ×ˢ G.S) :=
    (nd.compLeft (NearlyInternalOn.id.add (NearlyInternalOn.const _)) (fun _ => m.succ)).sub
      (nd.mono (prod_mono m.sub Subset.rfl))
  refine (G.prefix_bound m (ng.sub nf) h hi).congr G.panel (field_same.mpr ?_)
  intro x hx
  have t : NearlyInternalOn (fun j => d j x) m.times := nd.holdRight hx
  refine (isum_sub ((ng.holdRight hx).mono (m.init' hi))
    ((nf.holdRight hx).mono (m.init' hi))).trans ?_
  change StepCount.total (fun j => g j x) i - StepCount.total (fun j => f j x) i = _
  rw [e x hx, sub_zero, m.total_diff t _ hi, z hx, Pi.zero_apply, sub_zero]
  exact fun _ _ => rfl

/-!
## Symmetry iteration

Suppose one block has endpoint defect smaller than nominal by `c^j`.
On a word tiled by this block:

* the endpoint defect still has this gain (`Pairing.inherited`);
* if the tiles run over a fine dihedral grid, we gain another factor
  `c` (`Pairing.improve`).

For the first, propagate the defect bound over hyperfinitely many tiles.
There is also input error in each block, but it only affects the block
**increment** by a small factor times this error (`lip`); the summed
inequality closes by bootstrapping.

Then, to within the desired accuracy, the defect just sums over tiles,
evaluated at the starting state and base time. The key here is
`lip_defect`: plot preservation lets us multiply the smallness of
the defect by the change of base point. Thus grid averaging cancels.

All estimates are in the box gauge `Within`. There are no constants,
but we always pay for the number of terms in a hyperfinite sum; the cost
bookkeeping is multiplicative on the number of tiles.
-/

theorem cost_mono {u v : Word} (h : ‖u.n‖ ≤ ‖v.n‖) : G.cost u ≤ G.cost v := by
  rw [cost, cost, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

theorem cost_block (l : Tile u w v) (r : ℝ) :
    ‖w.n‖ * (G.cost v * r) = G.cost u * r := by
  simp only [cost, l.len, norm_mul, mul_assoc]

section
-- Proof-setup for comparing plays
structure Pairing (u w v : Word) (c : ℝ) (j : ℕ) where
  tile : Tile u w v
  gain : G.GainAt v c j
  cost : G.cost u ≤ c
  small : c < 1
  k : Label
  k' : Label
  t : 𝓡
  ht : ‖t‖ ≤ 1
  a : X → Y
  ha : G.B a

namespace Pairing

variable {G} (C : Pairing G u w v c j)

def p (k : Label) (i : 𝓡) := G.play u k C.t C.a (i * v.n)
def d (i : 𝓡) := C.p C.k i - C.p C.k' i

def s (i : 𝓡) := C.t + w.w i * G.q

-- Defect contributed by a tile at the actual time shift and
-- the second play's tile-start state
def live (i : 𝓡) :=
  G.defect v (join C.k (w.k i)) (join C.k' (w.k i)) (C.s i) (C.p C.k' i)

-- Same at base arguments
def frozen (i : 𝓡) :=
  G.defect v (join C.k (w.k i)) (join C.k' (w.k i)) C.t C.a

include C

theorem nn : 0 ≤ c := (G.cost_nn _).trans C.cost

theorem hu : G.cost u < 1 := C.cost.trans_lt C.small
theorem hv : G.cost v < 1 := (G.cost_mono C.tile.le).trans_lt C.hu

theorem mem (k) {i} (hi : i ∈ w.times) : G.B (C.p k i) :=
  (G.trace C.hu C.ht C.ha k).mem _ (C.tile.start hi)

theorem near (k) {i} (hi : i ∈ w.times) : Within G.B c (C.p k i - C.a) :=
  (G.near C.hu C.ht C.ha k (C.tile.start hi)).mono C.cost

theorem hs {i} (hi : i ∈ w.idx) : ‖C.s i‖ ≤ 1 := G.shift C.ht hi

theorem ni (k) : NearlyInternalOn (fun z => C.p k z.1 z.2) (w.times ×ˢ G.S) :=
  (G.trace C.hu C.ht C.ha k).ni.compLeft (NearlyInternalOn.id.mul (NearlyInternalOn.const v.n))
    (fun _ hi => C.tile.start hi)

theorem start : EqOn (C.d 0) 0 G.S := by
  intro x hx
  simp only [d, p, Pi.sub_apply, Pi.zero_apply, zero_mul]
  rw [G.start C.hu C.ht C.ha _ hx, G.start C.hu C.ht C.ha _ hx, sub_self]

theorem stop : G.defect u C.k C.k' C.t C.a = C.d w.n := by
  rw [defect, move, move, d, p, p, C.tile.len, sub_sub_sub_cancel_right]

theorem increment {i} (hi : i ∈ w.idx) {r} (h : Within G.B r (C.d i)) :
    Within G.B (G.cost v * r) (C.d (i + 1) - C.d i - C.live i) := by
  have hm := fun k => C.mem k (w.sub hi)
  let m k := G.move v (join k (w.k i)) (C.s i)
  refine (G.lip C.hv (join C.k (w.k i)) (C.hs hi) (hm _) (hm _) h).congr G.panel ?_
  have b k : EqOn (C.p k (i + 1) - C.p k i) (m k (C.p k i)) G.S :=
    G.block C.tile C.hv C.ht (G.trace C.hu C.ht C.ha k) hi
  apply Panel.field_same.mpr
  intro x hx
  rw [d, d, sub_sub_sub_comm]
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, b C.k hx, b C.k' hx]
  rw [live, defect, Pi.sub_apply, sub_sub_sub_cancel_right]

theorem advance {r}
    (h : ∀ i ∈ w.times, Within G.B r (C.d i))
    {f : 𝓡 → X → Y}
    (nf : NearlyInternalOn (fun z => f z.1 z.2) (w.idx ×ˢ G.S))
    (approx : ∀ i ∈ w.idx, Within G.B (G.cost v * r) (C.live i - f i))
    {i} (hi : i ∈ w.times)
    (e : ∀ x ∈ G.S, StepCount.total (fun j => f j x) i = 0) :
    Within G.B (G.cost u * r) (C.d i) := by
  rw [← G.cost_block C.tile]
  refine G.accumulate w.toStepCount ((C.ni _).sub (C.ni _)) C.start nf ?_ hi e
  intro j hj
  exact (C.increment hj (h _ (w.sub hj))).trans G.panel (approx j hj)

theorem coarse {n} (hn : n ≤ j)
    (h : ∀ i ∈ w.times, Within G.B (c ^ n) (C.d i))
    (i) (hi : i ∈ w.times) :
    Within G.B (G.cost u * c ^ n) (C.d i) := by
  refine C.advance h (f := fun _ => 0)
    (NearlyInternalOn.const _) ?_ hi (fun _ _ => isum_zero ..)
  intro l hl
  rw [sub_zero]
  exact (C.gain _ _ (C.hs hl) (C.mem _ (w.sub hl))).mono
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one C.nn C.small.le hn) (G.cost_nn _))

theorem boot {n} (hn : n ≤ j + 1) :
    ∀ i ∈ w.times, Within G.B (c ^ n) (C.d i) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact fun i hi => G.panel.within (G.box.sub (C.mem _ hi) (C.mem _ hi))
  | succ n ih =>
    rw [pow_succ']
    exact fun i hi => (C.coarse (Nat.le_of_succ_le_succ hn) (ih (by omega)) i hi).mono
      (mul_le_mul_of_nonneg_right C.cost (pow_nonneg C.nn _))

theorem inherited : Within G.B (G.cost u * c ^ j) (G.defect u C.k C.k' C.t C.a) := by
  rw [C.stop]
  exact C.coarse le_rfl (C.boot (by omega)) _ w.top

theorem ni_frozen : NearlyInternalOn (fun z => C.frozen z.1 z.2) (w.idx ×ˢ G.S) := by
  have n k : NearlyInternalOn (fun z => G.move v (join k (w.k z.1)) C.t C.a z.2) (w.idx ×ˢ G.S) :=
    (G.move_ni C.hv C.ht C.ha).compLeft (ni_join (NearlyInternalOn.const k) w.nk) (mapsTo_univ _ _)
  exact (n _).sub (n _)

theorem approx (q : ‖G.q‖ ≤ c) (i) (hi : i ∈ w.idx) :
    Within G.B (G.cost v * c ^ (j + 1)) (C.live i - C.frozen i) := by
  rw [pow_succ, ← mul_assoc]
  exact G.lip_defect C.hv C.gain _ _ (C.hs hi) C.ht (C.mem _ (w.sub hi)) C.ha
    (by
      rw [s, add_sub_cancel_left, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (w.bound _ hi)).trans q)
    (C.near _ (w.sub hi))

theorem improve (q : ‖G.q‖ ≤ c) {m} (g : Grid w m) :
    Within G.B (G.cost u * c ^ (j + 1)) (G.defect u C.k C.k' C.t C.a) := by
  rw [C.stop]
  refine C.advance (C.boot le_rfl) C.ni_frozen (C.approx q) w.top ?_
  intro x hx
  refine g.average (f := fun k => G.move v k C.t C.a x) ?_ ?_
    (fun k => G.move_periodic C.hv C.ht C.ha k hx) C.k C.k'
  · exact (G.move_ni C.hv C.ht C.ha).holdRight hx
  · intro k
    exact G.move_plot C.hv k Disc.id (Disc.const _) (fun x _ => Disc.const (C.a x))
      (fun _ h => h) (fun _ _ => ⟨C.ht, C.ha⟩) x hx

end Pairing
end

/-- All orders at once on the final word. -/
theorem gain_all (T : Tower) (cost : G.cost T.final ≤ c)
    (hc : c < 1) (q : ‖G.q‖ ≤ c) (j : ℕ) :
    G.GainAt T.final c j := by
  have b := fun j => (G.cost_mono (T.stage_le j)).trans cost
  have stage : G.GainAt (T.stage j) c j := by
    induction j with
    | zero => exact G.gain_zero ((b _).trans_lt hc)
    | succ j ih =>
      obtain ⟨_, _, l, g⟩ := T.next j
      intro k k' t ht a ha
      exact Pairing.improve (G := G) ⟨l, ih, b _, hc, k, k', t, ht, a, ha⟩ q g
  obtain ⟨_, l⟩ := T.tail j
  intro k k' t ht a ha
  exact Pairing.inherited (G := G) ⟨l, stage, cost, hc, k, k', t, ht, a, ha⟩

theorem symmetric (T : Tower) (cost : G.cost T.final < 1)
    {k k' p p'} (ht : ‖t‖ ≤ 1)
    (hp : G.Trace T.final k t p) (hp' : G.Trace T.final k' t p')
    (h : EqOn (p 0) (p' 0) G.S) :
    EqOn (p T.final.n) (p' T.final.n) G.S := by
  have ha := hp.mem _ T.final.zero
  refine (G.endpoint cost ht ha hp (eqOn_refl _ _)).trans
    (EqOn.trans ?_ (G.endpoint cost ht ha hp' h.symm).symm)
  let c := max (G.cost T.final) ‖G.q‖
  have hq : ‖G.q‖ ≤ c := le_max_right ..
  have hc : c < 1 := max_lt cost G.small
  have lim : Tendsto (fun j : ℕ => G.cost T.final * c ^ j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ((norm_nonneg _).trans hq) hc).const_mul
      (G.cost T.final)
  refine Panel.field_same.mp (Within.same (Within.of_limit lim
    (Eventually.of_forall fun j => ?_)) G.panel)
  simpa only [defect, move, sub_sub_sub_cancel_right] using
    G.gain_all T (le_max_left ..) hc hq j k k' ht ha

end Game

/-! ## Normalize to build a symmetric schedule -/

namespace Tower

variable (T : Tower)

def dur (i : 𝓡) := 1 + T.final.w i
def stamp (i : 𝓡) := StepCount.total T.dur i
def length := T.stamp T.final.n

theorem nonneg {i} (hi : i ∈ T.final.idx) : 0 ≤ T.final.w i := by
  rcases eq_or_ne i (T.final.n - 1) with rfl | h
  · rw [T.last.w]
  · exact zero_le_one.trans (T.last.one _ hi h)

theorem one {i} (hi : i ∈ T.final.idx) : 1 ≤ T.dur i :=
  le_add_of_nonneg_right (T.nonneg hi)

theorem ni : NearlyInternalOn T.dur T.final.idx := (NearlyInternalOn.const _).add T.final.nw

theorem ni_stamp : NearlyInternalOn T.stamp T.final.times :=
  T.final.ni_total T.ni.liftRight NearlyInternalOn.id (mapsTo_id _)

theorem step {i} (hi : i ∈ T.final.idx) : T.stamp (i + 1) = T.stamp i + T.dur i :=
  T.final.total_step T.ni hi

theorem lower {i j} (hi : i ∈ T.final.times) (hj : j ∈ T.final.times) (h : i ≤ j) :
    j - i ≤ T.stamp j - T.stamp i := by
  have a : irange i j ⊆ T.final.times := irange_mono hi.2.1 hj.2.2
  have b : irange i (j - 1) ⊆ T.final.idx :=
    irange_mono hi.2.1 (sub_le_sub hj.2.2 le_rfl)
  rw [← isum_half_open_of_primitive hi.1 hj.1 h (T.ni_stamp.mono a) (f := T.dur),
    ← isize_half_open hi.1 hj.1 h, ← mul_one (isize i (j - 1)), ← smul_eq_mul, ← isum_const]
  · exact isum_mono (NearlyInternalOn.const _) (T.ni.mono b) (fun _ g => T.one (b g))
  · intro k hk
    rw [T.step (b hk), add_sub_cancel_left]

theorem strict : StrictMonoOn T.stamp T.final.times :=
  fun _ hi _ hj h => sub_pos.mp ((sub_pos.mpr h).trans_le (T.lower hi hj h.le))

theorem zero : T.stamp 0 = 0 := StepCount.total_zero _

theorem len : T.final.n ≤ T.length := by
  simpa only [length, T.zero, sub_zero] using T.lower T.final.zero T.final.top T.final.pos.le

theorem pos : 0 < T.length := T.final.pos.trans_le T.len

theorem norm_len : ‖T.length‖ = ‖T.final.n‖ := by
  refine le_antisymm ?_ (norm_mono T.final.pos.le T.len)
  refine (T.final.norm_total T.ni (A := 1) ?_ T.final.top).trans (by rw [mul_one])
  exact fun i hi => (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le (by simp) (T.final.bound i hi))

def schedule : Schedule where
  n := T.final.n
  g i := (T.final.k i).1
  b i := (T.final.k i).2
  w := T.final.w
  n_int := T.final.int
  n_ge := T.final.one
  norm_n := T.large
  g_last := by rw [T.last.k]
  b_last := by rw [T.last.k]
  w_last := T.last.w
  w_nonneg _ h := T.nonneg h
  w_ge := T.last.one
  norm_w := T.final.bound
  ni_g := T.final.nk.fst
  ni_b := T.final.nk.snd
  ni_w := T.final.nw
  L := T.length
  L_pos := T.pos
  norm_L := T.norm_len
  t i := T.stamp i * T.length⁻¹
  ni_t := T.ni_stamp.mul (NearlyInternalOn.const _)
  mono_t _ hi _ hj h := mul_lt_mul_of_pos_right (T.strict hi hj h) (inv_pos.mpr T.pos)
  t_zero := by rw [T.zero, zero_mul]
  t_end := mul_inv_cancel₀ T.pos.ne'
  t_step i hi := by rw [T.step hi, dur, add_mul, add_mul, one_mul, add_assoc]

theorem schedule_symm : T.schedule.symm := by
  intro X Y _ _ X₀ Y₀ _ _ _ S B δ A h c q hq g b g' b' p p' hp hp' e
  let G : Game X Y := ⟨S, B, δ, A, h, q, hq⟩
  have eq g b : T.schedule.ops A q g b = G.slot T.final (g, b) 0 := by
    funext i
    rw [Game.slot, zero_add]
    rfl
  rw [eq] at hp hp'
  exact G.symmetric T (by rw [Game.cost, norm_mul]; exact c) (by simp) hp hp' e

end Tower

end

public theorem sym_theory : SymTheory where
  exists_schedule h := by
    obtain ⟨T, b⟩ := exists_tower h
    exact ⟨T.schedule, b, T.schedule_symm⟩

end Signature.Sig

end

end OAI.Analysis.AsymptoticField
