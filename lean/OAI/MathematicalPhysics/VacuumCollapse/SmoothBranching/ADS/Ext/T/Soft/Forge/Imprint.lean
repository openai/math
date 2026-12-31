module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK.ExteriorEllKerrKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Atlas.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Luma.PatchPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.World
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Adding up the sharp signature

We compute it for reference Kerr, for the potential of a packet on its
own ring, and on the other rings. We arrange to do this additively
(for the private version this also lets us update the metric without
reanalyzing all the neighbors).

The packet doesn't need to match the leading envelopes exactly;
the same sharp data can apply to nearby packets.

Beyond that additive calculus, we develop tooling to extract the
actual global metric response using `Ell.Mer` (the shear-corrected
potential). We show how to do this for dipoles here; the packet
application follows.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.Forge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped ZoomCalc.ZMove KArith
open ZoomCalc hiding thin
open Ell Ell.Mer
open scoped Matrix

-- Internal proof of World. Often keep a whole suite of typeclass
-- assumptions in force through a group of lemmas (not optimizing
-- the requirements of each).

set_option linter.unusedSectionVars false

lemma cost {A : Type} [Prices A] {p} {x y : A} (h : Price p x) (e : y = x) : Price p y :=
  e.symm ▸ h

variable [Request] [Design] [Block]

/-- Contribution of one potential. -/
def single (p : ProfileM) : ProfileM :=
  (-4 * hZ ^ 2 * K.pi) • pot p

lemma single_apply (p) (Z) : single p Z = (-4 * hZ ^ 2 * K.pi) • pot p Z := rfl

def slot (i j : Fin 4) : KMat 4 4 →ₗ[K] K where
  toFun x := x i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma slot_apply (i j x) : slot i j x = x i j := rfl

private lemma single_slot (p) (Z) (a b) :
    single p Z a b = (-4 * hZ ^ 2 * K.pi) * pot (fun X => p X a b) Z := by
  rw [single_apply, Matrix.smul_apply, smul_eq_mul]
  have h := pot_map p (slot a b) Z
  simp only [slot_apply] at h; rw [h]

section Wick
variable {A R : Type}

/-- Supported smooth source. -/
structure Wick [Zero A] [Reps A R] [Arcs A] (f : KV 2 → A) : Prop where
  lifts : Lifts f
  core : Luma.SmoothCore f
  ring {Z} : f Z ≠ 0 → Luma.Ring Z

lemma packet {p} (hp : Packet p) : Wick p := ⟨hp.lifts, hp.core, @hp.ring⟩
private lemma envelope {f} (hf : Envelope f) : Wick f := ⟨hf.lifts, hf.core, @hf.ring⟩

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  {f g : KV 2 → A}

lemma Wick.vanish (h : Wick f) {Z} (hZ : ¬ Luma.Ring Z) : f Z = 0 :=
  not_ne_iff.mp (fun hn => hZ (h.ring hn))

lemma Wick.sub (h : Wick f) (k : Wick g) : Wick (fun X => f X - g X) where
  lifts := h.lifts.sub k.lifts
  core _ hc := (h.core hc).sub (k.core hc)
  ring := by
    intro Z hn
    by_contra hZ
    exact hn (by rw [h.vanish hZ, k.vanish hZ, sub_self])

lemma Wick.linear {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B]
    [Cart B] [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    (h : Wick f) (L : A →ₗ[K] B) : Wick (fun X => L (f X)) where
  lifts := h.lifts.linear L
  core _ hc := (h.core hc).linear L
  ring := by
    intro Z hn
    by_contra hZ
    exact hn (by rw [h.vanish hZ, map_zero])

lemma Wick.reg (h : Wick f) : RegularZ (2 * τVal) f Set.univ where
  lifts := h.lifts.mono (Set.subset_univ _)
  hol Z _ := by
    by_cases hZ : Luma.Ring Z
    · exact (Luma.smoothCore_iff.mp h.core hZ.core).mono (fun _ hd =>
        Luma.Friend.of_tiny hZ.price hd)
    · exact (Hol.const 0).congr (fun _ hd => (h.vanish
        (mt (Luma.ring_iff hd).mp hZ)).symm)

variable [IntegrationTheory] [LogTheory]

lemma Wick.int (h : Wick f) : IntegrableZ f volumeZ :=
  integrableZ_volumeZ.mpr ⟨h.lifts, 0, fun _ hn => (h.ring hn).price⟩

lemma Wick.laws (h : Wick f) : Pot.Laws f := pot_laws h.int

lemma Wick.reg_pot (h : Wick f) : RegularZ (2 * τVal) (pot f) Set.univ :=
  h.laws.regular h.reg

lemma Wick.gain (h : Wick f) {p} (hp : ∀ X, Price (p - 2 * τVal) (f X)) : Pot.Gain f p p := by
  simpa only [sub_add_cancel] using h.laws.ring hp (by zprice []) (fun X hn =>
    Luma.ring_gap.mp (h.ring hn))

private lemma Wick.mass_far (h : Wick f) {p} (hp : ∀ X, Price (p - 2 * τVal) (f X))
    {X d} (hx : Low d X) :
    Price (p - d) (pot f X - kernel X • ∫ᶻ Z, f Z) := by
  simpa only [add_zero, sub_zero] using (h.gain hp).far (c := 0) (r := 0)
    (fun Z hn => by simpa only [sub_zero] using (h.ring hn).price)
    (x := X) (t := d) (by rwa [sub_zero])

private lemma Wick.hol_far (h : Wick f) {X d} (hx : Low d X) (hd : d < 0) :
    Hol (pot f) (disc d X) :=
  h.laws.hol_off (fun Y hn => by zprice [hx, hd, (h.ring hn).price])

end Wick

variable [ArcTheory] [IntegrationTheory] [LogTheory]

lemma single_price {p t} (wp : Wick p) (hp : Price (t - 2 * τVal) p) (Z) :
    Price (2 * hVal + t) (single p Z) := by
  rw [single_apply]
  zprice [(wp.gain hp.apply).value Z]

lemma strength {f : Shapes} (hf : ∀ i, Envelope (f i)) : Price 0 (mass f) := by
  rw [price_pi_iff]
  intro i
  apply ((envelope (hf i)).gain _).mass
  intro X; zprice [(hf i).price]

/-! ## Adding the contributions -/

/-- Contribution `m` to the metric, on the ring being tested.
`T` is the predicted potential (up to additive constant).
`s` records the spin signal to add back. -/
structure Imprint (m : ProfileM) (T : Shapes) (s : Currents) : Prop where
  off {Z} (hz : Price 0 Z) {a b} (hne : NotSquare a b) :
    Price (2 * hVal) (m Z a b)
  variation {Z} (hz : Price 0 Z) {a b} (hne : NotSquare a b) :
    Price (2 * hVal + εVal) (m Z a b - m 0 a b)
  tilt {Z} (hz : Price 0 Z) (i) :
    Price (2 * hVal + 2 * εVal)
      ((m Z (fiber i) (fiber i) + 2 * hZ ^ 2 * T i Z) - (m 0 (fiber i) (fiber i) + 2 * hZ ^ 2 * T i 0))
  spin {Z} (hz : Price 0 Z) (i a) {v} (hv : Price 0 v) :
    ∃ b, Price (3 * hVal + 0.8 * τVal) b ∧ HasDifZ (fun Y => m Y (fiber i) (mer a) + s i a Y) Z v b

namespace Imprint
variable {m m' : ProfileM} {T T' : Shapes} {s s' : Currents}

lemma add (h : Imprint m T s) (k : Imprint m' T' s') : Imprint (m + m') (T + T') (s + s') where
  off hx _ _ hn := (h.off hx hn).add (k.off hx hn)
  variation hx _ _ hn := by
    simp only [Pi.add_apply, Matrix.add_apply]
    rw [add_sub_add_comm]
    exact (h.variation hx hn).add (k.variation hx hn)
  tilt hx i := by
    simp only [Pi.add_apply, Matrix.add_apply]
    refine cost ((h.tilt hx i).add (k.tilt hx i)) ?_
    karith
  spin hx i a _ hv := by
    obtain ⟨b, hb, d⟩ := h.spin hx i a hv
    obtain ⟨c, hc, e⟩ := k.spin hx i a hv
    refine ⟨_, hb.add hc, ?_⟩
    simp only [Pi.add_apply, Matrix.add_apply]
    simp_rw [add_add_add_comm (m _ _ _) (m' _ _ _)]
    exact d.add e

lemma neg (h : Imprint m T s) : Imprint (-m) (-T) (-s) where
  off hx _ _ hn := (h.off hx hn).neg
  variation hx _ _ hn := by
    simp only [Pi.neg_apply, Matrix.neg_apply]
    exact cost (h.variation hx hn).neg (by karith)
  tilt hx i := by
    simp only [Pi.neg_apply, Matrix.neg_apply]
    refine cost (h.tilt hx i).neg ?_
    karith
  spin hx i a _ hv := by
    obtain ⟨b, hb, d⟩ := h.spin hx i a hv
    simp only [Pi.neg_apply, Matrix.neg_apply, ← neg_add]
    exact ⟨_, hb.neg, d.neg⟩

lemma sub (h : Imprint m T s) (k : Imprint m' T' s') : Imprint (m - m') (T - T') (s - s') :=
  sub_eq_add_neg s s' ▸ sub_eq_add_neg T T' ▸ sub_eq_add_neg m m' ▸ h.add k.neg

lemma congr (h : Imprint m T s) (e : ∀ Z, Price 0 Z → m' Z = m Z)
    (et : T' = T) (es : s' = s) : Imprint m' T' s' := by
  subst T' s'
  refine { off := ?_, variation := ?_, tilt := ?_, spin := ?_ }
  · intro Z hZ a b hn; rw [e Z hZ]; exact h.off hZ hn
  · intro Z hZ a b hn; rw [e Z hZ, e 0 .zero]; exact h.variation hZ hn
  · intro Z hZ i; rw [e Z hZ, e 0 .zero]; exact h.tilt hZ i
  · intro Z hZ i a v hv
    obtain ⟨b, hb, d⟩ := h.spin hZ i a hv
    refine ⟨_, hb, d.congr ?_⟩
    filter_upwards [disc_mem_nhdsZ 0] with Y hY
    rw [e Y (by zprice [hZ, hY])]

lemma silent (hm : ∀ Z, Price 0 Z → Price (2 * hVal) (m Z))
    (hv : ∀ Z, Price 0 Z → Price (2 * hVal + 2 * εVal) (m Z - m 0))
    (hd : ∀ Z, Price 0 Z → ∀ v, Price 0 v → ∀ i a, ∃ b, Price (3 * hVal + 0.8 * τVal) b ∧
      HasDifZ (fun Y => m Y (fiber i) (mer a)) Z v b) :
    Imprint m 0 0 where
  off hx _ _ _ := (hm _ hx).entry _ _
  variation hx a b _ := ((hv _ hx).entry a b).mono (by zprice [])
  tilt hx i := by
    simp only [Pi.zero_apply, mul_zero, add_zero]
    exact (hv _ hx).entry (fiber i) (fiber i)
  spin hx i a v hu := by
    simp only [Pi.zero_apply, add_zero]
    exact hd _ hx v hu i a

private lemma zero : Imprint 0 0 0 :=
  silent (fun _ _ => .zero) (fun _ _ => by simp) (fun _ _ _ _ _ _ => ⟨_, .zero, .const _⟩)

private lemma sum {ι : Type*} {m : ι → ProfileM} {T : ι → Shapes} {s : ι → Currents} (l : Finset ι)
    (h : ∀ i ∈ l, Imprint (m i) (T i) (s i)) :
    Imprint (∑ i ∈ l, m i) (∑ i ∈ l, T i) (∑ i ∈ l, s i) := by
  classical
  induction l using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert i l hn ih =>
    rw [Finset.sum_insert hn, Finset.sum_insert hn, Finset.sum_insert hn]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Imprint

def own (f : Shapes) : Shapes := fun i => field (f i)
def signal (J : Currents) : Currents := fun i a Z => 2 * hZ ^ 3 * field (J i a) Z

section Own
variable {p : ProfileM} (wp : Wick p) {f : Shapes} {J : Currents} (hs : Sharp p f J)

lemma Wick.entry (h : Wick p) (a b) : Wick (fun X => p X a b) :=
  h.linear (slot a b)

include hs in
lemma sharp_off (X) (a b) (hn : NotSquare a b) :
    Price (hVal - 2 * τVal) (p X a b) := by
  have h := (hs.dust X).entry a b
  rwa [Matrix.sub_apply, duo_outside _ hn, sub_zero] at h

include wp hs

private lemma single_off (X) (a b) (hn : NotSquare a b) :
    Price (3 * hVal) (single p X a b) := by
  rw [single_slot]
  zprice [((wp.entry a b).gain (fun Y => sharp_off hs Y a b hn)).value X]

private lemma single_square (X) (i) :
    Price (3 * hVal)
      (single p X (fiber i) (fiber i) + 2 * hZ ^ 2 * field (f i) X) := by
  have h := (wp.entry (fiber i) (fiber i)).sub (envelope (hs.shapes i))
  have hd Y : Price (hVal - 2 * τVal) (p Y (fiber i) (fiber i) - f i Y) := by
    have d := (hs.dust Y).entry (fiber i) (fiber i)
    rwa [Matrix.sub_apply, duo_square] at d
  rw [single_slot, field]
  have hg := (h.gain hd).value X
  rw [pot_sub] at hg
  exact cost (((show Price (2 * hVal) (-4 * hZ ^ 2 * K.pi) by zprice []).mul hg).mono (by zprice []))
    (by karith)

lemma own_imprint : Imprint (single p) (own f) (signal J) where
  off _ a b hn := (single_off wp hs _ a b hn).mono (by zprice [])
  variation _ a b hn :=
    ((single_off wp hs _ a b hn).sub (single_off wp hs _ a b hn)).mono (by zprice [])
  tilt _ i := ((single_square wp hs _ i).sub (single_square wp hs _ i)).mono (by zprice [])
  spin := by
    intro Z _ i a v hv
    let r := fun X => p X (fiber i) (mer a) - hZ * J i a X
    have hw : Wick r := (wp.entry _ _).sub
      ((envelope (hs.currents i a)).linear (hZ • LinearMap.id))
    have hg := (hw.gain (fun X => hs.mixed X i a)).slope hw.reg.smoothZ Z hv
    have ht : HolAt (pot r) Z := ⟨_, hw.reg_pot.hol _ trivial⟩
    have e (Y) : single p Y (fiber i) (mer a) + signal J i a Y =
        (-4 * hZ ^ 2 * K.pi) • pot r Y := by
      unfold r
      rw [single_slot, signal, field, pot_sub]
      simp_rw [← smul_eq_mul hZ (J i a _), pot_smul]
      simp only [smul_eq_mul]
      karith
    simp_rw [e]
    exact ⟨_, by zprice [hg], (ht.hasDifZ v).const_smul _⟩

end Own

private lemma field_shift {f} (hf : Envelope f)
    {X Z} (hx : Low (-εVal) X) (hz : Price 0 Z) :
    Price (2 * εVal) (field f (X + Z) - field f X - (X ⬝ᵥ Z) / (X ⬝ᵥ X) * ∫ᶻ Y, f Y) := by
  have wp := envelope hf
  have fp (Y) : Price (0 - 2 * τVal) (f Y) := by zprice [hf.price]
  let M := ∫ᶻ Y, f Y
  have hm : Price 0 M := (wp.gain fp).mass
  have hk := hol_kernel hx
  have hw := (wp.hol_far hx (by zprice [])).sub (hk.smul (Hol.const M))
  have h (Y) (hy : Y ∈ disc (-εVal) X) := wp.mass_far fp
    (show Low (-εVal) Y by zprice [hy, hx])
  have hd : Price 0 (X + Z - X) := by simpa using hz
  have he : X + Z ∈ disc (-εVal) X := by zprice [hd]
  have k := hk.price_sub_difZ_disc (fun _ _ => price_kernel _) he hd
  rw [add_sub_cancel_left, dif_kernel (by zprice [hx])] at k
  have kh := hw.price_sub_disc h he mem_disc_self hd
  rw [field, field]
  have hp : Price 0 (2 * K.pi) := by zprice []
  have hq := hp.mul ((k.mul hm).add (kh.mono (by zprice [])))
  refine cost (hq.mono (by zprice [])) ?_
  change _ - _ * M = _
  simp only [smul_eq_mul]
  karith [div_mul_cancel₀ ((X ⬝ᵥ Z) / (X ⬝ᵥ X)) (by zprice [] : 2 * K.pi ≠ 0) * M]

lemma mixed_notSquare (i a) : NotSquare (fiber i) (mer a) := by
  left; fin_cases i <;> fin_cases a <;> decide

private lemma neighbor_imprint {p} (wp : Wick p) {f J} (hs : Sharp p f J)
    {X} (hx : Low (-εVal) X) :
    Imprint (fun Z => single p (X + Z))
      (fun i Z => (X ⬝ᵥ Z) / (X ⬝ᵥ X) * mass f i) 0 where
  off _ a b hn := (single_off wp hs _ a b hn).mono (by zprice [])
  variation _ a b hn :=
    ((single_off wp hs _ a b hn).sub (single_off wp hs _ a b hn)).mono (by zprice [])
  tilt := by
    intro Z hz i
    have d := (single_square wp hs (X + Z) i).sub (single_square wp hs X i)
    have c : Price (2 * hVal) (2 * hZ ^ 2) := by zprice []
    have e := c.mul (field_shift (hs.shapes i) hx hz)
    refine cost ((d.mono (by zprice [])).sub e) ?_
    rw [dotProduct_zero, zero_div, add_zero]
    unfold mass
    karith
  spin := by
    intro Z hz i a v hv
    simp only [Pi.zero_apply, add_zero]
    have hp := wp.hol_far hx (by zprice [])
    have hh := (Hol.const (-4 * hZ ^ 2 * K.pi)).smul hp
    have hd : Hol (fun Y => single p (X + Y) (fiber i) (mer a)) (disc (-εVal) Z) :=
      (hh.linear (slot (fiber i) (mer a))).comp ((Hol.const X).add .id) (by
        intro Y hY
        change High _ (X + Y - X)
        rw [add_sub_cancel_left]; zprice [hz, hY])
    refine ⟨_, ?_, HolAt.hasDifZ ⟨_, hd⟩ v⟩
    exact (hd.price_difZ_disc (fun _ _ => single_off wp hs _ _ _ (mixed_notSquare ..))
      mem_disc_self hv).mono (by zprice [])

variable [Ridge] [Ridge.Valid]

def rain (j : Center) (M : Center → Hand → K) : Shapes :=
  fun i Z => εZ * Z 0 * ∑ k, M k i / (offsetZ j - offsetZ k)

lemma packet_imprint {p : Center → ProfileM} (wp : ∀ k, Wick (p k))
    {f : Center → Shapes} {J : Center → Currents}
    (hs : ∀ k, Sharp (p k) (f k) (J k)) (j) :
    Imprint (here j (∑ k, single (p k) ∘ pinpoint k))
      (own (f j) + rain j (mass ∘ f)) (signal (J j)) := by
  let g := fun k => single (p k) ∘ pinpoint k
  let T := fun k i (Z : KV 2) => εZ * Z 0 * (mass (f k) i / (offsetZ j - offsetZ k))
  have ownj : Imprint (here j (g j)) (own (f j)) (signal (J j)) :=
    (own_imprint (wp j) (hs j)).congr (fun Z _ => by
      simp only [here, g, Function.comp_apply, pinpoint_place]) rfl rfl
  have step (k) (hn : j ≠ k) : Imprint (here j (g k)) (T k) 0 := by
    let X := pinpoint k (loc j)
    have hx : Low (-εVal) X := by unfold X pinpoint; zprice [loc_exact hn]
    refine (neighbor_imprint (wp k) (hs k) hx).congr ?_ ?_ rfl
    · intro Z _
      simp only [here, g, Function.comp_apply, pinpoint, X, place]
      rw [add_sub_right_comm, smul_add, inv_smul_smul₀ (by zprice [])]
    · have e₀ : X 0 = (offsetZ j - offsetZ k) / εZ := by
        simp only [X, pinpoint, loc, Pi.smul_apply, Pi.sub_apply, vec2_zero, smul_eq_mul]
        rw [rZ_eq, ← mul_sub, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ (by zprice []),
          div_eq_mul_inv, mul_comm]
      have e₁ : X 1 = 0 := by simp [X, pinpoint, loc]
      have h₀ : X 0 ≠ 0 := by rw [e₀]; zprice [offsetZ_exact hn]
      funext i Z
      simp only [T, dotProduct, Fin.sum_univ_two, e₁, zero_mul, add_zero]
      rw [mul_div_mul_left _ _ h₀, e₀, div_div_eq_mul_div]
      karith
  refine (ownj.add (Imprint.sum (Finset.univ.erase j) (fun k hk =>
    step k (Finset.mem_erase.mp hk).1.symm))).congr ?_ ?_ ?_
  · intro Z _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [here, Pi.add_apply, Finset.sum_apply, g]
  · congr 1
    have e : T j = 0 := by funext i Z; simp [T]
    rw [← zero_add (∑ i ∈ _, T i), ← e, Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    funext i Z
    simp only [Finset.sum_apply, rain, Finset.mul_sum, T, Function.comp_apply]
  · simp

/-! ## Kerr and final reading -/

-- Common context for the remaining proof.

variable [KerrK.Theory] [Atlas.Geometry] [PatchTheory]

open Atlas.Geometry

lemma atX_dom {x} (hx : x ∈ thin) : atX x ∈ Atlas.domain := by
  simpa only [Atlas.domain, atX, Set.mem_ofPred, bot2_stack2] using! hx

lemma point_tube {x} (hx : x ∈ thin) : point x ∈ tube :=
  chart_maps (atX_dom hx)

lemma project_point {x} (hx : x ∈ thin) : project (point x) = x :=
  (project_chart (atX_dom hx)).trans (bot2_stack2 ..)

lemma jac_price {x} (hx : x ∈ thin) : Price 0 (Mer.jac x) :=
  (chartJac_limited (atX_dom hx)).price

lemma jac_det {x} (hx : x ∈ thin) : ExactPrice 0 (Mer.jac x).det :=
  chartJac_det_exact (atX_dom hx)

lemma pull_ref {x} (hx : x ∈ thin) : pullG refG x = ref x :=
  metric_chart (atX_dom hx)

lemma spin_high : High 0 Atlas.spin := by
  unfold Atlas.spin; zprice []

lemma spin_small : |Atlas.spin| ≤ 1 / 2 := by zprice +sign [spin_high]

lemma tube_sr {y} (hy : y ∈ tube) : 2.1 ≤ AxK.srad y :=
  le_of_lt (lt_trans (by norm_num : (2.1 : K) < 5 / 2)
    (((Shadows.ofNat 5).div (.ofNat 2) (by norm_num)).lt hy.1 (by norm_num)))

lemma tube_outer {y} (hy : y ∈ tube) : (Atlas.spin, y) ∈ KerrK.outer :=
  ⟨by change |Atlas.spin| < 1; zprice +sign [spin_high], lt_of_le_of_lt (KerrK.rplus_le _)
    ((Shadows.ofNat 2).lt hy.1 (by norm_num))⟩

variable [Cal.ZoomTheory]
lemma refG_local : LocalM 0 refG := by
  unfold refG
  constructor
  · intro y hy; exact KerrK.toric_bl (tube_outer hy)
  · have m : Set.MapsTo (fun y => (Atlas.spin, y)) tube KerrK.outer := by
      intro y hy; exact tube_outer hy
    have := KerrK.model_bl.lifts.comp ((LiftsOn.const Atlas.spin).pair .id) m
    exact this
  · intro y hy
    have m : Set.MapsTo (fun z => (Atlas.spin, z)) (disc 0 y) (disc 0 (Atlas.spin, y)) := by
      intro z hz
      change High 0 ((Atlas.spin, z) - (Atlas.spin, y))
      rw [Prod.mk_sub_mk, sub_self]
      zprice [hz]
    have := (KerrK.hol_bl spin_small (tube_sr hy)).comp ((Hol.const Atlas.spin).pair .id) m
    exact this
  · intro y hy; exact (KerrK.metric_bl (tube_outer hy)).isSymm
  · intro y hy; exact KerrK.rev_bl (tube_outer hy)

lemma refG_price {y} (hy : y ∈ tube) : Price 0 (refG y) :=
  KerrK.price_bl spin_small (tube_sr hy)

lemma price_det {g : KMat 4 4} (h : Price 0 g) : Price 0 g.det := by
  simpa only [mul_zero] using h.detZ

lemma price_inv {g : KMat 4 4} (h : Price 0 g) (k : ExactPrice 0 g.det) :
    Price 0 g⁻¹ := by simpa using h.matrix_invZ k.2

lemma refG_det {y} (hy : y ∈ tube) : ExactPrice 0 (refG y).det := by
  have h : Price 0 (refG y)⁻¹ := KerrK.price_inv_bl spin_small (tube_sr hy)
  have d : (refG y).det ≠ 0 := (KerrK.metric_bl (tube_outer hy)).det_ne
  have k := price_det h
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv] at k
  zprice [price_det (refG_price hy), k, d]

lemma ref_price {x} (hx : x ∈ thin) : Price 0 (ref x) := by
  rw [← pull_ref hx, pullG]
  zprice [jac_price hx, refG_price (point_tube hx)]

lemma ref_det {x} (hx : x ∈ thin) : ExactPrice 0 (ref x).det := by
  rw [← pull_ref hx, pullG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  zprice [jac_det hx, refG_det (point_tube hx)]

lemma swap_thin {x} (hx : x ∈ thin) : swap x ∈ thin := by
  apply Shadows.pi; intro i; fin_cases i
  · exact Shadows.apply hx 0
  · simpa using! (Shadows.apply hx 1).neg

lemma ref_patch : Patch 0 ref := by
  have h := PatchTheory.patchG le_rfl refG_local
  exact {
    lifts := h.lifts.congr (fun _ hx => pull_ref hx)
    hol := fun _ hx => (h.hol _ hx).congr (fun _ hy => pull_ref (thin_open hx hy))
    symm := fun _ hx => pull_ref hx ▸ h.symm _ hx
    rev := by
      intro _ hx
      rw [← pull_ref (swap_thin hx), ← pull_ref hx, h.rev _ hx]
  }

lemma thin_zero : (0 : KV 2) ∈ thin := Shadows.zero

lemma ref_near {x d} (hx : Price d x) (hd : 0 < d) : Price d (ref x - eta) := by
  rw [← ref_zero]
  simpa using (ref_patch.hol _ thin_zero).price_sub_disc
    (fun _ hy => ref_price (thin_open thin_zero hy)) (by zprice [hx, hd]) mem_disc_self
    (show Price d (x - 0) by simpa using hx)

lemma ref_diag (x) : ref x =
    diag2 (Atlas.fiber x) (Matrix.diagonal fun _ => Atlas.factor x) := by
  simp only [ref, Atlas.metric, atX, bot2_stack2]

private lemma factor_entry (x) : Atlas.factor x = ref x 2 2 := by rw [ref_diag]; rfl

private lemma ref_fiber (x i j) : ref x (fiber i) (fiber j) = Atlas.fiber x i j := by
  rw [ref_diag]; fin_cases i <;> fin_cases j <;> rfl

lemma ref_mixed (x i a) : ref x (fiber i) (mer a) = 0 := by
  rw [ref_diag]; fin_cases i <;> fin_cases a <;> rfl

private lemma ref_tilt {x} (hx : Price DVal x) (i) :
    Price (2 * DVal) (ref x (fiber i) (fiber i) - 2 * sZ * K.real (T.tilt i) * x 0) := by
  rw [ref_fiber]; exact fiber_tilt hx _

private lemma ref_affine {x} (hx : Price DVal x) (a b) :
    Price (2 * hVal) (ref x a b - (1 + affine x) * eta a b) := by
  have ht i : Price (2 * hVal) (Atlas.fiber x i i) := by zprice [hx, fiber_tilt hx i]
  have ht' (i) : Price (2 * hVal) (Atlas.fiber x i i - (1 + affine x) * 0) := by simpa using ht i
  have hz : Price (2 * hVal) (0 - (1 + affine x) * 0) := by simp
  have hp : Price (2 * hVal) (Atlas.fiber x 0 1 - (1 + affine x) * 1) := by
    rw [mul_one]; exact fiber_pair hx
  have hq : Price (2 * hVal) (Atlas.factor x - (1 + affine x) * 1) := by
    rw [mul_one]; exact factor_affine hx
  have he : Atlas.fiber x 1 0 = Atlas.fiber x 0 1 :=
    congrFun (congrFun (Atlas.fiber_symmetric x) 0) 1
  rw [ref_diag]
  fin_cases a <;> fin_cases b
  · exact ht' 0
  · exact hp
  · exact hz
  · exact hz
  · exact (he.symm ▸ hp : Price _ (Atlas.fiber x 1 0 - (1 + affine x) * 1))
  · exact ht' 1
  · exact hz
  · exact hz
  · exact hz
  · exact hz
  · exact hq
  · exact hz
  · exact hz
  · exact hz
  · exact hz
  · exact hq

lemma ref_reading (j) : Price 0 (reading j ref) := by
  rw [price_pi_iff]
  intro i
  unfold reading potential
  zprice [ref_tilt (loc_price j) i, loc_price j]

lemma reading_price {t} (ht : t ≤ 0) (j) {g}
    (h : Price (2 * hVal + t) (g (loc j) - ref (loc j))) :
    Price t (reading j g) := by
  rw [price_pi_iff]; intro i
  have d := h.entry (fiber i) (fiber i)
  rw [Matrix.sub_apply] at d
  unfold reading potential
  zprice [d, ht, ref_tilt (loc_price j) i, loc_price j]

private lemma ref_tilt_var (j) {Z} (hz : Price 0 Z) (i) :
    Price (2 * hVal + 2 * εVal)
      (here j ref Z (fiber i) (fiber i) - ref (loc j) (fiber i) (fiber i)
        - 2 * hZ ^ 2 * εZ * K.real (T.tilt i) * Z 0) := by
  have h := (ref_tilt (place_price j hz) i).sub (ref_tilt (loc_price j) i)
  have e : sZ * rZ = hZ ^ 2 * εZ := by
    rw [sZ_eq, rZ_eq, DZ_eq]
    karith [div_mul_cancel₀ hZ (mon_pos εVal).ne' * (hZ * εZ)]
  refine cost (h.mono (by zprice [])) ?_
  simp only [here, place, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  karith [e * (K.real (T.tilt i) * Z 0)]

private lemma ref_affine_var (j) {Z} (hz : Price 0 Z) (a b) :
    Price (2 * hVal + εVal) (here j ref Z a b - ref (loc j) a b - rZ * affine Z * eta a b) := by
  have hd : Hol (fun x => ref x a b - (1 + affine x) * eta a b) (disc DVal (loc j)) := by
    refine Hol.sub (((ref_patch.hol _ (loc_sh j)).entryZ a b).mono (disc_anti (by zprice []))) ?_
    unfold affine; zmove
  have h : Price rVal (place j Z - loc j) := by rw [place, add_sub_cancel_left]; zprice [hz]
  have p := hd.price_sub_disc (fun x hx => ref_affine (by zprice [hx, loc_price j]) _ _)
    (by zprice [h]) mem_disc_self h
  refine cost (p.mono (by zprice [])) ?_
  simp only [here, affine, place, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  karith

def slope (B : Trim) : Shapes := fun i Z => εZ * (B i ⬝ᵥ Z)

@[simp] lemma slope_zero : slope 0 = 0 := by
  funext i Z; simp [slope]

/-- Change in null-square contributions, with trim (and arbitrary
constant null shifts). -/
lemma slope_imprint (B : Trim) (a : KV 2) :
    Imprint (fun Z => duo (fun i => a i - 2 * hZ ^ 2 * slope B i Z)) (slope B) 0 where
  off _ _ _ hn := by rw [duo_outside _ hn]; exact .zero
  variation _ _ _ hn := by simp only [duo_outside _ hn, sub_zero]; exact .zero
  tilt _ i := by rw [duo_square, duo_square, sub_add_cancel, sub_add_cancel, sub_self]; exact .zero
  spin _ i c _ _ := by
    simp only [duo_outside _ (mixed_notSquare i c), Pi.zero_apply, add_zero]
    exact ⟨_, .zero, .const _⟩

def Note (j : Center) (g : ProfileM) (f : Shapes) (J : Currents)
    (M : Center → Hand → K) (B : Trim) : Prop :=
  Imprint (here j g - here j ref) (own f + rain j M + slope B) (signal J)

private lemma note_gradient (j M B f i Z) :
    (own f + rain j M + slope B) i Z =
    field (f i) Z + εZ * (gradient M j B i ⬝ᵥ Z) + εZ * K.real (T.tilt i) * Z 0 := by
  simp only [Pi.add_apply, own, rain, slope, gradient, incident, sub_dotProduct]
  simp only [dotProduct, Fin.sum_univ_two, vec2_zero, vec2_one]
  rw [show algebraMap ℝ K = K.real from ?_]
  · karith
  · rfl

lemma Note.signature {j g f J M B}
    (h : Note j g f J M B) : Signature j g f J (gradient M j B) := by
  unfold Note at h
  constructor
  · intro Z hz i
    have d := h.tilt hz i
    simp only [note_gradient, dotProduct_zero, Pi.zero_apply, mul_zero, add_zero,
      Pi.sub_apply, Matrix.sub_apply, here, place_zero] at d
    have p := d.add (ref_tilt_var j hz i)
    have k : Price (-(2 * hVal)) (-(2 * hZ ^ 2)⁻¹) := by zprice []
    refine cost ((k.mul p).mono (by zprice [])) ?_
    simp only [baseline, potential, here]
    apply mul_right_cancel₀ (by zprice [] : 2 * hZ ^ 2 ≠ 0)
    rw [mul_right_comm (-(2 * hZ ^ 2)⁻¹), neg_mul, inv_mul_cancel₀ (by zprice [])]
    karith [div_mul_cancel₀ (-g (place j Z) (fiber i) (fiber i)) (by zprice [] : 2 * hZ ^ 2 ≠ 0),
      div_mul_cancel₀ (-g (loc j) (fiber i) (fiber i)) (by zprice [] : 2 * hZ ^ 2 ≠ 0)]
  · intro Z hz i a v hv
    obtain ⟨b, hb, d⟩ := h.spin hz i a hv
    simp only [Pi.sub_apply, Matrix.sub_apply, here, ref_mixed, sub_zero, signal] at d
    exact d.difZ.symm ▸ hb
  · intro Z hz a b hn
    simpa only [Pi.sub_apply, Matrix.sub_apply, here, sub_add_sub_cancel] using
      (h.off hz hn).add (ref_affine (place_price j hz) a b)
  · intro Z hz a b hn
    refine cost ((h.variation hz hn).add (ref_affine_var j hz a b)) ?_
    simp only [Pi.sub_apply, Matrix.sub_apply, here, place_zero]
    karith

/-! ## Reading off the logs -/

lemma square_cases (a b) :
    NotSquare a b ∨ ∃ i, a = fiber i ∧ b = fiber i := by
  by_cases h : a = b
  · subst b; fin_cases a
    · exact .inr ⟨0, rfl, rfl⟩
    · exact .inr ⟨1, rfl, rfl⟩
    · exact .inl (.inr (by decide))
    · exact .inl (.inr (by decide))
  · exact .inl (.inl h)

private lemma single_point {p} (wp : Wick p) {f J} (hs : Sharp p f J)
    {X} (hx : Low (-εVal) X) :
    Price εVal ((hZ ^ 2)⁻¹ • single p X - pointLog X • duo (mass f)) := by
  rw [price_matrix_iff]
  intro a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rcases square_cases a b with hn|⟨i, rfl, rfl⟩
  · rw [duo_outside _ hn, mul_zero, sub_zero]
    zprice [single_off wp hs X _ _ hn]
  rw [duo_square]
  have hf := hs.shapes i
  have fp Y : Price (0 - 2 * τVal) (f i Y) := by zprice [hf.price]
  have d := (envelope hf).mass_far fp hx
  have k := single_square wp hs X i
  have c : Price (-2 * hVal) (hZ ^ 2)⁻¹ := by zprice []
  have e : pointLog X = -(4 * K.pi * kernel X) := by
    rw [pointLog, kernel, mul_div_cancel₀ _ (by zprice [])]
  rw [e, mass]
  have b : Price 0 (4 * K.pi) := by zprice []
  refine cost (((c.mul k).mono (by zprice [])).sub ((b.mul d).mono (by zprice []))) ?_
  rw [field, smul_eq_mul]
  karith [inv_mul_cancel₀ (by zprice [] : hZ ^ 2 ≠ 0) * (K.pi * pot (f i) X)]

lemma packet_point {p : Center → ProfileM} (wp : ∀ k, Wick (p k))
    {f : Center → Shapes} {J : Center → Currents}
    (hs : ∀ k, Sharp (p k) (f k) (J k)) :
    ∃ C : KMat 4 4, Price 0 C ∧ ∀ x, (∀ j, Low DVal (x - loc j)) →
      Price εVal ((hZ ^ 2)⁻¹ • (∑ k, single (p k) ∘ pinpoint k) x -
        C - logModel (mass ∘ f) x) := by
  let s := -(rZ⁻¹ * rZ⁻¹).log
  refine ⟨∑ j, s • duo (mass (f j)), .sum ?_, ?_⟩
  · intro j _
    have h : Price 0 s := (Price.log _).neg
    zprice [h, duo_price (strength (hs j).shapes)]
  intro x hx
  rw [Finset.sum_apply, Finset.smul_sum, logModel, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Price.sum (fun j _ => ?_)
  have he : pointLog (pinpoint j x) = s + pointLog (x - loc j) := by
    rw [pointLog, pinpoint, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      K.log_mul (by zprice []) (mt dotProduct_self_eq_zero.mp (by zprice [hx j])), neg_add]
    rfl
  have k := single_point (wp j) (hs j)
    (show Low (-εVal) (pinpoint j x) by unfold pinpoint; zprice [hx j])
  rw [he, add_smul, ← sub_sub] at k
  exact k

/-! ## Meridian Poisson profile

Here we work in physical (compact) length units for both packets
and dipoles.
-/

def swapL : KV 2 →ₗ[K] KV 2 where
  toFun := swap
  map_add' _ _ := ext2 rfl (neg_add ..)
  map_smul' _ _ := ext2 rfl (mul_neg ..).symm

def switchL : KMat 4 4 →ₗ[K] KMat 4 4 where
  toFun := switch
  map_add' x y := by unfold switch; rw [mul_add, add_mul]
  map_smul' a x := by unfold switch; rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

private lemma flip_mul : flipMat * flipMat = 1 := by
  rw [flipMat, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; apply ext4 <;> simp

private lemma switch_mul (g h) : switch (g * h) = switch g * switch h := by
  unfold switch
  simp_rw [mul_assoc]
  rw [← mul_assoc flipMat flipMat, flip_mul, one_mul]

private lemma switch_det (g) : (switch g).det = g.det := by
  rw [switch, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, flip_mul,
    Matrix.det_one, one_mul]

private lemma switch_22 (g) : switch g 2 2 = g 2 2 := by
  simp [switch, flipMat]

lemma switch_add (g h) : switch (g + h) = switch g + switch h := map_add switchL ..
lemma switch_sub (g h) : switch (g - h) = switch g - switch h := map_sub switchL ..
lemma switch_smul (s : K) (g) : switch (s • g) = s • switch g := map_smul switchL ..

private lemma switch_pair (g h) : EE.pair (switch g) (switch h) = EE.pair g h := by
  unfold EE.pair
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  let s := vec4 (-1 : K) (-1) 1 (-1)
  have e (m) : switch m i j = s j * s i * m i j := by
    rw [switch, flipMat, Matrix.mul_diagonal, Matrix.diagonal_mul]
    unfold s; karith
  have e₂ (i) : s i ^2 = 1 := by fin_cases i <;> simp [s]
  rw [e, e, mul_mul_mul_comm, ← sq, mul_pow, e₂, e₂, one_mul, one_mul]

lemma ref_metric {x} (hx : x ∈ thin) : EE.IsMetric (ref x) :=
  ⟨ref_patch.symm _ hx, isUnit_iff_ne_zero.mpr (by zprice [ref_det hx])⟩

private lemma rhs_formula {x} (hx : x ∈ thin) (s) :
    toRhs x s =
      (- ref x 2 2 / |(ref x).det|.sqrt) •
      (ref x * s * ref x - (EE.half * EE.pair (ref x) s) • ref x) := by
  have p := (ref_metric hx).inv.pair_raise_self s
  rw [Matrix.nonsing_inv_nonsing_inv _ (ref_metric hx).isUnit_det] at p
  rw [toRhs, ← factor_entry]
  change _ • EE.rev (ref x) (ref x)⁻¹ (EE.raise (ref x) s) = _
  rw [EE.rev, p]
  rfl

variable [Socket] [KRespond] [Mer.Theory] [ElemTheory]

private lemma rhs_symm {x} (hx : x ∈ thin) {s : KMat 4 4} (hs : s.IsSymm) : (toRhs x s).IsSymm :=
  (EE.rev_isSymm (ref_metric hx).isSymm _ (EE.raise_isSymm (ref_metric hx).isSymm hs)).smul _

private lemma rhs_rev {x} (hx : x ∈ thin) (s) :
    toRhs (swap x) (switch s) = switch (toRhs x s) := by
  rw [rhs_formula (swap_thin hx), ref_patch.rev x hx, rhs_formula hx, switch_det,
    switch_22, switch_pair, switch_smul, switch_sub, switch_mul, switch_mul, switch_smul]

lemma price_half : Price 0 (EE.half : K) := by
  rw [EE.half, map_inv₀, map_ofNat]
  zprice []

lemma price_pair {g s : KMat 4 4} {p q} (hg : Price p g) (hs : Price q s) :
    Price (p + q) (EE.pair g s) :=
  Price.sum (fun i _ => Price.sum (fun j _ => (hg.entry i j).mul (hs.entry i j)))

lemma exact_rt {s : K} (h : ExactPrice 0 s) : ExactPrice 0 |s|.sqrt := by
  zprice +sign [h]

private lemma rhs_price {x} (hx : x ∈ thin) {s t} (hs : Price t s) : Price t (toRhs x s) := by
  rw [rhs_formula hx]
  have hg := ref_price hx
  zprice [hs, hg, exact_rt (ref_det hx), price_half, price_pair hg hs]

lemma lift_det {A R : Type} [Reps A R] {S : Set A} {g : A → KMat 4 4} (h : LiftsOn g S) :
    LiftsOn (fun x => (g x).det) S :=
  ⟨(fun x => (h.model x).det), fun _ hx _ hr => (h.models hx hr).det⟩

lemma arc_abs {s : K → K} (h : Arc s) (hp : ∀ t ∈ delta, ExactPrice 0 (s t)) :
    Arc (fun t => |s t|) := by
  simp_rw [← K.sqrt_sq_eq_abs]
  have h₀ := hp _ zero_mem_delta
  exact (h.pow 2).sqrt (p := 0) (by zprice [h₀]) (fun _ ht => by zprice [hp _ ht, h₀])

lemma arc_rt {s : K → K} (h : Arc s) (hp : ∀ t ∈ delta, ExactPrice 0 (s t)) :
    Arc (fun t => |s t|.sqrt) := by
  have h₀ := hp _ zero_mem_delta
  exact (arc_abs h hp).sqrt (p := 0) (by zprice [h₀]) (fun _ ht => by zprice [hp _ ht, h₀])

private lemma rhs_lifts {f : ProfileM} (h : LiftsOn f thin) :
    LiftsOn (fun x => toRhs x (f x)) thin := by
  have hg := ref_patch.lifts
  refine LiftsOn.congr ?_ (fun x hx => (rhs_formula hx (f x)).symm)
  unfold EE.pair
  zmove [h, hg, lift_det hg]
  intro _ hx; zprice [exact_rt (ref_det hx)]

private lemma rhs_hol {w} (hw : 0 ≤ w) {x} (hx : x ∈ thin) {f : ProfileM} (h : Hol f (disc w x)) :
    Hol (fun y => toRhs y (f y)) (disc w x) := by
  have m : disc w x ⊆ thin := (disc_anti hw).trans (thin_open hx)
  refine Hol.congr ?_ (fun y hy => (rhs_formula (m hy) (f y)).symm)
  have hg := (ref_patch.hol _ hx).mono (disc_anti hw)
  have hv : Hol (fun y => |(ref y).det|.sqrt) (disc w x) :=
    fun _ a b => arc_rt (hg.detZ a b) (fun _ ht => ref_det (m (b ht)))
  apply (((hg.entryZ 2 2).neg).div hv (fun _ hy => exact_rt (ref_det (m hy)))).smul
  exact ((hg.mul h).mul hg).sub (((Hol.const _).mul
    (Hol.sum (fun i _ => Hol.sum (fun j _ => (hg.entryZ i j).mul (h.entryZ i j))))).smul hg)

lemma shear_price {x g p q} (hx : Price p x) (hg : Price q g) : Price (p + q) (shear x g) :=
  Price.sum (fun i _ => (hx.apply i).smul (Price.sum (fun j _ => Price.sum (fun k _ =>
    ((hg.entry j k).smul (((Theory.coeff_price.apply i).apply j).apply k)).mono
      (by rw [add_zero])))))

private def put (i : Fin 2) : KMat 4 4 →ₗ[K] KMat 4 4 :=
  ∑ j, ∑ k, (LinearMap.toSpanSingleton K _ (coeff i j k)).comp (slot j k)

private lemma shear_eq (x g) : shear x g = ∑ i, x i • put i g := by
  simp only [shear, put, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.toSpanSingleton_apply, slot_apply]

lemma shear_add (x g h) : shear x (g + h) = shear x g + shear x h := by
  simp only [shear_eq, map_add, smul_add, Finset.sum_add_distrib]

lemma hol_shear {S : Set (KV 2)} {u : ProfileM} (h : Hol u S) :
    Hol (fun x => shear x (u x)) S := by
  simp_rw [shear_eq]
  exact Hol.sum (fun i _ => (Hol.id.apply i).smul (h.linear (put i)))

lemma input_add (x g h) : input x (g + h) = input x g + input x h := by
  unfold input toRhs
  dsimp only
  rw [EE.raise_add, EE.rev_add, smul_add, shear_add, add_add_add_comm]

@[simp] lemma input_zero (x) : input x 0 = 0 :=
  by simpa using (input_add x 0 0).symm

private lemma input_price {x} (hx : x ∈ thin) {s p} (hs : Price p s) : Price p (input x s) :=
  (rhs_price hx hs).add ((shear_price (Shadows.price hx)
    (rhs_price hx hs)).mono (by rw [zero_add]))

private lemma input_origin (s) : input 0 s = -dual s := by
  simp only [input, shear, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, toRhs]
  change (-Atlas.factor 0 / |(ref 0).det|.sqrt) •
      EE.rev (ref 0) (ref 0)⁻¹ (EE.raise (ref 0) s) = _
  rw [ref_zero, eta_inv, Atlas.factor_zero, eta_det, abs_neg, abs_one, K.sqrt_one,
    div_one, neg_smul, one_smul]
  rfl

def spark (f : ProfileM) : ProfileM := fun x => input x (f x)

private lemma spark_hol {w} (hw : 0 ≤ w) {x} (hx : x ∈ thin) {f : ProfileM} (h : Hol f (disc w x)) :
    Hol (spark f) (disc w x) :=
  (rhs_hol hw hx h).add (hol_shear (rhs_hol hw hx h))

private lemma input_difference {x d} (hx : Price d x) (hd : 0 < d) {s p} (hs : Price p s) :
    Price (p + d) (input x s + dual s) := by
  rw [← sub_neg_eq_add (input x s), ← input_origin]
  have h : Hol (fun x => input x s) (disc 0 0) := spark_hol le_rfl thin_zero (.const s)
  simpa using h.price_sub_disc (fun _ hy => input_price (thin_open thin_zero hy) hs)
    (by zprice [hx, hd]) mem_disc_self (show Price d (x - 0) by simpa using hx)

private lemma spark_patch {w} (hw : 0 ≤ w) {f : ProfileM} (hf : Patch w f) : Patch w (spark f) where
  lifts := by
    have h := rhs_lifts hf.lifts
    apply h.add
    simp_rw [shear_eq]
    exact LiftsOn.sum (fun i _ => (LiftsOn.id.apply i).smul (h.linear (put i)))
  hol _ hx := spark_hol hw hx (hf.hol _ hx)
  symm _ hx :=
    let h := rhs_symm hx (hf.symm _ hx)
    h.add (Theory.shear_symm _ _ h)
  rev x hx := by
    unfold spark input
    rw [hf.rev x hx, rhs_rev hx, Theory.shear_rev _ _ (rhs_symm hx (hf.symm _ hx)), switch_add]

abbrev scale : ℝ := 0.999 * hVal

structure Flash (w : ℝ) (f : ProfileM) : Prop extends Patch w f where
  width : 0 ≤ w
  support {x} : f x ≠ 0 → Price scale x

namespace Flash

variable {w : ℝ} {f : ProfileM} (h : Flash w f)
include h

lemma charged : Flash w (spark f) where
  toPatch := spark_patch h.width h.toPatch
  width := h.width
  support hn := h.support (fun he => hn (by rw [spark, he, input_zero]))

private lemma off {x} (hx : x ∉ thin) : f x = 0 := by
  by_contra hn
  exact hx (High.shadows (by zprice [h.support hn]))

lemma reg : RegularZ w f Set.univ where
  lifts := by
    refine LiftsOn.glue₂ (.high .id 0) (.not_price .id scale) (fun _ _ => by zprice [])
      (h.lifts.mono (fun _ hx => High.shadows hx.2)) ?_
    exact (LiftsOn.const 0).congr (fun _ hx => (not_ne_iff.mp (fun hn => hx.2 (h.support hn))).symm)
  hol x _ := by
    by_cases hx : x ∈ thin
    · exact h.hol _ hx
    · refine (Hol.const 0).congr (fun y hy => (h.off (fun he => hx (thin_open he ?_))).symm)
      change y ∈ disc w x at hy
      zprice [hy, h.width]

lemma int : IntegrableZ f volumeZ :=
  integrableZ_volumeZ.mpr ⟨h.reg.liftsOn, scale, fun _ => h.support⟩

lemma laws : Pot.Laws f := pot_laws h.int

lemma potReg : RegularZ w (pot f) Set.univ := h.laws.regular h.reg

private lemma symm_all (x) : (f x).IsSymm := by
  by_cases hx : x ∈ thin
  · exact h.symm _ hx
  · rw [h.off hx]; exact Matrix.isSymm_zero

private lemma rev_all (x) : f (swap x) = switch (f x) := by
  by_cases hx : x ∈ thin
  · exact h.rev _ hx
  · have k : swap x ∉ thin := fun he => hx (by simpa [swap] using swap_thin he)
    rw [h.off hx, h.off k]
    exact (map_zero switchL).symm

lemma patch_pot : Patch w (pot f) where
  lifts := h.potReg.liftsOn.mono (Set.subset_univ _)
  hol _ _ := h.potReg.hol _ trivial
  symm x _ := by
    have e := pot_map f (Matrix.transposeLinearEquiv _ _ K K).toLinearMap x
    change pot (fun x => (f x)ᵀ) x = _ at e
    simp_rw [(h.symm_all _).eq] at e
    exact e.symm
  rev x _ := by
    calc pot f (swap x)
        _ = pot (fun y => f (swap y)) x := (h.laws.orthogonal swapL (by
          intro y
          change swap y ⬝ᵥ swap y = _
          simp [swap, dotProduct, Fin.sum_univ_two]) x).symm
        _ = switch (pot f x) := by
          simp_rw [h.rev_all]
          exact pot_map f switchL x

private lemma lap_pot (x) : lap (pot f) x = f x := by
  have e := h.laws.lap h.reg.smoothZ x
  rw [lap2, Fin.sum_univ_two] at e
  exact e

private lemma gain {p} (hp : Price p f) : Pot.Gain f (p + 2 * scale) (p + scale) :=
  h.laws.ball hp.apply (c := 0) (fun _ hn => by rw [sub_zero]; exact h.support hn)

private lemma charged_price {p} (hp : Price p f) : Price p (spark f) := by
  rw [price_pi_iff]
  intro x
  by_cases hx : x ∈ thin
  · exact input_price hx (hp.apply x)
  · rw [h.charged.off hx]; exact .zero

/-- Drop the coefficient correction. -/
lemma drop {r p} (hp : Price p f) (c : KV 2)
    (hs : ∀ x, f x ≠ 0 → Price r (x - c)) {d} (hd : 0 < d)
    (hdx : ∀ x, f x ≠ 0 → Price d x) (x) :
    Price (p + d + 2 * r) (pot (spark f) x + dual (pot f x)) := by
  let v := fun x => spark f x + dual (f x)
  have hoff (y) (he : f y = 0) : v y = 0 := by simp [v, spark, he]
  have hi : IntegrableZ v volumeZ := integrableZ_volumeZ.mpr
    ⟨h.charged.reg.liftsOn.add (h.reg.liftsOn.linear dualMap), scale,
      fun y hn => h.support (fun he => hn (hoff y he))⟩
  have hv (y) : Price (p + d) (v y) := by
    by_cases hy : f y = 0
    · rw [hoff y hy]; exact .zero
    · exact input_difference (hdx y hy) hd (hp.apply y)
  have z := ((pot_laws hi).ball hv (fun y hn => hs y (mt (hoff y) hn))).value x
  rw [← dualMap_apply, ← pot_map, ← pot_add]
  exact z

omit h in
lemma depth_nonneg {x d} (hx : x ∈ thin) (hd : Depth x d) : 0 ≤ d := by
  zprice [Shadows.price hx, hd.2.2]

omit h in
lemma price_unit {n} (i : Fin n) : Price 0 (Pi.single i 1 : KV n) := by
  rw [price_pi_iff]; intro j
  rw [Pi.single_apply]; split <;> zprice []

private lemma two {x d p} (hx : x ∈ thin) (hd : Depth x d)
    (hv : ∀ y ∈ thin, Depth y d → Price p (pot f y))
    (hf : scale ≤ d → Price (p - 2 * scale) f) :
    Two p (p - d) (p - 2 * d) (pot f) x := by
  rcases lt_or_ge d scale with hlt|hle
  · have low : Low d x := hd.2.2.resolve_right (by zprice [hlt])
    have q := h.laws.hol_off (x := x) (w := d) (fun y hn => by zprice [h.support hn, hlt, low])
    have k (y) (hy : y ∈ disc d x) : Price p (pot f y) :=
      hv y (thin_open hx (disc_anti (depth_nonneg hx hd) hy))
        ⟨by zprice [hd.1, hy], hd.2.1, .inl (by zprice [low, hy])⟩
    have g (v) (pv : Price 0 v) (y) (hy : y ∈ disc d x) :=
      q.price_difZ_disc k hy pv
    exact ⟨⟨hv _ hx hd, fun i => (g _ (price_unit i) _ mem_disc_self).mono (by zprice [])⟩,
      fun i j => ((q.hol_difZ_const (.disc ..) _).price_difZ_disc
        (g _ (price_unit j)) mem_disc_self (price_unit i)).mono (by zprice [])⟩
  · exact ⟨⟨hv _ hx hd, fun i =>
      ((h.gain (hf hle)).slope h.reg.smoothZ x (price_unit i)).mono (by zprice [hle])⟩,
      fun i j => (h.laws.hessian h.reg.smoothZ (hf hle).apply x
        (price_unit j) (price_unit i)).mono (by zprice [hle])⟩

lemma feed {p} {S : KFieldM}
    (he : Set.EqOn (pullS S) f thin)
    (ho : ∀ y ∈ kBelt, y ∉ cone → Price p (S y))
    (hf : Price (p - 2.11 * hVal) f)
    (hv : ∀ y ∈ thin, ∀ d, Depth y d → Price (p - 0.12 * d) (pot (spark f) y)) :
    Input w p S (pot (spark f)) where
  reg := h.charged.patch_pot
  solves _ hx _ _ := by rw [h.charged.lap_pot, he hx, spark, sub_self]; exact .zero
  bound x hx d hd := by
    rw [show p - 2.12 * d = p - 0.12 * d - 2 * d by ring, show p - 1.12 * d = p - 0.12 * d - d by ring]
    exact h.charged.two hx hd (fun _ hy hz => hv _ hy _ hz)
      (fun hle => (h.charged_price hf).mono (by zprice [hle]))
  outer := ho

end Flash
open Flash (depth_nonneg price_unit)
open Cal (D)

private lemma dif_shear {u : ProfileM} {x v m} (h : HasDifZ u x v m) :
    HasDifZ (fun y => shear y (u y)) x v (shear v (u x) + shear x m) := by
  simp_rw [shear_eq]
  rw [← Finset.sum_add_distrib]
  exact HasDifZ.sum (fun i _ => ((HasDifZ.id (x := x) (v := v)).apply i).smul (h.linear (put i)))

private lemma merge_one {p m u} (he : Error p m u) {x d} (hx : x ∈ thin) (hd : Depth x d)
    (hm : HolAt (pullG m) x) (hu : HolAt u x)
    {a b} (ho : One a b u x) (hb : b ≤ a) (ha : a ≤ p) :
    One a b (pullG m) x := by
  have px : Price 0 x := Shadows.price hx
  have e := he.near _ hx _ hd
  refine ⟨?_, ?_⟩
  · have s := (shear_price px ho.bound).mono (show a ≤ 0 + a by simp)
    refine cost ((e.bound.mono ha).add (ho.bound.sub s)) ?_
    rw [Pi.sub_apply, unshear, sub_add_cancel]
  · intro i
    let v : KV 2 := Pi.single i 1
    have h := hu.hasDifZ v
    let z := D i u x - (shear v (u x) + shear x (D i u x))
    have hz : Price b z := (ho.der i).sub
      (((shear_price (price_unit i) ho.bound).mono (by simpa using hb)).add
        ((shear_price px (ho.der i)).mono (by simp)))
    have ht : D i (pullG m - unshear u) x = D i (pullG m) x - z :=
      ((hm.hasDifZ v).sub (h.sub (dif_shear h))).difZ
    refine cost (((e.der i).mono (hb.trans ha)).add hz) ?_
    rw [ht, sub_add_cancel]

lemma patch_sub {w g f} (hg : Patch w g) (hf : Patch w f) : Patch w (g - f) where
  lifts := hg.lifts.sub hf.lifts
  hol _ hx := (hg.hol _ hx).sub (hf.hol _ hx)
  symm _ hx := (hg.symm _ hx).sub (hf.symm _ hx)
  rev x hx := by simp only [Pi.sub_apply, hg.rev _ hx, hf.rev _ hx, switch_sub]

lemma patch_congr {w g f} (hg : Patch w g) (hw : 0 ≤ w) (e : Set.EqOn g f thin) :
    Patch w f where
  lifts := hg.lifts.congr e
  hol _ hx := (hg.hol _ hx).congr (e.mono ((disc_anti hw).trans (thin_open hx)))
  symm _ hx := e hx ▸ hg.symm _ hx
  rev _ hx := by rw [← e hx, ← e (swap_thin hx), hg.rev _ hx]

lemma pullG_sub (A B) : pullG (A - B) = pullG A - pullG B := by
  funext x; simp [pullG, mul_sub, sub_mul]

lemma pullS_sub (A B) : pullS (A - B) = pullS A - pullS B := by
  funext x; simp [pullS, mul_sub, sub_mul, smul_sub]

lemma sol_local {w a Λ S H g} (hg : KSol w a Λ S H g) : LocalM w g where
  toric _ hy := hg.toric _ (PatchTheory.tube_belt hy)
  lifts := hg.lifts.mono PatchTheory.tube_belt
  hol _ hy := hg.hol _ (PatchTheory.tube_belt hy)
  symm _ hy := (hg.metric _ (PatchTheory.tube_belt hy)).isSymm
  rev _ hy := hg.rev _ (PatchTheory.tube_belt hy)

lemma KY1_zero {h p} : KY1 h p (0 : KFieldV) where
  bound _ _ := .zero
  der _ _ _ _ _ := by
    change Price _ (difZ (fun _ => (0 : KV 4)) _ _)
    rw [(HasDifZ.const _).difZ]; exact .zero

/-! ## Dipoles -/

private lemma dipole_price {w q δ f} (h : Dipole q δ f) (hf : Flash w f)
    {x d} (hd : Depth x d) :
    Price (q + min (0.39 * hVal) (0.996 * hVal - d)) (pot f x) := by
  have g := hf.gain h.price
  rcases hd.2.2 with low|rfl
  · have e := g.far (fun _ hn => by rw [sub_zero]; exact h.ball hn)
      (show Low d (x - 0) by rwa [sub_zero])
    rw [sub_zero] at e
    zprice [e, price_kernel x, h.cancellation]
  · exact (g.value x).mono (by zprice [])

private lemma dipole_response {w q δ f} (h : Dipole q δ f) (hf : Flash w f)
    {m} (hm : Patch w (pullG m))
    (solver : Input w (q + 0.1 * hVal) δ (pot (spark f)) →
      Error (q + 0.1 * hVal) m (pot (spark f))) :
    Response q f (pullG m) := by
  have drop (x) := hf.drop h.price 0 (fun _ hn => by rw [sub_zero]; exact h.ball hn)
    (by zprice []) (fun _ hn => h.ball hn) x
  have pv (x d) (hd : Depth x d) :
      Price (q + min (0.39 * hVal) (0.996 * hVal - d)) (pot (spark f) x) := by
    zprice [dual_price (dipole_price h hf hd), drop x]
  have err : Error (q + 0.1 * hVal) m (pot (spark f)) := by
    apply solver
    apply hf.feed h.chart _ (h.price.mono (by zprice []))
    · intro x hx d hd
      exact (pv _ _ hd).mono (by zprice [depth_nonneg hx hd, hd.2.1])
    · intro y _ hy
      rw [show δ y = 0 from not_ne_iff.mp (mt (@h.support y) hy)]
      exact .zero
  have bound (x) (hx : x ∈ thin) (d) (hd : Depth x d) {a b}
      (ha : a ≤ q + 0.1 * hVal) (hb : b ≤ a)
      (k : Mer.One a b (pot (spark f)) x) : Mer.One a b (pullG m) x :=
    merge_one err hx hd ⟨_, hm.hol _ hx⟩ ⟨_, hf.charged.patch_pot.hol _ hx⟩ k hb ha
  constructor
  · intro x hx
    obtain ⟨d, h0, hd⟩ := PatchTheory.depth hx
    have s := shear_price hd.1 (pv x d hd)
    refine cost (((err.near x hx d hd).bound.sub (s.mono (by zprice [h0]))).add
      ((drop x).mono (by zprice []))) ?_
    rw [Pi.sub_apply, unshear, sub_sub_eq_add_sub, add_sub_right_comm]
    abel
  · intro x hx d hd
    apply bound x hx d hd (by zprice []) (by zprice [depth_nonneg hx hd])
    exact (hf.charged.two hx hd
      (fun y _ hy => (pv y d hy).mono (by zprice [hd.2.1]))
      (fun _ => (hf.charged_price h.price).mono (by zprice []))).toOne
  · intro x hx d hd hk
    apply bound x hx d hd le_rfl le_rfl
    have e := hf.charged.two (p := q + 0.39 * hVal) hx hd
      (fun y _ hy => (pv y d hy).mono (by zprice [hk]))
      (fun hc => (show False by zprice [hc, hk]).elim)
    exact ⟨e.bound.mono (by zprice []), fun i => (e.der i).mono (by zprice [hk])⟩

lemma dipole [LightTheory] {w Λ S S' H q f}
    (l : Light w hZ Atlas.spin Λ S H) (l' : Light w hZ Atlas.spin Λ S' H)
    (hq : 2 * hVal ≤ q) (h : Dipole q (S' - S) f)
    (hc : Close (kcr hZ Atlas.spin Λ S H - refG) H) :
    Response q f (pullG (kcr hZ Atlas.spin Λ S' H - kcr hZ Atlas.spin Λ S H)) := by
  have hw : 0 ≤ w := by zprice [l.width]
  have hf : Flash w f := {
    toPatch := patch_congr (by
      rw [pullS_sub]
      exact patch_sub (PatchTheory.patchS hw l'.sourceS)
        (PatchTheory.patchS hw l.sourceS)) hw h.chart
    width := hw
    support := h.ball
  }
  apply dipole_response h hf
  · rw [pullG_sub]
    exact patch_sub
      (PatchTheory.patchG hw (sol_local (LightTheory.sol l')))
      (PatchTheory.patchG hw (sol_local (LightTheory.sol l)))
  · intro i
    exact Theory.approx (by zprice [hq]) l l' hc i
      (by rw [sub_self]; exact .zero)
      (by rw [sub_self]; exact KY1_zero)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.Forge
