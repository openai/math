module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.FIOContract
public import OAI.MathematicalPhysics.VacuumCollapse.BeamRFTransferDeliveryAPI
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferGlue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Atlas operator calculus: proofs

Provides `Beam.FIO.API`,
given `QTAPI` and `DeliveryAPI`.

* Bookkeeping modulo smoothing errors
* Algebra: composition using the atlas groupoid
* Symbols along a route; commutators
* Extracting amplitudes to prove closure properties
* Bandwidth properties
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false

noncomputable section

section
open SmoothBranching
open scoped Extensions.Matrix

open SmoothBranching.Micro SmoothBranching.Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

namespace FIO.Internal

open Set Pack
open scoped ContDiff

variable {Y : Mfd 3} [Pack Y] {r : Rad} {b : Budget} {m n o : ℝ}
variable {I J K L : Type}
variable {A B : Hy (FOp 3 I J)} {C : Hy (FOp 3 J K)}
variable {s t : Hy (Set (PS 3))}

/-!
## Bookkeeping for calculus modulo smoothing

Besides ordinary algebra on total operators, we use a relation `Same`
modulo smoothing operators, to accommodate both

* identities that hold only on Sobolev classes,
* terms with empty microsupport.

First applications: moving the amplitude across delivery; inserting an
extra cutoff.
-/

section

/-- Equality modulo smoothing operators. -/
def Same (b : Budget) (A B : Hy (FOp 3 I J)) : Prop :=
  ∀ w, OrdOp b w (A - B)

namespace Same

theorem fits (e : ∀ w, Ev (∀ x, Fits (vsob w) x → A x = B x)) :
    Same b A B :=
  fun _ => .diff_fits e

theorem refl : Same b A A := fits fun _ => .of_forall fun _ _ => rfl

theorem symm (h : Same b A B) : Same b B A := fun _ => (h _).sub_symm

theorem trans {D : Hy (FOp 3 I J)} (h : Same b A B) (g : Same b B D) :
    Same b A D := fun _ => (h _).sub_trans (g _)

theorem sub {D E : Hy (FOp 3 I J)} (h : Same b A B) (g : Same b D E) :
    Same b (A - D) (B - E) := by
  intro w
  simpa only [sub_sub_sub_comm] using (h w).sub (g w)

theorem left (h : Same b A B) (hc : OrdOp b m C) :
    Same b (C ∘ₗ A) (C ∘ₗ B) := by
  intro w
  simpa only [LinearMap.comp_sub, add_sub_cancel] using hc.comp (h (w - m))

theorem right {D : Hy (FOp 3 K I)} (h : Same b A B) (hd : OrdOp b m D) :
    Same b (A ∘ₗ D) (B ∘ₗ D) := by
  intro w
  simpa only [LinearMap.sub_comp, sub_add_cancel] using (h (w - m)).comp hd

theorem left_zero (h : Same b A 0) (hc : OrdOp b m C) : Same b (C ∘ₗ A) 0 := by
  simpa only [LinearMap.comp_zero] using h.left hc

theorem smoothing (h : Same b A 0) (w : ℝ) : OrdOp b w A := by
  simpa only [sub_zero] using h w

variable [Fintype I] [Fintype J]

theorem fio (h : Same b A B) (g : FIO Y r b m B) : FIO Y r b m A :=
  g.of_sub (.of_smoothing h)

theorem zone (h : Same b A B) (g : PZone b m s B) : PZone b m s A :=
  g.of_sub (.of_smoothing h)

theorem std (h : Same b A B) (g : StdOp b m B) : StdOp b m A :=
  (h.zone g.pzone).std

end Same

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]

theorem empty [QTAPI] (h : PZone b m s A)
    (he : Ev (∀ z, z ∈ s → False)) : Same b A 0 := by
  intro w
  simp only [sub_zero]
  exact h.smoothing (fun z _ => ev_not.mp (he.mono fun he => he z)) w

theorem mord [QTAPI] [DeliveryAPI] (h : FIO Y r b m (@A)) : OrdOp b m A := by
  induction h with
  | of_std h => exact h.ord
  | send i j h => exact ((deliver_ord i j).comp h.ord).cong_order (zero_add m)
  | add _ _ i₁ i₂ => exact i₁.add i₂

/-! ### Sliding across delivery

`carry i j` is conjugation by delivery j→i. Sliding an operator past a
delivery in one direction or the other is the basic move here. This
will combine with Egorov (`PZone.delivered` and `Leading.delivered`).

In some places we force explicit proofs for associativity etc. via
`-implicitDefEqProofs`, since checking these by reduction with concrete
operators can be expensive.
-/

abbrev carry (i j : Disk Y) (A : FOp 3 I J) :=
  deliver i j ∘ₗ A ∘ₗ deliver j i

abbrev spanSet (r : Rad) (i j : Disk Y) : Set (PS 3) :=
  {z | Overlap i j r z.1}

section
variable [DeliveryAPI]

theorem cancel (i j : Disk Y) :
    Same b (deliver (I := I) i j ∘ₗ deliver j i) .id :=
  .fits fun _ => .of_forall fun _ hx => deliver_inv i j hx

theorem slide (i j : Disk Y) (h : OrdOp b m A) :
    Same b (A ∘ₗ deliver i j) (deliver i j ∘ₗ carry j i A) :=
  ((cancel i j).right (h.comp (deliver_ord i j))).symm

theorem slide' (i j : Disk Y) (h : OrdOp b m A) :
    Same b (deliver i j ∘ₗ A) (carry i j A ∘ₗ deliver i j) := by
  simpa -implicitDefEqProofs only [carry, LinearMap.comp_assoc, LinearMap.comp_id]
    using ((cancel j i).left ((deliver_ord i j).comp h)).symm

theorem carry_span (i j : Disk Y) (h : PZone b m (spanSet r j i) A) :
    PZone b m (spanSet r i j) (carry i j A) :=
  (h.delivered i j).mono_set (.of_forall fun [UIdx] {z} hz => by
    have h : Overlap j i r (move i j z.1) := hz
    simpa only [spanSet, mem_ofPred_eq, move_inv] using h.rev)

theorem send_out [QTAPI] (i j : Disk Y) (h : PZone b m (spanSet r i j) A) :
    FIO Y r b m (A ∘ₗ deliver i j) :=
  (slide i j h.ord).fio (.send _ _ (carry_span j i h))

end

/-! ### Masks -/

variable {p : PM Y} {u : ℝ}

theorem mask (hp : PMask u p) (i : Disk Y) :
    PZone b 0 (Prod.fst ⁻¹' orbit i u) (byField (I := I) (p i)) :=
  (zone_byField (hp.cd i) (hp.per i)).mono_set
    (.of_forall fun hz => hp.supp i hz)

theorem mask_ord [QTAPI] (hp : PMask u p) (i : Disk Y) :
    OrdOp b 0 (byField (I := I) (p i)) :=
  (mask hp i).ord

/-- If a field is one on an open set, its multiplication operator
equals identity microlocally there. -/
theorem outside {f : V 3 → ℝ} (hc : ContDiff ℝ ∞ f) (hp : TPer f)
    {U : Set (V 3)} (hu : IsOpen U) (he : EqOn f 1 U) :
    PZone b 0 (Prod.fst ⁻¹' Uᶜ) (byField (I := I) f - .id) := by
  classical
  have h : TPer (f - 1) := fun x k => congrArg (· - 1) (hp x k)
  have e : byField (I := I) f - .id = byField (f - 1) := by
    have hid : LinearMap.id = vmulOp (1 : V 3 → Matrix I I ℂ) :=
      (qt_one 0).symm.trans (qt_position 0 1)
    rw [byField_eq, byField_eq, hid, ← map_sub]
    congr 1
    funext x
    simp only [Pi.sub_apply, Pi.one_apply, Complex.ofReal_sub, Complex.ofReal_one,
      sub_smul, one_smul]
  simp only [e]
  refine (zone_byField (hc.sub contDiff_const) h).mono_set (.of_forall ?_)
  intro _ z hz hx
  exact (notMem_tsupport_iff_eventuallyEq.mpr
    (Filter.eventually_of_mem (hu.mem_nhds hx) fun _ hy => sub_eq_zero.mpr (he hy))) hz

variable [QTAPI]

theorem left_id {L : Hy (FOp 3 J J)}
    (h : PZone b m s A) (g : PZone b n t (L - .id))
    (he : Ev (∀ z, z ∈ s → z ∉ t)) :
    Same b (L ∘ₗ A) A := by
  intro w
  simpa only [LinearMap.sub_comp, LinearMap.id_comp] using
    (empty (g.comp h) (he.mono fun he z hz => he z hz.2 hz.1)).smoothing w

theorem right_id {R : Hy (FOp 3 I I)}
    (h : PZone b m s A) (g : PZone b n t (R - .id))
    (he : Ev (∀ z, z ∈ s → z ∉ t)) :
    Same b (A ∘ₗ R) A := by
  intro w
  simpa only [LinearMap.comp_sub, LinearMap.comp_id] using
    (empty (h.comp g) (he.mono fun he z hz => he z hz.1 hz.2)).smoothing w

end

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-!
## Algebra of atlas operators

To compose, move the amplitudes to input side and multiply there.
The resulting microsupport forces the intermediate mailboxes to
match, and is restricted to a triple overlap where the underlying
transitions compose predictably. So insert an extra scalar mask there,
allowing us to use the composition law.
-/

section

/-! ### The triple overlap -/

/-- Points in k with both i and j coordinates. -/
abbrev triple (v : ℝ) (i j k : Disk Y) : Set (V 3) :=
  {x | Overlap k i v x ∧ Overlap k j v x}

theorem triple_mask (r : Rad) (i j k : Disk Y) :
    ∃ f : V 3 → ℝ, ContDiff ℝ ∞ f ∧ TPer f ∧ EqOn f 1 (triple r i j k) ∧
      Function.support f ⊆ triple 1 i j k := by
  let p := pad Y r 1
  obtain ⟨hp, he⟩ : PMask 1 p ∧ _ := pad_spec Y r.lt_one le_rfl
  refine ⟨fun x => p k x * (p i (move k i x) * p j (move k j x)), ?_, ?_, ?_, ?_⟩
  · exact (hp.cd k).mul (((hp.cd i).comp (move_cd k i)).mul ((hp.cd j).comp (move_cd k j)))
  · intro x l
    simp only [move_grid, hp.per _ _ l]
  · rintro x ⟨hi, hj⟩
    dsimp only [p]
    rw [he _ hi.1, he _ hi.2, he _ hj.2]
    simp only [Pi.one_apply, mul_one]
  · intro x hx
    obtain ⟨a, b⟩ := mul_ne_zero_iff.mp hx
    obtain ⟨b, c⟩ := mul_ne_zero_iff.mp b
    exact ⟨⟨hp.mem a, hp.mem b⟩, ⟨hp.mem a, hp.mem c⟩⟩

omit [Fintype I] in
theorem triple_pull (i j k : Disk Y) {f : V 3 → ℝ}
    (hf : Function.support f ⊆ triple 1 i j k)
    (g : V 3 → Arr I) (x : V 3) :
    let a := move j k (move i j x)
    let b := move i k x
    f a • g a = f b • g b := by
  intro a b
  by_cases e : a = b
  · rw [e]
  have h (y) (hy : f y ≠ 0) : move j i (move k j y) = move k i y :=
    let ⟨hi, hj⟩ := hf hy
    hj.comp hi le_rfl
  have ha : f a = 0 := by
    by_contra hn
    apply e
    simpa only [a, move_inv] using congrArg (move i k) (h _ hn).symm
  have hb : f b = 0 := by
    by_contra hn
    apply e
    simpa only [b, move_inv] using
      congrArg (fun z => move j k (move i j z)) (h _ hn).symm
  rw [ha, hb, zero_smul, zero_smul]

variable [DeliveryAPI]

theorem triple_deliver (i j k : Disk Y) {f : V 3 → ℝ}
    (hc : ContDiff ℝ ∞ f) (hp : TPer f)
    (hf : Function.support f ⊆ triple 1 i j k) :
    Same b ((deliver (I := I) i j ∘ₗ deliver j k) ∘ₗ byField f)
      (deliver i k ∘ₗ byField f) := by
  refine .fits fun w => .of_forall fun _ hx => ?_
  refine eq_of_cont (((deliver_maps _ _ w).comp (deliver_maps _ _ w)).comp
      (byField_maps hc hp w)) ((deliver_maps _ _ w).comp (byField_maps hc hp w)) hx ?_
  intro g gc gp
  have cc : Continuous (fun y => f y • g y) := hc.continuous.smul gc
  have pp : TPer (fun y => f y • g y) :=
    fun x n => by simp only [hp x n, gp x n]
  have pp' : TPer ((fun y => f y • g y) ∘ move j k) := by
    intro x n
    simp only [Function.comp_apply, move_grid]
    exact pp _ n
  simp only [LinearMap.comp_apply]
  rw [byField_vanalyze hc.continuous gc, deliver_vanalyze _ _ cc pp, deliver_vanalyze _ _ cc pp,
    deliver_vanalyze _ _ (cc.comp (move_cd j k).continuous) pp']
  exact congrArg vanalyze (funext fun x => triple_pull i j k hf g x)

variable [QTAPI]

omit [Fintype I] [Fintype J] [Fintype K] [DeliveryAPI] [QTAPI] in
theorem insert {D : Hy (FOp 3 J K)} {M : Hy (FOp 3 J J)}
    (h : Same b (C ∘ₗ M) (D ∘ₗ M)) (e : Same b (M ∘ₗ A) A)
    (ha : OrdOp b m A) (hc : OrdOp b n C) (hd : OrdOp b o D) :
    Same b (C ∘ₗ A) (D ∘ₗ A) :=
  (e.symm.left hc).trans ((h.right ha).trans (e.left hd))

theorem two_hops (i j k : Disk Y)
    (ha : PZone b m (Prod.fst ⁻¹' triple r i j k) A) :
    FIO Y r b m ((deliver i j ∘ₗ deliver j k) ∘ₗ A) := by
  obtain ⟨f, hc, hp, he, hs⟩ := triple_mask r i j k
  have hu : IsOpen (triple r i j k) := (overlap_open ..).inter (overlap_open ..)
  have e := left_id ha (outside hc hp hu he) (.of_forall fun _ hz hn => hn hz)
  refine (insert (triple_deliver i j k hc hp hs) e ha.ord
    ((deliver_ord i j).comp (deliver_ord j k)) (deliver_ord i k)).fio ?_
  exact .send i k (ha.mono_set (.of_forall fun hz => hz.1))

/-! ### Composition -/

omit [Fintype I] [QTAPI] in
theorem pass (k l : Disk Y) (hc : OrdOp b n C) (ha : OrdOp b m A) :
    Same b (C ∘ₗ deliver k l ∘ₗ A) (deliver k l ∘ₗ carry l k C ∘ₗ A) := by
  simpa -implicitDefEqProofs only [LinearMap.comp_assoc] using (slide k l hc).right ha

omit [Fintype I] [QTAPI] in
theorem pass_two (i j k l : Disk Y) (hc : OrdOp b n C) (ha : OrdOp b m A) :
    Same b ((deliver i j ∘ₗ C) ∘ₗ deliver k l ∘ₗ A)
      ((deliver i j ∘ₗ deliver k l) ∘ₗ (carry l k C ∘ₗ A)) := by
  simpa -implicitDefEqProofs only [LinearMap.comp_assoc] using
    (pass k l hc ha).left (deliver_ord i j)

theorem comp_two (i j k l : Disk Y)
    (hc : PZone b n (spanSet r j i) C)
    (ha : PZone b m (spanSet r l k) A) :
    FIO Y r b (n + m) ((deliver i j ∘ₗ C) ∘ₗ deliver k l ∘ₗ A) := by
  refine (pass_two i j k l hc.ord ha.ord).fio ?_
  have h := (hc.delivered l k).comp ha
  by_cases e : j = k
  · subst k
    refine two_hops i j l (h.mono_set (.of_forall fun hz => ?_))
    exact ⟨Overlap.trans hz.2 hz.1 r.lt_one.le, hz.2⟩
  · have hz := empty h (.of_forall fun _ hz =>
      e (orbit_unique_of_le r.lt_one.le r.lt_one.le hz.1.1 hz.2.2))
    exact (hz.left_zero ((deliver_ord i j).comp (deliver_ord k l))).fio .zero

theorem compose (hc : FIO Y r b n (@C)) (ha : FIO Y r b m (@A)) :
    FIO Y r b (n + m) (C ∘ₗ A) := by
  induction hc with
  | add _ _ i₁ i₂ =>
    simp only [LinearMap.add_comp]
    exact i₁.add i₂
  | of_std hc =>
    induction ha with
    | of_std ha => exact .of_std (hc.comp ha)
    | send k l ha =>
      exact (pass k l hc.ord ha.ord).fio (.send k l
        (((hc.pzone.delivered l k).comp ha).mono_set (.of_forall fun hz => hz.2)))
    | add _ _ i₁ i₂ =>
      simp only [LinearMap.comp_add]
      exact i₁.add i₂
  | send i j hc =>
    induction ha with
    | of_std ha =>
      simp -implicitDefEqProofs only [LinearMap.comp_assoc]
      exact .send i j ((hc.comp ha.pzone).mono_set (.of_forall fun hz => hz.1))
    | send k l ha => exact comp_two i j k l hc ha
    | add _ _ i₁ i₂ =>
      simp only [LinearMap.comp_add]
      exact i₁.add i₂

/-! ### Adjoint -/

theorem adjoint (ha : FIO Y r b m (@A)) :
    FIO Y r b m (Micro.adj A) := by
  induction ha with
  | of_std h => exact .of_std h.adj
  | add _ _ i₁ i₂ =>
    simp only [adj_add]
    exact i₁.add i₂
  | send i j h =>
    have hd := zone_byField (I := J) (b := b) (moveDet_cd j i) (moveDet_per j i)
    refine (send_out j i (((h.adj.comp hd).cong_order (add_zero _)).mono_set
      (.of_forall fun hz => hz.1))).congr_fits fun w => ?_
    obtain ⟨_, _, he⟩ := h.ord (-w)
    filter_upwards [he] with _ hh
    intro x hx
    symm
    rw [(deliver_maps i j (-w)).adj_comp ⟨_, hh⟩
      (by simpa only [vsob_neg, inv_inv] using hx), adj_deliver i j hx]
    rfl

/-! ### Localization -/

variable {D : Hy (FOp 3 L I)}

omit [Fintype I] [Fintype L] [QTAPI] in
theorem sandwich_pass (k l : Disk Y)
    (ha : OrdOp b m A) (hc : OrdOp b n C) (hd : OrdOp b o D) :
    Same b (C ∘ₗ (deliver k l ∘ₗ A) ∘ₗ D) (deliver k l ∘ₗ carry l k C ∘ₗ A ∘ₗ D) := by
  simp -implicitDefEqProofs only [LinearMap.comp_assoc]
  exact pass k l hc (ha.comp hd)

theorem sandwich_empty (k l : Disk Y) (ha : PZone b m (spanSet r l k) A)
    (hc : PZone b n s C) (hd : PZone b o t D)
    (he : Ev (∀ z, Overlap l k r z.1 → z ∈ t → jumpP l k z ∉ s)) :
    Same b (C ∘ₗ (deliver k l ∘ₗ A) ∘ₗ D) 0 := by
  have h := empty ((hc.delivered l k).comp (ha.comp hd))
    (he.mono fun he z hz => he z hz.2.1 hz.2.2 hz.1)
  exact (sandwich_pass k l ha.ord hc.ord hd.ord).trans (h.left_zero (deliver_ord k l))

theorem cut_zone (ha : FIO Y r b m (@A))
    (hc : PZone b n s C) (hd : PZone b o t D)
    (he : ∀ k l : Disk Y, k ≠ l →
      Ev (∀ z, Overlap l k r z.1 → z ∈ t → jumpP l k z ∉ s)) :
    PZone b (n + m + o) (s ∩ t) (C ∘ₗ A ∘ₗ D) := by
  rw [add_assoc]
  induction ha with
  | of_std h =>
    exact (hc.comp (h.pzone.comp hd)).mono_set (.of_forall fun hz => ⟨hz.1, hz.2.2⟩)
  | send k l h =>
    by_cases e : k = l
    · subst l
      simp -implicitDefEqProofs only [deliver_self, LinearMap.id_comp]
      exact (hc.comp (h.comp hd)).mono_set (.of_forall fun hz => ⟨hz.1, hz.2.2⟩)
    · exact (sandwich_empty k l h hc hd (he k l e)).zone .zero
  | add _ _ i₁ i₂ =>
    simp only [LinearMap.add_comp, LinearMap.comp_add]
    exact i₁.add i₂

end

/-!
## Principal symbols along a route; commutators

For a fixed delivery route j to i we track the symbol of the **output**
amplitude. Composing on either side with standard operators gives the
expected formula (with pullback from the input side).

Applications:
* commutation with atlas-intrinsic scalar principal symbols;
* the glue/transfer operators, and commuting through them when the
  principal symbol is bundle intrinsic.
-/

section

variable {a a' : Hy (MSym 3 I J)} {c : Hy (MSym 3 J K)}
variable {i j : Disk Y}

/-- Symbol along fixed route j to i, with output zone `s`. -/
def Route (i j : Disk Y) (b : Budget) (m : ℝ) (s : Hy (Set (PS 3)))
    (A : Hy (FOp 3 I J)) (a : Hy (MSym 3 I J)) : Prop :=
  ∃ B : Hy (FOp 3 I J), Same b A (B ∘ₗ deliver i j) ∧ PZone b m s B ∧ Leading b m B a

namespace Route

theorem sub (ha : Route i j b m s A a) (hb : Route i j b m s B a') :
    Route i j b m s (A - B) (a - a') := by
  obtain ⟨_, e, h, g⟩ := ha
  obtain ⟨_, e', h', g'⟩ := hb
  exact ⟨_, by simpa only [LinearMap.sub_comp] using e.sub e', h.sub h', g.sub g'⟩

theorem order (ha : Route i j b m s A a) (e : m = n) : Route i j b n s A a := e ▸ ha

theorem mono_set (ha : Route i j b m s A a) (hst : Ev (s ⊆ t)) : Route i j b m t A a :=
  let ⟨_, e, h, g⟩ := ha
  ⟨_, e, h.mono_set hst, g⟩

theorem congr_sym (ha : Route i j b m s A a) (he : Ev (a = a')) : Route i j b m s A a' :=
  let ⟨_, e, h, g⟩ := ha
  ⟨_, e, h, g.congr_sym he⟩

variable [QTAPI]

theorem left_zone (ha : Route i j b m s A a)
    (hc : Leading b n C c) (hz : PZone b n t C) :
    Route i j b (n + m) (t ∩ s) (C ∘ₗ A) (fun z => c z * a z) := by
  obtain ⟨_, e, h, g⟩ := ha
  refine ⟨_, ?_, hz.comp h, hc.comp g⟩
  simp -implicitDefEqProofs only [LinearMap.comp_assoc]
  exact e.left hz.ord

theorem left (ha : Route i j b m s A a) (hc : Leading b n C c) :
    Route i j b (n + m) s (C ∘ₗ A) (fun z => c z * a z) :=
  (ha.left_zone hc hc.std.pzone).mono_set (.of_forall fun hz => hz.2)

variable [DeliveryAPI]

theorem enter (i j : Disk Y) (ha : Leading b m A a) (hz : PZone b m s A) :
    Route i j b m (jumpP i j ⁻¹' s) (deliver i j ∘ₗ A) (a ∘ jumpP i j) :=
  ⟨_, slide' i j hz.ord, hz.delivered i j, ha.delivered i j⟩

theorem right (hc : Route i j b n s C c) (ha : Leading b m A a) :
    Route i j b (n + m) s (C ∘ₗ A) (fun z => c z * a (jumpP i j z)) := by
  obtain ⟨_, e, h, g⟩ := hc
  obtain ⟨_, e', h', g'⟩ := (enter i j ha ha.std.pzone).left_zone g h
  refine ⟨_, ?_, h'.mono_set (.of_forall fun hz => hz.1), g'⟩
  have u := e.right ha.std.ord
  simp -implicitDefEqProofs only [LinearMap.comp_assoc] at u
  exact u.trans e'

theorem fio (ha : Route i j b m (spanSet r i j) A a) : FIO Y r b m A :=
  let ⟨_, e, h, _⟩ := ha
  e.fio (send_out i j h)

theorem lower (ha : Route i j b m (spanSet r i j) A a)
    (hz : ∀ z : Hy (PS 3), 1 ≺[b] brk z.2 → Ev (a z = 0)) :
    FIO Y r b (m - 1) A :=
  let ⟨_, e, h, g⟩ := ha
  e.fio (send_out i j (h.of_std (g.cancel_zero hz)))

end Route

variable [QTAPI] [DeliveryAPI]

/-! ### Scalar commutation -/

theorem route_send (i j : Disk Y) (ha : PZone b m (spanSet r j i) A) :
    ∃ a : Hy (MSym 3 I J),
      Route i j b m (spanSet r i j) (deliver i j ∘ₗ A) a ∧
      Ev (tsupport a ⊆ spanSet r i j) := by
  have h := carry_span i j ha
  obtain ⟨a, g, hs, he⟩ := h (m - 1 - 1)
  exact ⟨a, ⟨_, slide' i j ha.ord, h,
    g, (h.std.sub (.qt_left g)).of_ord he (sub_one_lt _)⟩, hs⟩

theorem scalar [DecidableEq I] [DecidableEq J]
    {R : Hy (FOp 3 I I)} {L : Hy (FOp 3 J J)} {q : Hy (PS 3 → ℂ)}
    (h : FIO Y r b m (@A))
    (hR : Leading b n R (fun z => q z • 1))
    (hL : Leading b n L (fun z => q z • 1))
    (hq : SharedHigh Y r b q) :
    FIO Y r b (m + n - 1) ((A ∘ₗ R) - (L ∘ₗ A)) := by
  induction h with
  | of_std h => exact .of_std (h.comm_scalar hR hL)
  | add _ _ i₁ i₂ =>
    simpa only [LinearMap.add_comp, LinearMap.comp_add, add_sub_add_comm] using i₁.add i₂
  | send i j h =>
    obtain ⟨a, ha, hs⟩ := route_send i j h
    refine ((ha.right hR).sub ((ha.left hL).order (add_comm ..))).lower fun z hz => ?_
    by_cases ho : Ev (Overlap i j r z.1)
    · filter_upwards [hq i j z hz ho] with _ he
      simp only [Pi.sub_apply, he, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, sub_self]
    · filter_upwards [hs, ev_not.mpr ho] with _ hs ho
      have e : a z = 0 := image_eq_zero_of_notMem_tsupport (fun hx => ho (hs hx))
      simp only [Pi.sub_apply, e, Matrix.zero_mul, Matrix.mul_zero, sub_self]

/-! ### Masked delivery and bundle glue -/

variable {p q : PM Y}

theorem masked (hp : PMask r p) (i j : Disk Y) : FIO Y r b 0 (via (I := I) p i j) := by
  classical
  have h (k) := leading_byField (I := I) (b := b) (hp.cd k) (hp.per k)
  exact (((Route.enter i j (h j) (mask hp j)).left_zone (h i) (mask hp i)).order
    (add_zero _)).fio

abbrev factor (p q : PM Y) (i j : Disk Y) (x : V 3) : ℂ :=
  (p i x : ℂ) * (q j (move i j x) : ℂ)

theorem strip (F : PBun Y I) (hp : PMask r p) (hq : PMask r q) (i j : Disk Y) :
    Route i j b 0 (spanSet r i j) (F.strip p q i j)
      (fun z => factor p q i j z.1 • F.cmat i j z.1) := by
  classical
  have h := Route.enter i j (leading_byField (I := I) (b := b) (hq.cd j) (hq.per j)) (mask hq j)
  have h := h.left (leading_vmul (F.cmat_cd i j) (F.cmat_per i j))
  have h := h.left_zone (leading_byField (hp.cd i) (hp.per i)) (mask hp i)
  refine (h.order (by simp)).congr_sym (.of_forall ?_)
  intro
  funext z
  rw [Matrix.smul_mul, Matrix.one_mul, Function.comp_apply, Matrix.mul_smul,
    Matrix.mul_one, smul_smul]
  rfl

theorem bundle (F : PBun Y I) (hp : PMask r p) (hq : PMask r q) :
    FIO Y r b 0 (F.glue p q) := by
  simp only [PBun.glue_sum]
  exact .sum fun i _ => .sum fun j _ => (strip F hp hq i j).fio

theorem bundle_comm {F : PBun Y I} {G : PBun Y J}
    (h : Leading b m A a) (ha : SyncedHigh r b F G a)
    (hp : PMask r p) (hq : PMask r q) :
    FIO Y r b (m - 1) ((A ∘ₗ F.glue p q) - (G.glue p q ∘ₗ A)) := by
  suffices FIO Y r b (m - 1) (∑ i, ∑ j, ((A ∘ₗ F.strip p q i j) - (G.strip p q i j ∘ₗ A))) by
    refine this.congr (.of_forall ?_)
    intro
    refine LinearMap.ext fun x => ?_
    simp only [PBun.glue_sum, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      map_sum, Finset.sum_sub_distrib]
  refine .sum fun i _ => .sum fun j _ => ?_
  have hl := ((strip F hp hq i j).left h).order (add_zero m)
  have hr := ((strip G hp hq i j).right h).order (zero_add m)
  refine (hl.sub hr).lower fun z hz => ?_
  simp only [Pi.sub_apply, Matrix.mul_smul, Matrix.smul_mul]
  by_cases ho : Ev (Overlap i j r z.1)
  · filter_upwards [ha i j z hz ho] with _ he
    rw [he, sub_self]
  · filter_upwards [ev_not.mpr ho] with _ ho
    have e : factor p q i j z.1 = 0 := by
      by_contra hn
      obtain ⟨hu, hv⟩ := mul_ne_zero_iff.mp hn
      exact ho ⟨hp.mem (Complex.ofReal_ne_zero.mp hu), hq.mem (Complex.ofReal_ne_zero.mp hv)⟩
    rw [e, zero_smul, zero_smul, sub_self]

end

/-!
## Extracting amplitudes

`branch` and `trunk` give a fixed linear decomposition of any atlas
operator into finitely many single sends and a standard part. This lets
us reduce asymptotic closure to its standard counterpart.

Extraction works because the mailboxes are disjoint on the torus.
A cut against i on the left and j ≠ i on the right sees only the j→i
send (modulo smoothing operators). When the cutting masks are 1 on
the working disks, this send can be recovered faithfully.
-/

section

omit [Fintype I] [Fintype J] in
theorem Same.sum {α : Type} [Fintype α] {f g : Hy (α → FOp 3 I J)}
    (h : ∀ i, Same b (f i) (g i)) : Same b (∑ i, f i) (∑ i, g i) := by
  intro w
  simp only [← Finset.sum_sub_distrib]
  exact .sum fun i _ => h i w

variable [QTAPI] [DeliveryAPI] {p : PM Y}

/-! ### Preserving operator order -/

theorem via_ord (hp : PMask 1 p) (i j : Disk Y) :
    OrdOp b 0 (via (I := I) p i j) :=
  ((mask_ord hp i).comp ((deliver_ord i j).comp (mask_ord hp j))).cong_order (by simp)

theorem branch_ord (ha : OrdOp b m A) (hp : PMask 1 p) (i j : Disk Y) :
    OrdOp b m (branch p i j A) := by
  by_cases e : i = j
  · simp only [branch_apply, ite_eq_left e]
    exact .zero
  simp only [branch_apply, ite_eq_right e]
  exact ((deliver_ord j i).comp ((mask_ord hp i).comp (ha.comp
    (mask_ord hp j)))).cong_order (by simp)

theorem trunk_ord (ha : OrdOp b m A) (hp : PMask 1 p) :
    OrdOp b m (trunk p A) := by
  simp only [trunk_apply]
  exact ha.sub (.sum fun i _ => .sum fun j _ =>
    ((via_ord hp i j).comp (branch_ord ha hp i j)).cong_order (zero_add _))

/-! ### The branch operator -/

theorem branch_std (ha : StdOp b m A) (hp : PMask 1 p) (i j : Disk Y) :
    Same b (branch p i j A) 0 := by
  by_cases e : i = j
  · simp only [branch_apply, ite_eq_left e]
    exact .refl
  simp only [branch_apply, ite_eq_right e]
  have h := empty ((mask hp i).comp (ha.pzone.comp (mask hp j)))
    (.of_forall fun _ hz => e (orbit_unique hz.1 hz.2.2))
  exact h.left_zero (deliver_ord j i)

variable {i j k l : Disk Y}

theorem branch_miss (ha : PZone b m (spanSet r l k) A) (hp : PMask 1 p)
    (hne : ¬(i = k ∧ j = l)) :
    Same b (branch p i j (deliver k l ∘ₗ A)) 0 := by
  by_cases e : i = j
  · simp only [branch_apply, ite_eq_left e]
    exact .refl
  simp only [branch_apply, ite_eq_right e]
  refine (sandwich_empty k l ha (mask hp i) (mask hp j)
    (.of_forall fun z hz hj hi => ?_)).left_zero (deliver_ord j i)
  have ho := hz.mono r.lt_one.le
  exact hne ⟨orbit_unique hi ho.2, orbit_unique hj ho.1⟩

omit [QTAPI] [DeliveryAPI] in
theorem branch_hit (p : PM Y) (hne : i ≠ j) (A : FOp 3 I J) :
    branch p i j (deliver i j ∘ₗ A) =
      carry j i (byField (p i)) ∘ₗ A ∘ₗ byField (p j) := by
  simp -implicitDefEqProofs only [branch_apply, ite_eq_right hne, carry, LinearMap.comp_assoc]

theorem extract (ha : FIO Y r b m (@A)) (hp : PMask 1 p) (i j : Disk Y) :
    PZone b m (spanSet r j i) (branch p i j A) := by
  induction ha with
  | of_std ha => exact (branch_std ha hp i j).zone .zero
  | send k l ha =>
    by_cases h : i = k ∧ j = l
    · obtain ⟨rfl, rfl⟩ := h
      by_cases e : i = j
      · simp only [branch_apply, ite_eq_left e]
        exact .zero
      simp only [branch_hit p e]
      exact ((((mask hp i).delivered j i).comp (ha.comp (mask hp j))).cong_order
        (by simp)).mono_set (.of_forall fun hz => hz.2.1)
    · exact (branch_miss ha hp h).zone .zero
  | add _ _ i₁ i₂ =>
    simp only [map_add]
    exact i₁.add i₂

/-! ### Recovery with plateau masks -/

section
variable (hp : PMask 1 p) (he : ∀ i, EqOn (p i) 1 (orbit i r))
include hp he

omit [QTAPI] [DeliveryAPI] in
theorem outside_mask (i : Disk Y) :
    PZone b 0 (Prod.fst ⁻¹' (orbit i r)ᶜ) (byField (I := I) (p i) - .id) :=
  outside (hp.cd i) (hp.per i) (orbit_open i r) (he i)

omit [QTAPI] in
theorem outside_carry (i j : Disk Y) :
    PZone b 0 (jumpP j i ⁻¹' (Prod.fst ⁻¹' (orbit i r)ᶜ))
      (carry j i (byField (I := I) (p i)) - .id) := by
  refine .sub_trans ?_ (.of_smoothing (cancel j i))
  simpa -implicitDefEqProofs only [carry, LinearMap.sub_comp, LinearMap.comp_sub,
    LinearMap.id_comp] using (outside_mask (I := I) (b := b) hp he i).delivered j i

theorem plateau_left (ha : PZone b m (spanSet r j i) A)
    {B : Hy (FOp 3 I J)} (e : Same b B A) :
    Same b (carry j i (byField (p i)) ∘ₗ B) A :=
  (e.left ((mask hp i).delivered j i).ord).trans
    (left_id ha (outside_carry hp he i j) (.of_forall fun _ hz hn => hn hz.2))

theorem recover (ha : PZone b m (spanSet r j i) A) (hne : i ≠ j) :
    Same b (branch p i j (deliver i j ∘ₗ A)) A := by
  simp only [branch_hit p hne]
  exact plateau_left hp he ha (right_id ha (outside_mask hp he j)
    (.of_forall fun _ hz hn => hn hz.1))

theorem via_recovers (ha : PZone b m (spanSet r j i) A) :
    Same b (via p i j ∘ₗ A) (deliver i j ∘ₗ A) := by
  simp -implicitDefEqProofs only [via, LinearMap.comp_assoc]
  exact (pass i j (mask_ord hp i) ((mask_ord hp j).comp ha.ord)).trans
    ((plateau_left hp he ha (left_id ha (outside_mask hp he j)
      (.of_forall fun _ hz hn => hn hz.1))).left (deliver_ord i j))

end

/-! ### The trunk -/

theorem trunk_of_std (ha : StdOp b m A) (hp : PMask 1 p) :
    Same b A (trunk p A) := by
  intro w
  simp only [trunk_apply, sub_sub_cancel]
  exact .sum fun i _ => .sum fun j _ =>
    ((branch_std ha hp i j).left_zero (via_ord hp i j)).smoothing w

section
variable (hp : PMask 1 p) (he : ∀ i, EqOn (p i) 1 (orbit i r))
include hp he

theorem all_sent (ha : PZone b m (spanSet r l k) A) (hne : k ≠ l) :
    Same b (∑ i, ∑ j, via p i j ∘ₗ branch p i j (deliver k l ∘ₗ A))
      (deliver k l ∘ₗ A) := by
  have piece (i j : Disk Y) :
      Same b (via p i j ∘ₗ branch p i j (deliver k l ∘ₗ A))
        (if i = k ∧ j = l then deliver k l ∘ₗ A else 0) := by
    by_cases e : i = k ∧ j = l
    · simp only [ite_eq_left e]
      obtain ⟨rfl, rfl⟩ := e
      exact ((recover hp he ha hne).left (via_ord hp i j)).trans (via_recovers hp he ha)
    · simp only [ite_eq_right e]
      exact (branch_miss ha hp e).left_zero (via_ord hp i j)
  simpa [ite_and] using Same.sum fun i => Same.sum fun j => piece i j

theorem remainder (ha : FIO Y r b m (@A)) : StdOp b m (trunk p A) := by
  induction ha with
  | of_std ha => exact (trunk_of_std ha hp).symm.std ha
  | add _ _ i₁ i₂ =>
    simp only [map_add]
    exact i₁.add i₂
  | send k l ha =>
    by_cases e : k = l
    · subst l
      simp -implicitDefEqProofs only [deliver_self, LinearMap.id_comp]
      exact (trunk_of_std ha.std hp).symm.std ha.std
    · simp only [trunk_apply]
      exact .of_smoothing (all_sent hp he ha e).symm

theorem reconstruct (ht : StdOp b m (trunk p A))
    (hb : ∀ i j, PZone b m (spanSet r j i) (branch p i j A)) :
    FIO Y r b m A := by
  refine FIO.congr ?_ (.of_forall (decompose p A).symm)
  exact (FIO.of_std ht).add (.sum fun i _ => .sum fun j _ =>
    (via_recovers hp he (hb i j)).fio (.send i j (hb i j)))

end

/-! ### Applications -/

theorem asymptotic
    (ha : ∀ w, ∃ B : Hy (FOp 3 I J), FIO Y r b m B ∧ OrdOp b w (A - B)) :
    FIO Y r b m A := by
  obtain ⟨hp, he⟩ := pad_spec Y r.lt_one le_rfl
  refine reconstruct hp he (.of_approx fun w => ?_) (fun i j => .of_approx fun w => ?_)
  · obtain ⟨_, h, e⟩ := ha w
    exact ⟨_, remainder hp he h, by simpa only [map_sub] using trunk_ord e hp⟩
  · obtain ⟨_, h, e⟩ := ha w
    exact ⟨_, extract h hp i j, by simpa only [map_sub] using branch_ord e hp i j⟩

theorem retain_std (ha : FIO Y r b m A) (hn : StdOp b n A) : StdOp b m A := by
  obtain ⟨hp, he⟩ := pad_spec Y r.lt_one le_rfl
  exact (trunk_of_std hn hp).std (remainder hp he ha)

end

/-!
## Bandwidth properties of atlas operators

* On annular inputs, the sharp sup estimate passes directly to delivery.
* For spectral leakage, use disjoint microsupports: narrow frequency
  annuli far enough apart to rule out any route between them.
-/

section

theorem band [QTAPI] [DeliveryAPI]
    {R : Hy ℝ → Hy ℝ → Prop} [GRel R b] {p M : Hy ℝ}
    (ha : FIO Y r b m (@A)) (hp : Ev (1 ≤ p))
    {s : Hy (Set (Λ 3))} (hs : Annular b p s) {u : Hy (FSeq 3 I)}
    (hl : Ev (Supported (Prod.fst ⁻¹' s) u))
    (hu : ∀ x : Hy (V 3), R ‖vsynth u x‖ M)
    (x : Hy (V 3)) :
    R ‖vsynth (A u) x‖ (p ^ m * M) := by
  induction ha with
  | of_std h => exact h.sup_band hp hs hl hu x
  | add _ _ i₁ i₂ =>
    simp only [LinearMap.add_apply, map_add, Pi.add_apply]
    exact GRel.pre (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le _ _)))
      (GRel.add i₁ i₂)
  | send i j h =>
    refine GRel.pre (.of_abs_le ?_) (h.std.sup_band hp hs hl hu (move i j x))
    obtain ⟨_, _, hh⟩ := h.ord 2
    filter_upwards [hh, hl, hs.fiber_finite (I := I) hp] with _ hh hl hf
    have fit := hh.maps.ap ((hl.finSupp hf).fits _)
    rw [LinearMap.comp_apply, vsynth_deliver i j fit, Function.comp_apply]

/-! ### Narrow bands -/

/-- Variant of `symb_freq_bump`, using the bracket in place of frequency. -/
theorem radial {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (t : Hy ℝ) :
    Symb b 1 0 0 (fun z : PS 3 => f (t * brk z.2)) := by
  refine ⟨fun _ => .of_forall (by intros; intro; intros; rfl), fun z _ j _ => ?_⟩
  simp only [Real.rpow_zero]
  by_cases hz : Ev (t * brk (symZoom 1 0 z 0).2 ∈ tsupport f)
  · have hs := AllJetAt.of_compact (b := b) hc (fun _ _ => hf.contDiffAt) hz
    refine AllJetAt.comp_left (f := fun y => t * brk (symZoom 1 0 z y).2) ?_ hs j
    refine (((SymOn.brk le_rfl).allJet z).const_smul .rfl).mono ?_
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn continuous_id.continuousOn
    simp only [symZoom_zero] at hz
    simp only [Real.rpow_one]
    exact Budget.Bound.trans
      (.of_abs_le (hz.mono fun h => (hC _ h).trans (le_abs_self C))) (.const C)
  · refine JetAt.zero.congr ((ev_not.mpr hz).mono fun hz => ?_)
    exact (notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto
      ((continuous_brk.comp (symZoom_cd (k := 0)).continuous.snd).continuousAt.const_mul t)

def window : ContDiffBump (1 : ℝ) := ⟨0.02, 0.04, by norm_num, by norm_num⟩

def weight (u : ℝ) (ξ : V 3) : ℂ :=
  window (u⁻¹ * brk ξ)

def cut (u : ℝ) : FOp 3 I I := diagOp (fun p => weight u (freq p.1))

def narrow (u : ℝ) : Set (PS 3) :=
  {z | |u⁻¹ * brk z.2 - 1| ≤ 0.04}

theorem cut_zone_radial (u : Hy ℝ) :
    PZone b 0 (narrow u) (cut (I := I) u) := by
  classical
  have h : Symb b 1 0 0 (fun z => weight u z.2) :=
    (radial window.contDiff window.hasCompactSupport u⁻¹).map Complex.ofRealCLM
  refine (PZone.qt_left ((h.smul .matrix_one).cong_order (add_zero _))
    (.of_forall ?_)).congr (.of_forall (qt_diag 0 (weight u)))
  intro _ z hz
  have hz' : u⁻¹ * brk z.2 ∈ tsupport (window : ℝ → ℝ) :=
    tsupport_comp_subset_preimage window (((continuous_brk (ι := Fin 3)).comp
      (continuous_snd (X := V 3))).const_mul u⁻¹)
      (tsupport_comp_subset (g := fun x : ℝ => (x : ℂ) • (1 : Matrix I I ℂ)) (by simp)
        (fun z : PS 3 => window (u⁻¹ * brk z.2)) hz)
  rw [window.tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at hz'
  exact hz'

omit [Fintype I] [Fintype J] in
theorem cut_entry (A : FOp 3 I J) (k : Λ 3 × J) (l : Λ 3 × I) :
    mat (cut (brk (freq k.1)) ∘ₗ A ∘ₗ cut (brk (freq l.1))) k l = mat A k l := by
  have h (ξ) : weight (brk ξ) ξ = 1 := by
    rw [weight, inv_mul_cancel₀ (brk_pos ξ).ne',
      window.one_of_mem_closedBall (Metric.mem_closedBall_self window.rIn_pos.le),
      Complex.ofReal_one]
  simp only [cut, mat_diagOp_comp, mat_comp_diagOp, h, one_mul, mul_one]

theorem bounds {u : ℝ} {z : PS 3} (hu : 0 < u) (hz : z ∈ narrow u) :
    u * 0.96 ≤ brk z.2 ∧ brk z.2 ≤ u * 1.04 := by
  change |u⁻¹ * brk z.2 - 1| ≤ 0.04 at hz
  obtain ⟨hl, hr⟩ := abs_le.mp hz
  exact ⟨(le_inv_mul_iff₀ hu).mp (by linarith only [hl]),
    (inv_mul_le_iff₀ hu).mp (by linarith only [hr])⟩

theorem separated {u v : ℝ} {z w : PS 3} (hu : 0 < u) (hv : 0 < v)
    (hzw : brk z.2 ≤ 1.01 * brk w.2) (hwz : brk w.2 ≤ 1.01 * brk z.2)
    (hf : u * 1.2 ≤ v ∨ v * 1.2 ≤ u)
    (hz : z ∈ narrow u) (hw : w ∈ narrow v) : False := by
  rcases hf with h | h
  · linarith only [(bounds hu hz).2, (bounds hv hw).1, h, hwz, hu]
  · linarith only [(bounds hu hz).1, (bounds hv hw).2, h, hzw, hv]

variable [QTAPI] [DeliveryAPI]

theorem exclude (ha : FIO Y r b m A) {u v : Hy ℝ} (hu : Ev (0 < u)) (hv : Ev (0 < v))
    (hf : Ev (u * 1.2 ≤ v ∨ v * 1.2 ≤ u)) :
    Same b (cut u ∘ₗ A ∘ₗ cut v) 0 := by
  refine empty (cut_zone ha (cut_zone_radial u) (cut_zone_radial v) ?_) ?_
  · intro i j _
    filter_upwards [hu, hv, hf] with _ hu hv hf
    intro z ho hz hw
    have g := Overlap.jumpP_brk_le (z := jumpP j i z) ho.rev r.lt_one.le
    rw [jumpP_inv] at g
    exact separated hu hv (ho.jumpP_brk_le r.lt_one.le) g hf hw hz
  · filter_upwards [hu, hv, hf] with _ hu hv hf
    intro z hz
    have h : brk z.2 ≤ 1.01 * brk z.2 := le_mul_of_one_le_left (brk_nonneg _) (by norm_num)
    exact separated hu hv h h hf hz.1 hz.2

theorem far (ha : FIO Y r b m A) {k : Hy (Λ 3 × J)} {l : Hy (Λ 3 × I)}
    (hf : Ev (brk (freq k.1) * 1.2 ≤ brk (freq l.1) ∨ brk (freq l.1) * 1.2 ≤ brk (freq k.1)))
    (a d) :
    ‖mat A k l‖ ≲[b] vsob a k * vsob d l := by
  have h := exclude ha (brk_ev _) (brk_ev _) hf
  have g : vsob a k ≲[b] vsob a k := .rfl
  simpa only [cut_entry, neg_add_cancel_left, vsob_neg, Wt.inv_apply,
    mul_inv_cancel_left₀ (Wt.pos (vsob (I := J) (n := 3) a) _).ne'] using
    g.mul ((h.smoothing (a + d)).mat_le (-a) k l)

end

end FIO.Internal

/-! ## Assembly -/

open FIO.Internal

public theorem fioAPI [Micro.QTAPI] [DeliveryAPI] : FIO.API where
  ord := mord
  comp := compose
  adj := adjoint
  glue := bundle
  of_via := masked
  comm_scalar_leading := scalar
  comm_glue_leading := bundle_comm
  sandwich := cut_zone
  trunk_std h hp he := remainder hp he h
  branch_zone := extract
  of_approx := asymptotic
  to_std := retain_std
  sup_band := band
  mat_far := far

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Assembly] attribute [instance] LightFocusing.Beam.fioAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
