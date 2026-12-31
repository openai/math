module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanShell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The manifold width calculus

Here we prove width compatibility and tangent calculus in our geometries
(sphere and cylinder). Then we prove the analytic continuation results
and division through the boundary. These lemmas underpin arguments which
must preserve analytic estimates on infinitesimal discs up to the boundary.
We assemble `KmanTheory` and `KShellTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

noncomputable section

/-!
## Zoom manifold calculus: geometry and frames

Geometry maps preserve width; scalar-coordinate tightness is propagated through
bounded field expressions. We develop the frame calculus by embedding, with
normalization as a tight local retraction.
-/

section

open ZoomCalc

/-! ### Tight calculus -/

section

variable [Zoom] {X R : Type} [Reps X R] [Arcs X] [KClose X] {s : Set X} {n : ℕ}

namespace TightZ

variable {Y C : Type} [Reps Y C] [Arcs Y]

lemma same [KClose Y] {f g : X → Y} (h : TightZ f s)
    (e : Set.EqOn f g (kThick 0 s)) : TightZ g s := by
  refine ⟨h.lifts.congr e, h.hol.congr e, fun _ hr _ hx _ hy => ?_⟩
  rw [← e hx, ← e (kThick_idem (s := s) (r := 0) ▸ kBall_subset_kThick hx (kBall_anti hr hy))]
  exact h.mapsTo_thick hr _ hx hy

lemma sphVal {f : X → KSph n} (h : TightZ f s) :
    TightZ (fun x => (f x).1) s :=
  ⟨h.lifts.ksph_val, h.hol, h.mapsTo_thick⟩

lemma ofVal {f : X → KSph n} (h : TightZ (fun x => (f x).1) s) :
    TightZ f s :=
  ⟨liftsOn_ksph_iff.mpr h.lifts, h.hol, h.mapsTo_thick⟩

variable [AddCommGroup Y] [Prices Y] [PriceGroup Y]

lemma highSub {f : X → Y} (h : TightZ f s) {r : ℝ} (hr : 0 ≤ r)
    {x y : X} (hx : x ∈ kThick 0 s) (hy : y ∈ kBall r x) :
    High r (f y - f x) :=
  h.mapsTo_thick hr x hx hy

variable {v : X → Fin n → Y}

lemma app (h : TightZ v s) (i) : TightZ (fun x => v x i) s :=
  ⟨h.lifts.apply i, h.hol.apply i, fun _ hr _ hx _ hy =>
    high_pi_iff.mp (h.highSub hr hx hy) i⟩

lemma vector (h : ∀ i, TightZ (fun x => v x i) s) : TightZ v s :=
  ⟨.pi fun i => (h i).lifts, hol_pi_iff.mpr fun i => (h i).hol,
    fun _ hr _ hx _ hy => high_pi_iff.mpr fun i => (h i).highSub hr hx hy⟩

lemma plus {a b : X → K} (h : TightZ a s) (k : TightZ b s) :
    TightZ (fun x => a x + b x) s :=
  ⟨h.lifts.add k.lifts, h.hol.add k.hol, fun _ hr x hx y hy =>
    show High _ (_ - _) by
      rw [add_sub_add_comm]
      exact (h.highSub hr hx hy).add (k.highSub hr hx hy)⟩

end TightZ

omit [Zoom] [Reps X R] [Arcs X] in
lemma next_thick {r : ℝ} (hr : 0 ≤ r) {x y : X} (hx : x ∈ kThick 0 s) (hy : y ∈ kBall r x) :
    y ∈ kThick 0 s := by
  rw [← kThick_idem]
  exact kBall_subset_kThick hx (kBall_anti hr hy)

structure BScalar (s : Set X) (a : X → K) : Prop where
  tight : TightZ a s
  price : ∀ x ∈ s, Price 0 (a x)

namespace BScalar

variable {a b : X → K}

lemma priceThick (h : BScalar s a) {x} (hx : x ∈ kThick 0 s) : Price 0 (a x) := by
  obtain ⟨y, hy, hm⟩ := hx
  have : High 0 (a x - a y) := h.tight.mapsTo le_rfl _ hy hm
  simpa only [add_sub_cancel] using (h.price _ hy).add this.price

lemma const {c : K} (h : Price 0 c) : BScalar s (fun _ => c) :=
  ⟨.const _, fun _ _ => h⟩
lemma zero : BScalar s (fun _ => 0) := .const .zero
lemma one : BScalar s (fun _ => 1) := .const .one

lemma add (h : BScalar s a) (k : BScalar s b) : BScalar s (fun x => a x + b x) :=
  ⟨h.tight.plus k.tight, fun x hx => (h.price x hx).add (k.price x hx)⟩

lemma neg (h : BScalar s a) : BScalar s (fun x => -a x) :=
  ⟨⟨h.tight.lifts.neg, h.tight.hol.neg, fun _ hr _ hx _ hy =>
    by simpa only [neg_sub'] using! (h.tight.highSub hr hx hy).neg⟩, fun _ hx => (h.price _ hx).neg⟩

lemma sub (h : BScalar s a) (k : BScalar s b) : BScalar s (fun x => a x - b x) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma mul (h : BScalar s a) (k : BScalar s b) : BScalar s (fun x => a x * b x) := by
  refine ⟨⟨h.tight.lifts.mul k.tight.lifts, h.tight.hol.mul k.tight.hol, ?_⟩, fun x hx =>
    ((h.price x hx).mul (k.price x hx)).mono (zero_add _).ge⟩
  intro r hr x hx y hy
  have h₁ := (h.tight.highSub hr hx hy).mul_price (k.priceThick (next_thick hr hx hy))
  have h₂ := (h.priceThick hx).mul_high (k.tight.highSub hr hx hy)
  rw [add_zero, sub_mul] at h₁
  rw [zero_add, mul_sub] at h₂
  simpa only [sub_add_sub_cancel] using! h₁.add h₂

lemma sum {ι : Type} {f : X → ι → K} (t : Finset ι)
    (h : ∀ i, BScalar s (fun x => f x i)) : BScalar s (fun x => ∑ i ∈ t, f x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i t hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

lemma inv [ArcTheory] (h : BScalar s a) (hl : ∀ x ∈ s, Low 0 (a x)) :
    BScalar s (fun x => (a x)⁻¹) := by
  have he : ∀ x ∈ kThick 0 s, ExactPrice 0 (a x) := by
    rintro x ⟨y, hy, hx⟩
    have e : ExactPrice 0 (a y) := ⟨h.price _ hy, hl _ hy⟩
    simpa only [add_sub_cancel] using e.add (h.tight.highSub le_rfl (subset_kThick hy) hx)
  refine ⟨⟨h.tight.lifts.inv (fun _ hx => (he _ hx).ne_zero), h.tight.hol.inv he, ?_⟩,
    fun _ hx => (hl _ hx).inv.mono (neg_zero (G := ℝ)).ge⟩
  intro r hr x hx y hy
  have ex := he _ hx
  have ey := he _ (next_thick hr hx hy)
  have hd := (h.tight.highSub hr hx hy).neg
  rw [neg_sub] at hd
  change High r (_ - _)
  rw [inv_sub_inv' ey.ne_zero ex.ne_zero]
  simpa only [neg_zero, zero_add, add_zero] using
    (ey.low.inv.mul_high hd).mul_price ex.low.inv

end BScalar

/-- Componentwise bounded tightness. -/
def BVec (s : Set X) (v : X → Fin n → K) : Prop :=
  ∀ i, BScalar s (fun x => v x i)

namespace BVec

variable {v w : X → Fin n → K}

lemma tight (h : BVec s v) : TightZ v s :=
  .vector fun i => (h i).tight

lemma price (h : BVec s v) (x) (hx : x ∈ s) : Price 0 (v x) :=
  fun i => (h i).price x hx

lemma make (h : TightZ v s) (p : ∀ x ∈ s, Price 0 (v x)) : BVec s v :=
  fun i => ⟨h.app i, fun _ hx => p _ hx i⟩

lemma ofSph {q : X → KSph n} (h : TightZ q s) : BVec s (fun x => (q x).1) :=
  make h.sphVal fun _ _ => KSph.price_zero _

lemma add (h : BVec s v) (k : BVec s w) : BVec s (fun x => v x + w x) :=
  fun i => (h i).add (k i)

lemma neg (h : BVec s v) : BVec s (fun x => -v x) :=
  fun i => (h i).neg

lemma smul (h : BVec s v) {a} (k : BScalar s a) : BVec s (fun x => a x • v x) :=
  fun i => k.mul (h i)

lemma dot (h : BVec s v) (k : BVec s w) : BScalar s (fun x => v x ⬝ᵥ w x) :=
  .sum _ fun i => (h i).mul (k i)

lemma single (i : Fin n) : BVec s (fun _ => Pi.single i 1) := by
  intro j
  by_cases e : j = i
  · simp only [e, Pi.single_eq_same]; exact .one
  · simp only [Pi.single_eq_of_ne e]; exact .zero

section Quaternion

variable {v w : X → Fin 3 → K} {q p : X → Fin 4 → K}

lemma cross (h : BVec s v) (k : BVec s w) : BVec s (fun x => cross3 (v x) (w x)) := by
  intro i
  fin_cases i
  · exact ((h 1).mul (k 2)).sub ((h 2).mul (k 1))
  · exact ((h 2).mul (k 0)).sub ((h 0).mul (k 2))
  · exact ((h 0).mul (k 1)).sub ((h 1).mul (k 0))

lemma pack (h : BVec s v) {a} (k : BScalar s a) : BVec s (fun x => packQ (v x) (a x)) := by
  intro i
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · exact k

lemma re (h : BVec s q) : BScalar s (fun x => reQ (q x)) := h 3
lemma im (h : BVec s q) : BVec s (fun x => imQ (q x)) := fun i => h i.castSucc
lemma conj (h : BVec s q) : BVec s (fun x => kconjQ (q x)) := h.im.neg.pack h.re

lemma mul (h : BVec s q) (k : BVec s p) : BVec s (fun x => kmulQ (q x) (p x)) :=
  (((k.im.smul h.re).add (h.im.smul k.re)).add (h.im.cross k.im)).pack
    ((h.re.mul k.re).sub (h.im.dot k.im))

lemma rotate {q : X → KS3} (h : BVec s (fun x => (q x).1)) (i) :
    BVec s (fun x => KS3.rotate (q x) i) :=
  fun j => ((h.mul ((single j).pack .zero)).mul h.conj).im i

end Quaternion

lemma sign (b : Bool) : BScalar s (fun _ => KSph.sign b) := by
  cases b
  · exact BScalar.one.neg
  · exact .one

lemma denom {q : X → KSph n} (h : BVec s (fun x => (q x).1)) (b) :
    BScalar s (fun x => KSph.denom b (q x)) :=
  .add .one ((sign b).mul (h _))

variable [ArcTheory]

lemma stereo {q : X → KSph n} (h : TightZ q s) (b)
    (hl : ∀ x ∈ s, Low 0 (KSph.denom b (q x))) : TightZ (fun x => KSph.stereo b (q x)) s :=
  .vector fun i => ((((ofSph h).denom b).inv hl).mul (ofSph h i.castSucc)).tight

lemma factor (h : BVec s v) : BScalar s (fun x => KSph.factor (v x)) := by
  simp only [KSph.factor, div_eq_mul_inv]
  refine .mul (.const (Price.ofNat 2)) ((BScalar.one.add (h.dot h)).inv (fun _ _ =>
    ExactPrice.one.low.of_abs_le ?_))
  rw [abs_one, ← krad_sq]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_abs_self _)

lemma unstereo (h : BVec s v) (b) : TightZ (fun x => KSph.unstereo b (v x)) s := by
  apply TightZ.ofVal
  simp only [KSph.unstereo_val]
  refine .vector fun i => ?_
  cases i using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact ((sign b).mul (h.factor.sub .one)).tight
  | cast i => simp only [Fin.snoc_castSucc]; exact (h.factor.mul (h i)).tight

end BVec

lemma TightZ.tv {Y C : Type} [Reps Y C] [Arcs Y] [AddCommGroup Y] [Prices Y] [PriceGroup Y]
    {a : X → Y} {v : X → Fin 3 → Y} (h : TightZ a s) (k : TightZ v s) :
    TightZ (fun x => vecT (a x) (v x)) s := by
  refine .vector fun i => ?_
  cases i using Fin.cases with
  | zero => exact h
  | succ i => simp only [vecT_succ]; exact k.app i

lemma TightZ.qInv {q : X → KS3} (h : TightZ q s) : TightZ (fun x => (q x)⁻¹) s :=
  .ofVal (BVec.ofSph h).conj.tight

lemma TightZ.qNeg {q : X → KSph n} (h : TightZ q s) : TightZ (fun x => -q x) s :=
  .ofVal (BVec.ofSph h).neg.tight

end

namespace KmanCalc

section Geometry

variable [Zoom] {n : ℕ}

lemma radLift (n : ℕ) : Lifts (krad (n := n)) :=
  ⟨rad, fun _ _ _ h => h.krad⟩

lemma radExactThick :
    kThick 0 {x : Fin n → K | ExactPrice 0 x} ⊆ {x | ExactPrice 0 x} := by
  rintro y ⟨x, hx, hy⟩
  exact add_sub_cancel x y ▸ ExactPrice.add hx hy

section
variable [ElemTheory]

lemma radHol (n : ℕ) (p) : Hol (krad (n := n)) {x | ExactPrice p x} := by
  intro f h m
  have e : ∀ t ∈ delta, ExactPrice (p+p) (f t ⬝ᵥ f t) := by
    intro t ht
    have E := ExactPrice.krad (m ht)
    rw [← krad_sq, sq]
    exact E.mul E
  simp only [krad_def]
  exact (h.kdot h).sqrt (e _ zero_mem_delta).low fun t ht =>
    (e t ht).price.sub (e _ zero_mem_delta).price

lemma radTight (n : ℕ) : TightZ (krad (n := n)) {x | ExactPrice 0 x} :=
  ⟨(radLift n).restrict _, (radHol n 0).mono radExactThick, fun _ _ _ _ _ ⟨_, h, k⟩ =>
    ⟨_, h, Price.krad_sub k⟩⟩

variable [ArcTheory]

lemma toHol (n : ℕ) (p) : Hol (KSph.toSph (n := n)) {x | ExactPrice p x} :=
  (((radHol _ p).inv (fun _ hx => ExactPrice.krad hx)).smul Hol.id).congr fun _ hx =>
    (KSph.val_toSph (ExactPrice.ne_zero hx)).symm

lemma toTight (n : ℕ) : TightZ (KSph.toSph (n := n)) {x | ExactPrice 0 x} := by
  have b := BScalar.mk (radTight (n+1)) (fun _ hx => (ExactPrice.krad hx).price)
  have c := BVec.make TightZ.id (s := {x : Fin (n+1) → K | ExactPrice 0 x})
    (fun _ hx => ExactPrice.price hx)
  exact .ofVal ((c.smul (b.inv (fun _ hx => (ExactPrice.krad hx).low))).tight.same
    fun _ hx => (KSph.val_toSph (ExactPrice.ne_zero (radExactThick hx))).symm)

end

lemma bval (n : ℕ) {s : Set (KSph n)} : BVec s (fun q => q.1) :=
  .ofSph .id

lemma bid (n : ℕ) : BVec {x : Fin n → K | Price 0 x} (fun x => x) :=
  .make .id fun _ hx => hx

lemma disk {x} (hx : x ∈ kDisk) : Price 0 x := by
  rw [← price_krad_iff]
  refine Price.one.of_le (krad_nonneg _) ?_
  rw [← sq_le_sq₀ (krad_nonneg _) zero_le_one, krad_sq, one_pow]
  exact hx

lemma bSpace : BVec kTube space :=
  .make (.vector fun i => TightZ.id.app i.succ) fun _ hx => disk hx

lemma matRotate : TightZ KS3.rotate :=
  TightZ.vector (v := fun q i => KS3.rotate q i) fun i => ((bval 3).rotate i).tight

lemma sRotate : TightZ (Function.uncurry KS2.rotate) := by
  have a := BVec.ofSph (TightZ.id (s := (Set.univ : Set (KS3 × KS2)))).fst
  have b := BVec.ofSph (TightZ.id (s := (Set.univ : Set (KS3 × KS2)))).snd
  exact .ofVal (.vector fun i => ((a.rotate i).dot b).tight)

lemma mirRot : TightZ KESU.mirrorRot := by
  have b := BVec.ofSph (TightZ.id (s := (Set.univ : Set KESU))).snd.qInv
  exact TightZ.tv (.const _) (.vector fun i => .tv (.const _) (b.rotate i).neg.tight)

lemma eStereo [ArcTheory] : TightZ KESU.stereo KESU.half := by
  refine .tv TightZ.id.fst (BVec.stereo TightZ.id.snd true fun x hx => ?_)
  change Low 0 (1 + 1 * KESU.z x)
  rw [one_mul]
  exact KESU.low_denom hx

lemma zPrice (x) : Price 0 (kZ x) := by
  rw [← KESU.z_unstereo]
  exact KS3.price_z _

lemma bg [ArcTheory] : TightZ kBg kTube := by
  change TightZ (fun x i j => kBg x i j) kTube
  refine .vector fun i => .vector fun j => ?_
  simp only [kBg, Matrix.diagonal_apply, sq]
  by_cases h : i = j
  · subst j
    simp only [↓reduceIte]
    by_cases h : i = 0
    · simp only [ite_eq_left h]; exact .const _
    · simp only [ite_eq_right h]; exact (bSpace.factor.mul bSpace.factor).tight
  · simp only [ite_eq_right h]; exact .const _

lemma bQ (i) : BVec Set.univ (kQframe i) :=
  ((BVec.single i).pack .zero).mul (bval 3)

lemma bR (i) : BVec Set.univ (kRframe i) :=
  (BVec.single i).cross (bval 2)

lemma tE (i) : TightZ (kEframe i) := by
  unfold kEframe
  cases i using Fin.cases with
  | zero => exact .const _
  | succ i =>
    simp only [Fin.cases_succ]
    exact .pair (.const _) ((bQ i).tight.comp_univ TightZ.id.snd)

lemma pE (i x) : Price 0 (kEframe i x) := by
  unfold kEframe
  cases i using Fin.cases with
  | zero => exact ⟨Price.one, Price.zero⟩
  | succ i => rw [Fin.cases_succ]; exact ⟨Price.zero, (bQ i).price _ (Set.mem_univ _)⟩

end Geometry

public theorem geom [ArcTheory] [ElemTheory] : KGeom where
  tightZ_ksph_val _ := TightZ.id.sphVal
  tightZ_ksph_neg _ := TightZ.id.qNeg
  tightZ_krad := radTight
  tightZ_toSph := toTight
  tightZ_factor n := (bid n).factor.tight
  tightZ_denom n b := ((bval n).denom b).tight
  tightZ_stereo _ b := BVec.stereo .id b fun _ hx => hx
  tightZ_unstereo n := (bid n).unstereo
  tightZ_ks3_mul := .ofVal ((BVec.ofSph TightZ.id.fst).mul (.ofSph TightZ.id.snd)).tight
  tightZ_ks3_inv := TightZ.id.qInv
  tightZ_ks3_z := (bval 3).re.tight
  tightZ_xyz := (bval 3).im.tight
  tightZ_equator := .ofVal ((bval 2).pack .zero).tight
  tightZ_ks3_mirror := TightZ.id.qInv.qNeg
  tightZ_ks3_rotate := matRotate
  tightZ_ks2_rotate := sRotate
  tightZ_kesu_z := (BVec.ofSph TightZ.id.snd).re.tight
  tightZ_kesu_mirror := .pair TightZ.id.fst TightZ.id.snd.qInv.qNeg
  tightZ_kesu_opposite := .pair TightZ.id.fst TightZ.id.snd.qNeg
  tightZ_kesu_inversion := .pair TightZ.id.fst TightZ.id.snd.qInv
  tightZ_kesu_shift := .pair (TightZ.id.snd.fst.plus TightZ.id.fst) TightZ.id.snd.snd
  tightZ_mirrorRot := mirRot
  tightZ_kesu_stereo := eStereo
  tightZ_kesu_unstereo := .pair (TightZ.id.app 0) (bSpace.unstereo true)
  tightZ_kZ := (bSpace.factor.sub .one).tight
  tightZ_kBg := bg
  tightZ_kCylMap := .tv TightZ.id.fst TightZ.id.snd.sphVal
  tightZ_kQframe i := (bQ i).tight
  tightZ_kEframe := tE
  tightZ_kRframe i := (bR i).tight
  price_krad_sub := Price.krad_sub
  lifts_krad := radLift
  hol_krad := radHol
  hol_toSph := toHol
  exactPrice_ksph_val := KSph.exactPrice_val
  price_kDisk := disk
  price_kTube := fun h => disk h
  price_kZ := zPrice
  price_kRframe i x := (bR i).price x (Set.mem_univ _)
  price_kQframe i x := (bQ i).price x (Set.mem_univ _)
  price_kEframe := pE

/-! ### Derivatives with parameters -/

public section

variable [ArcTheory] [Zoom] {A B : Type}
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {r : ℝ}

lemma arc_difZ_param {f : K → A → B} {x : A} (h : ∀ t ∈ delta, Hol (f t) (disc r x))
    (k : ∀ y ∈ disc r x, Arc fun t => f t y) {y} (hy : y ∈ disc r x) (v : A) :
    Arc (fun t => difZ (f t) y v) := by
  refine arc_of_hasDifZ (fun _ ht => ((h _ ht).at_disc hy).hasDifZ v) ?_
  exact (limZ_line y v).tendsto.eventually
    (Filter.eventually_of_mem (mem_nhdsZ.mpr ((WideZ.disc r x).near hy)) k)

variable {X : Type} [Arcs X]

lemma hol_difZ_family {f : X × A → B} {s : Set X} {x : A} (h : Hol f (s ×ˢ disc r x)) :
    Hol (fun p => difZ (fun z => f (p.1, z)) p.2.1 p.2.2) (s ×ˢ (disc r x ×ˢ Set.univ)) := by
  have hs : ∀ a ∈ s, Hol (fun z => f (a, z)) (disc r x) :=
    fun _ ha => h.comp (.pair (.const _) .id) fun _ hz => ⟨ha, hz⟩
  refine hol_prod (fun _ ha => (hs _ ha).hol_difZ (.disc ..)) ?_
  intro p hp a ha hm
  exact arc_difZ_param (fun _ ht => hs _ (hm ht))
    (fun _ hy => h (ha.pair (.const _)) fun _ ht => ⟨hm ht, hy⟩) hp.1 p.2

variable [TransferTheory] [FilterTheory]
variable {R S T : Type} [Reps X T] [KClose X]
variable [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

private lemma reg_difZ_snd {f : X × A → B} {v : X × A → A} {s}
    (h : RegularZ r f s) (k : RegularZ r v s) :
    RegularZ r (fun p => difZ (fun z => f (p.1, z)) p.2 (v p)) s := by
  constructor
  · refine LiftsOn.difZ_family (r := r) ?_ ?_ LiftsOn.id.snd k.lifts
    · refine h.lifts.comp (.pair LiftsOn.id.fst.fst LiftsOn.id.snd) ?_
      rintro ⟨p, z⟩ ⟨⟨_, hq, hp⟩, hz⟩
      exact ⟨_, hq, kBall_trans (y := p) (mem_kBall_prod.mpr ⟨mem_kBall, hz⟩) hp⟩
    · exact fun _ hp => (h.thick.hol _ hp).comp (.pair (.const _) .id) fun _ hz =>
        mem_kBall_prod.mpr ⟨mem_kBall, hz⟩
  · intro p hp
    have hh := h.hol p hp
    rw [kBall_prod] at hh
    exact (hol_difZ_family hh).comp (.pair Hol.id.fst (Hol.id.snd.pair (k.hol _ hp)))
      fun _ hq => ⟨(mem_kBall_prod.mp hq).1, (mem_kBall_prod.mp hq).2, Set.mem_univ _⟩

private lemma reg_difZ_self {f : A → B} {v : A → A} {s}
    (h : RegularZ r f s) (k : RegularZ r v s) : RegularZ r (fun x => difZ f x (v x)) s := by
  have m : Set.MapsTo Prod.snd ((Set.univ : Set K) ×ˢ s) s := fun _ hx => hx.2
  exact (reg_difZ_snd (h.pre_snd m) (k.pre_snd m)).comp (.pair (.const 0) .id')
    (fun _ hx => ⟨Set.mem_univ _, hx⟩) fun _ _ _ hy => mem_kBall_prod.mpr ⟨mem_kBall, hy⟩

end

public theorem cart [ArcTheory] [TransferTheory] [FilterTheory] : KCartDiff where
  difZ_snd := reg_difZ_snd
  difZ_self := reg_difZ_self

/-! ### Tight retractions -/

public section

variable [Zoom] {X R : Type} [Arcs X] [Reps X R] [KClose X]

section
variable {A S : Type} [Arcs A] [Reps A S] [KClose A]

structure Ret (e : X → A) (p : A → X) : Prop where
  embed : TightZ e
  proj : TightZ p (Set.range e)
  left : ∀ x, p (e x) = x

variable {e : X → A} {p : A → X} {r : ℝ}

lemma Ret.in_maps (h : Ret e p) (hr : 0 ≤ r) (x) :
    Set.MapsTo e (kBall r x) (kBall r (e x)) :=
  h.embed.mapsTo hr _ (Set.mem_univ _)

lemma Ret.out_maps (h : Ret e p) (hr : 0 ≤ r) (x) :
    Set.MapsTo p (kBall r (e x)) (kBall r x) := by
  have m := h.proj.mapsTo hr (e x) (Set.mem_range_self _)
  rwa [h.left] at m

lemma Ret.pull {B : Type} [Arcs B] {f : X → B} (h : Ret e p) (hr : 0 ≤ r) {x}
    (hf : Hol f (kBall r x)) :
    Hol (fun a => f (p a)) (kBall r (e x)) :=
  hf.comp ((h.proj.regularZ hr).hol (e x) (Set.mem_range_self _)) (h.out_maps hr x)

lemma Ret.withTime (h : Ret e p) :
    Ret (fun x : K × X => (x.1, e x.2)) (fun a => (a.1, p a.2)) where
  embed := .pair TightZ.id.fst (h.embed.comp_univ TightZ.id.snd)
  proj := .pair TightZ.id.fst (h.proj.comp TightZ.id.snd (by
    rintro _ ⟨_, rfl⟩; exact Set.mem_range_self _))
  left _ := Prod.ext rfl (h.left _)

end

lemma Ret.id : Ret (fun x : X => x) (fun x => x) := ⟨.id, .id, fun _ => rfl⟩

lemma Ret.sphere [KGeom] (n : ℕ) : Ret (fun q : KSph n => q.1) KSph.toSph where
  embed := tightZ_ksph_val n
  proj := (tightZ_toSph n).mono (by rintro _ ⟨_, rfl⟩; exact exactPrice_ksph_val _)
  left := KSph.toSph_val_self

variable {A B S : Type}
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A S]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {e : X → A} {p : A → X} {v : X → A}

lemma Ret.width [ArcTheory] (h : Ret e p) (hv : TightZ v) (vp : ∀ x, Price 0 (v x)) :
    WidthOp (fun (f : X → B) x => difZ (fun a => f (p a)) (e x) (v x)) 1 where
  congr {f g x r} eqn y hy := by
    apply difZ_congr
    have d := mem_nhdsZ.mpr (NearZ.disc (max r 0) (e y))
    exact Filter.eventually_of_mem d fun _ ha =>
      eqn (kBall_trans (kBall_anti (le_max_left ..) (h.out_maps (le_max_right ..) y ha)) hy)
  hol hr hf := fun _ ha m =>
    (h.pull hr hf).arc_difZ (.disc ..) (h.embed.arc ha) (hv.arc ha) fun _ ht =>
      h.in_maps hr _ (m ht)
  price hr hf hp y hy := by
    have hd := (h.pull hr hf).price_difZ_disc
      (fun _ ha => hp _ (h.out_maps hr _ ha)) (h.in_maps hr _ hy) (vp y)
    simpa only [Nat.cast_one, one_mul, add_zero] using hd
  arc hr hf ha y hy :=
    arc_difZ_param (fun _ ht => h.pull hr (hf _ ht))
      (fun _ hb => ha _ (h.out_maps hr _ hb)) (h.in_maps hr _ hy) (v y)

lemma Ret.lift [TransferTheory] [FilterTheory]
    {T : Type} [Reps B T]
    [AddCommGroup S] [Module ℝ S] [RepsCart A S]
    [AddCommGroup T] [Module ℝ T] [RepsCart B T]
    (h : Ret e p) (hv : TightZ v) :
    LiftOp (fun (f : X → B) x => difZ (fun a => f (p a)) (e x) (v x)) where
  liftsOn {P C _ f s r} hr hw hf hl := by
    refine LiftsOn.difZ_family (r := r) ?_ (fun _ hx => h.pull hr (hf _ _ hx))
      (LiftsOn.id.snd.post h.embed.lifts_univ)
      (LiftsOn.id.snd.post hv.lifts_univ)
    refine hl.comp (.pair LiftsOn.id.fst.fst
      ((h.proj.regularZ hr).lifts.comp LiftsOn.id.snd ?_)) (fun _ hx =>
        hw _ _ hx.1 _ (h.out_maps hr _ hx.2))
    exact fun _ hx => ⟨_, Set.mem_range_self _, hx.2⟩

end

/-! ### Splitting ambient derivatives into frame derivatives -/

section

variable [Zoom]

lemma expand3 {A : Type} [AddCommGroup A] [Module K A]
    (f : (Fin 3 → K) → A) (ha : ∀ v w, f (v+w) = f v + f w)
    (hs : ∀ (c : K) v, f (c • v) = c • f v) (v : Fin 3 → K) :
    ∑ i, v i • f (Pi.single i 1) = f v := by
  let L : (Fin 3 → K) →ₗ[K] A := ⟨⟨f, ha⟩, hs⟩
  change ∑ i, v i • L (Pi.single i 1) = L v
  simp_rw [← map_smul L, ← map_sum]
  congr 1
  funext i
  simp [Pi.single_apply]

lemma rSplit (x : KS2) (v : Fin 3 → K) :
    (∑ i, cross3 x.1 v i • kRframe i x) + (v ⬝ᵥ x.1) • x.1 = v := by
  unfold kRframe
  -- expand the first slot of the cross product
  rw [expand3 (cross3 · x.1) (fun _ _ => add_kcross3 ..) (fun _ _ => smul_kcross3 ..),
    kcross3_cross3', x.2, one_smul, sub_add_cancel]

lemma qAdd (p q s : Fin 4 → K) :
    kmulQ (p+q) s = kmulQ p s + kmulQ q s :=
  let hp := Reads.rep p
  let hq := Reads.rep q
  let hs := Reads.rep s
  ((hp.add hq).mulQ hs).eq ((hp.mulQ hs).add (hq.mulQ hs)) (.of_forall (add_mulQ ..))

lemma qSmul (c : K) (p s : Fin 4 → K) :
    kmulQ (c • p) s = c • kmulQ p s :=
  let hp := Reads.rep p
  let hc := Reads.rep c
  let hs := Reads.rep s
  ((hc.smul hp).mulQ hs).eq (hc.smul (hp.mulQ hs)) (.of_forall (smul_mulQ ..))

lemma qSplit (x : KS3) (v : Fin 4 → K) :
    (∑ i, kQco x v i • kQframe i x) + reQ (kmulQ v x⁻¹.1) • x.1 = v := by
  have ha : ∀ u w, KS3.basisAt x (u+w) = KS3.basisAt x u + KS3.basisAt x w := by
    intro u w
    rw [KS3.basisAt, KS3.basisAt, KS3.basisAt, ← qAdd, ← kpackQ_add, zero_add]
  have hs : ∀ (c : K) w, KS3.basisAt x (c • w) = c • KS3.basisAt x w := by
    intro c w
    rw [KS3.basisAt, KS3.basisAt, ← qSmul, ← kpackQ_smul, mul_zero]
  have h (c : K) : c • x.1 = kmulQ (c • koneQ) x.1 := by rw [qSmul, kone_mulQ]
  have inv : kmulQ x⁻¹.1 x.1 = koneQ := congrArg Subtype.val (inv_mul_cancel x)
  unfold kQframe
  rw [expand3 _ ha hs, kQco, KS3.basisAt, h, ← qAdd, koneQ, ← kpackQ_smul,
    smul_zero, mul_one, ← kpackQ_add, add_zero, zero_add, packQ_imQ_reQ, kmulQ_assoc, inv, kmulQ_one]

lemma eSplit (x : KESU) (v : K × (Fin 4 → K)) :
    (∑ i, kEco x v i • kEframe i x) + reQ (kmulQ v.2 x.2⁻¹.1) • (0, x.2.1) = v := by
  rw [Fin.sum_univ_succ]
  simp only [kEco, vecT_zero, vecT_succ, kEframe, Fin.cases_zero, Fin.cases_succ]
  apply Prod.ext
  · simp [Prod.fst_sum]
  · simpa [Prod.snd_sum] using qSplit x.2 v.2

lemma radial {n : ℕ} (x : KSph n) :
    ∀ᶠ t in nhdsZ (0 : K), KSph.toSph (x.1 + t • x.1) = x := by
  filter_upwards [eventually_high_nhdsZ (x := (0 : K)) 0] with t ht
  rw [sub_zero] at ht
  have hp : 0 < 1 + t := by
    have h := ht.abs_lt_mon
    rw [mon_zero] at h
    exact neg_lt_iff_pos_add'.mp (abs_lt.mp h).1
  rw [show x.1 + t • x.1 = (1 + t) • x.1 by rw [add_smul, one_smul]]
  have h := KSph.krad_smul_toSph ((1 + t) • x.1)
  rw [krad_smul, abs_of_pos hp, KSph.krad_val, mul_one] at h
  exact Subtype.ext (smul_right_injective _ hp.ne' h)

variable [ArcTheory]
variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

lemma hasSplit {m : ℕ} {f : A → B} {x v r : A} {w : Fin m → A} {c : Fin m → K} {k : K}
    (h : HolAt f x) (hs : (∑ i, c i • w i) + k • r = v)
    {b : B} (hr : ∀ᶠ t in nhdsZ (0 : K), f (x + t • r) = b) :
    HasDifZ f x v (∑ i, c i • difZ f x (w i)) := by
  have zero : difZ f x r = 0 :=
    Eq.trans (difZ_congr_line hr) (difZ_const b x r)
  refine (h.hasDifZ v).congr_value ?_
  rw [← hs, h.difZ_dir_add, h.difZ_dir_sum]
  simp_rw [h.difZ_dir_smul, zero, smul_zero, add_zero]

end

public theorem sphCalc [KGeom] [ArcTheory] : KSphCalc where
  widthOp_kQderiv := fun i => (Ret.sphere 3).width (tightZ_kQframe i) (price_kQframe i)
  widthOp_kEderiv := fun i => (Ret.sphere 3).withTime.width (tightZ_kEframe i) (price_kEframe i)
  widthOp_kRderiv := fun i => (Ret.sphere 2).width (tightZ_kRframe i) (price_kRframe i)
  widthOp_kDderiv := fun i => Ret.id.width (.const (Pi.single i 1))
    (fun x => (BVec.single i).price x (Set.mem_univ _))
  hasDifZ_pull_ks2 := fun {_ _ _ _ _ _ _ f _ x} h w =>
    hasSplit h.pull_ksph_at (rSplit x w) ((radial x).mono fun _ e => congrArg f e)
  hasDifZ_pull_ks3 := fun {_ _ _ _ _ _ _ f _ x} h w =>
    hasSplit h.pull_ksph_at (qSplit x w) ((radial x).mono fun _ e => congrArg f e)
  hasDifZ_pull_kesu := fun {_ _ _ _ _ _ _ f _ x} h w =>
    hasSplit (b := f x) h.pull_kesu_at (eSplit x w) ((radial x.2).mono fun _ e => congrArg f
      (Prod.ext (by simp) e))

public theorem sphLift [KGeom] [TransferTheory] [FilterTheory] : KSphLift where
  liftOp_kQderiv := fun i => (Ret.sphere 3).lift (tightZ_kQframe i)
  liftOp_kEderiv := fun i => (Ret.sphere 3).withTime.lift (tightZ_kEframe i)
  liftOp_kRderiv := fun i => (Ret.sphere 2).lift (tightZ_kRframe i)
  liftOp_kDderiv := fun i => Ret.id.lift (.const (Pi.single i 1))

end KmanCalc

end

/-!
## Seeley extrapolation in the zoom calculus

The raw sampling weights come from finite interpolation at degrees tending to
infinity slowly. They give a Price-0 signed measure on the unit interval with
all moments of evaluation at -1. Thus on strict subdiscs of a zoom analytic
function they extrapolate across zero. We also prove analytic continuation
from half-disc data, with no representative assumptions: the half-disc arc
test along squares suffices. This gives the basic `Through` calculus ingredient.
-/

section
namespace Seeley

open ZoomCalc

/-! ### Quadrature -/

section

open Ultra Set

def Good (q : Rule ℝ) : Prop := q.Signed ∧ q.set ⊆ Icc 0 1

def ExactMoment (p q : Rule ℝ) (k : ℕ) : Prop :=
  p.eval (· ^ k) - q.eval (· ^ k) = (-1 : ℝ) ^ k

open Matrix in
theorem finite_rules (n : ℕ) :
    ∃ p q, Good p ∧ Good q ∧ ∀ k ≤ n, ExactMoment p q k := by
  let x (i : Fin (n+1)) := (i.val : ℝ) / (n+1)
  have hx (i) : x i ∈ Icc 0 1 := by
    unfold x
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast i.isLt.le)⟩
  have hx' : Function.Injective x := fun _ _ h =>
    Fin.ext (Nat.cast_injective ((div_left_inj' (by positivity)).mp h))
  have h : IsUnit (vandermonde x) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hx'))
  obtain ⟨w, hw⟩ := vecMul_surjective_iff_isUnit.mpr h fun i => (-1) ^ i.val
  refine ⟨⟨_, Finset.univ, x, fun i => max (w i) 0⟩,
          ⟨_, Finset.univ, x, fun i => max (-w i) 0⟩,
          ⟨.inl (fun _ _ => le_max_right ..), ?_⟩, ⟨.inl (fun _ _ => le_max_right ..), ?_⟩, ?_⟩
  · rintro _ ⟨i,-,rfl⟩; exact hx i
  · rintro _ ⟨i,-,rfl⟩; exact hx i
  intro k hk
  simp only [ExactMoment, Rule.eval, smul_eq_mul, ← Finset.sum_sub_distrib, ← sub_mul,
    max_zero_sub_max_neg_zero_eq_self]
  simpa only [vecMul, dotProduct, vandermonde_apply] using congrFun hw ⟨k, Nat.lt_succ_of_le hk⟩

variable [Zoom]

def Bound (q : Hy (Rule ℝ)) : Prop :=
  ∀ c < 0, Ev (|Rule.mass q| < stepR c)

def Nice (q : Hy (Rule ℝ)) : Prop :=
  Ev (Good q) ∧ Bound q

theorem sat_rules :
    ∃ p q : Hy (Rule ℝ), Nice p ∧ Nice q ∧ ∀ k : ℕ, Ev (ExactMoment p q k) := by
  let d (k : ℕ) := -(1 / ((k:ℝ)+1))
  let ok : Hy (ℕ → Rule ℝ → Prop) :=
    fun k q => Good q ∧ |Rule.mass q| < stepR (d k)
  have const {q} (h : Good q) (k : ℕ) : Ev (ok k q) :=
    let b := (Reads.real q.mass).price_raw_iff.mp (Price.real q.mass) (d k)
      (neg_neg_of_pos (by positivity))
    b.mono fun h' => ⟨h, h'⟩
  have nice (q : Hy (Rule ℝ)) (h : ∀ k : ℕ, Ev (ok k q)) : Nice q := by
    refine ⟨(h 0).mono fun e => e.1, fun c hc => ?_⟩
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (neg_pos.mpr hc)
    have lt : c < d k := (neg_neg _).symm.trans_lt (neg_lt_neg hk)
    exact ((h k).and (stepR_lt lt)).mono fun e => e.1.2.trans e.2
  let cond : Hy (ℕ → Rule ℝ × Rule ℝ → Prop) :=
    fun k pq => ok k pq.1 ∧ ok k pq.2 ∧ ExactMoment pq.1 pq.2 k
  obtain ⟨pq, hpq⟩ := sat cond (by
    intro n
    obtain ⟨p,q,hp,hq,e⟩ := finite_rules n
    have : Ev (∀ k ≤ n, cond k (p,q)) :=
      (Filter.eventually_all_finite (Set.finite_Iic n)).mpr fun k hk =>
        (const hp k).and ((const hq k).and (.of_forall (e k hk)))
    exact this.mono fun h => ⟨_,h⟩)
  exact ⟨pq.1, pq.2,
    nice _ (fun k => (hpq k).left),
    nice _ (fun k => (hpq k).right.left),
    fun k => (hpq k).right.right⟩

def measure (q : Hy (Rule ℝ)) : MeasureZ K :=
  MeasureZ.ofRule (Icc 0 1) q

theorem Nice.valid {q : Hy (Rule ℝ)} (h : Nice q) : Rule.Valid (Icc (0 : K) 1) q where
  signed := h.1.mono fun e => e.1
  mass := moderate_iff.mpr ⟨_, (h.2 (-1) (by norm_num)).mono fun e => e.le⟩
  nodes {x} hx := by
    have b : Ev (x ∈ Icc 0 1) := (h.1.and hx).mono fun e => e.1.2 e.2
    have m : Moderate x := moderate_iff.mpr ⟨0, b.mono fun e =>
      (abs_of_nonneg e.1).trans_le (e.2.trans_eq stepR_zero.symm)⟩
    obtain ⟨a,ha⟩ := m.exists_value
    exact ⟨a, ⟨ha.nonneg (b.mono fun e => e.1), ha.le .one (b.mono fun e => e.2)⟩, ha⟩

variable [GenericTheory]

theorem Nice.price {q : Hy (Rule ℝ)} (h : Nice q) : Price 0 (measure q).mass :=
  h.valid.samples.mass.price_raw_iff.mpr h.2

theorem Nice.reads {q : Hy (Rule ℝ)} (h : Nice q) (n : ℕ) :
    Reads (∫ᶻ x, x ^ n ∂(measure q)) (Rule.eval q (· ^ n)) :=
  h.valid.samples.reads_k (fun _ _ _ hx => hx.pow n)

public theorem spec [IntegrationTheory] : Spec pos neg := by
  obtain ⟨p,q,hp,hq,e⟩ := sat_rules
  have c : CompactZ (Icc (0 : K) 1) := by
    rw [← unitZ_set_k]
    exact unitZ.compact_set
  exact spec_of_exists ⟨⟨measure p, measure q, rfl, rfl⟩,
    hp.valid.finite c, hq.valid.finite c, hp.price, hq.price, fun n =>
      ((hp.reads n).sub (hq.reads n)).eq ((Reads.one.neg).pow n) (e n)⟩

end

/-! ### Analytic continuation on the half-disc -/

open Set
variable [Zoom]

local notation "J" => Icc (0 : K) 1

section
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

theorem coord_eval (f : K → B) (i) :
    Cart.coord (eval f) i = eval (fun t => Cart.coord (f t) i) := by
  simp only [eval, map_add, map_sub, Pi.add_apply, Pi.sub_apply, Cart.coord_integralZ]

theorem coord_see (f : K → B) (x : K) (i) :
    Cart.coord (seeZ f x) i = seeZ (fun t => Cart.coord (f t) i) x :=
  coord_eval _ _

theorem see_minus (f : K → B) {x : K} (hx : x ≤ 0) :
    seeZ f x = eval (fun t => f (-x * t)) := by
  simp only [seeZ, max_eq_left hx, max_eq_right (neg_nonneg.mpr hx), zero_add, mul_comm (-x)]

theorem see_scale (f : K → B) {c : K} (hc : 0 ≤ c) (x : K) :
    seeZ f (c * x) = seeZ (fun y => f (c * y)) x := by
  rcases le_total 0 x with hx|hx
  · rw [seeZ_of_nonneg _ (mul_nonneg hc hx), seeZ_of_nonneg _ hx]
  rw [see_minus _ (mul_nonpos_of_nonneg_of_nonpos hc hx), see_minus _ hx]
  simp only [← mul_neg, mul_assoc]

end

section

open Polynomial (eval_add eval_zero eval_monomial)

def Approx (f : K → K) (s : Set K) : Prop :=
  ∀ p, ∃ P : Polynomial K, ∀ x ∈ s, Price p (f x - P.eval x)

theorem even_poly (P : Polynomial K) :
    ∃ Q : Polynomial K, ∀ x, Q.eval (x ^ 2) + Q.eval (x ^ 2) = P.eval x + P.eval (-x) := by
  induction P using Polynomial.induction_on' with
  | add _ _ ha hb =>
    obtain ⟨A,hA⟩ := ha
    obtain ⟨B,hB⟩ := hb
    refine ⟨A+B, fun x => ?_⟩
    rw [eval_add, add_add_add_comm, hA, hB, add_add_add_comm, eval_add, eval_add]
  | monomial n c =>
    rcases Nat.even_or_odd n with ⟨m,rfl⟩|ho
    · refine ⟨Polynomial.monomial m c, fun x => ?_⟩
      rw [eval_monomial, eval_monomial, eval_monomial, ← two_mul m, pow_mul, pow_mul, neg_sq]
    · exact ⟨0, fun x => by rw [eval_zero, add_zero, eval_monomial, eval_monomial,
        ho.neg_pow, mul_neg, add_neg_cancel]⟩

variable {f : K → K} {s : K} {p r : ℝ}

/-- Square-test controls the nonnegative half-disc. -/
theorem half_approx (hf : Arc (fun x => f (x ^ 2))) (hr : 0 < r) :
    Approx f {x | Price r x ∧ 0 ≤ x} := by
  intro p
  obtain ⟨P,hP⟩ := hf (r/2) (half_pos hr) p
  obtain ⟨Q,hQ⟩ := even_poly P
  refine ⟨Q, fun x hx => ?_⟩
  have hp := (hP _ hx.1.sqrt).add (hP _ hx.1.sqrt.neg)
  dsimp only at hp
  rw [neg_sq, sub_add_sub_comm, ← hQ, K.sq_sqrt hx.2, ← sub_add_sub_comm] at hp
  apply hp.of_abs_le
  rw [← two_mul, abs_mul, abs_of_pos (show (0:K) < 2 from zero_lt_two)]
  exact le_mul_of_one_le_left (abs_nonneg _) one_le_two

theorem lifts_poly (P : Polynomial K) (s : K) :
    LiftsOn (fun t => P.eval (s * t)) J := by
  induction P using Polynomial.induction_on' with
  | add _ _ ha hb => simp only [eval_add]; exact ha.add hb
  | monomial n c => simp only [eval_monomial]; exact .mul (.const _) (.pow (.mul (.const _) .id) n)

theorem Approx.lifts {U} (h : Approx f U) (hs : ∀ t ∈ J, s * t ∈ U) :
    LiftsOn (fun t => f (s * t)) J :=
  .limit fun p =>
    let ⟨P,hP⟩ := h p
    ⟨_, lifts_poly P s, fun _ ht => (hP _ (hs _ ht)).sub_symm⟩

theorem price_seg (hs : Price p s) {t : K} (ht : t ∈ J) : Price p (s * t) := by
  simpa only [add_zero] using hs.mul (Price.one.of_le ht.1 ht.2)

theorem delta_seg (hs : s ∈ delta) {t : K} (ht : t ∈ J) : s * t ∈ delta :=
  let ⟨_,e,h⟩ := hs
  (price_seg h ht).high e

theorem half_lifts (hf : Arc (fun x => f (x ^ 2))) (hs : s ∈ delta) (hs' : 0 ≤ s) :
    LiftsOn (fun t => f (s * t)) J := by
  obtain ⟨_,hr,h⟩ := hs
  exact (half_approx hf hr).lifts (fun _ ht => ⟨price_seg h ht, mul_nonneg hs' ht.1⟩)

variable [IntegrationTheory] [GenericTheory]

theorem eval_eq (f : K → K) :
    eval f = integralZ pos f - integralZ neg f := by
  have hm : pos.mass - neg.mass = 1 := by
    simpa only [MeasureZ.mass, pow_zero] using spec.moment 0
  rw [eval, integralZ_sub, integralZ_sub, integralZ_const, integralZ_const,
    sub_sub_sub_comm, ← sub_smul, hm, one_smul, add_sub_cancel]

theorem poly_exact (P : Polynomial K) (s : K) :
    eval (fun t => P.eval (s * t)) = P.eval (-s) := by
  rw [eval_eq]
  induction P using Polynomial.induction_on' with
  | add _ _ ha hb =>
    simp only [eval_add, integralZ_add]
    rw [add_sub_add_comm, ha, hb]
  | monomial n c =>
    simp only [eval_monomial, mul_pow, integralZ_const_mul]
    rw [← mul_sub, ← mul_sub, spec.moment, ← mul_pow, mul_neg_one]

theorem price_eval (hf : LiftsOn f J) (hp : ∀ x ∈ J, Price p (f x)) : Price p (eval f) := by
  have := spec.finite_pos
  have := spec.finite_neg
  rw [eval_eq]
  simpa only [zero_add] using (price_integralZ_finite spec.price_pos hf hp).sub
    (price_integralZ_finite spec.price_neg hf hp)

theorem approx_eval (hf : LiftsOn (fun t => f (s * t)) J) (P : Polynomial K)
    (hp : ∀ t ∈ J, Price p (f (s * t) - P.eval (s * t))) :
    Price p (eval (fun t => f (s * t)) - P.eval (-s)) := by
  have h := price_eval (hf.sub (lifts_poly P s)) hp
  rw [eval_eq, integralZ_sub, integralZ_sub, sub_sub_sub_comm] at h
  rw [← poly_exact, eval_eq, eval_eq]
  exact h

theorem full_eq (hf : Arc f) (hs : s ∈ delta) :
    eval (fun t => f (s * t)) = f (-s) := by
  obtain ⟨r,hr,h⟩ := hs
  have a : Approx f {x | Price r x} := hf _ hr
  refine eq_of_price (fun p => ?_)
  obtain ⟨P,hP⟩ := a p
  exact (approx_eval (a.lifts (fun _ ht => price_seg h ht)) P
    (fun _ ht => hP _ (price_seg h ht))).sub_trans (hP _ h.neg).sub_symm

theorem half_arc (hf : Arc (fun x => f (x ^ 2))) : Arc (seeZ f) := by
  intro r hr p
  obtain ⟨P,hP⟩ := half_approx hf hr p
  refine ⟨P, fun x hx => ?_⟩
  rcases le_total 0 x with hx'|hx'
  · rw [seeZ_of_nonneg _ hx']
    exact hP _ ⟨hx,hx'⟩
  have hn := neg_nonneg.mpr hx'
  simpa only [see_minus _ hx', neg_neg] using
    approx_eval (half_lifts hf (hx.neg.high hr) hn) P
      (fun _ ht => hP _ ⟨price_seg hx.neg ht, mul_nonneg hn ht.1⟩)

theorem half_price (hf : Arc (fun x => f (x ^ 2)))
    (hp : ∀ x ∈ delta, 0 ≤ x → Price p (f x)) (hs : s ∈ delta) :
    Price p (seeZ f s) := by
  rcases le_total 0 s with h|h
  · rw [seeZ_of_nonneg _ h]; exact hp _ hs h
  rw [see_minus _ h]
  have hn := neg_nonneg.mpr h
  exact price_eval (half_lifts hf (High.neg hs) hn)
    (fun _ ht => hp _ (delta_seg (High.neg hs) ht) (mul_nonneg hn ht.1))

theorem half_arc_param {g : K → K → K} (hf : ∀ t ∈ delta, Arc (fun x => g t (x ^ 2)))
    (hg : ∀ x ∈ delta, 0 ≤ x → Arc (fun t => g t x)) (hs : s ∈ delta) :
    Arc (fun t => seeZ (g t) s) := by
  rcases le_total 0 s with h|h
  · simp only [seeZ_of_nonneg _ h]; exact hg _ hs h
  have := spec.finite_pos
  have := spec.finite_neg
  have hn := neg_nonneg.mpr h
  have ha : ∀ x ∈ J, Arc (fun t => g t (-s * x)) :=
    fun _ hx => hg _ (delta_seg (High.neg hs) hx) (mul_nonneg hn hx.1)
  have hl : ∀ t ∈ delta, LiftsOn (fun x => g t (-s * x)) J :=
    fun _ ht => half_lifts (hf _ ht) (High.neg hs) hn
  simp only [see_minus _ h, eval_eq]
  exact .sub (arc_integralZ_finite ha hl) (arc_integralZ_finite ha hl)

end

section

variable [IntegrationTheory] [GenericTheory]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {f : K → B} {s : K}

public theorem eval_arc (hf : Arc f) (hs : s ∈ delta) :
    eval (fun t => f (s * t)) = f (-s) := by
  apply Cart.coord.injective
  funext i
  rw [coord_eval]
  exact full_eq (Cart.arc_iff.mp hf i) hs

theorem see_eq (hf : Arc f) (hs : s ∈ delta) : seeZ f s = f s := by
  rcases le_total 0 s with h|h
  · exact seeZ_of_nonneg _ h
  rw [see_minus _ h, eval_arc hf (High.neg hs), neg_neg]

theorem see_arc (hf : Arc (fun x => f (x ^ 2))) : Arc (seeZ f) := by
  refine Cart.arc_iff.mpr fun i => ?_
  simp only [coord_see]
  exact half_arc (Cart.arc_iff.mp hf i)

theorem see_price (hf : Arc (fun x => f (x ^ 2))) {p}
    (hp : ∀ x ∈ delta, 0 ≤ x → Price p (f x)) (hs : s ∈ delta) :
    Price p (seeZ f s) := by
  refine Cart.price_iff.mpr fun i => ?_
  rw [coord_see]
  exact half_price (Cart.arc_iff.mp hf i) (fun _ hx h => Cart.price_iff.mp (hp _ hx h) i) hs

theorem see_param {g : K → K → B} (hf : ∀ t ∈ delta, Arc (fun x => g t (x ^ 2)))
    (hg : ∀ x ∈ delta, 0 ≤ x → Arc (fun t => g t x)) (hs : s ∈ delta) :
    Arc (fun t => seeZ (g t) s) := by
  refine Cart.arc_iff.mpr fun i => ?_
  simp only [coord_see]
  exact half_arc_param (fun _ ht => Cart.arc_iff.mp (hf _ ht) i)
    (fun _ hx h => Cart.arc_iff.mp (hg _ hx h) i) hs

public theorem arc_scale {c} (hc : 0 ≤ c) (hf : Arc (fun t => f (c * t ^ 2))) :
    Arc (fun t => seeZ f (c * t)) := by
  simp only [see_scale _ hc]; exact see_arc hf

public theorem arc_scale_param {f : K → K → B} {c} (hc : 0 ≤ c) (hs : s ∈ delta)
    (hf : ∀ t ∈ delta, Arc (fun u => f t (c * u ^ 2)))
    (hg : ∀ u ∈ delta, Arc (fun t => f t (c * u ^ 2))) :
    Arc (fun t => seeZ (f t) (c * s)) := by
  simp only [see_scale _ hc]
  refine see_param hf (fun x hx h => ?_) hs
  have : x.sqrt ∈ delta := by
    show High 0 _
    simpa only [zero_div] using (High.sqrt hx)
  simpa only [K.sq_sqrt h] using hg x.sqrt this

end

/-! ### Retracts and products -/

namespace Through

variable {X Y : Type} [Arcs X] [Arcs Y] {u : X → K → X} {v s : Set X}

public theorem retract {u' : Y → K → Y} {v' s' : Set Y} (h : Through u v s)
    (i : Y → X) (j : X → Y) (hi : Hol i v') (hj : Hol j v)
    (mi : MapsTo i v' v) (mi' : MapsTo i (v' ∩ s') s)
    (mj : MapsTo j v v') (mj' : MapsTo j (v ∩ s) s')
    (ji : ∀ x ∈ v', j (i x) = x) (e : ∀ x ∈ v', ∀ t ∈ J, u' x t = j (u (i x) t)) :
    Through u' v' s' := by
  have mm : MapsTo j (v ∩ s) (v' ∩ s') := fun _ hx => ⟨mj hx.1, mj' hx⟩
  have ee {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
      (f : Y → B) {x} (hx : x ∈ v') :
      extendZ u (fun y => f (j y)) (i x) = extendZ u' f x :=
    eval_congr fun _ ht => congrArg f (e x hx _ ht).symm
  refine ⟨fun x hx t ht => ?_, fun x hx t ht => ?_, ?_, ?_, ?_, ?_⟩
  · rw [e x hx t ht]
    exact mm (h.mem _ (mi hx) _ ht)
  · rw [e x hx.1 t ht, h.fix _ ⟨mi hx.1, mi' hx⟩ _ ht, ji _ hx.1]
  · exact fun hf => ((h.hol (hf.comp (hj.mono inter_subset_left) mm)).comp hi mi).congr
      fun _ hx => ee _ hx
  · exact fun hf _ hx => (ee _ hx).symm.trans
      ((h.eqOn (hf.comp hj mj) (mi hx)).trans (congrArg _ (ji _ hx)))
  · intro B _ _ _ _ _ f p hf hp x hx
    rw [← ee f hx]
    exact h.price (hf.comp (hj.mono inter_subset_left) mm) (fun _ hy => hp _ (mm hy)) _ (mi hx)
  · exact fun hf ha _ hx =>
      (h.arc (fun _ ht => (hf _ ht).comp (hj.mono inter_subset_left) mm)
        (fun _ hy => ha _ (mm hy)) _ (mi hx)).congr fun _ _ => ee _ hx

public theorem prepend [ArcTheory] (h : Through u v s) (w : Set Y) :
    Through (fun x : Y × X => fun t => (x.1, u x.2 t)) (w ×ˢ v) (univ ×ˢ s) where
  mem _ hx _ ht :=
    let hu := h.mem _ hx.2 _ ht
    ⟨⟨hx.1,hu.1⟩, mem_univ _, hu.2⟩
  fix _ hx _ ht := Prod.ext rfl (h.fix _ ⟨hx.1.2, hx.2.2⟩ _ ht)
  hol := by
    intro B _ _ _ _ _ f hf
    exact h.hol_param (f := Function.curry f) (hf.mono
      fun _ hx => ⟨⟨hx.1,hx.2.1⟩, mem_univ _, hx.2.2⟩)
  eqOn := fun hf _ hx => h.eqOn
    (hf.comp (.pair (.const _) .id) (fun _ hy => ⟨hx.1,hy⟩)) hx.2
  price := fun hf hp _ hx => h.price (hf.comp (.pair (.const _) .id)
    (fun _ hy => ⟨⟨hx.1,hy.1⟩, mem_univ _, hy.2⟩))
    (fun _ hy => hp _ ⟨⟨hx.1,hy.1⟩, mem_univ _, hy.2⟩) _ hx.2
  arc := fun hf ha _ hx => h.arc
    (fun _ ht => (hf _ ht).comp (.pair (.const _) .id) (fun _ hy =>
      ⟨⟨hx.1,hy.1⟩, mem_univ _, hy.2⟩))
    (fun _ hy => ha _ ⟨⟨hx.1,hy.1⟩, mem_univ _, hy.2⟩) _ hx.2

public theorem of_fix (hv : v ⊆ s) (e : ∀ x ∈ v, ∀ t ∈ J, u x t = x) :
    Through u v s := by
  have m : v ⊆ v ∩ s := fun _ hx => ⟨hx,hv hx⟩
  have ee {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
      (f : X → B) : EqOn (extendZ u f) f v :=
    fun _ hx => (eval_congr fun _ ht => congrArg f (e _ hx _ ht)).trans (eval_const _)
  exact {
    mem := fun x hx t ht => by rw [e x hx t ht]; exact m hx
    fix := fun _ hx => e _ hx.1
    hol := fun hf => (hf.mono m).congr (ee _).symm
    eqOn := fun _ => ee _
    price := fun _ hp _ hx => by rw [ee _ hx]; exact hp _ (m hx)
    arc := fun _ ha _ hx => (ha _ (m hx)).congr fun _ _ => (ee _ hx).symm
  }

end Through

/-! ### Half-line -/

public theorem lt_radius {x y : K} {r} (hx : High r x) (hy : Low r y) (h : 0 ≤ y) : x < y :=
  (le_abs_self _).trans_lt ((hx.abs_lt hy).trans_eq (abs_of_nonneg h))

theorem inward_pos {x : K} (hx : 0 ≤ x) (t) : inwardHalf x t = x := by
  rw [inwardHalf, max_eq_right hx, max_eq_left (neg_nonpos.mpr hx), mul_zero, add_zero]

theorem inward_neg {x : K} (hx : x ≤ 0) (t) : inwardHalf x t = -x * t := by
  rw [inwardHalf, max_eq_left hx, max_eq_right (neg_nonneg.mpr hx), zero_add, mul_comm]

theorem sq_arc {B : Type} [Arcs B] {f : K → B} (hf : Hol f (delta ∩ Ici 0)) :
    Arc (fun t => f (t ^ 2)) :=
  hf (.pow .id 2) (fun x hx => ⟨by
    show High 0 _
    simpa only [mul_zero] using High.pow hx (by decide : 0 < 2),
    sq_nonneg x⟩)

section

variable [GenericTheory] [IntegrationTheory] [ArcTheory]

theorem through_delta : Through inwardHalf delta (Ici 0) where
  mem x hx t ht := by
    rcases le_total 0 x with h|h
    · rw [inward_pos h]; exact ⟨hx,h⟩
    · rw [inward_neg h]
      exact ⟨delta_seg (High.neg hx) ht, mul_nonneg (neg_nonneg.mpr h) ht.1⟩
  fix _ hx _ _ := inward_pos hx.2 _
  hol := fun hf => (see_arc (sq_arc hf)).hol
  eqOn := fun hf _ hx => see_eq (hf .id (mapsTo_id _)) hx
  price := fun hf hp _ hx => see_price (sq_arc hf) (fun _ hy h => hp _ ⟨hy,h⟩) hx
  arc := fun hf ha _ hx => see_param (fun _ ht => sq_arc (hf _ ht))
    (fun _ hy h => ha _ ⟨hy,h⟩) hx

theorem through_half (r : ℝ) : Through inwardHalf (disc r 0) (Ici 0) := by
  have hr := mon_pos r
  have e (x) : x / mon r * mon r = x := div_mul_cancel₀ x hr.ne'
  refine through_delta.retract (fun x => x / mon r) (fun x => x * mon r) ?_
    (.mul .id (.const _)) ?_ (fun _ hx => div_nonneg hx.2 hr.le)
    ?_ (fun _ hx => mul_nonneg hx.2 hr.le) (fun _ _ => e _) ?_
  · simp only [div_eq_mul_inv]
    exact .mul .id (.const _)
  · intro x hx
    rw [mem_disc, sub_zero] at hx
    show High 0 _
    simpa only [sub_self] using hx.div (ExactPrice.mon r).low
  · intro x hx
    rw [mem_disc, sub_zero]
    simpa only [zero_add] using High.mul_price hx (Price.mon r)
  · intro x _ t _
    rcases le_total 0 x with h|h
    · rw [inward_pos h, inward_pos (div_nonneg h hr.le), e]
    · rw [inward_neg h, inward_neg (div_nonpos_of_nonpos_of_nonneg h hr.le),
        mul_right_comm _ t (mon r), neg_mul _ (mon r), e]

public theorem half (r : ℝ) : ThroughSet inwardHalf r (Ici 0) where
  through x hx := by
    change 0 ≤ x at hx
    change Through _ (disc r x) _
    by_cases h : High r x
    · rw [disc_eq (show x ∈ disc r 0 by rwa [mem_disc, sub_zero])]
      exact through_half r
    have m : disc r x ⊆ Ici 0 := by
      intro y hy
      show 0 ≤ y
      linarith only [lt_radius (mem_disc.mp hy).sub_symm h hx]
    exact Through.of_fix m fun _ hy _ _ => inward_pos (m hy) _
  lifts := .add (.max (.const _) LiftsOn.id.fst)
    (.mul LiftsOn.id.snd (.max (.const _) (.neg LiftsOn.id.fst)))

end

/-! ### Interval -/

public theorem inward_fix {a b x : K} (hx : x ∈ Icc a b) (t) :
    inwardIcc a b x t = x := by
  rw [inwardIcc, max_eq_right hx.1, min_eq_right hx.2,
    max_eq_left (sub_nonpos.mpr hx.1), max_eq_left (sub_nonpos.mpr hx.2),
    sub_self, mul_zero, add_zero]

theorem inward_flip {a b : K} (h : a ≤ b) (x t) :
    inwardIcc a b x t = - inwardIcc (-b) (-a) (-x) t := by
  unfold inwardIcc
  have n : Antitone (fun x : K => -x) := fun _ _ => neg_le_neg
  have m : Monotone (min b) := fun _ _ => min_le_min le_rfl
  rw [neg_sub_neg, neg_sub_neg, neg_sub_neg, neg_add, n.map_min, n.map_max, neg_neg,
    neg_neg, neg_neg, ← mul_neg, neg_sub, m.map_max, min_eq_right h]

public theorem lifts_inward_Icc (a b : K) : Lifts (Function.uncurry (inwardIcc a b)) :=
  LiftsOn.add (.min (.const _) (.max (.const _) LiftsOn.id.fst))
    (.mul LiftsOn.id.snd (.sub
      (.min (.const _) (.max (.const _) (.sub (.const _) LiftsOn.id.fst)))
      (.min (.const _) (.max (.const _) (.sub LiftsOn.id.fst (.const _))))))

variable [GenericTheory] [IntegrationTheory] [ArcTheory]

theorem through_lo {a b : K} {r} (hab : a ≤ b) (hl : Low r (b-a)) :
    Through (inwardIcc a b) (disc r a) (Icc a b) := by
  have w := sub_nonneg.mpr hab
  have bnd {x} (hx : x ∈ disc r a) : x ≤ b :=
    (sub_le_sub_iff_right _).mp (lt_radius (mem_disc.mp hx) hl w).le
  have m : MapsTo (fun x => a + x) (disc r 0) (disc r a) := fun _ hx =>
    add_mem_disc (by rwa [mem_disc, sub_zero] at hx)
  refine (through_half r).retract (fun x => x - a) (fun x => a + x)
    (.sub .id (.const _)) (.add (.const _) .id)
    ?_ (fun _ hx => sub_nonneg.mpr hx.2.1)
    m (fun _ hx => ⟨le_add_of_nonneg_right hx.2,bnd (m hx.1)⟩)
    (fun _ _ => add_sub_cancel ..) ?_
  · intro x hx
    rw [mem_disc, sub_zero]
    exact hx
  · intro x hx t _
    rw [inwardIcc, inwardHalf, min_eq_right (max_le hab (bnd hx)),
      min_eq_right (max_le w (lt_radius (mem_disc.mp hx).sub_symm hl w).le),
      max_eq_left (sub_nonpos.mpr (bnd hx)), min_eq_right w,
      sub_zero, neg_sub, ← add_assoc, add_max, add_zero, add_sub_cancel]

theorem through_hi {a b : K} {r} (hab : a ≤ b) (hl : Low r (b-a)) :
    Through (inwardIcc a b) (disc r b) (Icc a b) := by
  have md (c : K) : MapsTo (fun x => -x) (disc r c) (disc r (-c)) := by
    intro x hx
    rw [mem_disc, neg_sub_neg]
    exact (mem_disc.mp hx).sub_symm
  have mi (c d : K) : MapsTo (fun x => -x) (Icc c d) (Icc (-d) (-c)) :=
    fun _ hx => ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
  have mm := mi (-b) (-a)
  rw [neg_neg, neg_neg] at mm
  exact (through_lo (r:=r) (neg_le_neg hab) (by rwa [neg_sub_neg])).retract _ _
    (.neg .id) (.neg .id) (md _) (fun _ hx => mi _ _ hx.2)
    (by simpa only [neg_neg] using md (-b)) (fun _ hx => mm hx.2)
    (fun _ _ => neg_neg _) (fun _ _ _ _ => inward_flip hab _ _)

public theorem interval {a b : K} {r} (hab : a ≤ b) (hl : Low r (b-a)) :
    ThroughSet (inwardIcc a b) r (Icc a b) where
  lifts := (lifts_inward_Icc a b).mono (subset_univ _)
  through x hx := by
    change Through _ (disc r x) _
    by_cases ha : High r (x - a)
    · rw [disc_eq (mem_disc.mpr ha)]
      exact through_lo hab hl
    by_cases hb : High r (b - x)
    · rw [disc_eq (mem_disc.mpr hb.sub_symm)]
      exact through_hi hab hl
    have m : disc r x ⊆ Icc a b := fun _ hy =>
      ⟨(sub_le_sub_iff_left _).mp (lt_radius (mem_disc.mp hy).sub_symm ha
        (sub_nonneg.mpr hx.1)).le,
        (sub_le_sub_iff_right _).mp (lt_radius (mem_disc.mp hy) hb (sub_nonneg.mpr hx.2)).le⟩
    exact Through.of_fix m fun _ hy _ _ => inward_fix (m hy) _

end Seeley
end

section

/-! ### Tube radius coordinates -/

open Set ZoomCalc

namespace KmanRadial

@[expose] public section

variable [Zoom]

abbrev Plane := Fin 4 → K

def ρ (x : Plane) := krad (space x)

def unitVec (x : Plane) := (KSph.toSph (space x)).val

def point (x : Plane) (s : K) := vecT (x 0) (s • unitVec x)

def normal (x : Plane) := vecT (0 : K) (-unitVec x)

variable {x y : Plane} {s t : K} {r : ℝ}

theorem nonneg (x : Plane) : 0 ≤ ρ x := krad_nonneg _

theorem radius (x : Plane) (hs : 0 ≤ s) : ρ (point x s) = s := by
  rw [ρ, point, space_vecT, krad_smul, abs_of_nonneg hs, unitVec, KSph.krad_val, mul_one]

theorem unitVec_eq (hx : ρ x ≠ 0) : unitVec x = (ρ x)⁻¹ • space x :=
  KSph.val_toSph (mt krad_eq_zero.mpr hx)

theorem point_eq (hx : ρ x ≠ 0) (s : K) :
    point x s = vecT (x 0) ((s / ρ x) • space x) := by
  rw [point, unitVec_eq hx, smul_smul, div_eq_mul_inv]

theorem point_self (x : Plane) : point x (ρ x) = x := by
  rw [point, ρ, unitVec, KSph.krad_smul_toSph, vecT_space]

theorem point_add (x : Plane) (s t : K) :
    point x s + t • normal x = point x (s - t) := by
  unfold point normal
  funext i
  rw [sub_smul]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Pi.add_apply, Pi.smul_apply, vecT_zero, vecT_zero, vecT_zero, smul_zero, add_zero]
  · rw [Pi.add_apply, Pi.smul_apply, vecT_succ, vecT_succ, vecT_succ, Pi.neg_apply,
      smul_neg, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, sub_eq_add_neg]

theorem price_normal (x : Plane) : Price 0 (normal x) := by
  unfold normal
  refine price_pi_iff.mpr (Fin.cases ?_ (fun i => ?_))
  · exact Price.zero
  · rw [vecT_succ, unitVec]
    exact (KSph.exactPrice_val _).price.neg.apply i

theorem on_tube : x ∈ kTube ↔ ρ x ≤ 1 := by
  rw [← sq_le_sq₀ (nonneg x) zero_le_one, ρ, krad_sq, one_pow]
  rfl

theorem near_space (h : y ∈ disc r x) : space y ∈ disc r (space x) :=
  high_pi_iff.mpr (fun i => (mem_disc.mp h).apply i.succ)

theorem near_radius (h : y ∈ disc r x) : ρ y ∈ disc r (ρ x) :=
  let ⟨p,e,h⟩ := mem_disc.mp (near_space h)
  ⟨p,e,h.krad_sub⟩

theorem near_low (h : y ∈ disc r x) (hx : Low r (ρ x)) : Low r (ρ y) :=
  add_sub_cancel (ρ x) (ρ y) ▸ hx.add (mem_disc.mp (near_radius h))

theorem near_point (h : y ∈ disc r x) (hs : s ∈ disc r (ρ x)) : point y s ∈ disc r x := by
  have hp := ((mem_disc.mp (near_radius h)).sub_trans (mem_disc.mp hs).sub_symm).smul_price
    (price_normal y)
  rw [add_zero] at hp
  have hp' : _ ∈ disc r (point y (ρ y)) := add_mem_disc hp
  rw [point_add, point_self, sub_sub_cancel] at hp'
  exact disc_subset h hp'

section
variable {A : Type} {s : Set A} {f : A → K} {g : A → Fin 3 → K}

theorem hol_vec [Arcs A] (hf : Hol f s) (hg : Hol g s) :
    Hol (fun a => vecT (f a) (g a)) s := by
  refine hol_pi_iff.mpr (Fin.cases hf (fun i => ?_))
  simp only [vecT_succ]
  exact hg.apply i

theorem lifts_vec {R : Type} [Reps A R] (hf : LiftsOn f s) (hg : LiftsOn g s) :
    LiftsOn (fun a => vecT (f a) (g a)) s := by
  refine LiftsOn.pi (Fin.cases hf (fun i => ?_))
  simp only [vecT_succ]
  exact hg.apply i

end

theorem hol_space (s : Set Plane) : Hol space s :=
  hol_pi_iff.mpr fun i => Hol.id.apply i.succ

theorem lifts_space : Lifts (space : Plane → _) :=
  LiftsOn.pi fun i => LiftsOn.id.apply i.succ

theorem lifts_unitVec : LiftsOn unitVec {x | ρ x ≠ 0} :=
  (liftsOn_toSph.comp (lifts_space.restrict _) (fun _ hx => mt krad_eq_zero.mpr hx)).ksph_val

theorem lifts_normal : LiftsOn normal {x | ρ x ≠ 0} :=
  lifts_vec (.const _) lifts_unitVec.neg

theorem lifts_point (s : K) : LiftsOn (fun x => point x s) {x | ρ x ≠ 0} :=
  lifts_vec (LiftsOn.id.apply _) (.smul (.const _) lifts_unitVec)

variable [KGeom]

theorem lifts_radius : Lifts ρ := lifts_space.post (lifts_krad _)

theorem hol_radius (h : Low r (ρ x)) : Hol ρ (disc r x) :=
  ((regularZ_krad _ _).hol _ (low_krad_iff.mp h)).comp (hol_space _) fun _ hy => near_space hy

theorem hol_unitVec (h : Low r (ρ x)) : Hol unitVec (disc r x) :=
  ((regularZ_toSph _ _).hol _ (low_krad_iff.mp h)).comp (hol_space _) fun _ hy => near_space hy

theorem hol_point (h : Low r (ρ x)) (s : K) : Hol (fun x => point x s) (disc r x) :=
  hol_vec (Hol.id.apply _) (.smul (.const _) (hol_unitVec h))

theorem hol_normal (h : Low r (ρ x)) : Hol normal (disc r x) :=
  hol_vec (.const _) (hol_unitVec h).neg

end

end KmanRadial

namespace Seeley

open KmanRadial

/-! ### Shells, including balls -/

variable [Zoom] {a b : K}

def shell (a b : K) := {x | ρ x ∈ Icc a b}

theorem fix_shell {x} (hx : x ∈ shell a b) (t) : inwardShell a b x t = x := by
  change vecT _ ((inwardIcc a b (ρ x) t / ρ x) • _) = _
  rw [inward_fix hx]
  by_cases h : ρ x = 0
  · simpa only [h, krad_eq_zero.mp h, smul_zero] using vecT_space x
  · rw [div_self h, one_smul, vecT_space]

theorem shell_ball (h : 0 < b) (x t) :
    inwardShell 0 b x t =
      vecT (x 0) (((b - t * min b (max 0 (ρ x - b))) / max b (ρ x)) • space x) := by
  rcases le_total (ρ x) b with hx|hx
  · rw [fix_shell ⟨nonneg _,hx⟩, max_eq_left (sub_nonpos.mpr hx), min_eq_right h.le,
      mul_zero, sub_zero, max_eq_left hx, div_self h.ne', one_smul, vecT_space]
  · change vecT _ ((inwardIcc _ _ (ρ x) t / ρ x) • _) = _
    rw [inwardIcc, sub_zero, max_eq_right (nonneg _), min_eq_left hx,
      max_eq_left (sub_nonpos.mpr (nonneg _)), min_eq_right h.le, zero_sub, mul_neg,
      max_eq_right hx, ← sub_eq_add_neg]

theorem unit_ball : inwardShell 0 1 = inward := funext fun _ => funext fun _ =>
  shell_ball one_pos _ _

theorem tube_mem (x) {t} (ht : t ∈ Icc (0:K) 1) : inward x t ∈ kTube := by
  let c := min 1 (max 0 (ρ x - 1))
  let d := max 1 (ρ x)
  have hc : c ∈ Icc (0:K) 1 := ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩
  have lo := mul_nonneg ht.1 hc.1
  have hi : 0 ≤ 1 - t * c := sub_nonneg.mpr ((mul_le_of_le_one_left hc.1 ht.2).trans hc.2)
  have hd : 0 < d := lt_of_lt_of_le one_pos (le_max_left ..)
  rw [on_tube, ρ, inward, space_vecT, krad_smul]
  change |(1 - t * c) / d| * ρ x ≤ 1
  rw [abs_of_nonneg (div_nonneg hi hd.le), div_mul_eq_mul_div, div_le_one hd]
  exact (mul_le_of_le_one_left (nonneg x) (sub_le_self _ lo)).trans (le_max_right ..)

variable [KGeom] {r : ℝ}

theorem ball_lifts (h : 0 < b) : Lifts (Function.uncurry (inwardShell 0 b)) := by
  change Lifts (fun p : Plane × K => inwardShell 0 b p.1 p.2)
  simp only [shell_ball h]
  have r' : Lifts (fun p : Plane × K => ρ p.1) := LiftsOn.id.fst.post lifts_radius
  exact lifts_vec (LiftsOn.id.fst.apply _)
    (.smul (.div (.sub (.const _) (.mul LiftsOn.id.snd
      (.min (.const _) (.max (.const _) (.sub r' (.const _))))))
      (.max (.const _) r') (fun _ _ => (h.trans_le (le_max_left ..)).ne'))
      (LiftsOn.id.fst.post lifts_space))

omit [KGeom] in
theorem radius_low (ha : 0 ≤ a) (hl : Low r a) {x}
    (hx : x ∈ kThick r (shell a b)) : Low r (ρ x) := by
  obtain ⟨y,hy,m⟩ := hx
  exact near_low m (hl.of_abs_le ((abs_of_nonneg ha).trans_le (hy.1.trans (le_abs_self _))))

theorem shell_lifts (ha : 0 ≤ a) (hab : a < b) (ha' : a = 0 ∨ Low r a) (j : Set K) :
    LiftsOn (Function.uncurry (inwardShell a b)) (kThick r (shell a b) ×ˢ j) := by
  rcases ha' with rfl|hl
  · exact (ball_lifts hab).restrict _
  let s := kThick r (shell a b) ×ˢ j
  have r' : LiftsOn (fun p => ρ p.1) s := LiftsOn.id.fst.post lifts_radius
  have n' : LiftsOn (fun p => inwardIcc a b (ρ p.1) p.2) s :=
    (r'.pair LiftsOn.id.snd).post (lifts_inward_Icc a b)
  exact lifts_vec (LiftsOn.id.fst.apply _)
    (.smul (n'.div r' (fun _ hx => (radius_low ha hl hx.1).ne_zero))
      (LiftsOn.id.fst.post lifts_space))

variable [GenericTheory] [IntegrationTheory] [ArcTheory]

theorem through_shell (ha : 0 ≤ a) (hab : a ≤ b) (hl : Low r (b-a))
    (ha' : a = 0 ∨ Low r a) :
    ThroughSet (inwardShell a b) r (shell a b) where
  lifts := shell_lifts ha (lt_of_le_of_ne hab (Ne.symm (sub_ne_zero.mp hl.ne_zero))) ha' _
  through x hx := by
    by_cases h : High r (ρ x)
    · have ha0 := ha'.resolve_right (fun hlo => radius_low (b:=b) ha hlo ⟨_,hx,mem_kBall⟩ h)
      subst a
      rw [sub_zero] at hl
      have m : disc r x ⊆ shell 0 b := by
        intro y hy
        have hy' : High r (ρ y) := add_sub_cancel (ρ x) (ρ y) ▸
          h.add (mem_disc.mp (near_radius hy))
        exact ⟨nonneg _, (lt_radius hy' hl hab).le⟩
      exact Through.of_fix m fun _ hy _ _ => fix_shell (m hy) _
    have h₁ := (interval hab hl).through (ρ x) hx
    refine (h₁.prepend (disc r x)).retract (fun y => (y, ρ y))
      (fun p => point p.1 p.2) (.pair .id (hol_radius h)) ?_
      (fun _ hy => ⟨hy,near_radius hy⟩) (fun _ hy => ⟨mem_univ _,hy.2⟩)
      (fun _ hp => near_point hp.1 hp.2) ?_ (fun _ _ => point_self _) ?_
    · exact hol_vec (Hol.id.fst.apply _) (.smul Hol.id.snd
        ((hol_unitVec h).comp Hol.id.fst fun _ hp => hp.1))
    · intro p hp
      have k : p.2 ∈ Icc a b := hp.2.2
      change ρ (point p.1 p.2) ∈ Icc a b
      rw [radius _ (ha.trans k.1)]
      exact k
    · intro y hy t _
      exact (point_eq (near_low hy h).ne_zero _).symm

theorem tube (hr : 0 ≤ r) : ThroughSet inward r kTube := by
  have e : shell 0 1 = kTube := Set.ext fun x =>
    (and_iff_right (nonneg x)).trans on_tube.symm
  rw [← unit_ball, ← e]
  exact through_shell le_rfl zero_le_one
    (by rw [sub_zero]; exact ExactPrice.one.low.mono hr) (.inl rfl)

/-! ### Stereographic transfer -/

omit [KGeom] [GenericTheory] [IntegrationTheory] [ArcTheory] in
public theorem ThroughSet.retract {X Y R S : Type}
    [Arcs X] [KClose X] [Reps X R] [Arcs Y] [KClose Y] [Reps Y S]
    {u : X → K → X} {s : Set X} {v : Set Y} {i : Y → X} {j : X → Y}
    (h : ThroughSet u r s) (hr : 0 ≤ r)
    (hi : TightZ i v) (hj : TightZ j s) (mi : MapsTo i v s) (mj : MapsTo j s v)
    (ji : ∀ y ∈ kThick r v, j (i y) = y) :
    ThroughSet (fun y t => j (u (i y) t)) r v where
  through y hy := by
    have m := hj.mapsTo hr _ (mi hy)
    rw [ji y (subset_kThick hy)] at m
    exact (h.through _ (mi hy)).retract i j
      ((hi.regularZ hr).hol _ hy) ((hj.regularZ hr).hol _ (mi hy))
      (hi.mapsTo hr _ hy) (fun _ hx => mi hx.2) m (fun _ hx => mj hx.2)
      (fun _ hx => ji _ ⟨_,hy,hx⟩) (fun _ _ _ _ => rfl)
  lifts := (hj.regularZ hr).lifts.comp
    (h.lifts.comp (((hi.regularZ hr).lifts.comp LiftsOn.id.fst
      (fun _ hp => hp.1)).pair LiftsOn.id.snd) (fun _ hp => ⟨hi.thick_maps hr mi hp.1,hp.2⟩))
    (fun _ hp => subset_kThick (h.mem _ (hi.thick_maps hr mi hp.1) _ hp.2))

theorem esu (hr : 0 ≤ r) : ThroughSet inwardESU r KESU.half :=
  (tube hr).retract hr tightZ_kesu_stereo tightZ_kesu_unstereo
    KESU.mapsTo_stereo KESU.mapsTo_unstereo (fun _ => KESU.unstereo_stereo_thick hr)

theorem sphere (hr : 0 ≤ r) : ThroughSet inwardS3 r KS3.half :=
  (esu hr).retract hr (.pair (.const 0) .id) TightZ.id.snd (fun _ => id) (fun _ => id)
    (fun _ _ => rfl)

end Seeley

namespace KmanCalc

variable [KGeom] [GenericTheory] [IntegrationTheory] [ArcTheory]

public theorem seeGeometry : KSeeGeometry where
  seeley_spec := Seeley.spec
  lifts_inward := Seeley.unit_ball ▸ Seeley.ball_lifts one_pos
  inward_mem := Seeley.tube_mem
  inward_mem_disc := fun hr hx hy ht => (((Seeley.tube hr).through _ hx).mem _ hy _ ht).1

public theorem see : KSee where
  seeley_eval_arc := Seeley.eval_arc
  arc_seeZ := Seeley.arc_scale
  arc_seeZ_param := Seeley.arc_scale_param
  throughSet_half := Seeley.half
  throughSet_Icc := Seeley.interval
  throughSet_tube := Seeley.tube
  throughSet_kesu := Seeley.esu
  throughSet_ks3 := Seeley.sphere

public theorem shell : KShellTheory where
  throughSet_shell := Seeley.through_shell

end KmanCalc

end

/-!
## Division through the wall

Proof at full isotropic width. Away from the wall invertibility is uniform
on a disc up to the width cost. Near the wall (disc hits wall), factor the
defining function into radial depth times a harmless unit. Thus peeling is
a divided difference along the radial segment. This gives both holomorphy
and sharp cost via line analytic calculus. For joint liftability we also
give the divided difference via integral of a derivative, allowing gluing
over a detectable cover. Continuation ensures bounds/parameters only need
to be given on the closed tube.

Contains assembly of the zoom manifold calculus.
-/

section
namespace KmanCalc

open KmanRadial ZoomCalc Set

variable [Zoom] {r p : ℝ}

namespace Division

/-! ### Geometry -/

def d (x : Plane) := 1 - ρ x

def c (x : Plane) := (1 + ρ x ^ 2) / (1 + ρ x)

variable {x y : Plane}

lemma z_eq (x) : kZ x = 2 / (1 + ρ x ^ 2) - 1 := by rw [ρ, krad_sq]; rfl

lemma z_factor (x) : kZ x * c x = d x := by
  rw [z_eq, d, c]
  have := nonneg x
  field_simp
  ring

lemma c_pos (x) : 0 < c x := by
  have := nonneg x
  unfold c
  positivity

lemma z_zero : kZ x = 0 ↔ d x = 0 := by
  rw [← z_factor, mul_eq_zero, or_iff_left (c_pos x).ne']

lemma dz : d x = 0 ↔ ρ x = 1 := sub_eq_zero.trans eq_comm

lemma exactDenom (hx : Price 0 (ρ x)) : ExactPrice 0 (1 + ρ x) :=
  ⟨Price.one.add hx, ExactPrice.one.low.of_abs_le
    ((abs_one).trans_le ((le_add_of_nonneg_right (nonneg x)).trans (le_abs_self _)))⟩

lemma price_c (hx : Price 0 (ρ x)) : Price 0 (c x) := by
  have hs : Price 0 (ρ x ^ 2) := by simpa only [mul_zero] using hx.pow 2
  exact ((Price.one.add hs).div (exactDenom hx).low).mono (sub_zero _).ge

structure Wall (r : ℝ) (x : Plane) : Prop where
  nonneg : 0 ≤ r
  high : High r (d x)

namespace Wall

lemma center (h : Wall r x) (hy : y ∈ disc r x) : Wall r y :=
  ⟨h.nonneg, h.high.sub_trans (mem_disc.mp (near_radius hy)).sub_symm⟩

lemma space (h : Wall r x) : ExactPrice 0 (ρ x) :=
  add_sub_cancel (1 : K) (ρ x) ▸ ExactPrice.one.add (h.high.mono h.nonneg).sub_symm

lemma low (h : Wall r x) : Low r (ρ x) := h.space.low.mono h.nonneg

lemma point_mem (h : Wall r x) : point x 1 ∈ disc r x := near_point mem_disc_self h.high

def step (r : ℝ) (x : Plane) := d x / mon r

lemma step_mem (h : Wall r x) : step r x ∈ delta := by
  show High 0 _
  simpa only [sub_self, step] using h.high.div (ExactPrice.mon r).low

def stepDir (r : ℝ) (x : Plane) := mon r • normal x

lemma dir_price : Price r (stepDir r x) := by
  simpa only [add_zero, stepDir] using (Price.mon r).smul (price_normal x)

end Wall

/-! ### Peel as a divided difference -/

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B]
variable {f g : Plane → B}

lemma peel (x) (hf : f (point x 1) = 0) :
    kPeel f x = c x • slopeZ f (point x 1) (normal x) (d x) := by
  rw [kPeel]
  by_cases hz : kZ x = 0
  · have hd := z_zero.mp hz
    have h := dz.mp hd
    have hc : c x = 1 := by rw [c, h]; norm_num
    rw [ite_eq_left hz, hd, slopeZ_zero, hc, one_smul, ← h, point_self,
      normal, unitVec_eq (h ▸ one_ne_zero), h, inv_one, one_smul]
  · have hd : d x ≠ 0 := mt z_zero.mpr hz
    rw [ite_eq_right hz, slopeZ_of_ne _ _ _ hd, point_add, hf, sub_zero,
      show 1 - d x = ρ x from sub_sub_cancel .., point_self,
      smul_smul, ← z_factor, mul_inv_rev, mul_inv_cancel_left₀ (c_pos x).ne']

variable [Arcs B] [Cart B]

section

variable [ArcTheory]

namespace Wall

omit [Module K B] [Prices B] [Arcs B] [Cart B] [ArcTheory] in
lemma root_zero (h : Wall r x) (hf : ∀ y ∈ disc r x, kZ y = 0 → f y = 0) :
    f (point x 1) = 0 :=
  hf _ h.point_mem (z_zero.mpr (dz.mpr (radius _ zero_le_one)))

lemma scaled (h : Wall r x) (hf : Hol f (disc r x))
    (hz : ∀ y ∈ disc r x, kZ y = 0 → f y = 0) :
    kPeel f x = c x • (mon r)⁻¹ • slopeZ f (point x 1) (stepDir r x) (step r x) := by
  rw [peel _ (h.root_zero hz),
    (hf.at_disc h.point_mem).slope_scale _ (mon_pos r).ne']
  rfl

lemma price (h : Wall r x) (hf : Hol f (disc r x))
    (hz : ∀ y ∈ disc r x, kZ y = 0 → f y = 0)
    (hp : ∀ y ∈ disc r x, Price p (f y)) :
    Price (p-r) (kPeel f x) := by
  have hv : Price r (stepDir r x) := dir_price
  have h' := ((hf.center h.point_mem).line hv).price_shift
    (fun _ ht => hp _ (disc_subset h.point_mem (mapsTo_line_disc _ hv ht))) _ h.step_mem
  rw [h.scaled hf hz, slopeZ_eq_shiftZ]
  exact ((price_c h.space.price).smul ((ExactPrice.mon r).low.inv.smul h')).mono (by linarith)

lemma hol [KGeom] (h : Wall r x) (hf : Hol f (disc r x))
    (hz : ∀ y ∈ disc r x, kZ y = 0 → f y = 0) :
    Hol (kPeel f) (disc r x) := by
  have hρ := hol_radius h.low
  have hc : Hol c (disc r x) := ((Hol.const _).add (hρ.pow 2)).div
    ((Hol.const _).add hρ) (fun _ hy => exactDenom (h.center hy).space.price)
  have hs : Hol (step r) (disc r x) :=
    ((Hol.const _).sub hρ).div (.const _) (fun _ _ => ExactPrice.mon r)
  have hv : Hol (stepDir r) (disc r x) := .smul (.const _) (hol_normal h.low)
  have ht := hf.hol_slopeZ.comp ((hol_point h.low 1).pair (hv.pair hs)) fun _ hy =>
    ⟨disc_subset hy (h.center hy).point_mem, dir_price, (h.center hy).step_mem⟩
  exact (hc.smul ((Hol.const (mon r)⁻¹).smul ht)).congr fun _ hy =>
    ((h.center hy).scaled (hf.center hy) (fun _ hu => hz _ (disc_subset hy hu))).symm

end Wall

variable [KGeom]

omit [ArcTheory] in
lemma near_z (hr : 0 ≤ r) (hx : x ∈ kTube) (hy : y ∈ disc r x) :
    High r (kZ y - kZ x) :=
  tightZ_kZ.mapsTo hr _ hx hy

omit [ArcTheory] in
lemma wall (hr : 0 ≤ r) (hx : x ∈ kTube) (hz : High r (kZ x)) : Wall r x := by
  refine ⟨hr, ?_⟩
  rw [← z_factor]
  simpa only [add_zero] using hz.mul_price (price_c (price_kTube hx).krad)

omit [ArcTheory] in
lemma exact_z (hr : 0 ≤ r) (hx : x ∈ kTube) (hz : Low r (kZ x)) :
    ∃ p ≤ r, ∀ y ∈ disc r x, ExactPrice p (kZ y) := by
  obtain ⟨p,h⟩ := exists_exact hz.ne_zero
  have e := h.price.le hz
  exact ⟨p,e, fun _ hy => add_sub_cancel (kZ x) (kZ _) ▸ h.add ((near_z hr hx hy).mono e)⟩

lemma hol (hr : 0 ≤ r) (hx : x ∈ kTube) (hf : Hol f (disc r x))
    (hz : ∀ y ∈ disc r x, kZ y = 0 → f y = 0) :
    Hol (kPeel f) (disc r x) := by
  by_cases h : High r (kZ x)
  · exact (wall hr hx h).hol hf hz
  obtain ⟨_,_,he⟩ := exact_z hr hx h
  exact ((((tightZ_kZ.regularZ hr).hol _ hx).inv he).smul hf).congr
    fun _ hy => by rw [kPeel, ite_eq_right (he _ hy).ne_zero]

lemma price [KSee] (hr : 0 ≤ r) (hx : x ∈ kTube) (hf : Hol f (disc r x))
    (hz : ∀ y ∈ disc r x, kZ y = 0 → f y = 0)
    (hp : ∀ y ∈ disc r x ∩ kTube, Price p (f y)) :
    ∀ y ∈ disc r x, Price (p-r) (kPeel f y) := by
  have hp' := ((throughSet_tube hr).through x hx).price_of hf hp
  intro y hy
  by_cases h : High r (kZ x)
  · exact ((wall hr hx h).center hy).price (hf.center hy)
      (fun _ hu => hz _ (disc_subset hy hu)) (fun _ hu => hp' _ (disc_subset hy hu))
  obtain ⟨q,hq,he⟩ := exact_z hr hx h
  rw [kPeel, ite_eq_right (he _ hy).ne_zero]
  exact ((he _ hy).low.inv.smul (hp' _ hy)).mono (by linarith)

omit [KGeom] in
/-- Cancellation across the zero set by continuity along an inward line. -/
lemma cancel (hf : Hol f (disc r x)) (hg : Hol g (disc r x))
    (he : ∀ y ∈ disc r x, kZ y • f y = kZ y • g y) :
    EqOn f g (disc r x) := by
  have off (y) (hy : y ∈ disc r x) (h : kZ y ≠ 0) : f y = g y :=
    smul_right_injective B h (he y hy)
  intro y hy
  by_cases h : kZ y = 0
  · have hm := (limZ_line y (normal y)).mono puncturedZ_le
    refine LimZ.uniq ((hm.cont (hf.at_disc hy).contAtZ).congr ?_) (hm.cont (hg.at_disc hy).contAtZ)
    filter_upwards [hm.tendsto (disc_mem_nhdsZ r),
      puncturedZ_le (disc_mem_nhdsZ 0), eventually_ne_puncturedZ] with t hm' ht ht'
    refine off _ (disc_subset hy hm') ?_
    have ht₀ : High 0 t := by simpa only [sub_zero] using mem_disc.mp ht
    have ht₁ : t < 1 := Seeley.lt_radius ht₀ ExactPrice.one.low zero_le_one
    have hρ := dz.mp (z_zero.mp h)
    have e : y + t • normal y = point y (1 - t) := by
      rw [← hρ, ← point_add, point_self]
    rw [e, Ne, z_zero, dz, radius _ (sub_nonneg.mpr ht₁.le)]
    exact fun e => ht' (by linarith)
  · exact off _ hy h

lemma unique (hr : 0 ≤ r) (hx : x ∈ kTube) (hg : Hol g (disc r x))
    (he : ∀ y ∈ disc r x, kZ y • g y = f y) :
    EqOn (kPeel f) g (disc r x) := by
  have hf := ((((tightZ_kZ.regularZ hr).hol _ hx).smul hg).congr (g := f) he)
  have hz : ∀ y ∈ disc r x, kZ y = 0 → f y = 0 := by
    intro y hy h
    rw [← he y hy, h, zero_smul]
  exact cancel (hol hr hx hf hz) hg
    fun _ hy => (smul_kPeel (hz _ hy)).trans (he _ hy).symm

omit [KGeom] in
lemma param [KSee] (hr : 0 ≤ r) (hx : x ∈ kTube) {f : K → Plane → B}
    (hf : ∀ t ∈ delta, Hol (f t) (disc r x))
    (ha : ∀ y ∈ disc r x ∩ kTube, Arc fun t => f t y) :
    ∀ y ∈ disc r x, Arc fun t => kPeel (f t) y := by
  have ha' := ((throughSet_tube hr).through x hx).arc_of hf ha
  intro y hy
  by_cases h : kZ y = 0
  · simp only [kPeel, ite_eq_left h]
    exact arc_difZ_param hf ha' hy _
  · simp only [kPeel, ite_eq_right h]
    exact .smul (.const _) (ha' _ hy)

end

/-! ### Family of slopes via integration -/

section

variable [ArcTheory] [IntegrationTheory]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

local notation "J" => uIcc (0 : K) 1

lemma slope_integral {f : A → B} {x v : A} {d : K}
    (hh : ∀ t ∈ J, HolAt f (x + t • d • v))
    (hf : LiftsOn (fun t => f (x + t • d • v)) J)
    (hg : LiftsOn (fun t => difZ f (x + t • d • v) v) J) :
    (∫ᶻ t, difZ f (x + t • d • v) v ∂(unitZ : MeasureZ K)) = slopeZ f x v d := by
  by_cases hd : d = 0
  · simp only [hd, zero_smul, smul_zero, add_zero, unitZ_const, slopeZ_zero]
  have e := integralZ_eq_sub hf ((LiftsOn.const d).smul hg) (by
    intro t ht
    have h := hh t (uIoo_subset_uIcc_self ht)
    have g : HasDifZ (fun t => x + t • d • v) t 1 (d • v) :=
      ((HasDifZ.const _).add (HasDifZ.id.smul (.const _))).congr_value (by simp)
    exact (g.comp h).congr_value (h.difZ_dir_smul _ _))
  rw [integralZ_smul, one_smul, zero_smul, add_zero, ← smul_slopeZ] at e
  exact smul_right_injective _ hd e

variable [TransferTheory] [FilterTheory] [GenericTheory]
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {P T : Type} [Reps P T] {s : Set P}

public theorem lifts_slope_family {f : P → A → B} {x v : P → A} {d : P → K}
    (hf : LiftsOn (Function.uncurry f) {z | z.1 ∈ s ∧ z.2 ∈ disc r (x z.1)})
    (hh : ∀ i ∈ s, Hol (f i) (disc r (x i)))
    (hx : LiftsOn x s) (hv : LiftsOn v s) (hd : LiftsOn d s)
    (hm : ∀ i ∈ s, x i + d i • v i ∈ disc r (x i)) :
    LiftsOn (fun i => slopeZ (f i) (x i) (v i) (d i)) s := by
  have m (i) (hi : i ∈ s) (t) (ht : t ∈ J) : x i + t • d i • v i ∈ disc r (x i) := by
    rw [uIcc_of_le zero_le_one] at ht
    have h := mem_disc.mp (hm i hi)
    rw [add_sub_cancel_left] at h
    exact add_mem_disc (by simpa only [zero_add] using (Price.one.of_le ht.1 ht.2).smul_high h)
  have la : LiftsOn (fun z => x z.1 + z.2 • d z.1 • v z.1) (s ×ˢ J) :=
    (hx.comp LiftsOn.id.fst (fun _ hi => hi.1)).add
      (LiftsOn.id.snd.smul ((hd.smul hv).comp LiftsOn.id.fst (fun _ hi => hi.1)))
  let g i (t : K) := difZ (f i) (x i + t • d i • v i) (v i)
  have lg : LiftsOn (Function.uncurry g) (s ×ˢ J) :=
    LiftsOn.difZ_family (f := fun z => f z.1)
      (hf.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd)
        (fun _ hz => ⟨hz.1.1, disc_subset (m _ hz.1.1 _ hz.1.2) hz.2⟩))
      (fun _ hz => (hh _ hz.1).center (m _ hz.1 _ hz.2)) la
      (hv.comp LiftsOn.id.fst (fun _ hz => hz.1))
  have li : LiftsOn (fun i => integralZ unitZ (g i)) s :=
    LiftsOn.integralZ_finite (by rw [unitZ_set_k, ← uIcc_of_le zero_le_one]; exact lg)
  refine li.congr fun i hi =>
    slope_integral (fun _ ht => (hh i hi).at_disc (m i hi _ ht)) ?_
      (lg.comp (.pair (.const i) .id) fun _ ht => ⟨hi,ht⟩)
  exact hf.comp (.pair (.const i) (la.comp (.pair (.const i) .id) fun _ ht => ⟨hi,ht⟩))
    fun _ ht => ⟨hi,m i hi _ ht⟩

end

/-! ### Joint lifting -/

variable [KGeom]

lemma lifts_c : Lifts c :=
  ((LiftsOn.const _).add (LiftsOn.pow lifts_radius 2)).div
    (.add (.const _) lifts_radius) fun x _ => (add_pos_of_pos_of_nonneg one_pos (nonneg x)).ne'

lemma lifts_z : Lifts kZ := by
  simp_rw [show kZ = _ from funext z_eq]
  exact .sub (.div (.const _) (.add (.const _) (.pow lifts_radius _))
    fun _ _ => by positivity) (.const _)

variable [ArcTheory] [IntegrationTheory] [TransferTheory] [FilterTheory] [GenericTheory]
  {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  {A R : Type} [Reps A R] {s : Set (A × Plane)}

lemma lifts {f : A → Plane → B} (hr : 0 ≤ r)
    (hw : ∀ a x, (a,x) ∈ s → ∀ y ∈ disc r x, (a,y) ∈ s)
    (hh : ∀ a x, (a,x) ∈ s → Hol (f a) (disc r x))
    (hf : LiftsOn (Function.uncurry f) s)
    (hz : ∀ a x, (a,x) ∈ s → kZ x = 0 → f a x = 0) :
    LiftsOn (fun z => kPeel (f z.1) z.2) s := by
  have hd : LiftsOn (fun z => d z.2) s := .sub (.const _) (LiftsOn.id.snd.post lifts_radius)
  have h : LiftsOn (fun z => kZ z.2) s := LiftsOn.id.snd.post lifts_z
  refine LiftsOn.glue₂ (.neK h (.const 0)) (.highK hd r) ?_ ?_ ?_
  · intro z _
    by_cases e : kZ z.2 = 0
    · exact .inr (by rw [z_zero.mp e]; exact High.zero)
    · exact .inl e
  · have m : {z ∈ s | kZ z.2 ≠ 0} ⊆ s := fun _ hz => hz.1
    exact (((h.mono m).inv (fun _ hz => hz.2)).smul (hf.mono m)).congr
      fun _ hz => by rw [kPeel, ite_eq_right hz.2]; rfl
  · let u := {z ∈ s | High r (d z.2)}
    have w {z} (hu : z ∈ u) : Wall r z.2 := ⟨hr,hu.2⟩
    have m : MapsTo Prod.snd u {x | ρ x ≠ 0} := fun _ hu => (w hu).low.ne_zero
    have hl := lifts_slope_family (r:=r) (f:=fun z => f z.1)
      (hf.comp (.pair LiftsOn.id.fst.fst LiftsOn.id.snd)
        (fun _ hu => hw _ _ hu.1.1 _ (disc_subset (w hu.1).point_mem hu.2)))
      (fun _ hu => (hh _ _ hu.1).center (w hu).point_mem)
      ((lifts_point 1).comp LiftsOn.id.snd m)
      (lifts_normal.comp LiftsOn.id.snd m)
      (hd.mono (fun _ hu => hu.1)) (by
        intro z hu
        rw [point_add, d, sub_sub_cancel, point_self]
        exact (mem_disc.mp (w hu).point_mem).sub_symm)
    exact ((LiftsOn.id.snd.post lifts_c).smul hl).congr fun z hu =>
      (peel _ ((w hu).root_zero fun _ hy => hz _ _ (hw _ _ hu.1 _ hy))).symm

end Division
end KmanCalc
end

/-! ### Assembly -/

section
namespace KmanCalc

open ZoomCalc

public theorem makePeel [KGeom] [KSee] [ArcTheory] : KPeel where
  hol_kPeel := Division.hol
  kPeel_unique := Division.unique
  price_kPeel := Division.price
  arc_kPeel_param := fun hr hx h => Division.param hr hx h

public theorem makePeelLift [KGeom] [ArcTheory] [IntegrationTheory] [GenericTheory]
    [TransferTheory] [FilterTheory] : KPeelLift where
  liftsOn_kPeel := Division.lifts

public theorem makeTheory [KGeom] [KSphCalc] [KSphLift] [KCartDiff]
    [KSeeGeometry] [KSee] [KPeel] [KPeelLift] : KmanTheory := by
  constructor <;> assumption

end KmanCalc
end

public section

/- The projection instances from the bundled contract are useful for
ordinary TI. For assembly use the dedicated tactic; it sees only the
scoped providers (avoid simply opening the scope, which can introduce
TI cycles). -/

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.KmanCalc.geom
  SmoothBranching.ADS.KmanCalc.sphCalc
  SmoothBranching.ADS.KmanCalc.sphLift
  SmoothBranching.ADS.KmanCalc.cart
  SmoothBranching.ADS.KmanCalc.seeGeometry
  SmoothBranching.ADS.KmanCalc.see
  SmoothBranching.ADS.KmanCalc.makePeel
  SmoothBranching.ADS.KmanCalc.makePeelLift
  SmoothBranching.ADS.KmanCalc.makeTheory
  SmoothBranching.ADS.KmanCalc.shell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
