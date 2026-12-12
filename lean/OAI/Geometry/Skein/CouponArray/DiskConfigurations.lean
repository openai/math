import OAI.Geometry.Skein.CouponArray.PartialPlacements
import OAI.Geometry.Skein.FramedFamily.FramedPoints

/-!
Product scaling carries a marked disk configuration into a cylinder with empty exterior.
-/

namespace OAI.Geometry.Skein.CouponArray.Diagram

noncomputable section

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
open scoped Classical

open TangleCategory

abbrev smoothPlane := TangleCategory.Euclidean 2

abbrev BoxCoordinates := Plane × ℝ

abbrev smoothBox := smoothPlane.prod R

abbrev DiskFrame := Plane → Plane →L[ℝ] Plane

abbrev WireFrame := BoxCoordinates → BoxCoordinates →L[ℝ] Plane

structure ProductScale where
  horizontal : Homothety Plane
  vertical : Homothety ℝ

variable {k l : ℕ} {A : OpenManifold k} {B : OpenManifold l}

def framePullback (g : A.X → B.X) : Frame B →+ Frame A where
  toFun := pullFrame A g
  map_zero' := rfl
  map_add' _ _ := rfl

lemma isLocalDiffeomorph_scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (e : Module.finrank ℝ E = k) (a : Homothety E) (x : E) :
    LocalDiffeoAt (.self E e) (.self E e) a.f x := by
  apply SmoothAt.localDiffeoAt_inj (show SmoothAt (.self E e) (.self E e) a.f x from a.smoothAt x) _
    rfl
  change Injective (derivAt (vec E) (vec E) a.f x)
  rw [a.d_eq]
  exact fun _ _ h => smul_right_injective E a.pos.ne' h

namespace ProductScale

variable (a b : ProductScale)

lemma ext {a b : ProductScale} (h : a.horizontal = b.horizontal) (v : a.vertical = b.vertical) :
    a = b := by
  cases a; cases b; cases h; cases v; rfl

instance : Group ProductScale where
  one := ⟨1, 1⟩
  mul a b := ⟨a.horizontal*b.horizontal, a.vertical*b.vertical⟩
  inv a := ⟨a.horizontal⁻¹, a.vertical⁻¹⟩
  one_mul _ := ext (one_mul _) (one_mul _)
  mul_one _ := ext (mul_one _) (mul_one _)
  mul_assoc _ _ _ := ext (mul_assoc ..) (mul_assoc ..)
  inv_mul_cancel _ := ext (inv_mul_cancel _) (inv_mul_cancel _)

def f (x : BoxCoordinates) : BoxCoordinates := (a.horizontal.f x.1, a.vertical.f x.2)

lemma one_f (x : BoxCoordinates) : (1 : ProductScale).f x = x :=
  Prod.ext (Homothety.one_f _) (Homothety.one_f _)

lemma mul_f (x : BoxCoordinates) : (a*b).f x = a.f (b.f x) :=
  Prod.ext (a.horizontal.mul_f ..) (a.vertical.mul_f ..)

lemma f_inv (x : BoxCoordinates) : a.f (a⁻¹.f x) = x := by rw [← mul_f, mul_inv_cancel, one_f]

lemma inv_cancel (x : BoxCoordinates) : a⁻¹.f (a.f x) = x := by rw [← mul_f, inv_mul_cancel, one_f]

lemma isLocalDiffeomorph (x : BoxCoordinates) : LocalDiffeoAt smoothBox smoothBox a.f x :=
  (isLocalDiffeomorph_scale smoothPlane.atlas.dim a.horizontal x.1).prod
    (isLocalDiffeomorph_scale R.atlas.dim a.vertical x.2)

def body : Set BoxCoordinates := a.horizontal.closedBall ×ˢ a.vertical.closedBall

lemma body_mul (x : BoxCoordinates) : x ∈ (a*b).body ↔ a⁻¹.f x ∈ b.body :=
  and_congr (a.horizontal.closedBall_mul ..) (a.vertical.closedBall_mul ..)

def push : WireFrame →+ WireFrame :=
  framePullback (A := smoothBox) (B := smoothBox) a⁻¹.f

lemma push_one (t : WireFrame) : (1 : ProductScale).push t = t := by
  change pullFrame smoothBox (B := smoothBox) _ t = _
  rw [inv_one, show (1 : ProductScale).f = id from funext one_f]
  exact pullFrame_id _

lemma push_mul (t : WireFrame) : (a*b).push t = a.push (b.push t) := by
  funext x
  refine Eq.trans ?_ ((a⁻¹.isLocalDiffeomorph x).smoothAt.pullFrame_comp
      (b⁻¹.isLocalDiffeomorph _).smoothAt t).symm
  have e : (a*b)⁻¹.f = b⁻¹.f ∘ a⁻¹.f := by rw [mul_inv_rev]; exact funext (mul_f _ _)
  exact congrArg (fun f => pullFrame smoothBox (B := smoothBox) f t x) e

lemma cancel {t u : WireFrame} {x : BoxCoordinates} :
    a.push t x = a.push u x ↔ t (a⁻¹.f x) = u (a⁻¹.f x) :=
  (a⁻¹.isLocalDiffeomorph x).cancel

lemma push_eq_zero_iff {t : WireFrame} {x : BoxCoordinates} :
    a.push t x = 0 ↔ t (a⁻¹.f x) = 0 :=
  a.cancel (u := 0)

end ProductScale

lemma isLocalDiffeomorph_Y (a : Homothety Plane) (x : Plane) :
    LocalDiffeoAt smoothPlane smoothPlane a.f x :=
  isLocalDiffeomorph_scale smoothPlane.atlas.dim a x

def pushMark (a : Homothety Plane) : DiskFrame →+ DiskFrame :=
  framePullback (A := smoothPlane) (B := smoothPlane) a⁻¹.f

lemma pushMark_one (w : DiskFrame) : pushMark 1 w = w := by
  change pullFrame smoothPlane (B := smoothPlane) _ w = _
  rw [inv_one, show (1 : Homothety Plane).f = id from funext Homothety.one_f]
  exact pullFrame_id _

lemma pushMark_mul (a b : Homothety Plane) (w : DiskFrame) :
    pushMark (a*b) w = pushMark a (pushMark b w) := by
  funext x
  refine Eq.trans ?_ ((isLocalDiffeomorph_Y a⁻¹ x).smoothAt.pullFrame_comp
      (isLocalDiffeomorph_Y b⁻¹ _).smoothAt w).symm
  have e : (a*b)⁻¹.f = b⁻¹.f ∘ a⁻¹.f := by rw [mul_inv_rev]; exact funext (Homothety.mul_f _ _)
  exact congrArg (fun f => pullFrame smoothPlane (B := smoothPlane) f w x) e

lemma pushMark_cancel (a : Homothety Plane) {w v : DiskFrame} {x : Plane} :
    pushMark a w x = pushMark a v x ↔ w (a⁻¹.f x) = v (a⁻¹.f x) :=
  (isLocalDiffeomorph_Y a⁻¹ x).cancel

lemma pushMark_eq_zero_iff (a : Homothety Plane) {w : DiskFrame} {x : Plane} :
    pushMark a w x = 0 ↔ w (a⁻¹.f x) = 0 :=
  pushMark_cancel a (v := 0)

def straight : DiskFrame →+ WireFrame :=
  framePullback (A := smoothBox) (B := smoothPlane) Prod.fst

lemma straight_eq_zero_iff {w : DiskFrame} {x : BoxCoordinates} :
    straight w x = 0 ↔ w x.1 = 0 :=
  cancel_d (A := smoothBox) (B := smoothPlane) (f := Prod.fst) (b' := 0) (by
    erw [d_fst]
    exact fun v => ⟨(v, 0), rfl⟩)

lemma ProductScale.push_straight (a : ProductScale) (w : DiskFrame) :
    a.push (straight w) = straight (pushMark a.horizontal w) :=
  funext fun x =>
    ((a⁻¹.isLocalDiffeomorph x).smoothAt.pullFrame_comp (smoothAt_fst (A := smoothPlane) (B := R))
        w).trans
      (smoothAt_fst.pullFrame_comp (isLocalDiffeomorph_Y a.horizontal⁻¹ _).smoothAt w).symm

variable {P : OpenManifold k} {s : Set P.X} {p : P.X}

lemma regular_straight {w : P.X → DiskFrame} {x : BoxCoordinates}
    (h : RegularFamilyAt P smoothPlane s w (p, x.1)) (hp : p ∈ s) :
    RegularFamilyAt P smoothBox s (fun q => straight (w q)) (p, x) :=
  RegularFamilyAt.pull_submersion (A := smoothBox) (z := (p, x)) (F := fun z => z.2.1) h hp
    ((smoothAt_fst.comp smoothAt_snd).smoothGermWithin) (by
      erw [d_fst]
      exact fun v => ⟨(v, 0), rfl⟩)

lemma fiber_Y {a : P.X → Homothety Plane} (h : Homothety.SmoothFamilyAt P a s p) (hp : p ∈ s)
    (x : Plane) :
    FiberwiseDiffeoAt P smoothPlane smoothPlane (fun z => (a z.1).f z.2) s (p, x) :=
  ⟨hp, (h.comp smoothAt_fst.smoothGermWithin hp self_mem_nhdsWithin).f
      smoothAt_snd.smoothGermWithin, isLocalDiffeomorph_Y (a p) x⟩

lemma regular_pushMark {w : P.X → DiskFrame} {a : P.X → Homothety Plane} {x : Plane}
    (h : Homothety.SmoothFamilyAt P a s p) (hp : p ∈ s)
    (n : RegularFamilyAt P smoothPlane s w (p, (a p)⁻¹.f x)) :
    RegularFamilyAt P smoothPlane s (fun q => pushMark (a q) (w q)) (p, x) :=
  (fiber_Y (h.inv hp) hp x).pull n

namespace ProductScale

structure IsSmoothFamily (P : OpenManifold k) (a : P.X → ProductScale) (s : Set P.X) (p : P.X) :
    Prop where
  horizontal : Homothety.SmoothFamilyAt P (fun q => (a q).horizontal) s p
  vertical : Homothety.SmoothFamilyAt P (fun q => (a q).vertical) s p

variable {a b : P.X → ProductScale}

lemma isSmoothFamily_const (u : ProductScale) : IsSmoothFamily P (fun _ => u) s p :=
  ⟨Homothety.smoothFamilyAt_const _, Homothety.smoothFamilyAt_const _⟩

lemma IsSmoothFamily.mul (ha : IsSmoothFamily P a s p) (hb : IsSmoothFamily P b s p) :
    IsSmoothFamily P (fun q => a q * b q) s p :=
  ⟨ha.horizontal.mul hb.horizontal, ha.vertical.mul hb.vertical⟩

lemma IsSmoothFamily.inv (h : IsSmoothFamily P a s p) (hp : p ∈ s) :
    IsSmoothFamily P (fun q => (a q)⁻¹) s p :=
  ⟨h.horizontal.inv hp, h.vertical.inv hp⟩

lemma IsSmoothFamily.comp {Q : OpenManifold l} {t : Set Q.X} {q : Q.X} {j : Q.X → P.X}
    (h : IsSmoothFamily P a s (j q)) (hj : SmoothGermWithin Q P j t q) (hq : q ∈ t)
    (i : ∀ᶠ y in 𝓝[t] q, j y ∈ s) : IsSmoothFamily Q (a ∘ j) t q :=
  ⟨h.horizontal.comp hj hq i, h.vertical.comp hj hq i⟩

lemma IsSmoothFamily.apply {x : P.X → BoxCoordinates} (h : IsSmoothFamily P a s p)
    (hx : SmoothGermWithin P smoothBox x s p) :
    SmoothGermWithin P smoothBox (fun q => (a q).f (x q)) s p := by
  have hy : SmoothGermWithin P smoothPlane (fun q => (a q).horizontal.f (x q).1) s p :=
    h.horizontal.f (x := fun q => (x q).1) hx.fst
  have ht : SmoothGermWithin P R (fun q => (a q).vertical.f (x q).2) s p :=
    h.vertical.f (x := fun q => (x q).2) hx.snd
  exact hy.pair ht

lemma IsSmoothFamily.fiber (h : IsSmoothFamily P a s p) (hp : p ∈ s) (x : BoxCoordinates) :
    FiberwiseDiffeoAt P smoothBox smoothBox (fun z => (a z.1).f z.2) s (p, x) :=
  ⟨hp,
   (h.comp (Q := P.prod smoothBox) (q := (p, x)) smoothAt_fst.smoothGermWithin hp
       self_mem_nhdsWithin).apply smoothAt_snd.smoothGermWithin,
   (a p).isLocalDiffeomorph x⟩

lemma IsSmoothFamily.regular {t : P.X → WireFrame} {x : BoxCoordinates} (h : IsSmoothFamily P a s p)
    (hp : p ∈ s)
    (n : RegularFamilyAt P smoothBox s t (p, (a p)⁻¹.f x)) :
    RegularFamilyAt P smoothBox s (fun q => (a q).push (t q)) (p, x) :=
  ((h.inv hp).fiber hp x).pull n

end ProductScale

structure BoxPlacement where
  disk : LittleDisk Plane
  strip : LittleDisk ℝ

namespace BoxPlacement

variable (a b : BoxPlacement)

def productScale : ProductScale := ⟨a.disk.toHomothety, a.strip.toHomothety⟩

lemma ext {a b : BoxPlacement} (e : a.productScale = b.productScale) : a = b := by
  cases a; cases b
  exact congrArg₂ BoxPlacement.mk (LittleDisk.ext (congrArg ProductScale.horizontal e))
    (LittleDisk.ext (congrArg ProductScale.vertical e))

instance : One BoxPlacement := ⟨⟨1, 1⟩⟩

instance : Mul BoxPlacement := ⟨fun a b => ⟨a.disk*b.disk, a.strip*b.strip⟩⟩

lemma productScale_mul : (a*b).productScale = a.productScale*b.productScale := rfl

instance : Monoid BoxPlacement where
  one_mul a := ext ((productScale_mul ..).trans (one_mul a.productScale))
  mul_one a := ext ((productScale_mul ..).trans (mul_one a.productScale))
  mul_assoc _ _ _ := ext (by simp only [productScale_mul, mul_assoc])

instance : IsCancelMul BoxPlacement where
  mul_left_cancel _ _ _ h := ext (mul_left_cancel
    ((productScale_mul ..).symm.trans ((congrArg productScale h).trans (productScale_mul ..))))
  mul_right_cancel _ _ _ h := ext (mul_right_cancel
    ((productScale_mul ..).symm.trans ((congrArg productScale h).trans (productScale_mul ..))))

abbrev body := a.productScale.body

lemma nest : (a*b).body ⊆ a.body :=
  fun _ h => ⟨LittleDisk.nest_closedBall _ _ h.1, LittleDisk.nest_closedBall _ _ h.2⟩

lemma center : (a.disk.c, a.strip.c) ∈ a.body :=
  ⟨Homothety.center _, Homothety.center _⟩

def Safe : Prop := -1 < a.strip.lo ∧ a.strip.hi < 1

lemma safe_mul (s : b.Safe) : (a*b).Safe :=
  ⟨(a.strip.neg_one_le_lo.trans_lt (a.strip.mono s.1)).trans_eq (a.strip.lo_mul b.strip).symm,
    (a.strip.hi_mul b.strip).trans_lt ((a.strip.mono s.2).trans_le a.strip.hi_le_one)⟩

lemma safe_mem (s : a.Safe) {x : BoxCoordinates} (hx : x ∈ a.body) : x.2 ∈ Ioo (-1 : ℝ) 1 :=
  let h : x.2 ∈ Icc a.strip.lo a.strip.hi := a.strip.closedBall_real ▸ hx.2
  ⟨s.1.trans_le h.1, h.2.trans_lt s.2⟩

end BoxPlacement

lemma ProductScale.IsSmoothFamily.vanishesOutside {a : P.X → ProductScale}
    (h : ProductScale.IsSmoothFamily P a s p) (hp : p ∈ s)
    {x : BoxCoordinates} (hx : x ∉ (a p).body) :
    ∀ᶠ z in fiberNhds s (p, x), z.2 ∉ (a z.1).body :=
  let c : IsClosed {x : BoxCoordinates | ‖x.1‖ ≤ 1 ∧ ‖x.2‖ ≤ 1} :=
    (isClosed_le continuous_fst.norm continuous_const).inter
      (isClosed_le continuous_snd.norm continuous_const)
  ((h.inv hp).fiber hp x).smoothGermWithin.continuous hp (c.isOpen_compl.mem_nhds hx)

end

end OAI.Geometry.Skein.CouponArray.Diagram

/-! Vertex configurations in plane coordinates. -/

namespace OAI.Geometry.Skein.CouponArray.Diagram

noncomputable section

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
open scoped Classical

open TangleCategory

structure DiskConfig where
  frame : DiskFrame
  regular : ∀ x, RegularFrameAt smoothPlane frame x
  inside : ∀ x, frame x ≠ 0 → ‖x‖ < 1

namespace DiskConfig

lemma ext {c d : DiskConfig} (e : c.frame = d.frame) : c = d := by
  cases c; cases d; cases e; rfl

def vac : DiskConfig where
  frame := 0
  regular _ := regularFrameAt_zero
  inside _ h := (h rfl).elim

variable {k : ℕ} {P : OpenManifold k} {s : Set P.X} {p : P.X}

/-- Smooth family. -/
def IsFamily (P : OpenManifold k) (s : Set P.X) (c : P.X → DiskConfig) :=
  RegularFamily P smoothPlane s (fun q => (c q).frame)

lemma isFamily_const (c : DiskConfig) : IsFamily P s (fun _ => c) :=
  fun _ _ => (c.regular _).family

variable {c : P.X → DiskConfig}

lemma IsFamily.compact (h : IsFamily P s c) :
    CompactFamily P smoothPlane s (fun q => (c q).frame) := by
  refine ⟨h, Metric.closedBall (0 : Plane) 1, isCompact_closedBall _ _, fun q _ x hx => ?_⟩
  exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact ((c q).inside x hx).le)

lemma IsFamily.side (h : IsFamily P s c) (hp : p ∈ s) {x : Plane} (hx : 1 ≤ ‖x‖) :
    ∀ᶠ z in fiberNhds s (p, x), (c z.1).frame z.2 = 0 :=
  ((h (p, x) hp).off hp (fun he => not_lt.mpr hx ((c p).inside x he))).mono
    fun _ hz => not_not.mp hz

lemma IsFamily.congr {d : P.X → DiskConfig} (h : IsFamily P s c) (e : EqOn d c s) :
    IsFamily P s d :=
  RegularFamily.congr h (fun _ hy => congrArg frame (e hy).symm)

lemma IsFamily.reparam {l : ℕ} {Q : OpenManifold l} {t : Set Q.X} {i : Q.X → P.X}
    (h : IsFamily P s c) (hi : ∀ y ∈ t, SmoothGermWithin Q P i t y) (m : MapsTo i t s) :
    IsFamily Q t (c ∘ i) :=
  RegularFamily.reparam h hi m

def plot : Topology.AffinePlot DiskConfig where
  Admissible {E} _ _ _ {s} _ := IsFamily (vec E) s
  const _ := isFamily_const
  pull h a i e := (h.reparam (fun x _ => (smoothAt_affine a x).smoothGermWithin) i).congr e

def place (d : LittleDisk Plane) (c : DiskConfig) : DiskConfig where
  frame := pushMark d.toHomothety c.frame
  regular x := (isLocalDiffeomorph_Y _ x).pull (c.regular _)
  inside _ h := d.fits_openBall (c.inside _ ((pushMark_eq_zero_iff _).not.mp h))

lemma place_one (c : DiskConfig) : place 1 c = c :=
  ext (pushMark_one _)

lemma place_core (d : LittleDisk Plane) (c : DiskConfig) {x : Plane}
    (h : (place d c).frame x ≠ 0) : x ∈ d.openBall :=
  c.inside _ ((pushMark_eq_zero_iff _).not.mp h)

lemma IsFamily.place {d : P.X → LittleDisk Plane} (h : IsFamily P s c)
    (m : ∀ p ∈ s, Homothety.SmoothFamilyAt P (fun q => (d q).toHomothety) s p) :
    IsFamily P s (fun q => place (d q) (c q)) :=
  fun _ hp => regular_pushMark (m _ hp) hp (h _ hp)

variable {I : Type} [Finite I]

lemma regularAt_sum {l : ℕ} {A : OpenManifold l} (r : I → Prop) (w : I → P.X → Frame A)
    (hp : p ∈ s) (x : A.X)
    (n : ∀ i, r i → RegularFamilyAt P A s (w i) (p, x))
    (sep : ∀ i j, r i → r j → w i p x ≠ 0 → w j p x ≠ 0 → i = j) :
    RegularFamilyAt P A s (fun q => total r (fun i => w i q)) (p, x) := by
  have near (i : I) : ∀ᶠ z in fiberNhds s (p, x), r i → w i p x = 0 → w i z.1 z.2 = 0 := by
    exact eventually_all.mpr fun h => eventually_all.mpr fun e =>
      ((n i h).off hp (not_not.mpr e)).mono fun _ k => not_not.mp k
  by_cases ex : ∃ i, r i ∧ w i p x ≠ 0
  · obtain ⟨i, h, e⟩ := ex
    refine (n i h).congr ?_
    filter_upwards [eventually_all.mpr near] with z u
    exact ((total_apply _ _ _).trans (total_single h fun j k ne =>
      u j k (not_not.mp fun v => ne (sep j i k h v e)))).symm
  · refine regularFamilyAt_zero.congr ?_
    filter_upwards [eventually_all.mpr near] with z u
    exact ((total_apply _ _ _).trans (total_zero fun j k =>
      u j k (not_not.mp fun v => ex ⟨j, k, v⟩))).symm

def sum (r : I → Prop) (c : I → DiskConfig)
    (sep : ∀ i j, r i → r j → ∀ x, (c i).frame x ≠ 0 → (c j).frame x ≠ 0 → i = j) :
    DiskConfig where
  frame := total r (fun i => (c i).frame)
  regular x := (regularAt_sum (P := R) (s := univ) (p := (0 : ℝ))
    r (fun i _ => (c i).frame) trivial x
    (fun i _ => ((c i).regular x).family)
    (fun i j hi hj => sep i j hi hj x)).slice trivial
  inside x h := by
    contrapose! h
    rw [total_apply]
    exact total_zero fun i _ => not_not.mp fun e => not_lt.mpr h ((c i).inside x e)

end DiskConfig

lemma openBall_subset_closedBall {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Homothety E} : a.openBall ⊆ a.closedBall :=
  fun _ h => show ‖a⁻¹.f _‖ ≤ 1 from le_of_lt h

namespace HorizontalPlacement

variable {I J K : Type} [Finite I]

def mark (a : HorizontalPlacement I J) (c : I → DiskConfig) (j : J) : DiskConfig :=
  DiskConfig.sum (fun i => a.uses i j) (fun i => DiskConfig.place (a.zone i) (c i))
    (fun _ _ u v _ h g => a.sep u v
      (openBall_subset_closedBall (DiskConfig.place_core _ _ h)) (openBall_subset_closedBall (DiskConfig.place_core _ _ g)))

lemma mark_formula (a : HorizontalPlacement I J) (c : I → DiskConfig) (j : J) :
    (a.mark c j).frame =
      total (fun i => a.uses i j) (fun i => pushMark (a.zone i).toHomothety (c i).frame) :=
  rfl

lemma mark_at {a : HorizontalPlacement I J} {c : I → DiskConfig} {j i} (u : a.uses i j) {x : Plane}
    (hx : x ∈ (a.zone i).closedBall) :
    (a.mark c j).frame x = pushMark (a.zone i).toHomothety (c i).frame x := by
  rw [mark_formula, total_apply]
  exact total_single u fun k v ne => not_not.mp fun e =>
    ne (a.sep v u (openBall_subset_closedBall (DiskConfig.place_core (a.zone k) (c k) e)) hx)

lemma mark_out {a : HorizontalPlacement I J} {c : I → DiskConfig} {j} {x : Plane}
    (hx : ∀ i, a.uses i j → x ∉ (a.zone i).openBall) :
    (a.mark c j).frame x = 0 := by
  rw [mark_formula, total_apply]
  exact total_zero fun i u => not_not.mp fun e =>
    hx i u (DiskConfig.place_core (a.zone i) (c i) e)

lemma mark_pick (e : J ↪ I) (c : I → DiskConfig) (j : J) :
    (pick e).mark c j = c (e j) := by
  apply DiskConfig.ext
  rw [mark_formula, total_single (p := fun i => (pick e).uses i j) (x := e j) rfl
      (fun _ h ne => (ne h).elim)]
  exact pushMark_one _

lemma mark_one (c : I → DiskConfig) (i : I) :
    one.mark c i = c i :=
  mark_pick (Embedding.refl I) c i

lemma mark_seq [Finite J] (a : HorizontalPlacement I J) (b : HorizontalPlacement J K)
    (c : I → DiskConfig) (k : K) :
    (a.seq b).mark c k = b.mark (a.mark c) k := by
  apply DiskConfig.ext
  rw [mark_formula, mark_formula]
  simp only [mark_formula, total_map]
  symm
  refine total_flat (fun _ => Iff.rfl) (fun _ _ _ u _ v _ => a.uniq u v) ?_
  intro j i v u
  rw [zone_seq u v]
  exact (pushMark_mul _ _ _).symm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {s : Set E} {hs : Topology.AffinePlot.Cell s}

lemma mark_ok {a : E → HorizontalPlacement I J} {c : E → I → DiskConfig}
    (ha : (plot I J).Admissible hs a)
    (hc : ∀ i, DiskConfig.plot.Admissible hs (fun q => c q i))
    (j : J) :
    DiskConfig.plot.Admissible hs (fun q => (a q).mark (c q) j) := by
  obtain ⟨e, m⟩ := ok_iff.mp ha
  let w i q := (DiskConfig.place ((a q).zone i) (c q i)).frame
  rintro ⟨p, x⟩ hp
  have n (i) : RegularFamily (vec E) smoothPlane s (w i) := DiskConfig.IsFamily.place (hc i) (m i)
  refine (DiskConfig.regularAt_sum (fun i => (a p).uses i j) w hp x (fun i _ => n i _ hp) ?_).congr
    ?_
  · exact fun _ _ u v h g => (a p).sep u v
      (openBall_subset_closedBall (DiskConfig.place_core _ _ h)) (openBall_subset_closedBall (DiskConfig.place_core _ _ g))
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [e p hp z.1 hz]
    rfl

end HorizontalPlacement

end

end OAI.Geometry.Skein.CouponArray.Diagram
