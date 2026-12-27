module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Angle
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient

/-!
# Depth windows for a straight path of twists
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits Filter
open BSD.SharedCat

/-- A decreasing path. -/
structure Track (P : Type*) [PartialOrder P] where
  atTime : ℝ → P
  anti : Antitone atTime

instance {P : Type*} [PartialOrder P] : CoeFun (Track P) fun _ => ℝ → P := ⟨Track.atTime⟩

namespace Room

open WSys Subobject Quad

variable {C : Type*} [Category* C] [Abelian C]
variable {P : Type*} [PartialOrder P]

section

variable (U : Room P C) (v : Track P) (Y : Seg)

/-- In a depth box, x is time along the track, y is original horizontal position;
the original vertical segment Y is held fixed. The object will be the quotient of
the original window (at the starting twist) by the image coming from the later twist. -/
def denominator (R : Quad) :
    Subobject ((U.atTwist (v R.x.lo)).obj ⟨R.y, Y⟩) :=
  imageSubobject (U.grow (v.anti R.x.le) _)

def wire {R S : Quad} (h : S ≤ R) :
    (U.atTwist (v R.x.lo)).obj ⟨R.y, Y⟩ ⟶ (U.atTwist (v S.x.lo)).obj ⟨S.y, Y⟩ :=
  U.grow (v.anti h.1.1) _ ≫ (U.atTwist (v S.x.lo)).arr (leX Y h.2)

variable {R S : Quad}

lemma push_wire (h : S ≤ R) :
    (U.denominator v Y R).push (U.wire v Y h) ≤ U.denominator v Y S := by
  rw [denominator, denominator, ← image_comp, wire, U.grow_comp_assoc,
      ← U.natural, ← U.grow_comp (v.anti h.1.2) (v.anti S.x.le), ← Category.assoc, image_comp]
  exact push_le_image _ _

def depth : WSys C where
  obj R := (U.denominator v Y R).quot
  arr h := quotMap _ (U.push_wire v Y h)
  arr_id R := by
    rw [← cancel_epi (U.denominator v Y R).proj, proj_quotMap, wire, U.grow_id,
      arr_id, Category.id_comp, Category.id_comp, Category.comp_id]
  arr_comp {R _ _} h k := by
    rw [← cancel_epi (U.denominator v Y R).proj,
      proj_quotMap_assoc, proj_quotMap, proj_quotMap, ← Category.assoc]
    unfold wire
    rw [Category.assoc (U.grow (v.anti h.1.1) _), U.natural_assoc, arr_comp, U.grow_comp_assoc]

def window (R : Quad) :
    (U.atTwist (v R.x.lo)).obj ⟨R.y, Y⟩ ⟶ (U.depth v Y).obj R :=
  (U.denominator v Y R).proj

instance (R : Quad) : Epi (U.window v Y R) := inferInstanceAs (Epi (U.denominator v Y R).proj)

lemma window_kernel (R : Quad) :
    kernelSubobject (U.window v Y R) = U.denominator v Y R :=
  kernel_proj _

lemma window_arr (h : S ≤ R) :
    U.window v Y R ≫ (U.depth v Y).arr h = U.wire v Y h ≫ U.window v Y S :=
  proj_quotMap _ (U.push_wire v Y h)

lemma image_arr (h : S ≤ R) :
    imageSubobject ((U.depth v Y).arr h) =
      (imageSubobject (U.wire v Y h)).push (U.window v Y S) :=
  image_quotMap _ (U.push_wire v Y h)

end

section

variable (U : Room P C) {v w : Track P} (k : ∀ t, v t ≤ w t) (Y : Seg)

lemma push_wireShot (R : Quad) :
    (U.denominator v Y R).push (U.grow (k R.x.lo) _) ≤ U.denominator w Y R := by
  rw [denominator, denominator, ← image_comp, U.grow_comp,
    ← U.grow_comp (k R.x.hi) (w.anti R.x.le), image_comp]
  exact push_le_image _ _

def depthShot : (U.depth v Y).Shot (U.depth w Y) where
  app R := quotMap _ (U.push_wireShot k Y R)
  natural {R _} h := by
    change quotMap _ (U.push_wire v Y h) ≫ quotMap _ _ =
      quotMap _ _ ≫ quotMap _ (U.push_wire w Y h)
    rw [← cancel_epi (U.denominator v Y R).proj,
      proj_quotMap_assoc, proj_quotMap, proj_quotMap_assoc, proj_quotMap, wire, wire,
      Category.assoc, U.natural_assoc, Category.assoc, U.grow_comp_assoc, U.grow_comp_assoc]

lemma window_depthShot (R : Quad) :
    U.window v Y R ≫ (U.depthShot k Y).app R = U.grow (k R.x.lo) _ ≫ U.window w Y R :=
  proj_quotMap _ (U.push_wireShot k Y R)

lemma image_depthShot (R : Quad) :
    imageSubobject ((U.depthShot k Y).app R) =
      (imageSubobject (U.grow (k R.x.lo) _)).push (U.window w Y R) :=
  image_quotMap _ (U.push_wireShot k Y R)

end

omit [Abelian C] in
lemma grow_epi (U : Room P C) {a t : P} (h : a = t) (R : Quad) :
    Epi (U.grow h.le R) := by
  subst a
  rw [U.grow_id]
  infer_instance

def Long (Y : Seg) (R : Quad) : Prop := R.y.w + R.x.w < Y.w

lemma Long.mono {Y : Seg} {R S : Quad} (h : Long Y R) (i : S.In R) : Long Y S :=
  (add_le_add i.2.w_le i.1.w_le).trans_lt h

def Speed [AddCommGroup P] (v : Track P) (m : Market P) : Prop :=
  ∀ A : Seg, m.mass (v A.lo - v A.hi) = A.w

variable [AddCommGroup P] [IsOrderedAddMonoid P] [Module ℝ P]
variable [Length C]
variable {U : Room P C} {m : Market P} {d : ℝ}
variable {v : Track P} {R S : Quad} {Y : Seg}

namespace Fair

lemma depth_cost (h : U.Fair d m) (s : Speed v m) (L : Long Y R) :
    cost (U.denominator v Y R) = d * R.y.w * R.x.w := by
  have hp := sub_nonneg.mpr (v.anti R.x.le)
  have tall : (Quad.mk R.y Y).Tall (m.mass (v R.x.lo - v R.x.hi)) := by rw [s]; exact L
  rw [denominator, U.image_grow _ _ rfl, h.tall hp _ _ tall, s]

lemma depth_pre (h : U.Fair d m) (v : Track P) (Y : Seg) (i : S.Pre R) :
    Epi ((U.depth v Y).arr i.le) := by
  have w : Epi (U.wire v Y i.le) := by
    have := U.grow_epi (congrArg v i.1.1.symm) ⟨R.y, Y⟩
    have := (h.exact (v S.x.lo)).pre (preX Y i.2)
    unfold wire
    infer_instance
  exact inferInstanceAs (Epi (quotMap _ (U.push_wire v Y i.le)))

variable {X A B : Seg}

lemma depth_sufX (h : U.Fair d m) (s : Speed v m) (L : Long Y ⟨A, X⟩) (b : B.Suf A) :
    Mono ((U.depth v Y).arr (sufX X b).le) := by
  have j := sufX X b
  refine (mono_quotMap_iff _ (U.push_wire v Y j.le)).mpr ?_
  apply Eq.symm
  refine eq_of_cost_le (push_le_iff_le_pull.mp (U.push_wire v Y j.le)) ?_
  rw [wire, arr_id, Category.comp_id]
  let P : Seg := ⟨A.lo, B.lo, b.1⟩
  have z : A.Chop P B := ⟨⟨rfl, B.le.trans b.2.le⟩, b, rfl⟩
  have k := v.anti b.1
  let g := U.grow k ⟨X, Y⟩
  let D := U.denominator v Y ⟨A, X⟩
  have le : D ≤ imageSubobject g := by
    change imageSubobject (U.grow (v.anti A.le) ⟨X, Y⟩) ≤ _
    rw [← U.grow_comp (v.anti z.pre.2) k, image_comp]
    exact push_le_image _ _
  have a := cost_add_pull g D
  rw [sup_eq_left.mpr le, show imageSubobject g = U.denominator v Y ⟨P, X⟩ from rfl,
      h.depth_cost s (L.mono (inX X z.pre.inside)), h.depth_cost s L] at a
  rw [h.depth_cost s (L.mono j.inside)]
  change d * X.w * B.w ≤ cost (D.pull g)
  change d * X.w * P.w + cost (D.pull g) = d * X.w * A.w at a
  rw [z.width] at a
  linarith only [a]

lemma depth_sufY (h : U.Fair d m) (s : Speed v m) (L : Long Y ⟨X, A⟩) (b : B.Suf A) :
    Mono ((U.depth v Y).arr (sufY X b).le) := by
  have j := sufY X b
  refine (mono_quotMap_iff _ (U.push_wire v Y j.le)).mpr ?_
  apply Eq.symm
  refine eq_of_cost_le (push_le_iff_le_pull.mp (U.push_wire v Y j.le)) ?_
  rw [wire, U.grow_id, Category.id_comp]
  obtain ⟨Z, z⟩ := b.chop
  let f := U.shot (v.anti X.le)
  have := (h.exact (v X.hi)).pre (preX Y z.pre)
  let D (T : Seg) := U.denominator v Y ⟨X, T⟩
  let W := U.atTwist (v X.lo)
  have push : (D A).push (W.arr (preX Y z.pre).le) = D Z :=
    f.push_image (preX Y z.pre).le
  have a := ((h.exact (v X.lo)).normal _).costX z (D A)
  rw [push, h.depth_cost s L, h.depth_cost s (L.mono (inY X z.pre.inside))] at a
  rw [h.depth_cost s (L.mono j.inside)]
  let g := W.arr (sufX Y b).le
  change d * A.w * X.w = d * Z.w * X.w + cost ((D A).pull g) at a
  change d * B.w * X.w ≤ cost ((D A).pull g)
  rw [z.width] at a
  linarith only [a]

lemma depth_normal (h : U.Fair d m) (s : Speed v m) (L : Long Y R) :
    (U.depth v Y).Normal d R where
  nonneg := (h.exact 0).nonneg
  length' {S} i := by
    change len (U.denominator v Y S).quot = _
    rw [← dirDist_top_eq, ← cost, h.depth_cost s (L.mono i), mul_right_comm]
  pre' _ i := h.depth_pre v Y i
  suf' {S T} i j := by
    have := h.depth_sufX s (L.mono i) j.1
    have := h.depth_sufY s ((L.mono i).mono (inX S.y j.1.inside)) j.2
    rw [← arr_comp _ (sufY T.x j.2).le (sufX S.y j.1).le]
    infer_instance

variable [Length.Complete C]

/-- A depth corner at (z,x) lifts into original radius x + Y.lo + (z - R.x.lo):
first use that the single-grow arrow shifts radius, then keep the radius while
including in a larger horizontal window. -/
lemma depth_le (h : U.Fair d m) (s : Speed v m) (Y : Seg) (R : Quad) (t : ℝ) :
    (U.depth v Y).F R (t - (Y.lo - R.x.lo)) ≤
      ((U.atTwist (v R.x.lo)).F ⟨R.y, Y⟩ t).push (U.window v Y R) := by
  refine F_le fun S i hi => ?_
  let A : Seg := ⟨R.x.lo, S.x.lo, i.1.1⟩
  rw [U.image_arr]
  apply push_mono
  rw [wire, image_comp, push_le_iff_le_pull,
    ((h.exact _).normal _).suf_F (sufX Y i.2)]
  have hi' : t - A.w ≤ 1 * S.y.lo + Y.lo := by
    change t - (S.x.lo - R.x.lo) ≤ _
    linarith
  have top : (U.atTwist (v S.x.lo)).F ⟨S.y, Y⟩ (t - A.w) = ⊤ := by
    rw [← tilt_one]
    exact ((h.exact _).normal _).tilt_top zero_lt_one hi'
  have fw := h.forward (v.anti A.le) ⟨S.y, Y⟩ (t - A.w)
  rw [s A, sub_add_cancel, top, push_top] at fw
  exact fw

/-- Modulo the denominator, depth flags are precisely induced from original flags.
Indeed containment saturates the cost of the bottom strip. -/
lemma depth_radial (h : U.Fair d m) (s : Speed v m) (L : Long Y R) (t : ℝ) :
    (U.depth v Y).F R (t - (Y.lo - R.x.lo)) =
      ((U.atTwist (v R.x.lo)).F ⟨R.y, Y⟩ t).push (U.window v Y R) := by
  refine eq_of_cost_le (h.depth_le s Y R t) (le_of_eq ?_)
  have w0 := R.x.w_nonneg
  have add : Y.lo + R.x.w ≤ Y.hi := by
    change R.y.w + R.x.w < Y.hi - Y.lo at L
    linarith [R.y.w_nonneg]
  obtain ⟨Z, _, z, hi⟩ := Seg.chop_at (le_add_of_nonneg_right w0) add
  have hp := sub_nonneg.mpr (v.anti R.x.le)
  have w : Z.w = R.x.w := by rw [Seg.w, hi, z.pre.1]; ring
  have lo : Z.lo = R.x.lo + (Y.lo - R.x.lo) := by rw [z.pre.1]; ring
  have tall : (Quad.mk R.y Y).Tall (m.mass (v R.x.lo - v R.x.hi)) := by rw [s]; exact L
  rw [(h.depth_normal s L).cost_F, area_transfer lo w, cost_push, window_kernel,
      denominator, U.image_grow _ _ rfl, (h.deep _ hp).cost_radial tall z.pre (by rw [s, w]),
      ((h.exact _).normal _).cost_F]

end Fair
end Room

/-! ### Straight paths; contact supplies a meter -/

namespace Room

open WSys Subobject Quad

variable {P : Type*} [PartialOrder P] [AddCommGroup P] [IsOrderedAddMonoid P]
variable {v : Track P} {p q : P}

def offset (v : Track P) (q : P) : Track P where
  atTime a := v a - q
  anti _ _ h := sub_le_sub (v.anti h) le_rfl

lemma offset_le (v : Track P) (hq : 0 ≤ q) (t : ℝ) : offset v q t ≤ v t :=
  sub_le_self _ hq

variable [Module ℝ P] {r : ℝ}

def Straight (v : Track P) (p : P) (r : ℝ) : Prop :=
  ∀ a b, v a - v b = ((b - a) / r) • p

lemma Straight.offset (s : Straight v p r) (q : P) : Straight (offset v q) p r := by
  intro a b
  change v a - q - (v b - q) = _
  rw [sub_sub_sub_cancel_right, s]

lemma exists_straight [PosSMulMono ℝ P] (hp : 0 ≤ p) (hr : 0 < r) (t : P) :
    ∃ v : Track P, Straight v p r ∧ v 0 = t := by
  let f (a : ℝ) := t - (a / r) • p
  refine ⟨⟨f, ?_⟩, ?_, ?_⟩
  · exact fun _ _ h => sub_le_sub le_rfl
      (smul_le_smul_of_nonneg_right (div_le_div_of_nonneg_right h hr.le) hp)
  · intro a b
    change t - _ - (t - _) = _
    rw [sub_div, sub_smul]
    abel
  · change f 0 = t
    simp [f]

/-- Full first-pressure depth. -/
abbrev span {r : ℝ} (hr : 0 < r) : Seg := ⟨0, r, hr.le⟩

lemma span_w (hr : 0 < r) : (span hr).w = r := sub_zero _

variable {C : Type*} [Category* C] [Abelian C] {U : Room P C}
variable {X Y : Seg}

lemma Straight.kernel (s : Straight v p r) (U : Room P C) (hr : 0 < r) (X Y : Seg) :
    kernelSubobject (U.window v Y ⟨span hr, X⟩) = U.ink (v 0) p ⟨X, Y⟩ := by
  have a : v 0 - v r = p := by rw [s, sub_zero, div_self hr.ne', one_smul]
  rw [window_kernel, denominator]
  exact U.image_grow _ _ a

variable [Length C] {d : ℝ} {m : Market P}

namespace Fair
variable (h : U.Fair d m)
include h

lemma rate (hr : 0 < m.mass p) (a : ℝ) : m.mass ((a / m.mass p) • p) = a := by
  rw [h.mass_smul, div_mul_cancel₀ _ hr.ne']

lemma speed (hr : 0 < m.mass p) (path : Straight v p (m.mass p)) :
    Speed v m :=
  fun _ => by rw [path, h.rate hr]; rfl

/-- Contact with bound M. Thus for a segment of depth of width u the
contact cost is proportional to u, already stabilized when the other
(depth-system) width is larger than M(u + s). Use any angle k ≥ M. -/
lemma depthMeter {M E k : ℝ} {R : Quad} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hM : 1 ≤ M) (le : M ≤ k) (contact : m.touch p q M E)
    (hr : 0 < m.mass p) (path : Straight v p (m.mass p)) (L : Long Y R) :
    (U.depthShot (offset_le v hq) Y).Meter d k (M * m.mass q) (E / m.mass p) R where
  src := h.depth_normal (h.speed hr (path.offset q)) L
  tgt := h.depth_normal (h.speed hr path) L
  slope := zero_lt_one.trans_le (hM.trans le)
  lag := mul_nonneg (zero_le_one.trans hM) (h.mass_nonneg hq)
  rate' {S} i tall := by
    let T := Quad.mk S.y Y
    let a := S.x.w / m.mass p
    have wide : T.Wide (M * (m.mass (a • p) + m.mass q)) := by
      rw [h.rate hr S.x.w, mul_add]
      have t := (add_le_add (mul_le_mul_of_nonneg_right le S.x.w_nonneg) le_rfl).trans_lt tall
      exact ⟨t, t.trans ((le_add_of_nonneg_right S.x.w_nonneg).trans_lt (L.mono i))⟩
    have diff : v S.x.lo - v S.x.hi = a • p := path _ _
    have eq : v S.x.lo - offset v q S.x.lo = q := sub_sub_cancel _ _
    rw [image_depthShot, cost_push, window_kernel, denominator, U.image_grow _ _ diff,
        U.image_grow _ _ eq, h.wide hp hq hM contact a
          (div_nonneg S.x.w_nonneg hr.le) _ T wide]
    unfold a
    ring

end Fair
end Room
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp
