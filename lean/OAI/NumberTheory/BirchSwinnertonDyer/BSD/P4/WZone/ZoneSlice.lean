module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WZone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plateau

/-!
# Zone slices

Clip an edge or pin cut to one color at level `F`. For zones, `z.slice F g`
is this operation using color determined by `g`. For example at an edge
it keeps exactly the fibers of color `F.res (g i / g j)`.

`z.Same F g h`: same color of two labels. Only looks at the zone type,
not its cut.

Labels here are not required to be positive.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WZone
open P2 SharedCat TopologicalSpace
open scoped Classical Cut

variable (F : Level) {I J : Type} {p : Nat.Primes}

section Clip

variable {v : Place ℚ} (U : Clopens (PlaceOver v)) (q : Cut Pole)

private def clipFn : LocallyConstant (PlaceOver v) ℝ :=
  LocallyConstant.indicator ⟨_,Pole.locallyConstant_lab q.val v⟩ U.isClopen

private lemma clipFn_apply (w) :
    clipFn U q w = if w ∈ U then q.val w.lab else 0 := by
  rw [clipFn, LocallyConstant.indicator_apply_eq_if]
  by_cases h : w ∈ U <;> simp [h]

def clip : Cut Pole :=
  ⟨Pole.extendPlace (clipFn U q), by
    intro x
    rw [Pole.zero_apply]
    induction x using PlaceOver.lab_cases v with
    | onLab w =>
      rw [Pole.extendPlace_lab,clipFn_apply]; split
      · exact q.2 _
      · exact le_rfl
    | off x h => rw [Pole.extendPlace_off _ h]⟩

lemma clip_lab (w) :
    (clip U q).val w.lab = if w ∈ U then q.val w.lab else 0 :=
  (Pole.extendPlace_lab _ _).trans (clipFn_apply ..)

lemma clip_off {x} (h : x ∉ Label.baseSet v) :
    (clip U q).val x = 0 := Pole.extendPlace_off _ h

lemma clip_le : clip U q ≤ q := by
  intro x
  induction x using PlaceOver.lab_cases v with
  | onLab w =>
    rw [clip_lab]; split
    · exact le_rfl
    · exact q.2 _
  | off x h => rw [clip_off _ _ h]; exact q.2 _

variable (v)

def fiberPin (c : Place F) : Clopens (PlaceOver v) :=
  ⟨{w | w.val.res F = c}, (isClopen_discrete ({c} : Set (Place F))).preimage
    ((AbsPlace.continuous_res F).comp continuous_subtype_val)⟩

@[simp] lemma mem_fiberPin (c) (w) :
    w ∈ fiberPin F v c ↔ w.val.res F = c := Iff.rfl

end Clip

section Pieces

variable (v : Place ℚ) (q : Cut Pole) (c : Place F)
  (e : Cut Seam) (d : F.G)

@[expose] def piecePin : Cut Pole := clip (fiberPin F v c) q

def pieceEdge : Cut Seam :=
  ⟨e.val.color F d, Seam.color_nonneg e.2 F d⟩

lemma piecePin_lab (w : PlaceOver v) :
    (piecePin F v q c).val w.lab = if w.val.res F = c then q.val w.lab else 0 := by
  simp [piecePin, clip_lab]

lemma piecePin_off {x} (h : x ∉ Label.baseSet v) :
    (piecePin F v q c).val x = 0 := clip_off _ _ h

lemma pieceEdge_apply (x : TimeAxis) :
    (pieceEdge F e d).val x = if F.res x.g = d then e.val x else 0 :=
  Seam.color_apply _ _ _ _

lemma piecePin_le : piecePin F v q c ≤ q := clip_le _ _

lemma pieceEdge_le : pieceEdge F e d ≤ e := by
  intro x
  rw [pieceEdge_apply]; split
  · exact le_rfl
  · exact e.2 _

end Pieces

@[expose] section

def pinColor (v : Place ℚ) (g : GQ) : Place F :=
  (g • PlaceOver.origin v).val.res F

lemma pinColor_mul (v : Place ℚ) (g h : GQ) :
    pinColor F v (g*h) = F.res g • pinColor F v h := by
  unfold pinColor
  rw [mul_smul]
  rfl

def Same (z : WZone I) (g h : I → GQ) : Prop :=
  match z with
  | glob => True
  | pin i v _ => pinColor F v (g i) = pinColor F v (h i)
  | edge i j _ => F.res (g i / g j) = F.res (h i / h j)

def slice (z : WZone I) (g : I → GQ) : WZone I :=
  match z with
  | glob => glob
  | pin i v q => pin i v (piecePin F v q (pinColor F v (g i)))
  | edge i j e => edge i j (pieceEdge F e (F.res (g i / g j)))

end

variable (z : WZone I) (i j : I) (v : Place ℚ) (q : Cut Pole) (e : Cut Seam)
variable (g h : I → GQ)

@[simp] lemma same_glob : glob.Same F g h := trivial

@[simp] lemma same_pin : (pin i v q).Same F g h ↔
    pinColor F v (g i) = pinColor F v (h i) := Iff.rfl

@[simp] lemma same_edge : (edge i j e).Same F g h ↔
    F.res (g i / g j) = F.res (h i / h j) := Iff.rfl

@[simp, refl] lemma Same.refl : z.Same F g g := by cases z <;> simp

lemma same_comm : z.Same F g h ↔ z.Same F h g := by cases z <;> simp [eq_comm]

@[simp] lemma slice_glob : glob.slice F g = glob := rfl

@[simp] lemma slice_pin : (pin i v q).slice F g =
    pin i v (piecePin F v q (pinColor F v (g i))) := rfl

@[simp] lemma slice_edge : (edge i j e).slice F g =
    edge i j (pieceEdge F e (F.res (g i / g j))) := rfl

@[simp] lemma slice_le : z.slice F g ≤ z := by
  cases z with
  | glob => exact Under.glob
  | pin => exact Under.pin (piecePin_le _ _ _ _)
  | edge => exact Under.edge (pieceEdge_le _ _ _)

lemma labels_piecePin (c : Place F) :
    (pin i v (piecePin F v q c)).Labels g ↔
      (pin i v q).Labels g ∧ pinColor F v (g i) = c := by
  let w := g i • PlaceOver.origin v
  change 0 < (piecePin F v q c).val w.lab ↔ 0 < q.val w.lab ∧ w.val.res F = c
  rw [piecePin_lab]
  split <;> simp [*]

lemma labels_pieceEdge (c : F.G) :
    (edge i j (pieceEdge F e c)).Labels g ↔
      (edge i j e).Labels g ∧ F.res (g i / g j) = c := by
  by_cases hc : F.res (g i / g j) = c <;> simp only [labels_edge, pieceEdge_apply, hc] <;> simp

@[simp] lemma labels_slice :
    (z.slice F g).Labels h ↔ z.Labels h ∧ z.Same F h g := by
  cases z with
  | glob => simp
  | pin => exact labels_piecePin ..
  | edge => exact labels_pieceEdge ..

@[simp] lemma same_slice (k) :
    (z.slice F g).Same F h k ↔ z.Same F h k := by cases z <;> rfl

@[simp] lemma same_reaxis (σ : I → J) (g h : J → GQ) :
    (z.reaxis σ).Same F g h ↔ z.Same F (g ∘ σ) (h ∘ σ) := by cases z <;> rfl

lemma slice_reaxis (σ : I → J) (g : J → GQ) :
    (z.reaxis σ).slice F g = (z.slice F (g ∘ σ)).reaxis σ := by cases z <;> rfl

variable {z g h}

lemma WFAt.slice (hz : z.WFAt p) (g) : (z.slice F g).WFAt p := by
  by_cases he : z = glob
  · simp [he]
  · exact hz.of_le (slice_le ..) he

variable {F} {z' : WZone I}

@[symm] lemma Same.symm (ha : z.Same F g h) : z.Same F h g :=
  (same_comm ..).mp ha

lemma Same.trans {k} (ha : z.Same F g h) (hb : z.Same F h k) :
    z.Same F g k := by cases z with
  | glob => trivial
  | pin | edge => exact Eq.trans ha hb

lemma Same.slice_eq (ha : z.Same F g h) : z.slice F g = z.slice F h := by
  cases z
  · rfl
  · rw [slice_edge, slice_edge, (same_edge ..).mp ha]
  · rw [slice_pin, slice_pin, (same_pin ..).mp ha]

lemma Same.mono (ha : z.Same F g h) (hz : z ≤ z') :
    z'.Same F g h := by
  cases hz with
  | glob => trivial
  | pin | edge => exact ha
  | edgeRev =>
    rw [same_edge] at *
    simpa only [← map_inv, inv_div] using congrArg Inv.inv ha

@[simp] lemma same_key_withPin (k : WKey I) (s) :
    (k.withPin s).zone.Same F g h ↔ k.zone.Same F g h := by cases k <;> rfl

lemma Same.fits (ha : z.Same F g h) {k} (hk : z.Fits k) :
    k.zone.Same F g h :=
  let ⟨_,hz⟩ := hk
  (same_key_withPin ..).mp (ha.mono hz)

@[simp] lemma same_key_rev (k : WKey I) :
    k.rev.zone.Same F g h ↔ k.zone.Same F g h :=
  ⟨fun ha => by simpa using ha.mono k.rev.zone_le_rev,
    fun ha => ha.mono k.zone_le_rev⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WZone
