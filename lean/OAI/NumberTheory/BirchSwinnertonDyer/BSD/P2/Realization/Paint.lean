module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Digits
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Support.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Transfer

/-!
## Concrete tables

The anchors are ground label groups, including for integer coefficients
(there the map is in general only a mono). Integer lattice grid anchored
balls are exact by star transfer of finite boxes.

We also develop the trace criterion and representability of path
evaluations needed for the sensor argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Realization
open Probe Probe.RAb P3 P3.Vol P3.Support SharedCat

open Stone Privacy Box CoeffMod

variable (R : Realization) (D E : R.Rect) (M : ModuleCat ℤ)

/-- Ambient anchor. -/
@[instance_reducible] def ambientAnchor : Anchor (R.q.up.W M) where
  base := R.q.W M
  map := R.q.intoUp M
  mono := inferInstanceAs (Mono (R.q.intoUp M))

lemma ambientAnchor_full [Finite M] : (R.ambientAnchor M).Full :=
  inferInstanceAs (IsIso (R.q.intoUp M))

lemma trace_ambient (T : (R.q.up.W M).Part) :
    (R.ambientAnchor M).Trace T ↔ ∃ A, T = R.q.transfer A := .rfl

lemma exact_ambient (T : (R.q.up.W M).Part) :
    (R.ambientAnchor M).Exact T ↔ ∃ A, T.image (R.q.intoUp M) = csPart A := .rfl

@[instance_reducible] def labelSub : (R.ambientAnchor M).Sub ((R.label D).obj M) where
  src := (R.rect D).group R.q M
  i := R.embed D M
  j := ((R.rect D).group R.q M).arrow
  mono_i := by infer_instance
  mono_j := inferInstanceAs (Mono (Subobject.arrow _))
  range := (R.q.transfer_group (R.q_le_rect D) M).symm

def labelAnchor : Anchor ((R.label D).obj M) := (R.labelSub D M).anchor

lemma labelAnchor_full [Finite M] : (R.labelAnchor D M).Full :=
  (R.labelSub D M).full (R.ambientAnchor_full _)

lemma lift_embed : (R.labelAnchor D M).Lift (R.ambientAnchor M) (R.embed D M) :=
  (R.labelSub D M).lift_i

lemma label_exact (S) :
    (R.labelAnchor D M).Exact S ↔ (R.ambientAnchor M).Exact (S.image (R.embed D M)) :=
  (R.labelSub D M).exact_iff _

lemma ambient_exact_box (T : R.B.Privacy) {s : Set M} (h : s.Finite) :
    (R.ambientAnchor M).Exact (T.up.box R.q.up s) :=
  ⟨T.box R.q s, box_image_intoStar _ _ _ _ h⟩

variable {M} in
lemma lift_label_map {N : ModuleCat ℤ} (f : M ⟶ N) :
    (R.labelAnchor D M).Lift (R.labelAnchor D N) ((R.label D).map f) := by
  let x := f.hom.toAddMonoidHom
  refine (R.labelSub D M).natural (R.labelSub D N) _ (R.q.up.push x)
    ((R.rect D).groupMap R.q x) (R.q.push x) ?_ (R.label_embed D f)
      ((R.rect D).groupMap_arrow R.q x)
  exact (intoStar_push _ _ (fun _ ↦ R.q) x).symm

variable {D E}

lemma lift_label_inc (h : D ≤ E) :
    (R.labelAnchor D M).Lift (R.labelAnchor E M) (inc (R.labelDiagram M) h) := by
  have l : (R.rect D).group R.q M ≤ (R.rect E).group R.q M :=
    group_mono (R.rect_mono h)
  refine (R.labelSub D M).natural (R.labelSub E M) _ (𝟙 _) (Subobject.ofLE _ _ l) (𝟙 _)
    (by simp) ?_ ?_
  · rw [Category.comp_id]
    exact R.labelDiagram_embed M _
  · rw [Category.comp_id]
    exact Subobject.ofLE_arrow l

private theorem lift_split {X Y Z : R.sat.RAb} (a : Anchor X) (b : Anchor Y) (c : Anchor Z)
    (ax : a.Full) (by' : b.Full) (cz : c.Full)
    {l : X ⟶ Z} {r : Y ⟶ Z} (hl : a.Lift c l) (hr : b.Lift c r)
    (s : Z ⟶ X) (t : Z ⟶ Y)
    (hls : l ≫ s = 𝟙 _) (hrt : r ≫ t = 𝟙 _) (hlt : l ≫ t = 0) (hrs : r ≫ s = 0)
    (h : s ≫ l + t ≫ r = 𝟙 _) : c.Lift a s := by
  let N : Bool → R.sat.RAb := fun | false => X | true => Y
  let k : ∀ i, Anchor (N i) := fun | false => a | true => b
  let k' := Anchor.tuple k
  have kf : k'.Full := Anchor.tuple_full _ (fun | false => ax | true => by')
  let p : pi N ⟶ X := proj N false
  let q : pi N ⟶ Y := proj N true
  have hp : k'.Lift a p := Anchor.lift_proj k false
  have hq : k'.Lift b q := Anchor.lift_proj k true
  let f := p ≫ l + q ≫ r
  let g : Z ⟶ pi N := piLift (fun | false => s | true => t)
  have gs : g ≫ p = s := rfl
  have gt : g ≫ q = t := rfl
  have : IsIso f := by
    refine ⟨g,pi_ext ?_,?_⟩
    · rintro (_|_)
      · change _ ≫ p = _
        rw [Category.assoc, gs]
        simp [f,hls,hrs,p]
      · change _ ≫ q = _
        rw [Category.assoc, gt]
        simp [f,hlt,hrt,q]
    · simpa only [f,Preadditive.comp_add,←Category.assoc,gs,gt] using h
  have hf : k'.Lift c f := (hp.comp hl).add (hq.comp hr)
  have e : f ≫ s = p := by simp [f,hls,hrs]
  rw [← IsIso.inv_hom_id_assoc f s, e]
  exact (hf.inv kf cz).comp hp

lemma lift_label_proj [Finite M] {i} {F : R.Rect} (h : Split i D E F) :
    (R.labelAnchor D M).Lift (R.labelAnchor E M) (h.proj (R.labelDiagram M)) :=
  lift_split R (R.labelAnchor E M) (R.labelAnchor F M) (R.labelAnchor D M)
    (R.labelAnchor_full _ _) (R.labelAnchor_full _ _) (R.labelAnchor_full _ _)
    (R.lift_label_inc M h.left) (R.lift_label_inc M h.right)
    _ (h.symm.proj (R.labelDiagram M)) (h.left_proj (R.labelDiagram M)) (h.symm.left_proj (R.labelDiagram M))
    (h.symm.right_proj (R.labelDiagram M)) (h.right_proj (R.labelDiagram M)) (h.add_proj (R.labelDiagram M))

lemma lift_label_eval [Finite M] {u : Route ℝ Pole} (h : u.Valid D E) :
    (R.labelAnchor D M).Lift (R.labelAnchor E M) (h.eval (R.labelDiagram M)) := by
  induction u using route_induction generalizing D with
  | empty => rw [Valid.eval_base]; exact R.lift_label_inc M _
  | cons i s u ih =>
    rw [Valid.eval_cons]
    exact (R.lift_label_inc M _).comp
      ((R.lift_label_proj M _).comp (ih (valid_cons.mp h).2))

abbrev modAnchor (m) := R.labelAnchor .base (cyc m)

lemma lift_trans {m n} (h : m ∣ n) : (R.modAnchor n).Lift (R.modAnchor m) (R.trans h) :=
  R.lift_label_map .base _

def grid : Grid (R.Wmod 0) R.W.arch where
  a := R.modAnchor 0
  i := R.wincl
  exact_ball r := by
    apply (R.label_exact ..).mpr
    erw [R.V_ibox .base]
    exact R.ambient_exact_box (cyc 0) (R.rect .base) (by exact Set.finite_Icc (0:ℤ) (⌊r⌋₊:ℤ))
  round := R.V_round .base

def paint : PaintKit R where
  toKit := R.grid.kit R.W.finite
  lattice I _ :=
    (R.grid.tuple I).standard_trace _ (R.grid.tuple I).a.trace_top

variable {I : Type} [Finite I] {m : ℕ}

abbrev modAnchors (m : ℕ) (I : Type) [Finite I] : Anchor (Tuple (R.Wmod m) I) :=
  Anchor.tuple (fun _ ↦ R.modAnchor m)

theorem paint_disc {A : Subobject (Power (R.Wmod 0) I)}
    (h : (R.modAnchors 0 I).Trace (Power.coords A)) : R.paint.disc.Good A :=
  (R.paint.disc_good A).mpr ((R.grid.tuple I).standard_trace _ h)

theorem paint_finite {A : Subobject (Power (R.Wmod m) I)}
    (h : (R.modAnchors m I).Trace (Power.coords A)) : (R.paint.finite m).Good A := by
  rw [R.paint.descends m A]
  apply R.paint_disc
  rw [Power.coords_pull]
  refine h.preimage (Anchor.lift_tuple _ fun i ↦ ?_)
  exact ((Anchor.lift_proj (fun _ : I ↦ R.modAnchor 0) i).comp (R.lift_trans (dvd_zero m)))

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
