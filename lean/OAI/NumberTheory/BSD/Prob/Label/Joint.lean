module

public import OAI.NumberTheory.BSD.Prob.Label.Covers

import OAI.NumberTheory.BSD.Prob.Label.World

/-!
# Joint labels

On standard Borel targets, a joint label exists iff the marginals commute.
Whenever it exists, it is unique (unconditionally on targets).

* `z.IsPair x y` if `z` has marginals `x`, `y`. Then `z = x.pair y`.
  Use also `x.Comm y` API for standard Borel labels.
* `z.IsJoint x` if `z` has marginals `x i`. Then `z = joint x`.
  Use also `Compatible x` API for standard Borel labels.

See also Label.RV for ergonomic calculations on a common label space.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal Topology

namespace OAI.NumberTheory.BSD

variable {L M : Type*} [RankLat L] [RankLat M]
variable {α : Type*} [MeasurableSpace α]
variable {β γ δ : Type*} [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
variable {P : Cell L → Prop} {R : Cell L → Cell M → Prop}

lemma Cell.closedRel_eq : Cell.ClosedRel (Eq (α := Cell L)) where
  top := rfl
  compl := congrArg compl
  meet _ _ := congrArg₂ Cell.meet
  isClosed := isClosed_eq continuous_fst continuous_snd

lemma Cell.Closed.closedRel (h : Cell.Closed P) :
    Cell.ClosedRel (fun p (_ : Cell M) => P p) where
  top := h.top
  compl := h.compl
  meet hp _ := h.meet hp
  isClosed := h.isClosed.preimage continuous_fst

namespace Label

lemma rel_eq {x y : Label L α} : x.Rel Eq y ↔ x = y :=
  ⟨ext_cell, by rintro rfl; exact fun _ _ => rfl⟩

/-! ### Pairs -/

section Pair

structure IsPair (z : Label L (α × β)) (x : Label L α) (y : Label L β) : Prop where
  fst : z.map Prod.fst = x
  snd : z.map Prod.snd = y

lemma isPair_map (z : Label L (α × β)) : z.IsPair (z.map Prod.fst) (z.map Prod.snd) := ⟨rfl,rfl⟩

variable {z : Label L (α × β)} {x : Label L α} {y : Label L β}
variable {z' : Label M (α × β)} {x' : Label M α} {y' : Label M β}

open MeasurableSpace in
lemma IsPair.rel (hz : z.IsPair x y) (hz' : z'.IsPair x' y') (hR : Cell.ClosedRel R)
    (hx : x.Rel R x') (hy : y.Rel R y') : z.Rel R z' := by
  have e := congrArg₂ (· ⊔ ·)
    (comap_eq_generateFrom inferInstance (Prod.fst : α × β → α))
    (comap_eq_generateFrom inferInstance (Prod.snd : α × β → β))
  refine rel_of_generateFrom (e.trans generateFrom_sup_generateFrom) hR ?_
  rintro _ (⟨s,hs,rfl⟩ | ⟨s,hs,rfl⟩)
  · rw [← cell_map _ measurable_fst hs, ← cell_map _ measurable_fst hs, hz.fst, hz'.fst]
    exact hx s hs
  · rw [← cell_map _ measurable_snd hs, ← cell_map _ measurable_snd hs, hz.snd, hz'.snd]
    exact hy s hs

lemma IsPair.all (hz : z.IsPair x y) (hP : Cell.Closed P)
    (hx : x.All P) (hy : y.All P) : z.All P :=
  (hz.rel hz hP.closedRel (fun s _ => hx s) (fun s _ => hy s)).all

lemma IsPair.unique (hz : z.IsPair x y) {w : Label L (α × β)} (hw : w.IsPair x y) : z = w :=
  rel_eq.mp (hz.rel hw Cell.closedRel_eq (rel_eq.mpr rfl) (rel_eq.mpr rfl))

lemma ext_prod {w : Label L (α × β)}
    (hf : z.map Prod.fst = w.map Prod.fst) (hs : z.map Prod.snd = w.map Prod.snd) :
    z = w :=
  IsPair.unique ⟨hf,hs⟩ w.isPair_map

lemma IsPair.eq_pair (hz : z.IsPair x y) : z = x.pair y := by
  have h : (x.pair y).map Prod.fst = x ∧ (x.pair y).map Prod.snd = y :=
    choose_spec (p := fun w => w.map Prod.fst = x ∧ w.map Prod.snd = y) ⟨z,hz.fst,hz.snd⟩
  exact hz.unique ⟨h.1,h.2⟩

lemma eq_pair (hf : z.map Prod.fst = x) (hs : z.map Prod.snd = y) :
    z = x.pair y :=
  IsPair.eq_pair ⟨hf,hs⟩

@[simp] lemma pair_fst_snd (z : Label L (α × β)) :
    (z.map Prod.fst).pair (z.map Prod.snd) = z :=
  z.isPair_map.eq_pair.symm

namespace IsPair
variable (hz : z.IsPair x y)
include hz

lemma covers_fst : z.Covers x := hz.fst ▸ z.covers_map measurable_fst
lemma covers_snd : z.Covers y := hz.snd ▸ z.covers_map measurable_snd

lemma comm : x.Comm y := hz.covers_fst.comm_left hz.covers_snd.comm

lemma preserves {u : L} (hx : x.Preserves u) (hy : y.Preserves u) : z.Preserves u :=
  hz.all (Cell.closed_preserves u) hx hy

lemma comm_left {w : Label L γ} (hx : x.Comm w) (hy : y.Comm w) : z.Comm w :=
  hz.all w.closed_comm hx hy

lemma covers {w : Label L γ} (hx : w.Covers x) (hy : w.Covers y) : w.Covers z :=
  covers_iff_all.mpr (hz.all w.closed_range_cell (covers_iff_all.mp hx) (covers_iff_all.mp hy))

lemma cell_prod {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    z.cell (s ×ˢ t) = (x.cell s).meet (y.cell t) := by
  rw [← hz.fst, ← hz.snd, cell_map _ measurable_fst hs, cell_map _ measurable_snd ht]
  exact z.cell_inter (measurable_snd ht)

lemma ev_prod {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    z.ev (s ×ˢ t) = x.ev s ⊓ y.ev t := by
  rw [← yes_cell, hz.cell_prod hs ht, (hz.comm s t).yes_meet]; rfl

lemma swap : (z.map Prod.swap).IsPair y x :=
  ⟨(z.map_map measurable_fst measurable_swap).trans hz.snd,
    (z.map_map measurable_snd measurable_swap).trans hz.fst⟩

lemma of_push {f : L → M} (hp : z.Push f z')
    (hx : x.Push f x') (hy : y.Push f y') : z'.IsPair x' y' :=
  ⟨(hp.map measurable_fst).unique (by rw [hz.fst]; exact hx),
    (hp.map measurable_snd).unique (by rw [hz.snd]; exact hy)⟩

end IsPair

section
variable (w : Label L γ) {f : γ → α} {g : γ → β}

lemma isPair_map_prodMk' (hf : AEMeasurable f w.mass) (hg : AEMeasurable g w.mass) :
    (w.map fun c => (f c, g c)).IsPair (w.map f) (w.map g) :=
  ⟨w.map_map' measurable_fst.aemeasurable (hf.prodMk hg),
    w.map_map' measurable_snd.aemeasurable (hf.prodMk hg)⟩

lemma isPair_map_prodMk (hf : Measurable f) (hg : Measurable g) :
    (w.map fun c => (f c, g c)).IsPair (w.map f) (w.map g) :=
  isPair_map_prodMk' _ hf.aemeasurable hg.aemeasurable

lemma pair_map' (hf : AEMeasurable f w.mass) (hg : AEMeasurable g w.mass) :
    (w.map f).pair (w.map g) = w.map (fun c => (f c, g c)) :=
  (w.isPair_map_prodMk' hf hg).eq_pair.symm

lemma pair_map (hf : Measurable f) (hg : Measurable g) :
    (w.map f).pair (w.map g) = w.map (fun c => (f c, g c)) :=
  w.pair_map' hf.aemeasurable hg.aemeasurable

end

lemma pair_self (x : Label L α) : x.pair x = x.map (fun a => (a,a)) := by
  simpa only [id_eq, map_id] using x.pair_map measurable_id measurable_id

lemma pair_const (x : Label L α) (b : β) :
    x.pair (const b) = x.map (fun a => (a,b)) := by
  simpa only [id_eq, map_id, map_const] using x.pair_map measurable_id (measurable_const (a := b))

lemma const_pair (a : α) (y : Label L β) :
    (const a).pair y = y.map (fun b => (a,b)) := by
  simpa only [id_eq, map_id, map_const] using y.pair_map (measurable_const (a := a)) measurable_id

@[simp] lemma const_pair_const (a : α) (b : β) :
    ((const a).pair (const b) : Label L _) = const (a,b) := by
  rw [const_pair, const_map _ (by fun_prop)]

lemma IsPair.map' (hz : z.IsPair x y) {f : α → γ} {g : β → δ}
    (hf : AEMeasurable f x.mass) (hg : AEMeasurable g y.mass) :
    (z.map (Prod.map f g)).IsPair (x.map f) (y.map g) := by
  rw [← hz.fst] at hf ⊢; rw [← hz.snd] at hg ⊢
  rw [map_map' _ hf measurable_fst.aemeasurable, map_map' _ hg measurable_snd.aemeasurable]
  exact z.isPair_map_prodMk' (z.comp_aemeasurable hf measurable_fst.aemeasurable)
    (z.comp_aemeasurable hg measurable_snd.aemeasurable)

lemma IsPair.map (hz : z.IsPair x y) {f : α → γ} {g : β → δ}
    (hf : Measurable f) (hg : Measurable g) :
    (z.map (Prod.map f g)).IsPair (x.map f) (y.map g) :=
  hz.map' hf.aemeasurable hg.aemeasurable

namespace Comm

variable [StandardBorelSpace α] [StandardBorelSpace β] (h : x.Comm y)
include h

lemma isPair : (x.pair y).IsPair x y := by
  rcases subsingleton_or_nontrivial L with _|_
  · exact ⟨Subsingleton.elim .., Subsingleton.elim ..⟩
  have := x.nonempty_value
  have := y.nonempty_value
  obtain ⟨Ω,_,w,hw,_⟩ := h.compatible.exists_label
  obtain ⟨f,hf,he⟩ := Covers.factor (show w.Covers x from subset_union_left.trans hw)
  obtain ⟨g,hg,he'⟩ := Covers.factor (show w.Covers y from subset_union_right.trans hw)
  rw [← he, ← he', w.pair_map hf hg]
  exact w.isPair_map_prodMk hf hg

lemma fst : (x.pair y).map Prod.fst = x := h.isPair.fst
lemma snd : (x.pair y).map Prod.snd = y := h.isPair.snd

lemma rel_pair (k : x'.Comm y') (hR : Cell.ClosedRel R)
    (hx : x.Rel R x') (hy : y.Rel R y') : (x.pair y).Rel R (x'.pair y') :=
  h.isPair.rel k.isPair hR hx hy

lemma all_pair (hP : Cell.Closed P) (hx : x.All P) (hy : y.All P) :
    (x.pair y).All P :=
  h.isPair.all hP hx hy

lemma preserves_pair {u : L} (hx : x.Preserves u) (hy : y.Preserves u) :
    (x.pair y).Preserves u :=
  h.isPair.preserves hx hy

lemma pair_comm {z : Label L γ} (hx : x.Comm z) (hy : y.Comm z) :
    (x.pair y).Comm z :=
  h.isPair.comm_left hx hy

lemma comm_pair {z : Label L γ} (hx : z.Comm x) (hy : z.Comm y) :
    z.Comm (x.pair y) :=
  (h.pair_comm hx.symm hy.symm).symm

lemma covers_pair {z : Label L γ} (hx : z.Covers x) (hy : z.Covers y) :
    z.Covers (x.pair y) :=
  h.isPair.covers hx hy

lemma cell_prod {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (x.pair y).cell (s ×ˢ t) = (x.cell s).meet (y.cell t) :=
  h.isPair.cell_prod hs ht

lemma ev_prod {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (x.pair y).ev (s ×ˢ t) = x.ev s ⊓ y.ev t :=
  h.isPair.ev_prod hs ht

lemma map_swap : (x.pair y).map Prod.swap = y.pair x := h.isPair.swap.eq_pair

lemma pair_map' {f : α → γ} {g : β → δ}
    (hf : AEMeasurable f x.mass) (hg : AEMeasurable g y.mass) :
    (x.map f).pair (y.map g) = (x.pair y).map (Prod.map f g) :=
  (h.isPair.map' hf hg).eq_pair.symm

lemma pair_map {f : α → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g) :
    (x.map f).pair (y.map g) = (x.pair y).map (Prod.map f g) :=
  (h.isPair.map hf hg).eq_pair.symm

end Comm

end Pair

/-! ### Triples -/

lemma triple_map' (w : Label L δ) {f : δ → α} {g : δ → β} {h : δ → γ}
    (hf : AEMeasurable f w.mass) (hg : AEMeasurable g w.mass) (hh : AEMeasurable h w.mass) :
    (w.map f).triple (w.map g) (w.map h) = w.map (fun d => ((f d,g d),h d)) := by
  rw [triple, w.pair_map' hf hg, w.pair_map' (hf.prodMk hg) hh]

lemma triple_map (w : Label L δ) {f : δ → α} {g : δ → β} {h : δ → γ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    (w.map f).triple (w.map g) (w.map h) = w.map (fun d => ((f d,g d),h d)) :=
  w.triple_map' hf.aemeasurable hg.aemeasurable hh.aemeasurable

lemma eq_triple {w : Label L ((α × β) × γ)} {x : Label L α} {y : Label L β} {z : Label L γ}
    (hx : w.map (·.1.1) = x) (hy : w.map (·.1.2) = y) (hz : w.map Prod.snd = z) :
    w = x.triple y z := by
  rw [← hx, ← hy, ← hz, w.triple_map (by fun_prop) (by fun_prop) measurable_snd]
  exact w.map_id.symm

section
variable [StandardBorelSpace α] [StandardBorelSpace β] [StandardBorelSpace γ]
  {x : Label L α} {y : Label L β} {z : Label L γ}
  (h : x.Comm y) (hx : x.Comm z) (hy : y.Comm z)

include h hx hy

lemma Comm.triple₁ : (x.triple y z).map (·.1.1) = x :=
  ((map_map _ measurable_fst measurable_fst).symm.trans
    (by rw [triple, (h.pair_comm hx hy).fst, h.fst]))

lemma Comm.triple₂ : (x.triple y z).map (·.1.2) = y :=
  ((map_map _ measurable_snd measurable_fst).symm.trans
    (by rw [triple, (h.pair_comm hx hy).fst, h.snd]))

lemma Comm.triple₃ : (x.triple y z).map Prod.snd = z :=
  (h.pair_comm hx hy).snd

lemma Comm.pair_assoc :
    ((x.pair y).pair z).map (fun t => (t.1.1, t.1.2, t.2)) = x.pair (y.pair z) := by
  apply eq_pair
  · exact (map_map _ measurable_fst (by fun_prop)).trans (h.triple₁ hx hy)
  rw [map_map _ measurable_snd (by fun_prop)]
  apply eq_pair
  · exact (map_map _ measurable_fst (by fun_prop)).trans (h.triple₂ hx hy)
  · exact (map_map _ measurable_snd (by fun_prop)).trans (h.triple₃ hx hy)

end

/-! ### Families -/

variable {ι : Type*} {A : ι → Type*} [∀ i, MeasurableSpace (A i)]

structure IsJoint (z : Label L (∀ i, A i)) (x : ∀ i, Label L (A i)) : Prop where
  eval (i : ι) : z.map (fun a => a i) = x i

lemma isJoint_map (z : Label L (∀ i, A i)) : z.IsJoint (fun i => z.map (fun a => a i)) :=
  ⟨fun _ => rfl⟩

/-- All the labels commute with one another. -/
def Compatible (x : ∀ i, Label L (A i)) : Prop :=
  ∀ i j, (x i).Comm (x j)

variable {z : Label L (∀ i, A i)} {x : ∀ i, Label L (A i)}
variable {z' : Label M (∀ i, A i)} {x' : ∀ i, Label M (A i)}

open MeasurableSpace in
lemma IsJoint.rel (hz : z.IsJoint x) (hz' : z'.IsJoint x') (hR : Cell.ClosedRel R)
    (hx : ∀ i, (x i).Rel R (x' i)) : z.Rel R z' := by
  have e := iSup_congr fun i : ι =>
    comap_eq_generateFrom inferInstance (fun a : ∀ i, A i => a i)
  refine rel_of_generateFrom (e.trans (iSup_generateFrom _)) hR ?_
  intro _ ht
  obtain ⟨i,s,hs,rfl⟩ := mem_iUnion.mp ht
  rw [← cell_map _ (measurable_pi_apply i) hs, ← cell_map _ (measurable_pi_apply i) hs,
    hz.eval i, hz'.eval i]
  exact hx i s hs

lemma IsJoint.all (hz : z.IsJoint x) (hP : Cell.Closed P)
    (hx : ∀ i, (x i).All P) : z.All P :=
  (hz.rel hz hP.closedRel (fun i s _ => hx i s)).all

lemma IsJoint.unique (hz : z.IsJoint x) {w : Label L (∀ i, A i)} (hw : w.IsJoint x) : z = w :=
  rel_eq.mp (hz.rel hw Cell.closedRel_eq (fun _ => rel_eq.mpr rfl))

lemma ext_pi {w : Label L (∀ i, A i)}
    (h : ∀ i, z.map (fun a => a i) = w.map (fun a => a i)) : z = w :=
  IsJoint.unique ⟨h⟩ w.isJoint_map

lemma IsJoint.eq_joint (hz : z.IsJoint x) : z = joint x :=
  hz.unique ⟨choose_spec (p := fun w : Label L (∀ i, A i) => ∀ i, w.map (fun a => a i) = x i)
    ⟨z,hz.eval⟩⟩

lemma eq_joint (h : ∀ i, z.map (fun a => a i) = x i) : z = joint x :=
  IsJoint.eq_joint ⟨h⟩

@[simp] lemma joint_eval (z : Label L (∀ i, A i)) :
    joint (fun i => z.map (fun a => a i)) = z :=
  z.isJoint_map.eq_joint.symm

namespace IsJoint
variable (hz : z.IsJoint x)
include hz

lemma covers_eval (i : ι) : z.Covers (x i) :=
  hz.eval i ▸ z.covers_map (measurable_pi_apply i)

lemma compatible : Compatible x :=
  fun i j => (hz.covers_eval i).comm_left (hz.covers_eval j).comm

lemma preserves {u : L} (hx : ∀ i, (x i).Preserves u) : z.Preserves u :=
  hz.all (Cell.closed_preserves u) hx

lemma comm_left {w : Label L α} (hx : ∀ i, (x i).Comm w) : z.Comm w :=
  hz.all w.closed_comm hx

lemma covers {w : Label L α} (hx : ∀ i, w.Covers (x i)) : w.Covers z :=
  covers_iff_all.mpr (hz.all w.closed_range_cell (fun i => covers_iff_all.mp (hx i)))

lemma ev_pi {I : Set ι} {s : ∀ i, Set (A i)} (hI : I.Countable)
    (hs : ∀ i ∈ I, MeasurableSet (s i)) :
    z.ev (I.pi s) = ⨅ i ∈ I, (x i).ev (s i) := by
  have := hI.to_subtype
  have e : I.pi s = ⋂ i : I, (fun a : ∀ i, A i => a i) ⁻¹' s i := by ext; simp
  rw [e, ev_iInter _ (fun i : I => measurable_pi_apply _ (hs i i.property)), iInf_subtype']
  refine iInf_congr ?_
  intro i
  rw [← hz.eval, ev_map _ (measurable_pi_apply _) (hs i i.property)]

lemma reindex {κ : Type*} (f : κ → ι) :
    (z.map (fun a j => a (f j))).IsJoint (fun j => x (f j)) :=
  ⟨fun j => (z.map_map (measurable_pi_apply j) (by fun_prop)).trans (hz.eval _)⟩

lemma pair (i j : ι) :
    (z.map (fun a => (a i, a j))).IsPair (x i) (x j) :=
  hz.eval i ▸ hz.eval j ▸ z.isPair_map_prodMk (measurable_pi_apply i) (measurable_pi_apply j)

lemma of_push {f : L → M} (hp : z.Push f z') (hx : ∀ i, (x i).Push f (x' i)) :
    z'.IsJoint x' :=
  ⟨fun i => (hp.map (measurable_pi_apply i)).unique (by rw [hz.eval]; exact hx i)⟩

end IsJoint

section
variable (w : Label L α) {f : ∀ i, α → A i}

lemma isJoint_map_pi' [Countable ι] (hf : ∀ i, AEMeasurable (f i) w.mass) :
    (w.map (fun a i => f i a)).IsJoint (fun i => w.map (f i)) :=
  ⟨fun i => w.map_map' (measurable_pi_apply i).aemeasurable (AEMeasurable.of_eval hf)⟩

lemma isJoint_map_pi (hf : ∀ i, Measurable (f i)) :
    (w.map (fun a i => f i a)).IsJoint (fun i => w.map (f i)) :=
  ⟨fun i => w.map_map (measurable_pi_apply i) (Measurable.of_eval hf)⟩

lemma joint_map' [Countable ι] (hf : ∀ i, AEMeasurable (f i) w.mass) :
    joint (fun i => w.map (f i)) = w.map (fun a i => f i a) :=
  (w.isJoint_map_pi' hf).eq_joint.symm

lemma joint_map (hf : ∀ i, Measurable (f i)) :
    joint (fun i => w.map (f i)) = w.map (fun a i => f i a) :=
  (w.isJoint_map_pi hf).eq_joint.symm

end

@[simp] lemma joint_const (a : ∀ i, A i) :
    (joint (fun i => const (a i)) : Label L _) = const a :=
  (eq_joint (fun i => const_map _ (measurable_pi_apply i))).symm

variable {B : ι → Type*} [∀ i, MeasurableSpace (B i)] {f : ∀ i, A i → B i}

lemma IsJoint.map' [Countable ι] (hz : z.IsJoint x)
    (hf : ∀ i, AEMeasurable (f i) (x i).mass) :
    (z.map (fun a i => f i (a i))).IsJoint (fun i => (x i).map (f i)) := by
  have he : (fun i => z.map (fun a => a i)) = x := funext hz.eval
  subst x
  simp only [map_map' _ (hf _) (measurable_pi_apply _).aemeasurable]
  exact z.isJoint_map_pi' fun i => z.comp_aemeasurable (hf i) (measurable_pi_apply _).aemeasurable

lemma IsJoint.map (hz : z.IsJoint x) (hf : ∀ i, Measurable (f i)) :
    (z.map (fun a i => f i (a i))).IsJoint (fun i => (x i).map (f i)) := by
  rw [← funext hz.eval]
  simp only [map_map _ (hf _) (measurable_pi_apply _)]
  exact z.isJoint_map_pi fun i => (hf i).comp (measurable_pi_apply i)

lemma compatible_iff_pairwise : Compatible x ↔ Pairwise (fun i j => (x i).Comm (x j)) := by
  refine ⟨fun h i j _ => h i j, fun h i j => ?_⟩
  rcases eq_or_ne i j with rfl|hne
  · exact comm_self _
  exact h hne

namespace Compatible
variable (h : Compatible x)
include h

lemma reindex {κ : Type*} (f : κ → ι) : Compatible (fun j => x (f j)) :=
  fun _ _ => h _ _

lemma map' (hf : ∀ i, AEMeasurable (f i) (x i).mass) :
    Compatible (fun i => (x i).map (f i)) :=
  fun i j => (h i j).map' (hf i) (hf j)

lemma map (hf : ∀ i, Measurable (f i)) : Compatible (fun i => (x i).map (f i)) :=
  h.map' fun i => (hf i).aemeasurable

variable [∀ i, StandardBorelSpace (A i)]

lemma isJoint : (joint x).IsJoint x := by
  rcases subsingleton_or_nontrivial L with _|_
  · exact ⟨fun _ => Subsingleton.elim ..⟩
  have hn (i : ι) := (x i).nonempty_value
  obtain ⟨Ω,_,w,hw,_⟩ := (compatible_iUnion h).exists_label
  have hc (i : ι) : w.Covers (x i) := (subset_iUnion _ i).trans hw
  choose f hf he using fun i => (hc i).factor
  rw [← funext he, w.joint_map hf]
  exact w.isJoint_map_pi hf

lemma eval (i : ι) : (joint x).map (fun a => a i) = x i := h.isJoint.eval i

lemma rel_joint (k : Compatible x') (hR : Cell.ClosedRel R)
    (hx : ∀ i, (x i).Rel R (x' i)) : (joint x).Rel R (joint x') :=
  h.isJoint.rel k.isJoint hR hx

lemma all_joint (hP : Cell.Closed P) (hx : ∀ i, (x i).All P) : (joint x).All P :=
  h.isJoint.all hP hx

lemma preserves_joint {u : L} (hx : ∀ i, (x i).Preserves u) :
    (joint x).Preserves u :=
  h.isJoint.preserves hx

lemma joint_comm {w : Label L α} (hx : ∀ i, (x i).Comm w) : (joint x).Comm w :=
  h.isJoint.comm_left hx

lemma comm_joint {w : Label L α} (hx : ∀ i, w.Comm (x i)) : w.Comm (joint x) :=
  (h.joint_comm fun i => (hx i).symm).symm

lemma covers_joint {w : Label L α} (hx : ∀ i, w.Covers (x i)) : w.Covers (joint x) :=
  h.isJoint.covers hx

lemma ev_pi {I : Set ι} {s : ∀ i, Set (A i)} (hI : I.Countable)
    (hs : ∀ i ∈ I, MeasurableSet (s i)) :
    (joint x).ev (I.pi s) = ⨅ i ∈ I, (x i).ev (s i) :=
  h.isJoint.ev_pi hI hs

lemma joint_reindex {κ : Type*} (f : κ → ι) :
    joint (fun j => x (f j)) = (joint x).map (fun a j => a (f j)) :=
  (h.isJoint.reindex f).eq_joint.symm

lemma pair (i j : ι) :
    (x i).pair (x j) = (joint x).map (fun a => (a i, a j)) :=
  (h.isJoint.pair i j).eq_pair.symm

lemma joint_map' [Countable ι] (hf : ∀ i, AEMeasurable (f i) (x i).mass) :
    joint (fun i => (x i).map (f i)) = (joint x).map (fun a i => f i (a i)) :=
  (h.isJoint.map' hf).eq_joint.symm

lemma joint_map (hf : ∀ i, Measurable (f i)) :
    joint (fun i => (x i).map (f i)) = (joint x).map (fun a i => f i (a i)) :=
  (h.isJoint.map hf).eq_joint.symm

end Compatible

end Label

end OAI.NumberTheory.BSD
