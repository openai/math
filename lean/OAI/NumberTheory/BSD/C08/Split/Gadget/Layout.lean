module

public import OAI.NumberTheory.BSD.C08.Split.Gadget.Scene
public import OAI.NumberTheory.BSD.C08.Split.Gadget.Bank
public import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
public import OAI.NumberTheory.BSD.C08.Split.Measure

/-!
# Scene layout

Physical realization of the configuration. We also place it inside a larger ambient
with many independent external nodes.

* `space X T` has bracketing (X X) ((H U) V). The cut there is guarded by the two X wires.
* `block e` selects seven nodes (two sites at each side and the external nodes).
  All query tests on an edge e come via this slot from fixed seven-node tests.
* `big X Z` has bracketing (X X) (Z Z) where Z is another n-site bank.
  For e=(i,j) identify H,U with sites i,j in the first Z; V with site i in the second.
  Thus matching edges use disjoint seven-node slots, and observed links at site i
  (or j) have consistent positions across all edges.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C08.Split.GadgetProof

open Finset
open scoped BigOperators
open HeckeWeil.AR ShaFiniteness Stage Stage.Obj

namespace Layout
open Scene

-- Use the standing category assumptions throughout.
set_option linter.unusedSectionVars false

variable {C : Stage} [C.Full] [C.Tensor] [C.TensorFlat] [C.TensorVol] [Slot.Core C]

variable {T X Y Z : C.Obj} {L n m : ℕ}

section

/-- As `Joint.sum_tens`, using a single source object. -/
lemma sum_joint {I J : Type} {p : I → Slot T X} {q : J → Slot T Y}
    (hp : Slot.Joint p) (hq : Slot.Joint q) :
    Slot.Joint (Sum.elim (fun i => (Slot.left X Y).comp (p i))
      (fun j => (Slot.right X Y).comp (q j))) := by
  let s := Slot.sum (fun i => (Slot.left X Y).comp (p i))
    (fun j => (Slot.right X Y).comp (q j))
  apply (hp.sum_tens hq).of_supported_singleton id Function.injective_id
  rintro (i|j)
  · exact Slot.supported_singleton s (.inl i)
  · exact Slot.supported_singleton s (.inr j)

lemma sum_joint_of_cover {I J K : Type} {p : I → Slot T X} {q : J → Slot T Y}
    (hp : Slot.Joint p) (hq : Slot.Joint q)
    (f : I → K) (g : J → K) (h : Function.Surjective (Sum.elim f g))
    {s : K → Slot T (X ⊗ₒ Y)}
    (l : ∀ i, s (f i) = (Slot.left _ _).comp (p i))
    (r : ∀ j, s (g j) = (Slot.right _ _).comp (q j)) : Slot.Joint s := by
  apply Slot.Joint.of_reindex _ h
  have eq : (fun i => s (Sum.elim f g i)) =
      Sum.elim (fun i => (Slot.left X Y).comp (p i))
        (fun j => (Slot.right X Y).comp (q j)) := by
    funext i
    cases i with
    | inl i => exact l i
    | inr j => exact r j
  rw [eq]
  exact sum_joint hp hq

lemma jointOne (X : C.Obj) : Slot.Joint (fun _ : Unit => Slot.id X) :=
  Slot.joint_subsingleton _

end

/-- Left/right side. -/
def side (X : C.Obj) : Bool → Slot X (X ⊗ₒ X)
  | false => Slot.left ..
  | true => Slot.right ..

lemma side_joint (X : C.Obj) : Slot.Joint (side X) := by
  apply sum_joint_of_cover (jointOne X) (jointOne X) (fun _ => false) (fun _ => true)
  · rintro (_ | _)
    · exact ⟨.inl (), rfl⟩
    · exact ⟨.inr (), rfl⟩
  · exact fun _ => (Slot.comp_id _).symm
  · exact fun _ => (Slot.comp_id _).symm

lemma side_tens (p : Slot X Y) (a) :
    (p.tens p).comp (side X a) = (side Y a).comp p := by
  cases a
  · exact Slot.tens_comp_left ..
  · exact Slot.tens_comp_right ..

abbrev ports (T : C.Obj) := (T ⊗ₒ T) ⊗ₒ T

def port (T : C.Obj) : Port → Slot T (ports T)
  | none => (Slot.left _ _).comp (Slot.left T T)
  | some false => (Slot.left _ _).comp (Slot.right T T)
  | some true => Slot.right _ _

lemma port_joint (T : C.Obj) : Slot.Joint (port T) := by
  apply sum_joint_of_cover (side_joint T) (jointOne T) (fun a => if a then U else H) (fun _ => V)
  · rintro (_|(_|_))
    · exact ⟨.inl false,rfl⟩
    · exact ⟨.inl true,rfl⟩
    · exact ⟨.inr (),rfl⟩
  · rintro (_|_) <;> rfl
  · exact fun _ => (Slot.comp_id _).symm

def outPort (T : C.Obj) : Slot (T ⊗ₒ T) (ports T) :=
  (Slot.right T T).tens (Slot.id T)

abbrev space (X T : C.Obj) := (X ⊗ₒ X) ⊗ₒ ports T

def wire (X T : C.Obj) (a : Bool) : Slot X (space X T) :=
  (Slot.left _ _).comp (side X a)

def path (X T : C.Obj) (a : Bool) (t : Port) : Slot (X ⊗ₒ T) (space X T) :=
  (side X a).tens (port T t)

def outer (X T : C.Obj) : Slot (T ⊗ₒ T) (space X T) :=
  (Slot.right _ _).comp (outPort T)

/-- Gate with arbitrary ports object for reuse. -/
def gate (Y : C.Obj) (A : X.Cut) : ((X ⊗ₒ X) ⊗ₒ Y).Cut :=
  (Slot.left _ _).cut (A ⊗ₛ A)

lemma gate_len (A : X.Cut) (h : len A = 1) (hy : Y.vol = 1) :
    len (gate Y A) = 1 := by
  rw [gate, (Slot.backed_left ..).len_cut, Cut.len_tens, h, hy, mul_one, mul_one]

variable (b : Bank T n X) (d : Device T L) (A : X.Cut) (hA : len A = 1)

/-- Scene realized via slots in the physical layout. -/
def scene (hA : len A = 1) : Scene (space X T) n L where
  Y := gate (ports T) A
  lenY := gate_len _ hA (by simp [ports, d.vol])
  link a i t := (b.link d i).place (path X T a t)
  edge a e := (b.edge d e).place (wire X T a)
  outer := d.test.place (outer X T)

lemma sceneY (a : Bool) :
    (scene b d A hA).Y = (wire X T a).cut A ⊓ (wire X T (!a)).cut A := by
  change gate _ _ = _
  rw [gate, wire, wire, Slot.comp_cut, Slot.comp_cut, ← Slot.cut_inf]
  cases a
  · simp only [Bool.not_false, side, Slot.left_cut, Slot.right_cut]
    rw [← Cut.tens_eq_inf]
  · rw [inf_comm]
    simp only [Bool.not_true, side, Slot.left_cut, Slot.right_cut]
    rw [← Cut.tens_eq_inf]

lemma sceneY_link (a : Bool) (t : Port) :
    (scene b d A hA).Y =
      (path X T a t).cut ((Slot.left X T).cut A) ⊓ (wire X T (!a)).cut A := by
  rw [← Slot.comp_cut, path, Slot.tens_comp_left]
  exact sceneY ..

lemma wire_apart (X T : C.Obj) (a : Bool) :
    (wire X T a).Apart (wire X T (!a)) :=
  ((side_joint X).apart (show a ≠ !a by cases a <;> decide)).post _

lemma path_apart (X T : C.Obj) (a : Bool) (t : Port) :
    (path X T a t).Apart (wire X T (!a)) := by
  have h := (((side_joint X).apart (show a ≠ !a by cases a <;> decide)).tens
      (Slot.apart_unit_right (port T t))).pre_right (Slot.left X C.unit)
  rw [Slot.tens_comp_left] at h
  exact h

/-! ## Seven-node block -/

abbrev seven (T : C.Obj) := space (T ⊗ₒ T) T

def sites (T : C.Obj) (u : Bool × Bool) : Slot T ((T ⊗ₒ T) ⊗ₒ (T ⊗ₒ T)) :=
  (side (T ⊗ₒ T) u.1).comp (side T u.2)

def node (T : C.Obj) : Node → Slot T (seven T) :=
  Sum.elim (fun u => (Slot.left _ _).comp (sites T u))
    (fun t => (Slot.right _ _).comp (port T t))

lemma node_joint (T : C.Obj) : Slot.Joint (node T) := by
  apply sum_joint _ (port_joint T)
  apply sum_joint_of_cover (side_joint T) (side_joint T) (fun i => (false,i)) (fun i => (true,i))
  · rintro ⟨(_|_),i⟩
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr i,rfl⟩
  · exact fun _ => rfl
  · exact fun _ => rfl

def sitePair (e : Edge n) : Slot (T ⊗ₒ T) X := b.joint.pair e.i e.j e.ne

lemma sitePair_side (e : Edge n) (a : Bool) :
    (sitePair b e).comp (side T a) = b.site (e.atBit a) := by
  cases a
  · exact Slot.pair_comp_left ..
  · exact Slot.pair_comp_right ..

def block (e : Edge n) : Slot (seven T) (space X T) :=
  ((sitePair b e).tens (sitePair b e)).tens (Slot.id (ports T))

private lemma block_inl (e : Edge n) (a i) :
    (block b e).comp (node T (.inl (a,i))) =
      (wire X T a).comp (b.site (e.atBit i)) := by
  rw [node, Sum.elim_inl, block, Slot.tens_comp_left_assoc, sites]
  rw [← Slot.comp_assoc ((sitePair b e).tens _), side_tens, Slot.comp_assoc,
    sitePair_side, wire, Slot.comp_assoc]

private lemma block_inr (e : Edge n) (t) :
    (block b e).comp (node T (.inr t)) =
      (Slot.right _ _).comp (port T t) := by
  simp [block,node]

def localTest (q : Query) : Test (seven T) (Fin L) :=
  d.test.place ((node_joint T).pair q.src q.dst q.ne)

lemma answer (e : Edge n) (q : Query) :
    (scene b d A hA).answer e q = (localTest d q).place (block b e) := by
  rw [localTest, Test.place_place]
  cases q with
  | link a i t =>
    change (b.link d (e.atBit i)).place (path X T a t) = _
    rw [Bank.link, Test.place_place]
    apply congrArg d.test.place
    apply Slot.ext_lr
    · rw [Slot.comp_assoc, Slot.tens_comp_left, path, Slot.tens_comp_left_assoc,
        Slot.comp_assoc (block b e), Slot.pair_comp_left, Query.src, block_inl,
        wire, Slot.comp_assoc]
    · simp [path, Query.dst, block_inr]
  | internal a =>
    change (b.edge d e).place (wire X T a) = _
    rw [Bank.edge, Test.place_place]
    apply congrArg d.test.place
    apply Slot.ext_lr
    · simp [Query.src, block_inl, Edge.atBit]
    · simp [Query.dst, block_inl, Edge.atBit]
  | external =>
    change d.test.place (outer X T) = _
    apply congrArg d.test.place
    apply Slot.ext_lr
    · simp [outer,outPort,Query.src,block_inr,U,port]
    · simp [outer,outPort,Query.dst,block_inr,V,port]

/-! ## Larger ambient -/

abbrev big (X Z : C.Obj) := (X ⊗ₒ X) ⊗ₒ (Z ⊗ₒ Z)

variable (c : Bank T n Z)

def emb (X : C.Obj) (c : Bank T n Z) (e : Edge n) : Slot (space X T) (big X Z) :=
  (Slot.id (X ⊗ₒ X)).tens ((sitePair c e).tens (c.site e.i))

lemma vol_big (X : C.Obj) (ht : T.vol = 1) (hz : Z.vol = 1) :
    (big X Z).vol = (space X T).vol := by simp [big,space,ports,ht,hz]

lemma emb_gate (e : Edge n) :
    (emb X c e).cut (scene b d A hA).Y = gate (Z ⊗ₒ Z) A := by
  change (emb X c e).cut (gate (ports T) A) = _
  rw [gate, ← Slot.comp_cut, emb, Slot.tens_comp_left, Slot.comp_id]
  rfl

private lemma match_sitePair (M : Matching n m) :
    Slot.Joint (fun k => sitePair b (M.e k)) := by
  apply b.joint.of_supported (fun k => {(M.e k).i,(M.e k).j}) _
    (fun k => b.joint.supported_pair _ _ (M.e k).ne)
  intro k j h
  have ne (a d) : (M.e k).atBit a ≠ (M.e j).atBit d := fun he =>
    h (congrArg Prod.fst (M.inj (a₁ := (k,a)) (a₂ := (j,d)) he))
  rw [Set.disjoint_insert_left, Set.disjoint_singleton_left]
  exact ⟨fun h' => h'.elim (ne false false) (ne false true),
    fun h' => h'.elim (ne true false) (ne true true)⟩

lemma match_joint (M : Matching n m) :
    Slot.Joint (fun k => (emb X c (M.e k)).comp (block b (M.e k))) := by
  simp only [emb, block, ← Slot.tens_comp, Slot.id_comp, Slot.comp_id]
  refine ((match_sitePair b M).tens (match_sitePair b M)).tens
    ((match_sitePair c M).tens (c.joint.reindex _ ?_))
  intro k j h
  exact congrArg Prod.fst (M.inj (a₁ := (k,false)) (a₂ := (j,false)) h)

abbrev triple (T : C.Obj) := (T ⊗ₒ T) ⊗ₒ T

def tripleAt (i : Fin n) : Slot (triple T) (big X Z) :=
  ((b.site i).tens (b.site i)).tens ((Slot.left Z Z).comp (c.site i))

lemma triple_joint : Slot.Joint (tripleAt b c) :=
  (b.joint.tens b.joint).tens (c.joint.post _)

def tripleTest (a : Bool) : Test (triple T) (Fin L) :=
  d.test.place ((side T a).tens (Slot.id T))

def addr : Bool → Port
  | false => H
  | true => U

private lemma port_addr (i : Bool) :
    port T (addr i) = (Slot.left _ _).comp (side T i) := by cases i <;> rfl

lemma emb_link (e : Edge n) (a i : Bool) :
    ((scene b d A hA).link a (e.atBit i) (addr i)).place (emb X c e) =
      (tripleTest d a).place (tripleAt b c (e.atBit i)) := by
  change ((b.link d (e.atBit i)).place (path X T a (addr i))).place (emb X c e) = _
  rw [Bank.link, Test.place_place, Test.place_place, tripleTest, Test.place_place]
  apply congrArg d.test.place
  rw [emb, path, ← Slot.tens_comp, ← Slot.tens_comp, Slot.id_comp, Slot.comp_id,
    port_addr, Slot.tens_comp_left_assoc, sitePair_side]
  rw [tripleAt, ← Slot.tens_comp, side_tens, Slot.comp_id]

/-! ## Using the seven-node hypothesis -/

private lemma spike_place {k : ℕ} (t : Fin k → Test X (Fin L))
    (p : Slot X Y) (good) :
    p.cut (Readout.spike t good) =
      Readout.spike (fun i => (t i).place p) good := by
  rw [Readout.spike, Readout.spike, Slot.cut_iSup]
  refine iSup_congr fun _ => ?_
  rw [Slot.cut_range, Readout.reject_map]
  rfl

lemma seven_vol (ht : T.vol = 1) : (seven T).vol = 1 := by
  simp [seven, space, ports, ht]

def onSeven {s : Fin 7 → Slot T X} (hs : Slot.Joint s) (e : E7) : Test X (Fin L) :=
  d.test.place (hs.pair e.1.1 e.1.2 e.2)

variable {K : Type} [Group K] [MetricSpace K] (val : Fin L → K) (δ : ℝ)

def spike (r : Bool) : (seven T).Cut :=
  Readout.spike (fun k => localTest d (query r k)) (ok val δ r)

lemma hit (e : Edge n) (r : Bool) (hz : Z.vol = 1) :
    (scene b d A hA).hit val δ r e =
      len (((emb X c e).comp (block b e)).cut (spike d val δ r) ⊓
        gate (Z ⊗ₒ Z) A) := by
  rw [Slot.comp_cut, ← emb_gate b d A hA c e, ← Slot.cut_inf,
    len_slot_eq _ (vol_big X d.vol hz), Scene.hit, spike, spike_place]
  have tests : (scene b d A hA).tests r e =
      fun k => (localTest d (query r k)).place (block b e) :=
    funext fun _ => answer ..
  rw [tests]

structure Excellent (α : ℝ) : Prop where
  comm (X : C.Obj) (hx : X.vol = 1) (s : Fin 7 → Slot T X)
      (hs : Slot.Joint s) (e f : E7) (l k : Fin L) :
    let p := (onSeven d hs e).p l
    let q := (onSeven d hs f).p k
    len (p*q-q*p).range ≤ α
  spike_bound (r) : len (spike d val δ r) ≤ Readout.coeff L 10 * α

def device (M : Measurement (T ⊗ₒ T) L K) (ht : T.vol = 1) : Device T L where
  vol := ht
  test := ⟨M.p, M.ortho, M.total⟩

private def sevenCell {s : Fin 7 → Slot T X} (hs : Slot.Joint s)
    (y : E7 → Fin L) : X.Cut :=
  ⨅ e, (onSeven d hs e).block (y e)

private lemma sevenCell_le {s : Fin 7 → Slot T X} (hs : Slot.Joint s)
    (y : E7 → Fin L) (e : E7) :
    sevenCell d hs y ≤ (onSeven d hs e).block (y e) :=
  iInf_le _ e

private lemma ker_comm (t u : Test X (Fin L)) (a b l k) :
    t.block a ⊓ u.block b ≤ (t.p l * u.p k - u.p k * t.p l).ker := by
  intro x hx
  have ht : x ∈ t.block a := hx.1
  have hu : x ∈ u.block b := hx.2
  rw [Hom.mem_ker, Hom.sub_apply, Hom.mul_apply, Hom.mul_apply, sub_eq_zero]
  by_cases hl : l = a <;> by_cases hk : k = b <;> simp [t.acts ht, u.acts hu, hl,hk]

variable (M : Measurement (T ⊗ₒ T) L K) (ht : T.vol = 1) {α : ℝ}

private lemma small_gap (hg : Good7 M δ α) (hx : X.vol = 1)
    (s : Fin 7 → Slot T X) (hs : Slot.Joint s)
    (J : X.Cut)
    (h : ∀ y, Compatible M.val δ y → sevenCell (device M ht) hs y ≤ J) :
    gap ⊤ J ≤ α := by
  rw [gap_of_ge le_top, show len (⊤ : X.Cut) = 1 from hx, sub_le_comm]
  refine (hg X hx s hs).trans (len_mono (iSup₂_le fun y hy => ?_))
  refine le_trans ?_ (h y hy)
  refine le_iInf fun e => iInf_le_of_le e ?_
  rw [onSeven, Test.place_block]
  exact le_rfl

private lemma local_miss (hg : Good7 M δ α) (r : Bool) :
    Readout.miss (fun k => localTest (device M ht) (query r k)) (ok M.val δ r) ⊤ ≤ α := by
  let ν := Fintype.equivFinOfCardEq node_card
  let s (i) := node T (ν.symm i)
  have hs : Slot.Joint s := (node_joint T).reindex _ ν.symm.injective
  apply small_gap δ M ht hg (seven_vol ht) s hs
  rintro y ⟨u,hu⟩
  let ed (q : Query) : E7 := ⟨(ν q.src, ν q.dst), ν.injective.ne q.ne⟩
  let w (k) := y (ed (query r k))
  have hw : ok M.val δ r w := ⟨fun v => u (ν v), fun _ => hu _⟩
  have eq (q : Query) :
      localTest (device M ht) q = onSeven (device M ht) hs (ed q) := by
    apply congrArg (device M ht).test.place
    apply Slot.ext_lr <;> simp [s, ed]
  refine le_iSup_of_le (⟨w,hw⟩ : {w // ok M.val δ r w})
    (le_inf le_top (le_iInf fun k => ?_))
  change _ ≤ (localTest (device M ht) (query r k)).block (w k)
  rw [eq]
  exact sevenCell_le ..

theorem excellent (hg : Good7 M δ α) : Excellent (device M ht) M.val δ α := by
  constructor
  · intro X hx s hs e f l k p q
    rw [← Hom.map_top, Hom.len_map]
    refine small_gap δ M ht hg hx s hs _ (fun y _ =>
      (le_inf (sevenCell_le _ hs y e) (sevenCell_le _ hs y f)).trans (ker_comm ..))
  · intro r
    exact (Readout.spike_bound ..).trans (mul_le_mul_of_nonneg_left
      (local_miss δ M ht hg r) (Readout.coeff_pos ..).le)

end Layout
end OAI.NumberTheory.BSD.C08.Split.GadgetProof
