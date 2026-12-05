module

public import OAI.DifferentialTopology.Handles.PathTransport
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-! Based path classes detect endpoint-preserving homotopies through their associated path transport. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X]

def BasedLoopClass (b : X) := Path.Homotopic.Quotient b b
abbrev PathClass (x y : X) := Path.Homotopic.Quotient x y
open Path.Homotopic.Quotient
instance (b : X) : Group (BasedLoopClass b) where
 mul := Path.Homotopic.Quotient.trans
 one := refl b
 inv := Path.Homotopic.Quotient.symm
 mul_assoc := trans_assoc
 one_mul := refl_trans
 mul_one := trans_refl
 inv_mul_cancel := symm_trans

def basedClosure {b x y} (a : PathClass (X := X) b x) (c : PathClass b y)
    (d : PathClass x y) : BasedLoopClass b :=
 a.trans (d.trans c.symm)

open Classical in
def pathToLoopClass (b : X) {x y : X} (p : Path x y) :=
 if w : Joined b x then
   basedClosure (mk w.somePath) (mk (w.trans ⟨p⟩).somePath) (mk p)
 else 1

lemma pathToLoopClass_trans (b : X) {x y z} (p : Path x y) (q : Path y z) :
   pathToLoopClass b (p.trans q) = pathToLoopClass b p * pathToLoopClass b q := by
 by_cases w : Joined b x
 · unfold pathToLoopClass
   rw [dite_eq_left w, dite_eq_left w, dite_eq_left (w.trans ⟨p⟩)]
   let X' := mk w.somePath
   let Y := mk (w.trans ⟨p⟩).somePath
   let Z := mk ((w.trans ⟨p⟩).trans ⟨q⟩).somePath
   change X'.trans (((mk p).trans (mk q)).trans Z.symm) =
     (X'.trans ((mk p).trans Y.symm)).trans (Y.trans ((mk q).trans Z.symm))
   simp only [trans_assoc]
   rw [← trans_assoc Y.symm, symm_trans, refl_trans]

 · have : ¬Joined b y := fun m => w (m.trans ⟨p.symm⟩)
   simp [pathToLoopClass, this, w]

lemma pathToLoopClass_detect (b : X) {x y : X} (w : Joined b x)
   (p q : Path x y) :
   pathToLoopClass b p = pathToLoopClass b q ↔ mk p = mk q := by
 unfold pathToLoopClass
 rw [dite_eq_left w, dite_eq_left w]
 let X' := mk w.somePath
 let Y := mk (w.trans ⟨p⟩).somePath
 change X'.trans ((mk p).trans Y.symm) = X'.trans ((mk q).trans Y.symm) ↔ _
 constructor
 · intro d
   have z := congr_arg (fun m => X'.symm.trans (m.trans Y)) d
   simp only [trans_assoc, symm_trans, trans_refl] at z
   rw [← trans_assoc, symm_trans, refl_trans,←trans_assoc, symm_trans, refl_trans] at z
   exact z
 exact fun e => by rw [e]

open Classical in
def loopTransport (b : X) (p : timeParameter → X) : BasedLoopClass b :=
   if c : Continuous p then pathToLoopClass b (toPath (U := univ) ⟨c, by simp⟩)
   else 1

lemma loopClass_eq (b : X) {x y} (p : Path x y) :
    loopTransport b p = pathToLoopClass b p := by
 obtain ⟨⟨p, c⟩, rfl, rfl⟩ := p
 exact dite_eq_left c

lemma pathToLoopClass_refl (b x : X) : pathToLoopClass b (.refl x) = 1 := by
  unfold pathToLoopClass; split
  · unfold basedClosure
    rename_i w
    let X' := mk w.somePath
    change X'.trans ((refl x).trans X'.symm) = refl b
    rw [refl_trans, trans_symm]
  rfl

lemma pathToLoopClass_homotopy (b : X) {x y} {p q : Path x y} (s : Path.Homotopy p q) :
   pathToLoopClass b p = pathToLoopClass b q := by
 by_cases i : Joined b x
 · exact (pathToLoopClass_detect b i _ _).mpr (Quotient.sound ⟨s⟩)
 simp [pathToLoopClass, i]

abbrev parameterSquare := timeParameter × timeParameter
def bottomPath : Path ((0, 0) : parameterSquare) (1, 0) :=
 ⟨⟨fun t => (t, 0), by fun_prop⟩, rfl, rfl⟩
def rightPath : Path ((1, 0) : parameterSquare) (1, 1) :=
 ⟨⟨fun t => (1, t), by fun_prop⟩, rfl, rfl⟩
def leftPath : Path ((0, 0) : parameterSquare) (0, 1) :=
 ⟨⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩
def topPath : Path ((0, 1) : parameterSquare) (1, 1) :=
 ⟨⟨fun t => (t, 1), by fun_prop⟩, rfl, rfl⟩

lemma paths_parameterSquare {x y : parameterSquare} (p q : Path x y) {f : parameterSquare → X}
   (c : Continuous f) : Nonempty (Path.Homotopy (p.map c) (q.map c)) :=
 ⟨{ toFun := fun z => f (intervalSegment (p z.2).1 (q z.2).1 z.1, intervalSegment (p z.2).2 (q z.2).2 z.1)
    continuous_toFun := by fun_prop
    map_zero_left := fun x => by simp
    map_one_left := fun x => by simp
    prop' := by
     rintro t _ (rfl|e)
     · simp
     · obtain rfl := (show _ = _ from e)
       simp
 }⟩

lemma loopClass_isPathTransport (b : X) : IsPathTransport univ (loopTransport b) := by
 refine ⟨fun x _ => (loopClass_eq b (.refl x)).trans (pathToLoopClass_refl _ _),?_⟩
 intro p a
 obtain ⟨t⟩ := paths_parameterSquare (bottomPath.trans rightPath) (leftPath.trans topPath) a.continuous
 have e := pathToLoopClass_homotopy b t
 rw [Path.map_trans, Path.map_trans, pathToLoopClass_trans, pathToLoopClass_trans,
    ←loopClass_eq,←loopClass_eq,←loopClass_eq,←loopClass_eq] at e
 exact e

/-- Equality of parallel transports. -/
def TransportEquivalent (U : Set X) (p q : timeParameter → X) :=
    ∀ {G : Type} [Group G], ∀ H, IsPathTransport (G := G) U H → H p = H q

def TrivialForAllTransports (U : Set X) (p : timeParameter → X) :=
  ∀ {G : Type} [Group G], ∀ H, IsPathTransport (G := G) U H → H p = 1

lemma pathHomotopic_of_transportEquivalent {x y : X} {p q : Path x y}
    (e : TransportEquivalent univ p q) : Path.Homotopic p q := by
 have i := e (loopTransport x) (loopClass_isPathTransport x)
 rw [loopClass_eq, loopClass_eq] at i
 exact Path.Homotopic.Quotient.exact ((pathToLoopClass_detect _ (Joined.refl x) _ _).mp i)

variable {U : Set X} {G : Type} [Group G] {H : (timeParameter → X) → G}

structure RelativePathHomotopy (U : Set X) (p q : timeParameter → X) (r : parameterSquare → X) :
    Prop extends ContinuousInto r U where
 left : ∀ t, r (0, t) = p t
 right : ∀ t, r (1, t) = q t
 startFixed : ∀ t, r (t, 0) = p 0
 endFixed : ∀ t, r (t, 1) = p 1

theorem path_homotopy_of_same_transport {p q : timeParameter → X}
    (a : ContinuousInto p univ) (b : ContinuousInto q univ) (l : p 0 = q 0) (r : p 1 = q 1)
    (e : TransportEquivalent univ p q) : ∃ u, RelativePathHomotopy univ p q u := by
 obtain ⟨t⟩ := pathHomotopic_of_transportEquivalent (p := toPath a) (q := (toPath b).cast l r) e
 exact ⟨t, ⟨⟨t.continuous, by simp⟩,
 t.map_zero_left, t.map_one_left,
    fun s => t.prop' s 0 (mem_insert _ _), fun s => t.prop' s 1 (by simp)⟩⟩

open Classical in
theorem TransportEquivalent.exists_relative_homotopy {p q : timeParameter → X}
    (e : TransportEquivalent U p q)
    (a : ContinuousInto p U) (b : ContinuousInto q U) (l : p 0 = q 0) (r : p 1 = q 1) :
    ∃ u, RelativePathHomotopy U p q u := by
 let F : X → U := fun x => if i : x ∈ U then ⟨x, i⟩ else ⟨p 0, a.mapsInto _⟩
 have j (x) (n : x ∈ U) : (F x).val = x := by simp [F, n]
 have c : ContinuousOn F U :=
    (IsEmbedding.subtypeVal.continuousOn_iff).mpr (continuousOn_id.congr j)
 obtain ⟨u, w⟩ := path_homotopy_of_same_transport (a.comp c (mapsTo_univ F U))
   (b.comp c (mapsTo_univ F U)) (congr_arg F l) (congr_arg F r)
     fun h m => e _ (m.pullback c (mapsTo_univ F U))
 exact ⟨Subtype.val ∘ u, ⟨⟨continuous_subtype_val.comp w.continuous, fun z => (u z).prop⟩,
    fun z => (congr_arg _ (w.left z)).trans (j _ (a.mapsInto _)),
    fun z => (congr_arg _ (w.right z)).trans (j _ (b.mapsInto _)),
    fun z => (congr_arg _ (w.startFixed z)).trans (j _ (a.mapsInto _)),
    fun z => (congr_arg _ (w.endFixed z)).trans (j _ (a.mapsInto _))⟩⟩

end DifferentialTopology.Handles

end

end

end OAI
