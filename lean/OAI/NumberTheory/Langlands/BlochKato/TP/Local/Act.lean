module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Waived
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Clock
public import OAI.NumberTheory.Langlands.BlochKato.TP.LitOp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Globe

/-!
# Global and spot-local actions of a Globe
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Function Studio DC Local
variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric R D) (e : ℝ →+o D) {p : ℕ} [Fact p.Prime]
variable {S T : List (ℝ →+o D)}
variable {K L : Set D} {a b d : D} {s t : ℝ}


open Studio.Fabric

namespace Local

variable {F e} {G : Globe} {n : Pin →+o D}

/-- Deploy one globe at an axis. Action on the ambient complex. -/
structure Act (G : Globe) (F : Fabric R D) (n : Pin →+o D) where
  run : G.S →+* DC.End F.A
  carries {s P} : G.pays s P → F.Carries F (run s) (n P)

/-- Uniformly supported in windows over this spot. -/
def Focus (F : Fabric R D) (n : Pin →+o D) (U : Spot p) (K : Set D) : Prop :=
  ∃ t, 0 ≤ t ∧ F.Guard K (U.stepper n t)

variable {U : Spot p}

namespace Focus

section
omit [IsOrderedAddMonoid D]

theorem allSeen (k : Focus F n U K) : F.AllSeen (U.stepper n) K := by
  obtain ⟨t,ht,h⟩ := k
  exact fun d => ⟨t,ht,by simpa using h.le (d - U.stepper n t)⟩

theorem restrict (k : Focus F n U K) (i : F.Covers K L) : Focus F n U L := by
  obtain ⟨t,ht,h⟩ := k
  exact ⟨t,ht,i.guard h⟩

theorem mem (ht : 0 ≤ t) (i : U.stepper n t ∈ K) : Focus F n U K :=
  ⟨t,ht,F.guard_mem i (map_nonneg _ ht)⟩

theorem win (U : Spot p) (ht : 0 ≤ t) : Focus F n U {U.stepper n t} :=
  mem ht (Set.mem_singleton _)

theorem timed (ht : 0 ≤ t) : Focus F n (⊤ : Spot p) {timer p n t} := win _ ht

end
theorem mono {V : Spot p} (k : Focus F n U K) (i : U ≤ V) : Focus F n V K := by
  obtain ⟨t,ht,h⟩ := k
  exact ⟨t,ht,map_nonneg _ ht,fun d =>
    (h.le d).trans (F.to_up K (add_le_add_right (Spot.stepper_mono i n ht) d)).den⟩

theorem waive (k : Focus F n U K) (c : Clear F n)
    (P : Pin) (hp : 0 ≤ P) (off : ∀ w ∈ U, P w.globePin = 0) :
    F.Waive K (n P) := by
  obtain ⟨t,ht,h⟩ := k
  have i : P ⊓ U.tick t = 0 := by
    ext x
    rw [Voice.inf_apply,Voice.zero_apply]
    by_cases hx : x ∈ U.zone
    · have : P x = 0 := by obtain ⟨w,hw,rfl⟩ := hx; exact off w hw
      rw [this]
      exact inf_eq_left.mpr (map_nonneg U.tick ht x)
    · rw [U.tick_off hx]
      exact inf_eq_right.mpr (hp x)
  exact (c _ _ i).waive.restrict (Covers.singleton h)

theorem arch (k : Focus F n U K) (c : Clear F n)
    (hs : 0 ≤ s) : F.Waive K (n (s • Pin.H)) :=
  k.waive c _ (smul_nonneg hs Pin.H_nonneg) (fun w _ => by simp [w.H_globePin])

end Focus

/-- Marker fee. -/
def Globe.fee (G : Globe) (n : Pin →+o D) (i : ℕ) (m : Nib Intpt) : D :=
  n (G.charge i m • Pin.H)

omit [IsOrderedAddMonoid D] in
theorem Globe.fee_nn (G : Globe) (n : Pin →+o D) (i : ℕ) (m : Nib Intpt) :
    0 ≤ G.fee n i m :=
  map_nonneg n (smul_nonneg (G.charge_nonneg i m) Pin.H_nonneg)

namespace Act

variable (A : Act G F n) {x y : G.S} {P : Pin}

def op (h : G.pays x P) (K : Set D) : F.Op F K (n P) := (A.carries h).op K

theorem restrict_op (h : G.pays x P) (i : F.Covers K L) :
    (A.op h K).restrict i = A.op h L :=
  Carries.restrict_op (A.carries h) i

def mark (i : ℕ) (m : Nib Intpt) (K : Set D) : F.Op F K (G.fee n i m) :=
  A.op (G.pays_op i m) K

theorem waived (k : Focus F n U K) (c : Clear F n) (h : G.near U x t) :
    F.Waived F K (A.run x) (U.stepper n t) := by
  obtain ⟨P,h,j⟩ := h
  let Q := (P - U.tick t) ⊔ 0
  have off (w : Face p) (hw : w ∈ U) : Q w.globePin = 0 := by
    have hu : w.globePin ∈ U.zone := ⟨w,hw,rfl⟩
    simp [Q,U.tick_on hu,j w hw]
  have i : n P ≤ U.stepper n t + n Q := by
    rw [Spot.stepper_apply,← map_add]
    apply n.monotone'
    exact sub_le_iff_le_add'.mp le_sup_left
  exact ⟨n Q,k.waive c _ le_sup_right off,CarryOp.weaken (A.carries h) i⟩

variable (c : Clear F n) (k : Focus F n U K)

include c k in
theorem waived_zero (h : G.near U x 0) : F.Waived F K (A.run x) 0 := by
  simpa using A.waived k c h

/-- The slot-local ring action. Includes all marker operations. -/
def here : G.subring U →+* F.Op F K 0 :=
  Waived.hom (A.run.comp (G.subring U).subtype) fun x => A.waived_zero c k x.property

theorem here_eq (x : G.subring U) :
    A.here c k x = (A.waived_zero c k x.property).op := rfl

def pen (i : ℕ) (m : Nib Intpt) : F.Op F K 0 :=
  A.here c k (G.opAt U i m)

theorem restrict_here (x : G.subring U) (j : F.Covers K L) :
    (A.here c k x).restrict j = A.here c (k.restrict j) x :=
  (A.waived_zero c k x.property).op_restrict j _

theorem restrict_pen (i m) (j : F.Covers K L) {V : Spot p} (k' : Focus F n V L) :
    (A.pen c k i m).restrict j = A.pen c k' i m :=
  (A.waived_zero c k (G.near_op U i m)).op_restrict j (A.waived_zero c k' (G.near_op V i m))

theorem here_pay (x : G.subring U) (h : G.pays x P) (hp : 0 ≤ n P) :
    (A.here c k x).pay hp = A.op h K := by
  have t := A.carries h
  rw [here_eq, Waived.pay _ hp t.waived, t.waived.op_carries t]; rfl

theorem pen_pay (i m) :
    (A.pen c k i m).pay (G.fee_nn n i m) = A.mark i m K :=
  A.here_pay c k _ (G.pays_op i m) _

theorem pen_rel : PenRel (A.pen c k) :=
  (G.penRel_opAt U).map (A.here c k)

end Act
namespace Lit

variable {H : Fabric R D} {r : D}

/-- Remove a waived fee in an intertwining relation. -/
theorem inter_unpay {l : Lit p F e} {m : Lit p H e} {f : F.Op H K r}
    (w : H.Waive K a) (h : l.Inter m (f.pay (le_add_of_nonneg_right w.nonneg))) :
    l.Inter m f := by
  refine inter_test ?_
  intro t ht i b d src tgt v z x
  have next := H.seen_insert (d:=d+a) (K:=K) e ht
  have le : d ≤ d+a := le_add_of_nonneg_right w.nonneg
  have u : b+(r+a) ≤ d+a := by rw [← add_assoc]; exact add_le_add_left v _
  apply ((w.restrict i).bij_of le le_rfl).injective
  rw [m.up tgt next le, Op.post_apply, Op.post_apply]
  simpa only [Op.restrict_pay,Op.pay_map] using h i src next u z x

theorem inter_waived {l : Lit p F e} {m : Lit p H e} {f : F.A ⟶d H.A}
    (h : ∀ a (k : F.Carries H f a), l.Inter m (k.op ∅))
    (w : F.Waived H K f r) : l.Inter m w.op := by
  obtain ⟨a,v,t⟩ := _root_.id w
  apply inter_unpay v
  rw [w.pay_back v t, ← t.restrict_op (H.covers_subset (Set.empty_subset K))]
  exact (h _ t).restrict _

end Lit
namespace Act

variable {q : ℕ} [Fact q.Prime]

/-- Intertwining all affordable Globe operations. -/
def Bright (A : Act G F n) (l : Lit q F e) : Prop :=
  ∀ (x : G.S) a (h : F.Carries F (A.run x) a), l.Inter l (h.op ∅)

namespace Bright

variable {A : Act G F n} {l : Lit q F e} (h : A.Bright l)
include h

theorem waived {x : G.S} (w : F.Waived F K (A.run x) a) :
    l.Inter l w.op :=
  Lit.inter_waived (h x) w

theorem op (K) {x : G.S} {P} (t : G.pays x P) :
    l.Inter l (A.op t K) := by
  rw [← A.restrict_op t (F.covers_subset (Set.empty_subset K))]
  exact (h x _ (A.carries t)).restrict _

theorem here (c : Clear F n) (k : Focus F n U K) (x : G.subring U) :
    l.Inter l (A.here c k x) :=
  h.waived (A.waived_zero c k x.property)

theorem pen (c : Clear F n) (k : Focus F n U K) (i m) :
    l.Inter l (A.pen c k i m) :=
  h.here c k _
