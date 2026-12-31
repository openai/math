module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Merfolk
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Test.Recolor
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.BayMap

/-!
# Splitting in two (on disjoint colors)

A split costs a fee to glue, measured in pin durations.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

namespace Spine

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable {S : Stage K} (J : Spine S)
variable {M N O : Coef} {X Y T : Test}

abbrev dark (M X) := (J.port M X).dark (J.fil M X) (J.stamp M X)

lemma dark_plain (M) (l : X ≤ Y) (e : X.root = Y.root) {v U} :
    J.dark M Y v U ≤ (J.dark M X v U).comap ((J.thin M l).loc v) :=
  (J.fare_plain M l).dark_le (J.root _ _) (J.on ..) (J.sync_plain M l) e.symm

lemma dark_act (f : M →+ N) X {v U} :
    J.dark M X v U ≤ (J.dark N X v U).comap ((J.act f X).loc v) :=
  (J.fare_map f X).dark_le (J.root _ _) (J.on ..) (J.sync_map f X) rfl

variable {A B : Test} {a : Paint K}

structure OneSide (M) (l : A ≤ X) (r : B ≤ X) (a) (α : J.Z M A ⟶d J.Z M X) : Prop where
  fare : (J.port M A).Fare (J.port M X) α a
  left : (J.plain M l).comp α = DC.id _
  right : (J.plain M r).comp α = 0

def Double (M) (l : A ≤ X) (r : B ≤ X) :=
  ∀ z, (J.plain M l).f z = 0 → (J.plain M r).f z = 0 → z = 0

structure Fuse (M) (l : A ≤ X) (r : B ≤ X) (a : Paint K) : Prop where
  double : J.Double M l r
  left : ∃ α, J.OneSide M l r a α
  right : ∃ β, J.OneSide M r l a β

abbrev Stitch (M) (X : Test) (i U) :=
  J.Fuse M (X.stripe_patch i U).le (X.stripe_patch i Uᶜ).le

/-- Disjoint leaf cuts decompose DCs at some cost. -/
def Silk := ∀ M (X : Test), ∀ i ∈ X.leaves, ∀ U, ∃ a, J.Stitch M X i U a

variable {J} {l : A ≤ X} {r : B ≤ X}

lemma Double.unique (h : J.Double M l r) {z w}
    (e : (J.plain M l).f z = (J.plain M l).f w)
    (g : (J.plain M r).f z = (J.plain M r).f w) :
    z = w :=
  sub_eq_zero.mp (h _ (by rw [map_sub,e,sub_self]) (by rw [map_sub,g,sub_self]))

/-- Construction criterion: one can patch with zero. -/
lemma Double.side (h : J.Double M l r) (eq : A.face = X.face) (fee : Pegs K X.face a)
    (patch : ∀ d, Pegs K A.face d → ∀ x ∈ (J.port M A).strand d,
      ∃ z ∈ (J.port M X).strand (d+a), (J.plain M l).f z = x ∧ (J.plain M r).f z = 0) :
    ∃ α, J.OneSide M l r a α := by
  have aux (x : J.Z M A) : ∃ z, (J.plain M l).f z = x ∧ (J.plain M r).f z = 0 := by
    obtain ⟨_,p,m⟩ := (J.port M A).good.cover x
    obtain ⟨_,_,k⟩ := patch _ p _ m
    exact ⟨_,k⟩
  choose f e g using aux
  let α : J.Z M A ⟶d J.Z M X := {
    f := {
      toFun := f
      map_add' := fun _ _ => h.unique (by simp [e]) (by simp [g])
      map_smul' := fun _ _ => h.unique (by simp [e]) (by simp [g]) }
    d_f := fun x => show (J.Z M X).d (f x) = f _ from h.unique
      (by rw [←DC.Hom.d_f,e,e]) (by rw [←DC.Hom.d_f,g,g,map_zero])
    p_f := fun i x => show (J.Z M X).p i (f x) = f _ from h.unique
      (by rw [←DC.Hom.p_f,e,e]) (by rw [←DC.Hom.p_f,g,g,map_zero]) }
  refine ⟨α,⟨eq.subset, fee,?_⟩,DC.Hom.ext (LinearMap.ext e),DC.Hom.ext (LinearMap.ext g)⟩
  intro d p x hx
  obtain ⟨z,w,b,c⟩ := patch _ p x hx
  have : z = f x := h.unique (by rw [b,e]) (by rw [c,g])
  subst z; exact w

namespace OneSide

variable {α : J.Z M A ⟶d J.Z M X} (u : J.OneSide M l r a α)
include u

lemma enter (x) : (J.plain M l).f (α.f x) = x :=
  congrArg (fun t => t.f x) u.left
lemma blank (x) : (J.plain M r).f (α.f x) = 0 :=
  congrArg (fun t => t.f x) u.right

lemma safe : J.Safe α := J.safe u.fare

lemma go_left : (J.thin M l).comp (J.read α) = Curve.Hom.id _ := by
  rw [thin, ←J.read_comp (J.safe_plain M l) u.safe,u.left,read_id]

lemma go_right : (J.thin M r).comp (J.read α) = Curve.Hom.nil _ _ := by
  rw [thin, ←J.read_comp (J.safe_plain M r) u.safe,u.right,read_zero]

lemma dark (e : A.root = X.root) {v U} :
    J.dark M A v U ≤ (J.dark M X v U).comap ((J.read α).loc v) :=
  u.fare.dark_le (J.root _ _) (J.on ..) (J.hears u.safe) e

end OneSide

lemma Double.retract {α β} (h : J.Double M l r)
    (u : J.OneSide M l r a α) (w : J.OneSide M r l a β) :
    ((J.read α).comp (J.thin M l)).plus ((J.read β).comp (J.thin M r)) = Curve.Hom.id _ := by
  have id : α.comp (J.plain M l) + β.comp (J.plain M r) = DC.id _ := by
    refine DC.Hom.ext <| LinearMap.ext fun _ => h.unique ?_ ?_
    · simp [u.enter,w.blank]
    · simp [w.enter,u.blank]
  unfold thin
  rw [← J.read_comp u.safe (J.safe_plain M l),← J.read_comp w.safe (J.safe_plain M r),
    ← J.read_add (J.safe_comp u.safe (J.safe_plain M l)) (J.safe_comp w.safe (J.safe_plain M r)),
    id,read_id]

lemma Fuse.dark (h : J.Fuse M l r a) (e : A.root = X.root) (f : B.root = X.root) {v y U}
    (u : (J.thin M l).loc v y ∈ J.dark M A v U)
    (w : (J.thin M r).loc v y ∈ J.dark M B v U) :
    y ∈ J.dark M X v U := by
  obtain ⟨_,p⟩ := h.left
  obtain ⟨_,q⟩ := h.right
  change ((Curve.Hom.id _).loc v y) ∈ _
  rw [←h.double.retract p q]
  exact Submodule.add_mem _ (p.dark e u) (q.dark f w)

lemma Fuse.local_glue (h : J.Fuse M l r a) (v y z) :
    ∃ x, (J.thin M l).loc v x = y ∧ (J.thin M r).loc v x = z := by
  obtain ⟨α,p⟩ := h.left
  obtain ⟨β,q⟩ := h.right
  refine ⟨(J.read α).loc v y + (J.read β).loc v z, ?_, ?_⟩
  · rw [map_add]
    change ((J.thin M l).comp (J.read α)).loc v y + ((J.thin M l).comp (J.read β)).loc v z = _
    rw [p.go_left,q.go_right]; exact add_zero _
  · rw [map_add]
    change ((J.thin M r).comp (J.read α)).loc v y + ((J.thin M r).comp (J.read β)).loc v z = _
    rw [p.go_right,q.go_left]; exact zero_add _

variable (J) {i : ℕ} {d : Holes}

lemma moves_free {α : J.Z M X ⟶d J.Z N Y}
    (f : (J.port M X).Fare (J.port N Y) α (drip K i d)) (hi : i ∈ Y.face) {v} (n : d v = 0) :
    (J.port M X).raft.Moves (J.port N Y).raft α v 0 0 := by
  obtain ⟨e,g,k⟩ := (J.root N Y).swap hi d
  have m := f.moves (J.root N Y) (d:=0) (e:=-e) (by simpa using g) v
  simpa [k v n.le] using m

variable {J}

lemma Fuse.tail_zero (h : J.Fuse M l r (drip K i d)) (hi : i ∈ X.face) {v y}
    (n : d v = 0)
    (u : (J.thin M l).loc v y ∈ (J.fil M A).tail v 0)
    (w : (J.thin M r).loc v y ∈ (J.fil M B).tail v 0) :
    y ∈ (J.fil M X).tail v 0 := by
  obtain ⟨_,p⟩ := h.left
  obtain ⟨_,q⟩ := h.right
  change ((Curve.Hom.id _).loc v y) ∈ _
  rw [←h.double.retract p q]
  exact Submodule.add_mem _
    ((J.hears p.safe).tail (J.on ..) (J.on ..) (J.moves_free p.fare hi n) u)
    ((J.hears q.safe).tail (J.on ..) (J.on ..) (J.moves_free q.fare hi n) w)

lemma Fuse.mer_glue (h : J.Fuse M l r (drip K i d)) (hi : i ∈ X.face) {s} (n : Here s d)
    {y z} (u : y ∈ (J.fil M A).mer s) (w : z ∈ (J.fil M B).mer s) :
    ∃ x ∈ (J.fil M X).mer s, (J.thin M l).glob x = y ∧ (J.thin M r).glob x = z := by
  obtain ⟨α,p⟩ := h.left
  obtain ⟨β,q⟩ := h.right
  let x := (J.read α).glob y + (J.read β).glob z
  have e : (J.thin M l).glob x = y := by
    rw [show x = _ + _ from rfl,map_add]
    change ((J.thin M l).comp (J.read α)).glob y + ((J.thin M l).comp (J.read β)).glob z = _
    rw [p.go_left,q.go_right]; exact add_zero _
  have f : (J.thin M r).glob x = z := by
    rw [show x = _ + _ from rfl,map_add]
    change ((J.thin M r).comp (J.read α)).glob y + ((J.thin M r).comp (J.read β)).glob z = _
    rw [p.go_right,q.go_left]; exact zero_add _
  refine ⟨x,(J.fil M X).mem_mer.mpr (fun v m => h.tail_zero hi (n v m) ?_ ?_),e,f⟩
  · rw [Curve.Hom.comm,e]; exact (J.fil M A).mem_mer.mp u v m
  · rw [Curve.Hom.comm,f]; exact (J.fil M B).mem_mer.mp w v m

lemma Fuse.meld (h : J.Fuse M l r a) {α : J.Z N Y ⟶d J.Z M A} {β : J.Z N Y ⟶d J.Z M B} {b}
    (f : (J.port N Y).Fare (J.port M A) α b)
    (g : (J.port N Y).Fare (J.port M B) β b) :
    ∃ γ, (J.port N Y).Fare (J.port M X) γ (b+a) ∧
      (J.plain M l).comp γ = α ∧ (J.plain M r).comp γ = β := by
  obtain ⟨s,p⟩ := h.left
  obtain ⟨t,q⟩ := h.right
  have m := Port.Fare.comp f p.fare
  have n := Port.Fare.comp g q.fare
  refine ⟨s.comp α + t.comp β, ⟨m.axes,m.fee,?_⟩,DC.Hom.ext (LinearMap.ext ?_),DC.Hom.ext (LinearMap.ext ?_)⟩
  · intro _ z _ u
    rw [Submodule.mem_comap,DC.Hom.add_f,LinearMap.add_apply]
    exact Submodule.add_mem _ (m.travels z u) (n.travels z u)
  · intro x
    simp
    rw [p.enter,q.blank,add_zero]
  · intro x
    simp
    rw [p.blank,q.enter,zero_add]

end Spine
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
