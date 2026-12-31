module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Row
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Board
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Refill

/-!
# Cloud intervals: Board quotients from ambient readings activated at one seat
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


open Function
open scoped Classical

variable {E : Point} {X : Sys E.R Area} {D : Deck} {A : Pack D}

structure Cloud (X : Sys E.R Area) (A : Pack D) where
  k (i : Tab D) : Submodule E.R (ambient X i.face)
  out {i} : ¬ A.U ⊆ i.face → ∀ x, x ∈ k i
  send {i j} (l : j ≤ i) (active : A.U ⊆ i.face) {x} :
    x ∈ k i → rp X (Tab.inc l) x ∈ k j

namespace Cloud

instance : Preorder (Cloud X A) := Preorder.lift k

instance : Top (Cloud X A) := ⟨⟨fun _ => ⊤, fun _ _ => trivial, fun _ _ _ _ => trivial⟩⟩

instance : OrderTop (Cloud X A) where
  le_top _ _ := le_top

instance : Min (Cloud X A) where
  min u v :=
    ⟨fun i => u.k i ⊓ v.k i, fun n x => ⟨u.out n x,v.out n x⟩,
      fun l a _ hx => ⟨u.send l a hx.1,v.send l a hx.2⟩⟩

variable {u v w s t : Cloud X A}

lemma meet_left : u ⊓ v ≤ u := fun _ => inf_le_left
lemma meet_right : u ⊓ v ≤ v := fun _ => inf_le_right
lemma le_meet (h : u ≤ v) (g : u ≤ w) : u ≤ v ⊓ w := fun i => le_inf (h i) (g i)

variable (X A) in
def gate {i j : Tab D} (l : j ≤ i) : ambient X i.face →ₗ[E.R] ambient X j.face :=
  if A.U ⊆ i.face then rp X (Tab.inc l) else 0

variable {i j k' : Tab D}

lemma push (l : j ≤ i) {x} (hx : x ∈ u.k i) : gate X A l x ∈ u.k j := by
  unfold gate
  split
  · exact u.send l ‹_› hx
  simp

lemma gate_gate (l : j ≤ i) (m : k' ≤ j) (x : ambient X i.face) :
    gate X A m (gate X A l x) = gate X A (m.trans l) x := by
  by_cases ai : A.U ⊆ i.face
  · rw [gate, gate, gate, ite_eq_left ai, ite_eq_left ai, ite_eq_left (ai.trans (Tab.inc l)), rp_rp]
  · unfold gate
    rw [ite_eq_right ai,ite_eq_right ai]
    simp

variable (u v)

abbrev quo (i : Tab D) : SQ E.R (ambient X i.face) :=
  ⟨v.k i,u.k i⟩

lemma acts (l : j ≤ i) : (u.quo v i).Respects (u.quo v j) (gate X A l) :=
  ⟨fun _ hx => push l hx,fun _ _ hx => push l hx⟩

abbrev band : Board E D where
  val i := (u.quo v i).ob
  res l := SQ.push _ _ _ (acts u v l)
  res_self {i} z := by
    by_cases ai : A.U ⊆ i.face
    · obtain ⟨x,hx,rfl⟩ := (u.quo v i).exists_cls z
      rw [SQ.push_cls _ _ _ _ hx,gate,ite_eq_left ai,rp_self]
    · exact ((u.quo v i).subsingleton_iff.mpr (fun _ _ => u.out ai _)).elim ..
  res_res {k j i} m l z := by
    obtain ⟨x,hx,rfl⟩ := (u.quo v i).exists_cls z
    rw [SQ.push_cls _ _ _ _ hx, SQ.push_cls _ _ _ _ hx,
      SQ.push_cls _ _ _ _ ((acts u v l).num hx),gate_gate]

lemma res (l : j ≤ i) {x} (hx : x ∈ v.k i) :
    (u.band v).res l ((u.quo v i).cls x) = (u.quo v j).cls (gate X A l x) :=
  SQ.push_cls _ _ _ (acts u v l) hx

lemma zero (h : v.k i ≤ u.k i) : Subsingleton ((u.band v).val i) :=
  (u.quo v i).subsingleton_iff.mpr h

variable {u v}

def includeMap (us : u ≤ s) (vt : v ≤ t) : (u.band v).Hom (s.band t) where
  app i := SQ.incl ⟨vt i,us i⟩
  map_res {j i} l z := by
    obtain ⟨x,hx,rfl⟩ := (u.quo v i).exists_cls z
    rw [res u v l hx, SQ.incl_cls _ hx, res s t l (vt i hx),
      SQ.incl_cls _ ((acts u v l).num hx)]

lemma exact_meet (us : u ≤ s) (vt : v ≤ t)
    (surj : ∀ i, ∀ x ∈ t.k i, ∃ y ∈ v.k i, y - x ∈ s.k i) :
    Board.Exact (includeMap (le_refl u) (meet_left (v:=s))) (includeMap us vt) :=
  fun i =>
    have h : u.quo (v ⊓ s) i ≤ u.quo v i := ⟨inf_le_left,le_rfl⟩
    have k : u.quo v i ≤ s.quo t i := ⟨vt i,us i⟩
    ⟨SQ.incl_inj h (fun _ _ => id),
      SQ.incl_exact h k inf_le_right (fun y hy hs => ⟨y,⟨hy,hs⟩,by simp⟩),
      SQ.incl_surj k (surj i)⟩

lemma exact (uv : u ≤ v) (vw : v ≤ w) :
    Board.Exact (includeMap le_rfl vw) (includeMap uv (le_refl w)) :=
  fun i => SQ.incl_ses
    (show u.quo v i ≤ u.quo w i from ⟨vw i,le_rfl⟩)
    (show u.quo w i ≤ v.quo w i from ⟨le_rfl,uv i⟩) rfl rfl (inf_eq_right.mpr (vw i)).symm

end Cloud

namespace Run
variable (c : Run X D) (A : Pack D)

def mist (a : Seat D c.toll) (t : Tag D) : Cloud X A where
  k i := c.still a A i.face t
  out n _ := c.still_out n
  send l ai _ := c.still_proj (Tab.inc l) ai

variable (a : Seat D c.toll)

lemma inner : c.mist A a .all ≤ c.mist A a .wall := fun _ => c.still_all

abbrev rays (o : Bool) := (c.mist A a (.shade o)).band ⊤

abbrev shell := (c.mist A a .all).band (c.mist A a .wall)

abbrev pool (b : Seat D c.toll) :=
  (c.mist A b .all).band (c.mist A b .wall ⊓ c.mist A a .all)

abbrev seam (b : Seat D c.toll) :=
  (c.mist A b .wall).band (c.mist A a .wall)

lemma shell_exact : ∃ (f : (c.shell A a).Hom (c.rays A a false))
    (g : (c.rays A a false).Hom (c.rays A a true)), Board.Exact f g :=
  ⟨_,_,Cloud.exact (c.inner A a) le_top⟩

variable {a} {b : Seat D c.toll}

lemma fall (le : a ≤ b) (t) : c.mist A b t ≤ c.mist A a t :=
  fun _ => c.still_anti le

lemma seam_exact (le : a ≤ b) :
    ∃ (f : (c.seam A a b).Hom (c.rays A b true))
      (g : (c.rays A b true).Hom (c.rays A a true)), Board.Exact f g :=
  ⟨_,_,Cloud.exact (c.fall A le .wall) le_top⟩

lemma pool_exact (f : a.Flood b) :
    ∃ (u : (c.pool A a b).Hom (c.shell A b))
      (v : (c.shell A b).Hom (c.shell A a)), Board.Exact u v := by
  refine ⟨_,_,Cloud.exact_meet (c.fall A f.1 .all) (c.fall A f.1 .wall) ?_⟩
  intro i x hx
  obtain ⟨y,hy,e⟩ := f.refill i.sub hx
  exact ⟨y,c.of_sheet hy, sub_flip e⟩

end Run

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
