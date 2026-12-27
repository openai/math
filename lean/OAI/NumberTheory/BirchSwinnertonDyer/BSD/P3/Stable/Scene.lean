module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Bounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Pivot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Budget.Depth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Beach.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Scale

/-!
# Standing shape and depth choices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars Common P4 Raw Formal Push Beach

variable {C : Context} {S : Finset Nat.Primes}

structure Scene (C : Context) (S : Finset Nat.Primes) (P : Pulse) (I : Finset ℝ) (r : ℝ)
    extends Tester P Raw.G I r where
  order : Pivot I r
  axes : ↑I ⊆ C.model.axes
  fit : 2*P.U < Node.reach S

namespace Scene
open Wide

section

variable {V : Type} {T : Set V} [Finite T]

def pole (d : T → ℝ) : Wide.Pole V := (exists_supported_depth d).choose

lemma pole_support (d : T → ℝ) : Supported T (pole d) :=
  (exists_supported_depth d).choose_spec.1

lemma pole_depths (d : T → ℝ) : depths T (pole d) = d :=
  (exists_supported_depth d).choose_spec.2

lemma depth_pole (d : T → ℝ) (v : T) : depths T (pole d) v = d v :=
  congrFun (pole_depths d) v

lemma pole_eval (d : T → ℝ) (v : T) : pole d v.val = -d v :=
  neg_eq_iff_eq_neg.mp (congrFun (pole_depths d) v)

lemma boost (q : T) (d : T → ℝ) (m : ℝ) :
    ∃ B : ℝ, ∀ d' : T → ℝ, (∀ v, v ≠ q → d' v = d v) → d' q ≤ B →
      m ≤ deg (pole d') := by
  classical
  refine ⟨deg (pole d) + d q - m,fun d' e le => ?_⟩
  have h : pole d' = pole d + Finsupp.single q.val (d q - d' q) := by
    ext v
    rw [Finsupp.add_apply,Finsupp.single_apply]
    split
    · next hv =>
        subst v
        rw [pole_eval,pole_eval]
        ring
    next ne =>
      rw [add_zero]
      by_cases t : v ∈ T
      · rw [pole_eval d' ⟨v,t⟩,pole_eval d ⟨v,t⟩, e _ (ne_of_apply_ne Subtype.val (Ne.symm ne))]
      · rw [pole_support d' v t,pole_support d v t]
  rw [h,deg_add,deg_single]
  linarith

end

variable {P : Pulse} {I : Finset ℝ} {r : ℝ} (s : Scene C S P I r)

abbrev test : Tests (hub C S).Valid I :=
  ⟨s.src,s.valid s.axes⟩

abbrev A := s.test.sample

abbrev here (σ : FaceIx I) := s.A.stars.obj σ

lemma short (σ) : small C S (s.here (s.order.face σ)).val := by
  refine ⟨(s.here _).property, fun i _ => ⟨-P.U, P.U, by linarith [s.fit], fun g t ht => ?_⟩⟩
  change 0 < (s.src.star _).wind i g t at ht
  rw [s.order.face_wind] at ht
  exact abs_le.mp (P.time _ ht)

def threshold (σ : FaceIx I) :=
  max (clearance (s.src.star σ) 1)
    ((I.erase r).card * Spoke.nu (fun _ => P.w))

local notation "T" => Splaces ℚ S

structure Plan (M : FRep (GalS ℚ S)) (q : SPlace ℚ S) where
  o : ℝ → Wide.Pole (Place ℚ)
  supp : ∀ i, Supported T (o i)
  safe : ∀ v : SPlace ℚ S, (budget M v.val).Safe s.src
    (fun σ => depths T (o (first σ)) v)
  deep : ∀ v, v ≠ q → ∀ i,
    (budget M v.val).fee P.U s.B ≤ depths T (o i) v
  clears : ∀ σ, s.threshold σ ≤ deg (o (first σ))

lemma feasible (M : FRep (GalS ℚ S)) (q : SPlace ℚ S) :
    Nonempty (s.Plan M q) := by
  classical
  choose d high safe using fun v : SPlace ℚ S =>
    (budget M v.val).high_tester s.toTester ((budget M v.val).fee P.U s.B)
  choose b big using fun σ =>
    boost q (fun v => d v (first σ)) (s.threshold σ)
  obtain ⟨L,m⟩ := (Set.finite_range b).bddBelow
  obtain ⟨e,low,h⟩ := (budget M q.val).low_tester s.toTester L
  refine ⟨⟨fun i => pole (fun v : SPlace ℚ S => if v = q then e i else d v i),
    fun _ => pole_support _, ?_, ?_, ?_⟩⟩
  · intro v
    by_cases eq : v = q
    · subst v; simpa [depth_pole]
    · simpa [depth_pole,eq] using safe v
  · intro v ne i; simpa [depth_pole,ne] using high v i
  · intro σ
    apply big σ
    · intro v ne; simp [ne]
    · simpa using (low (first σ)).trans (m (Set.mem_range_self σ))

open Filter Topology

structure Slim (P : Pulse) (ε : ℝ) : Prop where
  pos : 0 < ε
  tiny : ε ≤ min 1 P.U
  width : 0 < P.width ε

lemma slim (P : Pulse) : ∀ᶠ ε in 𝓝[>] 0, Slim P ε := by
  have c : Continuous P.width := by unfold Pulse.width; fun_prop
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (ge_mem_nhds (lt_min zero_lt_one P.radius)),
    mem_nhdsWithin_of_mem_nhds
      (c.continuousAt (lt_mem_nhds (a := (0:ℝ)) (by simp [Pulse.width])))]
    with ε e le w
  exact ⟨e,le,w⟩

include s in
lemma choose_sheet (J : Finset ℝ) (axes : ↑J ⊆ C.model.axes) {ε : ℝ} (sm : Slim P ε) :
    ∃ D : Sheet C, P.Width I r D.width ε := by
  let w (x) := if x = r then ε^2 else if x ∈ I then P.width ε else 1
  have pos (x) : 0 < w x := by
    unfold w
    split
    · exact pow_pos sm.pos _
    split
    · exact sm.width
    · norm_num
  obtain ⟨D,h⟩ := exists_width (I ∪ J)
    (by rw [Finset.coe_union]; exact Set.union_subset s.axes axes) w (fun i _ => pos i)
  exact ⟨D,by simpa [w] using h _ (Finset.mem_union_left _ s.order.mem),
    fun i hi ne => by simpa [w,hi,ne] using h i (Finset.mem_union_left _ hi)⟩

namespace Plan

variable {s} {M : FRep (GalS ℚ S)} {q : SPlace ℚ S}
    (d : s.Plan M q) (D : Sheet C)

abbrev poleAt (σ : FaceIx I) := d.o (first σ)

lemma charge :
    (I.erase r).card * Spoke.nu (fun _ => P.w) ≤ deg (d.o r) := by
  have h := d.clears (s.order.face ⟨∅,Finset.empty_subset _⟩)
  rw [s.order.first_face] at h
  exact (le_max_right ..).trans h

def cut : (coast D M).Cut s.A :=
  ⟨fun v => ⟨fun σ => depths T (d.poleAt σ) v,
    fun _ _ f => cover D M v.val (s.A.stars.map f) (d.safe v _ _ f.le)⟩⟩

lemma real : (d.cut D).Real := fun _ _ => WithTop.coe_lt_top _

lemma high {ε : ℝ} (sm : Slim P ε) (w : P.Width I r D.width ε) (σ) :
    (X D M (s.here σ)).High (d.poleAt σ) := by
  apply D.high (B := 1)
  · rintro i ⟨hi,_⟩
    change i ∈ (s.src.star σ).face at hi
    rw [s.src.face] at hi
    rcases eq_or_ne i r with h|h
    · rw [h,w.root]
      exact pow_le_one₀ sm.pos.le (sm.tiny.trans (min_le_left ..))
    · rw [w.leaf i (σ.property.1 hi) h]
      exact (sub_lt_self 1 (mul_pos P.h_pos sm.pos)).le
  · exact le_add_of_le_of_nonneg ((le_max_left ..).trans (d.clears σ)) (D.width_pos _).le

end Plan

end Scene
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
