module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Stakes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.SystemsEval
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor

/-!
# Transfer of finite-window assertions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Stars Raw P2 P4 Common _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex SharedCat FM

/-! ### Positive primitives through exact functors -/

section

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]

def PPair (F : C ⥤ D) {X} (p : El X → Prop) (p' : El (F.obj X) → Prop) : Prop :=
  ∃ S : Subobject X, (∀ x, x ∈ S ↔ p x) ∧ ∀ x, x ∈ S.fmap F ↔ p' x

namespace PPair

variable {F : C ⥤ D} {X Y : C} {p q : El X → Prop} {p' q' : El (F.obj X) → Prop}

lemma pass (h : PPair F p p') (k : PPair F q q')
    (i : ∀ x, p x → q x) :
    ∀ x, p' x → q' x := by
  obtain ⟨S,f,g⟩ := h
  obtain ⟨T,r,s⟩ := k
  have : S ≤ T := FM.le_iff.mpr fun {x} e => (r x).mpr (i x ((f x).mp e))
  intro x
  rw [← g, ← s]
  exact mem_of_le (Subobject.fmap_mono F this)

lemma top : PPair F (X:=X) (fun _ => True) (fun _ => True) :=
  ⟨⊤,by simp,by simp⟩

variable [PreservesFiniteLimits F]

lemma and (h : PPair F p p') (k : PPair F q q') :
    PPair F (fun x => p x ∧ q x) (fun x => p' x ∧ q' x) := by
  obtain ⟨S,f,g⟩ := h
  obtain ⟨T,r,s⟩ := k
  exact ⟨S ⊓ T, by simp [f,r], by simp [Subobject.fmap_inf,g,s]⟩

lemma all {I : Type*} [Finite I] {p : I → El X → Prop} {p' : I → El (F.obj X) → Prop}
    (h : ∀ i, PPair F (p i) (p' i)) :
    PPair F (fun x => ∀ i, p i x) (fun x => ∀ i, p' i x) := by
  cases nonempty_fintype I
  choose S f g using h
  exact ⟨Finset.univ.inf S, by simp [f], by simp [Subobject.fmap_finset_inf,g]⟩

omit [PreservesFiniteLimits F] in
lemma imp {H : Prop} (h : PPair F p p') :
    PPair F (fun x => H → p x) (fun x => H → p' x) := by
  by_cases e : H
  · simpa [e]
  · simpa [e] using top (F:=F) (X:=X)

lemma zero (f : X ⟶ Y) :
    PPair F (fun x => ap f x = 0) (fun x => ap (F.map f) x = 0) :=
  ⟨kernelSubobject f, by simp, by simp [Subobject.fmap_kernel]⟩

lemma pre (f : Y ⟶ X) (h : PPair F p p') :
    PPair F (fun y => p (ap f y)) (fun y => p' (ap (F.map f) y)) := by
  obtain ⟨S,g,k⟩ := h
  exact ⟨S.pull f, by simp [g], by simp [Subobject.fmap_pull,k]⟩

variable [F.PreservesEpimorphisms]

omit [PreservesFiniteLimits F] in
lemma plus [F.Additive] (f : Y ⟶ X)
    {r : El Y → Prop} {r' : El (F.obj Y) → Prop}
    (hr : PPair F r r') (h : PPair F p p') :
    PPair F
      (fun x => ∃ y, r y ∧ p (x - ap f y))
      (fun x => ∃ y, r' y ∧ p' (x - ap (F.map f) y)) := by
  obtain ⟨S,g,k⟩ := hr
  obtain ⟨T,i,j⟩ := h
  exact ⟨S.push f ⊔ T,
    by simp [g,i, ← eq_sub_iff_add_eq'],
    by simp [Subobject.fmap_sup,Subobject.fmap_push,k,j, ← eq_sub_iff_add_eq']⟩

omit [PreservesFiniteLimits F] in
lemma plus_any (f : Y ⟶ X) [F.Additive] (h : PPair F p p') :
    PPair F (fun x => ∃ y, p (x - ap f y)) (fun x => ∃ y, p' (x - ap (F.map f) y)) := by
  simpa only [true_and] using plus f top h

end PPair
end

attribute [local instance_reducible] Ref.canon Ref.loc Place.loc

variable {C : Context} {S : Horizon} {F E : Level} {B : Block C}
    {D : Sheet C} {M : FRep (GalS ℚ S)}


namespace Scene

open Formal
open scoped NNReal

variable {v : Place ℚ} {N : FAb}

local notation "Φ" => castOut C
local notation "P" => QL S M v
local notation "X" => Post.X P
local notation "K" => Laur D B.J M v
local notation "tag" => Station.complexTag X D B.J

local notation "inclLift" => (Pro.const ⋙ castOut C)

def DeepCast (D : Sheet C) (N : FAb) (e : Wheel C (.laur v)) (r : ℝ) (y) :=
  y ∈ (D.depth e N r).fmap inclLift

private lemma deepCast (D : Sheet C) (N : FAb) (e : Wheel C (.laur v)) (r : ℝ) :
    PPair Φ (Deep r) (DeepCast D N e r) := by
  refine ⟨(D.depth e N r).fmap Pro.const, fun x => ?_, fun y => ?_⟩
  · rw [Subobject.fmap_def, mem_imageSubobject]; rfl
  rw [← Subobject.fmap_comp]; rfl

abbrev arcLeg (D : Sheet C) (M : FRep (GalS ℚ S)) (v : Place ℚ)
    (i j : B.J) (γ : F.G) (w : Window) :=
  (QL S M v).flank D (B.localArc i j γ w) i j
    (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

def PaidCast (F : Level) (x : El ((Φ).obj ((K).X 1))) (w : Window) (d : ℝ≥0) :=
  ∀ i j : B.J, i ≠ j → ∀ γ : F.G,
    DeepCast D (P).A (B.localArc i j γ w) (-d) (ap ((Φ).map (arcLeg D M v i j γ w)) x)

private lemma paidCast (w : Window) (d : ℝ≥0) :
    PPair Φ (fun x : El ((K).X 1) => Paid (B:=B) F x w d)
      (fun x => PaidCast (B:=B) F x w d) :=
  .all fun i => .all fun j => .imp (.all fun γ =>
    PPair.pre (arcLeg D M v i j γ w) (deepCast ..))

def VertDeep (z : El ((Φ).obj ((K).X 0))) (d : ℝ≥0) :=
  ∀ i : B.J, DeepCast D (P).A (B.vertex i) (-d)
    (ap ((Φ).map ((P).tooth D i)) z)

def Silent (F : Level) (w : Window) (y : El ((Φ).obj ((K).X 1))) :=
  ∀ i j : B.J, i ≠ j → ∀ γ : F.G, ap ((Φ).map (arcLeg D M v i j γ w)) y = 0

def HitCast (F : Level) (c : N.obj ⟶ (RoomAt M v).cycles 1) (w : Window) (d : ℝ≥0)
    (x : El ((Φ).obj ((K).X 1))) :=
  ∃ a z, VertDeep (B:=B) z d ∧ Silent (B:=B) F w
    (x - ap ((Φ).map (reprise D B c)) a - ap ((Φ).map ((K).d 0 1)) z)

private lemma hitCast (c : N.obj ⟶ (RoomAt M v).cycles 1) (w : Window) (d : ℝ≥0) :
    PPair Φ (Hit D B F c w d) (HitCast (B:=B) F c w d) :=
  .plus_any (reprise D B c)
    (.plus ((K).d 0 1) (.all fun _ => .pre _ (deepCast ..))
      (.all fun i => .all fun j => .imp (.all fun γ => .zero (arcLeg D M v i j γ w))))

open Filter

def OpenBar (D : Sheet C) (B : Block C) (M : FRep (GalS ℚ S)) (v : PlacesOf S) :=
  ∀ T, ∀ s : S ⊆ T, Correct D B.J (Stable.inflateRep s M) (SPlace.inclusion s v)

theorem stakesCast (size : 4 ≤ B.J.card) (v : PlacesOf S)
    (h : Through M F) (corr : OpenBar D B M v)
    (c : N.obj ⟶ (RoomAt M v).cycles 1) (e : Epi (c ≫ (RoomAt M v).homologyπ 1))
    (x) (hx : ap ((Φ).map ((Laur D B.J M v).d 1 2)) x = 0)
    (paid : ∀ w, ∀ᶠ t in atTop, PaidCast (B:=B) F x w t) :
    ∃ w d, Beat B D F w ∧ HitCast (B:=B) F c w d x := by
  obtain ⟨A,k⟩ := stakes D B size M h v c e
  obtain ⟨t,pt⟩ := (eventually_all.mpr (fun p : A => paid p)).exists
  obtain ⟨w,k⟩ := k t
  obtain ⟨t',pt'⟩ := (paid w).exists
  obtain ⟨d,b,k⟩ := k t'
  obtain ⟨T,k,s⟩ := (k.and (eventually_ge_atTop S)).exists
  exact ⟨w,d,b, PPair.pass (.and (.zero _) (.and (.all fun p : A => paidCast p t) (paidCast w t')))
    (hitCast c w d)
    (fun _ ⟨u,z,q⟩ => k s (corr T s) _ ((isCycle_iff _ 1 2 (by simp) _).mpr u)
      (fun p a => z ⟨p,a⟩) q) x ⟨hx,pt,pt'⟩⟩

end Scene

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
