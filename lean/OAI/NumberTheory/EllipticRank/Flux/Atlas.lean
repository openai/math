module
public import OAI.NumberTheory.EllipticRank.Flux.Request
public import OAI.NumberTheory.EllipticRank.XTR.Sector
public import OAI.NumberTheory.RankCircuits.NSA.StrongSat
public import OAI.NumberTheory.RankCircuits.NSA.Extrema

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ShelfModel

/-- Depth-indexed browsing; each legal value covered at all sufficiently large depths. -/
def Browsable (α : Type*) {S : Space} [Law α S] : Prop :=
  ∃ f : ℕ → ℕˢ → α, (∀ n, Legal (f n)) ∧
    ∀ x : α, Legal x → ∃ N, ∀ n ≥ N, ∃ i, f n i = x

namespace Browsable

variable {α β : Type*} {S T : Space} [Law α S] [Law β T]

theorem via (h : Browsable α) (g : α → β)
    (onto : ∀ y, Legal y → ∃ x, Legal x ∧ g x = y)
    (hg : Legal g := by legal) : Browsable β := by
  obtain ⟨f,hf,u⟩ := h
  refine ⟨fun n i => g (f n i), fun n => ?_, fun y hy => ?_⟩
  · have hn : Legal (f n) := hf n
    legal
  obtain ⟨x,hx,rfl⟩ := onto y hy
  obtain ⟨N,hN⟩ := u x hx
  exact ⟨N,fun n hn =>
    let ⟨i,e⟩ := hN n hn
    ⟨i,congrArg g e⟩⟩

theorem prod (h : Browsable α) (k : Browsable β) : Browsable (α × β) := by
  obtain ⟨f,hf,u⟩ := h
  obtain ⟨g,hg,v⟩ := k
  obtain ⟨a,b,e⟩ : ∃ a b : fixed ℕ ⟶ᵢ fixed ℕ, ∀ i j, ∃ t, a t = i ∧ b t = j := by
    standardize
    exact ⟨fun t => t.unpair.1, fun t => t.unpair.2, fun i j => ⟨Nat.pair i j,by simp⟩⟩
  refine ⟨fun n t => (f n (a t),g n (b t)),fun n => ?_,fun x hx => ?_⟩
  · have f' : Legal (f n) := hf n
    have g' : Legal (g n) := hg n
    legal
  obtain ⟨M,hM⟩ := u x.1 (by legal)
  obtain ⟨N,hN⟩ := v x.2 (by legal)
  refine ⟨max M N,fun n hn => ?_⟩
  obtain ⟨i,hi⟩ := hM n ((le_max_left ..).trans hn)
  obtain ⟨j,hj⟩ := hN n ((le_max_right ..).trans hn)
  obtain ⟨t,rfl,rfl⟩ := e i j
  exact ⟨t,Prod.ext hi hj⟩

/-- Cover legal points by continuum many legal charts on a testable domain. -/
theorem chart (h : Browsable α) :
    ∃ c : (ℕ → ℕ) → ShelfGrid → α, (∀ k, Legal (c k)) ∧
      ∀ x, Legal x → ∃ k i, c k i = x := by
  obtain ⟨b,cov⟩ := shelf_cover
  obtain ⟨f,hf,u⟩ := h
  obtain ⟨g,hg⟩ : ∃ g : fixed Letter ⟶ᵢ fixed ℕ, ∀ n, ∃ t, g t = n := by
    standardize
    let r (n : ℕ) : Letter := ⟨0,n⟩
    have ri : Function.Injective r := fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
    exact ⟨_,(Function.leftInverse_invFun ri).surjective⟩
  refine ⟨fun k i => f (k 0) (g (b (fun n => k (n+1)) i)),fun k => ?_,fun x hx => ?_⟩
  · have hf' : Legal (f (k 0)) := hf _
    legal
  obtain ⟨n,hn⟩ := u x hx
  obtain ⟨j,rfl⟩ := hn n le_rfl
  obtain ⟨t,rfl⟩ := hg j
  obtain ⟨k,i,rfl⟩ := cov t
  exact ⟨(Nat.casesOn (motive := fun _ => ℕ) · n k),i,rfl⟩

/-- If nonpositive loss is achievable task by task, achieve it simultaneously
  within tolerance. Use legal minimizers within each chart and internal success regions;
  by `strong_sat` finitely many charts suffice. -/
theorem choose {G : Scale} (h : Browsable α) {I : NSA.Obj}
    (hi : HFinite I) (hs : hcard I ≤ tinyHorizon)
    (loss : I → α → G.R) (achieve : ∀ i, ∃ x, Legal x ∧ loss i x ≤ 0)
    {ε : G.R} (pos : 0 < ε) (hl : Legal loss := by legal) :
    ∃ f : I → α, Legal f ∧ ∀ i, loss i (f i) ≤ ε := by
  classical
  have := testable_of_tiny hi hs
  have : Nonempty ShelfGrid := by
    have g := horizonN_gt 0
    standardize with g
    exact ⟨⟨0,g⟩,⟨0,g⟩⟩
  obtain ⟨c,hc,cov⟩ := h.chart
  have one (k) : ∃ (f : I → α) (p : IPred I), Legal f ∧
      (∀ i, i ∉ p → loss i (f i) ≤ ε) ∧
      ∀ i j, loss i (c k j) ≤ 0 → i ∉ p := by
    have hk : Legal (c k) := hc k
    obtain ⟨x,hx,h⟩ := Legal.choose_min
      (show Legal fun i j => loss i (c k j) by legal) (by legal)
    obtain ⟨g,hg⟩ := Legal.approxRes
      (show Legal fun i => loss i (c k (x i)) by legal)
    refine ⟨fun i => c k (x i),ppred (fun i => ε.val/2 < g i),by legal,?_,?_⟩
    · intro i hi
      rw [mem_ppred (by legal)] at hi
      rtrop only [hg i,hi,pos]
    intro i j le
    rw [mem_ppred (by legal)]
    rtrop only [pos,hg i,h i j,le]
  choose f p hf hit keep using one
  have patch (a : Finset (ℕ → ℕ)) :
      ∃ g : I → α, Legal g ∧ ∀ i k, k ∈ a → i ∉ p k → loss i (g i) ≤ ε := by
    induction a using Finset.induction_on with
    | empty => exact ⟨f id,hf id,by simp⟩
    | insert k _ _ ih =>
      obtain ⟨g,hg,h⟩ := ih
      have hk : Legal (f k) := hf k
      refine ⟨fun i => if i ∈ p k then g i else f k i,by legal,?_⟩
      intro i j hj hij
      dsimp only
      split
      · rcases Finset.mem_insert.mp hj with rfl|hj
        · contradiction
        exact h i j hj hij
      · exact hit k i ‹_›
  by_contra! bad
  obtain ⟨i,fail⟩ := strong_sat hi hs p (fun a => by
    obtain ⟨g,hg,h⟩ := patch a
    obtain ⟨i,hi⟩ := bad g hg
    exact ⟨i,fun k hk => by_contradiction fun z => hi.not_ge (h i k hk z)⟩)
  obtain ⟨x,hx,w⟩ := achieve i
  obtain ⟨k,j,rfl⟩ := cov x hx
  exact keep k i j w (fail k)

end Browsable

variable {m : Mill z}

/-- Mill enumeration clamped to cuts. -/
def browseSub (n : ℕ) (X : m.C.Obj) (j : ℕˢ) := X.hull (m.browse n X.wire j)

@[legal] theorem legal_browseSub (n : ℕ) : Legal (@browseSub z m n) := by unfold browseSub; legal

theorem browseSub_all {P : Probe} {A : P → m.C.Obj} (ha : Legal A)
    {U : ∀ i, (A i).Sub} (hu : Legal U) :
    ∃ N, ∀ n ≥ N, ∃ j : P ⟶ᵢ fixed ℕ, ∀ i, browseSub n (A i) (j i) = U i := by
  obtain ⟨N,hN⟩ := m.enum_all (P := P) (a := fun i => (A i).wire) (by legal)
    (U := fun i => (U i).zone) (by legal)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨j,hj⟩ := hN n hn
  refine ⟨j,fun i => ?_⟩
  rw [browseSub,hj]
  apply HX.Obj.Sub.zone_injective
  change _ ⊓ _ ⊔ _ = _
  rw [inf_eq_left.mpr (U i).hi, sup_eq_left.mpr (U i).lo]

namespace Browsable
variable (X : m.C.Obj)

theorem cuts (I : NSA.Obj.{0}) [Testable I] : Browsable (I → X.Sub) := by
  obtain ⟨P,r,s,w⟩ := Testable.exists_retract (A := I)
  obtain ⟨a,e⟩ : ∃ a : fixed ℕ ⟶ᵢ I ⟶ᵢ fixed ℕ, ∀ y, ∃ x, a x = y := by
    have h : HFinite I := Testable.finite
    standardize with h
    exact exists_surjective_nat _
  refine ⟨fun n j i => browseSub n X (a j i), fun n => by legal, fun y hy => ?_⟩
  obtain ⟨N,hN⟩ := browseSub_all (P := P) (A := fun _ => X) (by legal)
    (U := fun i => y (r i)) (by legal)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨j,hj⟩ := hN n hn
  obtain ⟨j',ej⟩ := Legal.internal (show Legal (fun i => j (s i)) by legal)
  obtain ⟨x,rfl⟩ := e j'
  refine ⟨x,?_⟩
  funext i
  dsimp only
  rw [← congrFun ej i,hj,w]

theorem cut : Browsable X.Sub :=
  let i : fixed Unit := ★(())
  (cuts X (fixed Unit)).via (fun f => f i) (fun y _ => ⟨fun _ => y,by legal,rfl⟩)

theorem sector : Browsable X.Sector :=
  ((cut X).prod (cut X)).via
    (fun z => ⟨z.1 ⊓ z.2,z.2,inf_le_right⟩)
    (fun x _ => ⟨(x.lo,x.hi),by legal,HX.Obj.Sector.ext (inf_eq_left.mpr x.le) rfl⟩)
