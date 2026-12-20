module
public import OAI.NumberTheory.EllipticRank.Low.Drawer
public import OAI.NumberTheory.EllipticRank.Low.Develop
public import OAI.NumberTheory.EllipticRank.Low.Fitting

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Shoot

variable {r : Reel} {q : Cold r.C} (s : Shoot q) {a b : r.sig.Wire}

theorem shelf {P : Probe} {A : P → r.sig.Wire} (hA : Legal A) :
    Nonempty (s.spool.Shelf A) := by
  obtain ⟨d⟩ := q.pairDrawer (A := fun p => core (A p))
    s.legal_budget (by legal) (fun j => ⟨s.pos_budget j,s.budget_ok j⟩)
  let Y (p : P) (t : s.J ⟶ᵢ d.T) j := d.zone p j (t j)
  have run {I : NSA.Obj.{3}} {g : I → P} {k : I → (s.J ⟶ᵢ d.T)}
      (hg : IsInternal g) (hk : IsInternal k) :
      s.Negative (fun i => Y (g i) (k i)) := by
    intro K u hu j hj
    refine d.fast _ _ _ (hg.comp hu) hj ?_
    obtain ⟨_,rfl⟩ := hk; obtain ⟨_,rfl⟩ := hu; obtain ⟨_,rfl⟩ := hj; is_internal
  have leg (p t) : Legal (Y p t) :=
    s.leg (run (g := fun _ : Probe.solo => p) (k := fun _ => t)
      (by is_internal) (by is_internal)) (std PUnit.unit)
  refine ⟨{
    T := _
    give := fun p t => s.lag (s.develop (Y p t) (leg p t))
    ne := d.ne.elim (fun x => (isInternal_const s.J x).elim fun f _ => ⟨f⟩)
    stock := fun g _ hg hk => s.stock g A (run hg hk) hg hA
    cover := ?_
  }⟩
  intro I g U hg hU
  obtain ⟨t,⟨t,rfl⟩,eq⟩ := d.cover (fun x : I ×ᵢ s.J => g (ifst x)) isnd
    (hg.comp (by is_internal)) (by is_internal) _
    (hU.rush ifst (by is_internal) isnd (by is_internal))
  obtain ⟨k,k_t⟩ : ∃ k : I ⟶ᵢ s.J ⟶ᵢ d.T, ∀ i j, k i j = t (ipair i j) := by
    standardize; exact ⟨fun i j => t (i,j),fun _ _ => rfl⟩
  refine ⟨k,isInternal_arr _,fun i => congrArg s.lag
    (s.positive (leg _ _) (funext fun j => ?_) (hU.script i))⟩
  unfold Y; rw [k_t]
  specialize eq (ipair i j)
  rw [ifst_ipair,isnd_ipair] at eq
  exact eq

instance : s.spool.Ready s.meter where
  lag := s.delay
  joint := by
    intro P A U hA hU h
    obtain ⟨m⟩ := s.shelf hA
    obtain ⟨_,u⟩ := q.supply (Z := fun p => (U p).montage.zone) (by legal) (by legal)
    exact m.fit s.low s.delay hA ⟨_,u⟩ h

end Shoot
