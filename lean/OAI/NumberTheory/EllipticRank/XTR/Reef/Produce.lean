module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Bundle
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Drop
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Chime
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Pivot
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Cool
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Locate

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

open Grid Pier

/-- Add three extra columns (for binary incidences, pivoting). -/
@[internal] def Aug (U : NSA.Obj.{0}) : NSA.Obj.{0} := ★(U ⊕ Fin 3)
@[internal] def Solo : NSA.Obj.{0} := ★(Unit)

theorem augment (U : NSA.Obj.{0}) [locTier.Small U] (l : Menu U)
    (small : locTier.Mod (HFinset.card l)) :
    ∃ (A : NSA.Obj.{0}) (_ : locTier.Small A) (w : Grid U Solo A Reed Reed)
      (p : Pier A) (f : Menu A),
      (∀ a, HFinset.card (block w a) = HFinset.card a) ∧
      (∀ a, Off (pair p) (block w a)) ∧ locTier.Mod (HFinset.card f) ∧
      braid p ∈ f ∧ ∀ g, g ∈ l → push w g ∈ f := by
  have hu : HFinite U := inferInstance
  have ma : locTier.Small (Aug U) := by
    have c : hcard (Aug U) = hcard U + 3 := by standardize with hu; simp
    exact ⟨by standardize with hu; infer_instance,by rw [c]; push_cast; trop [locTier.small_mod U]⟩
  obtain ⟨w,p,c,d⟩ : ∃ (w : Grid U Solo (Aug U) Reed Reed) (p : Pier (Aug U)),
      HFinset.card (on w) = 1 ∧ ∀ k i, site w k i ∉ pair p := by
    standardize
    let s : Unit × U ↪ U ⊕ Fin 3 := ⟨fun t => .inl t.2,by rintro ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩; simp⟩
    refine ⟨⟨s,{()},Equiv.prodPUnit _⟩,
      ⟨.inr 0,.inr 1,.inr 2,by simp,by simp,by simp⟩,by simp,by simp [s]⟩
  obtain ⟨f,t,k,h⟩ : ∃ f : Menu (Aug U), HFinset.card f ≤ HFinset.card l + 1 ∧
      braid p ∈ f ∧ ∀ g, g ∈ l → push w g ∈ f := by
    standardize
    classical
    exact ⟨insert p.braid (l.image _), (Finset.card_insert_le ..).trans
      (Nat.add_le_add_right Finset.card_image_le _),
      Finset.mem_insert_self .., fun _ m =>
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem (Wire.push w.s w.c) m)⟩
  refine ⟨_,ma,w,p,f,by simp [card,c],?_,by xrtrop +cash,k,h⟩
  intro a j m; obtain ⟨z,_,i,_,rfl⟩ := (mem w ..).mp m; exact d _ _

theorem produces (coarse : ledgerD ≤ G) (go : Gossip V) (np : NoPort V) :
    Produces V := by
  intro U hu mu l ml
  have sm : locTier.Small U := ⟨hu,mu⟩
  obtain ⟨A,a,w,p,f,c,d,mf,g,k⟩ := augment U l ml
  obtain ⟨_,_,_,st,q,r,u⟩ := bundle coarse go np f mf
  obtain ⟨_,_,_,st',surf,flat,loud,b⟩ := drop st q r u
  obtain ⟨i,s,off,sub,no⟩ := ring_pivot surf flat b loud (Two.stack np.2.1 st') p g
  have cs : pebble.Mod (HFinset.card s) := by
    have ct : HFinset.card s ≤ HFinset.card (pair p) := by
      standardize with sub; exact Finset.card_le_card sub
    rw [pair_size] at ct
    xrtrop +cash only [ct]
  obtain ⟨_,_,_,_,roll⟩ := pivot surf flat b off cs no
  obtain ⟨_,_,_,_,_,cool⟩ := roll.cool surf
  obtain ⟨W,_,_,st'',dock⟩ := cool.dock st' surf b
  exact ⟨W,Reed,inferInstance,_,st'',reed_card,
    dock.locate w l k (fun a j m h => d a j m (sub h)) c⟩
