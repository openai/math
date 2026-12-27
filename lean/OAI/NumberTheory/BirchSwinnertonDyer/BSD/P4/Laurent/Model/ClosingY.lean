module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.Model.ClosingGamma

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq
namespace BSD.P4.Laurent
open Wide

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]


variable {V : Type}


namespace Model

section

variable {X : Wide V C} {c : X.Coords} {s t : Finset V} {a b z : Pole V}
  (M : Model c s a) (N : Model c t b) {U : C}

variable (F : X.Frame) {k : V → ℤ} (e : Closing s t a b k)

open Preadditive

/-! Identify N.Y with representatives in Laurent t having
* no new heads;
* old part lifted from M.Y (M.ret vanishes).

First correct any vector to clear the new heads, then subtract the
meromorphic lift of the old obstruction.
-/

def clearHeads : X.LA t ⟶ X.LA t :=
  𝟙 _ - headsOut X s t k ≫ (M.closeΓSES N F e).s ≫ N.incl

def clearOld : X.LA t ⟶ X.LA t :=
  𝟙 _ - Laurent.forget X e.sub ≫ M.ret ≫ M.enlarge N e.enlarge ≫ N.incl

def representative : N.Y ⟶ X.LA t :=
  N.sec ≫ M.clearHeads N F e ≫ M.clearOld N e

@[reassoc] lemma clearHeads_headsOut :
    M.clearHeads N F e ≫ headsOut X s t k = 0 := by
  rw [clearHeads,sub_comp,Category.assoc,Category.assoc,
    (M.closeΓSES N F e).s_p, Category.comp_id, Category.id_comp, sub_self]

@[reassoc] lemma clearOld_headsOut :
    M.clearOld N e ≫ headsOut X s t k = headsOut X s t k := by
  simp [clearOld,sub_comp,M.enlarge_headsOut N e]

@[reassoc] lemma clearOld_forget :
    M.clearOld N e ≫ Laurent.forget X e.sub =
    Laurent.forget X e.sub ≫ M.proj ≫ M.sec := by
  simp [clearOld,sub_comp]
  apply sub_eq_of_eq_add'
  exact (M.splitting.into _).symm

@[reassoc] lemma incl_clearHeads :
    N.incl ≫ M.clearHeads N F e =
    (M.closeΓSES N F e).r ≫ M.enlarge N e.enlarge ≫ N.incl := by
  rw [clearHeads,comp_sub,Category.comp_id]
  apply sub_eq_of_eq_add
  rw [← Category.assoc N.incl]
  exact ((M.closeΓSES N F e).out _).symm

@[reassoc] lemma enlarge_clearOld :
    M.enlarge N e.enlarge ≫ N.incl ≫ M.clearOld N e = 0 := by
  simp [clearOld,comp_sub]

@[reassoc] lemma proj_representative :
    N.proj ≫ M.representative N F e =
    M.clearHeads N F e ≫ M.clearOld N e :=
  N.factor_proj _ (by rw [M.incl_clearHeads_assoc,M.enlarge_clearOld,Limits.comp_zero])

@[reassoc] lemma representative_proj :
    M.representative N F e ≫ N.proj = 𝟙 _ := by
  simp [representative,clearOld,clearHeads,sub_comp]

@[reassoc] lemma representative_headsOut :
    M.representative N F e ≫ headsOut X s t k = 0 := by
  rw [representative,Category.assoc,Category.assoc,
    clearOld_headsOut,clearHeads_headsOut,Limits.comp_zero]

@[reassoc] lemma tailsIn_representative :
    tailsIn X s t k ≫ N.proj ≫ M.representative N F e =
    tailsIn X s t k := by
  rw [proj_representative]
  simp [clearHeads,clearOld,sub_comp,comp_sub]

/-- Effect on quotient upon closing. -/
def closeY : N.Y ⟶ M.Y :=
  M.representative N F e ≫ Laurent.forget X e.sub ≫ M.proj

@[reassoc] lemma tailsIn_closeY :
    tailsIn X s t k ≫ N.proj ≫ M.closeY N F e = 0 := by
  rw [closeY,tailsIn_representative_assoc,tailsIn_forget_assoc,Limits.zero_comp]

@[reassoc] lemma representative_forget :
    M.representative N F e ≫ Laurent.forget X e.sub = M.closeY N F e ≫ M.sec := by
  simp [closeY,representative,M.clearOld_forget,M.clearOld_forget_assoc]

@[reassoc] lemma keep_closeY :
    keep X e.sub ≫ N.proj ≫ M.closeY N F e = M.proj := by
  rw [closeY,proj_representative_assoc,M.clearOld_forget_assoc]
  simp [clearHeads,sub_comp,comp_sub]

/-- Partial closing SES on Laurent quotient. -/
def closeYSES :
    Splitting (tailsIn X s t k ≫ N.proj) (M.closeY N F e) where
  r := M.representative N F e ≫ tailsOut X s t k
  s := M.sec ≫ keep X e.sub ≫ N.proj
  zero := by rw [Category.assoc,M.tailsIn_closeY]
  i_r := by rw [Category.assoc,M.tailsIn_representative_assoc,tailsIn_tailsOut]
  s_p := by rw [Category.assoc,Category.assoc,M.keep_closeY,M.sec_proj]
  total := by
    have h := M.representative N F e ≫= close_parts X s t k e.sub =≫ N.proj
    rw [add_comm,Category.assoc]
    simpa only [comp_add,add_comp,Category.assoc,Category.id_comp,Category.comp_id,
      M.representative_headsOut_assoc,Limits.zero_comp,add_zero,M.representative_proj,
      M.representative_forget_assoc] using h

/-! ## Estimates -/

lemma clearHeads_fringe : (M.clearHeads N F e).Fringe (M.closeCost N k) :=
  DSeq.Hom.Fringe.id.sub ((headsOut_drop ..).fringe.comp
    ((M.closeΓSES_s_fringe N F e).comp (N.incl_fringe.mono (M.right_closeCost N))))

lemma clearOld_fringe : (M.clearOld N e).Fringe (M.closeCost N k) :=
  DSeq.Hom.Fringe.id.sub <|
    (forget_drop ..).fringe.comp <|
    (M.ret_fringe.mono (M.left_closeCost N)).comp <|
    (M.close_enlarge_fringe N e).comp
      (N.incl_fringe.mono (M.right_closeCost N))

lemma representative_fringe : (M.representative N F e).Fringe (M.closeCost N k) :=
  (N.sec_fringe.mono (M.right_closeCost N)).comp
    ((M.clearHeads_fringe N F e).comp (M.clearOld_fringe N e))

lemma closeY_fringe : (M.closeY N F e).Fringe (M.closeCost N k) :=
  (M.representative_fringe N F e).comp <|
    (forget_drop ..).fringe.comp (M.proj_fringe.mono (M.left_closeCost N))

lemma closeYSES_r_fringe : (M.closeYSES N F e).r.Fringe (M.closeCost N k) :=
  (M.representative_fringe N F e).comp (tailsOut_drop ..).fringe

lemma closeYSES_s_fringe : (M.closeYSES N F e).s.Fringe (M.closeCost N k) :=
  (M.sec_fringe.mono (M.left_closeCost N)).comp <|
    (keep_drop ..).fringe.comp (N.proj_fringe.mono (M.right_closeCost N))

end

namespace Tame
variable {T : TameSys C} [T.Law] {I : Type} {u : I → ℝ} {h : V → ℝ}
  {X : I → Wide V C} {c : ∀ i, (X i).Coords}
  {s t : I → Finset V} {a b : I → Pole V}
  {M : ∀ i, Model (c i) (s i) (a i)}
  {N : ∀ i, Model (c i) (t i) (b i)}
  (hM : Tame T h u M) (hN : Tame T h u N)
  {F : ∀ i, (X i).Frame} (hF : Frame.Tame T h u F)
  {k : I → V → ℤ}
  (e : ∀ i, Closing (s i) (t i) (a i) (b i) (k i))
include hM hN

lemma clearOld :
    DSeq.Tame T u (fun i => (M i).clearOld (N i) (e i)) :=
  (DSeq.Tame.id hN.LA).sub <|
    (hM.forget hN _).comp <|
    hM.ret.comp <|
    (hM.enlarge hN _).comp hN.incl

include hF

lemma clearHeads :
    DSeq.Tame T u (fun i => (M i).clearHeads (N i) (F i) (e i)) :=
  (DSeq.Tame.id hN.LA).sub <|
    (hN.headsOut s k).comp <|
    (hM.closeΓSES hN hF e).s.comp hN.incl

lemma representative :
    DSeq.Tame T u (fun i => (M i).representative (N i) (F i) (e i)) :=
  hN.sec.comp ((hM.clearHeads hN hF e).comp (hM.clearOld hN e))

lemma closeY :
    DSeq.Tame T u (fun i => (M i).closeY (N i) (F i) (e i)) :=
  (hM.representative hN hF e).comp ((hM.forget hN _).comp hM.proj)

lemma closeYSES :
    Splitting.LiteralTame T u (fun i => (M i).closeYSES (N i) (F i) (e i)) where
  incl := (hN.tailsIn s k).comp hN.proj
  proj := hM.closeY hN hF e
  r := (hM.representative hN hF e).comp (hN.tailsOut s k)
  s := hM.sec.comp ((hM.keep hN _).comp hN.proj)

end Tame
end Model
end BSD.P4.Laurent

end OAI.NumberTheory.BirchSwinnertonDyer
