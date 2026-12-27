module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plume
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Teich
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.LagoonAct

/-!
# Implementation of mask and column formulas at fixed sensor

We only need the mask identities on bare data, but need the
columns on any data. On bare data the two intertwine, via whitening
respecting scalar action.

Also checks that columns
* depend only on their truncation when sufficiently pinned;
* form frames up to scaling on presentation of left-right inverses
  up to that scale modulo truncation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P4
open Common.Hodge P2 P3 Patch SharedCat LegTwist Surf
open scoped SharedCat.Cut

namespace Foam

section duration

variable {C T : Type} [Preorder C] {D : Type*} [Category* D] [Preadditive D]
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {F : T ⥤ C ⥤ D} {c : Cut T} {f : F ⟶ F}

lemma duration_killed (h : NatDuration f c) (k : QSlot.Killed F c) : f = 0 := by
  obtain ⟨g,-,rfl⟩ := h
  refine NatTrans.ext <| funext fun t => ?_
  calc
    _ = g.app t (t - c) (by rw [sub_eq_add_neg]) ≫ QSlot.inc F c t := (g.post ..).symm
    _ = 0 := by rw [k t, comp_zero]

end duration

section frame

lemma act_congr {A B : Type*} [Ring A] [Ring B]
    (ρ : A →+* B) {z : A} (hz : ρ z = 0) {a b : A} (d : z ∣ a - b) :
    ρ a = ρ b := by
  obtain ⟨c,k⟩ := d
  rw [← sub_eq_zero, ← map_sub, k, map_mul, hz, zero_mul]

variable {C : Type*} [Category* C] [Preadditive C]
variable {X Y : C}
variable {ι κ : Type} [DecidableEq ι] [Fintype κ]
variable {A : Type*} [CommRing A] {z : A} {n : ℕ}
variable {M : Matrix ι κ A} {L : Matrix κ ι A}

lemma act_turns (ρ : A →+* End X) (hz : ρ z = 0)
    (h : Turns z n M L) (i j) :
    (∑ k, ρ (L k i) ≫ ρ (M j k)) = if i = j then n • 𝟙 X else 0 := by
  calc
    _ = ρ ((M * L) j i) := by rw [Matrix.mul_apply,map_sum]; simp only [map_mul]; rfl
    _ = ρ (((n : A) • (1 : Matrix ι ι A)) j i) := act_congr ρ hz (h j i)
    _ = _ := by
      rw [Matrix.smul_apply,Nat.cast_smul_eq_nsmul,map_nsmul,Matrix.one_apply]
      split
      · rw [map_one,ite_eq_left (by symm; assumption)]; rfl
      · rw [map_zero,smul_zero,ite_eq_right (Ne.symm ‹_›)]

lemma pan_turns [Fintype ι] [DecidableEq κ]
    (P : Parts (fun _ : ι => X) Y) (ρ : A →+* End X) (hz : ρ z = 0)
    (h : Turns z n M L) (g : Turns z n L M) :
    Pan n (fun k => P.lift (fun i => ρ (M i k))) := by
  refine ⟨fun k => P.desc (fun i => ρ (L k i)),fun i j => ?_,?_⟩
  · rw [P.lift_desc]
    exact act_turns ρ hz g i j
  refine P.ι_ext fun i => P.π_ext fun j => ?_
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc,
    P.lift_π,P.ι_desc_assoc]
  rw [act_turns ρ hz h]
  split
  · subst j; simp
  · simp [P.ι_π_ne ‹_›]

end frame
end Foam

namespace Sense

variable {R : Realization} [R.World] {p : Nat.Primes} {I J : Type}
variable [Finite I] [LinearOrder I]
variable (S : Sense R p I) (A : Primary) (c : ℝ)
variable {ps qs : List (Cut (STw p I))} {x : I} {N : ℕ}

open _root_.MeasureTheory MeasureTheory Filter

lemma lather_ae (w : Wrd I) (m : S.Moored ps x)
    {a b : Spume p S.n} (h : a =ᵐ[volume] b) :
    S.lather w m a = S.lather w m b :=
  congrArg (TowerEnd.slot ps (m.live w)) (S.op_ae w x h)

lemma feather_ae (m : S.Moored ps x) {u v}
    (h : ∀ i, (u i : Spume p S.n) =ᵐ[volume] (v i : Spume p S.n)) :
    S.feather A c m u = S.feather A c m v := by
  refine (S.plume A c m).π_ext fun i => ?_
  rw [feather_π,feather_π]
  exact S.lather_ae 1 m (h i)

lemma lather_duration (w : Wrd I) (m : S.Moored ps x) (N : ℕ) :
    NatDuration (S.lather w m (Mist.red p S.n (Mist.z p ^ N))) (STw.exp p x N) := by
  have k : Mist.red p S.n (Mist.z p ^ N) =
      SimpleFunc.const _ (WInt.map p S.n (AInf.zPow p N)) := by
    ext
    rw [Mist.red_apply, SimpleFunc.pow_apply, SimpleFunc.const_apply]
    rw [show AInf.zPow p N = AInf.z p ^ N by
      simpa [AInf.zPow_one] using AInf.zPow_mul_natCast p 1 N]
    rfl
  rw [k]
  exact_mod_cast S.zPow_duration_slot w x N (m.live w)

lemma lather_vanish (w : Wrd I) (h : S.Flood ps x N) :
    S.lather w h.moored (Mist.red p S.n (Mist.z p ^ N)) = 0 :=
  Foam.duration_killed (S.lather_duration w h.moored N) (h.killed w)


@[reassoc] lemma feather_tuft {ps : List (Cut (SBase p I))}
    (m : S.Moored (shallow ps) x) (u t i) :
    (S.feather A c m u).app (plain t) ≫ (S.tuft A c m t).π i =
      (S.lagoonAt ps t).inv ≫ (S.pondAct x m.pond (u i)).app t := by
  rw [tuft_π, feather_π_app_assoc, Iso.comp_inv_eq, Category.assoc]
  rw [S.pondAct_lagoon m, Iso.inv_hom_id_assoc]

lemma twine_feather (m : S.Moored ps x) (u)
    {a : J ↪ I} (h : S.Lit 1 ps a)
    {t : STw p I} (ht : t.leg = 0) :
    (S.still.masking.mask ps a t).Twine ((S.mural A c x).masking.mask ps a t)
      ((S.feather A c m u).app t) := by
  obtain ⟨ps,rfl⟩ := h.bare.exists_shallow
  obtain ⟨t,rfl⟩ := STw.exists_plain ht
  intro s hs
  refine (S.tuft A c m t).π_ext fun i => ?_
  rw [Category.assoc, Category.assoc,
    feather_tuft, still_mask_assoc h, mural_mask_π _ _ _ _ h, feather_tuft_assoc,
    h.dawn.twine_pondAct _ t (u i) hs]

open Classical in
def quill (ps) (x) :
    (A.obj.ι → Mist p) →+ (S.slot 1 ps ⟶ S.slot (A.printAt x c) ps) :=
  if m : S.Moored ps x then
    (S.feather A c m).comp ((Mist.red p S.n).toAddMonoidHom.compLeft _)
  else 0

lemma quill_eq (m : S.Moored ps x) (u) :
    S.quill A c ps x u = S.feather A c m (Mist.red p S.n ∘ u) := by
  rw [quill,dite_eq_left m]
  rfl

def reelCore : S.Reel where
  base := S.still.masking
  ins A x c := (S.mural A c x).masking
  beam ps A x c := S.quill A c ps x
  res_beam h k A c u := by
    rw [S.quill_eq A c (h.res k), S.quill_eq A c h]
    exact S.res_feather A c h k _
  twine_beam h A c u _ _ hp _ ht := by
    rw [S.quill_eq A c h]
    exact S.twine_feather A c h _ hp ht
  beam_congr h A c u v d := by
    rw [S.quill_eq A c h.moored,S.quill_eq A c h.moored]
    refine (S.plume A c h.moored).π_ext fun i => ?_
    rw [feather_π, feather_π]
    exact Foam.act_congr ((S.lather 1 h.moored).comp _) (S.lather_vanish 1 h) (d i)
  pan_beam h A c _ _ _ _ _ _ f g := by
    simp only [S.quill_eq A c h.moored]
    exact Foam.pan_turns (S.plume A c h.moored)
      ((S.lather 1 h.moored).comp _) (S.lather_vanish 1 h) f g

end Sense
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
