module

public import OAI.NumberTheory.Langlands.AFBasic

/-!
# Extending natural transformations from a subquotient-dense family
-/

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

variable {I : Sort*} {D : Ac} {E : Ac} [Abel D] [Abel E]

/-- Each object in the target is a subquotient of some member of the family. -/
@[expose] public def SubquotDenseFamily (F : I → D) : Prop :=
  ∀ Y : D, ∃ (X : I) (Z : D) (i : Mor Z (F X)) (p : Mor Z Y), i.Monic ∧ p.Epic

namespace SubquotDenseFamily

open scoped Ac
open AF

variable {F : I → D} (d : SubquotDenseFamily F) {H K : AF D E} {U V Y : D}

include d in
public theorem at_ext_of_half (eH : H.RightExact) (eK : K.LeftExact)
    {a b : AT H K} (h : ∀ X, a.app (F X) = b.app (F X)) : a = b := by
  ext Y
  obtain ⟨X,U,i,p,hi,hp⟩ := d Y
  have hu : a.app U = b.app U :=
    (eK.map_monic hi).cancel.mp (by rw [← a.natural, ← b.natural, h])
  exact (eH.map_epic hp).cancel.mp (by rw [a.natural, b.natural, hu])

include d in
public theorem at_ext (eH : H.Exact) (eK : K.Exact)
    {a b : AT H K} (h : ∀ X, a.app (F X) = b.app (F X)) : a = b :=
  d.at_ext_of_half eH.rightExact eK.leftExact h

variable (a : ∀ X, Mor (H (F X)) (K (F X)))

include d in
/-- Lift a map after epic refinement by a subobject of some F X. -/
public theorem refine_epi (f : Mor U Y) {p : Mor V Y} (hp : p.Epic) :
    ∃ (X : I) (W : D) (i : Mor W (F X)) (u : Mor W U) (v : Mor W V),
      i.Monic ∧ u.Epic ∧ u ≫ₐ f = v ≫ₐ p := by
  let R := ((bip.fst ≫ₐ f) - (bip.snd ≫ₐ p)).ker
  obtain ⟨X,W,i,r,hi,hr⟩ := d R.obj
  refine ⟨X,W,i,r ≫ₐ R.incl ≫ₐ bip.fst,r ≫ₐ R.incl ≫ₐ bip.snd,hi,hr.seq ?_,?_⟩
  · intro x
    obtain ⟨y,hy⟩ := hp (f x)
    have hm : bip.pair x y ∈ R := by simp [R, hy]
    obtain ⟨z,hz⟩ := show bip.pair x y ∈ R.incl.range by simpa
    exact ⟨z,by simp [hz]⟩
  · refine Mor.ext fun x => ?_
    simpa only [R, Mor.mem_ker, Mor.sub_apply, sub_eq_zero, Mor.seq_apply] using R.incl_mem (r x)

private structure SubFit (b : Mor (H U) (K U)) : Prop where
  embed : ∃ (X : I) (i : Mor U (F X)), i.Monic
  sq {X} (j : Mor U (F X)) : b ≫ₐ K.map j = H.map j ≫ₐ a X

private theorem subNat (eK : K.LeftExact) {b c} (hb : SubFit a b) (hc : SubFit a c)
    (f : Mor U V) : H.map f ≫ₐ c = b ≫ₐ K.map f := by
  obtain ⟨X,i,hi⟩ := hc.embed
  apply (eK.map_monic hi).cancel.mp
  rw [Mor.seq_assoc, Mor.seq_assoc, hc.sq, ← K.map_seq, hb.sq, map_seq, Mor.seq_assoc]

/-- Condition on a family: simultaneously lift through pairs. -/
@[expose] public def Pairs : Prop :=
  ∀ {X Y U} (i : Mor U (F X)) (j : Mor U (F Y)), i.Monic →
    ∃ b : Mor (H U) (K U),
      b ≫ₐ K.map i = H.map i ≫ₐ a X ∧ b ≫ₐ K.map j = H.map j ≫ₐ a Y

private theorem sub_exists (eK : K.LeftExact) (ha : Pairs a)
    {X} {i : Mor U (F X)} (hi : i.Monic) :
    ∃ b : Mor (H U) (K U), SubFit a b := by
  obtain ⟨b,hb,_⟩ := ha i i hi
  refine ⟨b, ⟨⟨X,i,hi⟩, fun {Y} j => ?_⟩⟩
  obtain ⟨c,hc,hj⟩ := ha i j hi
  rwa [show b = c from (eK.map_monic hi).cancel.mp (hb.trans hc.symm)]

variable {a}

include d in
/-- Extend an AT given simultaneous lifting through pairs (mixed variance of exactness). -/
public theorem exists_at_of_pairs (eH : H.RightExact) (eK : K.LeftExact)
    (a : ∀ X, Mor (H (F X)) (K (F X)))
    (ha : Pairs a) :
    ∃ b : AT H K, ∀ X, b.app (F X) = a X := by
  -- First define components on objects admitting a mono into some F X. They
  -- satisfy naturality for every map from such an object to any F X,
  -- by the pair condition (sub_exists), hence between such objects (subNat).
  -- Extend by descent through an epi from such an object.
  have step (Y : D) : ∃ c : Mor (H Y) (K Y), ∀ {U b}, SubFit a b → ∀ g : Mor U Y,
      H.map g ≫ₐ c = b ≫ₐ K.map g := by
    obtain ⟨X,V,i,p,hi,hp⟩ := d Y
    obtain ⟨v,hv⟩ := sub_exists a eK ha hi
    obtain ⟨r,hr⟩ := sub_exists a eK ha (p.ker.incl_monic.seq hi)
    have h0 : H.map p.ker.incl ≫ₐ v ≫ₐ K.map p = 0 := by
      rw [← Mor.seq_assoc, subNat a eK hr hv, Mor.seq_assoc, ← K.map_seq,
          p.ker_incl_seq, map_zero, Mor.seq_zero]
    obtain ⟨ex,ep⟩ := eH p.exact_ker hp
    let c := ex.desc ep _ h0
    have hc : H.map p ≫ₐ c = v ≫ₐ K.map p := ex.seq_desc ..
    refine ⟨c, fun {U b} hb g => ?_⟩
    -- Naturality via an epi refinement lifting g through p.
    obtain ⟨Z,W,j,s,t,hj,hs,hst⟩ := d.refine_epi g hp
    obtain ⟨w,hw⟩ := sub_exists a eK ha hj
    apply (eH.map_epic hs).cancel.mp
    rw [← Mor.seq_assoc _ b, subNat a eK hw hb, ← Mor.seq_assoc, ← map_seq, hst,
      map_seq, Mor.seq_assoc, hc, ← Mor.seq_assoc, subNat a eK hw hv,
      Mor.seq_assoc, ← map_seq, ← hst, map_seq, Mor.seq_assoc]
  choose c hc using step
  have nat {Y Z} (f : Mor Y Z) : H.map f ≫ₐ c Z = c Y ≫ₐ K.map f := by
    obtain ⟨X,V,i,p,hi,hp⟩ := d Y
    obtain ⟨v,hv⟩ := sub_exists a eK ha hi
    apply (eH.map_epic hp).cancel.mp
    rw [← Mor.seq_assoc, ← map_seq, hc Z hv, ← Mor.seq_assoc _ (c Y), hc Y hv, map_seq,
        Mor.seq_assoc]
  refine ⟨⟨c,nat⟩, fun X => ?_⟩
  obtain ⟨v,hv⟩ := sub_exists a eK ha (IsoA.refl (F X)).hom_monic
  change c (F X) = _
  have h := hc _ hv (aid _)
  rw [hv.sq] at h
  simpa using h

/-- The biproduct trick to check `Pairs`: lift through a pair
simultaneously, by testing a single subobject on a larger object. -/
public theorem lift_pair (eK : K.LeftExact) {A B T : D}
    (i : Mor U A) (j : Mor U B) (hi : i.Monic)
    (k : Mor U T) (f : Mor T A) (g : Mor T B)
    (t : Mor (H T) (K T))
    (ht : ∀ s : Sb T, t.Sends (H.sub s) (K.sub s))
    (ki : k ≫ₐ f = i) (kj : k ≫ₐ g = j)
    {a : Mor (H A) (K A)} {b : Mor (H B) (K B)}
    (nf : H.map f ≫ₐ a = t ≫ₐ K.map f) (ng : H.map g ≫ₐ b = t ≫ₐ K.map g) :
    ∃ c : Mor (H U) (K U), c ≫ₐ K.map i = H.map i ≫ₐ a ∧ c ≫ₐ K.map j = H.map j ≫ₐ b := by
  subst i j
  have hk := hi.of_seq
  obtain ⟨c,hc⟩ := (eK.map_monic hk).exists_lift (H.map k ≫ₐ t) (by
    rw [Mor.range_seq]
    have h := ht k.range
    rw [H.sub_range_of_monic hk, K.sub_range_of_monic hk] at h
    exact Mor.sends_iff_push.mp h)
  exact ⟨c, by rw [K.map_seq, H.map_seq, ← Mor.seq_assoc, hc]; simp [nf],
            by rw [K.map_seq, H.map_seq, ← Mor.seq_assoc, hc]; simp [ng]⟩

include d

/-- Extend an AT from a subquotient-dense family, testing on pairs. -/
public theorem exists_at_of_half (eH : H.RightExact) (eK : K.LeftExact)
    (a : ∀ X, Mor (H (F X)) (K (F X)))
    (ha : ∀ X Y (s : Sb (bip (F X) (F Y))),
      ((H.bipIso _ _).hom ≫ₐ bip.map (a X) (a Y) ≫ₐ (K.bipIso _ _).inv).Sends
        (H.sub s) (K.sub s)) :
    ∃ b : AT H K, ∀ X, b.app (F X) = a X := by
  apply d.exists_at_of_pairs eH eK
  intro X Y _ i j hi
  exact lift_pair eK i j hi (bip.lift i j) bip.fst bip.snd _ (ha X Y)
    (by simp) (by simp) (by simp) (by simp)

/-- Extend an AT from a subquotient-dense family, testing on pairs. -/
public theorem exists_at (eH : H.Exact) (eK : K.Exact)
    (a : ∀ X, Mor (H (F X)) (K (F X)))
    (ha : ∀ X Y (s : Sb (bip (F X) (F Y))),
      ((H.bipIso _ _).hom ≫ₐ bip.map (a X) (a Y) ≫ₐ (K.bipIso _ _).inv).Sends
        (H.sub s) (K.sub s)) :
    ∃ b : AT H K, ∀ X, b.app (F X) = a X :=
  d.exists_at_of_half eH.rightExact eK.leftExact a ha

end SubquotDenseFamily
end OAI.CategoryTheory.Langlands
