module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.AtlanticClose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.Atlantic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth
open Filter
namespace BSD.P4.Atlantic

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C] [RankCat C] {V : Type}


open Wide Laurent

variable {o : V} {h : V → ℝ} {T : TameSys C} [T.Law] [T.RankComplete]
    {P : Pack C} [T.Packs P]
    {A B D : Atlantic o h T P} {s : Finset V} {a b c : Pole V}


namespace Hom

variable {f : A ⟶ B}
variable {t : Finset V} {a' b' : Pole V} {k k' : V → ℤ}
variable (hs : o ∈ s)

section

variable (e : Closing s t a b k) (e' : Closing s t a' b' k')
    (hf : f.AllowsOff s a a')
include e e' hf

lemma AllowsOff.after : f.AllowsOff t b b' := by
  intro v hv p
  rw [← e.eq v hv,← e'.eq v hv]
  exact hf (fun x => hv (e.sub x)) p

include hs

lemma tail_allows (v : Closings s t) :
    (f.localMap v).mat.Allows (k v) (k' v) := by
  have h := hf.get hs v.notMem
  rw [← e.edge v,← e'.edge v] at h
  exact (f.finite_allows _).mp h

end

/-! ## Naturality on new heads and tails -/

def tailMap (f : A ⟶ B) (v : V) (i j : ℤ) : (A.LA v).tail i ⟶ (B.LA v).tail j :=
  (A.LA v).incl _ ≫ f.localMap v ≫ (B.LA v).proj _

def headMap (f : A ⟶ B) (v : V) (i j : ℤ) : (A.LA v).head i ⟶ (B.LA v).head j :=
  (A.LA v).incl _ ≫ f.localMap v ≫ (B.LA v).proj _


section
variable {v : V} {i j : ℤ}
    (p : (f.localMap v).mat.Allows i j)
include p

@[reassoc] lemma tailMap_incl :
    f.tailMap v i j ≫ (B.LA v).incl _ =
    (A.LA v).incl _ ≫ f.localMap v := by
  rw [tailMap,Category.assoc,Category.assoc,RCat.proj_incl]
  exact (RCat.allows_iff_tail _).mp p

@[reassoc] lemma proj_headMap :
    (A.LA v).proj _ ≫ f.headMap v i j =
    f.localMap v ≫ (B.LA v).proj _ := by
  rw [headMap,RCat.proj_incl_assoc]
  exact (RCat.allows_iff_head _).mp p

@[reassoc] lemma tailMap_comp (g : B ⟶ D) (z : ℤ) :
    f.tailMap v i j ≫ g.tailMap v j z = (f ≫ g).tailMap v i z := by
  nth_rw 2 [tailMap]
  rw [tailMap_incl_assoc p,tailMap,localMap_comp,Category.assoc]

@[reassoc] lemma headMap_comp (g : D ⟶ A) (z : ℤ) :
    g.headMap v z i ≫ f.headMap v i j = (g ≫ f).headMap v z j := by
  rw [headMap,Category.assoc,Category.assoc,proj_headMap p,
    headMap,localMap_comp,Category.assoc]

end

@[simp] lemma tailMap_id (v : V) (i : ℤ) :
    (𝟙 A : A ⟶ A).tailMap v i i = 𝟙 _ := by simp [tailMap]

@[simp] lemma headMap_id (v : V) (i : ℤ) :
    (𝟙 A : A ⟶ A).headMap v i i = 𝟙 _ := by simp [headMap]

def tailsMap (f : A ⟶ B) (s t : Finset V) (k k' : V → ℤ) :
    A.tails s t k ⟶ B.tails s t k' :=
  RCat.sigmaMap fun v => f.tailMap v (k v) (k' v)

def headsMap (f : A ⟶ B) (s t : Finset V) (k k' : V → ℤ) :
    A.heads s t k ⟶ B.heads s t k' :=
  RCat.sigmaMap fun v => f.headMap v (k v) (k' v)

section
variable (e : Closing s t a b k) (e' : Closing s t a' b' k')
    (hf : f.AllowsOff s a a')
include hs e e' hf

@[reassoc] lemma tailsMap_in :
    f.tailsMap s t k k' ≫ B.tailsIn s t k' =
    A.tailsIn s t k ≫ f.locals t :=
  RCat.σι_ext fun v => by
    rw [tailsMap,RCat.σι_map_assoc,B.σι_tailsIn,tailMap_incl_assoc (tail_allows hs e e' hf v),
      A.σι_tailsIn_assoc,σι_locals]

@[reassoc] lemma out_headsMap :
    A.headsOut s t k ≫ f.headsMap s t k k' =
    f.locals t ≫ B.headsOut s t k' :=
  RCat.σπ_ext fun v => by
    simp only [headsMap,Category.assoc,RCat.map_σπ]
    rw [A.headsOut_σπ_assoc]
    rw [proj_headMap (tail_allows hs e e' hf v),B.headsOut_σπ,locals_σπ_assoc]

end

variable [T.AllObj] [T.AllMap]

@[reassoc] lemma enlarge_actΓ (e : Enlargement s t a b) (e' : Enlargement s t a' b')
    (h : f.AllowsOff s a a') (h' : f.AllowsOff t b b') :
    A.enlarge hs e ≫ f.actΓ t b b' (e.sub hs) =
    f.actΓ s a a' hs ≫ B.enlarge hs e' := by
  rw [← cancel_mono (B.incl t b' (e.sub hs))]
  apply RCat.σπ_ext
  intro v
  simp only [Category.assoc,incl_σπ]
  rw [actΓ_exp _ h',A.enlarge_exp_assoc,B.enlarge_exp,actΓ_exp _ h]

variable (e : Closing s t a b k) (e' : Closing s t a' b' k')
    (hf : f.AllowsOff s a a')
include hs e e' hf

@[reassoc] lemma actΓ_headsMap :
    f.actΓ t b b' (e.sub hs) ≫ B.incl t b' (e.sub hs) ≫ B.headsOut s t k' =
    A.incl t b (e.sub hs) ≫ A.headsOut s t k ≫ f.headsMap s t k k' := by
  rw [actΓ_incl_assoc _ (hf.after e e'),out_headsMap hs e e' hf]

@[reassoc] lemma tailsMap_actY :
    f.tailsMap s t k k' ≫ B.tailsIn s t k' ≫ B.proj t b' (e.sub hs) =
    A.tailsIn s t k ≫ A.proj t b (e.sub hs) ≫ f.actY t b b' (e.sub hs) := by
  rw [tailsMap_in_assoc hs e e' hf,proj_actY _ (hf.after e e')]

@[reassoc] lemma tailMap_actY (v : Closings s t) :
    f.tailMap v (k v) (k' v) ≫ (B.LA v).incl _ ≫
      RCat.σι (fun w : t => B.LA w) v.place ≫ B.proj t b' (e.sub hs) =
    (A.LA v).incl _ ≫ RCat.σι (fun w : t => A.LA w) v.place ≫
      A.proj t b (e.sub hs) ≫ f.actY t b b' (e.sub hs) := by
  rw [tailMap_incl_assoc (tail_allows hs e e' hf v),
    proj_actY _ (hf.after e e'),σι_locals_assoc]

/-- Closing on Y is natural under Atlantic morphisms respecting the
prescribed closed bounds. -/
@[reassoc] lemma actY_closeY :
    f.actY t b b' (e.sub hs) ≫ B.closeY hs e' =
    A.closeY hs e ≫ f.actY s a a' hs := by
  apply A.closeY_ext hs e
  · intro v
    rw [proj_actY_assoc _ (hf.after e e'),σι_locals_assoc,B.proj_closeY hs e' v,
      A.proj_closeY_assoc hs e v,proj_actY _ hf,σι_locals_assoc]
  · intro v
    rw [← tailMap_actY_assoc hs e e' hf v,B.tail_closeY,Limits.comp_zero,
      A.tail_closeY_assoc,Limits.zero_comp]

end Hom
end BSD.P4.Atlantic

end OAI.NumberTheory.BirchSwinnertonDyer
