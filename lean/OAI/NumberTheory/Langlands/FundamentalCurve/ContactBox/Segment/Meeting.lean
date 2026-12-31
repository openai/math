module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Segment.Leaf

/-!
# Two leaves meeting: calls for clipped overlays
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


namespace Segment

open Set Leaf

variable {H c d : ℝ} {F : Type} {S L R : Segment H}

/-- Independent recombination of two bids. -/
def Leaf.Interlaces (A : Leaf F L c) (B : Leaf F R d) :=
  ∀ i j, ∃ k, A.price k = A.price i ∧ A.flag k = A.flag i ∧
    B.price k = B.price j ∧ B.flag k = B.flag j

lemma Leaf.Interlaces.symm {A : Leaf F L c} {B : Leaf F R d}
    (h : A.Interlaces B) : B.Interlaces A :=
  fun i j =>
    let ⟨k,p,q,r,s⟩ := h j i
    ⟨k,r,s,p,q⟩

namespace Sewn

open Finset
variable (T : Sewn L R S) (A : Leaf F L c) (B : Leaf F R d)

def pair (i j : F) (t : ℝ) :=
  T.zip (A.flag i) (B.flag j) ⊓ S.bar (t - (A.price i + B.price j))

variable [Fintype F]

def joint (t) := univ.sup fun i => T.pair A B i i t

def overlay (f : S.W → S.W) (M t) := f (T.joint A B t) ⊔ T.joint A B (t-M)

lemma joint_swap (t) :
    T.swap.joint B A t = T.joint A B t :=
  sup_congr rfl fun _ _ => by rw [pair,pair,swap_zip,add_comm (B.price _)]

lemma overlay_swap (f M t) :
    T.swap.overlay B A f M t = T.overlay A B f M t := by
  rw [overlay,overlay,joint_swap,joint_swap]

variable (hs : T.Sharp) (h : A.Interlaces B)
include hs h

lemma joint_zip {t} (ht : t ≤ H) :
    T.joint A B t = T.zip (A.base t) (B.base H) := by
  calc
    _ = univ.sup fun i => univ.sup fun j => T.pair A B i j t := by
      apply le_antisymm
      · exact sup_mono_fun (fun i _ => le_sup (f := fun j => T.pair A B i j t) (mem_univ i))
      refine Finset.sup_le (fun i _ => Finset.sup_le fun j _ => ?_)
      obtain ⟨k,p,q,r,s⟩ := h i j
      have : T.pair A B k k t = T.pair A B i j t := by rw [pair,pair,p,q,r,s]
      rw [← this]
      exact le_sup (f := fun k => T.pair A B k k t) (mem_univ k)
    _ = _ := by
      rw [Leaf.base,Leaf.base,
        map_join (T.zip · _) (fun _ _ => T.zip_sup_left ..) (T.zip_bot_left _)]
      refine sup_congr rfl fun i _ => ?_
      rw [map_join _ (fun _ _ => T.zip_sup_right ..) (T.zip_bot_right _)]
      refine sup_congr rfl fun j _ => ?_
      have a := add_nonneg (sub_nonneg.mpr ht) (A.good i)
      rw [A.part_eq ht,B.part_eq le_rfl,sub_self,zero_add,
        T.crop_left a,T.crop_right (B.good _), S.crop_crop a (B.good _),
        (hs.1.pure (A.pure i) (B.pure j)).crop (add_nonneg a (B.good j)),
        pair]
      ring_nf

lemma joint_eq {t} (ht : t ≤ H) :
    T.joint A B t = S.atPrice (T.zip (A.base H) (B.base H)) t := by
  rw [T.joint_zip _ _ hs h ht, atPrice, ← T.crop_left (sub_nonneg.mpr ht),
    A.crop_base (sub_nonneg.mpr ht) le_rfl, sub_sub_cancel]

lemma overlay_left (q : A.Overlay) (f : S.W → S.W)
    (hf : ∀ x y, f (T.zip x y) = T.zip (q.e.img x) y)
    {M} (hM : 0 ≤ M) {t} (ht : t ≤ H) :
    T.overlay A B f M t = S.atPrice (T.zip (q.clip M H) (B.base H)) t := by
  rw [overlay,T.joint_zip _ _ hs h ht,T.joint_zip _ _ hs h ((sub_le_self t hM).trans ht),
    hf, ← T.zip_sup_left, ← Leaf.Overlay.clip, atPrice,
    ← T.crop_left (sub_nonneg.mpr ht),q.crop_clip hM (sub_nonneg.mpr ht) le_rfl,
    sub_sub_cancel]

lemma overlay_right (q : B.Overlay) (f : S.W → S.W)
    (hf : ∀ x y, f (T.zip x y) = T.zip x (q.e.img y))
    {M} (hM : 0 ≤ M) {t} (ht : t ≤ H) :
    T.overlay A B f M t = S.atPrice (T.zip (A.base H) (q.clip M H)) t := by
  rw [← T.overlay_swap]
  exact T.swap.overlay_left _ _ hs.swap h.symm _ _ (fun _ _ => hf ..) hM ht

omit hs

lemma glued (st : T.Stitch) (p : A.Overlay) (q : B.Overlay) (f g : S.W → S.W)
    (hf : ∀ x y, f (T.zip x y) = T.zip (p.e.img x) y)
    (hg : ∀ x y, g (T.zip x y) = T.zip x (q.e.img y))
    {M} (hM : 0 ≤ M) :
    Glued (Set.Ioo (c+d+M) H) M (L.density A.mask.d * R.density B.mask.d)
      (fun t s => gap (T.overlay A B f M t) (T.joint A B s))
      (fun t s => gap (T.overlay A B g M t) (T.joint A B s))
      (fun t s => gap (T.overlay A B f M t) (T.overlay A B g M s)) := by
  obtain ⟨μ,ν,u,v,j⟩ := st.calls (p.offer hM) (q.offer hM)
  refine ⟨μ,ν,⟨u.prob,u.ae,fun t ht s hs => ?_⟩,⟨v.prob,v.ae,fun t ht s hs => ?_⟩,fun t ht s hs => ?_⟩
  · rw [T.overlay_left A B st.sharp h p f hf hM ht.2.le,T.joint_eq A B st.sharp h hs.2.le]
    exact u.call t ht s hs
  · rw [T.overlay_right A B st.sharp h q g hg hM ht.2.le,T.joint_eq A B st.sharp h hs.2.le]
    exact v.call t ht s hs
  · dsimp only
    rw [T.overlay_left A B st.sharp h p f hf hM ht.2.le,T.overlay_right A B st.sharp h q g hg hM hs.2.le]
    exact j t ht s hs

end Sewn
end Segment

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
