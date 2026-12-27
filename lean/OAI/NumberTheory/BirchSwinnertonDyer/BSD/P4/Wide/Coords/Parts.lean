module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Expand

/-!
# The principal parts core and its Laurent slot (integer endpoints)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Coords
open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq
open Category Limits Preadditive

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]


variable {V : Type}

section
variable {X : Wide V C} (c : X.Coords) (P : Pack C)
  (s : Finset V) (a b : Pole V) (k l : s → ℤ)
  (hk : ∀ v : s, -b v = (k v:ℝ)) (hl : ∀ v : s, -a v = (l v:ℝ))

include hk hl

def inParts : core (X.mixParts P s a b) ⟶ X.LA s :=
  σlift (fun v : s =>
    coreMap (P.π _ v) ≫
    coreMap ((X.localData v).tr (hk v).ge (hl v).ge) ≫
    (c.band v).incl (k v) (l v))

def outParts : X.LA s ⟶ core (X.mixParts P s a b) :=
  σdesc (fun v : s =>
    (c.band v).proj (k v) (l v) ≫
    coreMap ((X.localData v).tr (hk v).le (hl v).le) ≫
    coreMap (P.ι (fun v : s => X.part a b v) v))

@[reassoc] lemma inParts_σπ (v : s) :
    c.inParts P s a b k l hk hl ≫ σπ _ v =
      coreMap (P.π _ v) ≫
        coreMap ((X.localData v).tr (hk v).ge (hl v).ge) ≫
        (c.band v).incl (k v) (l v) := lift_σπ ..

@[reassoc] lemma σι_outParts (v : s) :
    σι _ v ≫ c.outParts P s a b k l hk hl =
      (c.band v).proj (k v) (l v) ≫
        coreMap ((X.localData v).tr (hk v).le (hl v).le) ≫
        coreMap (P.ι (fun v : s => X.part a b v) v) := σι_desc ..

@[reassoc] lemma ι_inParts (v : s) :
    coreMap (P.ι (fun v : s => X.part a b v) v) ≫ c.inParts P s a b k l hk hl =
      coreMap ((X.localData v).tr (hk v).ge (hl v).ge) ≫
        (c.band v).incl (k v) (l v) ≫ σι (X.areas s) v := by
  apply σπ_ext
  intro w
  rw [assoc,inParts_σπ,coreMap_comp_assoc]
  by_cases e : v = w
  · subst w; simp
  · simp [e]

@[reassoc] lemma outParts_π (v : s) :
    c.outParts P s a b k l hk hl ≫ coreMap (P.π _ v) =
      σπ _ v ≫ (c.band v).proj (k v) (l v) ≫
        coreMap ((X.localData v).tr (hk v).le (hl v).le) := by
  apply σι_ext
  intro w
  rw [σι_outParts_assoc, coreMap_comp]
  by_cases e : w = v
  · subst w; simp
  · simp [e]

@[reassoc] lemma inParts_outParts :
    c.inParts P s a b k l hk hl ≫ c.outParts P s a b k l hk hl = 𝟙 _ := by
  apply row_ext
  rintro ⟨⟩
  apply P.π_ext
  intro v
  have e : (c.inParts P s a b k l hk hl ≫ c.outParts P s a b k l hk hl) ≫ coreMap (P.π _ v)
      = 𝟙 _ ≫ coreMap (P.π _ v) := by
    rw [assoc,outParts_π,inParts_σπ_assoc,Band.Coords.incl_proj_assoc]
    simp
  simpa only [comp_coreMap_apply] using ent_congr e () ()

@[reassoc] lemma outParts_inParts :
    c.outParts P s a b k l hk hl ≫ c.inParts P s a b k l hk hl =
      (X.LA s).mask (fun x => k x.1 ≤ x.2 ∧ x.2 < l x.1) := by
  apply σι_ext
  intro v
  rw [σι_outParts_assoc, ι_inParts, coreMap_comp_assoc,
      BandData.tr_tr, BandData.tr_refl, coreMap_id, id_comp,
      Band.Coords.proj_incl_assoc]
  apply ιCore_ext
  intro i
  rw [ιCore_σι_assoc (X.areas s) v]
  by_cases e : k v ≤ i ∧ i < l v
  · rw [ιCore_mask_assoc _ _ e, ιCore_σι (X.areas s) v, ιCore_mask]
    exact e
  · rw [ιCore_mask_zero_assoc _ _ e, zero_comp, ιCore_mask_zero]
    exact e

@[reassoc] lemma expandAll_outParts (hb : X.High b) :
    c.expandAll s hb ≫ c.outParts P s a b k l hk hl = coreMap (X.readAll P s a hb) := by
  apply row_ext
  rintro ⟨⟩
  apply P.π_ext
  intro v
  have e : (c.expandAll s hb ≫ c.outParts P s a b k l hk hl) ≫ coreMap (P.π _ v) =
      coreMap (X.readAll P s a hb) ≫ coreMap (P.π _ v) := by
    rw [assoc,outParts_π,expandAll_σπ_assoc,expand_proj_assoc _ _ _ (hk v).ge,
        coreMap_comp,coreMap_comp,X.read_tr,X.readAll_π]
  simpa only [comp_coreMap_apply] using ent_congr e () ()

end

namespace Tame

variable {T : TameSys C} [T.Law] {h : V → ℝ}
  {I : Type} {u : I → ℝ} {X : I → Wide V C} {c : ∀ i, (X i).Coords}
  (hc : Tame T h u c) (P : Pack C) [T.Packs P]
  {s : I → Finset V} {a b : I → Pole V}
  (ms : SmallSet h u s) (ma : SmallPole h u a) (mb : SmallPole h u b)
  {k l : ∀ i, s i → ℤ}
  (hk : ∀ i (v : s i), -b i v = (k i v:ℝ)) (hl : ∀ i (v : s i), -a i v = (l i v:ℝ))

include hc ms ma mb

lemma inParts :
    DSeq.Tame T u (fun i => (c i).inParts P (s i) (a i) (b i) (k i) (l i) (hk i) (hl i)) := by
  have B := (hc.reindex Sigma.fst).band ms.joint
  have K := ((mb.comp Sigma.fst).eval (fun x : Σ i, s i => x.2)).neg
  have L := ((ma.comp Sigma.fst).eval (fun x : Σ i, s i => x.2)).neg
  have K' := K.congr (fun x => hk _ _)
  have L' := L.congr (fun x => hl _ _)
  have M := hc.obj.mixParts P ms ma mb
  apply DSeq.Tame.σlift ms.natCard (.core M)
  have pt := hc.obj.part ms ma mb
  have pt' := B.obj.here.B K' L'
  apply DSeq.Tame.comp
  · exact .coreMap (M.reindex _) pt (TameSys.Packs.π
      (X := fun i v => (X i).part (a i) (b i) (v : s i)) ms.natCard pt)
  apply DSeq.Tame.comp ?_ (B.incl K' L')
  exact .coreMap pt pt' (B.obj.here.tr K L K' L' _ _)

lemma outParts :
    DSeq.Tame T u (fun i => (c i).outParts P (s i) (a i) (b i) (k i) (l i) (hk i) (hl i)) := by
  have B := (hc.reindex Sigma.fst).band ms.joint
  have K := ((mb.comp Sigma.fst).eval (fun x : Σ i, s i => x.2)).neg
  have L := ((ma.comp Sigma.fst).eval (fun x : Σ i, s i => x.2)).neg
  have K' := K.congr (fun x => hk _ _)
  have L' := L.congr (fun x => hl _ _)
  have M := hc.obj.mixParts P ms ma mb
  apply DSeq.Tame.σdesc ms.natCard (.core M)
  have pt := hc.obj.part ms ma mb
  have pt' := B.obj.here.B K' L'
  apply (B.proj K' L').comp
  apply DSeq.Tame.comp
  · exact .coreMap pt' pt (B.obj.here.tr K' L' K L _ _)
  · exact .coreMap pt (M.reindex _) (TameSys.Packs.ι
      (X := fun i v => (X i).part (a i) (b i) (v : s i)) ms.natCard pt)

end Tame
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Coords
