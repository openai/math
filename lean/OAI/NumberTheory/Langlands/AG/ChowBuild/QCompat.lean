module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.QOps
public import OAI.NumberTheory.Langlands.AG.Op.Post

/-!
# Ordinary operations: basic compatibilities
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}

open WK

lemma pull_enlarge (f : X ⟶ Y) {s s' : Set Y.Pt} {t t' : Set X.Pt}
    (h : ptMap f ⁻¹' s ⊆ t) (h' : ptMap f ⁻¹' s' ⊆ t')
    (hs : s ⊆ s') (ht : t ⊆ t') (x : WK s) :
    pull f h' (enlarge hs x) = enlarge ht (pull f h x) := by
  induction x using WK.inductionOn <;> simp [*]

variable [QP X] [QP Y] [QP Z] {i : Y ⟶ X} {j : Z ⟶ X} {s t : Set X.Pt}

lemma Holds.fwd_capDev [GPushAPI k] [CapAPI k] (hi : Holds i s) (hj : Holds j t)
    {f : Y ⟶ Z} (hf : Proper f) (e : f ≫ j = i) (h : s ⊆ t)
    (x : WK s) (z : G.all X) :
    fwd f (capDev i s x z) = capDev j t (enlarge h x) z := by
  apply hj.bijective.1
  rw [hj.push_capDev,fwd, ← G.push_comp hf hj.proper (Set.mapsTo_univ ..) hj.maps,
    e, ← G.incl_push hi.proper hi.maps h, hi.push_capDev,
    cap_enlarge h .rfl h _ Set.inter_subset_left, G.incl_id]

variable [ChowField k] [ChowBM k] [BMLibrary k] [Biv (Space k)] [Refinement k]

lemma id_ext_rr {α β : Op (𝟙 X)}
    (h : ∀ (T : Space k) [QP T] (u : T ⟶ X) z,
      α.act (.id_vert u) (G.rr T z) = β.act (.id_vert u) (G.rr T z)) :
    α = β := by
  apply ext_rr
  intro T _ _ _ u _ _ sq z
  obtain ⟨_,e,f⟩ := sq.exists_lift u (𝟙 T) (.trans (Category.comp_id _) (Category.id_comp _).symm)
  rw [α.act_transport (.id_vert u) sq e f,β.act_transport (.id_vert u) sq e f,h]

variable [QOps k]

lemma Holds.qCharge_base (hi : Holds i s) [QP T] [QP U]
    {u : T ⟶ X} {v : U ⟶ Y} {j : U ⟶ T} (sq : IsPullback v j i u)
    {t} (e : ptMap u ⁻¹' s = t) (x : WK s) :
    (qCharge i s x).base sq = qCharge j t (pull u e.subset x) := by
  subst t
  apply ext_rr
  intro T' _ _ _ u' _ _ q z
  have e : ptMap (u' ≫ u) ⁻¹' s = ptMap u' ⁻¹' ptMap u ⁻¹' s := by
    ext; simp only [Set.mem_preimage,ptMap_comp]
  rw [Op.base_act,hi.qCharge_act _ _ e,(hi.base sq).qCharge_act _ _ rfl,pull_pull]

def Holds.qChargeₗ (hi : Holds i s) : WK s →ₗ[ℚ] Op i where
  toFun := qCharge i s
  map_add' _ _ := by
    apply ext_rr
    intro _ _ _ _ _ _ _ q z
    simp only [Op.add_act,LinearMap.add_apply,hi.qCharge_act _ q rfl,map_add]
  map_smul' _ _ := by
    apply ext_rr
    intro _ _ _ _ _ _ _ q z
    simp only [Op.smul_act,LinearMap.smul_apply,hi.qCharge_act _ q rfl,map_smul,RingHom.id_apply]

section
variable [GPushAPI k] [CapAPI k]

lemma qCharge_one :
    qCharge (𝟙 X) Set.univ 1 = Op.unit X := by
  apply id_ext_rr
  intro T _ u z
  rw [(Holds.id X).qCharge_act _ _ (Set.preimage_univ),pull_one,Op.unit_act]
  congr 1
  apply (Holds.id T).bijective.1
  rw [(Holds.id T).push_capDev,cap_unit,G.push_id .rfl,G.incl_id]

lemma Holds.qCharge_post (hi : Holds i s) (hj : Holds j t)
    {f : Y ⟶ Z} (hf : Proper f) (e : f ≫ j = i) (h : s ⊆ t)
    (x : WK s) :
    (qCharge i s x).post f e = qCharge j t (enlarge h x) := by
  subst i
  apply ext_rr
  intro T U _ _ u v a sq z
  obtain ⟨V,_,_,p⟩ := obtain_pb f v
  have := Refinement.pullback p
  rw [Op.post_act _ hf.bproper (BMLaws.rep_good _) sq p rfl (p.paste_vert sq),
    hi.qCharge_act _ _ rfl,hj.qCharge_act _ _ rfl, ← rr_fwd (hf.base p),
    (hi.base (p.paste_vert sq)).fwd_capDev (hj.base sq) (hf.base p) rfl
      (Set.preimage_mono h), pull_enlarge _ .rfl _ _ (Set.preimage_mono h)]

lemma Holds.qCharge_mul [CapProjectionAPI k] (hi : Holds i s) {g : Z ⟶ Y}
    (hg : Holds g (ptMap i ⁻¹' t)) (e : g ≫ i = j)
    (x : WK s) (y : WK t) :
    qCharge j (s ∩ t) (mul .rfl x y) =
      (qCharge i s x).thenAs (qCharge g _ (pull i .rfl y)) e := by
  subst j
  apply ext_rr
  intro T U _ _ u _ _ r z
  obtain ⟨V,v,a,sq⟩ := obtain_pb i u
  have := Refinement.pullback sq
  obtain ⟨_,p,e⟩ := split_pb r sq
  have h : ptMap a ⁻¹' ptMap u ⁻¹' t = ptMap v ⁻¹' ptMap i ⁻¹' t := by
    ext; simp only [Set.mem_preimage, ← ptMap_comp, sq.w]
  have hy : pull v .rfl (pull i .rfl y) = pull a h.subset (pull u .rfl y) := by
    rw [pull_pull,pull_pull]
    congr 2
    exact sq.w
  rw [Op.thenAs_act _ _ (BMLaws.rep_good _) (BMLaws.rep_good _) sq p e r,
    (hi.comp hg).qCharge_act _ _ (Set.preimage_inter ..), hi.qCharge_act _ _ rfl,
    hg.qCharge_act _ _ rfl, hy, (hi.base sq).capDev_mul (hg.base p) h e rfl,
    pull_mul _ .rfl .rfl _ .rfl]

end
section

variable [GBasic k]

omit [GBasic k] in
lemma qFlat_id (hf : Flat (𝟙 X)) (hd : FibersPureDim (𝟙 X) 0) :
    qFlat (𝟙 X) 0 = Op.unit X := by
  apply id_ext_rr
  intro T _ u z
  rw [qFlat_act hf hd,Op.unit_act,G.pull_id .rfl,Nat.cast_zero,neg_zero]
  rw [DegMap.part_self _ (G.split T) (G.split T),G.incl_id]
  intro _ _ hx
  rwa [G.incl_id,sub_zero]

lemma qFlat_comp [SoberAPI k] {d d' : ℕ} {g : Z ⟶ Y}
    (hf : Flat i) (hd : FibersPureDim i d) (hg : Flat g) (hd' : FibersPureDim g d')
    (e : g ≫ i = j) (hj : FibersPureDim j (d'+d)) :
    (qFlat i d).thenAs (qFlat g d') e = qFlat j (d'+d) := by
  subst j
  apply ext_rr
  intro T U _ _ u _ _ r z
  obtain ⟨V,_,a,sq⟩ := obtain_pb i u
  have := Refinement.pullback sq
  obtain ⟨b,p,e⟩ := split_pb r sq
  rw [Op.thenAs_act _ _ (BMLaws.rep_good _) (BMLaws.rep_good _) sq p e r,
    qFlat_act hf hd,qFlat_act hg hd',qFlat_act (hg.comp hf) hj,← LinearMap.comp_apply
      (gradePart _ _ _ _) (gradePart _ _ _ _),
    (G.filt_pull (hg.base p) (hd'.base p)).leading_comp (G.filt_pull (hf.base sq) (hd.base sq))
      (G.split T) (G.split V) (G.split U),Nat.cast_add, neg_add_rev]
  have h : G.pull (b ≫ a) Set.univ Set.univ =
      (G.pull b _ Set.univ).comp (G.pull a _ _) :=
    LinearMap.ext (fun z => (pull_all_comp (hg.base p) (hf.base sq) z))
  rw [← e,h]

end
end ChowBuild
end OAI.NumberTheory.Langlands.AG
