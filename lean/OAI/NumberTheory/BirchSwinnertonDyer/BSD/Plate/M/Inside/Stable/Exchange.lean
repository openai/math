module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable.Right

/-!
# Exchange with sign

Calculate in coordinates with pads on both objects of a tensor.
Choose the coordinate comparison so that right whiskering
corresponds to right whiskering on representatives.
Braid corresponds to braid, with a sign for crossing the pads.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable

open CategoryTheory CategoryTheory.Category MonoidalCategory
open Function

variable {X Y Z W : Obj} {p q r u v : Pad}
variable {U V : Obj} {s : Pad}

def both (a : Fuse r p u) (X Z : Obj) :
    X ⟦ᵖ p⟧ ⊗ Z ⟦ᵖ r⟧ ≅ (X ⊗ Z) ⟦ᵖ u⟧ :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (β_ _ _) Z ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (L r) (α_ _ _ _) ≪≫ gather a _

lemma both_right (a : Fuse r p u) (b : Fuse r q v) (f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) (Z) :
    migrate (both a X Z) (both b Y Z) (f ▷ Z ⟦ᵖ r⟧) = up a b (tail Z f) := by
  rw [migrate_eq]
  simp only [both,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom,
    assoc,up_def,hom_migrate,tail_def, ← whiskerLeft_comp_assoc]
  conv_rhs =>
    rw [whiskerRight_tensor,assoc,assoc,Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
      BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc,
      whisker_assoc, assoc, assoc, Iso.inv_hom_id_assoc]
  rw [whiskerLeft_comp_assoc]

def slide (P X R Z : Obj) : (P ⊗ X) ⊗ R ⊗ Z ⟶ (R ⊗ P) ⊗ X ⊗ Z :=
  (α_ _ _ _).inv ≫ (β_ _ _).hom ▷ Z ≫ (α_ _ _ _).hom ≫ R ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv

@[reassoc]
lemma slide_braid (P X R Z : Obj) :
    (β_ _ _).hom ≫ slide R Z P X =
    slide P X R Z ≫ (R ⊗ P) ◁ (β_ X Z).hom ≫ (β_ R P).hom ▷ (Z ⊗ X) := by
  simp [slide, SymmetricCategory.braiding_swap_eq_inv_braiding Z P]

lemma comp_tw (f : X ⟶ Y) (i) (g : Y ⟶ Z) : f ≫ tw i g = tw i (f ≫ g) := by
  unfold tw; split <;> simp

lemma tw_whisker (i) (f : X ⟶ Y) (Z) : tw i f ▷ Z = tw i (f ▷ Z) := by
  exact map_tw (AddMonoidHom.mk' (· ▷ Z) (by intros; simp)) _ _

lemma both_hom (a : Fuse r p u) (X Z : Obj) :
    (both a X Z).hom = slide (L p) X (L r) Z ≫ (merge a).hom ▷ (X ⊗ Z) := by
  simp only [both,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom,
    gather_hom,slide,assoc]

lemma both_braid (a : Fuse r p u) (X Z : Obj) :
    migrate (both a X Z) (both a.symm Z X) (β_ _ _).hom =
      tw (p.d * r.d) (L u ◁ (β_ X Z).hom) := by
  rw [migrate_eq,comp_tw,both_hom,both_hom,slide_braid_assoc,
    ← comp_whiskerRight,merge_braid a, tw_whisker,comp_tw,comp_tw,exchange,assoc]

def plot (a : Fuse r p u) (b : Fuse s q v) :
    (X ⟦ᵖ p⟧ ⊗ Z ⟦ᵖ r⟧ ⟶ Y ⟦ᵖ q⟧ ⊗ W ⟦ᵖ s⟧) →+ (X ⊗ Z ⟶ˢ Y ⊗ W) :=
  stamp.comp (migrate (both a X Z) (both b Y W))

lemma plot_comp {t n w} (a : Fuse r p u) (b : Fuse s q v) (c : Fuse t n w)
    (f : X ⟦ᵖ p⟧ ⊗ Z ⟦ᵖ r⟧ ⟶ Y ⟦ᵖ q⟧ ⊗ W ⟦ᵖ s⟧)
    (g : Y ⟦ᵖ q⟧ ⊗ W ⟦ᵖ s⟧ ⟶ U ⟦ᵖ n⟧ ⊗ V ⟦ᵖ t⟧) :
    plot a b f ≫ˢ plot b c g = plot a c (f ≫ g) := by
  simp only [plot,AddMonoidHom.comp_apply,stamp_seq,migrate_comp]

lemma plot_right (a : Fuse r p u) (b : Fuse r q v) (f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) (Z) :
    right Z (stamp f) = plot a b (f ▷ Z ⟦ᵖ r⟧) := by
  rw [right_stamp,plot,AddMonoidHom.comp_apply,both_right,stamp_up]

lemma plot_braid (a : Fuse r p u) (X Z : Obj) :
    braid X Z = tw (p.d * r.d) (plot a a.symm (β_ _ _).hom) := by
  rw [plot,AddMonoidHom.comp_apply,both_braid,map_tw,tw_tw,braid,eff_eq _ u]

lemma tw_seq (i) (f : X ⟶ˢ Y) (g : Y ⟶ˢ Z) :
    tw i f ≫ˢ g = tw i (f ≫ˢ g) :=
  map_tw (seqS.flip g) _ _

lemma seq_tw (i) (f : X ⟶ˢ Y) (g : Y ⟶ˢ Z) :
    f ≫ˢ tw i g = tw i (f ≫ˢ g) :=
  map_tw (seqS f) _ _

lemma plot_left (a : Fuse r p u) (b : Fuse s p v) (g : Z ⟦ᵖ r⟧ ⟶ W ⟦ᵖ s⟧) (X) :
    left X (stamp g) = tw ((s.d - r.d)*p.d) (plot a b (X ⟦ᵖ p⟧ ◁ g)) := by
  rw [left_eq, plot_braid a, plot_right a.symm b.symm, plot_braid b.symm,
    seq_tw, seq_tw, tw_seq, plot_comp, plot_comp,
    BraidedCategory.braiding_naturality_left, SymmetricCategory.symmetry_assoc,
    sub_mul, tw_sub_apply,mul_comm p.d]

lemma interchange {d e} {x : X ⟶ˢ Y} {z : Z ⟶ˢ W} (h : Pure d x) (k : Pure e z) :
    left X z ≫ˢ right W x = tw (e.1*d.1) (right Z x ≫ˢ left Y z) := by
  obtain ⟨p,q,f,rfl,rfl⟩ := repr h
  obtain ⟨r,s,g,rfl,rfl⟩ := repr k
  rw [plot_left (fuse_add r p) (fuse_add s p), plot_right (fuse_add s p) (fuse_add s q),
    plot_right (fuse_add r p) (fuse_add r q), plot_left (fuse_add r q) (fuse_add s q),
    tw_seq,seq_tw,plot_comp,plot_comp,exchange,Prod.fst_sub,Prod.fst_sub]
  change tw _ _ = tw ((s.d - r.d)*(q.d - p.d)) _
  rw [mul_sub,tw_sub_apply,← tw_add_apply,add_comm,tw_add_apply,tw_tw]

lemma interchange_carry (x : X ⟶ˢ Y) (g : Z ⟶ᵈ W) :
    right Z x ≫ˢ left Y (carry g) = left X (carry g) ≫ˢ right W x := by
  refine induction x ?_ ?_
  · intro _ _ f
    rw [interchange (pure f) (carry_pure g)]
    simp
  · intro _ _ h k; rw [map_add,add_seq,h,k,map_add,seq_add]

def down (S : QP ℚ) : Dia.of S ⟶ᵈ 𝟙_ Obj := Dia.ofHom (term.from S)

lemma carry_pr (X : Obj) (S : QP ℚ) :
    carry (X.pr₁ S) = left X (carry (down S)) ≫ˢ eff (ρ_ X).hom := by
  have ru : carry (X.pr₁ _) = eff (ρ_ X).hom := carry_eff _
  rw [← carry_left, ← ru]
  refine Eq.trans ?_ (carry_post ((down S).tensorLeft X) (X.pr₁ (QP.trivial ℚ)))
  rw [Dia.Hom.tensorLeft_eq, down, Dia.tensor_pr₁, Dia.Hom.post_id]

lemma pr_natural (x : X ⟶ˢ Y) (S : QP ℚ) :
    right (Dia.of S) x ≫ˢ carry (Y.pr₁ S) = carry (X.pr₁ S) ≫ˢ x := by
  refine (congrArg (seqS (right (Dia.of S) x)) (carry_pr Y S)).trans ?_
  rw [carry_pr, ← seq_assoc, interchange_carry, seq_assoc, rho_natural]
  exact (seq_assoc _ _ _).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable
