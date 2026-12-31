module

public import OAI.NumberTheory.Langlands.AG.FrameMass
public import OAI.NumberTheory.Langlands.AG.BivTuple
import OAI.NumberTheory.Langlands.AG.Op.FamilyPost

/-! # Combining mass computations -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.HasFrameMass
open Space

variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]

section

variable {A A' C C' D : Space k} {f : A ⟶ C} {f' : A' ⟶ C'} {φ : Op f}
    {g : D ⟶ A} {g' : D ⟶ A'} {β : Op D.toPt} {m : ℚ}

lemma transport (hc : BProper C.toPt) (hf : BRep f) (hg' : BProper g')
    {a : A' ⟶ A} {b : C' ⟶ C} (s : IsPullback a f' f b)
    (hb : BProper b) (e : g' ≫ a = g)
    (h : HasFrameMass (φ.base s) g' β m) :
    HasFrameMass φ g β m := by
  subst g
  obtain ⟨α,w,p⟩ := h
  refine ⟨α.post b rfl, ?_, ?_⟩
  · erw [Op.post_thenAs _ _ hb hc.rep hf s (d := toPt _) _ _ rfl rfl,w]
    exact Op.post_post _ hg' (hb.base s.flip) (hf.comp hc.rep) ..
  · exact (Op.post_post _ hb hc (.id _) _ _ (Category.comp_id _)).trans p

end

variable {ι : Type} [Fintype ι] {A C D : ι → Space k}
    {f : ∀ i, A i ⟶ C i} {φ : ∀ i, Op (f i)}
    {g : ∀ i, D i ⟶ A i} {β : ∀ i, Op (D i).toPt} {m : ι → ℚ}

lemma family (hc : ∀ i, BProper (C i).toPt) (hf : ∀ i, BRep (f i))
    (hg : ∀ i, BProper (g i)) (h : ∀ i, HasFrameMass (φ i) (g i) (β i) (m i))
    {Y : Space k} {y : Y ⟶ pi D}
    (s : IsPullback y (toPt _) (pi.map fun _ => toPt _) piCenter) :
    HasFrameMass (Op.family φ) (y ≫ pi.map g) ((Op.family β).base s) (∏ i, m i) := by
  choose α w p using h
  have a (i) : BRep (A i).toPt := (hf i).comp (hc i).rep
  refine ⟨(Op.family α).base (center_pb C), ?_, ?_⟩
  · have d : IsPullback y (y ≫ pi.map g) (pi.map g) (𝟙 _) :=
      .of_bot s rfl (center_pb A)
    erw [← Op.post_base (Op.family β) (BProper.pi_map hg) (BRep.pi_map a) (e := rfl) (center_pb A) d]
    have u := Op.thenAs_base (Op.family α) (Op.family φ)
      (e := show _ = pi.map (fun i => toPt (A i)) from rfl)
      (BProper.pi_map hc).rep (BRep.pi_map hf) (center_pb C)
      (.id_horiz _) (r := toPt _) rfl (center_pb A)
    rw [Op.base_id] at u
    erw [← u, ← Op.family_thenAs (q := fun i => toPt (A i)) α φ (fun i => (hc i).rep) hf
      (fun _ => rfl), funext w, Op.family_post _ hg a]
  · have i := IsPullback.id_vert (piCenter (ι := ι) (k := k))
    have e : (pi.map fun i => toPt (C i)) ≫ (pi.map fun _ => 𝟙 _) =
        pi.map (fun _ => toPt _) := rfl
    refine (Op.post_base (Op.family α) (e := e) (BProper.pi_map hc)
      (.id _) i (center_pb C) _ (center_pb C)).symm.trans ?_
    have h := Op.family_post α hc (fun _ => .id _) (fun _ => Category.comp_id _)
    rw [funext p,Op.family_smul,Op.family_unit] at h
    erw [← h, ← Op.baseₗ_apply,map_smul]
    exact congrArg (_ • ·) (Op.unit_base _)

