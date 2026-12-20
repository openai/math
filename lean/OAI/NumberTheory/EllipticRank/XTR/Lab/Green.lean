module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Cable
public import OAI.NumberTheory.EllipticRank.XTR.Bad

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

theorem green_iff {L : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L]
    (a a' b b' c : L) :
    Green a a' b b' c ↔ IsCompl a a' ∧ IsCompl b b' ∧
      a' ⊔ (a ⊓ b') ⊔ (a ⊓ b ⊓ c) = ⊤ := by
  rw [sup_assoc]
  constructor
  · rintro ⟨x,y,p,h⟩
    refine ⟨x,y,?_⟩
    rw [inf_eq_left.mpr h,sup_comm (a ⊓ b')]
    exact top_unique (x.symm.sup_eq_top.ge.trans (sup_le_sup_left p _))
  rintro ⟨x,y,e⟩
  have u : a ⊓ b' ⊔ a ⊓ b ⊓ c ≤ a :=
    sup_le inf_le_left (inf_le_left.trans inf_le_left)
  have g : a ≤ a ⊓ b' ⊔ a ⊓ b ⊓ c := by
    calc
      _ = (a ⊓ b' ⊔ a ⊓ b ⊓ c ⊔ a') ⊓ a := by rw [sup_comm,e,top_inf_eq]
      _ ≤ _ := by simpa [x.symm.inf_eq_bot] using sup_inf_le_assoc_of_le a' u
  rw [sup_comm] at g
  refine ⟨x,y,g.trans (sup_le_sup_right inf_le_left _),?_⟩
  refine (inf_le_inf g le_rfl).trans ((sup_inf_le_assoc_of_le _
    (inf_le_left.trans inf_le_right)).trans ?_)
  rw [inf_assoc a b',y.symm.inf_eq_bot,inf_bot_eq,sup_bot_eq]
  exact inf_le_right

def stain (a a' b b' c : E.Cut) :=
  E.stat (fun w => bad (a w) (a' w) (b w) (b' w) (c w))

theorem go_iff (p : G.R) (a a' b b' c : E.Cut) :
    Go p a a' b b' c ↔ stain a a' b b' c ≺ₐ[p] 1 := by
  let z := a' ⊔ (a ⊓ b') ⊔ (a ⊓ b ⊓ c)
  have e : stain a a' b b' c =
      ((a ⊓ a').dim + (1 - (a ⊔ a').dim)) +
      ((b ⊓ b').dim + (1 - (b ⊔ b').dim)) + (1 - z.dim) := by
    unfold stain z; pilot E; intro; rfl
  simp only [Go,green_iff,isCompl_iff,disjoint_iff,codisjoint_iff,
    ← wall_inf,← wall_sup,wall_eq_bot,wall_eq_top]
  have h := z.unit; unfold z at e h
  trop only [e,h,(a ⊔ a').unit,(b ⊔ b').unit]

theorem bad_bounds {V : C.Obj} (a a' b b' c : V.Sub) :
    0 ≤ bad a a' b b' c ∧ bad a a' b b' c ≤ 5 * V.dim := by
  have bd (u : V.Sub) : 0 ≤ u.dim ∧ u.dim ≤ V.dim :=
    ⟨u.dim_nonneg,by simpa using Sub.dim_mono (le_top (a := u))⟩
  unfold bad apart
  trop [bd (a ⊓ a'),bd (a ⊔ a'),bd (b ⊓ b'),bd (b ⊔ b'),bd (a' ⊔ a ⊓ b' ⊔ a ⊓ b ⊓ c)]

end OAI.NumberTheory.RankCircuits.XTR.Lab
