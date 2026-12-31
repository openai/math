module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Shelf.Seed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Shelf.RigProjection

/-!
# Cohomology datum
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

namespace Shelf

open CategoryTheory.Langlands

open Page Shot ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {k : Film i t}
    {d : Anchor} (s : k.Shelf d)

open Fan Lens

variable {w : ℝ} (hw : 0 < w)

def lift (A : H) : Mor (inc H (t.T hw ⊗ₒ A)) (s.pair w (i A)) :=
  bip.lift (s.seed hw false A) (s.seed hw true A)

theorem lift_leg (A b) : s.lift hw A ≫ₐ s.leg w _ b = s.seed hw b A :=
  match b with
  | false => bip.lift_fst ..
  | true => bip.lift_snd ..

theorem lift_monic (A) : (s.lift hw A).Monic :=
  (show (s.lift hw A ≫ₐ s.leg _ _ false).Monic by
    rw [lift_leg]; exact s.seed_monic hw false A).of_seq

theorem lift_d (A) : s.lift hw A ≫ₐ Arrow.d (s.gamma w (i A)) = 0 := by
  change bip.lift _ _ ≫ₐ bip.desc ((s.res w false).app _) (-((s.res w true).app _)) = _
  rw [bip.lift_desc, Mor.seq_neg, seed_res, add_neg_cancel]

theorem lift_pf (A B) :
    ((incT H).mul (t.T hw ⊗ₒ A) B).hom ≫ₐ (inc H).map (tAssoc _ _ _).hom ≫ₐ
      s.lift hw (A ⊗ₒ B) =
    s.lift hw A ▷ₐ inc H B ≫ₐ src.map ((s.pf w).move (i A) B).hom ≫ₐ
      src.map ((s.gamma w).map (i.mul A B).hom) := by
  apply s.leg_ext; intro b
  simp only [Mor.seq_assoc, lift_leg]
  rw [leg_map, raₐ% leg_pf, ← Mor.seq_assoc (_ ▷ₐ _), ← wr_seq, lift_leg]
  exact s.seed_pf hw b A B

@[instance_reducible]
def cohom : Cohom i t := ⟨s.gamma,s.pf,s.gammaRad,s.lift⟩


theorem good_of_exact (he : ∀ ⦃w⦄ (hw : 0 < w) A,
    ExactA (s.lift hw A) (Arrow.d (s.gamma w (i A)))) :
    s.cohom.Good Set.univ where
  exact := s.exact
  rad_refl {p} _ u X := Detects.eq (s.detects u X)
    (s.via_rad p le_rfl X) (s.lens u X).id (fun r => s.rad_id r p u X)
  rad_trans {p _ _ _} _ h h' X := Detects.eq (s.detects _ X)
    ((s.via_rad p h X).seq (s.via_rad p h' X))
    (s.via_rad p (h.trans h') X) (fun r => s.rad_trans r p h h' X)
  rad_comm {p q _ _ _ _} _ _ h h' e X := Detects.eq (s.detects _ X)
    ((s.via_rad p h X).seq (s.via_rad q _ X))
    ((s.via_rad q h' X).seq (s.via_rad p _ X))
    (fun r => s.rad_comm r p q h h' e X)
  rad_pf {_ _ _} _ h := s.compatible _ h
  lift_monic {_} := s.lift_monic
  lift_exact := he
  lift_pf {_} := s.lift_pf
  lift_natural {_} hw {_ _} f := by
    dsimp only [cohom]
    apply s.leg_ext; intro b
    rw [Mor.seq_assoc,lift_leg,Mor.seq_assoc,leg_map,← Mor.seq_assoc,lift_leg]
    exact s.seed_natural hw b f
  lift_rad {_ _ _} _ hu h A := by
    dsimp only [cohom]
    apply s.leg_ext; intro b
    rw [Mor.seq_assoc,lift_leg,Mor.seq_assoc,leg_rad _ _ h,← Mor.seq_assoc,lift_leg]
    exact s.seed_rad hu b _ h A
end Shelf
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
