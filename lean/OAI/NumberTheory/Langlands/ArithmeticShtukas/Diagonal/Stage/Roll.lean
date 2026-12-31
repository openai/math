module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage.Pocket
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage.Rotor
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.NumberTheory.Langlands.TensorPP.Spectate

/-!
# Rightward spectroscopy of tape slots
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

namespace Stage
variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {G H : Stock K S}
    {σ : SpoolData K} {s : Stage σ S} {t : ℝ}
    [Wires.ExtensionKit.{0,0}]
    {P : WireSys K} {B : ChartBook S} {M : PackOn B K}
    {g : Console M P G}
    {X Y Z : K}

variable {L L' : s.D.N} (R : s.D.N)

def chute (s : Stage σ S) (t : ℝ) (R L : s.D.N) (X : K) :=
  (s.D.W.eval t).iso (tAssoc (s.root X) L R)

/-- Add right spectator. -/
def roll (x : Sb (s.slip t L X)) : Sb (s.slip t (L ⊗ₒ R) X) :=
  (s.chute t R L X).hom.push (s.D.R.cyl R x)

variable (x y : Sb (s.slip t L X))

theorem sb_roll :
    (len s.D.C).sb (roll R x) = (len s.D.C).sb x * s.D.W.rank R := by
  rw [roll,Length.sb_push_monic _ (IsoA.hom_monic _),s.D.R.sb_cyl]

theorem roll_mono : Monotone (roll R (t := t) (L := L) (X := X)) :=
  fun _ _ h => Mor.push_mono _ (s.D.R.cyl_mono _ h)

theorem roll_cyl (a : Sb (s.D.W.eval t (s.root X))) :
    roll R (s.D.R.cyl L a) = s.D.R.cyl (L ⊗ₒ R) a :=
  s.D.R.cyl_assoc _ _ _

theorem roll_inf : roll R (x ⊓ y) = roll R x ⊓ roll R y := by
  unfold roll
  rw [s.D.R.cyl_inf,(IsoA.hom_monic _).push_inf]

theorem roll_sup : roll R (x ⊔ y) = roll R x ⊔ roll R y := by
  unfold roll
  rw [s.D.R.cyl_sup,Mor.push_sup]

theorem roll_top : roll R (⊤ : Sb (s.slip t L X)) = ⊤ := by
  rw [roll,s.D.R.cyl_top,Mor.push_top]
  exact (IsoA.hom_epic _).range

theorem roll_quiet {a} {x : Sb (s.slip t L X)} (h : s.D.R.SupportsSb a x) :
    s.D.R.SupportsSb a (roll R x) := by
  intro m n he
  rw [roll,s.D.R.moveSb_push,s.D.R.moveSb_push,s.D.R.moveSb_cyl,
    s.D.R.moveSb_cyl,h he]
  change ((s.D.R.storedAt t).move m ((s.D.W.eval t).map _)).push _ =
    ((s.D.R.storedAt t).move n ((s.D.W.eval t).map _)).push _
  rw [Stored.move_passive,Stored.move_passive]

theorem roll_push {f : Mor (s.slip t L X) (s.slip t L' Y)}
    {u : Mor (s.slip t (L ⊗ₒ R) X) (s.slip t (L' ⊗ₒ R) Y)}
    (h : (s.D.R.activeAt t).wr f R ≫ₐ (s.chute t R L' Y).hom =
      (s.chute t R L X).hom ≫ₐ u) :
    roll R (f.push x) = u.push (roll R x) := by
  unfold roll
  rw [s.D.R.cyl_push, ← Mor.seq_push, h,Mor.seq_push]

theorem roll_act (m : s.D.W.Mat L L') :
    roll R ((s.actSlot t X m).push x) =
      (s.actSlot t X (s.D.R.active.wr m R)).push (roll R x) := by
  apply roll_push
  unfold actSlot
  rw [s.D.R.coeff_wl,s.D.R.coeff_wl,s.D.R.coeff_wr]
  exact (s.D.R.activeAt t).w_assoc _ _ _

theorem roll_place (m : s.D.W.Mat L L') :
    roll R (s.actSlot t X m).range =
      (s.actSlot t X (s.D.R.active.wr m R)).range := by
  rw [← Mor.push_top,roll_act,roll_top,Mor.push_top]

theorem roll_proj (f : Mor L L') :
    roll R ((s.projectSlot t X f).push x) =
      (s.projectSlot t X (f ▷ₐ R)).push (roll R x) := by
  rw [← actSlot_wire,roll_act,Active.wr_passive,actSlot_wire]

omit [Wires.ExtensionKit] in
private theorem natural (f : Mor X Y) :
    (s.D.R.activeAt t).wr ((s.reel t L).map f) R ≫ₐ (s.chute t R L Y).hom =
      (s.chute t R L X).hom ≫ₐ (s.reel t (L ⊗ₒ R)).map f := by
  change (s.D.R.activeAt t).wr ((s.D.W.eval t).map (s.root.map f ▷ₐ L)) R ≫ₐ
    (s.D.W.eval t).map _ = (s.D.W.eval t).map _ ≫ₐ
      (s.D.W.eval t).map (s.root.map f ▷ₐ (L ⊗ₒ R))
  rw [Active.wr_passive, ← AF.map_seq, ← AF.map_seq,tAssoc_nat]
  simp

theorem roll_map (f : Mor X Y) :
    roll R (((s.reel t L).map f).push x) =
      ((s.reel t (L ⊗ₒ R)).map f).push (roll R x) :=
  roll_push _ _ (natural ..)

theorem roll_pre (f : Mor Y X) :
    roll R (((s.reel t L).map f).pull x) =
      ((s.reel t (L ⊗ₒ R)).map f).pull (roll R x) := by
  apply (s.chute t R L Y).hom_epic.pull_injective
  unfold roll
  rw [(IsoA.hom_monic _).pull_push,s.D.R.cyl_pull, ← Mor.seq_pull,
    ← natural,Mor.seq_pull,(IsoA.hom_monic _).pull_push]

def rollPP (t : ℝ) (L : s.D.N) :
    (s.reel t L).pp.Hom (s.reel t (L ⊗ₒ R)).pp where
  app := roll R
  app_top := roll_top _
  app_bot := by intro X; change roll R (⊥ : Sb (s.slip t L X)) = ⊥; simp [roll]
  app_inf := roll_inf _
  app_sup := roll_sup _
  app_map f x := roll_map _ x f
  app_pre f x := roll_pre _ x f

theorem roll_left (Z : K) {y : Sb (s.slip t L (Z ⊗ₒ X))}
    (h : ((s.D.W.eval t).map (tAssoc (s.root Z) (s.root X) L).hom).push y =
      (s.D.R.tpp t).lcyl (s.root Z) x) :
    ((s.D.W.eval t).map (tAssoc (s.root Z) (s.root X) (L ⊗ₒ R)).hom).push (roll R y) =
      (s.D.R.tpp t).lcyl (s.root Z) (roll R x) := by
  have rhs := (s.D.R.tpp t).lcyl_map (s.root Z)
    (tAssoc (s.root X) L R).hom ((s.D.R.tpp t).cyl R x)
  rw [TensorPP.lcyl_cyl_eq,TensorPP.cyl12, ← h] at rhs
  refine Eq.trans ?_ rhs.symm
  let f := s.D.W.eval t
  let U := s.root Z
  let V := s.root X
  change (f.map (tAssoc U V _).hom).push
      ((f.map (tAssoc (U ⊗ₒ V) L R).hom).push (s.D.R.cyl R y)) =
    (f.map (U ◁ₐ (tAssoc V L R).hom)).push
      ((f.map (tAssoc U (V ⊗ₒ L) R).hom).push
        (s.D.R.cyl R (((s.D.W.eval t).map (tAssoc U V L).hom).push y)))
  rw [s.D.R.cyl_push, Active.wr_passive, ← Mor.seq_push, ← Mor.seq_push, ← Mor.seq_push]
  change (f.map _ ≫ₐ f.map _).push _ = (f.map _ ≫ₐ f.map _ ≫ₐ f.map _).push _
  rw [← f.map_seq, ← f.map_seq, ← f.map_seq,tPentagon]

theorem roll_column (u : s.SunRay L X X) :
    roll R (s.D.W.coeff u t).range =
    (s.D.W.coeff
      (s.D.W.wire.map (tAssoc (s.root X) L R).inv ≫ₐ
       s.D.R.active.wr u R ≫ₐ s.D.W.wire.map (tAssoc (s.root X) L R).hom)
        t).range := by
  rw [roll,s.D.R.cyl_range,Wires.coeff_seq,Wires.coeff_seq,
    Wires.coeff_wire,Wires.coeff_wire,s.D.R.coeff_wr]
  have e : ((s.D.W.eval t).map (tAssoc (s.root X) L R).inv).Epic :=
    (s.chute t R L X).inv_epic
  rw [e.range_seq,Mor.range_seq]; rfl

end Stage

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
