module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Panel

/-!
# Fusing panels

Compatibility calculations for fusing panels along any zip in the
stage matching the grading zip.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting
open OAI.NumberTheory.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}
variable {I J K L : Slots} {A B D : c.S.F}
open Chart

def Fused (g : A ⟶ᵍ c.g.R a) (h : B ⟶ᵍ c.g.R b) (k : D ⟶ᵍ c.g.R d)
    (p : a*b=d) (z : A ▣ B ⟶ᵍ D) :=
  g ⊠ᵍ h ≫ᵍ c.g.zip p = z ≫ᵍ k

namespace Fused
open Plate Wire Grading

lemma drop_pr (p : a*b=d) (I : Slots) (i) :
    pr d I i * fwd _ (drop I) =
      fwd _ (drop Uno) * Wire.tensor (c.g.zip p) (pr a I i) (1 : Wire (c.g.R b) Uno Uno) := by
  have e : (1 : Wire (c.g.R b) Uno Uno) = back _ id :=
    (back_equiv (Equiv.refl _)).trans fwd_id |>.symm
  have t (J : Slots) : fwd (c.g.R d) (drop J) = back _ (drop J).symm :=
    (back_equiv (drop J).symm).symm
  rw [e,t I,t Uno,pr,pr,tensor_back,back_comp,back_comp]
  rfl


variable {g : A ⟶ᵍ c.g.R a} {h : B ⟶ᵍ c.g.R b} {k : D ⟶ᵍ c.g.R d}
  {p : a*b=d} {z : A ▣ B ⟶ᵍ D} {z' : B ▣ A ⟶ᵍ D}
  (m : Fused g h k p z)

include m

lemma coord (ω x y) :
    c.S.F.eval k ω (c.S.F.eval z ω (c.S.F.pack (x,y))) =
      c.S.F.eval (c.g.zip p) ω (c.S.F.pack (c.S.F.eval g ω x,c.S.F.eval h ω y)) := by
  unfold Fused at m
  simpa using congrArg (fun w => c.S.F.eval w ω (c.S.F.pack (x,y))) m.symm

lemma carried_par (u : A ⟶ᵍ A) (v : B ⟶ᵍ B) :
    carried k (z⁻¹ᵍ ≫ᵍ u ⊠ᵍ v ≫ᵍ z) =
      parallel (c.g.zip p) (carried g u) (carried h v) := by
  apply c.S.F.faithful
  intro ω
  rw [(c.S.F.eval k ω).surjective.forall,(c.S.F.eval z ω).surjective.forall,Frame.forall_pack]
  intro x y
  simp [carried]
  rw [m.coord,m.coord]
  simp [parallel]

lemma carried_swap (m' : Fused h g k (rev p) z') :
    carried k (z⁻¹ᵍ ≫ᵍ c.S.F.swap _ _ ≫ᵍ z') = c.g.twist p := by
  apply c.S.F.faithful
  intro ω
  rw [(c.S.F.eval k ω).surjective.forall,(c.S.F.eval z ω).surjective.forall,Frame.forall_pack]
  intro x y
  simp [carried]
  rw [m'.coord,m.coord]
  simp [Grading.twist]

lemma loop_par (u : A ⟶ᵍ A) (v : B ⟶ᵍ B) :
    loop k (z⁻¹ᵍ ≫ᵍ u ⊠ᵍ v ≫ᵍ z) * fwd _ (drop Uno) =
      fwd _ (drop Uno) * Wire.tensor (c.g.zip p) (loop g u) (loop h v) := by
  simp [loop,fwd,tensor_line,line_comp,m.carried_par]

lemma loop_swap (m' : Fused h g k (rev p) z') :
    loop k (z⁻¹ᵍ ≫ᵍ c.S.F.swap _ _ ≫ᵍ z') * fwd _ (drop Uno) =
      fwd _ (drop Uno) * line (Equiv.prodComm Uno Uno) (fun _ => c.g.twist p) := by
  simp [loop,fwd,line_comp,m.carried_swap m']

lemma row_right (x : c.S.X A) :
    (single k).row (z ▷ᵍ (x ⊗ᵍ 0)) =
      Row.side (c.g.zip p) ((single g).row x) 0 := by
  have t := c.S.X.act_par g h x 0
  rw [show h ▷ᵍ (0 : c.S.X B) = 0 by simp] at t
  have e : k ▷ᵍ (z ▷ᵍ (x ⊗ᵍ 0)) =
      c.g.zip p ▷ᵍ ((g ▷ᵍ x) ⊗ᵍ 0) := by
    rw [← t,← Web.act_seq,← Web.act_seq,m]
  simp only [single,e,Row.side,Row.sideGate,Web.act_seq]
  rw [Blocks.stack_ten,← Row.stack_constant_ctrl]

lemma row_right_wide (I : Slots) (x : Row c.S.X A I) :
    (wide k I).row (Row.side z x 0) =
      Row.side (c.g.zip p) ((wide g I).row x) 0 := by
  have t := c.S.X.act_par (c.S.F.id (c.S.F.copy I) ⊠ᵍ g) h x 0
  rw [show h ▷ᵍ (0 : c.S.X B) = 0 by simp] at t
  simp only [wide,Row.side]
  rw [← t,← Web.act_seq,← Web.act_seq]
  congr 1
  exact c.S.F.faithful (by simp [Frame.forall_pack,forall_write,m.coord])

end Fused

namespace Plate

open Wire
variable [Cell.ExactTheory]

lemma map_of_part (e : I ≃ J) {x : Core a I} {y : Core a J}
    (p : Chip.Part e.symm y x) : y = Chip.map (fwd _ e) x := by
  have z := Tile.Part.trans p (part_fwd e x)
  simp only [Equiv.apply_symm_apply] at z
  exact Chip.test_eq fun j =>
    ⟨_,_,id,y,⟨j,rfl⟩,Tile.part_refl _,z⟩

lemma right_drop (P : Plate A a I) (Q : Plate D d I)
    {x y} (hx : IsInd x) (hy : IsInd y)
    (p : a*b=d) (e : Q.row y = Row.side (c.g.zip p) (P.row x) 0) :
    Q.chip hy = Chip.map (fwd _ (drop I)) (Chip.right (c.g.zip p) Uno (P.chip hx)) := by
  apply map_of_part (I := I.prod Uno) (J := I)
  intro _
  rw [Chip.tile_right, Tile.row_tensor,tile_row,tile_row,Tile.row_zero]
  change Row.Piece (I := I) (J := I.prod Uno) _ _
    (Row.tensor (I := I) (J := Uno) (c.g.zip p) (P.row x) 0)
  rw [Row.tensor_zero_right,← e]
  exact Row.piece_lay (K := Uno) (I := I) (J := I.prod Uno)
    (Equiv.prodComm ..) (fun _ => Q.row y) (fun _ => (Q.ind hy).cap.capped) ()

lemma cut_drop (P : Plate A a I) (Q : Plate D d I)
    {x y} (hx : IsInd x) (hy : IsInd y)
    (p : a*b=d) (e : Q.row y = Row.side (c.g.zip p) (P.row x) 0)
    (C : Chart X a I) (C' : Chart Y b Uno) (F : Chart Z d I)
    {f} (s : (C.prod C' p).Shows F (fwd _ (drop I)) f) :
    Q.cut F y = Ledger.map f (Ledger.right (P.cut C x) Y) :=
  (Q.contains F hy).same (((P.contains C hx).right C' p).map s)
    (right_drop P Q hx hy p e)

end Plate

namespace Loom

open Plate Wire Grading

lemma token_mul (p : a*b=d) : token a * token b = token d :=
  Shape.blank_mul (Shape.dot_mul p)

lemma shows_token_mul (p : a*b=d) :
    ((spot a).prod (spot b) p).Shows (spot d) (fwd _ (drop Uno))
      (c.studio.transport (token_mul p)) := by
  rw [transport]
  exact shows_cast _ _ (Shape.dot_mul p) (drop Uno) (fun _ => (Shape.spot_eq _).symm)


variable {g : A ⟶ᵍ c.g.R a} {h : B ⟶ᵍ c.g.R b} {k : D ⟶ᵍ c.g.R d}
  {p : a*b=d} {z : A ▣ B ⟶ᵍ D} {z' : B ▣ A ⟶ᵍ D}
  (m : Fused g h k p z)

include m

lemma endo_par (u : A ⟶ᵍ A) (v : B ⟶ᵍ B) :
    c.studio.comp (endo k (z⁻¹ᵍ ≫ᵍ u ⊠ᵍ v ≫ᵍ z))
        (c.studio.transport (token_mul p)) =
      c.studio.comp (c.studio.transport (token_mul p))
        (c.studio.tensor (endo g u) (endo h v)) :=
  ((shows_endo k _).comp (shows_token_mul p)).same
    ((shows_token_mul p).comp ((shows_endo g u).tensor p (shows_endo h v)))
    (m.loop_par u v)

lemma endo_swap (m' : Fused h g k (rev p) z') :
    c.studio.comp (endo k (z⁻¹ᵍ ≫ᵍ c.S.F.swap _ _ ≫ᵍ z'))
        (c.studio.transport (token_mul p)) =
      c.studio.comp (c.studio.transport (token_mul (rev p)))
        (c.studio.braid (token a) (token b)) :=
  ((shows_endo k _).comp (shows_token_mul p)).same
    ((shows_token_mul (rev p)).comp (shows_braid (spot a) (spot b) p))
    (m.loop_swap m')

variable [RecognitionAPI.{1}] [CutAPI.{1}] [Cell.ExactTheory] [Stage.GridTheory]

lemma panel_right {x} (hx : IsInd x) :
    (panel k).raw.cut (z ▷ᵍ (x ⊗ᵍ 0)) =
      c.carpet.map (c.studio.transport (token_mul p))
        (c.carpet.right ((panel g).raw.cut x) (token b)) :=
  cut_drop (single g) (single k) hx
    ((ind_invariant _).act z (Screen.ind_l hx))
    p (m.row_right x) (spot a) (spot b) (spot d) (shows_token_mul p)

lemma slots_right (I : Slots) :
    ∃ f : c.studio.Hom (((panel g).col I).C * token b) ((panel k).col I).C,
      (∀ i, c.studio.comp (((panel k).col I).pr i) f =
        c.studio.comp (c.studio.transport (token_mul p))
          (c.studio.tensor (((panel g).col I).pr i) (c.studio.id (token b)))) ∧
      ∀ x : Row c.S.X A I, IsInd x →
        ((panel k).slots I).cut (Row.side z x 0) =
          c.carpet.map f (c.carpet.right (((panel g).slots I).cut x) (token b)) := by
  have s := ((spread a I).prod (spot b) p).shows (spread d I) (fwd _ (drop I))
  exact ⟨_,
    fun i => ((shows_pr d I i).comp s).same
      ((shows_token_mul p).comp ((shows_pr a I i).tensor p (spot b).shows_unit))
      (Fused.drop_pr p I i),
    fun x hx => cut_drop (wide g I) (wide k I) hx
      ((ind_invariant _).act (Row.sideGate z I) (Screen.ind_l hx))
      p (m.row_right_wide I x) (spread a I) (spot b) (spread d I) s⟩

end Loom

/-! ## Conclusion -/

lemma Grading.Powers.fuses (p : c.g.Powers A) (n m k : ℕ) (e : n+m=k) :
    Fused (p.gate n) (p.gate m) (p.gate k) (p.mul n m k e) (powGlue A n m k e) :=
  p.glue n m k e

namespace Loom

variable [RecognitionAPI.{1}] [CutAPI.{1}] [Cell.ExactTheory] [Stage.GridTheory]

def series (p : c.g.Powers A) : Series c.S c.drawing A where
  B n := token (p.a n)
  panel n := panel (p.gate n)
  one := congrArg token p.one
  mul n m k e := token_mul (p.mul n m k e)
  rk := (Ledger.rk_dot _).trans (p.weight 1)
  act_par n m k e := endo_par (p.fuses n m k e)
  act_swap n m k e := endo_swap (p.fuses n m k e)
    (p.fuses m n k ((Nat.add_comm ..).trans e))
  raw_right n m k e := panel_right (p.fuses n m k e)
  cut_right I n m k e := slots_right (p.fuses n m k e) I

theorem pattern (c : Loom) : Pattern c.S c.drawing where
  panel A := by
    obtain ⟨a,h,⟨g⟩⟩ := c.g.letter A
    exact ⟨token a,(Ledger.rk_dot a).trans h,⟨panel g⟩⟩
  series A := (c.g.powers A).map series

end Loom
end OAI.NumberTheory.BSD.RADCOM.C03.Casting
