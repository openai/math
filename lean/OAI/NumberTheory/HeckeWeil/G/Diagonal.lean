module
public import OAI.NumberTheory.HeckeWeil.G.UEmbed
public import OAI.NumberTheory.HeckeWeil.G.UCopies
public import OAI.NumberTheory.HeckeWeil.G.Spectator

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Restriction from an ultra-frame to the diagonal -/

namespace Ultra
open Web

variable {ι : Type 1} {U : Ultrafilter ι} {F G : Frame}

abbrev constReg (U : Ultrafilter ι) (A : F) : frame U (fun _ => F) := fun _ => A

def constGate (U : Ultrafilter ι) {A B : F} (g : A ⟶ᵍ B) :
    constReg U A ⟶ᵍ constReg U B := total U fun _ => g

lemma constGate_seq {A B C : F} (g : A ⟶ᵍ B) (h : B ⟶ᵍ C) :
    constGate U (g ≫ᵍ h) = constGate U g ≫ᵍ constGate U h :=
  (seq_total _ _).symm

lemma constGate_par {A B C D : F} (g : A ⟶ᵍ B) (h : C ⟶ᵍ D) :
    constGate U (g ⊠ᵍ h) = constGate U g ⊠ᵍ constGate U h :=
  (par_total _ _).symm

variable (W : Web (frame U fun _ => F))

/-- Pullback along the diagonal, made definitionally strict for tensor. -/
@[implicit_reducible] def back (W : Web (frame U fun _ => F)) : Web F where
  Pt A := W (constReg U A)
  act g := W.act (constGate U g)
  ten := W.ten
  act_id := W.act_id
  act_seq := by intros; rw [constGate_seq, act_seq]
  act_par := by intros; rw [constGate_par]; exact W.act_par ..
  act_swap := W.act_swap
  act_assoc := W.act_assoc
  act_unitor := W.act_unitor
  act_zero g := W.act_zero (constGate U g)
  dist_act g := W.dist_act (constGate U g)
  ten_zero A B := W.ten_zero (constReg U A) (constReg U B)
  dist_ten_r := W.dist_ten_r

lemma back_act {A B : F} (g : A ⟶ᵍ B) (x : back W A) :
    g ▷ᵍ x = W.act (constGate U g) x := rfl

lemma constGate_ctrl [Copies F] (I : Slots) {A B : F} (g : I → (A ⟶ᵍ B)) :
    constGate U (F.ctrl I g) = (frame U fun _ => F).ctrl I (fun i => constGate U (g i)) :=
  (ctrl_total I (fun i _ => g i)).symm

instance [Curved W] : Curved (back W) where
  ambient A := Curved.ambient (W := W) (constReg U A)

instance [CompleteCat W] : CompleteCat (back W) where
  comparison A := CompleteCat.comparison (W := W) (constReg U A)
  complete A := CompleteCat.complete (W := W) (constReg U A)

section
variable [Lat W]

instance : Lat (back W) where
  kit A := LatKit.of (W (constReg U A))
  rate_one A := Lat.rate_one (W := W) (constReg U A)
  act_inf g := Lat.act_inf (W := W) (constGate U g)
  act_shift g := Lat.act_shift (W := W) (constGate U g)
  inf_ten := Lat.inf_ten (W := W)
  sup_ten := Lat.sup_ten (W := W)
  shift_ten := Lat.shift_ten (W := W)

instance [Conic W] : Conic (back W) where
  cone A := ConeKit.of (W (constReg U A))

instance [AllTight W] : AllTight (back W) where
  tight := AllTight.tight (W := W)

instance [TrivialCenter W] : TrivialCenter (back W) where
  center := TrivialCenter.center (W := W)

instance [Copies F] [Blocks W] : Blocks (back W) where
  stack I _ := stack I (W := W)
  mix I _ := mix I (W := W)
  stack_inf I A := Blocks.stack_inf (W := W) I (A := constReg U A)
  stack_sup I A := Blocks.stack_sup (W := W) I (A := constReg U A)
  stack_shift I A := Blocks.stack_shift (W := W) I (A := constReg U A)
  dist_stack I A := Blocks.dist_stack (W := W) I (A := constReg U A)
  stack_const I A := Blocks.stack_const (W := W) I (A := constReg U A)
  stack_ten I A B := Blocks.stack_ten (W := W) I (A := constReg U A) (B := constReg U B)
  ctrl_stack I _ _ g x := by
    rw [back_act, constGate_ctrl]
    exact Blocks.ctrl_stack (W := W) I (fun i => constGate U (g i)) x
  perm_stack I J A e x := by
    rw [back_act, constGate_par]
    exact Blocks.perm_stack (W := W) I J (A := constReg U A) e x
  fuse_stack I J A x := by
    rw [back_act, constGate_seq, constGate_par]
    exact Blocks.fuse_stack (W := W) I J (A := constReg U A) x
  mix_id I A := Blocks.mix_id (W := W) I (A := constReg U A)
  mix_trans I A := Blocks.mix_trans (W := W) I (A := constReg U A)
  mix_inf I A := Blocks.mix_inf (W := W) I (A := constReg U A)
  mix_shift I A := Blocks.mix_shift (W := W) I (A := constReg U A)
  dist_mix I A := Blocks.dist_mix (W := W) I (A := constReg U A)
  mix_act I _ _ g e x := by
    rw [back_act, back_act, constGate_par]
    exact Blocks.mix_act (W := W) I g (constGate U e) x
  mix_ten I A B := Blocks.mix_ten (W := W) I (A := constReg U A) (B := constReg U B)
  mix_const I A := Blocks.mix_const (W := W) I (A := constReg U A)
  mix_only I A := Blocks.mix_only (W := W) I (A := constReg U A)
  shear_elim := Blocks.shear_elim (W := W)

end

lemma swapDefect_back {A B : F} (x : back W (A ▣ B)) :
    swapDefect x = swapDefect (W := W) (A := constReg U A) (B := constReg U B) x := by
  have e : constGate U (F.swapRight A B) =
      (frame U fun _ => F).swapRight (constReg U A) (constReg U B) := by
    rw [Frame.swapRight, Frame.swapRight, constGate_seq, constGate_seq, constGate_par,
      shuffle_total (constReg U A), shuffle_total (constReg U A)]
    rfl
  rw [swapDefect, back_act, e]
  rfl

lemma factor_back (h : Factor W) : Factor (back W) := by
  intro A B x hx
  rw [swapDefect_back]
  exact h x hx

variable {W} {V : Web (frame U fun _ => F)} {Y : Web (frame U fun _ => G)}

abbrev backEmb (e : Emb W V) : Emb (back W) (back V) where
  map := e.map
  zero A := e.zero (constReg U A)
  dist := e.dist
  ten := e.ten
  act g := e.act (constGate U g)

lemma law_backEmb [Lat W] [Lat V] {e : Emb W V} (h : e.Law) : (backEmb e).Law where
  inf := h.inf
  sup := h.sup
  shift := h.shift

abbrev backRec {r : Recode F G} (e : Emb W (Y.pull (recode U fun _ => r))) :
    Emb (back W) ((back Y).pull r) where
  map := e.map
  zero A := e.zero (constReg U A)
  dist := e.dist
  ten := e.ten
  act g := e.act (constGate U g)

variable {P : Type} {ν : P → ℝ} [Copies F]
    {L : P → Web (frame U fun _ => F)}
    [Lat W] [Blocks W] [Conic W] [AllTight W] [TrivialCenter W]
    [∀ v, Lat (L v)] [∀ v, Blocks (L v)]

abbrev backSetup (s : Setup W L ν) : Setup (back W) (fun v => back (L v)) ν where
  pos := s.pos
  beam := {
    R := s.beam.R
    solar := s.beam.solar
    R_act := fun v g => s.beam.R_act v (constGate U g)
    R_ten := s.beam.R_ten
    R_stack := s.beam.R_stack
    R_mix := s.beam.R_mix
  }
  h := s.h
  isHeight := {
    arith := s.isHeight.arith
    h_act := fun g => s.isHeight.h_act (constGate U g)
    h_ten := s.isHeight.h_ten
    h_stack := s.isHeight.h_stack
    h_mix := s.isHeight.h_mix
  }

lemma heightFactor_back (s : Setup W L ν) (h : HeightFactor s.stage) :
    HeightFactor (backSetup s).stage := by
  intro A B x hx
  obtain ⟨a, b, ha, hb, d, e, f⟩ := h (A := constReg U A) (B := constReg U B) x hx
  exact ⟨a, b, ha, hb, d.trans (swapDefect_back W x).ge, e, f⟩

end OAI.NumberTheory.HeckeWeil.G.Ultra
