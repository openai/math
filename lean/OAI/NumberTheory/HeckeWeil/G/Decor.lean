module
public import OAI.NumberTheory.HeckeWeil.G.Stage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-!
# Decorating registers

Take a subframe by a criterion on registers; more generally
**decorate** registers with extra metadata and impose a condition
on gates. There is a strict map back (in particular, forgetting
the metadata commutes with the register operations even
definitionally). This makes lifting structures easy.
-/

/-- Decorations compatible with the copy registers. -/
structure Decor (F : Frame) [Copies F] where
  mark : F → Type 1
  put : ∀ {A B}, mark A → mark B → mark (A ▣ B)
  unit : mark F.unit
  copy : ∀ I, mark (F.copy I)

  ok : ∀ {A B}, mark A → (A ⟶ᵍ B) → mark B → Prop
  id {A} (a : mark A) : ok a (F.id A) a
  seq {A B C} {a : mark A} {b : mark B} {c : mark C} {g h} :
    ok a g b → ok b h c → ok a (g ≫ᵍ h) c
  inv {A B} {a : mark A} {b : mark B} {g} :
    ok a g b → ok b g⁻¹ᵍ a
  par {A B C D} {a : mark A} {b : mark B} {c : mark C} {d : mark D} {g h} :
    ok a g b → ok c h d → ok (put a c) (g ⊠ᵍ h) (put b d)
  swap {A B} (a : mark A) (b : mark B) :
    ok (put a b) (F.swap A B) (put b a)
  assoc {A B C} (a : mark A) (b : mark B) (c : mark C) :
    ok (put (put a b) c) (F.assoc A B C) (put a (put b c))
  unitor {A} (a : mark A) : ok (put a unit) (F.unitor A) a
  perm (I J : Slots) (e : I ≃ J) : ok (copy I) (F.perm I J e) (copy J)
  fuse (I J : Slots) :
    ok (put (copy I) (copy J)) (F.fuse I J) (copy (I.prod J))
  ctrl (I : Slots) {A B} {a : mark A} {b : mark B} (g : I → (A ⟶ᵍ B)) :
    (∀ i, ok a (g i) b) → ok (put (copy I) a) (F.ctrl I g) (put (copy I) b)

variable {F : Frame} [Copies F]

namespace Decor

variable (D : Decor F)

/-- Marked frame; registers are pairs and gates are a subtype. -/
@[implicit_reducible] def frame : Frame where
  Reg := Σ A, D.mark A
  box a b := ⟨_, D.put a.2 b.2⟩
  unit := ⟨_, D.unit⟩
  Gate a b := {g // D.ok a.2 g b.2}
  Ω := F.Ω
  L a := F.L a.1
  sub ω := F.sub ω
  pack := F.pack
  eval g := F.eval g.1
  faithful h := Subtype.ext (F.faithful h)
  id a := ⟨_, D.id a.2⟩
  inv g := ⟨_, D.inv g.2⟩
  seq g h := ⟨_, D.seq g.2 h.2⟩
  par g h := ⟨_, D.par g.2 h.2⟩
  swap a b := ⟨_, D.swap a.2 b.2⟩
  assoc a b c := ⟨_, D.assoc a.2 b.2 c.2⟩
  unitor a := ⟨_, D.unitor a.2⟩
  eval_id a := F.eval_id a.1
  eval_inv g := F.eval_inv g.1
  eval_seq g h := F.eval_seq g.1 h.1
  eval_par g h := F.eval_par g.1 h.1
  eval_swap a b := F.eval_swap a.1 b.1
  eval_assoc a b c := F.eval_assoc a.1 b.1 c.1
  eval_unitor a := F.eval_unitor a.1

instance : Copies D.frame where
  copy I := ⟨_, D.copy I⟩
  write := F.write
  perm I J e := ⟨_, D.perm I J e⟩
  fuse I J := ⟨_, D.fuse I J⟩
  ctrl I _ _ g := ⟨_, D.ctrl I _ fun i => (g i).2⟩
  eval_perm := F.eval_perm
  eval_fuse := F.eval_fuse
  eval_ctrl I _ _ g := F.eval_ctrl I fun i => (g i).1

abbrev forget : Recode D.frame F where
  obj A := A.1
  map g := g.1
  zip _ _ := F.id _
  start := F.id _
  map_id _ := rfl
  map_seq _ _ := rfl
  zip_par _ _ := by rw [F.id_seq, F.seq_id]; rfl
  zip_swap _ _ := by rw [F.id_seq, F.seq_id]; rfl
  zip_assoc _ _ _ := by simp; rfl
  zip_unitor _ := by simp; rfl

/-- Criteria for lifting a recoding into the decorated frame. -/
structure Lift {G : Frame} (r : Recode G F) (a : ∀ A, D.mark (r A)) : Prop where
  map {A B : G} (g : A ⟶ᵍ B) : D.ok (a A) (r.map g) (a B)
  zip (A B) : D.ok (D.put (a A) (a B)) (r.zip A B) (a (A ▣ B))
  start : D.ok D.unit r.start (a G.unit)

/-- Lift a recoding into the decorated frame. -/
abbrev lift {G : Frame} (r : Recode G F) (a : ∀ A, D.mark (r A)) (h : D.Lift r a) :
    Recode G D.frame where
  obj A := ⟨_, a A⟩
  map g := ⟨_, h.map g⟩
  zip A B := ⟨_, h.zip A B⟩
  start := ⟨_, h.start⟩
  map_id A := Subtype.ext (r.map_id A)
  map_seq g k := Subtype.ext (r.map_seq g k)
  zip_par g k := Subtype.ext (r.zip_par g k)
  zip_swap A B := Subtype.ext (r.zip_swap A B)
  zip_assoc A B C := Subtype.ext (r.zip_assoc A B C)
  zip_unitor A := Subtype.ext (r.zip_unitor A)

structure Cert (p : Prop) : Type 1 where
  proof : p

/-- Criterion on registers only (full subframe). -/
abbrev full (p : F → Prop) (unit : p F.unit)
    (box : ∀ {A B}, p A → p B → p (A ▣ B)) (copy : ∀ I, p (F.copy I)) : Decor F where
  mark A := Cert (p A)
  put a b := ⟨box a.proof b.proof⟩
  unit := ⟨unit⟩
  copy I := ⟨copy I⟩
  ok _ _ _ := True
  id := by intros; trivial
  seq := by intros; trivial
  inv := by intros; trivial
  par := by intros; trivial
  swap := by intros; trivial
  assoc := by intros; trivial
  unitor := by intros; trivial
  perm := by intros; trivial
  fuse := by intros; trivial
  ctrl := by intros; trivial

end Decor

variable (W : Web F) (D : Decor F)

/-- Like pullback along the strict forgetful recoding, but preserves
tensor definitionally as well. -/
@[implicit_reducible] def Web.decor : Web D.frame where
  Pt A := W A.1
  act g := W.act g.1
  ten := W.ten
  act_id := W.act_id
  act_seq g h := W.act_seq g.1 h.1
  act_par g h := W.act_par g.1 h.1
  act_swap := W.act_swap
  act_assoc := W.act_assoc
  act_unitor := W.act_unitor
  act_zero g := W.act_zero g.1
  dist_act g := W.dist_act g.1
  ten_zero A B := W.ten_zero A.1 B.1
  dist_ten_r := W.dist_ten_r

instance [Curved W] : Curved (W.decor D) where
  ambient A := Curved.ambient (W := W) A.1

instance [CompleteCat W] : CompleteCat (W.decor D) where
  comparison A := CompleteCat.comparison (W := W) A.1
  complete A := CompleteCat.complete (W := W) A.1

section
variable [Lat W]

instance : Lat (W.decor D) where
  kit A := LatKit.of (W A.1)
  rate_one A := Lat.rate_one (W := W) A.1
  act_inf g := Lat.act_inf (W := W) g.1
  act_shift g := Lat.act_shift (W := W) g.1
  inf_ten := Lat.inf_ten (W := W)
  sup_ten := Lat.sup_ten (W := W)
  shift_ten := Lat.shift_ten (W := W)

instance [Conic W] : Conic (W.decor D) where
  cone A := ConeKit.of (W A.1)

instance [AllTight W] : AllTight (W.decor D) where
  tight := AllTight.tight (W := W)

instance [TrivialCenter W] : TrivialCenter (W.decor D) where
  center := TrivialCenter.center (W := W)

instance [Blocks W] : Blocks (W.decor D) where
  stack I _ := stack I (W := W)
  mix I _ := mix I (W := W)
  stack_inf I A := Blocks.stack_inf (W := W) I (A := A.1)
  stack_sup I A := Blocks.stack_sup (W := W) I (A := A.1)
  stack_shift I A := Blocks.stack_shift (W := W) I (A := A.1)
  dist_stack I A := Blocks.dist_stack (W := W) I (A := A.1)
  stack_const I A := Blocks.stack_const (W := W) I (A := A.1)
  stack_ten I A B := Blocks.stack_ten (W := W) I (A := A.1) (B := B.1)
  ctrl_stack I _ _ g := Blocks.ctrl_stack (W := W) I (fun i => (g i).1)
  perm_stack I J A := Blocks.perm_stack (W := W) I J (A := A.1)
  fuse_stack I J A := Blocks.fuse_stack (W := W) I J (A := A.1)
  mix_id I A := Blocks.mix_id (W := W) I (A := A.1)
  mix_trans I A := Blocks.mix_trans (W := W) I (A := A.1)
  mix_inf I A := Blocks.mix_inf (W := W) I (A := A.1)
  mix_shift I A := Blocks.mix_shift (W := W) I (A := A.1)
  dist_mix I A := Blocks.dist_mix (W := W) I (A := A.1)
  mix_act I _ _ g e := Blocks.mix_act (W := W) I g e.1
  mix_ten I A B := Blocks.mix_ten (W := W) I (A := A.1) (B := B.1)
  mix_const I A := Blocks.mix_const (W := W) I (A := A.1)
  mix_only I A := Blocks.mix_only (W := W) I (A := A.1)
  shear_elim := Blocks.shear_elim (W := W)

end

variable {P : Type} {ν : P → ℝ}

/-- Restrict a bare stage. -/
@[implicit_reducible] def Bare.decor (S : Bare ν) (D : Decor S.F) : Bare ν where
  F := D.frame
  pos := S.pos
  X := S.X.decor D
  Y v := (S.Y v).decor D
  R := S.R
  solar := S.solar
  R_act v g := S.R_act v g.1
  R_ten := S.R_ten
  R_stack := S.R_stack
  R_mix := S.R_mix

/-- Restrict a stage. -/
@[implicit_reducible] def Stage.decor (S : Stage ν) (D : Decor S.F) : Stage ν where
  toBare := S.toBare.decor D
  h := S.h
  isHeight := {
    arith := S.isHeight.arith
    h_act := fun g => S.isHeight.h_act g.1
    h_ten := S.isHeight.h_ten
    h_stack := S.isHeight.h_stack
    h_mix := S.isHeight.h_mix
  }

end OAI.NumberTheory.HeckeWeil.G
