module

public import OAI.NumberTheory.Langlands.AR.Hom.HomStationary
public import OAI.NumberTheory.Langlands.AbelRebase
public import OAI.NumberTheory.Langlands.WinBasic
import Mathlib.Data.EReal.Inv

/-!
# Acting on subobjects by arithmetic morphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR.Hom

open scoped Ac

variable {I : Type} {n : I → ℝ} {R S T : AR n} {r s : ℝ}
  (F : Hom R S) {v : I} {X Y : R.C} {a b : ℝ}

def genIso (F : Hom R S) (X) : IsoA (F.gen (R.gen X)) (S.gen (F.row X)) :=
  F.gi.app X

def winIso (F : Hom R S) (v X a b) :
    IsoA (F.loc v (R.win v X a b)) (S.win v (F.row X) a b) :=
  ((F.wi v).app X).seg a b

theorem genIso_nat (f : Mor X Y) :
    F.gen.map (R.gen.map f) ≫ₐ (F.genIso Y).hom =
      (F.genIso X).hom ≫ₐ S.gen.map (F.row.map f) :=
  F.gi.natural f

theorem winIso_nat (v a b) (f : Mor X Y) :
    (F.loc v).map (((R.win v).map f).seg a b) ≫ₐ (F.winIso v Y a b).hom =
      (F.winIso v X a b).hom ≫ₐ ((S.win v).map (F.row.map f)).seg a b :=
  congrArg (fun x => x.seg a b) ((F.wi v).natural f)

theorem winIso_ch (v X) {c d} (h : a ≤ c) (k : b ≤ d) :
    (F.loc v).map ((R.win v X).ch a b c d) ≫ₐ (F.winIso v X c d).hom =
      (F.winIso v X a b).hom ≫ₐ (S.win v (F.row X)).ch a b c d :=
  ((F.wi v).app X).hom.seg_nat h k

theorem genSub_eq (U : Sb (R.gen X)) :
    F.genSub U = F.gen.rebase (F.genIso X) U := rfl

@[simp] theorem genSub_bot : F.genSub (⊥ : Sb (R.gen X)) = ⊥ :=
  F.gen.rebase_bot (F.genIso X)

@[simp] theorem genSub_top : F.genSub (⊤ : Sb (R.gen X)) = ⊤ :=
  F.gen.rebase_top (F.genIso X)

theorem genSub_mono :
    Monotone (F.genSub : Sb (R.gen X) → _) :=
  F.gen.rebase_mono (F.genIso X)

theorem genSub_id (U : Sb (R.gen X)) :
    (id R).genSub U = U :=
  (Mor.aid_push _).trans (AF.id_sub _)

theorem winSub_eq (U : Sb (R.win v X a b)) :
    F.winSub v U = (F.loc v).rebase (F.winIso v X a b) U := rfl

@[simp] theorem winSub_bot : F.winSub v (⊥ : Sb (R.win v X a b)) = ⊥ :=
  (F.loc v).rebase_bot (F.winIso v X a b)

@[simp] theorem winSub_top : F.winSub v (⊤ : Sb (R.win v X a b)) = ⊤ :=
  (F.loc v).rebase_top (F.winIso v X a b)

theorem winSub_mono :
    Monotone (F.winSub v : Sb (R.win v X a b) → _) :=
  (F.loc v).rebase_mono (F.winIso v X a b)

theorem winSub_id (U : Sb (R.win v X a b)) :
    (id R).winSub v U = U :=
  (Mor.aid_push _).trans (AF.id_sub _)

theorem scales_id (R : AR n) : (id R).Scales 1 where
  gen := AF.scales_id _
  loc v := AF.scales_id _
  sp := by intros; rw [genSub_id, winSub_id]
  mul_d_le := by intros; rw [genSub_id, EReal.coe_one, one_mul]; exact le_rfl

variable {F}

namespace Scales

variable (h : F.Scales r)

theorem d_le {F : Hom R S} (hF : F.Scales 1) (U : Sb (R.gen X)) :
    R.d X U ≤ S.d (F.row X) (F.genSub U) := by
  simpa using hF.mul_d_le U

include h

theorem gen_len (X) :
    len S.G (S.gen (F.row X)) = r * len R.G (R.gen X) :=
  h.gen.rebase_len (F.genIso X)

theorem genSub_sb (U : Sb (R.gen X)) :
    (len S.G).sb (F.genSub U) = r * (len R.G).sb U :=
  h.gen.rebase_sb (F.genIso X) U

theorem genSub_sup (U V : Sb (R.gen X)) :
    F.genSub (U ⊔ V) = F.genSub U ⊔ F.genSub V :=
  h.gen.exact.rebase_sup (F.genIso X) U V

theorem genSub_inf (U V : Sb (R.gen X)) :
    F.genSub (U ⊓ V) = F.genSub U ⊓ F.genSub V :=
  h.gen.exact.rebase_inf (F.genIso X) U V

theorem genSub_push (f : Mor X Y) (U : Sb (R.gen X)) :
    F.genSub ((R.gen.map f).push U) =
      (S.gen.map (F.row.map f)).push (F.genSub U) :=
  h.gen.exact.rebase_push (F.genIso_nat f) U

theorem genSub_pull (f : Mor X Y) (U : Sb (R.gen Y)) :
    F.genSub ((R.gen.map f).pull U) =
      (S.gen.map (F.row.map f)).pull (F.genSub U) :=
  h.gen.exact.rebase_pull (F.genIso_nat f) U

theorem genSub_seq (G : Hom S T) (U : Sb (R.gen X)) :
    (F.seq G).genSub U = G.genSub (F.genSub U) :=
  h.gen.exact.rebase_seq (F.genIso X) G.gen (G.genIso (F.row X)) U

theorem win_len (v X a b) :
    len (S.L v) (S.win v (F.row X) a b) = r * len (R.L v) (R.win v X a b) :=
  (h.loc v).rebase_len (F.winIso v X a b)

theorem winSub_sb (U : Sb (R.win v X a b)) :
    (len (S.L v)).sb (F.winSub v U) = r * (len (R.L v)).sb U :=
  (h.loc v).rebase_sb (F.winIso v X a b) U

theorem winSub_sup (U V : Sb (R.win v X a b)) :
    F.winSub v (U ⊔ V) = F.winSub v U ⊔ F.winSub v V :=
  (h.loc v).exact.rebase_sup (F.winIso v X a b) U V

theorem winSub_inf (U V : Sb (R.win v X a b)) :
    F.winSub v (U ⊓ V) = F.winSub v U ⊓ F.winSub v V :=
  (h.loc v).exact.rebase_inf (F.winIso v X a b) U V

theorem winSub_push (f : Mor X Y) (U : Sb (R.win v X a b)) :
    F.winSub v ((((R.win v).map f).seg a b).push U) =
      (((S.win v).map (F.row.map f)).seg a b).push (F.winSub v U) :=
  (h.loc v).exact.rebase_push (F.winIso_nat v a b f) U

theorem winSub_pull (f : Mor X Y) (U : Sb (R.win v Y a b)) :
    F.winSub v ((((R.win v).map f).seg a b).pull U) =
      (((S.win v).map (F.row.map f)).seg a b).pull (F.winSub v U) :=
  (h.loc v).exact.rebase_pull (F.winIso_nat v a b f) U

theorem winSub_seq (G : Hom S T) (U : Sb (R.win v X a b)) :
    (F.seq G).winSub v U = G.winSub v (F.winSub v U) :=
  (h.loc v).exact.rebase_seq (F.winIso v X a b) (G.loc v) (G.winIso v (F.row X) a b) U

theorem winSub_push_ch {c d} (hac : a ≤ c) (hbd : b ≤ d) (U : Sb (R.win v X a b)) :
    F.winSub v (((R.win v X).ch a b c d).push U) =
      ((S.win v (F.row X)).ch a b c d).push (F.winSub v U) :=
  (h.loc v).exact.rebase_push (F.winIso_ch v X hac hbd) U

theorem winSub_pull_ch {c d} (hac : a ≤ c) (hbd : b ≤ d) (U : Sb (R.win v X c d)) :
    F.winSub v (((R.win v X).ch a b c d).pull U) =
      ((S.win v (F.row X)).ch a b c d).pull (F.winSub v U) :=
  (h.loc v).exact.rebase_pull (F.winIso_ch v X hac hbd) U

theorem seq {G : Hom S T} (hg : G.Scales s) : (F.seq G).Scales (r*s) where
  gen := h.gen.seq hg.gen
  loc v := (h.loc v).seq (hg.loc v)
  sp := by intros; rw [h.winSub_seq, h.sp, hg.sp, h.genSub_seq]
  mul_d_le U := by
    rw [mul_comm r, EReal.coe_mul, mul_assoc, h.genSub_seq]
    exact (mul_le_mul_of_nonneg_left (h.mul_d_le U)
      (EReal.coe_nonneg.mpr hg.gen.nonneg)).trans (hg.mul_d_le _)

theorem seq_one {G : Hom S T} (hg : G.Scales 1) : (F.seq G).Scales r :=
  mul_one r ▸ h.seq hg

end Scales

theorem clocks_id (c : R.Stationary) : (id R).Clocks c c := by
  intro v X s a b U
  rw [winSub_id, winSub_id]; rfl

theorem Clocks.seq {G : Hom S T} {c d e} (h : F.Clocks c d) (k : G.Clocks d e)
    (hf : F.Scales r) :
    (F.seq G).Clocks c e := by
  intro v X s a b U
  rw [hf.winSub_seq, h, k, hf.winSub_seq]; rfl

end OAI.NumberTheory.Langlands.AR.Hom

namespace OAI.NumberTheory.Langlands.AR.Hom.Cell

open scoped Ac

variable {I : Type} {n : I → ℝ} {R S : AR n}
  {F G : Hom R S} (p : F.Cell G) {X : R.C} {v : I} {a b : ℝ}

theorem genIso_sq (X) :
    p.gen.app (R.gen X) ≫ₐ (G.genIso X).hom =
      (F.genIso X).hom ≫ₐ S.gen.map (p.row.app X) :=
  p.gen_sq X

theorem winIso_sq (v X a b) :
    (p.loc v).app (R.win v X a b) ≫ₐ (G.winIso v X a b).hom =
      (F.winIso v X a b).hom ≫ₐ ((S.win v).map (p.row.app X)).seg a b :=
  p.loc_sq ..

theorem sends_genSub (U : Sb (R.gen X)) :
    (S.gen.map (p.row.app X)).Sends (F.genSub U) (G.genSub U) :=
  AF.sends_rebase p.gen (p.genIso_sq X) U

theorem IsIso.push_genSub {p : F.Cell G} (h : p.IsIso) (U : Sb (R.gen X)) :
    (S.gen.map (p.row.app X)).push (F.genSub U) = G.genSub U :=
  AF.push_rebase p.gen (p.genIso_sq X) (fun _ => (h.gen _).epic) U

theorem sends_winSub (U : Sb (R.win v X a b)) :
    (((S.win v).map (p.row.app X)).seg a b).Sends (F.winSub v U) (G.winSub v U) :=
  AF.sends_rebase (p.loc v) (p.winIso_sq v X a b) U

theorem IsIso.push_winSub {p : F.Cell G} (h : p.IsIso) (U : Sb (R.win v X a b)) :
    (((S.win v).map (p.row.app X)).seg a b).push (F.winSub v U) = G.winSub v U :=
  AF.push_rebase (p.loc v) (p.winIso_sq v X a b) (fun _ => (h.loc v _).epic) U

end OAI.NumberTheory.Langlands.AR.Hom.Cell
