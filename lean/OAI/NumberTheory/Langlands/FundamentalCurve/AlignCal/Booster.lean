module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.RootsAfter
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Mount
public import OAI.CategoryTheory.Langlands.BiexactTensor
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
Respecting the entering of sector roots into passive amplifiers.
In particular this presentation persists across passive grading:
the entering `mount` through `ampRoom` behaves on tensor arrows as well
as rectangles; pieces are compatible with injections/projections
via `Mount.Fits`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open CategoryTheory.Langlands

open scoped Ac

open Var Mount

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C} {w : Ctx Noise}

/-- The stage's room amplifier. -/
def office (S : Stage M N C) (w : Ctx Noise) :=
  S.amp.toAF.seq (tLeft (w.eval S.slot))

variable {E E' F F' : N} {X X' Y Y' : C}
variable {a : Mor X (S.room w E)} {a' : Mor X' (S.room w E')}
variable {b : IsoA Y (S.amp F)} {b' : IsoA Y' (S.amp F')}

namespace Booster

/-- Amplify a mounting by another passive object. -/
def mount (a : Mor X (S.room w E)) (b : IsoA Y (S.amp F)) :
    Mor (X ⊗ₒ Y) (S.room w (E ⊗ₒ F)) :=
  a ⊗ₐ b.hom ≫ₐ (ampRoom ..).hom

lemma monic [TensorExact C] (ha : a.Monic) : (mount a b).Monic :=
  (ha.tensor b.hom_monic).seq (ampRoom ..).hom_monic

lemma pushes [TensorRightExact C] (U : Sb X) :
    (mount a b).push (U.tensor ⊤) =
      (ampRoom ..).hom.push ((a.push U).tensor ⊤) := by
  rw [mount, Mor.seq_push, Sb.push_tensor, Mor.push_top, b.hom_epic.range]

lemma range [TensorRightExact C] {U : Sb (w.eval S.slot)} (h : a.range = U.tensor ⊤) :
    (mount a b).range = U.tensor ⊤ := by
  rw [mount, Mor.range_seq, Mor.range_tensor, b.hom_epic.range, h]
  change ((tAssoc ..).hom ≫ₐ aid _ ⊗ₐ (S.amp.mul E F).hom).push _ = _
  rw [Mor.seq_push, Sb.assoc_push_tensor, Sb.push_tensor]
  simp [(S.amp.mul E F).hom_epic.range]

lemma natural (u : Mor E E') (v : Mor F F') :
    (office S w).map u ⊗ₐ S.amp.map v ≫ₐ (ampRoom S w E' F').hom =
      (ampRoom S w E F).hom ≫ₐ (office S w).map (u ⊗ₐ v) := by
  change (aid _ ⊗ₐ S.amp.map u) ⊗ₐ S.amp.map v ≫ₐ
      (tAssoc ..).hom ≫ₐ aid _ ⊗ₐ (S.amp.mul E' F').hom =
    ((tAssoc ..).hom ≫ₐ aid _ ⊗ₐ (S.amp.mul E F).hom) ≫ₐ
      aid _ ⊗ₐ S.amp.map (u ⊗ₐ v)
  rw [← Mor.seq_assoc, tAssoc_nat, Mor.seq_assoc, Mor.seq_assoc,
    tMap_seq_tMap, tMap_seq_tMap, S.amp.mul_nat]

lemma fits {f : Mor X X'} {u : Mor E E'} {g : Mor Y Y'} {v : Mor F F'}
    (hf : Fits (office S w) a a' f u)
    (hg : Fits S.amp.toAF b.hom b'.hom g v) :
    Fits (office S w) (mount a b) (mount a' b') (f ⊗ₐ g) (u ⊗ₐ v) := by
  unfold Fits mount at *
  erw [← Mor.seq_assoc, tMap_seq_tMap, hf, hg, ← tMap_seq_tMap, Mor.seq_assoc, natural,
    ← Mor.seq_assoc]
  rfl

end Booster

namespace Roots

variable {σ τ : Type} {X : σ → C} {r : Roots S w X}

lemma Valid.boost [TensorExact C] (h : r.Valid) (i : τ → σ) (B : τ → N) {Y : τ → C}
    (e : ∀ j, IsoA (Y j) (S.amp (B j))) :
    (r.boost i B e).Valid where
  monic _ := Booster.monic (h.monic _)
  range _ := Booster.range (h.range _)

lemma Valid.after [TensorExact C] (h : r.Valid) {I L R : Type} [Finite I]
    (p : σ → Equiv.Perm I) {A : Recording.Room I N}
    (P : A.PairLayers L) (l : Recording.Record.Label σ I L R) (z : R) :
    (r.after p P l z).Valid :=
  h.boost ..

variable [Finite σ]

lemma Valid.monic_map (h : r.Valid) : r.map.Monic :=
  monic_heap (F := office S w) h.monic

lemma incl (r : Roots S w X) (i : σ) :
    Fits (office S w) (r.enter i) r.map (bipro.incl X i) (bipro.incl r.tail i) :=
  .incl ..

lemma proj (r : Roots S w X) (i : σ) :
    Fits (office S w) r.map (r.enter i) (bipro.proj X i) (bipro.proj r.tail i) :=
  .proj ..

end Roots

end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
