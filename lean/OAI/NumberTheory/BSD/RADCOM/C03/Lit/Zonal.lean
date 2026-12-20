module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Here
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Zone

/-! # Sector projections

`[W.Zonal]` extends `[W.Here]`. For each zone S over a rational place r,
a natural idempotent projector on the local category at `W.place r`.
`W.project S A` is always typed, but is meaningful only for local A.

In full arithmetic systems these will be induced by the line twists.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet

structure ZoneKit (W : Coh) [W.Here] where
  pr {r : RP} (S : Zone r) (A : W.C.Ob) : W.C.Arr
  on {r} (S : Zone r) (A) : pr S A :ₒ A ⟶ A
  natural {r A B f} (S : Zone r) :
    (W.place r).Local A → (W.place r).Local B →
    (f :ₒ A ⟶ B) → pr S B ⊚ f = f ⊚ pr S A
  left {r A} (S : Zone r) :
    (W.place r).Local A → ∀ B, pr S (A * B) = pr S A * B.id
  right {r B} (S : Zone r) :
    (W.place r).Local B → ∀ A, pr S (A * B) = A.id * pr S B
  top {r A} : (W.place r).Local A → pr (⊤ : Zone r) A = A.id
  bot {r A} : (W.place r).Local A → pr (⊥ : Zone r) A = A.zero A

  inf {r A} (S T : Zone r) :
    (W.place r).Local A → pr (S ⊓ T) A = pr S A ⊚ pr T A
  sup {r A} {S T : Zone r} :
    (W.place r).Local A → Disjoint S T → pr (S ⊔ T) A = pr S A + pr T A
  charge_tape {r} (S : Zone r) {h : ℝ} : 0 ≤ h →
    W.charge (pr S ((W.place r).tape h)).im = S.weight * h

class Zonal (W : Coh) extends W.Here where
  kit : @ZoneKit W toHere

variable (W : Coh) [W.Zonal] {r : RP}

def project (S : Zone r) (A : W.C.Ob) : W.C.Arr := Zonal.kit.pr S A

/-- Projective part of a cut (on a local object). -/
def part (S : Zone r) (A : W.C.Ob) (U : W.C.Cut) : W.C.Cut :=
  (W.project S A).map U

lemma project_on (S : Zone r) (A) : W.project S A :ₒ A ⟶ A :=
  Zonal.kit.on S A

@[simp] lemma project_src (S : Zone r) (A) : (W.project S A).src = A :=
  (W.project_on S A).src
@[simp] lemma project_tgt (S : Zone r) (A) : (W.project S A).tgt = A :=
  (W.project_on S A).tgt

variable {A B : W.C.Ob} {f : W.C.Arr}

lemma project_natural (S : Zone r) (ha : (W.place r).Local A) (hb : (W.place r).Local B)
    (hf : f :ₒ A ⟶ B) :
    W.project S B ⊚ f = f ⊚ W.project S A :=
  Zonal.kit.natural S ha hb hf

lemma project_left (S : Zone r) (ha : (W.place r).Local A) (B : W.C.Ob) :
    W.project S (A * B) = W.project S A * B.id :=
  Zonal.kit.left S ha B

lemma project_right (S : Zone r) (hb : (W.place r).Local B) (A : W.C.Ob) :
    W.project S (A * B) = A.id * W.project S B :=
  Zonal.kit.right S hb A

lemma project_top (ha : (W.place r).Local A) :
    W.project (⊤ : Zone r) A = A.id :=
  Zonal.kit.top ha

lemma project_bot (ha : (W.place r).Local A) :
    W.project (⊥ : Zone r) A = A.zero A :=
  Zonal.kit.bot ha

lemma project_inf (ha : (W.place r).Local A) (S T : Zone r) :
    W.project (S ⊓ T) A = W.project S A ⊚ W.project T A :=
  Zonal.kit.inf S T ha

lemma project_sup (ha : (W.place r).Local A) {S T : Zone r} (h : Disjoint S T) :
    W.project (S ⊔ T) A = W.project S A + W.project T A :=
  Zonal.kit.sup ha h

lemma project_idem (ha : (W.place r).Local A) (S : Zone r) :
    W.project S A ⊚ W.project S A = W.project S A := by
  rw [← W.project_inf ha, inf_idem]

lemma charge_project_tape (S : Zone r) {h : ℝ} (hh : 0 ≤ h) :
    W.charge (W.project S ((W.place r).tape h)).im = S.weight * h :=
  Zonal.kit.charge_tape S hh

namespace Map

variable {W} {V : Coh} [V.Zonal]

class Zonal (F : W.Map V) : Prop extends F.Here where
  pr {r : RP} (S : Zone r) {A : W.C.Ob} : (W.place r).Local A →
    F.c.arr (W.project S A) = V.project S (F.c.ob A)

lemma project (F : W.Map V) [F.Zonal] (S : Zone r) (ha : (W.place r).Local A) :
    F.c.arr (W.project S A) = V.project S (F.c.ob A) :=
  Zonal.pr S ha

end Map
end OAI.NumberTheory.BSD.RADCOM.Coh
