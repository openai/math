module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentForm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormUnit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormBip
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Crossed arrows

The descent proof adjoins symbols for forms balanced over a spectator. Here we develop the underlying calculus:
an arrow between two such symbols counts as integral when its lift to an
arrow crossing the spectators is integral.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror

open scoped Ac

variable {R : Arith}

variable {X Y Z X' Y' : R.G}

def Fits (M : Form X) (N : Form Y) (e : IsoA X Y) : Prop := M.reframe e = N

namespace Fits

variable {M : Form X} {N : Form Y} {P : Form Z} {e : IsoA X Y}

theorem of (M : Form X) (e : IsoA X Y) : Fits M (M.reframe e) e := rfl

theorem refl (M : Form X) : Fits M M (.refl X) := M.reframe_refl

theorem parts (h : Fits M N e) :
    M.Integral N e.hom ∧ N.Integral M e.inv :=
  (Form.reframe_eq_iff ..).mp h

theorem go (h : Fits M N e) : M.Integral N e.hom := h.parts.1

theorem back (h : Fits M N e) : N.Integral M e.inv := h.parts.2

theorem symm (h : Fits M N e) : Fits N M e.symm :=
  (Form.reframe_eq_iff ..).mpr ⟨h.back, h.go⟩

theorem trans (h : Fits M N e) {d : IsoA Y Z} (g : Fits N P d) :
    Fits M P (e.trans d) := by
  unfold Fits at *
  rw [Form.reframe_trans, h, g]

theorem tensor (h : Fits M N e) {M' : Form X'} {N' : Form Y'}
    {d : IsoA X' Y'} (g : Fits M' N' d) :
    Fits (M.tensor M') (N.tensor N') (e.tensor d) := by
  unfold Fits at *
  rw [← Form.tensor_reframe, h, g]

theorem along (h : Fits M N e) {d : IsoA X Y} (p : e = d) : Fits M N d := p ▸ h

end Fits

section
variable (M : Form X) (N : Form Y) (P : Form Z)

theorem spin : Fits (M.tensor N) (N.tensor M) (tBraid _ _) := M.reframe_tBraid N

theorem roll : Fits ((M.tensor N).tensor P) (M.tensor (N.tensor P))
    (tAssoc _ _ _) := M.reframe_tAssoc N P

theorem lunit : Fits (R.unit.form.tensor M) M (tLUnit X) := M.reframe_tLUnit

theorem runit : Fits (M.tensor R.unit.form) M (tRUnit X) := M.reframe_tRUnit

theorem sw : Fits ((M.tensor N).tensor P) ((M.tensor P).tensor N)
    (spectatorSwap _ _ _) :=
  (roll ..).trans (((Fits.refl M).tensor (spin N P)).trans (roll ..).symm)

def weave {C : Ac} [Tensor C] (X H Y K : C) :
    IsoA ((X ⊗ₒ H) ⊗ₒ (Y ⊗ₒ K)) ((X ⊗ₒ Y) ⊗ₒ (H ⊗ₒ K)) :=
  (tAssoc _ _ _).symm.trans
    (((spectatorSwap _ _ _).tensor (.refl _)).trans (tAssoc _ _ _))

theorem wind (Q : Form X') :
    Fits ((M.tensor N).tensor (P.tensor Q)) ((M.tensor P).tensor (N.tensor Q))
      (weave _ _ _ _) :=
  (roll ..).symm.trans (((sw ..).tensor (.refl _)).trans (roll ..))

variable {M N}

theorem along {f g : Mor X Y} (h : M.Integral N f) (e : f = g) :
    M.Integral N g := e ▸ h

/-- Allows canceling an extra spectator in a test for integrality. -/
def Test (P : Form Z) : Prop :=
  ∀ {X Y : R.G} {M : Form X} {N : Form Y} {f : Mor X Y},
    (M.tensor P).Integral (N.tensor P) (f ⊗ₐ aid Z) → M.Integral N f

end
variable {H K I J : R.G}

/-- Integrality through two spectators. -/
def Cross (a : Form H) (M : Form (X ⊗ₒ H)) (b : Form K) (N : Form (Y ⊗ₒ K))
    (f : Mor X Y) : Prop :=
  (M.tensor b).Integral (N.tensor a)
    ((f ⊗ₐ aid H) ⊗ₐ aid K ≫ₐ (spectatorSwap Y H K).hom)

def Fair (a : Form H) (M : Form (X ⊗ₒ H)) : Prop := Cross a M a M (aid X)

variable {a : Form H} {b : Form K} {c : Form I} {d : Form J}
variable {M : Form (X ⊗ₒ H)} {N : Form (Y ⊗ₒ K)} {f : Mor X Y}

namespace Cross

theorem go (h : Cross a M b N f) :
    (M.tensor b).Integral (N.tensor a)
      ((f ⊗ₐ aid H) ⊗ₐ aid K ≫ₐ (spectatorSwap Y H K).hom) := h

theorem add (h : Cross a M b N f) {g : Mor X Y} (k : Cross a M b N g) :
    Cross a M b N (f + g) := by
  unfold Cross
  rw [add_tMap, add_tMap, Mor.add_seq]
  exact h.go.add k.go

theorem seq (h : Cross a M b N f) (t : Test b) {P : Form (Z ⊗ₒ I)}
    {g : Mor Y Z} (k : Cross b N c P g) : Cross a M c P (f ≫ₐ g) := by
  unfold Cross
  apply t
  apply along ((sw M c b).go.seq <|
    (h.go.tensor c.integral_aid).seq <| (sw N a c).go.seq <|
    (k.go.tensor a.integral_aid).seq <| (sw P b a).go)
  unfold spectatorSwap
  strings

end Cross

theorem fair_iff : Fair a M ↔ ReplicaForm a M := by
  unfold Fair Cross ReplicaForm
  rw [tMap_aid, tMap_aid, Mor.aid_seq, Form.reframe_eq_iff,
    show (spectatorSwap X H H).inv = (spectatorSwap X H H).hom by
      unfold spectatorSwap
      strings, and_self]

theorem Fair.swap (m : Fair a M) :
    Fits (M.tensor a) (M.tensor a) (spectatorSwap X H H) := fair_iff.mp m

theorem Fair.cross (m : Fair a M) : Cross a M a M (aid X) := m

section
variable {P : Form (Y ⊗ₒ H)}

theorem cross_left (m : Fair a M) (h : M.Integral P (f ⊗ₐ aid H)) :
    Cross a M a P f := by
  unfold Cross
  apply along (m.swap.go.seq (h.tensor a.integral_aid))
  unfold spectatorSwap
  strings

theorem cross_right (p : Fair a P) (h : M.Integral P (f ⊗ₐ aid H)) :
    Cross a M a P f :=
  (h.tensor a.integral_aid).seq p.swap.go

theorem Cross.same (h : Cross a M a P f) (t : Test a) (p : Fair a P) :
    M.Integral P (f ⊗ₐ aid H) := by
  apply t
  apply along (h.go.seq p.swap.back)
  unfold spectatorSwap
  strings

end

def Meet (a : Form H) (M : Form (X ⊗ₒ H)) (b : Form K) (N : Form (Y ⊗ₒ K))
    (e : IsoA X Y) : Prop :=
  Cross a M b N e.hom ∧ Cross b N a M e.inv

theorem Meet.fair {e : IsoA X Y} (h : Meet a M b N e) (t : Test a) :
    Fair b N := by
  unfold Fair
  simpa only [IsoA.inv_hom] using h.2.seq t h.1

theorem meet_via {e : IsoA X Y} {d : IsoA ((X ⊗ₒ H) ⊗ₒ K) ((Y ⊗ₒ K) ⊗ₒ H)}
    (h : Fits (M.tensor b) (N.tensor a) d)
    (p : d = ((e.tensor (.refl H)).tensor (.refl K)).trans (spectatorSwap Y H K)) :
    Meet a M b N e := by
  subst d
  refine ⟨h.go, ?_⟩
  unfold Cross
  apply along h.back
  unfold spectatorSwap
  strings

/-- Rename a spectator by an isometry. -/
theorem Fair.rename (m : Fair a M) {d : IsoA H K} (s : Fits a b d)
    {e : IsoA X Y} (h : Fits M N (e.tensor d)) :
    Meet a M b N e := by
  apply meet_via (((Fits.refl M).tensor s.symm).trans
    (m.swap.trans (h.tensor (.refl a))))
  calc
    _ = ((e.tensor (.refl H)).tensor (d.symm.trans d)).trans (spectatorSwap ..) := by
      unfold spectatorSwap
      strings
    _ = _ := by rw [show d.symm.trans d = IsoA.refl K from IsoA.ext d.inv_hom]

/-- Add another spectator. -/
def grow (M : Form (X ⊗ₒ H)) (b : Form K) : Form (X ⊗ₒ (H ⊗ₒ K)) :=
  (M.tensor b).reframe (tAssoc _ _ _)

theorem growth (M : Form (X ⊗ₒ H)) (b : Form K) :
    Fits (M.tensor b) (grow M b) (tAssoc _ _ _) := rfl

theorem Fair.grows (m : Fair a M) (b : Form K) :
    Meet a M (a.tensor b) (grow M b) (.refl X) := by
  apply meet_via ((roll M a b).symm.trans <|
    (m.swap.tensor (.refl b)).trans <| (sw ..).trans <| (growth ..).tensor (.refl a))
  unfold spectatorSwap
  strings

def mix (M : Form (X ⊗ₒ H)) (N : Form (Y ⊗ₒ K)) :
    Form ((X ⊗ₒ Y) ⊗ₒ (H ⊗ₒ K)) :=
  (M.tensor N).reframe (weave _ _ _ _)

theorem mixing (M : Form (X ⊗ₒ H)) (N : Form (Y ⊗ₒ K)) :
    Fits (M.tensor N) (mix M N) (weave _ _ _ _) := rfl

theorem Cross.tensor (h : Cross a M b N f) {P : Form (X' ⊗ₒ I)}
    {Q : Form (Y' ⊗ₒ J)} {g : Mor X' Y'} (k : Cross c P d Q g) :
    Cross (a.tensor c) (mix M P) (b.tensor d) (mix N Q) (f ⊗ₐ g) := by
  unfold Cross
  apply along (((mixing M P).tensor (.refl (b.tensor d))).back.seq <|
    (wind ..).go.seq <|
    (h.go.tensor k.go).seq <|
    (wind ..).go.seq <|
    ((mixing N Q).tensor (.refl _)).go)
  unfold weave spectatorSwap
  strings

theorem Fair.tensor (m : Fair a M) (n : Fair b N) :
    Fair (a.tensor b) (mix M N) := by
  unfold Fair
  rw [← tMap_aid]
  exact m.cross.tensor n.cross

/-- The canonical representatives of a genuine form have all its
integral arrows as cross arrows. -/
theorem cross_old (a : Form H) (b : Form K) {L : Form X} {U : Form Y}
    (h : L.Integral U f) :
    Cross a (L.tensor a) b (U.tensor b) f :=
  ((h.tensor a.integral_aid).tensor b.integral_aid).seq (sw ..).go

theorem fair_old (L : Form X) (a : Form H) : Fair a (L.tensor a) :=
  cross_old _ _ L.integral_aid

theorem mix_old (L : Form X) (a : Form H) (U : Form Y) (b : Form K) :
    mix (L.tensor a) (U.tensor b) = (L.tensor U).tensor (a.tensor b) :=
  wind L a U b

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror
