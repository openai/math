module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Coast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic

/-!
# Arch pin guards for short edges and fixed seams
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound SharedCat

/-- A marker of length a is guarded by length b. -/
def Guard (s : Seam) (a b : ℝ) : Prop :=
  Guards (.ofSeam s.toProfile) (.ofX (a • Pole.H)) (b • Pole.H)


namespace Guard
variable {s : Seam} {a b c : ℝ}

theorem mono (h : Guard s a b) (hc : b ≤ c) : Guard s a c :=
  Guards.mono h (smul_le_smul_of_nonneg_right hc Pole.H_nonneg) (Pole.isPin_H.smul _)

theorem le (h : Guard s a b) (hc : c ≤ a) : Guard s c b :=
  Guards.weaken h le_rfl ((Rx.ofX_le_ofX ..).mpr
    (smul_le_smul_of_nonneg_right hc Pole.H_nonneg))

theorem smul (h : Guard s a b) (hc : 0 ≤ c) : Guard (c • s) (c*a) (c*b) := by
  unfold Guard
  simpa only [Seam.toProfile_smul, Rx.ofSeam_smul, mul_smul, Rx.ofX_smul] using Guards.smul h hc

theorem cost (h : Guard s a b) (ha : 0 ≤ a) :
    costPin s (a • Pole.H) (b • Pole.H) :=
  (Seam.costPin_pole ..).mpr ⟨smul_nonneg ha Pole.H_nonneg, Pole.isPin_H.smul _, h⟩

theorem of_cap (hs : 0 ≤ s) {t} (ht : ∀ z, s z ≠ 0 → z.t ≤ t) (ha : 0 ≤ a)
    (hb : Real.exp t * (a + 6*s.decayNorm (1/2) 1) ≤ b) : Guard s a b := by
  obtain ⟨_,hf⟩ := s.toProfile.eventually_atLevel.exists
  have h := (guard_pin_decay hs hf s.smooth (Real.exp_pos t).le
    (fun z hz => Real.exp_le_exp.mpr (ht z hz.ne')) ha (.infinite ratInf)).guards
  simp at h
  exact mono h (by linarith)

end Guard


variable {α β I : Type} {u : α → ℝ}

/-- Marker propagation estimate in a family. -/
def Guides (s : Ctrl u Seam) (a b : Ctrl u ℝ) : Prop :=
  ∀ i, Guard (s i) (a i) (b i)

namespace Guides
variable {s : Ctrl u Seam} {a b c : Ctrl u ℝ}

theorem mono (h : Guides s a b) (hc : b ≤ c) : Guides s a c :=
  fun _ => (h _).mono (hc _)

theorem le (h : Guides s a b) (hc : c ≤ a) : Guides s c b :=
  fun _ => (h _).le (hc _)

theorem comp (h : Guides s a b) (r : β → α) : Guides (sub r s) (sub r a) (sub r b) :=
  fun _ => h _

theorem rule (o : Ends I) {S : Cut (Ctrl u Seam)} {A B : Span u}
    (h : Guides S.val A.val B.val) :
    FrameRule (o.seam S) (archMark o.x A) (archMark o.y B) := by
  rw [archMark_eq, archMark_eq]
  exact .costPin o.ne (fun i => (h i).cost (A.2 i))

end Guides

theorem Guard.family {s : Seam} {a b} (h : Guard s a b) {c : Ctrl u ℝ} (hc : 0 ≤ c) :
    Guides (c • Ctrl.const u s) (c*Ctrl.const u a) (c*Ctrl.const u b) :=
  fun _ => h.smul (hc _)

namespace Edge
variable (E : Edge u)

theorem guard_raw (i : α) {a b : ℝ} (ha : 0 ≤ a)
    (hb : Real.exp ((E.ε i)^2) * (a + 6*(E.ε i)^2) ≤ b) :
    Guard (E.s i) a b := by
  refine Guard.of_cap (E.nonneg i) (fun _ h => le_of_abs_le (E.left.radius i _ h)) ha ?_
  apply le_trans _ hb
  gcongr
  exact E.left.norm i

/-- Marker lengths on the near-identity range.
We use only the bound ε*a≤1/4. -/
def Near (a : Ctrl u ℝ) : Prop :=
  ∀ i, E.ε i * a i ≤ 1/4

variable {E}

theorem Near.mono {a b} (h : E.Near a) (hb : b ≤ a) : E.Near b :=
  fun i => (mul_le_mul_of_nonneg_left (hb i) (E.ε_nonneg i)).trans (h i)

theorem Near.flip {a} (h : E.Near a) : E.flip.Near a := h

theorem Near.comp {a} (h : E.Near a) (r : β → α) : (E.comp r).Near (sub r a) := fun _ => h _

theorem Near.guides {a} (h : E.Near a) (ha : 0 ≤ a) : Guides E.s a (a+E.ε) :=
  fun i => E.guard_raw _ (ha i) (guard_estimate (E.ε_nonneg i) (E.ε_small i) (ha i) (h i))

theorem near_tiny (u : α → ℝ) (a : Ctrl u ℝ) :
    ∀ᶠ ε in tiny u, ∀ E : Edge u, E.ε = ε → E.Near a := by
  filter_upwards [tiny.mul_le a.expLin (UnitScale.const u (a := 1/4) (by norm_num))]
    with ε h E rfl
  exact h

theorem guard_simple (E : Edge u) (i : α) {a : ℝ} (ha : 0 ≤ a) :
    Guard (E.s i) a (2*a+1) := by
  have h : (E.ε i)^2 ≤ 1/12 := by nlinarith [E.ε_unit.pos i, E.ε_small i]
  have h' : Real.exp ((E.ε i)^2) ≤ 2 :=
    (exp_sq_le (E.ε_nonneg i) (E.ε_small i)).trans (by linarith)
  exact E.guard_raw i ha ((mul_le_mul_of_nonneg_right h' (by positivity)).trans (by linarith))

theorem guides_simple (E : Edge u) {a : Ctrl u ℝ} (ha : 0 ≤ a) :
    Guides E.s a (2*a+1) := fun i => E.guard_simple i (ha i)

end Edge

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
