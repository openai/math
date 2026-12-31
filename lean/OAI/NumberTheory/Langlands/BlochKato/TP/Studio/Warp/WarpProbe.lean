module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Probe
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp

/-!
# Probes on coefficient towers

Peek, veil can have length-dependent fees but commute with down
at any common fee. The window decoder commutes already.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp

open Function Fabric DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {X Y : Warp R D} {e : ℝ →+o D} {b : ℕ → ℝ} {K L : Set D} {d t : D} {m n : ℕ}

def Sync (X Y : Warp R D) (K : Set D) {r : ℕ → D}
    (f : ∀ n, Op (X.F n) (Y.F n) K (r n)) : Prop :=
  ∀ ⦃m n⦄ (h : m ≤ n) ⦃d t⦄ (i : d + r n ≤ t) (j : d + r m ≤ t) (x : (X.F n).slot K d),
    ((Y.goes h).map K t).f (((f n).map i).f x)
      = ((f m).map j).f (((X.goes h).map K d).f x)

namespace Sync
variable {r : ℕ → D} {f : ∀ n, Op (X.F n) (Y.F n) K (r n)}
    (hf : X.Sync Y K f)
include hf

theorem cut (s : K ⊆ L) : X.Sync Y L (fun n ↦ (f n).cut s) := by
  intro m n h d t i j x
  obtain ⟨x, rfl⟩ := (X.F n).res_surj s d x
  rw [Op.cut_res_apply, (Y.goes h).map_res, (X.goes h).map_res, Op.cut_res_apply,
    hf h i j]

end Sync

/-- Taut operators at all precisions. -/
abbrev Roll (X Y : Warp R D) (e : ℝ →+o D) := ∀ n, Taut (X.F n) (Y.F n) e

namespace Roll

/-- Taut operators commute with down. -/
def OK (f : X.Roll Y e) : Prop :=
  ∀ ⦃m n⦄ (h : m ≤ n) ⦃a : ℝ⦄ (ha : 0 ≤ a) (d : D) (x : (X.F n).slot {e a} d),
    ((Y.goes h).map _ d).f ((((f n).op a ha).diag d).f x)
      = (((f m).op a ha).diag d).f (((X.goes h).map _ d).f x)

variable {f : X.Roll Y e} {a : ℝ}

theorem OK.restrict (hf : f.OK) (h : m ≤ n) (ha : 0 ≤ a)
    (i : (Y.F n).Covers {e a} K) (j : (Y.F m).Covers {e a} K)
    (d : D) (x : (X.F n).slot K d) :
    ((Y.goes h).map K d).f (((((f n).op a ha).restrict i).diag d).f x)
      = ((((f m).op a ha).restrict j).diag d).f (((X.goes h).map K d).f x) := by
  obtain ⟨x, rfl⟩ := (X.F n).rf_surj _ _ x
  rw [Op.diag, Op.diag, Op.restrict_rf_apply, (X.goes h).map_rf, Op.restrict_rf_apply,
    Covers.map, (Y.goes h).map_to (i.to d) (j.to d), ← Op.diag, hf h ha]
  rfl

theorem OK.cut (hf : f.OK) (h : m ≤ n) (ha : 0 ≤ a)
    (d : D) (x : (X.F n).slot (insert (e a) K) d) :
    ((Y.goes h).map _ d).f ((((f n).cut K a ha).diag d).f x)
      = (((f m).cut K a ha).diag d).f (((X.goes h).map _ d).f x) :=
  hf.restrict h ha _ _ d x

end Roll

abbrev Probe (X Y : Warp R D) (e : ℝ →+o D) (b : ℕ → ℝ) :=
  ∀ n, Fabric.Probe (X.F n) (Y.F n) e (b n)

namespace Probe

abbrev dec (w : X.Probe Y e b) : Y.Roll X e := fun n ↦ (w n).dec
abbrev enc (w : X.Probe Y e b) : X.Roll Y e := fun n ↦ (w n).enc

structure OK (w : X.Probe Y e b) : Prop where
  good (n : ℕ) : (w n).OK
  pos (n : ℕ) : (X.F n).Pos → (Y.F n).Pos
  peek : Y.Sync X ∅ (fun n ↦ (w n).peek)
  veil : X.Sync Y ∅ (fun n ↦ (w n).veil)
  dec : w.dec.OK

namespace OK
variable {w : X.Probe Y e b} (s : w.OK)
include s

theorem peekAt (K) : Y.Sync X K (fun n ↦ (w n).peekAt K) :=
  s.peek.cut (Set.empty_subset K)

theorem veilAt (K) : X.Sync Y K (fun n ↦ (w n).veilAt K) :=
  s.veil.cut (Set.empty_subset K)

theorem enc : w.enc.OK := by
  intro m n h a ha d x
  have iv (n) (x : (X.F n).slot {e a} d) :
      (((w.dec n).op a ha).diag d).f ((((w.enc n).op a ha).diag d).f x) = x := by
    have iv : (w.dec n).comp (w.enc n) = Taut.id _ _ := (s.good n).dec_enc
    rw [← LinearMap.comp_apply, ← Hom.comp_f, ← Taut.comp_op_diag, iv]
    simp [Taut.id]
  have inj : LeftInverse (((w.enc m).op a ha).diag d).f (((w.dec m).op a ha).diag d).f := by
    have iv : (w.enc m).comp (w.dec m) = Taut.id _ _ := (s.good m).enc_dec
    intro y
    rw [← LinearMap.comp_apply, ← Hom.comp_f, ← Taut.comp_op_diag, iv]
    simp [Taut.id]
  apply inj.injective
  rw [iv, ← s.dec h ha, iv]

end OK
end Probe

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp

