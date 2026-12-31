module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Discard
public import Mathlib.Order.Hom.CompleteLattice

/-!
# Homogeneous probes and regularization

A homogeneous finite-join-preserving probe need not preserve infinite joins.
The right adjoint formula after ideal closure defines a regularization preserving
all joins and still testable after discard. We use this for padded seam readers
obtained by decreasing limits.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section

structure Probe (B : Bouquet) (d : Width) where
  run : B.Crown → B.Crown
  bot : run ⊥ = ⊥
  sup (x y) : run (x ⊔ y) = run x ⊔ run y
  homogeneous : Homogeneous run d

variable {B : Bouquet} {d : Width}

instance : CoeFun (Probe B d) (fun _ => B.Crown → B.Crown) := ⟨Probe.run⟩

namespace Probe

variable (F : Probe B d)

attribute [simp] Probe.bot Probe.sup

theorem mono : Monotone F := by
  intro x y h; rw [← sup_eq_right, ← F.sup, sup_eq_right.mpr h]

/-- Supremum of the ideal satisfying the bound `y`. -/
def pre (y) := ⨆ z : {z // F z ≤ y}, z.val

theorem le_pre {x y} (h : F x ≤ y) : x ≤ F.pre y :=
  le_iSup (fun z : {z // F z ≤ y} => z.val) ⟨x,h⟩

theorem pre_mono : Monotone F.pre :=
  fun _ _ h => iSup_le fun z => F.le_pre (z.property.trans h)

theorem le_pre_iff (x y) : x ≤ F.pre y ↔ Discard x (fun z => F z ≤ y) := by
  refine ⟨fun h => ?_, fun k => k.test_le (fun _ _ => F.le_pre)⟩
  have : Nonempty {z // F z ≤ y} := ⟨⟨⊥, by simp⟩⟩
  refine Discard.of_directed ?_ h fun z => (F.mono inf_le_right).trans z.property
  intro z t
  refine ⟨⟨z.val ⊔ t.val, ?_⟩, le_sup_left, le_sup_right⟩
  rw [F.sup]
  exact sup_le z.property t.property

/-- `pre` is a genuine right adjoint. The proof uses variation with cost =
output rank at a single width. -/
theorem gc : GaloisConnection (fun x => ⨅ y, ⨅ (_ : x ≤ F.pre y), y) F.pre := by
  intro x y
  refine ⟨fun h => ?_, fun h => iInf₂_le y h⟩
  rw [le_pre_iff]
  intro w ε hε
  let v := w+d
  let cost z := rk (F z v)
  obtain ⟨z,hz,hg,stable⟩ := Discard.variation cost (fun _ => rk_nonneg _)
    (fun _ _ h => rk_mono (F.mono h v)) (spot w x) w ε hε
  rw [spot_at] at hg
  have hz' := hz.trans (spot_le _ _)
  refine ⟨z,hz',le_trans ?_ h,hg⟩
  refine le_iInf₂ fun t ht => ?_
  rw [(F.homogeneous ((here_spot ..).mono hz)).le_iff, ← inf_eq_left]
  apply eq_of_le_of_rk_ge inf_le_left
  refine stable _ (((F.le_pre_iff ..).mp (hz'.trans ht)).mono ?_)
  exact fun _ k₁ k₂ => rk_mono (le_inf (F.mono k₁ v) (k₂ v))

/-- Largest arbitrary-join-preserving map bounded by the probe. -/
def reg : sSupHom B.Crown B.Crown where
  toFun x := ⨅ y, ⨅ (_ : x ≤ F.pre y), y
  map_sSup' _ := by rw [sSup_image]; exact F.gc.l_sSup

theorem reg_test (x y) : F.reg x ≤ y ↔ Discard x (fun z => F z ≤ y) :=
  (F.gc x y).trans (F.le_pre_iff ..)

theorem reg_le (x) : F.reg x ≤ F x :=
  (F.reg_test ..).mpr (.exact_of le_rfl)

theorem reg_mono : Monotone F.reg := OrderHomClass.mono _

theorem reg_homogeneous : Homogeneous F.reg d :=
  F.homogeneous.mono F.reg_le

theorem discard_reg (x) : Discard x (fun z => F z ≤ F.reg x) :=
  (F.reg_test ..).mp le_rfl

theorem le_reg (f : B.Crown → B.Crown) {g} (h : GaloisConnection f g)
    (k : f ≤ F) (x) : f x ≤ F.reg x :=
  (h ..).mpr ((F.discard_reg x).test_le fun z _ hz => (h ..).mp ((k z).trans hz))

/-- Compatibility with range-exact shifts (also width-preserving symmetries). -/
theorem reg_comm {f g : B.Crown → B.Crown} (hfg : GaloisConnection f g)
    (range : ∀ x y, y ≤ f x → ∃ z ≤ x, f z = y)
    (e) (hgap : ∀ x z w, gap (f x (w+e)) (f z (w+e)) = gap (x w) (z w))
    (comm : ∀ z, F (f z) = f (F z)) (x) :
    F.reg (f x) = f (F.reg x) := by
  apply eq_of_forall_ge_iff
  intro y
  rw [hfg, F.reg_test, F.reg_test]
  constructor
  · intro h w ε hε
    obtain ⟨t,ht,hF,hg⟩ := h (w+e) ε hε
    obtain ⟨z,hz,rfl⟩ := range _ _ ht
    rw [comm, hfg] at hF
    rw [hgap] at hg
    exact ⟨z,hz,hF,hg⟩
  · intro h w ε hε
    obtain ⟨z,hz,hF,hg⟩ := h (w-e) ε hε
    refine ⟨f z, hfg.monotone_l hz, by change F (f z) ≤ y; rw [comm, hfg]; exact hF, ?_⟩
    rw [← sub_add_cancel w e, hgap]
    exact hg

end Probe

end OAI.NumberTheory.Langlands.BlochKato.Square
