module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcRescale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLift

-- internal

/-!
# Subpower choices

Countably many quantities subpower in K are still subpower in some slower
scale. Thus we can take e.g. a width that is much smaller than all
our previous widths, while not costing any powers.

`Ep.fast i` is a choice of such a scale, using outer parameter stage i;
it can tend to infinity *fast* compared with previous subpower quantities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section

section

open Epoch

-- Interpret each request as countably many sequences.

private abbrev Req := ℕ → ℕ → ℝ
private def seq (t : Req) (k : ℕ) : ℋ ℝ := t k Cur.n

private theorem pick (x : Raw) :
    ∃ L : Scale, K.Bd 0 L.val ∧
      ∀ t ∈ x.1.2, ∀ k, K.Bd 0 (seq t k) → L.Bd 0 (seq t k) := /-impl-/ by
  obtain ⟨L, h, g⟩ := K.exists_slower (fun i : x.1.2 × ℕ => seq i.1 i.2)
  exact ⟨L, h, fun t ht k => g (⟨t, ht⟩, k)⟩

public def fast [Epoch] (i : ℕ) : Scale := (pick (raw i)).choose

public theorem fast_bd [Epoch] (i : ℕ) : K.Bd 0 (fast i).val :=
  (pick (raw i)).choose_spec.1

public theorem early_fast {i j : ℕ} (h : i < j) : Early j (fast i) :=
  fun _ _ r => congrArg (fun x => (pick x).choose) (r _ h)

public theorem fast_dominates_many {i : ℕ} {s : [Epoch] → ℕ → ℋ ℝ} (h : Early i s) :
    Usually (∀ k, K.Bd 0 (s k) → (fast i).Bd 0 (s k)) := by
  let encode (v : ℕ → ℋ ℝ) : Req := fun k n => @v k ⟨n⟩
  have g : Early i (fun [e : Epoch] => ((0, {encode s}) : Bounds)) :=
    h.map (fun v => (0, {encode v}))
  refine g.dominates.usually.mono fun hx k => ?_
  have mem : encode s ∈ (raw i).1.2 := hx.2 (Finset.mem_singleton_self _)
  exact (pick (raw i)).choose_spec.2 _ mem k

public theorem fast_dominates {i : ℕ} {x : [Epoch] → ℋ ℝ} (h : Early i (@x)) :
    Usually (K.Bd 0 x → (fast i).Bd 0 x) :=
  (fast_dominates_many (h.map (fun (x : ℋ ℝ) (_ : ℕ) => @x))).mono fun g => g 0

end

/-! ### Converting H powers to K powers -/

public section

variable [Epoch]

private theorem KH : K.Powers a H := ⟨a_pos, rfl⟩

theorem H_pow [Cur] (b : ℝ) : H.val ^ b = K.val ^ (a * b) :=
  KH.pow b

variable {E : ℋ (Type*)} [∀ [Cur], Norm E]
variable {b : ℝ} {x : ℋ E} {y : ℋ ℝ}

theorem H_bd : H.Bd b x ↔ K.Bd (a * b) x :=
  KH.bd

theorem H_lo : H.Lo b x ↔ K.Lo (a * b) x :=
  KH.lo

theorem H_mag : H.Mag b x ↔ K.Mag (a * b) x :=
  KH.mag

theorem H_modt : H.Modt x ↔ K.Modt x :=
  KH.modt

theorem H_negl : H.Negl x ↔ K.Negl x :=
  KH.negl

theorem H_dom : H.g.Dom x y ↔ K.g.Dom x y :=
  KH.dom

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
