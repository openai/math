module

public import OAI.NumberTheory.Langlands.Base.TransportAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ScalarAssembly.Scalar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Forge

/-!
# The assembly grid for Torch

Follows Mixed.staticAssembly.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter ArithmeticIntersections First Mixed Arith ScalarAssembly

variable {μ : Type} [Finite μ] {g : ℕ} {T : PlaceTower} {M : Machine (Toric.Axis.frame g) T}
  {e : μ ≃ Fin g} {a : Toric.Axis.Vec g} {W : (Toric.Axis.frame g).Width}
  {B : Base} [B.Valid]

private lemma avg (H : Hearth B M e a) (i : I) : ∃ d : Avg B.R (cell i), d.Valid := by
  obtain ⟨t, ht⟩ := Fold.exists_bijective (cell i)
  let r := (1:ℝ) / Nat.card (cell i)
  have hr : 0 < r := one_div_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)
  obtain ⟨V, eq⟩ : ∃ V : (Toric.Axis.frame g).Width, V.w = r :=
    ⟨_, OrdFrame.width_w hr.le⟩
  obtain ⟨x, hx, _⟩ := H.prepare 0 V (eq.symm ▸ hr)
  exact ⟨⟨t, ht, x.X⟩, hx.works.neutral, hx.works.rank.trans ((one_mul _).trans eq)⟩

theorem casting [Avg.HubAPI] [Agg.API] [HubTransferAPI] [Base.HaveHome]
    (H : Hearth B M e a) (ha : Toric.Axis.Pos a) (hw : 0 < W.w)
    (good : Palettes.Good B.pal Set.univ)
    (D : ∀ n, Display M e (T.K n) a W) (p : ℕ → Repair μ)
    (fast : RepairFast T.K (fun n => (D n).reel) p) :
    ∃ (A : Agg U (fun _ => B.R) B.R cell) (s : Splice (fun _ => B.R) cell),
      (A.spindle s).Valid B.pal Set.univ 1 ∧
      ∃ y, Forge B (fun i => i.1.2) D p A (s.grid W.w) y := by
  obtain ⟨home⟩ := B.nonempty_home U small
  choose d hd using avg H
  let A := Agg.mk (R := fun _ => B.R) home.p d
  let k (i : I) := i.1.2
  have ready : Palettes.Ready B.pal Set.univ := ⟨trivial, fun h => good.spec h⟩
  have asm : A.CanAssemble (fun _ => B.pal) (fun i => Set.Iic (T.K (k i))) B.pal Set.univ := by
    apply Agg.canAssemble ⟨hd, fun _ => inferInstance⟩
    exact {
      src i := ⟨Set.mem_Iic.mpr bot_le, fun _ => ready.spec trivial⟩
      also _ := ready
      tgt := ready
      fields := fun _ => ((climb T).comp cofinal').eventually (eventually_ge_atTop _)
      place := fun _ v => ⟨home.place _ (.finite v)⟩
    }
  have root (i : I) :
      ∃ x : Hub B.R, x.Rooted B.pal (Set.Iic (T.K (k i))) 1 (width i) ∧
        ∀ j, Hop (width i) W.w j → ∃ c, Ember B (k i) (D _) (x.child j) c := by
    obtain ⟨V, eq⟩ : ∃ V : (Toric.Axis.frame g).Width, V.w = width i :=
      ⟨_, OrdFrame.width_w (width_pos i).le⟩
    obtain ⟨x, hx, ok⟩ := H.prepare (k i) V (eq.symm ▸ width_pos i)
    rw [← eq]
    exact ⟨x, hx, ok W hw (D _)⟩
  choose x hx ok using root
  have valid := splice_valid (x := x) zero_lt_one (.of_forall hx)
  have inc (i j) : Nonempty (Cartridge μ ((x i).child j).X.Cutᵒᵈ) :=
    ⟨⟨fun _ _ => 0, fun _ => 0⟩⟩
  choose! c hc using ok
  refine ⟨A, splice x, asm.spindle valid, fun i j => c i (index W.w i j),
    cofinal', H.full, ha, good, fast, asm, valid.works hw.le, ?_⟩
  exact (index_hop hw.le).mono fun i hi j => hc i _ (hi j)

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
