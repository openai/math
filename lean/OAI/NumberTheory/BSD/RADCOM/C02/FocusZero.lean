module
public import OAI.NumberTheory.HeckeWeil.G.Focus
public import OAI.NumberTheory.HeckeWeil.G.DupBlocks

/-!
# Stage transport: projection from a zero-direction register; Dup
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open AR Tra Filter

namespace Horizon
variable {F : Frame} {A B : F} {W : Web F}

section
variable [CompleteCat W] {H : Horizon W}

/-- No directional change on this register. -/
def Still (H : Horizon W) (A : F) := ∀ t, H.D A t = 0

lemma Still.ten (h : H.Still A) (j : H.Still B) : H.Still (A ▣ B) := by
  intro t
  rw [← H.D_ten, h, j]
  simp

lemma Still.lim (h : H.Still A) (x : W A) :
    Lim (fun _ => x) (H.project x) := by
  refine (H.glim x).congr ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact dist_eq_zero.mp (by rw [dist_flow_self _ _ ht, h]; simp)

lemma Still.dist (h : H.Still A) (x y : W A) :
    dist (H.project x) (H.project y) = dist x y :=
  tendsto_nhds_unique ((h.lim x).dist (h.lim y)) tendsto_const_nhds

end
variable [Lat W] {H : Horizon W}

lemma Still.inf (h : H.Still A) (x y : W A) :
    H.project (x ⊓ y) = H.project x ⊓ H.project y :=
  (h.lim _).eq ((h.lim x).inf (h.lim y)) (fun _ => rfl)

lemma Still.sup (h : H.Still A) (x y : W A) :
    H.project (x ⊔ y) = H.project x ⊔ H.project y :=
  (h.lim _).eq ((h.lim x).sup (h.lim y)) (fun _ => rfl)

lemma Still.mono (h : H.Still A) : Monotone (H.project (A := A)) := by
  intro x y e
  rw [← inf_eq_left, ← h.inf, inf_eq_left.mpr e]

lemma Still.cap (h : H.Still A) {x : W A} {a b : ℝ} (hx : InCap a b x) :
    InCap a b (H.project x) := by
  have l := h.mono hx.1
  have r := h.mono hx.2
  simp only [anchor, project_shift, project_zero] at l r
  exact ⟨l, r⟩
end Horizon

namespace Focus

variable {P : Type} {ν : P → ℝ} {S : Stage ν} (f : Focus S) {A : S.F}

lemma still_gx (h : f.d A = 0) : f.gx.Still A := by
  intro t; change dil t (f.d A) = 0; rw [h, dil_zero]

lemma still_ly (h : f.d A = 0) (v) : (f.ly v).Still A := by
  intro t; rw [← f.R_D, f.still_gx h, S.R_zero]

lemma still_R [TransverseAPI.{1}] (h : f.d A = 0)
    (hd : S.Trimmed) (v : P) (x : S.X A) :
    f.R v (f.gx.project x) = (f.ly v).project (S.R v x) := by
  refine (f.R_one v hd x).eq ((f.still_ly h v).lim _) (fun t => ?_)
  rw [f.still_ly h, flow_zero, S.dir_apply, dil_one]

end OAI.NumberTheory.HeckeWeil.G.Focus

namespace OAI.NumberTheory.HeckeWeil.G.Dup
open AR

variable {F : Frame} [Copies F] {W : Web F} [Lat W] [Blocks W]
  {A : F} (I : Slots)

lemma inject_stack (x : I → W A) :
    inject W (stack I x) = stack I (fun i => inject W (x i)) := by
  exact (rep_inject _ A).split.eq (st I (fun i => rep_inject (x i) _)) (Blocks.stack_ten ..)

lemma inject_mix (g : I.GLQ) (x : W (F.copy I ▣ A)) :
    inject W (mix I g x) = mix I g (inject W x) :=
  (rep_inject _ A).split.eq ((rep_inject x _).split.mix I g) (Blocks.mix_ten ..).symm

end OAI.NumberTheory.HeckeWeil.G.Dup
