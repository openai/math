module

public import OAI.NumberTheory.Langlands.BlochKato.TP.IPCStir
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Boarded
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Tuned

/-!
# Tuning across the dust bridge
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust
open Studio DC Function

section
variable {R D : Type} [Ring R] [PartialOrder D] [AddCommGroup D]
  {G : Fabric R D} {a b : D}

theorem piece_crt {p} (h : (G.bite ⊥ p).CRT a b) : (G.piece p).CRT a b := by
  let f : (G.piece p).A →ₗ[R] (G.bite ⊥ p).A := ((⊥ : G.A.Sub).cut p).f
  have inj : Injective f := bite_zero_inj ..
  refine ⟨h.left, h.right, fun d => ?_, fun d => ?_⟩
  · apply Sub.space_injective
    apply Submodule.map_injective_of_injective inj
    rw [Sub.inf_space, Submodule.map_inf f inj]
    exact congrArg Sub.space (h.inf d)
  · apply Sub.space_injective
    apply Submodule.map_injective_of_injective inj
    rw [Sub.sup_space, Submodule.map_sup]
    exact congrArg Sub.space (h.sup d)

end

variable {R : Type} [Ring R]
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : Batch} {F : Fabric R (HD I K)}
variable {a : Dust F} {s : F.Spin}

/-- If the original is tuned and all test objects have CRT for disjoint
marks, both the bridge and X are tuned. -/
theorem Stir.tuned (h : a.Stir s) (hs : s.Tuned) {Use} (b : a.Boarded Use)
    (hc : ∀ G, Use G → ∀ (u v : HP I K) (j : ℕ), u ⊓ v = 0 →
      G.CRT (mark j u) (mark j v)) :
    h.spinBridge.Tuned ∧ h.spinX.Tuned := by
  have pt : h.spinPost.Tuned := hs.sub a.prior (fun _ => rfl) h.prior
  have pc (u v : HP I K) (j) (e : u ⊓ v = 0) :
      a.post.CRT (mark j u) (mark j v) :=
    piece_crt (hc _ (b.bites b.bot (b.cloud _) bot_le) u v j e)
  constructor
  · exact pt.quotient a.gate (fun _ => rfl) h.gate (fun u v j e =>
      ⟨pc u v j e, hc _ b.bridge_use u v j e⟩)
  · let q : a.post.A ⟶d a.X.A := (a.b 1).cut (a.b topCut)
    refine pt.quotient q (fun _ => rfl) (fun m x => ?_) (fun u v j e =>
      ⟨pc u v j e, hc _ b.X_use u v j e⟩)
    have eq (x) : q.f x = h.toOK.pass.f (a.gate.f x) := (h.toOK.pass_cut x).symm
    rw [eq, eq, h.gate, h.pass]

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust
