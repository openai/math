module
public import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Base
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Pens

/-!
# Approximate penalties on visible cuts by realized penalties
-/

@[expose] public noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Filter Topology OAI.NumberTheory.HeckeWeil.AR

variable {s : Kit} {Ω : Samples} {C D : Type} {a : D → C}
  {L : Type*} [ValLat L] [OrderBot L] [TopologicalSpace L] [FirstCountableTopology L]
  {r : Run s Ω a L} {R : Reading D L} {host : L}

theorem Run.Base.approx_pens (hr : r.Base R host) {ι : Type*} [Finite ι]
    {p : Pens ι L} (hp : ∀ i, R.Visible (p.tgt i)) :
    ∃ k : ℕ → r.Idx, ∃ q : ∀ n, Pens ι (r.stage (k n)).Tpl,
      (∀ n, (q n).w = p.w) ∧
      Tendsto (fun n => (q n).map (r.eval (k n))) atTop (𝓝 p) := by
  choose x hx ht using fun i => mem_closure_iff_seq_limit.mp (hr.dense (hp i))
  choose j T hT using show ∀ i n, r.Realized (x i n) from hx
  choose k hk using fun n => hr.directed_finite (fun i => j i n)
  choose e he using hk
  refine ⟨k, fun n => ⟨p.w, fun i => (e n i).lift (T i n)⟩, fun _ => rfl,
    Pens.tendsto_iff.mpr ⟨tendsto_const_nhds, tendsto_pi_nhds.mpr fun i => ?_⟩⟩
  exact (ht i).congr fun n => ((he n i _).trans (hT i n)).symm

end OAI.NumberTheory.BSD.RADCOM.C10
