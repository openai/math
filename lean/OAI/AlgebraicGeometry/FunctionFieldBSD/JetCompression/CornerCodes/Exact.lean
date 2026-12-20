module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.CornerCodes.Code
public import OAI.NumberTheory.Transcendence.Geo.QC.Cohom

/-!
# Exact sequences of geometric codes
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.ModSh.ShortExact

variable {S : Site} {R : RingSh S} {M L R' : ModSh R} {u : L.Hom M} {v : M.Hom R'}

theorem inj_on_sections (h : ShortExact u v) : Function.Injective u.sections := by
  intro a b e
  ext p _
  exact h.inj p (congrArg (fun s : M.Sections => s p ()) e)

theorem exact_on_sections (h : ShortExact u v) : Function.Exact u.sections v.sections := by
  intro s
  rw [← map_eq_zero_iff R'.hZero R'.hZero.injective, ← v.H_hZero, h.les.mid]
  change (∃ x, _ = _) ↔ ∃ y, u.sections y = s
  rw [L.hZero.surjective.exists]
  exact exists_congr fun x => by rw [u.H_hZero, M.hZero.injective.eq_iff]

end OAI.NumberTheory.Transcendence.ModSh.ShortExact

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier.Node

open Coding

variable {k : Type} [Field k] {d : ℕ} {X : Scheme.{0}}
  {N : Node k d X} {L M R : X.Mod} {u : L.Hom M} {v : M.Hom R}

/-- Sheaves for which code formation preserves exact sequences. -/
structure Suitable (N : Node k d X) (M : X.Mod) : Prop where
  acyclic : M.Acyclic
  regular (i : Coding.Site d) : IsSMulRegular (M (N.point i)) (N.spot i).t

theorem Suitable.mid (hl : N.Suitable L) (hr : N.Suitable R) (h : ModSh.ShortExact u v) :
    N.Suitable M :=
  ⟨h.acyclic_mid hl.acyclic hr.acyclic, fun i =>
    isSMulRegular_of_range_eq_ker (h.inj (N.point i)) (h.exact _).linearMap_ker_eq.symm
      (hl.regular i) (hr.regular i)⟩

theorem ext_suitable (q : Setup d) (hl : N.Suitable L) (hr : N.Suitable R)
    (h : ModSh.ShortExact u v) :
    (N.code q L).Ext (N.code q M) (N.code q R) := by
  refine ⟨N.map q u, N.map q v, ⟨h.inj_on_sections, h.surjective_sections hl.acyclic, ?_⟩,
    fun i => (N.spot i).short q.B (u _) (v _) (h.inj _) (h.surj _) (h.exact _) (hr.regular i)⟩
  apply Function.Exact.linearMap_ker_eq
  exact h.exact_on_sections

end OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier.Node
