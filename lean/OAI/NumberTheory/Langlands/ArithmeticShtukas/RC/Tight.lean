module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Laws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
public import OAI.NumberTheory.Langlands.WireModel

/-! No new cuts in zero axes, by degree-zero characterization. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  [laws : T.ProductLaws] {J : Type} [Finite J] [IsEmpty J]

private theorem tight' {X} (p : (T.prod J).pred X) :
    ∃ U : Sb X, (T.prod J).map U.incl ⊤ = p := by
  let e : J ↪ Unit := ⟨fun _ => (), fun a => isEmptyElim a⟩
  obtain ⟨q,hq⟩ := laws.axis_singleton () (T.reindex e p)
  have dz : T.d () (T.axis () q) = 0 := by
    rw [hq]
    apply (laws.d_eq_zero _ _).mpr
    exact (laws.reindex_iff _ _).mp ⟨p,rfl⟩ () (by rintro ⟨j,_⟩; exact isEmptyElim j)
  rw [laws.d_axis] at dz
  obtain ⟨U,hU⟩ := (B.R.exists_sub_nGen_iff X q.val).mpr dz
  refine ⟨U, (T.reindex e).injective ?_⟩
  rw [(T.reindex e).app_map, (T.reindex e).app_top, ← hq,
    ← (T.axis ()).app_top, ← (T.axis ()).app_map]
  apply congrArg
  apply T.D.sub.incl.injective
  rw [T.D.sub.incl.app_map, T.D.sub.incl.app_top]
  change (B.R.nGen.map _).push ⊤ = q.val
  rw [Mor.push_top]
  exact hU

theorem tight (m : (T.prod J).Model) {X} :
    Function.Surjective (m.wire.sub (X := X)) := by
  intro p
  obtain ⟨U,hU⟩ := tight' (m.read p)
  refine ⟨U, m.read.injective ?_⟩
  rw [← hU, ← m.read.app_top, ← m.read.app_map]
  apply congrArg
  change _ = (m.wire.map _).push ⊤
  rw [Mor.push_top]; rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
