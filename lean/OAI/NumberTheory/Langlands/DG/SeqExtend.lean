module

public import OAI.NumberTheory.Langlands.DG.Exact
public import OAI.NumberTheory.Langlands.DG.SeqRealize

/-!
# Extension out of presentation localizations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.seq

open CategoryTheory Limits

variable {R D T : DGCat.{0}} {P : Diag seq R → Prop} {j : Enh R D}

lemma IsColim.zero_iff {D : DGCat} [Stable D] {X Y : Diag seq D} {u : X ⟶ Y}
    (h : IsColim u) : IsZero (Y.ob 0) ↔ IsNull X := by
  constructor
  · intro z Z hz f
    obtain ⟨g,rfl⟩ := (h.universal _ hz).2 f
    have : g = 0 := (h.isConst.bijective_zero _).1 (z.eq_of_src ..)
    rw [this]; exact comp_zero
  · intro n
    have e : 𝟙 Y = 0 := by
      apply (h.universal _ h.isConst).1
      change u ≫ 𝟙 _ = u ≫ 0
      rw [comp_zero, n _ h.isConst (u ≫ _)]
    rw [IsZero.iff_id_eq_zero, ← atV_id, e, atV_zero]

/-- Kernel to quotient by on scripts. -/
def NullKernel (P : Diag seq R → Prop) (j : Enh R D) : (Scripts P).Obj → Prop :=
  fun x => IsNull (j.comp x.1)

variable [Stable D]

lemma ScriptCone.kernel (c : ScriptCone P j) (x : (Scripts P).Obj) :
    IsZero (c.apex.h.obj x) ↔ NullKernel P j x := (c.colim x).zero_iff

lemma Admits.cone (h : Admits P j) : Nonempty (ScriptCone P j) := by
  obtain ⟨Y,u,k⟩ := exists_colim_vertices (perform P j) (fun i => by
    rw [perform_ob]; exact h i.1 i.2)
  exact ⟨⟨Y,u,k⟩⟩

variable [Stable R]

theorem Presents.fractions (h : Presents P j) :
    ∃ c : ScriptCone P j, Fractions (NullKernel P j) c.apex.h := by
  obtain ⟨c,r,e⟩ := h.cone
  have : Stable (Scripts P) := (seq ⤇ R).stable_full h.stable
  exact ⟨c,r.fractions c.apex.exact c.kernel e⟩

theorem ScriptCone.up [Stable T] (c : ScriptCone P j)
    (hp : ∀ n X, Stops n X → P X)
    (v : IsVerdier (NullKernel P j) c.apex) :
    ScriptUP P j T where
  extend F a b := by
    obtain ⟨d⟩ := a.cone
    obtain ⟨G,⟨e⟩⟩ := v.desc d.apex (fun x n => (d.kernel x).mpr (b x.1 x.2 n))
    exact ⟨G,c.extends_of_descends hp d G e⟩
  bijective := by
    have := v.full T
    have := v.faithful T
    exact c.bijective (enter_exists hp).some

end OAI.NumberTheory.Langlands.DG.seq
