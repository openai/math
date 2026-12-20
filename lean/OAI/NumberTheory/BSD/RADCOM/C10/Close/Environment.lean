module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Wire
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.ExtLaw
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Flat
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Prog

/-!
# Exterior pack limit

With a cursor filter, generic coefficient harness and
flattening certificate fixed, build compatible packs on
all final coefficient links that are pack limits through
**any** good coefficient wire.
-/

@[expose] public noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Sheet Diag Filter Topology

namespace Close

variable [UPTheory]
  {κ : Type} {U : Ultrafilter κ}
  {I : Type 1} {A : Ultrafilter (I × ℕ)}
  {W V D E : Coh} [W.Here] [V.Here] [D.Here] [E.Here]
  {F : W.Strong V}
  {L : Joint U V D}
  {K : Joint A D E}
  {L' : Joint (fubiniOn A (fun _ => U) Prod.mk) V E}
  {s : Kit}
  {Φ : s.N.Map D.G} [Φ.PP] [Φ.Sym]
  {Ψ : s.N.Map E.G} [Ψ.PP] [Ψ.Sym]
  {ext : Φ.Link → Pack F L}
  {ext' : Ψ.Link → Pack F L'}
  {t : Harness Φ K.g Ψ}
  {ν : Coh.Limit.Flatten Prod.mk (fun _ => V) (fun _ => L) K L'}

/-- Cursor filter hypotheses; find a fixed program touching
any large set at arbitrarily high refinements. -/
structure Cursor [Preorder I] (A : Ultrafilter (I × ℕ)) : Prop where
  advance : Tendsto (@Prod.fst I ℕ) A atTop
  refine : Tendsto (@Prod.snd I ℕ) A atTop
  focus (i : I) {P : I × ℕ → Prop} :
    (∀ᶠ q in A, P q) → ∃ j, i ≤ j ∧ ∃ᶠ k in atTop, P (j,k)

section
variable (ν t ext ext')

/-- Compatible limiting exterior packs. -/
structure Wired : Prop where
  nl (y) : (ext y).NL
  law : ExtLaw ext'
  flat {y : Ψ.Link} {w : CoeffWire Φ K.g y} :
    t.Good w → Pack.Flat ν (fun _ => ext w.row) w.col (ext' y)

end

omit [UPTheory] in
theorem exists_cursor (I : Type 1) [Preorder I] [Nonempty I] [IsDirectedOrder I] :
    ∃ A : Ultrafilter (I × ℕ), FreeUl A ∧ Cursor A := by
  let A := fubiniUl (Ultrafilter.of (atTop (α := I)))
    (fun _ => Ultrafilter.of (atTop (α := ℕ)))
  have hs : Tendsto (@Prod.snd I ℕ) A atTop := fun _ ht =>
    fubiniUl.eventually.mpr (Eventually.of_forall fun _ => Ultrafilter.of_le _ ht)
  refine ⟨A, ⟨_,hs⟩, fubiniUl.tendsto_fst.mono_right (Ultrafilter.of_le _), hs, ?_⟩
  intro i P hp
  obtain ⟨j,hj,hk⟩ := (((eventually_ge_atTop i).filter_mono (Ultrafilter.of_le _)).and
    (fubiniUl.eventually.mp hp)).exists
  exact ⟨j,hj,hk.frequently.filter_mono (Ultrafilter.of_le _)⟩


variable [FreeUl A] [FreeUl U] [FreeUl (fubiniOn A (fun _ => U) Prod.mk)]
  [Pack.Theory.{0}] [Pack.Theory.{1}] [FlatTheory.{1,0,1}]

variable (t ν)

theorem exists_wired (he : ExtLaw ext) : ∃ ext', Wired ext ext' t ν := by
  let fits {y : Ψ.Link} (w : CoeffWire Φ K.g y) (P : Pack F L') :=
    Pack.Flat ν (fun _ => ext w.row) w.col P
  have ex {y} (w : CoeffWire Φ K.g y) : ∃ P, fits w P ∧ P.NL :=
    ⟨_, Pack.flatten_nl ν (.of_forall fun _ => he.nl _) (.of_forall fun _ => he.base _)⟩
  have graph {y z} {w : CoeffWire Φ K.g y} {v : CoeffWire Φ K.g z} {P Q}
      (hw : t.Good w) (hv : t.Good v) (h : fits w P) (k : fits v Q)
      {f} (hf : f :ₒ y.src ⟶ z.src) : P.Graph Q (y.arr z f) :=
    Pack.Flat.graph h k (t.arr hw hv hf) (.of_forall fun _ => he.graph _ _ hf)
  choose w hw using t.total
  choose ext' hfit hnl using fun y => ex (w y)
  have base (y) : (ext' y).base = y.tgt := (hfit y).base
  have same {y} {v : CoeffWire Φ K.g y} {P}
      (hv : t.Good v) (k : fits v P) : (ext' y).Same P := by
    apply Pack.Same.of_graph <;> rw [base, ← y.arr_id]
    · exact graph (hw y) hv (hfit y) k (by wt)
    · exact graph hv (hw y) k (hfit y) (by wt)
  have sameOp {y} {v : CoeffWire Φ K.g y} {p : Pack F L} {P : Pack F L'}
      (hv : t.Good v) (hp : (ext v.row).Same p)
      (H : Pack.Flat ν (fun _ => p) v.col P) : (ext' y).Same P :=
    same hv (H.congr (.of_forall fun _ => hp.symm) (.refl _))
  refine ⟨ext', he.nl, ?_, ?_⟩
  · exact {
      nl := hnl
      base := base
      graph := fun y z => graph (hw y) (hw z) (hfit y) (hfit z)
      zero := sameOp t.zero he.zero Pack.Flat.zero
      one := sameOp t.one he.one Pack.Flat.one
      plus := fun y z => sameOp (t.plus (hw y) (hw z)) (he.plus (w y).row (w z).row)
        (Pack.Flat.plus (hfit y) (hfit z))
      mul := fun y z => sameOp (t.mul (hw y) (hw z)) (he.mul (w y).row (w z).row)
        (Pack.Flat.mul (hfit y) (hfit z))
    }
  · intro y v hv
    obtain ⟨P,hP,-⟩ := ex v
    exact Pack.Flat.congr hP (.of_forall fun _ => .refl _) (same hv hP).symm

end Close

end OAI.NumberTheory.BSD.RADCOM.C10
