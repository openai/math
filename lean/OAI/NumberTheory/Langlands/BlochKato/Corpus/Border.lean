module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Coeff.Corner
public import OAI.NumberTheory.Langlands.BlochKato.Foundations
public import OAI.NumberTheory.Langlands.BlochKato.Section.External.ExternalExact
public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Part

/-!
# Coefficient-window seam
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Corpus

open Section Sheets Coeff Square ArithmeticIntersections.Packet
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
variable [Scene F] {S : Space} {ι : Type} {A : Slots G ι S}
local notation "E" => (S.pred Mat.one)ᵒᵈ
variable (V : Viewer A F)

/-- Embedding the unit coefficient lattice. The sample formula says each
external cut really samples as a constant packet coefficient in *any*
denominator. Use with `Viewer.Grounded`. -/
structure Foil : Prop where
  glass : ∃ g : Glass F E, g.inc = V.ext.inc
  supports (s) (x : E) : Supports s x ↔ Supports s (V.ext.inc x)
  sample {P} {x : S.pred Mat.one} (h : Apart P x) (p) :
    V.sampleAt p P (V.ext.inc (OrderDual.toDual x)) =
      (P.box A).hi.tensor (Cut.place (.single 0) x) ⊔ (P.box A).lo

/-- On an external coefficient interval we have the corresponding valid
family with clipped scalar, unit-normalized lengths, and a glass on the
interval of coefficients. The denominator clip formula for lengths lets
one sample window data directly by `Viewer.Grounded`: use representatives
`x.val`, precisely between the endpoint cuts. -/
structure Border {a b : E} (ne : a < b) (W : Window F) : Prop where
  lo : W.lo = V.ext.inc a
  hi : W.hi = V.ext.inc b
  factor : W.factor = (rk b - rk a)⁻¹
  glass : ∃ g : Glass W.fam (Pane ne.le),
    ∀ z, (g.inc z).val = V.ext.inc z.val
  clip (w d) (x y : W.fam) :
    W.fam.ell w (x ⊓ (W.fam.line d).val) (y ⊓ (W.fam.line d).val) =
      ENNReal.ofReal W.factor *
        F.ell w (x.val ⊓ (F.line d).val) (y.val ⊓ (F.line d).val)

private lemma supports (s) (x : E) : Supports s x ↔ Supports s (V.ext.inc x) := by
  constructor
  · intro h g hg
    rw [← V.ext.inc_smul, h g hg]
  · intro h g hg
    exact V.ext.injective ((V.ext.inc_smul ..).trans (h g hg))

private lemma sample {P} {x : S.pred Mat.one} (h : Apart P x) (p) :
    V.sampleAt p P (V.ext.inc (OrderDual.toDual x)) =
      V.eval P (V.ext.inc (OrderDual.toDual x)) := by
  let z := OrderDual.toDual x
  obtain ⟨u,v,hu,hv,hp,hx,dis⟩ := h
  have apart : Apart P (V.ext.inc z) :=
    ⟨u,v,hu,hv,hp,(supports V v z).mp hx,dis⟩
  have sep : Apart P (F.scalar 0) :=
    ⟨u,v,hu,hv,hp,fun g _ => smul_scalar ..,dis⟩
  rw [Viewer.sampleAt, map_inf, Fam.val_line, V.ext.cut, F.cut_scalar, add_neg_cancel,
    V.eval_inf apart sep, V.eval_free, sup_eq_left.mpr (V.has _ _).1]

omit [Scene F] in
private lemma clip (W : Window F) (w d) (x y : W.fam) :
    W.fam.ell w (x ⊓ (W.fam.line d).val) (y ⊓ (W.fam.line d).val) =
      ENNReal.ofReal W.factor *
        F.ell w (x.val ⊓ (F.line d).val) (y.val ⊓ (F.line d).val) := by
  let z := (F.line d).val
  have eqn (x : W.fam) :
      (x ⊓ (W.fam.line d).val).val = x.val ⊓ z ⊔ W.lo := by
    change x.val ⊓ (W.focus z).val = _
    rw [W.val_focus, ← inf_assoc, inf_eq_left.mpr x.hi, sup_comm W.lo,
      ← inf_sup_assoc_of_le _ x.lo]
  change ENNReal.ofReal W.factor *
    F.ell w (x ⊓ (W.fam.line d).val).val (y ⊓ (W.fam.line d).val).val
      = ENNReal.ofReal W.factor * F.ell w (x.val ⊓ z) (y.val ⊓ z)
  rw [eqn, eqn, Gap.sup_diag, ← Gap.trim_inf _ (inf_le_right : x.val ⊓ z ≤ z),
    sup_inf_assoc_of_le _ (inf_le_right : y.val ⊓ z ≤ z),
    sup_eq_left.mpr (inf_le_inf_right _ y.lo)]

variable [F.Sound] [Fam.BasicAPI] [Fam.AxisAPI]

theorem foil (h : F.Localized) : Foil V := by
  have s a := V.ext.supported h a
  have dot a : Dot (V.ext.inc a) (rk a) :=
    ⟨V.ext.ell_free (s a), fun p => V.ext.cut p a⟩
  refine ⟨?_, supports V, fun h p => (sample V h p).trans (V.eval_ext h)⟩
  refine ⟨{
    inc := V.ext.inc
    rep := fun a => (dot a).rep
    regular := fun a => (dot a).regular
    rank := fun a => (dot a).rank
    cut := V.ext.cut
    cost := ?_
  }, rfl⟩
  intro w x q a
  obtain ⟨v,hv,a'⟩ := s a
  have apart : Apart x a :=
    ⟨∅,v,Local.empty,hv,fun g _ => q.fixed (F.ren g), a', (Set.disjoint_empty _).symm⟩
  rw [V.ext.length w q.small apart, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (rk_nonneg _), mul_comm]

theorem border (v : Foil V) (c : Corners F) {a b : E} (ne : a < b) :
    ∃ W, Border V ne W ∧ W.fam.Valid ∧ Nonempty (Corners W.fam) := by
  obtain ⟨g,e⟩ := v.glass
  let W := window g ne
  exact ⟨W,
    ⟨show g.inc a = _ by rw [e], show g.inc b = _ by rw [e], rfl,
      ⟨Coeff.glass g ne, fun z => show g.inc z.val = _ by rw [e]⟩,
      clip W⟩,
    W.valid, ⟨Coeff.corners g ne c⟩⟩

/-- Connect the wire reading of independence (as used e.g. in the tilt theorem)
to actual coefficients. -/
def Connects (S : Space) : Prop :=
  ∃ P : Set Wire → Sheets.Part (S.pred Mat.one)ᵒᵈ, (∀ s x, (P s).has x ↔ Supports s x) ∧
    ∀ s t, Local s → Local t → Disjoint s t → (P s).Connect (P t) (P (s ∪ t))

include V
omit [F.Sound] [Fam.BasicAPI] [Fam.AxisAPI]

theorem connects (h : F.Localized) : Connects S := by
  let P (s) : Sheets.Part E := {
    has := fun x => Supports s (V.ext.inc x)
    empty := fun g _ => by rw [map_bot, smul_eq_ren, map_bot]
    sup := fun hx hy g hg => by
      rw [map_sup, smul_eq_ren, map_sup, ← smul_eq_ren, hx g hg, ← smul_eq_ren, hy g hg]
    inf := fun hx hy g hg => by
      rw [map_inf, smul_eq_ren, map_inf, ← smul_eq_ren, hx g hg, ← smul_eq_ren, hy g hg]
  }
  refine ⟨P, fun s x => (supports V s x).symm, ?_⟩
  intro s t hs ht dj
  refine ⟨fun hx => Supports.mono hx Set.subset_union_left,
    fun hy => Supports.mono hy Set.subset_union_right, ?_⟩
  have rk' x : (F.ell 1 (F.scalar 0 ⊓ V.ext.inc x) ⊥).toReal = rk x := by
    rw [V.ext.ell_free (V.ext.supported h x)]
    simp [vol]
  intro x y hx hy
  have ha : Apart (F.scalar 0 ⊓ V.ext.inc x) y := by
    refine ⟨s,t,hs,ht,fun g hg => ?_,(supports V t y).mpr hy,dj⟩
    rw [smul_eq_ren, map_inf, ← smul_eq_ren, smul_scalar, ← smul_eq_ren, hx g hg]
  rw [← rk' (x ⊓ y), map_inf, ← inf_assoc,
    V.ext.length _ ((F.small_scalar _).mono inf_le_left) ha,
    ENNReal.toReal_mul, rk' x, ENNReal.toReal_ofReal (rk_nonneg _), mul_comm]

end OAI.NumberTheory.Langlands.BlochKato.Corpus
