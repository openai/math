module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Piece
public import OAI.NumberTheory.Langlands.BlochKato.Square.Viewer

/-!
# Basic properties of the generic and boundary quotients and section families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam

open Filter Topology
open scoped ENNReal
open ENNReal (ofReal)

variable {D : DivSys} (F : Fam D)
open Model

/-- Some landmarks for SW S4–5. In particular `pieces`:
let the absolute family `sect` represent the numerator, across
all denominators. Then its restriction to any top dominating
the model is exactly the numerator prescribed via inflation.
The last fields express the section length as supremum of the lengths
of the denominator pieces. See also `Viewer.Grounded`. -/
structure Foundations : Prop where
  complete : CompleteSpace F.Generic
  ranks : CutOK F.Generic
  dense : DenseRange F.gen
  literal (x y : F) (w) : Tendsto (fun p : D.pr =>
    F.ell w (x ⊓ (F.line p.val).val) (y ⊓ (F.line p.val).val)) atTop (𝓝 (F.ell w x y))
  sup (x y) : F.gen (x ⊔ y) = F.gen x ⊔ F.gen y
  inf (x y) : F.gen (x ⊓ y) = F.gen x ⊓ F.gen y
  gc : GaloisConnection F.gen F.rep
  bd_inf (x y) : F.bd (x ⊓ y) = F.bd x ⊓ F.bd y
  bd_scalar (d) : F.bd (F.scalar d) = F.scalar d
  basic : F.BasicFacts
  axes : F.AxisFacts
  finite {x} : F.Small x → ∀ w y, F.ell w x y < ⊤
  chain (M : F.Model) {x y} : x ≤ y → F.rep x ≤ M.sect x y
  pieces {M T : F.Model} : M ≤ T → ∀ x y,
    (M.inflate T x).val ⊓ F.rep y = M.sect x y ⊓ T.val
  cofinal (M : F.Model) (r s : D.pr) (w : Width) :
    ∃ p, 0 ≤ p ∧ r ≤ p ∧ s ≤ p ∧ M ≤ F.line p.val ∧ ∀ i, 0 < (w + D.deg p) i
  piece_eq {M T : F.Model} : M ≤ T → ∀ x y w,
    M.piece T x y w = F.ell w (M.sect x y ⊓ T.val) (F.rep x ⊓ T.val)
  piece_mono {M T U : F.Model} : M ≤ T → T ≤ U →
    ∀ x y w, M.piece T x y w ≤ M.piece U x y w
  hilbert (M : F.Model) (x y w) :
    M.hilb x y w = ⨆ (p : D.pr) (_ : 0 ≤ p) (_ : M ≤ F.line p.val),
      M.piece (F.line p.val) x y w

theorem foundations [F.Sound] [BasicAPI] [AxisAPI] : F.Foundations where
  complete := inferInstance
  ranks := inferInstance
  dense := F.dense_gen
  literal x y w := by
    simp only [Gap.inf_diag]
    let f (p : D.pr) := F.ell w (x ⊓ (F.line p.val).val) y
    have m : Monotone f := fun _ _ le =>
      (F.ell w).mono_left (inf_le_inf le_rfl (F.line_mono le))
    have e : F.ell w x y = ⨆ p, f p := by
      apply le_antisymm _ (iSup_le fun _ => (F.ell w).mono_left inf_le_left)
      rw [← F.exhaust_inf x, F.lower w (F.inf_pr_dir _)]
      exact iSup_le fun t => le_iSup_of_le (-t) (by simp [exhaust_inf])
    rw [e]
    exact tendsto_atTop_iSup m
  sup := F.gen_sup
  inf := F.gen_inf
  gc := F.gen_gc
  bd_inf := F.bd_inf
  bd_scalar := F.bd_scalar
  basic := F.basic
  axes := F.ax
  finite h := h.finite
  chain M := M.sect_lower
  pieces := inflate_piece
  piece_eq h x y w := by rw [piece,inflate_piece h, inf_comm _ (F.rep x)]
  piece_mono h k := piece_mono h k
  hilbert := hilb_denominators
  cofinal M r s w := by
    have ex (i) : ∃ p : D.pr, -w i < D.deg p i := by
      obtain ⟨p,-,e⟩ := D.axis i (a := max (-w i) 0 + 1) (by positivity)
      exact ⟨p, by rw [e, wp_self]; exact (le_max_left ..).trans_lt (lt_add_one _)⟩
    obtain ⟨p, hp, -, m⟩ := M.bounds
    obtain ⟨a, ha⟩ := ex false
    obtain ⟨b, hb⟩ := ex true
    obtain ⟨c, ar, br⟩ := exists_ge_ge a b
    obtain ⟨d, rd, sd⟩ := exists_ge_ge r s
    obtain ⟨e, ce, de⟩ := exists_ge_ge c d
    obtain ⟨t, et, pt⟩ := exists_ge_ge e p
    refine ⟨t,hp.trans pt,rd.trans (de.trans et),sd.trans (de.trans et),
      m.trans (F.line_mono pt), fun i => ?_⟩
    rw [Pi.add_apply, ← neg_lt_iff_pos_add']
    cases i
    · exact ha.trans_le (D.deg_mono (ar.trans (ce.trans et)) false)
    · exact hb.trans_le (D.deg_mono (br.trans (ce.trans et)) true)

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam

namespace OAI.NumberTheory.Langlands.BlochKato.Square.Viewer

open Section ArithmeticIntersections.Packet
open scoped Pointwise

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {S : Space} {B : Surface G}
variable {A : Slots G ι S} {F : Fam B.D} [Scene F]

variable (V : Viewer A F)

/-- Literal packet evaluation in a principal denominator.
Slot (co-section) convention. -/
def sampleAt (p : B.D.pr) (P : Post G ι) (x : F) : Cut S :=
  V.eval P (F.cut p (x ⊓ (F.line p.val).val))

/-- In particular this allows literal interpretation of pieces of the section
length (`Fam.Foundations`). Take `x` there to mean one absolute family,
e.g. `M.sect ..`, which will be intersected with each top.

We quantify change of denominator simultaneously for ALL families
supported in a given local set (of wires). In slot convention, the image
of the earlier piece in a larger denominator equals the later piece joined
to the kernel cut: exact restriction in section convention.
No separate direct-limit categorical construction. -/
structure Grounded : Prop where
  supply (x y : F) : ∃ s, Local s ∧ Supports s x ∧ Supports s y
  fresh {s : Set Wire} : Local s → ∀ w, ∃ P : Post G ι, P.w = w ∧ Apart P s
  has (p) (P : Post G ι) (x) : (P.box A).Has (V.sampleAt p P x)
  observe {p : B.D.pr} {P : Post G ι} {s x y w} (hs : Local s) (hx : Supports s x) (hy : Supports s y)
    (fresh : Apart P s) (hw : P.w = w + B.D.deg p.val) :
    (x ≤ y → V.sampleAt p P y ≤ V.sampleAt p P x) ∧
    F.ell w (x ⊓ (F.line p.val).val) (y ⊓ (F.line p.val).val) =
      ENNReal.ofReal ((V.sampleAt p P y).gap (V.sampleAt p P x))
  transition {p q : B.D.pr} {P Q : Post G ι} {w : Width} {s}
    (hs : Local s) (fp : Apart P s) (fq : Apart Q s)
    (le : p ≤ q) (wp : P.w = w + B.D.deg p) (wq : Q.w = w + B.D.deg q) (pos : P.Pos) :
    ∃ a, Epic A Q P a ∧ Apart a s ∧ a.ker = V.eval Q (F.scalar (q.val - p.val)) ∧
     ∀ x, Supports s x → a.rev.image (V.sampleAt p P x) = V.sampleAt q Q x ⊔ a.ker

end OAI.NumberTheory.Langlands.BlochKato.Square.Viewer
