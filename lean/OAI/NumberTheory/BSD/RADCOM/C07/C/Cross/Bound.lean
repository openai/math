module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Cross.Mesh
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Cross.Offer

/-!
# Variation on the mesh

Assemble circuit, noting each fine marginal incurs cost once.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Braid

open scoped Quaternion
open Sheet MeasureTheory Filter

namespace Wire

/-- Joint reading on finitely many sites. -/
def joint {T : Tower} {C : Sheet} {J : Type} (X : Wire T C J) {N : ℕ}
    (u : Fin N → J) (m : Tile) (c : Widths) : C.Arr :=
  (stack fun j => (X.pkt (u j)).obj c).lift (X.src.obj c) (fun j => X.f m (u j) c)

variable [EvalTheory] {T : Tower} {W : Coh} [W.Strict] [W.C.Linear KB] {J : Type}
    {v : W.Place} {ω : v.Ev} {d : ℝ} {Y : Tests T W.C} {c : Widths}
variable {X : Wire T W.C J} {x : Axes} {a p : ℤ} {b : ℚ} {s : Fin 4 → ℍ} {r : ℝ}

private theorem budget (Q : Quotes X d ω Y x a p b c) (s : Fin 4 → ℍ) (r : ℝ) :
    ∃ C : ℝ, ∀ {ε}, 0 < ε → ∀ {k} (m : Mesh s r ε k),
      ∃ fee : Edge k → ℝ, (∑ i, fee i) = C * ε^2 ∧
        ∀ i, X.Offer d ω Y x.supp b c (m.domain i) (x.row a p m.q i) (fee i) := by
  choose μ fin K _ bound using Q.pair
  refine ⟨_, fun he _ m => ⟨_, m.total μ K, ?_⟩⟩
  rintro (_|⟨j,l⟩)
  · exact Q.bar
  · exact bound j (m.piece j l).2 _ (m.rat j l) _ he (m.near j l)

theorem bound [T.Laws] [Pen.Laws] (e : Engine d ω Y) (axes : x.Valid)
    (sound : X.Sound v d x.supp)
    (mute : ∀ {i j}, Tile.Away i j → X.Mutes i j)
    (Q : Quotes X d ω Y x a p b c) (hb : 1 ≤ b) (hc : Above b c)
    {R : ℚ} (hR : 0 < R)
    (fits : ∀ t, (∀ j, dist (t j) (s j) < r) → Fits a p t R)
    {t : ℚ} (ht : 0 < t) {N : ℕ} (u : Fin N → J) :
    ∃ C : ℝ, ∀ {ε}, 0 < ε → ∀ {k} (m : Mesh s r ε k),
      (∑ i, ω.len.arr (X.joint u (m.fine i) (step c x.y t))) -
        ω.len.obj (X.src.obj c) ≤ C * ε^2 := by
  obtain ⟨C,cost⟩ := budget Q s r
  refine ⟨(t:ℝ) * ((R:ℝ)*4) * C, ?_⟩
  intro ε he k m
  obtain ⟨fee,total,offers⟩ := cost he m
  choose M hM via charge using offers
  choose q hq enc using fun i => (Via.node hb).mp (via i)
  let n : Circuit T W.C (BoxIx k) (Edge k) (Fin N) := {
    src := X.src
    tgt j := X.pkt (u j)
    node := M
    aux := X.aux
    f i j := X.f (m.fine i) (u j)
    q := q
    r := X.r
    sep i := X.sep (m.fine i)
  }
  have frame : n.Frame (v.Flat d) x.supp b := {
    color := axes.color _
    src := sound.src.mono hb
    tgt _ := (sound.pkt _).mono hb
    node := hM
    aux := sound.aux.mono hb
    f _ _ := (X.hom _ _).mono hb
    q := hq
    r := X.epic.mono hb
    sep _ := (X.lift _).mono hb
  }
  have anchor : n.Anchor starEdges c := {
    on_diag _ _ := X.same (hc.mono hb) _ _
    off_diag ne _ := mute (m.away ne) (hc.mono hb) _
    factor hij _ := enc _ hc _ (m.accepts hij) _
  }
  have mem : x.y ∈ x.supp := by simp [Axes.supp]
  have pays (i) : RankVar.QPays (QMat.unitRow x.y) (x.row a p m.q) (starEdges i) R :=
    x.pays (fits _ (fun j => m.small j _))
  have hs := Circuit.variation e.closed (fun _ h => ω.local_full ⟨_,h.killed⟩)
    frame hc anchor e.variation mem hR (x.label m.rat) pays ht
  apply hs.trans
  rw [mul_assoc _ C, ← total]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => charge i) (by positivity)

end Wire
end OAI.NumberTheory.BSD.RADCOM.Braid
