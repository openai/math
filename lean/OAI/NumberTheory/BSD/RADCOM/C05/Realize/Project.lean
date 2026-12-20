module
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Reel
import OAI.NumberTheory.BSD.RADCOM.C05.Probe.Support
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PairsBasic

/-!
# Embedding moments on paired axes
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Realize

open Law Energy GridLaw Filter
open scoped Quaternion

variable {k : Kinds} {c : Bool} {x : QCol ℕ}
variable {n : ℕ} {p : Pairs} {pool : Set ℕ}

section
variable {v : Dims kindBlocks} {P : ProbeCoords v}

lemma col_vec_sample (hp : P.Fits k) (hx : Active k c x) :
    P.col c (P.read c x) = QMat.diagId P.axes * x := by
  have h : k.Pin P.axes c (QMat.diagId P.axes * x) :=
    ⟨(QMat.rows_diagId _).mul _, (QMat.Graded.diagId _).mul hx⟩
  have hr : P.read c (QMat.diagId P.axes * x) = P.read c x := by
    funext j
    rw [P.read_eq, P.read_eq, QMat.diagId_mul_apply, ite_eq_left (P.axis_mem_axes ..)]
  rw [← hr]
  exact hp.col_read h

lemma quad_lift (hp : P.Fits k) (hx : Active k c x) (g : Form v) :
    (P.lift g).quad x = (sample P c x).sq.dot g := by
  change _ = (Form.sq v c (P.read c x)).dot g
  rw [Form.sq_dot, ← P.lift_quad_col, col_vec_sample hp hx, HMat.quad, HMat.quad,
    QMat.adj_mul, QMat.adj_diagId, QMat.mul_assoc x.adj (QMat.diagId _),
    (P.on_lift g).1.diagId_mul, ← QMat.mul_assoc,
    QMat.mul_assoc x.adj _ (QMat.diagId _), (P.on_lift g).2.mul_diagId]

end

/-- Use paired axes as coordinates. -/
def focus (hp : p.Valid k pool) (n : ℕ) : ProbeCoords (jointDims n) where
  axis c i := p.axis c i
  inj := by
    rintro ⟨c,i⟩ ⟨d,j⟩ h
    obtain ⟨rfl, h'⟩ := hp.axis_eq_axis.mp h
    cases Fin.ext h'
    rfl

variable (hp : p.Valid k pool)

lemma focus_fits : (focus hp n).Fits k := fun _ _ => hp.kind_axis ..

lemma focus_axes : (focus hp n).axes ⊆ p.axes n := by
  intro i hi
  obtain ⟨_,j,rfl⟩ := ((focus hp n).mem_axes _).mp hi
  exact hp.axis_mem_axes_iff.mpr j.isLt

lemma focus_quad (hx : Active k c x) (g : Palette n) :
    ((focus hp n).lift g).quad x = eval g (sample (focus hp n) c x) :=
  quad_lift (focus_fits hp) hx g

private lemma proj (hx : Active k c x) :
    p.proj c n * x = QMat.realCol ((focus hp n).read c x) := by
  apply QMat.ext
  rintro i ⟨⟩
  rw [p.proj_mul_apply, QMat.realCol_apply, ProbeCoords.read_eq]
  obtain ⟨r, hr⟩ := mem_qReal.mp (hx.mem (p.axis c i) ())
  unfold focus
  change _ = ((x (p.axis c i) ()).re : ℍ)
  rw [← hr]
  rfl

private lemma trace (a b : Fin n → ℝ) :
    ((QMat.realCol a).adj * QMat.realCol b).tr = dotProduct a b := by
  rw [QMat.tr_fintype, Fintype.sum_unique, QMat.mul_apply, finsum_eq_sum_of_fintype, QMat.re_sum]
  simp [dotProduct]

private lemma link_focus {y : QCol ℕ} (hx : Active k false x) (hy : Active k true y) :
    link (sample (focus hp n) false x) (sample (focus hp n) true y)
      = (x.adj * p.pairing n * y).tr ^ 2 := by
  rw [Pairs.pairing, ← QMat.mul_assoc, ← QMat.adj_mul, QMat.mul_assoc,
    proj hp hx, proj hp hy, trace, link, ite_eq_right]
  · rfl
  exact Bool.false_ne_true

private lemma link_comm (a b : Test n) : link a b = link b a := by
  unfold link
  simp only [eq_comm, dotProduct_comm]

variable {l : Filter ℕ} {D E : ℕ → Deck} {M : ℕ → ℝ}
    {G : Labels n D} {H : Labels n E}

private lemma bounds (hM : ∀ j, 1 ≤ M j) (hG : Bounded l M G) :
    Bounds k p n M l D (fun i a => (focus hp n).lift (G i a)) where
  valid i a := ((focus_fits hp).valid _).mono (focus_axes hp)
  moment j r s := by
    let P := focus hp n
    have z (r s : ℕ) (hz : ∀ g, P.lift g r s = 0) :
        ∀ᶠ i in l, (D i).avg (fun a => ‖P.lift (G i a) r s‖ ^ j) ≤ M j := by
      refine Eventually.of_forall fun i => le_trans ?_ (hM j)
      simp only [hz, norm_zero, Deck.avg_const]
      exact pow_le_one₀ le_rfl zero_le_one
    by_cases hr : r ∈ P.axes
    · by_cases hs : s ∈ P.axes
      · obtain ⟨c,x,rfl⟩ := (P.mem_axes _).mp hr
        obtain ⟨d,y,rfl⟩ := (P.mem_axes _).mp hs
        by_cases h : c = d
        · subst d
          refine (hG j c x y).mono fun i hi => ?_
          refine le_trans (le_of_eq ((D i).avg_congr ?_)) hi
          intro a
          rw [P.lift_apply]
          simp
        · exact z _ _ fun g => P.lift_apply_of_ne g h ..
      exact z _ _ fun g => (P.on_lift g).2.eq_zero hs _
    exact z _ _ fun g => (P.on_lift g).1.eq_zero hr _

lemma focus_input {β} (hM : ∀ j, 1 ≤ M j) (h : Moments l β M G H) :
    Input k p n β M l D E
      (fun i a => (focus hp n).lift (G i a))
      (fun i a => (focus hp n).lift (H i a)) where
  lane := bounds hp hM h.lane
  step := bounds hp hM h.step
  orth {m} b y hy := by
    let z i := sample (focus hp n) (b i) (y i)
    have step (i j) (hi : b i = false) (hj : b j = true) : link (z i) (z j) = 0 := by
      dsimp only [z]
      have ai := hy.active i
      have aj := hy.active j
      rw [hi] at ai ⊢
      rw [hj] at aj ⊢
      rw [link_focus hp ai aj, hy.eq_zero i j hi hj]
      simp
    have hz (i j) : link (z i) (z j) = 0 := by
      by_cases hb : b i = b j
      · exact ite_eq_left hb
      cases hi : b i <;> cases hj : b j
      · exact (hb (hi.trans hj.symm)).elim
      · exact step i j hi hj
      · exact (link_comm ..).trans (step j i hj hi)
      · exact (hb (hi.trans hj.symm)).elim
    simp_rw [fun i => focus_quad hp (n := n) (hy.active i)]
    exact h.orth z hz
  mixed x y hx hy := by
    simp_rw [focus_quad hp hx, focus_quad hp hy]
    rw [← link_focus hp hx hy]
    exact h.covary ..

end OAI.NumberTheory.BSD.RADCOM.C05.Realize
