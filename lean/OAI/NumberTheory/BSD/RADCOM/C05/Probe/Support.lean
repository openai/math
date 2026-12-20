module
public import OAI.NumberTheory.BSD.RADCOM.C05.Probe.Basic
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Border

/-!
# Probe support and kinds

If `P.Fits k`, then block forms correspond precisely to valid
width matrices on the probe axes, and block vectors to pins.
Also existence of fitting coordinates in an abundant pool.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.ProbeCoords
open Energy
open scoped Quaternion

variable {v w : Dims kindBlocks} {P : ProbeCoords v} {Q : ProbeCoords w}
variable {k : Kinds}

theorem Fits.proj_graded (hp : P.Fits k) (i : Bool) :
    (P.proj i).Graded (fun _ => qReal) (fun _ => i) k :=
  .select (hp i)

theorem Fits.cross (hp : P.Fits k) (hq : Q.Fits k) (M) :
    k.Cross P.axes Q.axes (P.frame Q M) := by
  refine ⟨P.frame_rows Q M, P.frame_cols Q M, ?_⟩
  rw [frame_eq]
  refine .sum fun i _ => ((hp.proj_graded i).adj.mul ?_).mul (hq.proj_graded i)
  constructor
  · exact fun _ _ _ => rfl
  · intro a b
    exact coe_mem_qReal _

theorem Fits.valid (hp : P.Fits k) (X : Form v) :
    k.Valid P.axes true (P.lift X) := by
  refine ⟨P.on_lift X, ?_⟩
  rw [Kinds.Width, HMat.Graded, mat_lift]
  exact (hp.cross hp (fun i => (X i).mat)).graded

theorem Fits.pin (hp : P.Fits k) (i : Bool) (x) :
    k.Pin P.axes i (P.col i x) := by
  refine ⟨P.col_rows i x, ?_⟩
  rw [col_eq]
  refine (hp.proj_graded i).adj.mul ?_
  constructor
  · exact fun _ _ _ => rfl
  · intro a b
    exact coe_mem_qReal _

private theorem coe_re_of_real {q : ℍ} (h : q ∈ qReal) : (q.re : ℍ) = q := by
  obtain ⟨_,rfl⟩ := mem_qReal.mp h
  rfl

theorem Fits.lift_drop (hp : P.Fits k) {A} (hA : k.Valid P.axes true A) :
    P.lift (P.drop A) = A := by
  apply HMat.ext_apply; intro a b
  by_cases ha : a ∈ P.axes
  · by_cases hb : b ∈ P.axes
    · obtain ⟨i,x,rfl⟩ := (P.mem_axes _).mp ha
      obtain ⟨j,y,rfl⟩ := (P.mem_axes _).mp hb
      by_cases h : i = j
      · subst j
        rw [lift_apply, drop_apply]
        exact coe_re_of_real (hA.width.mem ..)
      · rw [lift_apply_of_ne _ _ h]
        exact (hA.width.mat.eq_zero (by rw [hp, hp]; exact h)).symm
    rw [(P.on_lift _).2.eq_zero hb, hA.on.2.eq_zero hb]
  rw [(P.on_lift _).1.eq_zero ha, hA.on.1.eq_zero ha]

theorem Fits.col_read (hp : P.Fits k) {i : Bool} {x} (hx : k.Pin P.axes i x) :
    P.col i (P.read i x) = x := by
  apply QMat.ext
  rintro a ⟨⟩
  by_cases ha : a ∈ P.axes
  · obtain ⟨j,b,rfl⟩ := (P.mem_axes _).mp ha
    by_cases h : i = j
    · subst j
      rw [col_apply, read_eq]
      exact coe_re_of_real (hx.graded.mem ..)
    · rw [col_apply_of_ne _ h]
      exact (hx.graded.eq_zero (by rw [hp]; exact Ne.symm h)).symm
  rw [(P.col_rows ..).eq_zero ha, hx.rows.eq_zero ha]

theorem Fits.frame_real (hp : P.Fits k) (hq : Q.Fits k)
    {M} (hM : k.Cross P.axes Q.axes M) :
    P.frame Q (fun i => Matrix.of fun a b =>
      (M (P.axis i a) (Q.axis i b)).re) = M := by
  apply QMat.ext; intro a b
  by_cases ha : a ∈ P.axes
  · by_cases hb : b ∈ Q.axes
    · obtain ⟨i,x,rfl⟩ := (P.mem_axes _).mp ha
      obtain ⟨j,y,rfl⟩ := (Q.mem_axes _).mp hb
      by_cases h : i = j
      · subst j
        rw [frame_apply, Matrix.of_apply]
        exact coe_re_of_real (hM.graded.mem ..)
      · rw [frame_apply_of_ne _ _ _ h]
        exact (hM.graded.eq_zero (by rw [hp, hq]; exact h)).symm
    rw [(P.frame_cols ..).eq_zero hb, hM.cols.eq_zero hb]
  rw [(P.frame_rows ..).eq_zero ha, hM.rows.eq_zero ha]

theorem exists_fits (v : Dims kindBlocks) (pool : Set ℕ)
    (hinf : ∀ i, {a ∈ pool | k a = i}.Infinite) :
    ∃ P : ProbeCoords v, P.Fits k ∧ (P.axes : Set ℕ) ⊆ pool := by
  let f (i : kindBlocks) : v i ↪ {a ∈ pool | k a = i} :=
    (Fintype.equivFin _).toEmbedding.trans
      (Fin.valEmbedding.trans (hinf i).natEmbedding)
  have hc (i x) : k (f i x) = i := (f i x).2.2
  let P : ProbeCoords v := {
    axis := fun i x => f i x
    inj := by
      rintro ⟨i,x⟩ ⟨j,y⟩ (h : (f i x).1 = (f j y).1)
      obtain rfl := (hc i x).symm.trans ((congrArg k h).trans (hc j y))
      rw [(f i).injective (Subtype.ext h)]
  }
  refine ⟨P, hc, fun a ha => ?_⟩
  obtain ⟨i,x,rfl⟩ := (P.mem_axes _).mp ha
  exact (f i x).2.1

end OAI.NumberTheory.BSD.RADCOM.C05.ProbeCoords
