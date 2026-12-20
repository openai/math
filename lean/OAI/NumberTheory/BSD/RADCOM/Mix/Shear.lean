module
public import OAI.NumberTheory.BSD.RADCOM.Mix.PacketAPI
public import OAI.NumberTheory.BSD.RADCOM.Mix.Core

/-!
# Shearing marker coordinates

Integral substitution sending one marker to itself plus an integral
combination (on other markers). Preserves width domains, and transports
dual packets by bundle isomorphisms.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet

variable {a : ℕ}

namespace Frame

variable {b : Frame a} {i : ℕ} {v : QRow ℕ}

def shear (b : Frame a) (i : ℕ) (v : QRow ℕ) : QMat ℕ ℕ :=
  QMat.diagId b.axes + QMat.unitCol i * v

structure CanShear (b : Frame a) (i : ℕ) (v : QRow ℕ) : Prop extends b.Valid where
  mem : i ∈ b.mark
  cols : v.Cols b.mark
  van : v () i = 0
  coef : v.Integral True (fun _ => .E) color

namespace CanShear

lemma neg (h : b.CanShear i v) : b.CanShear i (-v) where
  toValid := h.toValid
  mem := h.mem
  cols := by simpa using h.cols.smul (-1)
  van := by simp [h.van]
  coef := h.coef.neg

lemma integral (h : b.CanShear i v) :
    (b.shear i v).Integral True color color :=
  (QMat.Graded.diagId _).add
    ((QMat.Graded.unitCol _).mul ((h.color_mark _ h.mem).symm ▸ h.coef))

lemma shear_rows (h : b.CanShear i v) : (b.shear i v).Rows b.axes :=
  (QMat.rows_diagId _).add ((QMat.rows_unitCol (b.mark_sub h.mem)).mul _)

lemma shear_cols (h : b.CanShear i v) : (b.shear i v).Cols b.axes :=
  (QMat.cols_diagId _).add ((h.cols.mono b.mark_sub).mul _)

lemma mul_eq (h : b.CanShear i v) :
    b.shear i v * b.shear i (-v) = QMat.diagId b.axes := by
  have hn : v * QMat.unitCol i = 0 := by
    apply QMat.ext
    intro k l
    simpa using h.van
  rw [shear, QMat.add_mul, h.neg.shear_rows.diagId_mul, QMat.mul_assoc,
    shear, QMat.mul_add, (h.cols.mono b.mark_sub).mul_diagId,
    ← QMat.mul_assoc, hn, QMat.zero_mul, add_zero, QMat.mul_neg]
  abel

lemma unitRow (h : b.CanShear i v) :
    QMat.unitRow i * b.shear i v = QMat.unitRow i + v := by
  rw [shear, QMat.mul_add, (QMat.cols_unitRow (b.mark_sub h.mem)).mul_diagId,
    ← QMat.mul_assoc, QMat.unitRow_mul_unitCol_self, QMat.one_mul]


variable {Q d : HMat ℕ}

lemma pd (h : b.CanShear i v) (hq : Q.PosDefOn b.mark) :
    (Q.pull (b.shear i v)).PosDefOn b.mark := by
  intro x hx hn
  rw [HMat.pull_quad]
  apply hq
  · rw [shear, QMat.add_mul, (hx.mono b.mark_sub).diagId_mul, QMat.mul_assoc]
    exact hx.add ((QMat.rows_unitCol h.mem).mul _)
  · intro e
    have g := congrArg (fun y : QCol ℕ => b.shear i (-v) * y) e
    rw [← QMat.mul_assoc, show b.shear i (-v) * b.shear i v = QMat.diagId b.axes by
      simpa only [neg_neg] using h.neg.mul_eq,
      (hx.mono b.mark_sub).diagId_mul, QMat.mul_zero] at g
    exact hn g

lemma ok (h : b.CanShear i v) (hq : b.OK Q) :
    b.OK (Q.pull (b.shear i v)) :=
  ⟨hq.valid, ⟨hq.allowed.pull h.integral.coeff, Q.on_pull h.shear_cols⟩, h.pd hq.pd⟩

lemma cols_shear {κ : Type} {w : QMat κ ℕ}
    (h : b.CanShear i v) (k : w.Cols b.mark) :
    (w * b.shear i v).Cols b.mark := by
  rw [shear, QMat.mul_add, (k.mono b.mark_sub).mul_diagId, ← QMat.mul_assoc]
  exact k.add (h.cols.mul _)


lemma row (h : b.CanShear i v) {w} (hw : b.Row w) :
    b.Row (w * b.shear i v) where
  integral := hw.integral.mul h.integral
  cols := h.cols_shear hw.cols
  ne := by
    intro e
    have g := congrArg (fun z : QRow ℕ => z * b.shear i (-v)) e
    rw [QMat.mul_assoc, h.mul_eq, (hw.cols.mono b.mark_sub).mul_diagId,
      QMat.zero_mul] at g
    exact hw.ne g

lemma on (h : b.CanShear i v) (hd : d.On b.mark) :
    (d.pull (b.shear i v)).On b.mark := by
  apply HMat.on_of_cols
  rw [HMat.mat_pull, QMat.mul_assoc]
  exact (h.cols_shear hd.cols).mul _

lemma fits (h : b.CanShear i v) (hf : b.Fits Q d) :
    b.Fits (Q.pull (b.shear i v)) (d.pull (b.shear i v)) :=
  ⟨h.ok hf.ok, by rw [← HMat.sub_pull]; exact h.ok hf.sub, h.on hf.on⟩


lemma unshear (h : b.CanShear i v) (hq : Q.On b.axes) :
    (Q.pull (b.shear i v)).pull (b.shear i (-v)) = Q := by
  rw [← HMat.pull_mul, h.mul_eq, hq.pull_diagId]

end CanShear

variable {s : Finset ℕ}

lemma mul_shear_eq {κ : Type} {w : QMat κ ℕ}
    (hw : w.Cols s) (hs : s ⊆ b.axes) (hi : i ∉ s) (v) :
    w * b.shear i v = w := by
  have hc : w * QMat.unitCol i = 0 := QMat.ext fun _ _ => by
    rw [QMat.mul_unitCol_apply, hw.eq_zero hi]
    rfl
  rw [shear, QMat.mul_add, (hw.mono hs).mul_diagId, ← QMat.mul_assoc, hc,
    QMat.zero_mul, add_zero]

lemma pull_shear_eq {Q : HMat ℕ} (hq : Q.On s)
    (hs : s ⊆ b.axes) (hi : i ∉ s) (v) :
    Q.pull (b.shear i v) = Q :=
  calc
    _ = (Q.pull (.diagId s)).pull (b.shear i v) := by rw [hq.pull_diagId]
    _ = _ := by
      rw [← HMat.pull_mul, mul_shear_eq (QMat.cols_diagId _) hs hi, hq.pull_diagId]

end Frame

/-- Bundle isomorphism transporting dual packets (from pulled-back
width to original). -/
class ShearAPI : Prop where
  shear {T : Tower} [T.Laws] [T.Levels] [T.Bridge] {W : Coh} [W.Coords]
      {a : ℕ} (M : Mix T W a) [M.Core] {b i v Q} :
    Frame.CanShear b i v → b.OK Q →
    let S := b.shear i v
    ∃ f, (f :ₒ (M.obj b (Q.pull S)).back ⟶ (M.obj b Q).back) ∧ f.Iso ∧
      ∀ w, b.Row w → ∀ P r,
        (W.Harr f).map (M.dualPacket b (Q.pull S) (w * S) P r) = M.dualPacket b Q w P r

export ShearAPI (shear)

end OAI.NumberTheory.BSD.RADCOM.Mix
