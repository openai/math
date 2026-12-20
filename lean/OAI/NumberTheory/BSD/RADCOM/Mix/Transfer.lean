module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Packet
public import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Zonal

/-!
# Transfer for the mixed literal action

A predicate `M.Transfer`, to be deduced with the help of
comparison (mixed displacement iso). As usual `Q` denotes the target
width of multiplication. `Q.onSet b.mark` is its marker part, so only
this pure geometry enters the transfer hypotheses.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet LitMult

variable {T : Tower} {W : Coh} {a : ℕ}

structure Frame.Row (b : Frame a) (v : QRow ℕ) : Prop where
  integral : v.Integral True (fun _ => .E) color
  cols : v.Cols b.mark
  ne : v ≠ 0

variable (M : Mix T W a)

section
variable (v : W.Place) (h : ℝ) (b : Frame a) (Q d : HMat ℕ) (m : LitMult T.E)

/-- Specialized literal multiplier. -/
def redMult : W.C.Arr := v.shadow h (M.obj b (Q-d)) (M.obj b Q) (M.mult b Q d m)

/-- Specialized shortening. -/
def redShort : W.C.Back.Arr := (M.redMult v h b Q d m).back

lemma redMult_on :
    M.redMult v h b Q d m :ₒ v.red h (M.obj b (Q-d)) ⟶ v.red h (M.obj b Q) :=
  v.shadow_on ..

@[simp] lemma src_redMult : (M.redMult v h b Q d m).src = v.red h (M.obj b (Q-d)) :=
  (M.redMult_on ..).src

@[simp] lemma tgt_redMult : (M.redMult v h b Q d m).tgt = v.red h (M.obj b Q) :=
  (M.redMult_on ..).tgt


variable [BackAPI]

@[simp] lemma src_redShort : (M.redShort v h b Q d m).src = v.bred h (M.obj b Q) := by
  rw [redShort, Arr.src_back, tgt_redMult]; rfl

@[simp] lemma tgt_redShort : (M.redShort v h b Q d m).tgt = v.bred h (M.obj b (Q-d)) := by
  rw [redShort, Arr.tgt_back, src_redMult]; rfl

lemma redShort_on :
    M.redShort v h b Q d m :ₒ v.bred h (M.obj b Q) ⟶ v.bred h (M.obj b (Q-d)) :=
  ⟨M.src_redShort .., M.tgt_redShort ..⟩

end

variable [W.Zonal]

/-- Image transfer and wall injectivity. -/
class Transfer : Prop where
  im_le {ι : Type} [Fintype ι] {b Q d m} {e : ι → HMat ℕ} {t : ι → LitMult T.E} :
    Frame.Fits b Q d → Adm d m →
    (∀ i, b.Fits Q (e i)) → (∀ i, Adm (e i) (t i)) →
    ImgLE (Q.onSet b.mark) d m e t →
    (M.mult b Q d m).im ≤ Finset.univ.sup fun i => (M.mult b Q (e i) (t i)).im
  wall_mono {b Q v r} (P : T.E.dyadic) :
    Frame.Row b v → 0 ≤ r → b.Fits Q ((r : ℚ) • v.sq) →
    (M.wallMult b Q v P r).Mono


  im_le_at {p h} {S : Zone (some p)}
      {ι : Type} [Fintype ι] {b Q d m} {e : ι → HMat ℕ} {t : ι → LitMult T.E} :
    T.E.Good p → 0 ≤ h →
    Frame.Fits b Q d → Adm d m →
    (∀ i, b.Fits Q (e i)) → (∀ i, Adm (e i) (t i)) →
    (∀ v ∈ S, ImgLEAt v h (Q.onSet b.mark) d m e t) →
    W.part S ((W.place (some p)).red h (M.obj b Q))
      (M.redMult (W.place (some p)) h b Q d m).im ≤
      Finset.univ.sup fun i => (M.redMult (W.place (some p)) h b Q (e i) (t i)).im
  wall_red_mono {p h} {b Q v r} (P : T.E.dyadic) :
    T.E.Good p → 0 ≤ h →
    Frame.Row b v → 0 ≤ r → b.Fits Q ((r : ℚ) • v.sq) →
    (M.redMult (W.place (some p)) h b Q (r • v.sq) (wall T.E .E v P.val r)).Mono

variable [M.Transfer]
lemma im_le {ι : Type} [Fintype ι] {b Q d m} {e : ι → HMat ℕ} {t : ι → LitMult T.E} :
    Frame.Fits b Q d → Adm d m →
    (∀ i, b.Fits Q (e i)) → (∀ i, Adm (e i) (t i)) →
    ImgLE (Q.onSet b.mark) d m e t →
    (M.mult b Q d m).im ≤ Finset.univ.sup fun i => (M.mult b Q (e i) (t i)).im :=
  Transfer.im_le (M := M)

lemma wall_mono {b Q v r} (P : T.E.dyadic) :
    Frame.Row b v → 0 ≤ r → b.Fits Q ((r : ℚ) • v.sq) →
    (M.wallMult b Q v P r).Mono :=
  Transfer.wall_mono (M := M) P

lemma im_le_at {p h} {S : Zone (some p)}
      {ι : Type} [Fintype ι] {b Q d m} {e : ι → HMat ℕ} {t : ι → LitMult T.E} :
    T.E.Good p → 0 ≤ h →
    Frame.Fits b Q d → Adm d m →
    (∀ i, b.Fits Q (e i)) → (∀ i, Adm (e i) (t i)) →
    (∀ v ∈ S, ImgLEAt v h (Q.onSet b.mark) d m e t) →
    W.part S ((W.place (some p)).red h (M.obj b Q))
      (M.redMult (W.place (some p)) h b Q d m).im ≤
      Finset.univ.sup fun i => (M.redMult (W.place (some p)) h b Q (e i) (t i)).im :=
  Transfer.im_le_at (M := M)

lemma wall_red_mono {p h} {b Q v r} (P : T.E.dyadic) :
    T.E.Good p → 0 ≤ h →
    Frame.Row b v → 0 ≤ r → b.Fits Q ((r : ℚ) • v.sq) →
    (M.redMult (W.place (some p)) h b Q (r • v.sq) (wall T.E .E v P.val r)).Mono :=
  Transfer.wall_red_mono (M := M) P

end OAI.NumberTheory.BSD.RADCOM.Mix
