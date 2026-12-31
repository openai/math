module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.SumInputs.PriceSum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.BillGeometry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.MaskFace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Connection
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.Law.Size

/-!
# Scene tariff assembly
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene

open scoped Ac
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Patchwork

variable {D : Ac.{0}} [Tensor D] {good : D → Prop} {N : Type}
variable (p : Scene D (RayStar N) good) (w : Finset (Book N))

namespace ForTariff

variable {p w} (hp : p.ForTariff w)

include hp

theorem sumInputs (v : (p.canvas w).Valid) (hs : p.SeqOK) {H : ℝ} (hH : 0 < H) :
    SumInputs H v where
  tariff := hp
  pos := hH
  unit := through_unit p hH.le
  mono u := by
    rintro x y ⟨l,r,hl,hr,e⟩
    have h₁ := weave_pre hs hp.center hH.le x.good.lower y.good.lower x.good.upper
      hl.weave (y.matrix ≫ₛ r)
    have h₂ := weave_post hs hp.center hH.le y.good.lower y.good.upper x.good.upper
      hr.weave y.matrix
    rw [← e] at h₁
    exact (h₁.capped rfl u).trans (h₂.capped rfl u)
  cmul u x y := capped_bill_mul hH.le x.good y.good u
  mul x y := price_bill_mul hH.le x.good y.good

theorem assembly (v : (p.canvas w).Valid) (hs : p.SeqOK)
    (face : ∀ {x y : Block (p.canvas w)}, x.Good → y.Good → ∀ {z}, Mat.OffDiag z →
      ∀ {H}, 0 < H →
      (p.bill H (x+y)).price ≤
        (p.bill H { (x+y) with matrix := x.matrix.pad y.matrix + z }).price) :
    (p.tariff w).Lawful where
  valid := v
  zero _ _ _ _ := by simp [tariff, bill_zero]
  shift_lower _ _ _ _ _ _ := by simp [tariff, bill_shift_lower]
  shift_upper _ _ _ _ _ _ := by simp [tariff, bill_shift_upper]
  mul hx hy _ hH := price_bill_mul hH.le hx hy
  sum hx hy _ hH := (hp.sumInputs v hs hH).sum hx hy
  face := face
  sew hx hy _ h m n _ _ hH hH' := sew_price hs hx.port hy.port h m n hH.le hH'.le
  convex := hp.convex
  pre hx hy hz _ _ hf m _ hH := (weave_pre hs hp.center hH.le hx hy hz hf m).price
  post hx hy hz _ _ hf m _ hH := (weave_post hs hp.center hH.le hx hy hz hf m).price


theorem canvasValid : (p.canvas w).Valid where
  guard := mosaic_guard ..
  unit := p.law.good_unit
  bip_ok := hp.bip_good
  tensor := p.law.good_tensor
  zero hx hy _ := (p.law.size_zero hx hy ..).trans_le bot_le
  id hx := p.law.size_id hx 0
  mono h g := le_trans g (WithBot.coe_le_coe.mpr h)
  seq hx hy hz _ _ _ _ a b :=
    (p.law.size_seq hx hy hz 0 0 0 ..).trans (add_le_add a b)
  mul hx hx' hy hy' _ _ _ _ a b :=
    (p.law.size_tensor hx hy hx' hy' 0 0 ..).trans_le (add_le_add a b)
  inl := hp.inl
  inr := hp.inr
  fst := hp.fst
  snd := hp.snd
  assoc hx hy hz := ⟨p.law.size_tAssoc hx hy hz 0, p.law.size_tAssoc_inv hx hy hz 0⟩
  braid hx hy := ⟨p.law.size_tBraid hx hy 0, p.law.size_tBraid_inv hx hy 0⟩
  lunit hx := ⟨p.law.size_tLUnit hx 0, p.law.size_tLUnit_inv hx 0⟩
  runit hx := ⟨p.law.size_tRUnit hx 0, p.law.size_tRUnit_inv hx 0⟩

omit hp in
private theorem face_le {H : ℝ} (hH : 0 < H) {X Y : Panel (p.canvas w)}
    (hx : X.Good) (hy : Y.Good)
    (a b : Mat X.space Y.space) (f : X.space.abc → ℝ) (g : Y.space.abc → ℝ)
    (ha : ∀ i j, a i j ≠ 0 → f i + g j = 0)
    (hb : ∀ i j, b i j ≠ 0 → 0 < f i + g j) :
    p.bill H ⟨X,Y,a⟩ ≤ p.bill H ⟨X,Y,a+b⟩ := by
  simp only [bill, window, window']
  rw [vert_mul, vert_score, Probe.pull_mul, Probe.pull_mul, pull_score, pull_score]
  have eq {x y z a b : Probe p.data (X.space.abc × Y.space.abc)} :
      x * (y*a) * (z*b) = x * (a*b) * (y*z) := by ac_rfl
  conv_lhs => rw [eq]
  conv_rhs => rw [eq]
  apply mul_le_mul_left
  unfold score
  rw [p.tag_mul (.single ..) (.single ..)]
  have hr : Runnable good (.leaf _ 0 0) (.leaf _ H 0)
      (fun l : X.space.abc × Y.space.abc => (a+b) l.1 l.2) :=
    runs_leaf hx.port hy.port hH.le _
  have h := p.arrow_tag_face hr
    (Tensor.Format.LocalSum.prod (.single (0,0) X.score)
      (.single (higher H (0,0)) (-Y.score))) id
    (Tensor.Format.LocalSum.prod (.single _ f) (.single _ g)) 0

  apply le_trans _ (h ?_)
  · apply mul_le_mul_left
    apply le_of_eq
    congr 1
    funext ⟨i,j⟩
    simp only [Set.indicator, Set.mem_ofPred, id_eq, Mat.add_apply]
    split
    · rename_i h
      rw [not_ne_iff.mp (mt (hb i j) (not_lt.mpr h.le)), add_zero]
    · exact not_ne_iff.mp (mt (ha i j) ‹_›)
  · rintro ⟨i,j⟩ (ne : a i j + b i j ≠ 0)
    by_cases h : a i j = 0
    · rw [h, zero_add] at ne
      exact (hb i j ne).le
    · exact (ha i j h).ge

theorem lawful : (p.tariff w).Lawful := by
  have hs : p.SeqOK := fun a b => p.arrow_seq a b
  apply hp.assembly hp.canvasValid hs
  intro x y hx hy z hz H hH
  have good := hx.add hy hp.canvasValid
  obtain ⟨f,g,hf,hg⟩ : ∃ f : (x.lower.space.pad y.lower.space).abc → ℝ,
      ∃ g : (x.upper.space.pad y.upper.space).abc → ℝ,
      (∀ i j, x.matrix.pad y.matrix i j ≠ 0 → f i + g j = 0) ∧
      (∀ i j, z i j ≠ 0 → 0 < f i + g j) := by
    rcases hz with h|h
    · refine ⟨fun i => if i.isLeft then 1 else 0, fun j => if j.isRight then 0 else -1, ?_, ?_⟩
      · rintro (i|i) (j|j) <;> simp
        · exact Mat.pad_inl_inr ..
        · exact Mat.pad_inr_inl ..
      intro i j hne
      beta_reduce
      rw [ite_eq_left (h i j hne).1, ite_eq_left (h i j hne).2]
      simp
    · refine ⟨fun i => if i.isRight then 1 else 0, fun j => if j.isLeft then 0 else -1, ?_, ?_⟩
      · rintro (i|i) (j|j) <;> simp
        · exact Mat.pad_inl_inr ..
        · exact Mat.pad_inr_inl ..
      intro i j hne
      beta_reduce
      rw [ite_eq_left (h i j hne).1, ite_eq_left (h i j hne).2]
      simp
  exact Probe.price_mono
    (face_le hH good.lower good.upper (x.matrix.pad y.matrix) z f g hf hg)

end ForTariff
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene
