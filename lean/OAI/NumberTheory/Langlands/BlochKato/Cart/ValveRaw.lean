module

public import OAI.NumberTheory.Langlands.BlochKato.Cart.Meter.ValveBase
import OAI.NumberTheory.Langlands.CellFrame.FrameSpace
import OAI.NumberTheory.Langlands.Score.ScoreFiniteOps

/-!
# Coupled valve, finite formula
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam Scope Descent Trace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D}

namespace Cart

open ArithmeticGeometry.Langlands

variable [Scene F] [Gates F] (C : Cart F)
namespace Meter
variable {C} (A : C.Meter) (q : Dial C.Ext)


variable [BasicAPI] [AxisAPI] [RRAPI] [F.Sound]
variable [OrdinaryAPI] [RoomAPI]
variable [Fintype B.Bad] {ι : Type} [Fintype ι] {d : ι → B.D}
variable {x : ι → Score2 C.Ext}
variable {m : Mint F}
variable (bare : BareProduct C.Ext) (fr : Fresh q x)
  (t : Tray d) (fx : Fine x) (hm : Coin m) (sp : ∀ p, (A.wheels q).Splits (m p))
include bare fr t fx hm sp

omit hm [AxisAPI] [OrdinaryAPI] [RoomAPI] [RRAPI] [Fintype B.Bad] [Fintype ι] in
lemma chips_split (i) : (A.wheels q).Splits (C.chips d x m i) := by
  cases i with
  | inl i =>
    exact C.ext.splits_flame _ A.std C.exact (t.slot i).nonneg (fx i).bounded
      (A.frozen q bare fr i)
  | inr p => exact sp p

lemma bill_split : (A.wheels q).Splits (C.bill d x m) :=
  (A.wheels q).splits_paste (A.paste t fx hm) (A.chips_split q bare fr t fx sp)
lemma bill_tilt {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    C.bill d (fun i => x i + (q.up.scale (c i))) m =
      A.tilted q (∑ i, c i • d i) (C.bill d x m) := by
  let a : ι ⊕ Bank B → q.ι → ℝ := Sum.elim (fun i j => c i * q.f j) (fun _ _ => 0)
  have p := (A.wheels q).paste_shift (split C t) (A.paste t fx hm)
    (A.chips_split q bare fr t fx sp) a
  let y i := x i + (q.up.scale (c i))
  have e :
      (fun i => (A.wheels q).mix fun j =>
        twist (a i j • (C.board d).d i) (C.chips d x m i)) =
        C.chips d y m := by
    funext i; cases i with
    | inl i =>
      have s := C.ext.mix_flame _ A.std C.exact (t.slot i).nonneg (fx i).bounded
        (A.frozen q bare fr i) (a (.inl i))
      change _ = C.ext.flame C.exact (d i) (x i + q.up.scale (c i)).toScore
      rw [Dial.up, ← q.frame.point_scale q.f (hc i)]
      exact s.symm
    | inr p =>
      change (A.wheels q).mix (fun _ => twist ((0 : ℝ) • _) (m p)) = m p
      simp only [zero_smul,twist_zero]
      exact (sp p).mix
  have D j : ∑ i, a i j • (C.board d).d i = q.f j • ∑ i, c i • d i := by
    simp [Fintype.sum_sum_type,a, Finset.smul_sum,smul_smul,mul_comm (q.f j)]
    rfl
  rw [e] at p
  simp_rw [D] at p
  exact p.eq

variable [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}] [SunAPI]

omit hm sp

lemma flux_bill (center : q.up.mean = 0) (hm : Coin m)
    (sp : ∀ p, (A.wheels q).Splits (m p)) (D) :
    A.flux q D (C.bill d x m) = dist q.up 0 ^ 2 * B.form D +
      ∑ p : Bank B, B.cross D (B.far p.1 p.2) *
        (lamp F p).R.J (C.hom.mapScore2 q.up) (cash m p) := by
  classical
  let k (s : Finset (Bank B)) : Mint F := fun p => if p ∈ s then m p else F.free
  have hk s : Coin (k s) := fun p => by
    by_cases h : p ∈ s
    · simpa [k,h] using hm p
    · simpa [k,h] using Coin.base A.affine p
  have sk s := A.bill_split q bare fr t fx (hk s) (fun p => by
    unfold k
    split
    · exact sp p
    · exact (A.wheels q).splits_free)
  have last : k Finset.univ = m := by funext; simp [k]
  conv_lhs => rw [← last]
  generalize (Finset.univ : Finset (Bank B)) = s
  induction s using Finset.induction with
  | empty => simpa [k] using A.flux_cold q t fx center fr D
  | @insert p s hp ih =>
    have here b : Here (B.far p.1 p.2) (k b p) (C.bill d x (k b)) :=
      (A.paste t fx (hk b)).here (.inr p) (Finset.mem_univ _)
    obtain ⟨e,h,nu,nv⟩ := (here s).both (here (insert p s))
    rw [show k s p = F.free by simp [k,hp]] at nu
    rw [show k (insert p s) p = m p by simp [k]] at nv
    have mo b := (A.law t).mosaic (A.hit t fx (hk b))
    have gn : Near (B.far p.1 p.2) (C.bill d x (k s)) (C.bill d x (k (insert p s))) := by
      refine Mosaic.near (split C t) (mo s) (mo (insert p s)) (Finset.mem_univ (.inr p)) ?_
      rintro (i|j) _ ji
      · rfl
      change k s j = _
      have : j ≠ p := fun e => ji (by rw [e])
      change _ = k (insert p s) j
      simp [k,this]
    rw [Finset.sum_insert hp, add_left_comm, ← ih, ← sub_eq_iff_eq_add]
    exact A.flux_diff q p h (hm p).near nu ⟨nv,gn⟩
      (A.adm t fx (hk _)) (A.adm t fx (hk _)) (sp p) (sk _) (sk _) D

end Meter
def dividend [Fintype B.Bad] (D : B.D) (z : Money F) (y : Score2 C.Ext) :=
  dist y 0 ^ 2 * B.form D +
    ∑ p : Bank B, B.cross D (B.far p.1 p.2) *
      (lamp F p).R.J (C.hom.mapScore2 y) (z p)

namespace Meter
variable {C} (A : C.Meter) (q : Dial C.Ext)
variable [BasicAPI] [AxisAPI] [RRAPI] [F.Sound]
variable [OrdinaryAPI] [RoomAPI]
variable [Fintype B.Bad] {ι : Type} [Fintype ι] {d : ι → B.D}
variable {x : ι → Score2 C.Ext}
variable [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}] [SunAPI]
variable (bare : BareProduct C.Ext) (t : Tray d) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)

include A bare t hc

lemma valve_raw (fr : Fresh q x) (center : q.up.mean = 0)
    (fx : Fine x) {m : Mint F} (hm : Coin m) (sp : ∀ p, (A.wheels q).Splits (m p)) :
    C.price d (fun i => x i + q.up.scale (c i)) (cash m) - C.price d x (cash m) =
      C.dividend (∑ i, c i • d i) (cash m) q.up := by
  have fy : Fine (fun i => x i + q.up.scale (c i)) := by
    intro i
    rw [Score2.toScore_add, Score2.toScore_scale]
    exact (fx i).add ((q.frame.step q.f).scale _)
  rw [A.pay t fy hm, A.pay t fx hm,A.bill_tilt q bare fr t fx hm sp hc]
  exact A.flux_bill q bare fr t fx center hm sp _

end Meter
end Cart
end OAI.NumberTheory.Langlands.BlochKato
