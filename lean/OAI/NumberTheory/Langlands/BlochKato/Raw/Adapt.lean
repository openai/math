module

public import OAI.NumberTheory.Langlands.BlochKato.Raw.Recognition
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.ReserveAPI
import OAI.NumberTheory.Langlands.BlochKato.Raw.Tablet.Snug

/-!
# Raw to relaxed regularity dictionary
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Raw

open MeasureTheory
open scoped ENNReal

open Filter Topology Section
open scoped NNReal

variable {D : DivSys} {F : Fam D} [F.Sound]
variable (M : F.Model)

omit [F.Sound] in
def Super : Prop :=
  ∀ i x y, F.Good x → F.Good y →
    M.charge i x + M.charge i y ≤ M.charge i (x ⊔ y) + M.charge i (x ⊓ y)

def Approximates : Prop :=
  ∀ {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] (H : Degree L),
    H.hn.L2 → ∀ x, H x ≠ ⊥ → ∀ ε > 0, ∃ y,
    H.Regular y ∧ rdist y x < ε ∧ (H x).toReal - ε < (H y).toReal

variable [Fam.AxisAPI]

private lemma bill {x} (hx : F.Good x) (i) :
    M.charge i x = (axis M i).bill x :=
  (F.ax.good_charge M i hx).symm

private lemma good (x) : F.Good x ↔ F.Actual x ∧ ∀ i, M.charge i x ≠ ⊥ := by
  constructor
  · exact fun h => ⟨h.1,fun i => by rw [bill M h]; simp⟩
  · rintro ⟨hx,h⟩
    refine ⟨hx,fun i e => ?_⟩
    have u := F.ax.charge_change (le_sup_right (a := M) (b := F.free)) i hx
    rw [F.ax.charge_change le_sup_left i hx, e] at u
    simp [h] at u

lemma fits (s : Super M) (i) : (axis M i).Fits (M.axis i) where
  sup := F.ax.good_sup
  inf := F.ax.good_inf
  super {x y} hx hy := by
    have e := s i x y hx hy
    rw [bill M hx,bill M hy,bill M (F.ax.good_sup hx hy),bill M (F.ax.good_inf hx hy),
      ← EReal.coe_add, ← EReal.coe_add,EReal.coe_le_coe_iff] at e
    exact e
  le hx := (bill M hx i) ▸ F.ax.charge_le_axis M i hx.1
  approx {x} hx ε he := by
    have v : ↑((M.axis i x).toReal-ε) < M.axis i x :=
      lt_of_lt_of_eq (EReal.coe_lt_coe_iff.mpr (sub_lt_self _ he)) (EReal.coe_toReal ((M.axis i).ne_top _) hx)
    nth_rw 2 [F.ax.axis_limit] at v
    unfold Fam.Model.axisLimit at v
    obtain ⟨y,g,d,hy⟩ := ((frequently_lt_of_lt_limsup (h := v)).and_eventually
      (((Metric.eventually_nhds_iff.mpr ⟨ε,he,fun _ h => h⟩).filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin)).exists
    rw [bill M hy,EReal.coe_lt_coe_iff] at g
    rw [RankMetric.dist_eq_rdist] at d
    exact ⟨y,hy,d,g⟩

variable [Fam.RRAPI]

private lemma axis_seal {x} (hx : F.Regular x) (i) :
    (axis M i).Seal (M.axis i) x :=
  ⟨F.rr.regular_good hx,(F.rr.axis_charge M i hx).trans (bill M (F.rr.regular_good hx) i)⟩

private lemma polar_seal {x} (hx : F.Regular x) (a b) :
    (polar M a b).Seal (M.mix a b) x := by
  refine ⟨F.rr.regular_good hx,?_⟩
  simp only [polar,Fam.Model.mix,Degree.add_apply,Degree.smul_apply,(axis_seal M hx _).eq,
    EReal.coe_add,EReal.coe_mul]

variable [Degree.EnergyAPI.{0}]

omit [Fam.RRAPI] [Degree.EnergyAPI] in
lemma polar_super (s : Super M) (a b) {x y} (hx : F.Good x) (hy : F.Good y) :
    (polar M a b).bill x + (polar M a b).bill y ≤
      (polar M a b).bill (x ⊔ y) + (polar M a b).bill (x ⊓ y) := by
  simp only [polar]
  linarith [mul_le_mul_of_nonneg_left ((fits M s false).super hx hy) a.coe_nonneg,
    mul_le_mul_of_nonneg_left ((fits M s true).super hx hy) b.coe_nonneg]

omit [Fam.RRAPI] [Degree.EnergyAPI] in
lemma polar_fit (s : Super M) (ap : Approximates) {a b} (l : (M.mix a b).hn.L2)
    (stamp : ∀ x, (M.mix a b).Regular x → (polar M a b).Seal (M.mix a b) x) :
    (polar M a b).Fits (M.mix a b) where
  sup := F.ax.good_sup
  inf := F.ax.good_inf
  super hx hy := polar_super M s a b hx hy
  le hx := by
    simp only [polar,Fam.Model.mix,Degree.add_apply,Degree.smul_apply,EReal.coe_add,EReal.coe_mul]
    gcongr <;> exact (fits M s _).le hx
  approx {x} hx ε he := by
    obtain ⟨y,hy,d,e⟩ := ap _ l x hx ε he
    have w := stamp y hy
    exact ⟨y,w.good,d,w.real ▸ e⟩

private lemma polar_fits (s : Super M) (ap : Approximates) {a b} (ha : 0 < a) (hb : 0 < b) :
    (polar M a b).Fits (M.mix a b) :=
  polar_fit M s ap (M.mix_l2 ha hb)
    (fun x h => polar_seal M ((F.rr.mix_regular M ha hb x).mp h) a b)

omit [Fam.AxisAPI] [Fam.RRAPI] in
private lemma badge {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {T : Tablet L} {D : Degree L} {x y : L} {h : x ≤ y} (c : T.FaithfulCell D h)
    (u : D.Regular x) (v : D.Regular y) : Badge T D h where
  toFaithfulCell := c
  finite := by rw [c.energy]; exact u.sliceEnergy_lt v h
  total := by rw [D.total_slice' _ u.finite v.finite,c.left.real,c.right.real]
  pair := by
    rw [c.energy,D.sliceEnergy_eq _ u.finite v.finite,
      (D.slice' h).ef.energy_eq_pair (u.hn_slice v h)]

theorem adapt (s : Super M) (ap : Approximates) : Recognition M := by
  have p {x y} (h : F.Cell x y) {a b} (ha : 0 < a) (hb : 0 < b) :
      Badge (polar M a b) (M.mix a b) h.le := by
    have c := (polar_fits M s ap ha hb).cell (polar_seal M h.left _ _) (polar_seal M h.right _ _) h.le
    exact badge c ((F.rr.mix_regular M ha hb _).mpr h.left)
      ((F.rr.mix_regular M ha hb _).mpr h.right)
  refine ⟨good M, fun hx => bill M hx, fits M s, polar_fits M s ap, ?_, ?_, p⟩
  · intro n A a b ha hb
    constructor
    · exact fun g k => (F.rr.mix_regular M ha hb _).mp ((polar_fits M s ap ha hb).grid g k)
    · exact fun h => ⟨fun k => F.rr.regular_good (h k),
        fun i => (p ⟨A.le i, h _, h _⟩ ha hb).finite⟩
  · intro x y h i
    have c := (fits M s i).cell (axis_seal M h.left _) (axis_seal M h.right _) h.le
    exact badge c (F.rr.axis_regular M i h.left) (F.rr.axis_regular M i h.right)

end OAI.NumberTheory.Langlands.BlochKato.Raw
