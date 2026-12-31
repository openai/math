module

public import OAI.NumberTheory.Langlands.BlochKato.Boiler.Shallow.Sloped
public import OAI.NumberTheory.Langlands.BlochKato.Boiler.Batten
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Affine
import OAI.NumberTheory.Langlands.BlochKato.Boiler.Ramps
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.PotScene

/-!
# Diamond uncrossing

Lift regular Diamond inequalities at tied midpoints.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Boiler

open Section Fam _root_.Filter _root_.Topology _root_.MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

@[expose] section

def Concord (F : Fam B.D) (x y : Score2 F.Generic) (b : ℝ) : Prop :=
  ∀ i, Tied (F.free.axis i) x y b

/-- An observable with supermodular free-cut readings. -/
def Favor (F : Fam B.D) (w : Score2 F.Generic → ℝ) : Prop :=
  ∃ d, F.Response d w ∧
    ∀ {x y}, F.free.Diamond x y → d x + d y ≤ d (x ⊔ y) + d (x ⊓ y)

end

variable {x y : Score2 F.Generic} {b : ℝ}

lemma Concord.symm (h : Concord F x y b) : Concord F y x b :=
  fun i => (h i).symm

lemma Concord.left (h : Concord F x y b) : Shallow F x b :=
  fun i => (h i).slope

lemma Concord.center (h : Concord F x y b) : Shallow F (half x y) b :=
  fun i => (h i).center

variable [F.Sound] [Fam.AxisAPI] [Degree.GridAPI.{0}]


theorem Concord.step (h : Concord F x y b) (t : ℝ) :
    Concord F (low x y t) (high x y t) b :=
  fun i => (h i).step (F.neutral i) t

variable [Fam.RRAPI] [Degree.EnergyAPI.{0}]

private theorem Concord.ae (h : Concord F x y b) (t : ℝ) :
    ∀ᵐ z, F.free.Diamond (x.ge z) ((y.addConst t).ge z) := by
  have hm := h.step t
  filter_upwards [ae_all_iff.mpr fun i => (h i).ae (F.neutral i) t] with z hz
  refine ⟨h.left.regular_ge z, (h.symm.left.addConst t).regular_ge z, ?_, ?_, fun i => (hz i).symm⟩
  · have p := (hm.symm.left.addConst t).regular_ge z
    rw [high_addConst, sup_comm] at p
    simpa using p
  · simpa [low] using hm.left.regular_ge z

omit [Fam.AxisAPI] [Fam.RRAPI] [Degree.EnergyAPI] [Degree.GridAPI] in
private lemma monotone_sum {n : ℕ} {s : Fin (n+1) → ℝ} (hs : Antitone s)
    (f : Fin (n+1+1) → ℝ) (h0 : f 0 = 0) (hl : f (.last _) = 0)
    (hn : ∀ i : Fin n, 0 ≤ f i.castSucc.succ) :
    0 ≤ ∑ i, s i * (f i.succ - f i.castSucc) := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun i => s i * f i.castSucc)]

  rw [Fin.succ_last, Fin.castSucc_zero, hl, h0, mul_zero, mul_zero, add_zero, zero_add]
  exact sub_nonneg.mpr (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (hs Fin.castSucc_lt_succ.le) (hn i))

variable {d : F.Generic → ℝ} {w : Score2 F.Generic → ℝ}

omit [Fam.AxisAPI] in
theorem Shallow.nonneg (h : Shallow F x b) (r : F.Response d w)
    (hbot : d ⊥ = 0) (htop : d ⊤ = 0)
    (hn : ∀ z, F.Regular z → 0 ≤ d z) : 0 ≤ w x := by
  obtain ⟨t,ht⟩ := Tape.exists_tendsto (L := F.Generic) (safe := fun _ => True)
    (.of_forall fun _ => trivial)
  refine ge_of_tendsto' (h.samples (ht x) r) fun n => ?_
  generalize t n = T
  rw [Tape.sample, r.point _ (h.steps T) T.anti]
  exact monotone_sum T.anti (fun i => d ((T.steps x).cut i)) (by simpa) (by simpa)
    (fun i => hn _ (h.steps _ _))

private theorem Favor.step (p : Favor F w) (h : Concord F x y b) (t : ℝ) :
    w x + w y ≤ w (low x y t) + w (high x y t) := by
  obtain ⟨d,r,diamond⟩ := p
  have hm := h.step t
  have h1 := h.left
  have h2 := h.symm.left.addConst t
  have h3 := hm.left
  have h4 := hm.symm.left.addConst t

  suffices w x + w (y.addConst t) ≤
      w (low x y t) + w ((high x y t).addConst t) by
    rw [h.symm.left.translate r, hm.symm.left.translate r] at this
    linarith only [this]
  obtain ⟨ts,ht⟩ := Tape.exists_tendsto (L := F.Generic) (h.ae t)
  refine le_of_tendsto_of_tendsto' ((h1.samples (ht _) r).add (h2.samples (ht _) r))
    ((h3.samples (ht _) r).add (h4.samples (ht _) r)) (fun n => ?_)
  generalize ts n = T
  let f z k := d ((T.steps z).cut k)
  let e k := f (low x y t) k + f ((high x y t).addConst t) k - (f x k + f (y.addConst t) k)
  have ep (i : Fin T.n) : 0 ≤ e i.castSucc.succ := by
    simp only [e, f, T.cut, high_addConst, low, Score2.toScore_inf, Score.ge_inf,
      Score2.toScore_sup, Score.ge_sup]
    rw [sup_comm, add_comm]
    exact sub_nonneg.mpr (diamond (T.guard i.castSucc))
  have k := monotone_sum T.anti e (by simp [e,f]) (by simp [e,f]) ep
  unfold Tape.sample
  rw [r.point _ (h1.steps T) T.anti, r.point _ (h2.steps T) T.anti,
    r.point _ (h3.steps T) T.anti, r.point _ (h4.steps T) T.anti]
  refine sub_nonneg.mp (k.trans (le_of_eq ?_))
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_eq_mul, FlagChain.lo, FlagChain.hi, e, f]
  ring


/-- Diamond readings are midpoint-concave at every tied midpoint. -/
theorem Favor.half_le (p : Favor F w) (h : Concord F x y b) :
    w x + w y ≤ 2 * w (half x y) := by
  let P u v := Concord F u v b ∧ w x + w y ≤ w u + w v
  obtain ⟨a,c,ha,hc,hp⟩ := approach P x y ⟨h, le_rfl⟩
    (fun _ _ s => ⟨s.1.symm, s.2.trans_eq (add_comm ..)⟩)
    (fun _ _ s t => ⟨s.1.step _, s.2.trans (p.step s.1 t)⟩)
  obtain ⟨d,r,_⟩ := p
  rw [two_mul]
  exact ge_of_tendsto'
    ((r.tendsto (h.center.enters ha (fun n => (hp n).1.left))).add
      (r.tendsto (h.center.enters hc (fun n => (hp n).1.symm.left))))
    (fun n => (hp n).2)

end OAI.NumberTheory.Langlands.BlochKato.Boiler
