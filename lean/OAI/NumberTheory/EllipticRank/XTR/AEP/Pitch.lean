module
public import OAI.NumberTheory.EllipticRank.XTR.AEP.H
public import OAI.NumberTheory.RankCircuits.XTrop.Residue

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp.Quartz
open NSA Growth ScaleSeq Igneous Leaf Radio XTR.AEP
open scoped Rack
set_option synthInstance.maxSize 4096

variable {A : Arena topS} {V : A.Obj} {E : EC.Env}

/-- Temperature inner product before W factor. -/
@[internal] def dot (u v : Temp E) : ℝˢ :=
  ★[B:=aepBatch](Real.log 2 / B * (∑' i, u i * v i))

/-- Mass at given rate. -/
@[scoped trop_unfold] def mass (x : ℝˢ) := topS.res (W * x)

/-- Squared volume in terms of dot products. -/
theorem volume_sq (u v : Temp E) :
    volume u v ^ 2 = W * (dot u u + dot v v - 2 * dot u v) := by
  have a : alpha^2 = W / aepBatch := by
    rw [alpha,W]
    standardize; rw [div_pow,Real.sq_sqrt (by positivity), ← pow_mul]
  rw [volume,mul_pow,a]
  standardize
  simp only [tsum_fintype]
  rw [Real.sq_sqrt (by positivity)]
  simp only [sub_sq, mul_assoc (2:ℝ),
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [pow_two]
  ring

theorem loud_sq (u : Temp E) : loud u ^ 2 = W * dot u u := by
  have z (u : Temp E) : dot u (silence E) = 0 := by standardize; simp
  rw [loud,volume_sq,z,z]; ring

variable {u v : Temp E}

lemma dot_size (mu : InBox u) (mv : InBox v) : dot u v ≺ Q 1200000 ^ 2 := by
  have b : |dot u v| ≤ width E * (U*U) := by
    standardize with mu mv
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ Real.log 2 / (_:ℝ))]
    rw [tsum_fintype,Nat.card_eq_fintype_card,← Finset.card_univ]
    have k := (Finset.abs_sum_le_sum_abs (fun i => u i * v i) Finset.univ).trans
      (Finset.sum_le_sum (fun i _ => (abs_mul _ _).le.trans
        (mul_le_mul (mu i) (mv i) (abs_nonneg _) ((abs_nonneg _).trans (mu i)))))
    rw [Finset.sum_const,nsmul_eq_mul] at k
    apply (mul_le_mul_of_nonneg_left k (by positivity)).trans
    apply le_of_eq; push_cast; ring
  trop

lemma audible (mu : InBox u) : Audible u := by
  unfold Audible
  trop [dot_size mu mu, loud_sq u]

lemma soft (k : dot u u ≤ Q 972) : Soft u := by
  unfold Soft
  trop [loud_sq u]

lemma quiet (E) : InBox (silence E) := by
  have k : 0 ≤ U := by trop
  standardize with k; simpa using fun _ => k

variable (h : Horn E V) (g : Recoder E)

/-- Temperature vector in a given frame. -/
def note (u : Temp E) : V.Pt :=
  h.action (XTR.relay g) |>.symm (h.air u)

@[legal] theorem legal_note : Legal (note h) := by unfold note; legal

lemma air_norm (mu : InBox u) : (h.air u).norm ^ 2 = mass (dot u u) := by
  have k := h.d_air (audible mu) (audible (quiet E))
  rw [h.mute] at k
  have e : (h.air u).norm = topS.res (loud u) := by simpa [loud] using k
  rw [e]
  xrtrop +cash [loud_sq u, dot_size mu mu]

/-- Pairing law within a frame. -/
lemma note_pair (mu : InBox u) (mv : InBox v) :
    (note h g u).pair (note h g v) = mass (dot u v) := by
  have k := (h.air u).d_sq (h.air v)
  rw [h.d_air (audible mu) (audible mv), air_norm h mu, air_norm h mv] at k
  have e : topS.res (volume u v) ^ 2 =
      mass (dot u u) + mass (dot v v) - 2 * mass (dot u v) := by
    xrtrop +cash [volume_sq u v, dot_size mu mu, dot_size mv mv, dot_size mu mv]
  rw [e] at k
  unfold note
  simpa using (show (h.air u).pair (h.air v) = mass (dot u v) by linarith)

/-- Gaussian tests within a frame. -/
lemma note_tail (mu : InBox u) (mv : InBox v) (a) :
    (note h g u).tail (note h g v) a =
      Normal.rtail ((note h g u).d (note h g v)) a := by
  unfold note
  simp [h.d_air (audible mu) (audible mv), h.tail_air (audible mu) (audible mv)]

private lemma adds (x y z : V.Pt)
    (a : z.pair x = x.pair x + y.pair x)
    (b : z.pair y = x.pair y + y.pair y)
    (c : z.pair z = x.pair z + y.pair z) :
    z = x + y := by
  symm
  apply ((x+y).d_eq_zero _).mp
  nlinarith [(x+y).d_sq_pair z, x.norm_add_sq y, x.pair_superadd y z, x.pair_comm y,
    x.pair_comm z, y.pair_comm z, x.pair_self, y.pair_self, (x+y).pair_self,
    sq_nonneg ((x+y).d z)]

/-- Temperature addition within a frame, from pairing law. -/
lemma note_add {w : Temp E} (mu : InBox u) (mv : InBox v) (mw : InBox w)
    (a : ∀ i, w i = u i + v i) :
    note h g w = note h g u + note h g v := by
  have k {z : Temp E} (mz : InBox z) :
      (note h g w).pair (note h g z) =
      (note h g u).pair (note h g z) + (note h g v).pair (note h g z) := by
    rw [note_pair h g mw mz, note_pair h g mu mz, note_pair h g mv mz]
    have e : dot w z = dot u z + dot v z := by
      standardize with a
      simp only [a,add_mul,tsum_fintype,Finset.sum_add_distrib,mul_add]
    rw [e]
    xrtrop +cash [dot_size mu mz, dot_size mv mz]
  exact adds _ _ _ (k mu) (k mv) (k mw)

@[simp] lemma mass_zero : mass 0 = 0 := by simp [mass]
