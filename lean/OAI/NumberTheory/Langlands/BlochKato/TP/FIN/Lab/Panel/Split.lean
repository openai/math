module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Panel.Sheet
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Triangle
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.WingTri

/-!
# Splitting off the original coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open Local BKF

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Kit p ι}

variable {W : K.Wing} {V : Type} [AddCommGroup V]

namespace Panel

variable (d : Panel p)

lemma ld_tri (h : W.Sound.{0}) :
    Tri (d.display K).low.D (d.display W.over).low.D :=
  ⟨fun i j => Steps.ext fun x => (tri_D h (d.lu x)).top i j,
   fun i j => Steps.ext fun x => (tri_D h (d.lu x)).zero i j⟩

lemma hd_tri (h : W.Sound.{0}) :
    Tri (d.display K).high.D (d.display W.over).high.D :=
  ⟨fun i j => Steps.ext fun x => (tri_D h (d.ub x)).top i j,
   fun i j => Steps.ext fun x => (tri_D h (d.ub x)).zero i j⟩

lemma dr_tri (h : W.Sound.{0}) :
    Tri (d.display K).DR (d.display W.over).DR :=
  (d.ld_tri h).mul
    ⟨fun i j => Steps.ext fun x => (tri_dn h (d.ub x)).top i j,
     fun i j => Steps.ext fun x => (tri_dn h (d.ub x)).zero i j⟩

lemma up_tri (h : W.Sound.{0}) :
    Tri (d.display K).high.up (d.display W.over).high.up :=
  ⟨fun i j => Steps.ext fun x => (tri_up h (d.ub x)).top i j,
   fun i j => Steps.ext fun x => (tri_up h (d.ub x)).zero i j⟩

lemma k_left (h : W.Sound.{0}) (i) :
    (d.display W.over).k (.inl i) = short K i := by
  change (W.over.wt _).toNat = _
  rw [h.wt]
  rfl

lemma k_right (h : W.Sound.{0}) (i) :
    (d.display W.over).k (.inr i) = 0 := by
  change (W.over.wt _).toNat = _
  rw [h.wt]
  rfl

lemma e_left (h : W.Sound.{0}) (i) :
    (d.display W.over).e (.inl i) = K.wtNat i := by
  change (W.over.wt _ + W.over.n).toNat = _
  rw [h.wt,h.n]
  rfl

lemma obs_of_pad (h : W.Sound.{0}) (m : Mesh (Torch p) V)
    {v} (hv : pad v ∈ (d.display W.over).obs m) :
    v ∈ (d.display K).obs m := by
  constructor
  · intro i
    have := ((d.display W.over).mem_lo ..).mp hv.1 (.inl i)
    rw [← (d.dr_tri h).pad_mv,k_left d h] at this
    exact this
  · intro i
    have := ((d.display W.over).mem_cross ..).mp hv.2 (.inl i)
    rw [← (d.hd_tri h).pad_mv,e_left d h] at this
    exact this

/-- Wing column family at one common level m. -/
structure Split (W : K.Wing) (m : ℕ) where
  S : Matrix K.Wide K.Pos (Torch p)
  proj : S.submatrix Sum.inr id = 1
  kernel : ∀ i j, d.low ^ short W.over i ∣ ((d.display W.over).low.D * S) i j
  deep : CongMat (d.fast ^ m) (d.sheet W m) S

abbrev topGoal (W : K.Wing) := (goal W).submatrix Sum.inl id

private lemma correction (h : W.Sound.{0}) (m : ℕ) :
    ∃ R : Matrix ι K.Pos (Torch p),
      CongMat (d.low ^ W.over.w) ((d.display K).low.D * R) (topGoal W) ∧
      ∀ i j, d.fast ^ m ∣ R i j := by
  obtain ⟨a,b,e⟩ := (d.low_fast.pow : IsCoprime (d.low ^ K.w) (d.fast ^ m))
  let c := b * d.fast ^ m
  let t := (d.display K).low
  refine ⟨c • (t.J * topGoal W), ?_,
    fun i j => dvd_mul_of_dvd_left (dvd_mul_left ..) _⟩
  have dj : CongMat (d.low ^ K.w) (t.D * t.J) 1 :=
    CongMat.of_entry (d.good h.under.toBasic h.under.toDecodes).low.DJ
  rw [Matrix.mul_smul,← Matrix.mul_assoc,h.w]
  apply CongMat.check
  intro _ _ f k
  have fc : f c = 1 := by
    have := congrArg f e
    rwa [map_add,map_mul,k,mul_zero,zero_add,map_one] at this
  change (c • (t.D * t.J * topGoal W)).map f = _
  rw [mmap_smul,fc,one_smul,Matrix.map_mul,dj.spec f k,mmap_one,Matrix.one_mul]

set_option backward.isDefEq.respectTransparency.types false in
lemma split (h : W.Sound.{0}) (m : ℕ) : Nonempty (d.Split W m) := by
  obtain ⟨R,read,deep⟩ := d.correction h m
  let B : Matrix K.Wide K.Pos (Torch p) := Matrix.of (Sum.elim R 0)
  refine ⟨d.sheet W m - B, ?_, ?_, ?_⟩
  · rw [← d.sheet_proj h.toFormal m]
    exact Matrix.ext fun i j => sub_zero _
  · rintro (i|i) j
    · have eq :
          ((d.display W.over).low.D * B) (.inl i) j =
          ((d.display K).low.D * R) i j := by
        simp [Matrix.mul_apply,Fintype.sum_sum_type,B,(d.ld_tri h).top]
      refine dvd_trans (pow_dvd_pow _ (show short W.over (.inl i) ≤ W.over.w from
        (short_le ..).trans (wtNat_le h.upper.toBasic _))) ?_
      rw [Matrix.mul_sub,Matrix.sub_apply,eq]
      have e : (goal W) (.inl i) j = topGoal W i j := rfl
      have a := (d.sheet_read h.toFormal m).entry (.inl i) j
      rw [e] at a
      have := dvd_sub a (read.entry i j)
      rwa [sub_sub_sub_cancel_right] at this
    · rw [show short W.over (.inr i) = 0 from d.k_right h i,pow_zero]
      exact one_dvd _
  · apply CongMat.of_entry
    intro i j
    rw [Matrix.sub_apply,sub_sub_cancel]
    cases i with
    | inl i => exact deep i j
    | inr i => exact dvd_zero _

end Panel

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
