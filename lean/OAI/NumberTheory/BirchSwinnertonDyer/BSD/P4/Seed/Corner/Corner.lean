module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Fuzzy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Matches
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plateau

/-!
# A seam heavy on a pair of narrow sectors
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Corner
open P2 P3 Phase Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable (p : Nat.Primes)

/-- Height to use for one bump: multiply this by 1+d, the latter
covering an arbitrary window duration d in the first axis. -/
def rate (b : ℝ) := Real.exp (period p) * (1 + b) / period p

def bank (b : ℝ) := 32 * rate p b + 1

variable {p}
variable {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)

include hb in
lemma rate_nonneg : 0 ≤ rate p b :=
  div_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith)) (period_pos _).le

include hb in
lemma bank_nonneg : 0 ≤ bank p b := by
  unfold bank
  linarith [rate_nonneg (p := p) hb]

variable (t u : Stamp p) (h : Fuzz p)

def hill (c : ℝ) : Seam :=
  Seam.plateau (c - 4*h.δ) (c - 3*h.δ) (c + 3*h.δ) (c + 4*h.δ)

def anchor (t : Stamp p) : Bool → ℝ
  | false => 0
  | true => t

def bumps : Seam :=
  ∑ x : Bool, ∑ y : Bool, hill h (anchor t x - anchor u y)

def seam (d b : ℝ) : Seam :=
  (rate p b * (1+d)) • bumps t u h


lemma hill_nonneg (c) : 0 ≤ hill h c := Seam.plateau_nonneg _ _ _ _

lemma hill_mass (c) : mass (hill h c) ≤ 8*h.δ := by
  apply (Seam.plateau_mu_le (by linarith [h.pos]) _ _).trans
  linarith

lemma bumps_nonneg : 0 ≤ bumps t u h :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hill_nonneg _ _))

lemma bumps_mass : mass (bumps t u h) ≤ 32*h.δ := by
  simp only [bumps,map_sum]
  apply (Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => hill_mass ..))).trans
  simp
  linarith

include hb hd in
lemma nonneg : 0 ≤ seam t u h d b :=
  smul_nonneg (mul_nonneg (rate_nonneg hb) (by linarith)) (bumps_nonneg _ _ _)

include hb hd in
lemma cost : mass (seam t u h d b) + h.δ ≤ bank p b * (1+d) * h.δ := by
  rw [seam,Seam.mass_smul]
  apply (add_le_add (mul_le_mul_of_nonneg_left (bumps_mass ..)
    (mul_nonneg (rate_nonneg hb) (by linarith))) le_rfl).trans
  unfold bank
  nlinarith [h.pos]

lemma hill_le (x y) : hill h (anchor t x - anchor u y) ≤ bumps t u h := by
  unfold bumps
  apply le_trans _ (Finset.single_le_sum (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => hill_nonneg _ _)) (Finset.mem_univ x))
  exact Finset.single_le_sum (fun i _ => hill_nonneg h (anchor t x - anchor u i)) (Finset.mem_univ y)


lemma near {η} {θ : Phase p} (m : θ ∈ (smudged t η).1) :
    ∃ x, |θ.time - anchor t x| ≤ η := by
  rcases mem_smudged.mp m with m|m
  · exact ⟨false,by simpa [anchor, abs_of_nonneg θ.time_mem.1]⟩
  · exact ⟨true,m⟩

variable (z : PhasePair p)
  (m : z.1 ∈ (smudged t h.δ).1) (n : z.2 ∈ (smudged u (2*h.δ)).1)

include m n in
lemma thick (w : WeilGroup p) (hz : w.deg = 0) :
    1 ≤ bumps t u h (label z w) := by
  obtain ⟨x,hx⟩ := near t m
  obtain ⟨y,hy⟩ := near u n
  apply le_trans _ (hill_le t u h x y (label z w))
  apply le_of_eq
  symm
  unfold hill
  apply Seam.plateau_one (by linarith [h.pos]) (by linarith [h.pos])
  rw [label_t,hz,Int.cast_zero,zero_mul,add_zero]
  rw [abs_le] at hx hy
  constructor <;> linarith


include hb hd m n in
lemma heavy : (seam t u h d b).Heavy d b z := by
  refine ⟨0,fun w hw => ?_⟩
  have ht := thick t u h z m n w hw
  have hx := Real.exp_le_exp.mpr z.1.time_mem.2.le
  have hy := Real.exp_le_exp.mpr z.2.time_mem.2.le
  rw [neg_zero,zpow_zero,one_mul,← add_div,seam,Seam.density_smul,Seam.density]
  calc
    _ ≤ Real.exp (period p) * (d+b) / period p :=
      div_le_div_of_nonneg_right (by rw [mul_add]; gcongr) (period_pos _).le
    _ ≤ Real.exp (period p) * ((1+b)*(1+d)) / period p :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith)
        (Real.exp_pos _).le) (period_pos _).le
    _ = rate p b * (1+d) := by unfold rate; ring
    _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (rate_nonneg hb) (by linarith))
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr z.1.time_mem.1) ht)


section Family

variable {I : Type} {v : I → ℝ} (T U : I → Stamp p) {H : I → Fuzz p}
  (cost : ExpLin v (fun i => (H i).δ⁻¹))
  {D : I → ℝ} (ok : ExpLin v D)

lemma anchor_lin (x) : Lin v (fun i => anchor (T i) x) := by
  cases x
  · exact .const ..
  · refine (Lin.const _ (period p)).of_le (fun i => ?_)
    change |(T i).val| ≤ _
    rw [abs_of_nonneg (T i).prop.1]
    exact (T i).prop.2.trans (le_abs_self _)

lemma lin4 : Lin v (fun i => 4*(H i).δ) :=
  (Lin.const _ 4).of_le (fun i => by
    rw [abs_le]; constructor <;> linarith [(H i).one,(H i).pos,le_abs_self (4:ℝ)])

lemma short : Seam.Short v (fun i => seam (T i) (U i) (H i) (D i) b) := by
  have k (x y) : Seam.Short v (fun i =>
      hill (H i) (anchor (T i) x - anchor (U i) y)) :=
    let c := (anchor_lin (v := v) T x).sub (anchor_lin U y)
    .plateau (c.sub lin4) (c.add lin4) _ _
  apply Seam.Short.smul
  simp only [bumps,Fintype.sum_bool]
  exact ((k _ _).add (k _ _)).add ((k _ _).add (k _ _))


include cost ok in
lemma controlled : Controlled v (fun i => seam (T i) (U i) (H i) (D i) b) := by
  have k (x y) : Controlled v (fun i =>
      hill (H i) (anchor (T i) x - anchor (U i) y)) := by
    have c := (anchor_lin (v := v) T x).sub (anchor_lin U y)
    apply Seam.controlled_plateau (c.sub lin4) (c.add lin4) <;>
      exact cost.congr (fun i => congrArg Inv.inv (by ring))
  refine Controlled.seam_smul ?_ ((ExpLin.const ..).mul ((ExpLin.const ..).add ok))
  simp only [bumps,Fintype.sum_bool]
  exact ((k _ _).add (k _ _)).add ((k _ _).add (k _ _))

end Family
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Corner
