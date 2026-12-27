module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Torus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.ArenaCore

/-! # Torus arena on ℂ -/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
namespace Torus

def deck := Multiplicative (ℤ × ℤ)

instance : CommGroup deck := by unfold deck; infer_instance
instance : Countable deck := show Countable (ℤ × ℤ) from inferInstance

namespace deck

def mk (m n : ℤ) : deck := .ofAdd (m,n)
def re (g : deck) : ℤ := (Multiplicative.toAdd g).1
def im (g : deck) : ℤ := (Multiplicative.toAdd g).2

@[simp] lemma re_mk (m n : ℤ) : (mk m n).re = m := rfl
@[simp] lemma im_mk (m n : ℤ) : (mk m n).im = n := rfl
@[simp] lemma mk_re_im (g : deck) : mk g.re g.im = g := rfl

@[ext] lemma ext {g h : deck} (hr : g.re = h.re) (hi : g.im = h.im) : g = h :=
  congrArg₂ mk hr hi

@[simp] lemma re_one : (1:deck).re = 0 := rfl
@[simp] lemma re_mul (g h : deck) : (g * h).re = g.re + h.re := rfl
@[simp] lemma re_inv (g : deck) : g⁻¹.re = -g.re := rfl
@[simp] lemma re_zpow (g : deck) (n : ℤ) : (g^n).re = n * g.re := by
  change (n • (Multiplicative.toAdd g)).1 = n * (Multiplicative.toAdd g).1
  simp

@[simp] lemma im_one : (1:deck).im = 0 := rfl
@[simp] lemma im_mul (g h : deck) : (g * h).im = g.im + h.im := rfl
@[simp] lemma im_inv (g : deck) : g⁻¹.im = -g.im := rfl
@[simp] lemma im_zpow (g : deck) (n : ℤ) : (g^n).im = n * g.im := by
  change (n • (Multiplicative.toAdd g)).2 = n * (Multiplicative.toAdd g).2
  simp


end deck

def step (g : deck) : ℂ := ⟨g.re,g.im⟩

@[simp] lemma step_re (g : deck) : (step g).re = g.re := rfl
@[simp] lemma step_im (g : deck) : (step g).im = g.im := rfl

lemma step_injective : Function.Injective step := by
  intro g h he
  apply deck.ext
  · simpa using congrArg Complex.re he
  · simpa using congrArg Complex.im he

@[simp] lemma step_one : step 1 = 0 := by apply Complex.ext <;> simp
lemma step_mul (g h : deck) : step (g*h) = step g + step h := by apply Complex.ext <;> simp

instance : MulAction deck ℂ where
  smul g z := z + step g
  one_smul z := by change z + step 1 = _; simp
  mul_smul g h z := by
    change z + step (g*h) = z + step h + step g
    rw [step_mul]; abel

lemma smul_def (g : deck) (z : ℂ) : g • z = z + step g := rfl

private lemma coe_int_zero (n : ℤ) : ((n:ℝ) : UnitAddCircle) = 0 :=
  (AddCircle.coe_eq_zero_iff _).mpr ⟨n,by simp⟩

@[simp] lemma proj_step (g : deck) : proj (step g) = 0 :=
  Prod.ext (coe_int_zero g.re) (coe_int_zero g.im)

@[simp] lemma proj_smul (g : deck) (z : ℂ) : proj (g • z) = proj z := by
  rw [smul_def,proj_add,proj_step,add_zero]

lemma smul_injective (z : ℂ) : Function.Injective (fun g : deck ↦ g • z) :=
  fun _ _ he ↦ step_injective (add_left_cancel he)

lemma proj_eq {z w : ℂ} : proj z = proj w ↔ ∃ g : deck, g • z = w := by
  constructor
  · intro he
    have hz : proj (w-z) = 0 := by rw [proj_sub,he,sub_self]
    obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff 1 (x:=(w-z).re)).mp (congrArg Prod.fst hz)
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1 (x:=(w-z).im)).mp (congrArg Prod.snd hz)
    have h : step (deck.mk m n) = w-z := Complex.ext (by simpa using hm) (by simpa using hn)
    exact ⟨_,by rw [smul_def,h]; abel⟩
  · rintro ⟨g,rfl⟩
    exact (proj_smul _ _).symm

lemma tiles_square (a b : ℝ) : Tiles deck (square a b) := by
  intro z
  obtain ⟨w,hw,h⟩ := (proj_bij a b).surjOn (mem_univ (proj z))
  obtain ⟨g,rfl⟩ := proj_eq.mp h.symm
  exact ⟨g,hw,fun g' hg' ↦ smul_injective z
    ((proj_bij a b).injOn hg' hw ((proj_smul g' z).trans h.symm))⟩

lemma proper (s : Set ℂ) (hs : IsCompact s) :
    {g : deck | ∃ z ∈ s, g • z ∈ s}.Finite := by
  obtain ⟨C,hC⟩ := Metric.isBounded_iff.mp hs.isBounded
  obtain ⟨N,hN⟩ := exists_int_gt C
  refine ((finite_Icc (-N) N).image2 deck.mk (finite_Icc (-N) N)).subset ?_
  rintro g ⟨z,hz,hg⟩
  have hd := (hC hg hz).trans hN.le
  rw [smul_def,dist_eq_norm_sub,add_sub_cancel_left] at hd
  refine ⟨g.re,?_,g.im,?_,rfl⟩
  · rw [mem_Icc,← abs_le]
    exact_mod_cast (show |(g.re:ℝ)| ≤ N from (Complex.abs_re_le_norm _).trans hd)
  · rw [mem_Icc,← abs_le]
    exact_mod_cast (show |(g.im:ℝ)| ≤ N from (Complex.abs_im_le_norm _).trans hd)

def arena : Arena ℂ deck where
  hol g _ := holAt_id.fun_add holAt_const
  free z g h := smul_injective z (h.trans (one_smul _ _).symm)
  proper := proper
  Cusp := Empty
  bottom := 1
  one_le_bottom := le_rfl
  width := Empty.elim
  width_pos i := i.elim
  tube := Empty.elim
  ét_tube i := i.elim
  delta := Empty.elim
  tube_eq _ _ i := i.elim
  core := by
    intro h _
    refine ⟨closedBall 0 2, isCompact_closedBall .., fun z ↦ ?_⟩
    obtain ⟨g,⟨⟨hr₁,hr₂⟩,hi₁,hi₂⟩,_⟩ := tiles_square 0 0 z
    refine ⟨g,.inl ?_⟩
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_pos hr₁,abs_of_pos hi₁]; linarith
  escape _ _ := ⟨2,by norm_num,fun i ↦ i.elim⟩

/-- Level-one compactification is the torus. -/
def filling : arena.Filling ⊤ where
  X := Torus
  proj := Torus.proj
  ét_proj := Torus.ét_proj
  proj_eq := by intros; simp [Torus.proj_eq]
  disk := Empty.elim
  disk_source i := Empty.elim i
  disk_q i := Empty.elim i
  ends := by
    rw [surjective_proj.range_eq,compl_univ]
    symm
    apply eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨i,_⟩
    exact Empty.elim i
  center_eq i := Empty.elim i

end Torus
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
