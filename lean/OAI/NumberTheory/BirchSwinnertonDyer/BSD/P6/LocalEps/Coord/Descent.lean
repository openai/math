module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.B.PerfAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Tw

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}


open Common

namespace Coord

variable {V : CRep ℚ_[p] (Gp p)} (c : Coord V) {I J K : Band}

def diag (g : Gp p) (x : c.ι → B p J) : c.ι → B p J :=
  c.etAct g (fun i => g • x i)

lemma diag_add (g : Gp p) (x y : c.ι → B p J) :
    c.diag g (x+y) = c.diag g x + c.diag g y := by
  unfold diag
  rw [← map_add]
  simp [Pi.add_def]

lemma diag_smul (g : Gp p) (a : ℚ_[p]) (x : c.ι → B p J) :
    c.diag g (a • x) = a • c.diag g x := by
  unfold diag
  rw [← map_smul]
  simp only [Pi.smul_apply, smul_comm g]
  rfl

lemma diag_smulB (g : Gp p) (a : B p J) (x : c.ι → B p J) :
    c.diag g (a • x) = (g • a) • c.diag g x := by
  unfold diag
  rw [← etAct_smul]
  congr 1
  ext; simp [smul_mul']

lemma diag_mul (g h : Gp p) (x : c.ι → B p J) :
    c.diag (g*h) x = c.diag g (c.diag h x) := by
  unfold diag
  rw [etAct_mul]
  congr 1
  ext
  simp [etAct_apply, smul_comm g, Finset.smul_sum, mul_smul]

lemma diag_one (x : c.ι → B p J) : c.diag 1 x = x := by
  simp [diag,etAct_one]

private lemma norm_pi_eq {α : Type*} [Fintype α] {X : Type*} [SeminormedAddCommGroup X]
    {x y : α → X} (h : ∀ i, ‖x i‖ = ‖y i‖) : ‖x‖ = ‖y‖ :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun i => h i ▸ norm_le_pi_norm y i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => h i ▸ norm_le_pi_norm x i)

lemma norm_diag (hc : c.Integral) (g : Gp p) (x : c.ι → B p J) :
    ‖c.diag g x‖ = ‖x‖ := by
  rw [diag,norm_etAct c hc]
  apply norm_pi_eq
  intro i
  simpa using dist_smul g (x i) 0

@[fun_prop]
lemma continuous_diag (g : Gp p) :
    Continuous (c.diag (J:=J) g) :=
  (c.continuous_etAct g).comp (by fun_prop)

lemma continuous_diag' [IsModuleTopology ℚ_[p] V] :
    Continuous fun y : Gp p × (c.ι → B p J) => c.diag y.1 y.2 :=
  c.continuous_etAct'.comp (show Continuous
    (fun y : Gp p × (c.ι → B p J) => (y.1, fun i => y.1 • y.2 i)) by fun_prop)

def D (J : Band) : Submodule ℚ_[p] (c.ι → B p J) where
  carrier := {x | ∀ g ∈ H' p, c.diag g x = x}
  add_mem' {x y} hx hy g hg := by rw [diag_add,hx g hg,hy g hg]
  zero_mem' g _ := by simpa using c.diag_smul g 0 (0 : c.ι → B p J)
  smul_mem' a x hx g hg := by rw [diag_smul,hx g hg]

lemma mem_D (x : c.ι → B p J) :
    x ∈ c.D J ↔ ∀ g ∈ H' p, c.diag g x = x := Iff.rfl

instance D_complete : CompleteSpace (c.D J) := by
  have : IsClosed (c.D J : Set (c.ι → B p J)) := by
    change IsClosed {x : c.ι → B p J | ∀ g ∈ H' p, c.diag g x = x}
    simp only [_root_.Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (c.continuous_diag _) continuous_id
  exact this.completeSpace_coe

lemma diag_mem (g : Gp p) (x : c.D J) : c.diag g x.1 ∈ c.D J := by
  intro h hh
  rw [← diag_mul, show h*g = g * (g⁻¹*h*g) by group,
    diag_mul, (c.mem_D _).mp x.2 _ ((inferInstance : (H' p).Normal).conj_mem' h hh g)]

def gal (g : Gp p) : c.D J →L[ℚ_[p]] c.D J where
  toFun x := ⟨c.diag g x.1, c.diag_mem g x⟩
  map_add' _ _ := Subtype.ext (c.diag_add ..)
  map_smul' _ _ := Subtype.ext (c.diag_smul ..)
  cont := Continuous.subtype_mk ((c.continuous_diag _).comp continuous_subtype_val) _

lemma diag_res (h : J ≤ I) (x : c.ι → B p I) (g : Gp p) :
    c.diag g (fun i => B.res h (x i)) = fun i => B.res h (c.diag g x i) := by
  ext
  simp [diag,etAct_apply,B.res_gal]

lemma res_mem (h : J ≤ I) (x : c.D I) : (fun i => B.res h (x.1 i)) ∈ c.D J := by
  intro g hg
  rw [diag_res,(c.mem_D _).mp x.2 g hg]

def res (h : J ≤ I) : c.D I →L[ℚ_[p]] c.D J where
  toFun x := ⟨(fun i => B.res h (x.1 i)), c.res_mem h x⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add ..)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul ..)
  cont := by
    refine Continuous.subtype_mk (continuous_pi (fun i => ?_)) _
    exact (B.continuous_res h).comp (show Continuous (fun x : c.D I => x.1 i) from
      (continuous_apply i).comp continuous_subtype_val)

lemma res_gal (h : J ≤ I) (x : c.D I) (g : Gp p) :
    c.res h (c.gal g x) = c.gal g (c.res h x) :=
  Subtype.ext (c.diag_res h x.1 g).symm

lemma diag_phi (h : J.shift p ≤ I) (x : c.ι → B p I) (g : Gp p) :
    c.diag g (fun i => B.phi h (x i)) = fun i => B.phi h (c.diag g x i) := by
  ext
  simp [diag,etAct_apply,B.phi_gal]

lemma phi_mem (h : J.shift p ≤ I) (x : c.D I) : (fun i => B.phi h (x.1 i)) ∈ c.D J := by
  intro g hg
  rw [diag_phi,(c.mem_D _).mp x.2 g hg]

def phi (h : J.shift p ≤ I) : c.D I →L[ℚ_[p]] c.D J where
  toFun x := ⟨(fun i => B.phi h (x.1 i)), c.phi_mem h x⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add ..)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul ..)
  cont := by
    refine Continuous.subtype_mk (continuous_pi (fun i => ?_)) _
    exact (B.continuous_phi h).comp (show Continuous (fun x : c.D I => x.1 i) from
      (continuous_apply i).comp continuous_subtype_val)

lemma phi_gal (h : J.shift p ≤ I) (x : c.D I) (g : Gp p) :
    c.phi h (c.gal g x) = c.gal g (c.phi h x) :=
  Subtype.ext (c.diag_phi h x.1 g).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord
