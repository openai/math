module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Act.Efface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Passage.Chase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Live

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter
open scoped Topology

namespace Passage

/-- Data giving a two-term column and a map to continuous cochains. -/
structure Line (p : Nat.Primes) (R D E : Type) [CommRing R]
    [NormedAddCommGroup D] [Module R D] [NormedAddCommGroup E] [Module R E] where
  A : Act (Gp p) E
  lin (g) (r : R) (x) : A.a g (r • x) = r • A.a g x
  v : D →ₗ[R] D
  i : D →ₗ[R] E
  norm (x) : ‖i x‖ = ‖x‖
  exact (x) : A.Fixed x ↔ ∃ y, i y = x
  comm (x) : i (v x) = A.a (gamma p) (i x) - i x
  soft : ∃ J, Nonempty ((A.sub (H' p)).Soft J 1)

namespace Line

variable {R D E : Type} [CommRing R]
  [NormedAddCommGroup D] [Module R D] [NormedAddCommGroup E] [Module R E]
  (L : Line p R D E)

lemma fixed (x) : L.A.Fixed (L.i x) := (L.exact _).mpr ⟨_,rfl⟩

lemma inj : Function.Injective L.i := by
  rw [injective_iff_map_eq_zero]
  intro x h
  rwa [← norm_eq_zero,← L.norm,norm_eq_zero]

variable [ContinuousConstSMul R E]

abbrev rep : CRep R (Gp p) where
  V := E
  ρ := {
    toFun := fun g => ⟨L.A.a g, L.lin g⟩
    map_one' := LinearMap.ext L.A.one
    map_mul' := fun g h => LinearMap.ext (L.A.mul g h)
  }
  cont := L.A.continuous

abbrev T := L.rep.liveTrio

lemma d0 (x g) :
    L.T.d0 x g = L.A.a (g 0) (x Fin.elim0) - x Fin.elim0 :=
  CRep.d_zero ..

lemma d1 (x g) :
    (L.T.d1 x).val g = L.A.a (g 0) (x fun _ => g 1) - x (fun _ => g 0 * g 1) +
      x (fun _ => g 0) :=
  CRep.d_one ..

def base (x : E) : L.T.X0 := ContinuousMap.const _ x

lemma base_apply (x g) : L.base x g = x := rfl

lemma norm_base (x) : ‖L.base x‖ = ‖x‖ :=
  le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => le_rfl)
    ((L.base x).norm_coe_le_norm Fin.elim0)

def j : D →ₗ[R] L.T.X0 where
  toFun x := L.base (L.i x)
  map_add' _ _ := ContinuousMap.ext fun _ => map_add L.i _ _
  map_smul' _ _ := ContinuousMap.ext fun _ => map_smul L.i _ _

lemma j_apply (x g) : L.j x g = L.i x := rfl

lemma norm_j (x) : ‖L.j x‖ = ‖x‖ :=
  (L.norm_base _).trans (L.norm x)

lemma norm_d0 [IsUltrametricDist E] (ht : L.A.Tight) (x) :
    ‖L.T.d0 x‖ ≤ ‖x‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  intro g
  rw [d0]
  exact cap_sub ((ht ..).trans (x.norm_coe_le_norm _)) (x.norm_coe_le_norm _)

variable [IsUltrametricDist E] [CompleteSpace E] [NormedSpace ℚ_[p] E]

def inflate (x) := (L.fixed x).exists_infl.choose

omit [ContinuousConstSMul R E] in
lemma infl (x) : L.A.Infl (L.i x) (L.inflate x) :=
  (L.fixed x).exists_infl.choose_spec

def k : D →ₗ[R] L.T.X1 where
  toFun x := ⟨fun g => L.inflate x (g 0), by fun_prop⟩
  map_add' x y := by
    have h := L.infl (x+y)
    rw [map_add] at h
    exact ContinuousMap.ext fun g =>
      DFunLike.congr_fun (h.unique ((L.infl x).add (L.infl y))) (g 0)
  map_smul' r x := by
    let f : E →+ E := ⟨⟨(r • ·), smul_zero _⟩, smul_add _⟩
    have h := L.infl (r • x)
    rw [map_smul] at h
    have h' : L.A.Infl (r • L.i x) (r • L.inflate x) :=
      (L.infl x).map f (fun g y => (L.lin g r y).symm) _ (fun _ => rfl)
    exact ContinuousMap.ext fun g => DFunLike.congr_fun (h.unique h') (g 0)

lemma k_apply (x g) : L.k x g = L.inflate x (g 0) := rfl

lemma k_gamma (x) : L.k x (fun _ => gamma p) = L.i x := (L.infl x).val

lemma norm_k (ht : L.A.Tight) (x) : ‖L.k x‖ = ‖x‖ := by
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro g
    rw [k_apply]
    exact ((L.inflate x).norm_coe_le_norm _).trans (((L.infl x).bound ht).trans_eq (L.norm x))
  · rw [← L.norm x, ← L.k_gamma]
    exact ContinuousMap.norm_coe_le_norm ..

lemma cover_bound {x} (hx : L.T.d1 x = 0) (η : ℝ) (hη : 1 < η) :
    ∃ y z, x = L.k y - L.T.d0 z ∧ ‖z‖ ≤ η * ‖x‖ ∧
      (L.A.Tight → ‖y‖ ≤ η * ‖x‖) := by
  let f : C(Gp p,E) := ⟨fun g => x fun _ => g, by fun_prop⟩
  have hf : L.A.Cross f := by
    intro g h
    have e := L.d1 x ![g,h]
    rw [hx] at e
    replace e : (0 : E) = L.A.a g (f h) - f (g*h) + f g := e
    linear_combination (norm := abel) e
  obtain ⟨J,⟨S⟩⟩ := L.soft
  obtain ⟨z₀,x₀,h₀,n₀⟩ := S.split hf η hη
  obtain ⟨y,hy⟩ := (L.exact _).mp h₀.fixed
  rw [← hy] at h₀
  have same := (L.infl y).unique h₀
  let z := -L.base z₀
  have he : x = L.k y - L.T.d0 z := by
    unfold z
    rw [map_neg,sub_neg_eq_add]
    refine ContinuousMap.ext fun g => ?_
    rw [ContinuousMap.add_apply,L.k_apply,same,ContinuousMap.sub_apply,L.d0,base_apply,
      Act.δ_apply,sub_add_cancel]
    exact congrArg x (funext fun i => congrArg g (Subsingleton.elim ..))
  have nz : ‖z‖ ≤ η * ‖x‖ := by
    unfold z
    rw [norm_neg,norm_base]
    rw [one_mul] at n₀
    exact n₀.trans (mul_le_mul_of_nonneg_left
      ((f.norm_le (norm_nonneg _)).mpr fun _ => x.norm_coe_le_norm _) (zero_lt_one.trans hη).le)
  refine ⟨y,z,he,nz, fun ht => ?_⟩
  rw [← L.norm_k ht, ← (eq_sub_iff_add_eq.mp he)]
  exact cap_add (le_mul_of_one_le_left (norm_nonneg _) hη.le) ((L.norm_d0 ht _).trans nz)

private lemma two (g : Fin 2 → Gp p) : ![g 0, g 1] = g := by
  funext i; fin_cases i <;> rfl

lemma top_bound (z : L.T.X2) (η : ℝ) (hη : 1 < η) :
    ∃ y, L.T.d1 y = z ∧ (L.A.Tight → ‖y‖ ≤ η * ‖z‖) := by
  let f : C(Gp p × Gp p,E) := ⟨fun gh => z.val ![gh.1,gh.2], by
    refine z.val.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd⟩
  obtain ⟨J,⟨S⟩⟩ := L.soft
  obtain ⟨a,ha,na⟩ := S.vanishing f (fun g h k =>
    (L.rep.d_two z.val g h k).symm.trans (DFunLike.congr_fun
      (show L.rep.d 2 z.val = 0 from z.property) _)) η hη
  let y : L.T.X1 := ⟨fun g => a (g 0), by fun_prop⟩
  refine ⟨y, Subtype.ext (ContinuousMap.ext fun g => ?_), fun ht => ?_⟩
  · rw [d1]
    exact (ha _ _).trans (congrArg z.val (two g))
  · have nf : ‖f‖ ≤ ‖z‖ :=
      (f.norm_le (norm_nonneg _)).mpr fun _ => z.val.norm_coe_le_norm _
    have ny : ‖y‖ ≤ ‖a‖ :=
      (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => a.norm_coe_le_norm _
    exact ny.trans ((na ht).trans (mul_le_mul_of_nonneg_left nf (zero_lt_one.trans hη).le))

lemma dj (x) : L.T.d0 (L.j x) = L.k (L.v x) := by
  have h := L.infl (L.v x)
  rw [L.comm] at h
  refine ContinuousMap.ext fun g => ?_
  rw [d0,j_apply,k_apply,h.unique (L.fixed x).infl_delta]
  rfl

lemma ik : Function.Injective L.k := by
  intro x y h
  apply L.inj
  rw [← L.k_gamma,← L.k_gamma,h]

lemma rise {x y} (h : L.T.d0 x = L.k y) : ∃ z, L.j z = x := by
  have hx : L.A.Fixed (x Fin.elim0) := by
    intro g hg
    have e := DFunLike.congr_fun h (fun _ => g)
    rw [d0,k_apply,(L.infl y).low g hg,sub_eq_zero] at e
    exact e
  obtain ⟨z,hz⟩ := (L.exact _).mp hx
  exact ⟨z, ContinuousMap.ext fun g => hz.trans (congrArg x (Subsingleton.elim _ g))⟩

def column : Column L.T D where
  v := L.v
  j := L.j
  k := L.k
  dj := L.dj
  dk x := Subtype.ext (ContinuousMap.ext fun g => by
    rw [d1,k_apply,k_apply,k_apply,(L.infl x).cross]
    change _ = (0:E)
    abel)
  ij _ _ h := L.inj (DFunLike.congr_fun h Fin.elim0)
  ik := L.ik
  rise := L.rise
  cover h := by
    obtain ⟨y,z,e,-⟩ := L.cover_bound h _ one_lt_two
    exact ⟨y,z,e⟩
  top x := by
    obtain ⟨y,e,-⟩ := L.top_bound x _ one_lt_two
    exact ⟨y,e⟩

lemma lower (ht : L.A.Tight) (η c : ℝ) (hη : 1 < η) (hc : 1 ≤ c)
    (hb : ∀ x, ‖x‖ ≤ c * ‖L.v x‖) (x) :
    ‖x‖ ≤ c * (η * ‖L.T.d0 x‖) := by
  obtain ⟨y,z,e,nz,ny⟩ := L.cover_bound (L.T.sq x) η hη
  have h : L.T.d0 (x+z) = L.k y := by rw [map_add]; exact eq_sub_iff_add_eq.mp e
  obtain ⟨a,ha⟩ := L.rise h
  rw [← ha,dj] at h
  specialize hb a
  rw [L.ik h,← L.norm_j a,ha] at hb
  have hp := (zero_lt_one.trans hη).le
  exact (show ‖x‖ = ‖x+z-z‖ by rw [add_sub_cancel_right]).trans_le
    (cap_sub (hb.trans (mul_le_mul_of_nonneg_left (ny ht) (zero_le_one.trans hc)))
      (nz.trans (le_mul_of_one_le_left (by positivity) hc)))

lemma onto (hv : Function.Surjective L.v) {x} (hx : L.T.d1 x = 0) :
    ∃ y, L.T.d0 y = x := by
  obtain ⟨y,z,e,-⟩ := L.cover_bound hx _ one_lt_two
  obtain ⟨a,rfl⟩ := hv y
  exact ⟨L.j a - z, by rw [map_sub,dj,← e]⟩

variable {S D' E' : Type} [CommRing S]
  [NormedAddCommGroup D'] [Module S D'] [NormedAddCommGroup E'] [Module S E']
  [ContinuousConstSMul S E']
  (L' : Line p S D' E') {σ : R →+* S}
  (f : CRep.SHom σ L.rep L'.rep)

omit [IsUltrametricDist E] [CompleteSpace E] [NormedSpace ℚ_[p] E] in
lemma map_j {x x'} (h : f (L.i x) = L'.i x') :
    f.live.f0 (L.j x) = L'.j x' := ContinuousMap.ext fun _ => h

lemma map_k [IsUltrametricDist E'] [CompleteSpace E'] [NormedSpace ℚ_[p] E']
    {x x'} (h : f (L.i x) = L'.i x') :
    f.live.f1 (L.k x) = L'.k x' := by
  let d : C(Gp p,E') := ⟨fun g => f (L.inflate x g), f.cont.comp (L.inflate x).continuous⟩
  have hd : L'.A.Infl (L'.i x') d := by
    rw [← h]
    exact (L.infl x).map f.hom.toAddMonoidHom f.comm _ fun _ => rfl
  exact ContinuousMap.ext fun g => DFunLike.congr_fun (hd.unique (L'.infl _)) (g 0)

end Line
end Passage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
