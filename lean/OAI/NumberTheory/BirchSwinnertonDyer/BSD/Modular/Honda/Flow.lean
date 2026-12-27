module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Honda.Taylor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpAnalytic

/-!
# The invariant derivation and arithmetic of the exponential
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.Modular.Honda

open Common Sch Topology

section
variable {G : GS ℚ} (c : G.space.AffChart) (v : G.Lie)

def D : c.S →+ c.S :=
  AddMonoidHom.mk' (fun s => c.dcoord c.contains_pt s
    ((G.tangentLie c.pt).symm (G.lieBaseChange c.a v))) (by
      intro s t; unfold AffChart.dcoord; rw [c.dsplit_add]; rfl)

lemma D_apply (s : c.S) :
    D c v s = c.dcoord c.contains_pt s
      ((G.tangentLie c.pt).symm (G.lieBaseChange c.a v)) := rfl

lemma D_mul (s t : c.S) :
    D c v (s*t) = s * D c v t + t * D c v s := by
  rw [D_apply]
  unfold AffChart.dcoord
  rw [c.dsplit_mul,c.coord_pt,c.coord_pt]
  rfl

lemma D_one : D c v 1 = 0 := by simpa using D_mul c v 1 1

lemma D_nsmul (n : ℕ) (s : c.S) :
    D c (n • v) s = n • D c v s := by
  rw [D_apply,D_apply,map_nsmul,map_nsmul,map_nsmul]

lemma D_coord {A : Type} [CommRing A] {a : ℚ →+* A} {x : G.pt a}
    (hx : c.contains x) (s : c.S) :
    c.coord (D c v s) x = c.dcoord hx s
      ((G.tangentLie x).symm (G.lieBaseChange a v)) := by
  rw [← G.lieMap_lieBaseChange _ (c.lift_a hx),
    G.tangentLie_symm_map c.pt _ _ (c.map_lift hx), c.dcoord_map c.contains_pt]
  exact c.coord_of_contains hx _

def sail : ℂ →+ G.pts ℂ :=
  AddMonoidHom.mk' (fun z => G.expOver ℂ (z • G.lieExtend ℂ v))
    (fun _ _ => by rw [add_smul,map_add])

lemma sail_apply (z : ℂ) :
    sail v z = G.expOver ℂ (z • G.lieExtend ℂ v) := rfl

lemma analytic_sail [G.IsSmooth] (z : ℂ) : G.AnalyticPtAt (sail v) z :=
  (G.analyticPtAt_expOver _).comp (by fun_prop)

lemma sail_deriv_zero [G.IsSmooth] (hc : c.contains (0 : G.pts ℂ)) (s : c.S) :
    deriv (fun z => c.coord s (sail v z)) 0 =
      c.dlieAt hc s (G.lieExtend ℂ v) := by
  have hv : HasDerivAt (fun z : ℂ => z • G.lieExtend ℂ v) (G.lieExtend ℂ v) 0 := by
    simpa using (hasDerivAt_id' (0:ℂ)).smul_const (G.lieExtend ℂ v)
  exact ((c.hasFDeriv_coord_exp hc s).comp_hasDerivAt_of_eq 0 hv (zero_smul ..).symm).deriv

open PowerSeries

def first : ℂ⟦X⟧ →+* TrivSqZeroExt ℂ ℂ where
  toFun t := ⟨constantCoeff t, coeff 1 t⟩
  map_zero' := by ext <;> simp
  map_add' := by intros; ext <;> simp
  map_one' := by ext <;> simp
  map_mul' := by
    intros; ext <;> simp [coeff_one_mul]
    ring

lemma first_C : first.comp C = SplitSq.incl ℂ ℂ := by
  ext <;> simp [first]

local notation "iℂ" => algebraMap ℚ ℂ

def tangent : G.pt (C.comp iℂ) →+ G.pt ((SplitSq.incl ℂ ℂ).comp iℂ) :=
  G.map first (by rw [← RingHom.comp_assoc,first_C])

lemma Stamp.first_coord {x : ℂ → G.pts ℂ} {t : G.pt (C.comp iℂ)}
    (h : Stamp G x t) (hc : c.contains (x 0)) :
    c.contains (tangent t) ∧ ∀ s, c.coord s (tangent t) =
      (c.coord s (x 0),deriv (fun z => c.coord s (x z)) 0) := by
  obtain ⟨ht,k⟩ := h.chart c hc
  refine ⟨c.contains_map ht _ _,fun s => (c.coord_map ht first _ s).trans ?_⟩
  rw [k]; simp [first,coeff_one_jet]

lemma Stamp.constant (w : G.pts ℂ) :
    Stamp G (fun _ => w) (G.map C rfl w) := by
  obtain ⟨c,hc⟩ := G.space.exists_affChart_contains w
  exact Stamp.of_chart GS.analyticPtAt_const c hc (c.contains_map hc _ _)
    fun s => (c.coord_map hc C rfl s).trans (jet_const _).symm

lemma sail_tangent [G.IsSmooth] {t} (h : Stamp G (sail v) t) :
    tangent t = (G.lieExtend ℂ v).val := by
  obtain ⟨c,hc⟩ := G.space.exists_affChart_contains (0 : G.pts ℂ)
  obtain ⟨ht,k⟩ := h.first_coord c (by rw [map_zero]; exact hc)
  rw [← G.tangentLie_zero_symm_gval]
  apply c.eq_of_coord_eq ht (c.contains_split hc _)
  intro s
  rw [k,map_zero,sail_deriv_zero c v hc]
  apply TrivSqZeroExt.ext
  · exact (c.fst_coord hc s _).symm
  · rfl

lemma sail_ode [G.IsSmooth] {z : ℂ} (hc : c.contains (sail v z)) (s : c.S) :
    deriv (fun t => c.coord s (sail v t)) z =
      c.coord (D c v s) (sail v z) := by
  obtain ⟨t,h⟩ := exists_stamp (analytic_sail v 0)
  let tc : G.pt (C.comp iℂ) := G.map C rfl (sail v z)
  have h' : Stamp G (fun u => sail v (u+z)) (t + tc) :=
    (h.add (Stamp.constant _)).congr (.of_forall fun _ => (map_add ..).symm)
  have k := (h'.first_coord c (by simpa using hc)).2 s
  have e : tangent (t+tc) = Split.gval
      ((G.tangentLie (sail v z)).symm (G.lieExtend ℂ v)) := by
    rw [map_add,sail_tangent v h,G.tangentLie_symm_gval,Split.zero_gval]
    exact congrArg (_ + ·) (G.map_map_eq first_C _)
  rw [e,deriv_comp_add_const (fun u => c.coord s (sail v u)),zero_add] at k
  rw [D_coord c v hc]
  exact congrArg TrivSqZeroExt.snd k.symm

lemma sail_iterated [G.IsSmooth] (hc : c.contains (0 : G.pts ℂ)) (s : c.S) (n : ℕ) :
    iteratedDeriv n (fun t => c.coord s (sail v t)) 0 =
      c.coord ((D c v)^[n] s) (0 : G.pts ℂ) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, ← ih]
    have hz : c.contains (sail v 0) := by rw [map_zero]; exact hc
    apply EventuallyEq.iteratedDeriv_eq
    exact ((c.analyticPtAt_iff hz).mp (analytic_sail v 0)).1.mono fun _ h => sail_ode c v h s

def run (s : c.S) (z : ℂ) := c.coord s (sail v z)


lemma sail_rational [G.IsSmooth] (hc : c.contains (0 : G.pt (.id ℚ))) (s : c.S) :
    jet (run c v s) ∈ swarm rats := by
  refine mem_swarm.mpr fun n => ?_
  unfold run
  rw [coeff_jet,sail_iterated c v (c.contains_zero hc _),c.coord_zero hc,div_eq_mul_inv]
  exact mul_mem (rats_cast _) (rats_inv (natCast_mem ..))

end

local notation "iℂ" => algebraMap ℚ ℂ
open PowerSeries
variable {G : GS ℚ}

/-- A little presentation around the origin. -/
structure Palette (G : GS ℚ) where
  c : G.space.AffChart
  origin : c.contains (0 : G.pt (.id ℚ))
  n : ℕ
  w : Fin n → c.S
  centered (i) : c.coord (w i) (0 : G.pt (.id ℚ)) = 0
  gen (P : c.S → Prop) :
    (∀ i, P (w i)) → (∀ q, P (c.a q)) →
    (∀ x y, P x → P y → P (x+y)) →
    (∀ x y, P x → P y → P (x*y)) → ∀ s, P s

namespace Palette

variable (P : Palette G) (v : G.Lie) {A : Type} [CommRing A]

lemma origin' (a : ℚ →+* A) : P.c.contains (0 : G.pt a) :=
  P.c.contains_zero P.origin a

lemma centered' (i) (a : ℚ →+* A) : P.c.coord (P.w i) (0 : G.pt a) = 0 := by
  rw [P.c.coord_zero P.origin, P.centered,map_zero]

lemma separate {a : ℚ →+* A} {x y : G.pt a}
    (hx : P.c.contains x) (hy : P.c.contains y)
    (e : ∀ i, P.c.coord (P.w i) x = P.c.coord (P.w i) y) : x = y := by
  apply P.c.eq_of_coord_eq hx hy
  simp only [P.c.coord_of_contains hx,P.c.coord_of_contains hy] at *
  refine P.gen _ e (fun q => ?_) ?_ ?_
  · exact RingHom.congr_fun ((P.c.lift_a hx).trans (P.c.lift_a hy).symm) q
  · intro x y h g; rw [map_add,map_add,h,g]
  · intro x y h g; rw [map_mul,map_mul,h,g]

def track (i : Fin P.n) : ℂ → ℂ := run P.c v (P.w i)
def wave (i : Fin P.n) := jet (P.track v i)

lemma track_zero (i) : P.track v i 0 = 0 := by
  unfold track run
  rw [map_zero,P.centered']

lemma wave_zero (i) : constantCoeff (P.wave v i) = 0 := by simp [wave,P.track_zero]

lemma track_analytic [G.IsSmooth] (i) : AnalyticAt ℂ (P.track v i) 0 :=
  (analytic_sail v 0).coord P.c (by rw [map_zero]; exact P.origin' _) _

lemma wave_rational [G.IsSmooth] (i) : P.wave v i ∈ swarm rats :=
  sail_rational P.c v P.origin _

lemma wave_nonzero [G.IsSmooth] (hv : G.lieExtend ℂ v ≠ 0) :
    ∃ i, coeff 1 (P.wave v i) ≠ 0 := by
  by_contra! hn
  apply hv
  obtain ⟨t,h⟩ := exists_stamp (analytic_sail v 0)
  obtain ⟨ht,he⟩ := h.first_coord P.c (by rw [map_zero]; exact P.origin' _)
  have h0 : tangent t = 0 := by
    apply P.separate ht (P.origin' _)
    intro i
    rw [P.centered',he,map_zero,P.centered',← coeff_one_jet]
    exact TrivSqZeroExt.ext rfl (hn i)
  rw [sail_tangent v h] at h0
  exact GS.Lie.ext h0

def grid : Subring P.c.S := Subring.closure (Set.range P.w)

lemma w_grid (i) : P.w i ∈ P.grid := Subring.subset_closure ⟨i,rfl⟩

lemma multiple_grid (s : P.c.S) : ∃ n : ℕ, n ≠ 0 ∧ n • s ∈ P.grid := by
  revert s
  refine P.gen _ (fun i => ⟨1,one_ne_zero, by simpa using P.w_grid i⟩) ?_ ?_ ?_
  · intro q
    refine ⟨q.den,q.den_ne_zero,?_⟩
    rw [← map_nsmul,nsmul_eq_mul, Rat.den_mul_eq_num,map_intCast]
    exact intCast_mem ..
  · rintro x y ⟨m,hm,h⟩ ⟨n,hn,k⟩
    refine ⟨m*n,mul_ne_zero hm hn,?_⟩
    rw [smul_add,mul_smul m n y,mul_comm m,mul_smul]
    exact add_mem (nsmul_mem h _) (nsmul_mem k _)
  · rintro x y ⟨m,hm,h⟩ ⟨n,hn,k⟩
    refine ⟨m*n,mul_ne_zero hm hn,?_⟩
    rw [mul_smul,← mul_smul_comm, ← smul_mul_assoc]
    exact mul_mem h k

lemma stabilize : ∃ n : ℕ, n ≠ 0 ∧
    ∀ s ∈ P.grid, D P.c (n • v) s ∈ P.grid := by
  choose d hd h using fun i => P.multiple_grid (D P.c v (P.w i))
  let n := ∏ i, d i
  refine ⟨n,Finset.prod_ne_zero_iff.mpr (fun i _ => hd i),fun s hs => ?_⟩
  induction hs using Subring.closure_induction with
  | mem s hw =>
    obtain ⟨i,rfl⟩ := hw
    obtain ⟨k,e⟩ : d i ∣ n := Finset.dvd_prod_of_mem d (Finset.mem_univ _)
    rw [D_nsmul,e,mul_comm,mul_smul]
    exact nsmul_mem (h i) k
  | zero => simp
  | one => rw [D_one]; exact zero_mem _
  | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
  | neg _ _ h => rw [map_neg]; exact neg_mem h
  | mul x y hx hy h k =>
    rw [D_mul]; exact add_mem (mul_mem hx k) (mul_mem hy h)

lemma grid_value {s} (hs : s ∈ P.grid) : P.c.coord s (0 : G.pts ℂ) ∈ ints := by
  rw [P.c.coord_of_contains (P.origin' _)]
  induction hs using Subring.closure_induction with
  | mem s hw =>
    obtain ⟨i,rfl⟩ := hw
    rw [← P.c.coord_of_contains, P.centered']
    exact zero_mem _
  | zero => simp
  | one => simp
  | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
  | neg _ _ h => rw [map_neg]; exact neg_mem h
  | mul _ _ _ _ h k => rw [map_mul]; exact mul_mem h k

structure Tuned : Prop where
  nonzero : G.lieExtend ℂ v ≠ 0
  factorial (i n) : coeff n (P.wave v i) * n.factorial ∈ ints

lemma exists_tuned [G.IsSmooth] (hv : G.lieExtend ℂ v ≠ 0) :
    ∃ u, P.Tuned u := by
  obtain ⟨m,hm,h⟩ := P.stabilize v
  refine ⟨m • v,?_,fun i n => ?_⟩
  · rw [map_nsmul]
    have : IsAddTorsionFree (G.LieOver ℂ) := .of_module_rat _
    exact (smul_ne_zero hm hv)
  · unfold wave track run
    rw [coeff_jet,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero),
      sail_iterated P.c _ (P.origin' _)]
    apply P.grid_value
    induction n with
    | zero => exact P.w_grid i
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact h _ ih

end Palette
end BSD.Modular.Honda

end OAI.NumberTheory.BirchSwinnertonDyer
