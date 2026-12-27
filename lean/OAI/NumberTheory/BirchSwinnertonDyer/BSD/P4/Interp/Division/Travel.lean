module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.GridCriteria
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Division.TrackPatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Coupled
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.PropagationEstimates

/-!
Grid coupling for pairs of fixed tables.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Division
open BSD.Common CategoryTheory Set Filter Topology BSD.P2

open scoped BSD.Common.Analytic
open Propagation Module

variable {T : Tower} {G : GS ℚ} {ι : Type} [Fintype ι]
  {S : DivTable T} {D : Division T G} {b : Module.Basis ι ℤ G.betti}
  {σ : AlgebraicClosure ℚ →ₐ[ℚ] ℂ} {n : ℕ+}

lemma params {K : ℝ} (hk : 1 ≤ K) (R : ℝ) (a H : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (q : ℕ) (d c w : ℝ), 0 < q → 0 ≤ d → 0 ≤ c → 0 < w →
      ∃ (J r : ℕ) (η : ℝ), 1 ≤ J ∧ 0 < η ∧
        (∀ t : ℕ, (t:ℝ) ≤ K*J^2 → (t+1)*H ≤ r) ∧
        a * (3 * (2 * (r:ℝ) + 1)) ≤ η*q ∧
        R*(w+d+c) < J * η * w / K ∧
        3*η ≤ C * (1 + (d+c)/w) * (q : ℝ)^(-(1/8 : ℝ)) := by
  let L := ⌈K⌉₊
  let B : ℝ := (4*L+1)*(H:ℝ)
  obtain ⟨F,hF⟩ := exists_gt (max (a*(3*(2*B+1))) (max 1 (R*K)))
  obtain ⟨ha,hg⟩ := max_lt_iff.mp hF
  obtain ⟨hf1,hf⟩ := max_lt_iff.mp hg
  refine ⟨3*F,by linarith,fun q d c w hq hd hc hw => ?_⟩
  have hK := one_pos.trans_le hk
  have hf0 := one_pos.trans hf1
  let x := (q:ℝ)^(1/8:ℝ)
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hx : 1 ≤ x := Real.one_le_rpow hq' (by norm_num)
  have xp := one_pos.trans_le hx
  have hx3 : x ^ 3 ≤ q :=
    calc
      _ ≤ x ^ 8 := pow_le_pow_right₀ hx (by norm_num)
      _ = q := by unfold x; rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
  let J := ⌈x⌉₊
  have hj : x ≤ J := Nat.le_ceil _
  have hj' : (J:ℝ) ≤ 2*x := (Nat.ceil_lt_add_one xp.le).le.trans (by linarith only [hx])
  let r := (L*J^2+1)*H
  have hr : (r:ℝ) ≤ B*x^2 := by
    unfold r; push_cast
    calc
      _ ≤ (L*(2*x)^2+x^2)*(H:ℝ) := by gcongr; exact one_le_pow₀ hx
      _ = _ := by unfold B; ring
  let η := F * (1+(d+c)/w) / x
  have hη : 0 < η := by unfold η; positivity
  have h1 : F ≤ η*x := by
    rw [show η*x = _ from div_mul_cancel₀ _ xp.ne']
    exact le_mul_of_one_le_right hf0.le (le_add_of_nonneg_right (by positivity))
  refine ⟨J,r,η,by exact_mod_cast hx.trans hj,hη,fun t ht => ?_, ?_, ?_, ?_⟩
  · have ht' : (t:ℝ) ≤ L*(J:ℝ)^2 :=
      ht.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
    unfold r
    gcongr; exact_mod_cast ht'
  · calc
      _ ≤ a * (3 * (2 * (B*x^2) + x^2)) := by gcongr; exact one_le_pow₀ hx
      _ = a*(3*(2*B+1))*x^2 := by ring
      _ ≤ η*x*x^2 := mul_le_mul_of_nonneg_right (ha.le.trans h1) (by positivity)
      _ = η*x^3 := by ring
      _ ≤ _ := by gcongr
  · rw [lt_div_iff₀ hK]
    calc
      _ = R*K*(w+d+c) := by ring
      _ < F*(w+d+c) := mul_lt_mul_of_pos_right hf (by positivity)
      _ = x*η*w := by unfold η; field_simp; ring
      _ ≤ _ := by gcongr
  · rw [Real.rpow_neg (by positivity)]
    unfold η x
    exact le_of_eq (by ring)

variable [G.IsSemiAV] {W : Bool → DivTable T}
  (P : Package S W (Y:=G.space) D.f)
  (b : Basis ι ℤ G.betti) (B : ℝ)

lemma probes (R : ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (σ : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) (n : ℕ+) {w d c : ℝ}, 0 < w → 0 ≤ d → 0 ≤ c →
      ∀ {q : ℕ}, 0 < q → ∀ (s : Set (ι → ℕ)),
      ∃ (J : ℕ) (η : ℝ) (u bad : Set (S.Index n)),
        1 ≤ J ∧ 0 < η ∧
        R*(w+d+c) < J * η * w / P.K ∧
        3*η ≤ C * (1 + (d+c)/w) * (q : ℝ)^(-(1/8 : ℝ)) ∧
        ∑ b, bad.indicator (fun b => (b.mult:ℝ)) b ≤ η * T.deg n ∧
        ∀ {i} {A : D.Grid b σ (W i) n}, A.Bounded B → P.Probe σ.toRingHom J u bad (A.patch q s) := by
  let c := fun x : Backdrop S W => (compass D x.scene).some
  have := P.back_finite.to_subtype
  obtain ⟨H,hH⟩ := (eventually_all.mpr fun x : range P.back =>
    eventually_all.mpr fun i => (c x).size b (x.val.dest i) B).exists
  obtain ⟨C,hC,par⟩ := params P.ge R (Fintype.card ι) H
  refine ⟨C,hC,?_⟩
  intro σ n w d fee hw hd hf q hq s
  obtain ⟨J,r,η,hj,hη,hl,he,hsize,hε'⟩ := par q d fee w hq hd hf hw
  let τ := σ.toRingHom
  have hc : Guides (σ:=σ) (c (P.back τ)) (P.access τ) :=
    fun x => ((c (P.back τ)).exp x).trans (P.agree τ x).symm
  obtain ⟨X,hx⟩ := stamp hc (P.visits_src τ) b n
  have probe {i} {A : D.Grid b σ (W i) n} (ha : A.Bounded B) :
      P.Probe τ J (X.patch q s) (X.edge q r) (A.patch q s) := by
    intro a
    obtain ⟨g,hg,hg',h⟩ := track hc (P.visits_src τ) (P.visits τ i) hx ha
      (hH (rangeFactorization P.back τ) i) a
    exact ⟨g,hg,hg',fun l hlen x eq hx =>
      (iff_of_eq (congrArg (· ∈ s) (h l x eq q r hq (hl _ hlen) hx))).symm⟩
  exact ⟨J,η,_,_,hj,hη,hsize,hε',X.edge_cost q r hq he,fun h => probe h⟩

include P in
lemma run : ∃ C : ℝ, 1 ≤ C ∧ D.Coupling b S (W false) (W true) B C := by
  obtain ⟨C,hC,h⟩ := probes P b B (4*P.K)
  refine ⟨C,hC,?_⟩
  intro σ n w d c hw hd hc Y Z hy hz q hq s ε hε
  have hw' : 0 < (w:ℝ) := by positivity
  obtain ⟨J,η,u,bad,hJ,hη,hsize,hη',hb,h⟩ := h σ n hw' hd hc hq s
  refine Package.coupled (h hy) (h hz) hw hJ hη hb (lt_of_le_of_lt ?_ hsize) (hη'.trans hε)
  rw [max_eq_left (by positivity)]
  nlinarith only [P.ge,hd,hc,hw']

public lemma coupling_impl (D : Division T G) (b : Basis ι ℤ G.betti)
    (S U V : DivTable T) (B : ℝ) :
    ∃ C ≥ 1, D.Coupling b S U V B C := by
  let W : Bool → DivTable T := Bool.rec U V
  obtain ⟨P⟩ := exists_package (Y:=G.space) S W D.f
  exact run P b B

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Division
