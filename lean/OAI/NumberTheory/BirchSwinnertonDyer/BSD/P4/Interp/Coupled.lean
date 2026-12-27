module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Scale

/-!
# Propagation implies coupling
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common CategoryTheory

namespace BSD.P4.Interp

local notation "Ω" => AlgebraicClosure ℚ

namespace Propagation

open BSD.P2 Filter Masks

section

variable {P : Pencil} {a : ℚ} {I I' : Type} {T : Table P a I} {T' : Table P a I'}
  {e : AlgebraicClosure ℚ →+* ℂ} {s : Set I} {s' : Set I'}

private lemma vacuous {D f : ℝ} : T.Suppressed T' e D f s s' 1 := by
  intro ε hε
  filter_upwards with n
  intro k
  refine ⟨⊥, ?_, ?_⟩
  · unfold DimGE
    rw [sub_self]
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans (by positivity)
  · intro z hz hz1
    obtain rfl : z = 0 := hz
    constructor <;> exact fun _ _ => ⟨0, by simp; positivity, by simp [JetZero]⟩

lemma coupled_trivial {d c η : ℝ} (h : 1 ≤ η) : T.CoupledOver T' e s s' d c η := by
  obtain ⟨D,hD,hD'⟩ : ∃ D > 0, 2*(d+2*c) < D := by
    obtain ⟨D,hD⟩ := exists_gt (max 0 (2*(d+2*c)))
    exact ⟨D,max_lt_iff.mp hD⟩
  exact ⟨D,hD,2,by norm_num, by rw [← lt_sub_iff_add_lt',div_lt_iff₀ hD]; linarith,
    1,1,by linarith,vacuous,vacuous⟩

end

namespace Package
open scoped BSD.Common.Analytic

variable {T : Tower} {S : DivTable T} {ι : Type} {U : ι → DivTable T} {Y : Sch ℚ}
  {f : T.O ⟶ Y.bc (algebraMap ℚ (AlgebraicClosure ℚ))}
  {n : ℕ+} {i j : ι}

/-- Probe from each target center: for use with masks whose probed source
centers agree on the mask bit, except at a common set of bad centers. -/
def Probe (P : Package S U f) (σ : Emb) (J : ℕ)
    (s bad : Set (S.Index n)) (u : Set ((U i).Index n)) : Prop :=
  ∀ a, ∃ g, (P.access σ).Lift g ∧
    g (((P.back σ).dest i).d a.base 0) = (T.X n).map σ rfl a.pt ∧
    ∀ l : (P.back σ).scene.Word, l.length ≤ P.K * J^2 →
      ∀ b : S.Index n,
        g ((P.back σ).scene.act l ((P.back σ).source.d b.base 0)) =
          (T.X n).map σ rfl b.pt →
        b ∉ bad → (a ∈ u ↔ b ∈ s)

variable {P : Package S U f} {σ : Emb} {w : ℚ} {J : ℕ} {η D : ℝ}
  {s bad : Set (S.Index n)} {u : Set ((U i).Index n)} {v : Set ((U j).Index n)}

lemma Probe.compl (h : P.Probe σ J s bad u) : P.Probe σ J sᶜ bad uᶜ := by
  intro a
  obtain ⟨g,hg,eq,h⟩ := h a
  exact ⟨g,hg,eq,fun l hl b hb hb' => not_congr (h l hl b hb hb')⟩


section
variable {V W : DivTable T} {v : Set (V.Index n)} {w' : Set (W.Index n)}

abbrev Cloud (S : DivTable T) (n : ℕ+) (w : ℚ) :=
  Set (S.Index n) → (k : ℕ) → (S.Col n w k → ℂ) → Prop

def Thick (fog : Cloud S n w) (η : ℝ) : Prop :=
  ∀ keep, ∀ᶠ m in atTop,
    let k := Nat.factorial m
    ∃ X : Submodule ℂ (S.Col n w k → ℂ), DimGE X (mass keep - η) ∧
      ∀ z ∈ X, ‖z‖ ≤ 1 → fog keep k z

def Obscures (fog : Cloud S n w) (σ : Emb) (D : ℝ)
    (keep : Set (S.Index n)) (v : Set (V.Index n)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
    let k := Nat.factorial m
    ∃ X : Submodule ℂ (S.Col n w k → ℂ), DimGE X (1-ε/2) ∧
      ∀ z ∈ X, ‖z‖ ≤ 1 → fog keep k z →
        ∀ a ∈ v, (V.table S n w).SmallJet σ k D ε a (V.depth w a * 2) z


variable {fog : Cloud S n w}

private lemma suppressed (h : Thick fog η)
    (hl : Obscures fog σ D s v) (hr : Obscures fog σ D s w') :
    (V.table S n w).Suppressed (W.table S n w) σ D 2 v w' (1 - mass s + η) := by
  intro ε hε
  filter_upwards [h s, hl ε hε, hr ε hε] with m h h1 h2
  obtain ⟨V0,hV,h⟩ := h
  obtain ⟨V1,hV1,h1⟩ := h1
  obtain ⟨V2,hV2,h2⟩ := h2
  refine ⟨V0 ⊓ (V1 ⊓ V2), ?_, fun z hz hnorm =>
    ⟨h1 z hz.2.1 hnorm (h z hz.1 hnorm), h2 z hz.2.2 hnorm (h z hz.1 hnorm)⟩⟩
  rw [dimGE_loss] at hV hV1 hV2 ⊢
  exact ((loss_inf ..).trans (add_le_add hV ((loss_inf ..).trans (add_le_add hV1 hV2)))).trans
    (le_of_eq (by ring))

lemma mass_split (s bad : Set (S.Index n)) :
    mass (sᶜ \ bad) + mass (s \ bad) + mass bad = 1 := by
  classical
  have hd : (0:ℝ) < T.deg n := by exact_mod_cast T.deg_pos n
  unfold mass
  rw [← add_div,← add_div,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  have eq (m : S.Index n → ℝ) (b) :
      (sᶜ \ bad).indicator m b + (s \ bad).indicator m b + bad.indicator m b = m b := by
    by_cases h1 : b ∈ s <;> by_cases h2 : b ∈ bad <;> simp [Set.indicator,h1,h2]
  simp_rw [eq]
  rw [← Nat.cast_sum,DivTable.sum_mult_index,div_self hd.ne']

lemma mass_compl (bad : Set (S.Index n)) : mass badᶜ = 1 - mass bad := by
  have z : mass (∅ : Set (S.Index n)) = 0 := by simp [mass]
  rw [eq_sub_iff_add_eq]
  simpa [z,Set.sdiff_eq] using mass_split ∅ bad

lemma Thick.coupled (h : Thick fog η)
    (hl : Obscures fog σ D (sᶜ \ bad) v)
    (hr : Obscures fog σ D (sᶜ \ bad) w')
    (hl' : Obscures fog σ D (sᶜᶜ \ bad) vᶜ)
    (hr' : Obscures fog σ D (sᶜᶜ \ bad) w'ᶜ)
    (hbad : mass bad ≤ η)
    {d c : ℝ} (hD : 2*max (d+2*c) 0 < D) {ε : ℝ} (hε : 3*η ≤ ε) :
    (V.table S n w).CoupledOver (W.table S n w) σ v w' d c ε := by
  have hpos : 0 < D := lt_of_le_of_lt (mul_nonneg (by norm_num) (le_max_right ..)) hD
  have hm : 1/2 + (d+2*c)/D < 1 := by
    rw [← lt_sub_iff_add_lt',div_lt_iff₀ hpos]
    linarith only [hD,le_max_left (d+2*c) (0:ℝ)]

  refine ⟨D,hpos,2,by norm_num,hm,_,_,?_, suppressed h hl hr, suppressed h hl' hr'⟩
  rw [compl_compl]
  linarith only [hbad,hε,mass_split s bad]

end

open Real (exp)

private def fog (P : Package S U f) (σ : Emb) (J : ℕ) (η : ℝ) :
    Cloud S n w :=
  fun keep k z =>
    ∀ g, (P.access σ).Lift g →
      (∀ l : (P.back σ).scene.Word, l.length ≤ P.K * J^2 →
        ∀ b, (P.back σ).source.Touches (g ∘ (P.back σ).scene.act l) b → b ∉ keep) →
      ∀ i a, ((P.back σ).dest i).Touches g a →
        ∀ x ∈ ((P.back σ).dest i).disk, ‖(P.dst σ i).view a z x‖ ≤
          exp (k * (P.K*w/4 - J*η*w))

private lemma thick (P : Package S U f)
    (hw : 0 < w) (hJ : 1 ≤ J) (hη : 0 < η) (hη' : η ≤ 1/3) :
    Thick (P.fog (n:=n) (w:=w) σ J η) η := by
  intro keep
  filter_upwards [P.spins σ n hw hJ hη hη'] with m hm
  obtain ⟨B,hB⟩ := hm
  obtain ⟨Y,y0,out⟩ := (hB keep).2 (le_refl 0) 0 (fun _ _ => Scene.Bobbin.zero)
  refine ⟨_,(hB keep).1,fun z hz hn g lift far i a touch x hx => ?_⟩
  simpa [y0 rfl] using (out z hz hn g lift 1 (Scene.Bobbin.one le_rfl)
    (fun l hl b hb m => (far l hl b hb m).elim)).2 i a touch x hx

/-- Cauchy on a subdisk. -/
lemma cauchy {V : DivTable T} {C : Scene T} {N : C.Mark V} {R : Reading S V}
    {k : ℕ} {K f r F L : ℝ}
    (price : Price N R K) (a : V.Index n) (z : S.Col n w k → ℂ)
    (hw : 0 < w) (hf : 0 ≤ f) (hr : 0 < r) (hs : r ≤ N.r/2)
    (hF : 0 ≤ F) (cost : -(Real.log r) * a.mult ≤ F)
    (hb : ∀ x ∈ Metric.closedBall 0 r, ‖R.view a z x‖ ≤ exp (k*L)) :
    ‖R.coeffs a f z‖ ≤ exp (k*(L + f*F*w)) := by
  refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun i => ?_
  have hi : (i.val : ℝ) ≤ k * (V.depth w a * f) :=
    (Nat.cast_le.mpr i.isLt.le).trans (Nat.floor_le (mul_nonneg (by positivity)
      (mul_nonneg (V.depth_pos hw a).le hf)))
  refine (norm_coeff_taylor hr ((price.an a z).mono (Metric.closedBall_subset_closedBall hs))
    hb i.val).trans ?_
  rw [← Real.exp_log hr, ← Real.exp_nat_mul, ← Real.exp_sub, Real.exp_le_exp,
    mul_add, sub_eq_add_neg, add_le_add_iff_left, ← mul_neg]
  rcases le_total 0 (-Real.log r) with h|h
  · refine (mul_le_mul_of_nonneg_right hi h).trans ?_
    unfold DivTable.depth
    linarith only [mul_le_mul_of_nonneg_right cost (show 0 ≤ k*f*(w:ℝ) by positivity)]
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans (by positivity)

private lemma Probe.obscures (hu : P.Probe σ J s bad u)
    (hw : 0 < w)
    (hD : D ≤ J*η*w - 2*P.K*w) :
    Obscures (P.fog (w:=w) σ J η) σ D (sᶜ \ bad) u := by
  intro ε hε
  have hk := one_pos.trans_le P.ge
  filter_upwards [P.deep σ i n hw (by norm_num : (1:ℝ) ≤ 2) (ε/2) (by positivity)] with m hd
  obtain ⟨X,hX,h⟩ := hd
  intro k
  refine ⟨X,hX,fun z hz _ haze a ha => ?_⟩
  obtain ⟨y,hy,cy⟩ := h z hz a
  obtain ⟨g,lift,touch,probe⟩ := hu a
  have out := haze g lift (fun l hl b hb m => m.1 ((probe l hl b hb m.2).mp ha)) i a touch
  have hcoef := cauchy (P.price σ i) a z hw (by norm_num : (0:ℝ) ≤ 2)
    (half_pos ((P.back σ).dest i).pos) le_rfl (show 0 ≤ P.K/4 by positivity)
    (by linarith only [(P.price σ i).size a]) out
  refine ⟨y,hy.trans ((mul_le_mul_of_nonneg_left hcoef (Real.exp_pos _).le).trans ?_),cy⟩
  rw [← Real.exp_add, ← mul_add, Real.exp_le_exp]
  have : 0 ≤ P.K*w := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith only [hD,hε,this]) (Nat.cast_nonneg k)

theorem coupled
    (hu : P.Probe σ J s bad u) (hv : P.Probe σ J s bad v)
    (hw : 0 < w) (hJ : 1 ≤ J) (hη : 0 < η)
    (hbad : ∑ b, bad.indicator (fun b => (b.mult:ℝ)) b ≤ η * T.deg n)
    {d c : ℝ} (hsize : 3*P.K*w + 2*max (d+2*c) 0 < J * η * w / P.K)
    {ε : ℝ} (hε : 3*η ≤ ε) :
    ((U i).table S n w).CoupledOver ((U j).table S n w) σ u v d c ε := by
  rcases le_total η (1/3) with hη'|h
  swap; · exact coupled_trivial (by linarith)
  have hk := one_pos.trans_le P.ge
  let D := J*η*w - 2*P.K*w
  have hD : 2*max (d+2*c) 0 < D := by
    have le : J*η*w/P.K ≤ J*η*w := div_le_self (by positivity) P.ge
    unfold D
    linarith only [hsize,le, show 0 ≤ P.K*w by positivity]
  exact (P.thick hw hJ hη hη').coupled (hu.obscures hw le_rfl)
    (hv.obscures hw le_rfl) (hu.compl.obscures hw le_rfl)
    (hv.compl.obscures hw le_rfl)
    ((div_le_iff₀ (by exact_mod_cast T.deg_pos n)).mpr hbad) hD hε

end Package
end Propagation
end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
