module
public import OAI.NumberTheory.BSD.C02.Compare.Stout
import OAI.NumberTheory.BSD.C02.Compare.Slim
import OAI.NumberTheory.BSD.C02.Stout.Wing

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.C02.AlbumCost
open NumberField Filter Mill Rehearsal
open RankCircuits (Arch)
open scoped Topology

section tilt

variable {I K : Type} [Fintype I] [Fintype K] [Nonempty I] [Nonempty K]

def mass (u : ℝ) (s : I → ℝ) := ∑ i, Real.exp (u * s i)
def moment (u : ℝ) (s l : I → ℝ) := ∑ i, Real.exp (u * s i) * l i
def mean (u : ℝ) (s l : I → ℝ) := moment u s l / mass u s

lemma positive (u : ℝ) (s : I → ℝ) : 0 < mass u s := by
  unfold mass
  positivity

lemma mean_prod (u : ℝ) (s l : I → ℝ) (t k : K → ℝ) :
    mean u (fun a : I × K => s a.1 + t a.2) (fun a => l a.1 + k a.2) =
    mean u s l + mean u t k := by
  have m : mass u (fun a : I × K => s a.1 + t a.2) = mass u s * mass u t := by
    simp [mass, Fintype.sum_prod_type, mul_add, Real.exp_add, ← Finset.mul_sum, Finset.sum_mul]
  rw [mean, mean, mean, m, div_add_div _ _ (positive u s).ne' (positive u t).ne']
  congr 1
  simp only [moment, mass, Fintype.sum_prod_type, mul_add u, Real.exp_add, Finset.sum_mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [Nonempty I] in
lemma mean_dilate (u r : ℝ) (s l : I → ℝ) :
    mean u (fun i => r * s i) l = mean (u*r) s l := by
  simp [mean, moment, mass, mul_assoc]

lemma mean_two (s l : I ⊕ K → ℝ)
    (left : ∀ i, s (.inl i) = -1) (right : ∀ i, s (.inr i) = 0)
    (total : ∑ i, l i = 0)
    {u L α : ℝ} (hu : 0 < u) (hL : 0 ≤ L) (hα : 0 ≤ α)
    (bound : ∀ i, -l (.inl i) ≤ L)
    (ratio : (Fintype.card I : ℝ) / ((Fintype.card I : ℝ) + Fintype.card K) ≤ α) :
    mean u s l ≤ (Real.exp u - 1) * L * α := by
  let n : ℝ := (Fintype.card I : ℝ) + Fintype.card K
  have hn : 0 < n := by unfold n; positivity
  have hw : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.le)
  have hu' := Real.one_le_exp hu.le
  have m : Real.exp (-u) * n ≤ mass u s := by
    unfold mass n
    simp [Fintype.sum_sum_type, left, right]
    nlinarith [show (0:ℝ) ≤ Fintype.card K by positivity]
  have b : -(∑ i, l (.inl i)) ≤ α * n * L := by
    calc
      _ ≤ (Fintype.card I : ℝ) * L := by
        rw [← Finset.sum_neg_distrib]
        simpa using Finset.sum_le_card_nsmul Finset.univ _ L (fun i _ => bound i)
      _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hn).mp ratio) hL
  apply (div_le_iff₀ (positive u s)).mpr
  calc
    moment u s l = (1 - Real.exp (-u)) * -(∑ i, l (.inl i)) := by
      rw [Fintype.sum_sum_type] at total
      simp [moment, Fintype.sum_sum_type, left, right, ← Finset.mul_sum]
      linarith
    _ ≤ (1 - Real.exp (-u)) * (α * n * L) :=
      mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hw)
    _ = _ * (Real.exp (-u) * n) := by rw [Real.exp_neg]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left m (by positivity)

end tilt

-- Absorb o(1) relative slack in the bound L at fixed u via an
-- explicit slack u. This also goes to zero with u.
def tally (b α u : ℝ) := ((Real.exp u - 1) / u) * (b + u) * α

lemma tally_tends (b α : ℝ) : Tendsto (tally b α) (𝓝[>] 0) (𝓝 (b * α)) := by
  have h : Tendsto (fun u => (Real.exp u - 1) / u) (𝓝[>] 0) (𝓝 1) := by
    rw [show (fun u => (Real.exp u - 1) / u) = slope Real.exp 0 by
      funext u; simp [slope_def_field]]
    simpa using (Real.hasDerivAt_exp 0).tendsto_slope.mono_left
      (nhdsWithin_mono _ (fun _ (h : _ ∈ Set.Ioi _) => ne_of_gt h))
  unfold tally
  simpa using (h.mul (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_add b))).mul_const α

variable {B : Bench} {A D : Row Time}

lemma card_le (B : Bench) (hA : Slim A) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in timeF, Fintype.card (A t) ≤ Real.exp (ε * B.rate t) := by
  rw [eventually_timeUF]
  filter_upwards [hA.subexp] with n h
  filter_upwards [h _ (mul_pos he (B.fuel_pos n))] with t k
  rwa [Bench.rate, mul_comm _ (B.fuel _), ← mul_assoc]

def graphBlock (C : (t : Time) → Matrix (D t) (A t) (𝓞 B.F)) : Block B (A + D) :=
  fun t => (Comb.graph _ _ (C t)).dual

lemma stout_graph {b α : ℝ} (hA : Slim A) (hD : Slim D)
    (C : (t : Time) → Matrix (D t) (A t) (𝓞 B.F))
    (hb : 0 ≤ b) (ha : 0 ≤ α)
    (ratio : ∀ᶠ t in timeF,
      (Fintype.card (A t) : ℝ) / ((Fintype.card (A t) : ℝ) + Fintype.card (D t)) ≤ α)
    (bound : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in timeF, ∀ σ : B.F →+* ℂ, ∀ i j,
      ‖σ (C t i j)‖ ≤ Real.exp ((b + ε) * B.rate t)) :
    Nonempty (Stout (graphBlock C) (b * α)) := by
  choose l qr _ lb using fun (σ : Arch B.F) t =>
    graph_cert _ _ (C t) (σ.comp (algebraMap _ B.F))
  have size (σ) (u : ℝ) (hu : 0 < u) :
      ∀ᶠ t in timeF, ∀ i, |l σ t i| ≤ (b + u) * B.rate t := by
    filter_upwards [card_le B (hA.sum hD) (show 0 < u/3 by positivity),
      bound (u/3) (by positivity)] with t hc h i
    have ht := B.rate_pos t
    exact (lb σ t _ _ (by positivity) (h σ) hc i).trans_eq (by ring)
  exact ⟨{
    mag := b+1
    tally := tally b α
    ell := l
    mag_nonneg := by positivity
    scores := by
      refine ⟨1,fun t i => ?_⟩
      cases i
      · change |-1| ≤ (1:ℝ); norm_num
      · change |-0| ≤ (1:ℝ); norm_num
    bound σ := size σ 1 one_pos
    qr σ := .of_forall fun n _ he => .of_forall fun t => qr σ _ _ (by positivity)
    tends := tally_tends b α
    tilt σ u hu ε he := by
      filter_upwards [ratio, size σ u hu] with t ht h
      have r := B.rate_pos t
      calc
        _ ≤ (Real.exp u - 1) * ((b+u) * B.rate t) * α :=
          mean_two (graphBlock C t).score (l σ t) (fun _ => rfl) (fun _ => neg_zero)
            (qr σ t 0 le_rfl).sum_eq_zero hu (by positivity) ha
            (fun i => (neg_le_abs _).trans (h _)) ht
        _ = u * tally b α u * B.rate t := by unfold tally; field_simp
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right he.le
  }⟩

lemma via_int {R : Type} [CommRing R] (f : R →+* ℂ) (z : ℤ) : ‖f ((Int.castRingHom R) z)‖ = |(z : ℝ)| := by
  rw [Int.coe_castRingHom, map_intCast, Complex.norm_intCast]

lemma cheap_dual {R : Type} [CommRing R] {C : Slot} (m : Comb ℤ C) (f : R →+* ℂ) {s : ℝ}
    (h : ∀ i j, |(m.mat i j : ℝ)| ≤ Real.exp s ∧ |(m.inv j i : ℝ)| ≤ Real.exp s) :
    Cheap ((m.map (Int.castRingHom R)).dual.map f) s :=
  ⟨fun i j => (via_int f _).trans_le (h i j).2,
    fun i j => (via_int f _).trans_le (h j i).1⟩

lemma stout_free (B : Bench) {m : Reed A} (hm : m.Neat) :
    ∃ p : Stout (B := B) (fun t => ((m t).map (Int.castRingHom _)).dual) 0,
      p.mag = 0 ∧ p.tally = 0 :=
  ⟨{
    mag := 0
    tally := 0
    ell := fun _ _ _ => 0
    mag_nonneg := le_rfl
    scores := by
      obtain ⟨a,h⟩ := hm.scores
      exact ⟨a,fun t i => (abs_neg _).trans_le (h t i)⟩
    bound _ := .of_forall fun _ _ => by simp
    qr _ := by
      filter_upwards [hm.entries] with n h ε he
      filter_upwards [h ε he] with t ht
      exact cheap_cert (by positivity) (cheap_dual _ _ ht)
    tends := tendsto_const_nhds
    tilt _ u hu ε he := .of_forall fun t => by
      simp only [tilted, mul_zero, Finset.sum_const_zero, zero_div, Pi.zero_apply, zero_add]
      have := B.rate_pos t
      positivity
  }, rfl, rfl⟩

variable {g : Block B A} {h : Block B D} {c d : ℝ}

lemma stout_prod (p : Stout g c) (q : Stout h d) :
    Nonempty (Stout (B := B) (A := A * D) (fun t => (g t).prod (h t)) (c + d)) :=
  ⟨{
    mag := p.mag + q.mag
    tally u := p.tally u + q.tally u
    ell σ t i := p.ell σ t i.1 + q.ell σ t i.2
    mag_nonneg := add_nonneg p.mag_nonneg q.mag_nonneg
    scores := by
      obtain ⟨a,ha⟩ := p.scores
      obtain ⟨b,hb⟩ := q.scores
      exact ⟨a+b,fun t i => (abs_add_le ..).trans (add_le_add (ha t i.1) (hb t i.2))⟩
    bound σ := by
      filter_upwards [p.bound σ, q.bound σ] with t hp hq i
      rw [add_mul]
      exact (abs_add_le ..).trans (add_le_add (hp _) (hq _))
    qr σ := by
      filter_upwards [p.qr σ, q.qr σ] with n hp hq ε he
      filter_upwards [hp _ (half_pos he), hq _ (half_pos he)] with t hp hq
      rw [show ε * (t:ℝ) = ε / 2 * t + ε / 2 * t by ring]
      exact prod_cert hp hq
    tends := p.tends.add q.tends
    tilt σ u hu ε he := by
      filter_upwards [p.tilt σ u hu _ (half_pos he), q.tilt σ u hu _ (half_pos he)] with t hp hq
      exact (mean_prod u (g t).score _ (h t).score _).trans_le
        ((add_le_add hp hq).trans_eq (by ring))
  }⟩

lemma stout_dilate {r : ℝ} (hr : 0 < r) (p : Stout g c) :
    Nonempty (Stout (B := B) (fun t => (g t).dilate r) (r * c)) :=
  ⟨{
    mag := p.mag
    tally u := r * p.tally (u*r)
    ell := p.ell
    mag_nonneg := p.mag_nonneg
    scores := by
      obtain ⟨a,ha⟩ := p.scores
      refine ⟨r*a,fun t i => ?_⟩
      change |r * (g t).score i| ≤ _
      rw [abs_mul, abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left (ha ..) hr.le
    bound := p.bound
    qr σ := by
      filter_upwards [p.qr σ] with n hp ε he
      filter_upwards [hp ε he] with t hp
      exact dilate_cert hp hr
    tends := by
      have H : Tendsto (fun u => u*r) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_,
          Eventually.mono self_mem_nhdsWithin (fun _ hu => mul_pos hu hr)⟩
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds
          (s := Set.Ioi 0) (tendsto_id (x := 𝓝 (0:ℝ)))).mul_const r
      exact (p.tends.comp H).const_mul _
    tilt σ u hu ε he := by
      filter_upwards [p.tilt σ _ (mul_pos hu hr) _ (div_pos he hr)] with t hp
      exact (mean_dilate u r (g t).score (p.ell σ t)).trans_le
        (hp.trans_eq (by field_simp))
  }⟩

public theorem charges : StoutAPI where
  free B _ _ hm := stout_free B hm
  graph := stout_graph
  prod := stout_prod
  dilate := stout_dilate

end OAI.NumberTheory.BSD.C02.AlbumCost
