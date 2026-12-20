module

public import OAI.NumberTheory.BSD.C07.Haar.Support
import OAI.NumberTheory.BSD.C07.Haar.Geometry
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Propagation of excess

Here we prove that if the excess set can cover a whole slice by translating
by words in the difference support, the profile mass is at least the width.
This proves equidistribution for standard groups, since there the words are
dense.
-/

noncomputable section
set_option autoImplicit false
open Filter Topology Set

namespace OAI.NumberTheory.BSD.RotLaw

variable {G : PhaseGroup} {S : Set Nat.Primes} (R : RotLaw G S)
  {l : Ultrafilter ℝ} {k : ℝ → Profile G → ℝ} {w : ℝ} {P Q : Profile G}

def difference (l : Ultrafilter ℝ) : Ultrafilter ℝ :=
  l.bind fun u => l.map fun t => t-u

theorem late_difference (hl : (l : Filter ℝ) ≤ atTop) :
    (difference l : Filter ℝ) ≤ atTop := by
  intro s hs
  change ∀ᶠ u in (l : Filter ℝ), ∀ᶠ t in (l : Filter ℝ), t-u ∈ s
  obtain ⟨a,ha⟩ := eventually_atTop.mp hs
  exact .of_forall fun u =>
    ((eventually_ge_atTop (a+u)).filter_mono hl).mono (fun t ht => ha _ (by cash))

public def words (l : Ultrafilter ℝ) : Submonoid (Z G) :=
  Submonoid.closure (R.support (difference l))

public theorem dense_angle_words [WindowPNT] (hS : S ∈ cofinite)
    (hd : R.DenseRotation) (hl : (l : Filter ℝ) ≤ atTop) :
    Dense (Z.g '' (R.words l : Set (Z G))) :=
  Z.dense_angle_closure _ (fun H h => hd _ (late_difference hl) H
    (R.cosetPNT_of_support hS (late_difference hl) H h))

theorem loss_sup (hk : KernelLaw k) (hw : 0 < w) {F : Profile G} (hp : F ≤ P) (hq : F ≤ Q) :
    k w F - k w (P ⊔ Q) ≤ (k w F - k w P) + (k w F - k w Q) := by
  cash [hk.supermod w hw P Q, hk.antitone w hw (le_inf hp hq)]

/-- Cheap coverage of a set by excess. -/
def Cover (l : Ultrafilter ℝ) (k : ℝ → Profile G → ℝ) (w : ℝ) (P : Profile G)
    (U : Set (Z G)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Q : Profile G, Continuous Q ∧ P ≤ Q ∧ k w P - k w Q ≤ ε ∧
    U ⊆ R.excess l w Q

def Active (l : Ultrafilter ℝ) (k : ℝ → Profile G → ℝ) (w : ℝ) (P : Profile G)
    (z : Z G) : Prop :=
  ∃ U ∈ 𝓝 z, R.Cover l k w P U

theorem active_excess [WindowPNT] (hc : Continuous P) {z : Z G}
    (hz : z ∈ R.excess l w P) :
    R.Active l k w P z :=
  ⟨_, (R.isOpen_excess l w hc).mem_nhds hz,
    fun ε hε => ⟨P,hc,le_rfl,by cash,subset_rfl⟩⟩

theorem cover_compact (hk : KernelLaw k) (hw : 0 < w) (hc : Continuous P)
    {K : Set (Z G)} (hK : IsCompact K) (ha : ∀ z ∈ K, R.Active l k w P z) :
    R.Cover l k w P K := by
  refine hK.induction_on (p := R.Cover l k w P) ?_ ?_ ?_ ?_
  · exact fun _ _ => ⟨P,hc,le_rfl,by cash,empty_subset _⟩
  · intro _ _ h h' ε hε
    obtain ⟨Q,hQ,h₁,h₂,h₃⟩ := h' ε hε
    exact ⟨Q,hQ,h₁,h₂,h.trans h₃⟩
  · intro U V hU hV ε hε
    obtain ⟨F,hF,hF₁,hF₂,hF₃⟩ := hU (ε/2) (by cash)
    obtain ⟨Q,hQ,hQ₁,hQ₂,hQ₃⟩ := hV (ε/2) (by cash)
    have hh : Continuous (F ⊔ Q : Profile G) := hF.max hQ
    refine ⟨F ⊔ Q,hh,hF₁.trans le_sup_left,?_,?_⟩
    · cash [loss_sup hk hw hF₁ hQ₁]
    · exact union_subset (hF₃.trans (R.excess_mono l w hF hh le_sup_left))
        (hQ₃.trans (R.excess_mono l w hQ hh le_sup_right))
  · intro z hz
    obtain ⟨U,hU,h⟩ := ha z hz
    exact ⟨U,mem_nhdsWithin_of_mem_nhds hU,h⟩

/-- Cheap coverage of a compact subset by vanishing conditions
after a late shift. -/
def Cheap (l : Ultrafilter ℝ) (k : ℝ → Profile G → ℝ) (w : ℝ)
    (P : Profile G) (K : Set (Z G)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ t in (l : Filter ℝ),
    ∃ Q : Profile G, P ≤ Q ∧ k w P - k w Q ≤ ε*h ∧
      ∀ y ∈ K, h ≤ Q (Z.e t * y)

theorem cheap_compact (hk : KernelLaw k) (hp : R.Propagation k) (hl : (l : Filter ℝ) ≤ atTop)
    (hw : 0 < w) (hc : Continuous P)
    {K : Set (Z G)} (hK : IsCompact K) (h : K ⊆ R.excess l w P) :
    Cheap l k w P K := by
  refine hK.induction_on (p := Cheap l k w P) ?_ ?_ ?_ ?_
  · intro ε hε
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact .of_forall fun _ => ⟨P,le_rfl,by cash,by simp⟩
  · intro U V hu hv ε hε
    filter_upwards [hv ε hε] with h hh
    filter_upwards [hh] with t ht
    obtain ⟨Q,hQ,hQ₁,hQ₂⟩ := ht
    exact ⟨Q,hQ,hQ₁,fun _ hy => hQ₂ _ (hu hy)⟩
  · intro U V hu hv ε hε
    filter_upwards [hu (ε/2) (by cash), hv (ε/2) (by cash)] with h hu hv
    filter_upwards [hu,hv] with t ht ht'
    obtain ⟨F,hF,hF₁,hF₂⟩ := ht
    obtain ⟨Q,hQ,hQ₁,hQ₂⟩ := ht'
    refine ⟨F ⊔ Q,hF.trans le_sup_left,by cash [loss_sup hk hw hF hQ],?_⟩
    rintro y (hy | hy)
    · exact le_max_of_le_left (hF₂ y hy)
    · exact le_max_of_le_right (hQ₂ y hy)
  intro z hz
  obtain ⟨U,hU,hlocal⟩ := hp.loss l hl w hw P hc z (h hz)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hU
  let V := Metric.ball z r
  have hV : MeasurableSet V := Metric.isOpen_ball.measurableSet
  have hbounded : Bornology.IsBounded V := Metric.isBounded_ball
  refine ⟨V, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr), fun ε hε => ?_⟩
  filter_upwards [self_mem_nhdsWithin, hlocal ε hε] with h (hh : 0 < h) hloss
  filter_upwards [hloss] with t ht
  let B := Profile.box V h
  let F := B.tl (Z.e t)
  have e (y) : F (Z.e t * y) = B y := by simp [F]
  have hB (y) : B y ≤ h := by
    rw [Profile.box_apply _ _ hV hbounded]
    by_cases hy : y ∈ V <;> simp [hy,hh.le]
  refine ⟨P ⊔ F, le_sup_left, ht F ?_ (fun y => hB _), fun y hy => le_max_of_le_right ?_⟩
  · intro y hy
    rw [e, Profile.box_apply _ _ hV hbounded,
      indicator_of_notMem (show y ∉ V from fun hv => hy (hsub hv))]
  · rw [e, Profile.box_apply _ _ hV hbounded, indicator_of_mem hy]
    exact le_max_left ..

def copy (B : Profile G) (h u : ℝ) := h • B.tl (Z.e u)

theorem cheap_copy (hk : KernelLaw k) (hw : 0 < w) (B : Profile G)
    (hb : ∀ y, B y ≤ 1) (hc : Cheap l k w P (tsupport B))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ u in (l : Filter ℝ),
      k w P - k w (P ⊔ copy B h u) ≤ ε*h := by
  filter_upwards [hc ε hε,self_mem_nhdsWithin] with h hc (hh : 0 < h)
  filter_upwards [hc] with u hu
  obtain ⟨Q,hQ,hQ₁,hQ₂⟩ := hu
  suffices copy B h u ≤ Q from by
    cash [hk.antitone w hw (sup_le hQ this)]
  intro y
  rw [copy, Profile.smul_apply_of_nonneg _ _ hh.le, Profile.tl_apply]
  by_cases hy : B ((Z.e u)⁻¹ * y) = 0
  · rw [hy, mul_zero]
    exact Q.nonneg y
  have := hQ₂ _ (subset_tsupport _ hy)
  rw [mul_inv_cancel_left] at this
  cash [hb ((Z.e u)⁻¹ * y)]

theorem sup_copy_eq_add (B F : Profile G) (h : ℝ) :
    ∀ᶠ u in atTop, F ⊔ copy B h u = F + copy B h u := by
  obtain ⟨a,_,_,ha⟩ := support_interval B.compact Z.continuous_t
  obtain ⟨_,b,_,hb⟩ := support_interval F.compact Z.continuous_t
  filter_upwards [eventually_ge_atTop (b-a)] with u hu
  ext y
  rw [Profile.sup_apply, Profile.add_apply]
  by_cases hy : F y = 0
  · simp [hy]
  have : copy B h u y = 0 := by
    rw [copy, Profile.smul_apply, Profile.tl_apply]
    apply mul_eq_zero_of_right
    by_contra hn
    have := (ha _ hn).1
    simp only [Z.t_mul, Z.t_inv, Z.t_e] at this
    cash [(hb _ hy).2] over ℝ
  simp [this]

theorem D_copy (B : Profile G) (u t : ℝ) (y : Z G) {h : ℝ} (hh : 0 ≤ h) :
    R.D (copy B h u) (Z.e t * y) = h * R.D B (Z.e (t-u) * y) := by
  rw [copy, R.D_smul _ hh, D_tl, show t-u = -u+t by ring, Z.e_add, Z.e_neg, mul_assoc]

/-- Amplify a cheap bump. -/
theorem amplify (hk : KernelLaw k) (hw : 0 < w) (hl : (l : Filter ℝ) ≤ atTop)
    (hcP : Continuous P)
    (B : Profile G) (hcB : Continuous B) (hb : ∀ y, B y ≤ 1)
    (hcheap : Cheap l k w P (tsupport B))
    (U : Set (Z G)) (c : ℝ) (hc : 0 < c)
    (hU : ∀ᶠ v in (difference l : Filter ℝ), ∀ y ∈ U, c < R.D B (Z.e v * y)) :
    R.Cover l k w P U := by
  intro ε hε
  let T := (w+1)/c
  have hT : 0 < T := by cash
  let δ := ε/T
  have hδ : 0 < δ := by cash
  have hlim : Tendsto (fun n : ℕ => T / n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat T, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_pos hT (by positivity)
  obtain ⟨N,hN,hcheap⟩ := ((eventually_gt_atTop 0).and
    (hlim.eventually (cheap_copy hk hw B hb hcheap δ hδ))).exists
  let h := T / N
  have hN' : 0 < (N : ℝ) := by positivity
  have hh : 0 < h := div_pos hT hN'
  change ∀ᶠ u in (l : Filter ℝ), ∀ᶠ t in (l : Filter ℝ),
    ∀ y ∈ U, c < R.D B (Z.e (t-u) * y) at hU
  have many (n : ℕ) : ∃ F : Profile G,
      Continuous F ∧ P ≤ F ∧ k w P - k w F ≤ δ * (n*h) ∧
        ∀ᶠ t in (l : Filter ℝ), ∀ y ∈ U, (n*h) * c ≤ R.D F (Z.e t * y) := by
    induction n with
    | zero =>
      refine ⟨P,hcP,le_rfl,by simp,.of_forall fun t y _ => ?_⟩
      simpa using R.D_nonneg P (Z.e t * y)
    | succ n ih =>
      obtain ⟨F,hF,hF₁,hF₂,hF₃⟩ := ih
      obtain ⟨u,⟨hu,hgain⟩,hsup⟩ := ((hcheap.and hU).and
        ((sup_copy_eq_add B F h).filter_mono hl)).exists
      let X := copy B h u
      change k w P - k w (P ⊔ X) ≤ δ*h at hu
      have hx : Continuous X :=
        continuous_const.mul (hcB.comp (continuous_const.mul continuous_id'))
      refine ⟨F ⊔ X, hF.max hx, hF₁.trans le_sup_left, ?_, ?_⟩
      · have hloss := loss_sup hk hw hF₁ (le_sup_left (a := P) (b := X))
        rw [← sup_assoc, sup_eq_left.mpr hF₁] at hloss
        push_cast
        cash -zeta only [hloss, hu, hF₂]
      · rw [show F ⊔ X = F + X from hsup]
        filter_upwards [hF₃,hgain] with t ht ht' y hy
        rw [D_add R hF hx, D_copy R B u t y hh.le]
        push_cast
        cash -zeta only [ht y hy, ht' y hy, hh]
  obtain ⟨F,hF,hF₁,hF₂,hF₃⟩ := many N
  have e : (N : ℝ)*h = T := by dsimp only [h]; field_simp
  rw [e] at hF₂ hF₃
  refine ⟨F,hF,hF₁,?_, fun y hy => ⟨1/2,by norm_num,?_⟩⟩
  · rwa [show δ * T = ε from div_mul_cancel₀ _ hT.ne'] at hF₂
  · rw [show T * c = w+1 from div_mul_cancel₀ _ hc.ne'] at hF₃
    exact hF₃.mono fun t ht => by cash only [ht y hy]

variable [WindowPNT]
variable (hk : KernelLaw k) (hp : R.Propagation k) (hl : (l : Filter ℝ) ≤ atTop)
  (hw : 0 < w)

include hk hp hl hw

theorem active_step {z s : Z G}
    (hz : R.Active l k w P z) (hs : s ∈ R.support (difference l)) :
    R.Active l k w P (z*s) := by
  obtain ⟨V,hV,hcover⟩ := hz
  obtain ⟨b,hb,hn,hb',he,hsub⟩ :=
    bump isCompact_singleton isOpen_interior
      (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hV))
  let B := hb.profile hn
  have hcB : Continuous B := hb.cont
  have hx : z*s ∈ R.excess (difference l) 0 B := by
    obtain ⟨c,hc,h⟩ := R.lower_support hs (hb.rev (z*s)) (fun _ => hn _) (by
      rw [mul_inv_cancel_right, he z (mem_singleton _)]
      exact zero_lt_one)
    exact ⟨c,hc,h.mono fun v hv => by rw [D_eq, zero_add]; exact hv⟩
  obtain ⟨U,hU,c,hc,h⟩ := R.local_excess hcB hx
  rw [zero_add] at h
  refine ⟨U,hU,fun ε hε => ?_⟩
  obtain ⟨Q,hQ,hQ₁,hQ₂,hQ₃⟩ := hcover (ε/2) (by cash)
  have cheap := R.cheap_compact hk hp hl hw hQ hb.compact
    ((hsub.trans interior_subset).trans hQ₃)
  obtain ⟨F,hF,hF₁,hF₂,hF₃⟩ :=
    R.amplify hk hw hl hQ B hcB hb' cheap U c hc h (ε/2) (by cash)
  exact ⟨F,hF,hQ₁.trans hF₁,by cash,hF₃⟩

theorem active_word {z s : Z G}
    (hz : R.Active l k w P z) (hs : s ∈ R.words l) :
    R.Active l k w P (z*s) := by
  change s ∈ Submonoid.closure _ at hs
  induction hs using Submonoid.closure_induction generalizing z with
  | mem x hx => exact R.active_step hk hp hl hw hz hx
  | one => simpa only [mul_one] using hz
  | mul x y _ _ hx hy =>
    rw [← mul_assoc]
    exact hy (hx hz)

omit [WindowPNT] in
theorem zero_of_active (hc : Continuous P)
    (ha : ∀ g : G, R.Active l k w P (Z.mk 0 g)) :
    k w P = 0 := by
  have hK : IsCompact (range (Z.mk (G := G) 0)) :=
    isCompact_range (by fun_prop)
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (hk.nonneg w hw P)
  obtain ⟨Q,hQ,hQ₁,hQ₂,hQ₃⟩ :=
    R.cover_compact hk hw hc hK (forall_mem_range.mpr ha) ε hε
  cash [hp.zero l hl w hw Q hQ (fun g => hQ₃ (mem_range_self g))]

/-- Word covering implies a mass lower bound. -/
public theorem mass_cover (hc : Continuous P)
    (h : ∀ g : G, ∃ s ∈ R.words l, Z.mk 0 g * s⁻¹ ∈ R.excess l w P) :
    w ≤ P.mass := by
  refine hk.average w hw P (fun g => ?_)
  have hc' : Continuous (P.tl (Z.mk 0 g)) :=
    hc.comp (continuous_const.mul continuous_id')
  refine R.zero_of_active hk hp hl hw hc' (fun g' => ?_)
  obtain ⟨s,hs,hx⟩ := h (g⁻¹ * g')
  have h' := R.excess_tl _ _ _ (Z.mk 0 g) _ hx
  rw [← mul_assoc, show Z.mk 0 g * Z.mk 0 (g⁻¹*g') = Z.mk 0 g' by ext1 <;> simp] at h'
  simpa only [inv_mul_cancel_right] using
    R.active_word hk hp hl hw (R.active_excess hc' h') hs

omit hl hw

public theorem eqDist_of_standard (hS : S ∈ cofinite)
    (hd : R.DenseRotation) (hG : G.Standard) :
    R.EqDist := by
  refine R.eqDist_of_no_excess hS (fun l hl P hc w hw h1 => ?_)
  have hw' : 0 < w := lt_of_le_of_lt P.mass_nonneg hw
  have hwords : Dense (R.words l : Set (Z G)) :=
    Z.dense_words hG _ (R.time_support hS (late_difference hl))
      (R.dense_angle_words hS hd hl)
  refine hw.not_ge (R.mass_cover hk hp hl hw' hc (fun g => ?_))
  have ho : IsOpen {s | Z.mk 0 g * s⁻¹ ∈ R.excess l w P} :=
    (R.isOpen_excess l w hc).preimage (by fun_prop)
  exact hwords.exists_mem_open ho ⟨Z.mk 0 g, by
    change Z.mk 0 g * (Z.mk 0 g)⁻¹ ∈ R.excess l w P
    rwa [mul_inv_cancel]⟩

end OAI.NumberTheory.BSD.RotLaw
