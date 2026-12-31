module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Hour.Edge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIMosaic

/-!
# Global frequency and time fees

Here we put the tile estimates together to obtain a frequency as
in the escape argument (ADS `yescape`). See `Journey` below.

In `Journey` the time is still unwrapped. We also use it below to
construct the corresponding signal on the long cylinder: including
the scalar time weight (and thus the time fees), and taking the right
power of the frequency.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Hour

set_option autoImplicit false
noncomputable section

open scoped Extensions.Matrix Ultra.Auction Ultra.JPrice
open Action WGeo.Ray Micro RM Ultra Years Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

@[expose] public section

/-- Our global objects. -/
structure Watch where
  freq : Weight
  fee : ℝ → ℝ
  factor : ESU → ℝ

/-- Estimates for the escape frequency and fee. In particular,
measured against the actual metric, we have a good drift estimate,
and at the wall the difference from the base frequency is just a
well-controlled scalar factor. -/
structure Journey [Request] [Design] [Scene] [Pace] [Stage] [Span]
    (a : Hy Legs) (F : Hy Weight) (W : Hy Watch) : Prop extends Deck a, Base F where
  fee_jet (t : Hy ℝ) (ht : Ev (t ∈ warm)) : AllJetAt coarse 1 W.fee t
  fee_small : Ev (∀ t ∈ warm, |W.fee t| ≤ 1 ∧ 0 ≤ deriv W.fee t)

  freq_jet (s : Hy Patch) (x ζ : Hy (V 4))
      (hx : Roomy x) (hz : Nice ζ) (ht : Ev ((s.pt x).1 ∈ warm)) :
    AllJetAt coarse 1 (over s W.freq) (x,ζ)
  hom_freq : Ev (∀ p : ESU, p.1 ∈ warm → scales (W.freq p))

  trip (b : Bool) (p : Hy ESU) (ζ : Hy (V 4))
      (ht : Ev (p.1 ∈ lit)) (hs : Ev (onSide b p)) (hz : Ev (Key (cloth a b p) ζ)) :
    1 ≲[faint] W.freq p ζ ∧
    Ev (0 < W.freq p ζ ∧
      ride (cloth a b) W.freq p ζ ≤ iota * (sigma + deriv W.fee p.1) * W.freq p ζ)

  factor : Ev (∀ p : ESU, p.1 ∈ warm → ESU.z p = 0 →
    ∀ᶠ q in 𝓝 p, ∀ ζ, W.freq q ζ = W.factor q * F q ζ)

  factor_size (s : Hy Patch) (x : Hy (V 4)) (hx : Roomy x)
      (ht : Ev ((s.pt x).1 ∈ lit)) (hw : Ev (ESU.z (s.pt x) = 0)) :
    W.factor (s.pt x) ≲[faint] 1 ∧
    JetAt faint 1 (1 + deriv W.fee (s.pt x).1) (fun y => W.factor (s.pt y)) x

  seam : Ev (∀ p : ESU, p.1 ∈ lit → ESU.z p = 0 → ∀ b,
    ‖gap a b p‖ ≤ N ^ (-2*kap) ∧
    ∀ i, ‖Ederiv i (Hour.gap a b) p‖ ≤ N ^ (-2*kap) * deriv W.fee p.1)

section
variable [Request] [Design]

lemma lit_warm [Moment] [Horizon] : lit ⊆ warm := by
  exact Set.Icc_subset_Icc (by aprice [L_pos]) (by aprice [L_pos])

end
end

/-! ### Some sums -/

section

variable {ι : Type} [Nonempty ι] {S : Hy (Finset ι)} {c : Budget} {A : Hy ℝ}

lemma cost_sum (count : ↑S.card ≲[c] 1) (f : Hy (ι → ℝ))
    (h : ∀ i : Hy ι, Ev (i ∈ S) → f i ≲[c] A) :
    (∑ i ∈ S, f i) ≲[c] A := by
  obtain ⟨C,cost,_,bound⟩ := c.uniform (· ∈ S) f (fun _ => A) h
  have H : Ev (|∑ i ∈ S, f i| ≤ S.card * (C * |A|)) := bound.mono fun g =>
    (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_card_nsmul _ _ _ g |>.trans (by simp))
  aprice [H,count,cost]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : Hy E}

lemma jet_sum {k : Hy ℕ} (count : ↑S.card ≲[c] 1) (f : Hy (ι → E → ℝ))
    (h : ∀ i : Hy ι, Ev (i ∈ S) → JetAt c k A (f i) x) :
    JetAt c k A (fun y => ∑ i ∈ S, f i y) x := by
  obtain ⟨C,cost,_,bound⟩ := jetAt_uniform c (· ∈ S) (fun _ => k)
    (fun _ => A) f (fun _ => x) h
  apply JetAt.of_bound (B := S.card * (C * |A|)) (by aprice [count,cost])
  filter_upwards [bound] with _ g
  refine ⟨ContDiffAt.sum (fun i hi => (g i hi).1), ?_⟩

  rw [show (fun y => ∑ i ∈ S, f i y) = ∑ i ∈ S, f i from
    funext fun _ => (Finset.sum_apply ..).symm]
  exact (jnorm_sum (fun i hi => (g i hi).1)).trans
    ((Finset.sum_le_card_nsmul _ _ _ (fun i hi => (g i hi).2)).trans (by simp))

lemma all_sum (count : ↑S.card ≲[c] 1) (f : Hy (ι → E → ℝ))
    (h : ∀ i : Hy ι, Ev (i ∈ S) → AllJetAt c A (f i) x) :
    AllJetAt c A (fun y => ∑ i ∈ S, f i y) x :=
  fun k => jet_sum count f fun i hi => h i hi k

end

/-! ### Partitions and mixing -/

structure Grid (ι : Type) where
  S : Finset ι
  C : ι → Cabin
  bump : ι → ESU → ℝ

variable [Request] [Design]

section
variable [Scene] [Pace] [Span]

/-- A cabin with a bump. -/
structure Berth (C : Hy Cabin) (bump : Hy (ESU → ℝ)) : Prop where
  valid : Valid C
  bounds : Ev (∀ p, 0 ≤ bump p ∧ bump p ≤ 1)
  off : Ev (∀ p : ESU, p.1 ∈ warm → ¬ aboard C p → bump =ᶠ[𝓝 p] 0)
  bump_jet (s : Hy Patch) (x : Hy (V 4)) (hx : Roomy x) :
    AllJetAt coarse 1 (fun y => bump (s.pt y)) x
  slope (s : Hy Patch) (x : Hy (V 4)) (hx : Roomy x) :
    JetAt .base 1 C.R⁻¹ (fun y => bump (s.pt y)) x

variable {ι : Type}

structure Balanced (G : Hy (Grid ι)) : Prop where
  count : ↑G.S.card ≲[faint] 1
  berth (i : Hy ι) (hi : Ev (i ∈ G.S)) : Berth (G.C i) (G.bump i)
  partition : Ev (∀ p : ESU, p.1 ∈ lit → ∑ i ∈ G.S, G.bump i p = 1)

end

def token (bump : ESU → ℝ) (F : Weight) (T : Ticket) : Weight :=
  fun p ζ => bump p * (T.freq p ζ - F p ζ)

def crumb (bump : ESU → ℝ) (T : Ticket) :=
  fun p => bump p * (T.factor p - 1)

def mix {ι : Type} (G : Grid ι) (F : Weight) (T : ι → Ticket) : Watch where
  freq p ζ := F p ζ + ∑ i ∈ G.S, token (G.bump i) F (T i) p ζ
  fee t := ∑ i ∈ G.S, (T i).fee t
  factor p := 1 + ∑ i ∈ G.S, crumb (G.bump i) (T i) p

section
omit [Request] [Design]
variable [LocalGeoAPI] {s : Patch} {x ζ : V 4} {g : ESU → Mat 4 4}

lemma ride_token {bump : ESU → ℝ} {F : Weight} {T : Ticket}
    (h : Clean g (s.pt x) ζ)
    (hb : ContDiffAt ℝ 1 (fun y => bump (s.pt y)) x)
    (hf : ContDiffAt ℝ 1 (over s F) (x,ζ))
    (ht : ContDiffAt ℝ 1 (over s T.freq) (x,ζ)) :
    ride g (token bump F T) (s.pt x) ζ =
      fderiv ℝ (fun y => bump (s.pt y)) x (wake g s x ζ).1 * (T.freq (s.pt x) ζ - F (s.pt x) ζ) +
        bump (s.pt x) * (ride g T.freq (s.pt x) ζ - ride g F (s.pt x) ζ) := by
  rw [← (h.transport (F := token bump F T)
    ((hb.comp (x,ζ) (g := fun y => bump (s.pt y)) contDiffAt_fst).mul (ht.sub hf))).eq]
  have k := (HasTan.id (x,ζ) (wake g s x ζ)).fst.comp (g := fun y => bump (s.pt y))
    ⟨hb.differentiableAt one_ne_zero,rfl⟩
  exact (k.mul ((h.transport ht).sub (h.transport hf))).eq

lemma ride_zero {F : Weight} (h : Clean g (s.pt x) ζ)
    (hf : over s F =ᶠ[𝓝 (x,ζ)] 0) :
    ride g F (s.pt x) ζ = 0 := by
  rw [← (h.transport (contDiffAt_const.congr_of_eventuallyEq hf)).eq, hf.fderiv_eq]
  simp

lemma ride_mix {ι : Type} (G : Grid ι) (F : Weight) (T : ι → Ticket)
    (h : Clean g (s.pt x) ζ) (hf : ContDiffAt ℝ 1 (over s F) (x,ζ))
    (ht : ∀ i ∈ G.S, ContDiffAt ℝ 1 (over s (token (G.bump i) F (T i))) (x,ζ)) :
    ride g (mix G F T).freq (s.pt x) ζ =
      ride g F (s.pt x) ζ + ∑ i ∈ G.S, ride g (token (G.bump i) F (T i)) (s.pt x) ζ := by
  have p := ContDiffAt.sum ht
  rw [← (h.transport (F := (mix G F T).freq) (hf.add p)).eq]
  trans (fderiv ℝ (fun y => over s F y + ∑ i ∈ G.S, over s (token (G.bump i) F (T i)) y)
    (x,ζ)) (wake g s x ζ)
  · rfl
  rw [fderiv_fun_add (hf.differentiableAt one_ne_zero) (p.differentiableAt one_ne_zero),
    fderiv_fun_sum (fun i hi => (ht i hi).differentiableAt one_ne_zero),
    _root_.add_apply, _root_.sum_apply, (h.transport hf).eq]
  exact congrArg _ (Finset.sum_congr rfl (fun i hi => (h.transport (ht i hi)).eq))

end

section

omit [Request] [Design]
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {c : Budget} {A : Hy ℝ}

public lemma cost_one {f : Hy (E → F)} {x : Hy E} (h : JetAt c 1 A f x) :
    Ev (ContDiffAt ℝ 1 f x) ∧ ‖fderiv ℝ f x‖ ≲[c] A :=
  ⟨by simpa only [Nat.cast_one] using h.cd,(h.fderiv (k := 0)).val⟩

public lemma one_jet {f : Hy (E → F)} {x : Hy E} (hf : Ev (ContDiffAt ℝ 1 f x))
    (h : ‖f x‖ ≲[c] A) (hd : ‖fderiv ℝ f x‖ ≲[c] A) : JetAt c 1 A f x := by
  refine ⟨by simpa only [Nat.cast_one] using hf,?_⟩
  simp only [jnorm_succ', jnorm_zero]
  aprice [h,hd]

public lemma one_patch [LocalGeoAPI] {s : Hy Patch} {x : Hy (V 4)} (hx : Roomy x)
    {f : Hy (ESU → F)} (hf : Ev (CmAt ESU 1 f (s.pt x)))
    (h : ‖f (s.pt x)‖ ≲[c] A) (hd : ∀ i : Fin 4, ‖Ederiv i f (s.pt x)‖ ≲[c] A) :
    JetAt c 1 A (fun y => f (s.pt y)) x := by
  apply patch_jet hx (by simpa only [Nat.cast_one] using hf)
  rintro (_ | ⟨i,_|⟨j,l⟩⟩) hl
  · exact h
  · exact hd i
  · simp at hl

end

/-! ### One term of the mixture -/

section
variable [Scene] [Pace] [Span] [Stage]

structure Pass (a : Hy Legs) (C : Hy Cabin) (F : Hy Weight) (T : Hy Ticket)
    (B : Hy (ESU → ℝ)) : Prop extends Deck a, Base F, Berth C B where
  ready : Ready a C F T

namespace Pass

variable {a : Hy Legs} {C : Hy Cabin} {F : Hy Weight} {T : Hy Ticket} {B : Hy (ESU → ℝ)}
variable (h : Pass a C F T B)
include h
variable {p : Hy ESU} {s : Hy Patch} {x ζ : Hy (V 4)}

lemma range (p : Hy ESU) : Ev (0 ≤ B p ∧ B p ≤ 1) := h.bounds.mono (· _)

lemma dark (ht : Ev (p.1 ∈ warm)) (ho : ¬Ev (aboard C p)) :
    Ev (B =ᶠ[𝓝 p] 0) := by
  filter_upwards [h.off,ht,ev_not.mpr ho] with _ h hp ho
  exact h _ hp ho

lemma dark_pt (ht : Ev (p.1 ∈ warm)) (ho : ¬Ev (aboard C p)) :
    Ev (B p = 0) := (h.dark ht ho).mono fun u => u.eq_of_nhds

lemma scales_token (ht : Ev (p.1 ∈ warm)) :
    Ev (scales (token B F T p)) := by
  by_cases hp : Ev (aboard C p)
  · filter_upwards [hp,h.hom,h.ready.hom] with _ hp hf ht z hz r hr
    rw [token, token, ht _ hp z hz r hr, hf _ z hz r hr]; ring
  filter_upwards [h.dark_pt ht hp] with _ hz z _ r _
  simp [token,hz]

lemma rail (hp : Ev (aboard C p)) (hw : Ev (ESU.z p = 0)) : Ev (Rail a F T p) := by
  filter_upwards [h.ready.wall,hp,hw] with _ H hp hw; exact H _ hp hw

lemma factor (ht : Ev (p.1 ∈ warm)) (hw : Ev (ESU.z p = 0)) :
    Ev (∀ᶠ q in 𝓝 p, ∀ ζ, token B F T q ζ = crumb B T q * F q ζ) := by
  by_cases hp : Ev (aboard C p)
  · exact (h.rail hp hw).mono fun u => .of_forall fun q z => by
      rw [token,u.eq,crumb]; ring
  exact (h.dark ht hp).mono fun u => u.mono fun q hq z => by simp [token,crumb,hq]

lemma floor (hp : Ev (aboard C p)) :
    Ev (N ^ (-3*kap) ≤ C.R * deriv T.fee p.1) :=
  (h.ready.charge.floor.and hp).mono fun u => u.1 _ u.2

lemma nonneg (t : Hy ℝ) : Ev (0 ≤ deriv T.fee t) :=
  h.ready.charge.nonneg.mono (· _)

variable [LocalGeoAPI]

lemma token_off (ht : Ev ((s.pt x).1 ∈ warm)) (ho : ¬Ev (aboard C (s.pt x))) (ζ : Hy (V 4)) :
    Ev (over s (token B F T) =ᶠ[𝓝 (x,ζ)] 0) :=
  (h.dark ht ho).mono fun u =>
    (((s.cd_pt.continuous.comp continuous_fst).continuousAt (x := (x,ζ))).eventually u).mono fun _ e => by
      rw [Function.comp_apply] at e; simp [over,token,e]

open scoped RM.BudgetPrice

lemma token_jet (hx : Roomy x) (hz : Nice ζ) (ht : Ev ((s.pt x).1 ∈ warm)) :
    AllJetAt coarse 1 (over s (token B F T)) (x,ζ) := by
  by_cases hp : Ev (aboard C (s.pt x))
  swap
  · exact .congr .zero (h.token_off ht hp ζ)
  let f : Hy (V 4 → ℝ) := fun y => B (s.pt y)
  have k : AllJetAt coarse 1 f x := h.bump_jet s x hx
  change AllJetAt coarse 1 (fun z => f z.1 * (over s T.freq z - over s F z)) (x,ζ)
  have b : ‖(x,ζ)‖ ≲ 1 := by hprice [hx.size,hz.size]
  ajprice [k,h.ready.jet s x ζ hx hz hp,h.jet s x ζ hx hz,b]

variable [Sparse]

attribute [local price_def] N alpha kap

lemma factor_cost (hx : Roomy x) (ht : Ev ((s.pt x).1 ∈ warm))
    (hw : Ev (ESU.z (s.pt x) = 0)) :
    crumb B T (s.pt x) ≲ 1 ∧
    JetAt .base 1 (1 + deriv T.fee (s.pt x).1) (fun y => crumb B T (s.pt y)) x := by
  by_cases hp : Ev (aboard C (s.pt x))
  swap
  · have e : Ev ((fun y => crumb B T (s.pt y)) =ᶠ[𝓝 x] 0) :=
      (h.dark ht hp).mono fun u => (s.cd_pt.continuous.continuousAt.eventually u).mono
        fun _ e => by simp [crumb,e]
    have q : Ev (crumb B T (s.pt x) = 0) := e.mono fun v => v.eq_of_nhds
    exact ⟨by aprice [q], .congr .zero e⟩
  have r := h.rail hp hw
  have n := h.nonneg (s.pt x).1
  have small : Ev (|T.factor (s.pt x) - 1| ≤ N ^ (-10*kap)) :=
    r.mono fun u => u.small
  have a : JetAt .base 1 (1 + deriv T.fee (s.pt x).1) (fun y => T.factor (s.pt y)) x := by
    apply one_patch hx (r.mono fun u => u.cm) (by price [small,n])
    intro i
    have e : Ev (|Ederiv i T.factor (s.pt x)| ≤ deriv T.fee (s.pt x).1) :=
      r.mono fun u => u.slope i
    aprice [e]
  obtain ⟨cb,db⟩ := cost_one (h.slope s x hx)
  obtain ⟨cf,df⟩ := cost_one a
  have l : crumb B T (s.pt x) ≲ 1 := by unfold crumb; price [h.range (s.pt x),small]

  refine ⟨l, one_jet ((cb.and cf).mono fun u => u.1.mul (u.2.sub contDiffAt_const)) (by aprice [l,n]) ?_⟩
  have e : Ev (fderiv ℝ (fun y => crumb B T (s.pt y)) x =
      B (s.pt x) • fderiv ℝ (fun y => T.factor (s.pt y)) x +
      (T.factor (s.pt x) - 1) • fderiv ℝ (fun y => B (s.pt y)) x) := by
    filter_upwards [cb,cf] with _ b f
    unfold crumb
    rw [fderiv_fun_mul (b.differentiableAt one_ne_zero)
      ((f.sub (contDiffAt_const (c := (1:ℝ)))).differentiableAt one_ne_zero),
      fderiv_sub_const]
  hprice [sz e,df,db,h.range (s.pt x),small,n,h.floor hp,radius h.valid]

/-- Contribution of one tile to the mixture drift.
The old drift, independent of tile, will cancel in the sum. -/
lemma ride [DispersionAPI] {b : Bool} (ht : Ev (p.1 ∈ warm))
    (hs : Ev (onSide b p)) (hz : Ev (Key (cloth a b p) ζ)) :
    Ev (|token B F T p ζ| ≤ N ^ (-10*kap) ∧
      ride (cloth a b) (token B F T) p ζ ≤
        2 * N ^ (-kap) * deriv T.fee p.1 +
        B p * (iota / 2 * sigma * F p ζ - ride (cloth a b) F p ζ)) := by
  obtain ⟨s,x,hx,rfl⟩ := cover @p
  have shore := h.toDeck.shore b (hs.mono on_side) hz
  have clean := h.toDeck.clean b shore
  by_cases hp : Ev (aboard C (s.pt x))
  swap
  · have n : Ev (0 ≤ N ^ (-10*kap) ∧ 0 ≤ 2 * N ^ (-kap) * deriv T.fee (s.pt x).1) := by
      price [h.nonneg (s.pt x).1]
    filter_upwards [h.dark_pt ht hp,h.token_off ht hp ζ,clean,n] with _ z off cl n
    rw [ride_zero cl off]; simpa [token,z] using n
  let u : Hy (V 4) := (wake (cloth a b) s x ζ).1
  let e : Hy ℝ := fderiv ℝ (fun y => B (s.pt y)) x u
  have speed : ‖u‖ ≲ 1 := by
    dsimp only [u,wake,dx,speed]
    hprice [(stable_ray shore.1 shore.spatial).bound, (Patch.jet_freq s .base hx).val]

  obtain ⟨cb,db⟩ := cost_one (h.slope s x hx)
  have cost : e ≲ C.R⁻¹ := by unfold e; hprice [db,speed]
  have cf := cd1 (h.jet s x ζ hx shore.nice)
  have ct := cd1 (h.ready.jet s x ζ hx shore.nice hp)
  have trip := (h.ready.trip b _ _ hp hs hz).2
  have err : Ev (e * (T.freq (s.pt x) ζ - F (s.pt x) ζ) ≤ N ^ (-kap) * deriv T.fee (s.pt x).1) := by
    price [cost,trip.right.left,h.floor hp,radius h.valid]
  filter_upwards [clean,trip,h.range (s.pt x),cb,cf,ct,err,h.nonneg (s.pt x).1]
    with _ cl trip hb cb cf ct err n
  rw [ride_token cl cb cf ct]
  refine ⟨?_, (add_le_add err (mul_le_mul_of_nonneg_left
    (sub_le_sub_right trip.2.2 _) hb.1)).trans ?_⟩
  · unfold token; aprice [hb,trip.2.1]
  · have u' : 0 ≤ N ^ (-kap) := Real.rpow_nonneg N_pos.le _
    linarith only [mul_le_of_le_one_left (mul_nonneg u' n) hb.2]

end Pass
end

/-! ### Summation -/

section
variable [Scene] [Pace] [Span] {ι : Type} {G : Hy (Grid ι)} {p : Hy ESU}

lemma Balanced.find [Nonempty ι] (h : Balanced G) (ht : Ev (p.1 ∈ lit)) :
    ∃ i : Hy ι, Ev (i ∈ G.S) ∧ Ev (aboard (G.C i) p) := by
  by_contra! no
  have z : Ev (∀ i ∈ G.S, G.bump i p = 0) := by
    refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ?_
    filter_upwards [(h.berth i hi).off,ht,ev_not.mpr (no i hi)] with _ w ht n
    exact (w _ (lit_warm ht) n).eq_of_nhds
  obtain ⟨_,z,part,t⟩ := (z.and (h.partition.and ht)).exists_point
  exact zero_ne_one ((Finset.sum_eq_zero z).symm.trans (part _ t))

variable [Stage]

structure Manifest (G : Hy (Grid ι)) (a : Hy Legs) (F : Hy Weight)
    (T : Hy (ι → Ticket)) : Prop extends Balanced G, Deck a, Base F where
  ready (i : Hy ι) (hi : Ev (i ∈ G.S)) : Ready a (G.C i) F (T i)

namespace Manifest
variable {a : Hy Legs} {F : Hy Weight} {T : Hy (ι → Ticket)}
variable (h : Manifest G a F T)
include h

local notation "W" => mix G F T

lemma pass (i : Hy ι) (hi : Ev (i ∈ G.S)) :
    Pass a (G.C i) F (T i) (G.bump i) :=
  ⟨h.toDeck,h.toBase,h.berth i hi,h.ready i hi⟩

lemma hom_freq : Ev (∀ p : ESU, p.1 ∈ warm → scales ((W).freq p)) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun ht => ?_
  have e : Ev (∀ i ∈ G.S, scales (token (G.bump i) F (T i) p)) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => (h.pass i hi).scales_token ht
  filter_upwards [e,h.hom] with _ e f z hz r hr
  dsimp only [mix]
  rw [mul_add,f _ z hz r hr,Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i hi => e i hi z hz r hr)

lemma factor : Ev (∀ p : ESU, p.1 ∈ warm → ESU.z p = 0 →
    ∀ᶠ q in 𝓝 p, ∀ ζ, (W).freq q ζ = (W).factor q * F q ζ) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun ht => ev_imp.mpr fun w => ?_
  have e : Ev (∀ i ∈ G.S, ∀ᶠ q in 𝓝 p, ∀ ζ,
     token (G.bump i) F (T i) q ζ = crumb (G.bump i) (T i) q * F q ζ) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => (h.pass i hi).factor ht w
  filter_upwards [e] with _ e
  filter_upwards [G.S.finite_toSet.eventually_all.mpr e] with q hq z
  dsimp only [mix]
  rw [add_mul, one_mul, Finset.sum_mul]
  exact congrArg _ (Finset.sum_congr rfl fun i hi => hq i hi z)

open scoped RM.BudgetPrice
attribute [local price_def] N alpha kap

variable [Sparse] [Timing] [GoodSpan] {t : Hy ℝ}

lemma fee_deriv (ht : Ev (t ∈ warm)) :
    Ev (deriv (W).fee t = ∑ i ∈ G.S, deriv (T i).fee t) := by
  have e : Ev (∀ i ∈ G.S, DifferentiableAt ℝ (T i).fee t) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => (cd1 ((h.ready i hi).charge.jet t
      (faint_time (ht.mono (warm_hearth ·))))).mono fun u => u.differentiableAt one_ne_zero
  exact e.mono fun u => deriv_fun_sum u

lemma order (ht : Ev (t ∈ warm)) :
    Ev (0 ≤ deriv (W).fee t ∧ ∀ i ∈ G.S, deriv (T i).fee t ≤ deriv (W).fee t) := by
  have e : Ev (∀ i ∈ G.S, 0 ≤ deriv (T i).fee t) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => (h.pass i hi).nonneg t
  filter_upwards [e,h.fee_deriv ht] with _ e d
  rw [d]; exact ⟨Finset.sum_nonneg e,fun _ hi => Finset.single_le_sum e hi⟩

lemma covers (ht : Ev (t ∈ warm)) (i : Hy ι) (hi : Ev (i ∈ G.S)) :
    Ev (deriv (T i).fee t ≤ deriv (W).fee t) :=
  ((h.order ht).and hi).mono fun u => u.1.2 _ u.2

variable [Nonempty ι]

lemma fee_jet (t : Hy ℝ) (ht : Ev (t ∈ warm)) : AllJetAt coarse 1 (W).fee t :=
  all_sum (S := G.S) (by aprice [h.count]) (fun i => (T i).fee) fun i hi =>
    (h.ready i hi).charge.jet t (faint_time (ht.mono (warm_hearth ·)))

lemma fee_small : Ev (∀ t ∈ warm, |(W).fee t| ≤ 1 ∧ 0 ≤ deriv (W).fee t) := by
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht => Ev.and ?_ (h.order ht).left
  have u : (W).fee t ≲[faint] N ^ (-kap) :=
    cost_sum h.count (fun i => (T i).fee t) fun i hi =>
      .of_abs_le (((h.ready i hi).charge.small t (faint_time (ht.mono (warm_hearth ·)))).mono
        fun e => e.trans (le_abs_self _))
  price [u]

lemma seam : Ev (∀ p : ESU, p.1 ∈ lit → ESU.z p = 0 → ∀ b,
    ‖gap a b p‖ ≤ N ^ (-2*kap) ∧
    ∀ j, ‖Ederiv j (gap a b) p‖ ≤ N ^ (-2*kap) * deriv (W).fee p.1) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun ht => ev_imp.mpr fun hw => ?_
  obtain ⟨i,hi,hp⟩ := h.toBalanced.find ht
  filter_upwards [(h.pass i hi).rail hp hw, h.covers (ht.mono (lit_warm ·)) i hi] with _ r l b
  exact ⟨r.gap b, fun j =>
    (r.grad b j).trans (mul_le_mul_of_nonneg_left l (Real.rpow_nonneg N_pos.le _))⟩

variable [LocalGeoAPI]

omit [Sparse] [Timing] [GoodSpan] in
lemma freq_jet (s : Hy Patch) (x ζ : Hy (V 4))
    (hx : Roomy x) (hz : Nice ζ) (ht : Ev ((s.pt x).1 ∈ warm)) :
    AllJetAt coarse 1 (over s (W).freq) (x,ζ) :=
  ((h.jet s x ζ hx hz).mono_budget (Budget.subpow_le_poly ..)).add
    (all_sum (c := coarse) (S := G.S) (by aprice [h.count]) (fun i => over s (token (G.bump i) F (T i)))
      fun i hi => (h.pass i hi).token_jet hx hz ht)

lemma factor_cost (s : Hy Patch) (x : Hy (V 4)) (hx : Roomy x)
    (ht : Ev ((s.pt x).1 ∈ lit)) (hw : Ev (ESU.z (s.pt x) = 0)) :
    (W).factor (s.pt x) ≲[faint] 1 ∧
    JetAt faint 1 (1 + deriv (W).fee (s.pt x).1) (fun y => (W).factor (s.pt y)) x := by
  have ht' : Ev ((s.pt x).1 ∈ warm) := ht.mono (lit_warm ·)
  constructor
  · dsimp only [mix]
    exact .add (.refl _) (cost_sum h.count _ fun i hi => by
      aprice [((h.pass i hi).factor_cost hx ht' hw).1])
  exact JetAt.add (.const (by aprice [(h.order ht').left])) (jet_sum h.count
    (fun i y => crumb (G.bump i) (T i) (s.pt y)) fun i hi => by
      ajprice [((h.pass i hi).factor_cost hx ht' hw).2,h.covers ht' i hi,
        (h.pass i hi).nonneg (s.pt x).1])

variable [DispersionAPI]

omit [Nonempty ι] [Sparse] [Timing] [GoodSpan] in
lemma linear (b : Bool) (ζ : Hy (V 4)) (ht : Ev (p.1 ∈ warm))
    (hz : Shore (cloth a b p) ζ) :
    Ev (ride (cloth a b) (W).freq p ζ =
      ride (cloth a b) F p ζ +
      ∑ i ∈ G.S, ride (cloth a b) (token (G.bump i) F (T i)) p ζ) := by
  obtain ⟨s,x,hx,rfl⟩ := cover @p
  have e : Ev (∀ i ∈ G.S, ContDiffAt ℝ 1 (over s (token (G.bump i) F (T i))) (x,ζ)) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => cd1 ((h.pass i hi).token_jet hx hz.nice ht)
  filter_upwards [e,h.toDeck.clean b hz,cd1 (h.jet s x ζ hx hz.nice)] with _ e c f
  exact ride_mix G F T c f e

omit h [Request] [Design] [Scene] [Pace] [Span] [Stage] [Sparse] [Timing]
  [GoodSpan] [LocalGeoAPI] [DispersionAPI] in
lemma final_cost {c : Budget} {s x y : Hy ℝ} {r : ℝ}
    (h : Ev (0 < x)) (lo : 1 ≲[c] x) (err : y - x ≺[c] 1)
    (e : s ≺[c] 1) (hr : 0 < r) :
    Ev (x / 2 ≤ y ∧ 2 * s ≤ r * y) := by
  have k : Ev (x / 2 ≤ y) := by
    have u : Ev (-(y-x) ≤ x / 2) := by aprice [h,lo,err]
    exact u.mono fun v => by linarith only [v]
  aprice [h,lo,k,e,hr]

lemma trip (b : Bool) (p : Hy ESU) (ζ : Hy (V 4))
    (ht : Ev (p.1 ∈ lit)) (hs : Ev (onSide b p)) (hz : Ev (Key (cloth a b p) ζ)) :
    1 ≲[faint] (W).freq p ζ ∧
    Ev (0 < (W).freq p ζ ∧
      ride (cloth a b) (W).freq p ζ ≤ iota * (sigma + deriv (W).fee p.1) * (W).freq p ζ) := by
  obtain ⟨i,hi,hp⟩ := h.toBalanced.find ht
  obtain ⟨lo,t⟩ := (h.ready i hi).trip b _ _ hp hs hz
  have shore := h.toDeck.shore b (hs.mono on_side) hz
  have m : Ev (p.1 ∈ warm) := ht.mono (lit_warm ·)

  have err : (W).freq p ζ - F p ζ ≲[faint] N ^ (-10*kap) := by
    simp only [mix,add_sub_cancel_left]
    exact cost_sum h.count _ fun j hj =>
      .of_abs_le (((h.pass j hj).ride m hs hz).mono fun q => q.1.trans (le_abs_self _))
  have r : Ev (∀ j ∈ G.S, ride (cloth a b) (token (G.bump j) F (T j)) p ζ ≤
      2 * N ^ (-kap) * deriv (T j).fee p.1 +
      G.bump j p * (iota / 2 * sigma * F p ζ - ride (cloth a b) F p ζ)) :=
    ev_forall.mpr fun j => ev_imp.mpr fun hj => ((h.pass j hj).ride m hs hz).right
  have drift : Ev (ride (cloth a b) (W).freq p ζ ≤
      iota / 2 * sigma * F p ζ + 2 * N ^ (-kap) * deriv (W).fee p.1) := by
    filter_upwards [h.linear b _ m shore,r,h.partition,ht,h.fee_deriv m] with _ e r u ht d
    rw [e]
    refine (add_le_add le_rfl (Finset.sum_le_sum r)).trans ?_
    rw [Finset.sum_add_distrib,← Finset.sum_mul,u _ ht,one_mul,← Finset.mul_sum,← d]
    exact le_of_eq (by ring)
  have k : Ev (F p ζ / 2 ≤ (W).freq p ζ ∧ 2 * N ^ (-kap) ≤ iota * (W).freq p ζ) := by
    exact final_cost t.left lo (by price [err]) (by price []) iota_pos
  refine ⟨by aprice [k.left,t.left,lo], ?_⟩
  filter_upwards [drift,k,t.left,sigma_rate.1,(h.order m).left] with _ d k t s n
  refine ⟨(half_pos t).trans_le k.1,d.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_right k.2 n,
    mul_le_mul_of_nonneg_left k.1 (mul_pos iota_pos s).le]

lemma journey : Journey a F (W) where
  toDeck := h.toDeck
  toBase := h.toBase
  fee_jet := h.fee_jet
  fee_small := h.fee_small
  hom_freq := h.hom_freq
  factor := h.factor
  factor_size := h.factor_cost
  freq_jet := h.freq_jet
  seam := h.seam
  trip := h.trip

end Manifest
end

/-! ### Partition from shells

We use both the original and reflected tiles from the null estimates.
We keep those that can help cover sites in the lit region. For each such
tile we lift the center to unwrapped time, and simply take any good
coordinate patch there.
-/

namespace Map
open Null

abbrev Index := Tile × Bool

section
omit [Request] [Design]

def view : Bool → ESU → ESU
  | false => id
  | true => ESU.mirror

lemma back (b : Bool) (p : ESU) : view b (view b p) = p := by
  cases b; rfl; exact ESU.mirror_mirror _

lemma clock (b : Bool) (p : ESU) : (view b p).1 = p.1 := by cases b <;> rfl

lemma how_far (b : Bool) (p q : ESU) :
    dist (view b p).2 (view b q).2 = dist p.2 q.2 := by
  cases b
  · rfl
  rw [Subtype.dist_eq,Subtype.dist_eq,dist_pi_def,dist_pi_def]
  refine congrArg _ (Finset.sup_congr rfl fun i _ => NNReal.eq ?_)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change dist (S3.z (S3.mirror _)) (S3.z (S3.mirror _)) = _
    rw [S3.z_mirror,S3.z_mirror,dist_neg_neg]; rfl
  · change dist (S3.xyz (S3.mirror _) j) (S3.xyz (S3.mirror _) j) = _
    rw [S3.xyz_mirror,S3.xyz_mirror]; rfl

def mirror : Bool → Mat 4 4
  | false => 1
  | true => Patch.flipMat .wall

lemma over_pt [LocalGeoAPI] (b : Bool) (s : Patch) (x : V 4) :
    s.pt (mirror b *ᵥ x) = view b (s.pt x) := by
  cases b
  · simp [mirror,view]
  · exact s.flip_pt .wall x

lemma over_norm [LocalGeoAPI] (b : Bool) (x : V 4) :
    ‖mirror b *ᵥ x‖ = ‖x‖ := by
  cases b
  · simp [mirror]
  · exact Patch.norm_flipMat .wall x

end

section
variable [Moment]

/-- Large enough that the floor just comes from the `N` rule. -/
def scale := m ^ (-3 : ℝ)

/-- Lifted center. -/
def middle (i : Index) : ESU :=
  (fold i.1.center.1, (view i.2 i.1.center).2)

def bump [Horizon] (i : Index) (p : ESU) :=
  i.1.weight (view i.2 p)

lemma width (i : Index) : Leak.width (middle i) = Leak.width i.1.center := by
  have h : Function.Periodic Real.sin Period.len := fun t => by
    rw [len_eq,Yperiod,mul_comm _ Yradius,Yradius,Real.sin_add_nat_mul_two_pi]
  have e (b : Bool) (p : ESU) : S3.xyz (view b p).2 = S3.xyz p.2 := by
    cases b; rfl; exact S3.xyz_mirror p.2
  unfold Leak.width middle
  rw [periodic_fold h,e]

lemma gear [Tempo] [Horizon] (i : Index) : P (middle i).1 = P i.1.center.1 :=
  periodic_fold P_periodic _

variable [Horizon]

def Keep (e : Tile) :=
  e.factor tT ≠ 0 ∧ fold e.center.1 ∈ Set.Icc (-0.72 * L) (tT - 0.04 * L)

variable {i : Index} {p : ESU}

omit [Request] [Design] [Moment] in
lemma nonzero (h : bump i p ≠ 0) : i.1.factor tT ≠ 0 ∧ i.1.bump (view i.2 p) ≠ 0 :=
  mul_ne_zero_iff.mp h

lemma lift_dist (r : Room) (l : 1 < L) (s : i.1.Shape scale) (hp : p.1 ∈ hearth)
    (nz : bump i p ≠ 0) :
    dist p (middle i) ≤ 0.000001 * i.1.R := by
  obtain ⟨a,b⟩ := max_le_iff.mp (s.supp _ (nonzero nz).2)
  rw [clock,arc_comm,arc] at a
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  swap
  · change dist p.2 (view i.2 _).2 ≤ _
    rw [← how_far i.2,back]; exact b

  have small : |fold (i.1.center.1 - p.1) + p.1| < Period.len/2 := by
    rw [len_eq]
    rw [abs_le] at a
    exact abs_lt.mpr ⟨by linarith only [a.1,s.hi,r.1,r.2,hp.1,l],
      by linarith only [a.2,s.hi,r.1,r.2,hp.2,l]⟩
  have u := fold_self small
  rw [fold_fold_add,sub_add_cancel] at u
  change dist (p.1 : ℝ) (fold i.1.center.1) ≤ _
  rwa [u, Real.dist_eq,abs_sub_comm,add_sub_cancel_right]

lemma keep (r : Room) (l : 1 < L) (s : i.1.Shape scale) (hp : p.1 ∈ lit)
    (nz : bump i p ≠ 0) : Keep i.1 := by
  obtain ⟨a,b⟩ := abs_le.mp ((time_dist p (middle i)).trans
    (lift_dist r l s (warm_hearth (lit_warm hp)) nz))
  refine ⟨(nonzero nz).1,?_,?_⟩
  · change _ ≤ (middle i).1; linarith only [b,s.hi,l,hp.1]
  · change (middle i).1 ≤ _; linarith only [a,s.hi,l,hp.2]

variable [LocalGeoAPI]

def cabin (i : Index) : Cabin :=
  ⟨middle i, (Patch.cover (middle i)).choose, i.1.R⟩

lemma shape (s : i.1.Shape scale) (k : Keep i.1) : (cabin i).Shape := by
  obtain ⟨x,hx,e⟩ := (Patch.cover (middle i)).choose_spec
  change (cabin i).s.pt x = (cabin i).c at e
  refine ⟨k.2,s.pos,s.hi, (width i).le.trans s.width, ?_, ?_⟩
  · rw [← e]; exact Patch.valid_pt _ _
  · rw [Cabin.seat, ← e, Patch.loc_pt]; exact hx.trans (by norm_num)

lemma off (r : Room) (l : 1 < L) (s : i.1.Shape scale)
    (hp : p.1 ∈ warm) (ho : ¬ aboard (cabin i) p) : bump i =ᶠ[𝓝 p] 0 := by
  have a : ∀ᶠ q : ESU in 𝓝 p, q.1 ∈ hearth :=
    continuous_fst.continuousAt.eventually (Icc_mem_nhds
      (by linarith only [l,hp.1]) (by linarith only [l,hp.2]))
  have d : 0.0000012 * i.1.R < dist p (middle i) := lt_of_not_ge ho
  filter_upwards [a,(continuous_id.dist continuous_const).continuousAt.eventually
    (lt_mem_nhds d)] with q hq dq
  change _ < dist q (middle i) at dq
  by_contra nz
  linarith only [dq,lift_dist r l s hq nz,s.pos]

open Classical in
def grid (t : Finset Tile) : Grid Index where
  S := (t.filter Keep) ×ˢ Finset.univ
  bump := bump
  C := cabin

lemma mem {t : Finset Tile} : i ∈ (grid t).S ↔ i.1 ∈ t ∧ Keep i.1 := by
  classical
  simp [grid]

lemma card (t : Finset Tile) : (grid t).S.card ≤ t.card * 2 := by
  classical
  simpa [grid] using Nat.mul_le_mul_right 2 (Finset.card_filter_le t Keep)

lemma partition (r : Room) (l : 1 < L) (t : Finset Tile)
    (s : ∀ e ∈ t, e.Shape scale) (hp : p.1 ∈ lit) :
    ∑ i ∈ (grid t).S, bump i p = ∑ e ∈ t, (e.weight p + e.weight (ESU.mirror p)) := by
  trans ∑ i ∈ t ×ˢ Finset.univ, bump i p
  · apply Finset.sum_subset
    · exact fun i hi => Finset.mem_product.mpr ⟨(mem.mp hi).1,Finset.mem_univ _⟩
    intro i hi n
    have m := (Finset.mem_product.mp hi).1
    exact not_ne_iff.mp fun nz => n (mem.mpr ⟨m,keep r l (s _ m) hp nz⟩)
  · rw [Finset.sum_product]; simp [bump,view,add_comm]

end

variable [Scene] [Pace] [Span] [Mosaic]

structure InGrid (i : Hy Index) : Prop where
  tile : Ev (i.1 ∈ tiles scale)
  keep : Ev (Keep i.1)

attribute [local price_def] scale thicken
open scoped Years.TimePrice RM.BudgetPrice

omit [Pace] [Span] [Mosaic] in
lemma large : Ev (1 ≤ scale) := by price []

omit [Pace] [Span] [Mosaic] in
lemma long : Ev (1 < L) := by price []

variable [MosaicOK]

namespace InGrid
variable {i : Hy Index} (h : InGrid i)
include h

lemma shape : Ev (i.1.Shape scale ∧ Cm ESU ∞ i.1.bump) := by
  filter_upwards [MosaicOK.shape,h.tile,large] with _ u m l; exact u _ l _ m

lemma floor : Ev (floorRadius i.1.G scale = N / i.1.G) := by
  have g : Ev (m ^ (-gam/2) ≤ i.1.G ∧ i.1.G ≤ m ^ (-1.5:ℝ)) :=
    h.shape.left.mono fun s => ⟨s.G_lo,s.G_hi⟩
  unfold floorRadius
  price [g]

lemma range : Ev (0 ≤ i.1.factor tT ∧ i.1.factor tT ≤ 1) :=
  h.shape.left.mono fun s => s.factor_bounds _

lemma bounds : Ev (∀ p, 0 ≤ bump i p ∧ bump i p ≤ 1) :=
  h.shape.left.mono fun s p => by
    unfold bump Tile.weight
    aprice [s.factor_bounds tT,s.bump_bounds (view i.2 p)]

variable [GoodSpan] [LocalGeoAPI]

lemma valid : Valid (cabin i) := by
  have pos : Ev (0 < i.1.G) := h.shape.left.mono fun s =>
    (Real.rpow_pos_of_pos m_pos _).trans_le s.G_lo
  have lo : Ev (N / i.1.G ≤ i.1.R) := (h.floor.and h.shape.left).mono fun q =>
    q.1.ge.trans q.2.lo
  have e : Ev ((cabin i).Λ = i.1.R * P i.1.center.1) :=
    .of_forall fun {_} => congrArg (i.1.R * ·) (gear i)
  have k := MosaicOK.gear large h.tile (h.keep.mono fun a => a.1)
  refine ⟨(h.shape.left.and h.keep).mono fun q => Map.shape q.1 q.2,by price [lo,pos,e,k],?_⟩
  rcases ev_or.mp (h.shape.left.mono fun s => s.annulus) with g|g
  · left; price [lo,pos,e,k,g,h.floor]
  · exact .inr (g.mono fun s => s.trans (le_of_eq (congrArg (10 * ·) (width i).symm)))

lemma radius : Ev (0 < i.1.R ∧ i.1.R ≤ 1) := Hour.radius h.valid

lemma jet (k : ℕ) (s : Hy Patch) (x : Hy (V 4)) (hx : Roomy x) :
    JetAt .base k (i.1.R ^ k)⁻¹ (fun y => bump i (s.pt y)) x := by
  let g : Hy (V 4 → V 4) := fun y => mirror i.2 *ᵥ y
  let f : Hy (V 4 → ℝ) := fun y => i.1.bump (s.pt y)
  have room : Roomy (g x) := hx.mono fun q => (over_norm i.2 x).le.trans q
  have m : ‖mirror i.2‖ ≲ 1 := by
    obtain ⟨b,he⟩ : ∃ b : Bool, Ev (i.2 = b) := by
      rcases ev_or.mp (.of_forall (fun {_} => Bool.eq_false_or_eq_true i.2)) with e|e <;> exact ⟨_,e⟩
    have e : Ev (‖mirror i.2‖ = ‖mirror b‖) := he.mono fun q => by rw [q]
    aprice [e]
  have a : JetAt .base k 1 g x := by dsimp only [g]; ajprice [m,hx.size]
  have q : JetAt .base k (i.1.R ^ k)⁻¹ f (g x) := by
    refine patch_jet room (h.shape.right.mono fun d => (d.of_le ?_).cmAt) ?_
    · exact WithTop.coe_le_coe.mpr le_top
    intro l hl
    aprice [MosaicOK.bump large h.tile l (s.pt (g x)),h.radius,hl]

  have r : JetAt .base k (i.1.R ^ k)⁻¹ (fun y => i.1.factor tT * f (g y)) x := by
    ajprice [h.range,a,q]
  exact r.congr (.of_forall fun {_} => .of_forall fun y => by
    simp only [bump,Tile.weight,f,g,over_pt])

lemma berth [Timing] : Berth (cabin i) (bump i) where
  valid := h.valid
  bounds := h.bounds
  off := by
    filter_upwards [Timing.room,long,h.shape.left] with _ r l s _; exact off r l s
  bump_jet s x hx k := by
    have c : i.1.R ≐[coarse] 1 := radius_coarse h.valid
    ajprice [c,h.jet k s x hx]
  slope s x hx := by simpa only [pow_one] using! h.jet 1 s x hx

end InGrid

variable [Sparse] [Timing] [GoodSpan] [LocalGeoAPI]

lemma balanced : Balanced (grid (tiles scale)) where
  count := by
    have n : Ev ((↑(grid (tiles scale)).S.card : ℝ) ≤ Yperiod * d⁻¹ * 2) := by
      filter_upwards [MosaicOK.count,large] with _ c l
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (c _ l) (by norm_num))
      exact_mod_cast card (tiles scale)
    price [n,Yperiod_bounds,faint_M]
  berth i hi :=
    InGrid.berth ⟨(hi.mono mem.mp).left,(hi.mono mem.mp).right⟩
  partition := by
    filter_upwards [Timing.room,long,MosaicOK.shape,MosaicOK.partition,large] with _ r l s k g p hp
    exact (partition r l _ (fun e he => (s _ g e he).1) hp).trans (k _ g p)

end Map

section

local instance : Nonempty Map.Index :=
  ⟨(⟨(0,1),⟨⟨false⟩,0⟩,0,0,0,0,0⟩,false)⟩

variable [Scene] [Pace] [Span]
variable [Sparse] [Timing] [GoodSpan] [LocalGeoAPI] [Null.Mosaic] [Null.MosaicOK]

/-- The lit region can be tested on cabins. -/
public theorem find_cabin (p : Hy ESU) (ht : Ev (p.1 ∈ lit)) :
    ∃ C : Hy Cabin, Valid C ∧ Ev (p ∈ C.spot) := by
  obtain ⟨i,hi,hp⟩ := Map.balanced.find ht
  exact ⟨_,(Map.balanced.berth i hi).valid,hp.mono aboard.spot⟩

variable [Stage]

/-- Putting the tile certificates together. -/
public theorem glue [DispersionAPI] {a : Hy Legs} {F : Hy Weight} (base : Base F)
    (deck : Deck a) (T : Hy (Cabin → Ticket))
    (h : ∀ C : Hy Cabin, Valid C → Ready a C F (T C)) :
    ∃ W : Hy Watch, Journey a F W := by
  have m : Manifest _ a F (fun i => T (Map.cabin i)) :=
    ⟨Map.balanced, deck, base, fun i hi => h _ (Map.balanced.berth i hi).valid⟩
  exact ⟨_,m.journey⟩

end

/-! ## The signal on the cylinder

The result still scales with the large degree; we'll normalize
in making the pen.
-/

@[expose] public section

structure Lamp where
  power : ℝ → ℝ
  signal : Weight
  rate : ℝ → ℝ

def Lamp.margin (L : Lamp) (t : ℝ) := L.power t * L.rate t

/-- Degree of homogeneity. -/
def order := 2*D+1

/-- Structural properties of the signal. -/
structure Lamp.Sound [Moment] [Horizon] (L : Lamp) : Prop where
  positive (t) : 0 ≤ L.power t
  blank (t) : foldTime t ∉ ink → L.power t = 0
  off (p : ESU) : foldTime p.1 ∉ ink → L.signal p = 0
  per : Per L.signal
  scale (p : ESU) (ζ : V 4) (hz : ζ 0 < 0) {r : ℝ} (hr : 0 < r) :
    L.signal p (r • ζ) = r ^ order * L.signal p ζ
  shadow (p : ESU) : ESU.z p = 0 → shadow p (L.signal p)

variable [Scene]

/-- Additional pointwise estimates via a local factorization.
The extra margin rate is only spent on base derivatives, and at
the wall the budget is faint. -/
structure Halo (L : Hy Lamp) (j : Hy Site) : Prop where
  one : Ev (1 ≤ L.rate j.pt.1)
  size : L.margin j.pt.1 ≲[coarse] 1
  detail : ∃ (k : Hy (V 4 → ℝ)) (G : Hy (PS 4 → ℝ)),
    Ev (∀ᶠ y in 𝓝 j.x, ∀ ζ, over j.s L.signal (y,ζ) = k y * G (y,ζ)) ∧
    (k j.x ≲[toll j] L.power j.pt.1) ∧
    JetAt (toll j) 1 (L.margin j.pt.1) k j.x ∧
    ∀ ζ : Hy (V 4), Nice ζ → AllJetAt (toll j) 1 G (j.x,ζ)

variable [Span]

/-- The signal in the form needed for the final symbol construction. -/
structure Bright (a : Hy Legs) (L : Hy Lamp) : Prop extends Deck a where
  sound : Ev L.Sound
  power : Coeff coarse 1 (fun y => L.power y.1)
  target (t : Hy ℝ) (ht : Ev (foldTime t ∈ target)) : 1 ≲[coarse] L.power t
  jet (s : Hy Patch) (x ζ : Hy (V 4)) (hx : Roomy x) (hz : Nice ζ) :
    AllJetAt coarse 1 (over s L.signal) (x,ζ)
  halo (j : Hy Site) (hj : Ev j.active) : Halo L j

  stitch (P : Hy Pen) (j : Hy Site) (hj : Ev j.active)
      (hr : Ev (P.rate j = L.rate j.pt.1)) : Stitch P j a
  root : Ev (∀ b p ζ, onSide b p → foldTime p.1 ∈ lit → Key (cloth a b p) ζ →
    L.margin p.1 * N ^ (-kap / 1000) ≤ -ride (cloth a b) L.signal p ζ)

end

namespace Watch

section
variable [Moment]

def port (p : ESU) : ESU := (fold p.1,p.2)

variable [Horizon]

/-- Time cutoff tapering off to the right; the left cutoff only
serves the periodization. -/
def taper (t : ℝ) :=
  step (50*(t + 0.825*L)/L) * step (60*(tT-t-0.08*L)/L)

lemma nonneg (t : ℝ) : 0 ≤ taper t := mul_nonneg (step_range _).1 (step_range _).1

lemma outside {t} (h : t ∉ ink) : taper t = 0 := by
  unfold ink Set.Icc at h
  change ¬(_ ≤ t ∧ t ≤ _) at h
  unfold taper
  rcases not_and_or.mp h with a | a
  · exact mul_eq_zero_of_left (step_left (by rw [div_le_iff₀ L_pos]; linarith only [L_pos,a])) _
  · exact mul_eq_zero_of_right _ (step_left (by rw [div_le_iff₀ L_pos]; linarith only [L_pos,a]))

lemma steady {t} (h : t ∈ target) : taper t = 1 := by
  rw [taper,step_right,step_right,one_mul]
  · rw [le_div_iff₀ L_pos]; linarith only [h.2,L_pos]
  · rw [le_div_iff₀ L_pos]; linarith only [h.1,L_pos]

lemma cd : ContDiff ℝ ∞ taper :=
  (smooth_step.comp (by fun_prop)).mul (smooth_step.comp (by fun_prop))

lemma falling {t} (h : t ∈ lit) : deriv taper t ≤ 0 := by
  have e : taper =ᶠ[𝓝 t] fun x => step (60*(tT-x-0.08*L)/L) := by
    filter_upwards [lt_mem_nhds (show -0.75*L < t by aprice [h.1,L_pos])] with x hx
    rw [taper,step_right (by rw [le_div_iff₀ L_pos]; linarith only [hx,L_pos]),one_mul]

  have a := (((hasDerivAt_id' t).const_sub tT |>.sub_const (0.08*L)).const_mul 60).div_const L
  erw [e.deriv_eq,(((smooth_step.differentiable (by simp)).differentiableAt.hasDerivAt).comp t a).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (step_slope _) (by aprice [L_pos])

variable [Tempo]

def fund (W : Watch) (t : ℝ) :=
  Real.exp (-g*sigma*t - W.fee t)

def cash (W : Watch) (t : ℝ) := taper t * W.fund t

def rate (W : Watch) (t : ℝ) :=
  1 + deriv W.fee t + (-deriv W.cash t) / W.cash t

def music (W : Watch) : Weight :=
  fun p ζ => W.cash p.1 * W.freq p ζ ^ order

def lamp (W : Watch) : Lamp where
  power t := W.cash (fold t)
  rate t := W.rate (fold t)
  signal p := W.music (port p)

lemma safe (W : Watch) (t : ℝ) : 0 ≤ W.cash t :=
  mul_nonneg (nonneg t) (Real.exp_pos _).le

lemma blank (W : Watch) {t : ℝ} (ht : t ∉ ink) : W.cash t = 0 := by
  rw [cash,outside ht,zero_mul]

lemma cash_falls (W : Watch) {t : ℝ} (ht : t ∈ lit)
    (hd : DifferentiableAt ℝ W.fee t) :
    (g*sigma+deriv W.fee t)*W.cash t ≤ -deriv W.cash t := by
  have u := (((hasDerivAt_id' t).const_mul (-g*sigma)).sub hd.hasDerivAt).exp
  have k := ((cd.differentiable (by simp)).differentiableAt.hasDerivAt.mul u).deriv
  have e := mul_nonpos_of_nonpos_of_nonneg (falling ht)
    (Real.exp_pos (-g*sigma*t - W.fee t)).le
  unfold cash fund
  erw [k]
  simp only [Pi.sub_apply]
  linarith only [e]

lemma balance (W : Watch) {t : ℝ} (hd : DifferentiableAt ℝ W.cash t) :
    W.cash t * W.rate t = (1+deriv W.fee t)*W.cash t - deriv W.cash t := by
  by_cases n : W.cash t = 0
  · have m : IsLocalMin W.cash t := .of_forall fun _ => n.le.trans (W.safe _)
    rw [m.hasDerivAt_eq_zero hd.hasDerivAt,n]; ring
  rw [rate,mul_add _ (_ + _) (_ / _), mul_div_cancel₀ _ n]; ring

end

end Watch

open Watch
namespace Journey

variable [Scene] [Pace] [Span] [Stage]
variable {a : Hy Legs} {F : Hy Weight} {W : Hy Watch}
variable (h : Journey a F W) {t : Hy ℝ}
include h

lemma paid (ht : Ev (t ∈ warm)) :
    Ev (|W.fee t| ≤ 1 ∧ 0 ≤ deriv W.fee t) :=
  (h.fee_small.and ht).mono fun u => u.1 _ u.2

variable [Sparse] [Timing] [GoodSpan]

open scoped Years.TimePrice RM.BudgetPrice

lemma funded (ht : Ev (t ∈ warm)) :
    W.fund t ≐[coarse] 1 := by
  have e : Ev (W.fund t * mu t = m * Real.exp (-W.fee t)) := by
    filter_upwards [Timing.room,ht] with _ r ht
    rw [fund,mu,r.slow_eq (warm_hearth ht),mul_left_comm,← Real.exp_add]
    ring_nf
  price [e,(h.paid ht).left,Timing.mu_lower t,Timing.mu_upper t]

lemma cash_jet (ht : Ev (t ∈ warm)) :
    AllJetAt coarse 1 W.cash t := by
  have b := faint_time (ht.mono (warm_hearth ·))
  have k : AllJetAt coarse 1 taper t := by
    unfold taper
    jprice [b,Timing.tT_bounds,
      step_jet (50*(t + 0.825*L)/L),step_jet (60*(tT-t-0.08*L)/L)]
  have m := h.funded ht
  unfold fund at m
  unfold cash fund
  jprice [k,m,b,h.fee_jet t ht,Timing.rates]

lemma fall (ht : Ev (t ∈ lit)) :
    Ev (0 ≤ deriv W.fee t ∧ 0 ≤ W.cash t ∧
      (sigma + deriv W.fee t) / 2 * W.cash t ≤ -deriv W.cash t ∧
      1 + deriv W.fee t ≤ W.rate t ∧
      W.cash t * W.rate t = (1 + deriv W.fee t) * W.cash t - deriv W.cash t) := by
  have m : Ev (t ∈ warm) := ht.mono (lit_warm ·)
  filter_upwards [cd1 (h.cash_jet m),cd1 (h.fee_jet t m),(h.paid m).right,ht,
    sigma_rate.1, Timing.rates] with _ c f n t' s r
  have d := W.cash_falls t' (f.differentiableAt one_ne_zero)
  refine ⟨n,W.safe t,?_,?_,W.balance (c.differentiableAt one_ne_zero)⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (by aprice [n,s,r.2.2]) (W.safe _)) d
  · rw [rate]; exact le_add_of_nonneg_right (div_nonneg
      (le_trans (mul_nonneg (by aprice [n,s,r.2.2]) (W.safe _)) d) (W.safe _))

lemma rate_one (ht : Ev (t ∈ lit)) : Ev (1 ≤ W.rate t) := by
  aprice [h.fall ht]

lemma margin (ht : Ev (t ∈ lit)) :
    W.cash t * W.rate t ≲[coarse] 1 := by
  have m : Ev (t ∈ warm) := ht.mono (lit_warm ·)
  have k := h.cash_jet m
  have c := k.fderiv.val
  have f := (h.fee_jet t m).fderiv.val
  simp only [← norm_deriv_eq_norm_fderiv] at c f
  aprice [k.val,c,f,(h.fall ht).right.right.right.right]

lemma fine (b : Budget) (ht : Ev (t ∈ lit)) :
    JetAt b 1 (W.cash t * W.rate t) W.cash t := by
  apply one_jet (cd1 (h.cash_jet (ht.mono (lit_warm ·)))) (by aprice [h.rate_one ht])
  simp only [← norm_deriv_eq_norm_fderiv]
  aprice [h.fall ht]

end Journey

section
omit [Request] [Design]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c : Budget} {A R : Hy ℝ} {f g : Hy (E → ℝ)} {x : Hy E}

/-- A first-order estimate with better value bound, for a product. -/
lemma first (r : Ev (1 ≤ R)) (n : ℕ) (a : f x ≲[c] A)
    (b : JetAt c 1 (A*R) f x) (d : g x ≲[c] 1) (e : JetAt c 1 R g x) :
    (f x * g x ^ n ≲[c] A) ∧ JetAt c 1 (A*R) (fun y => f y * g y ^ n) x := by
  induction n with
  | zero => simpa using And.intro a b
  | succ n ih =>
    simp only [pow_succ, ← mul_assoc]
    obtain ⟨cb,db⟩ := cost_one ih.2
    obtain ⟨ce,de⟩ := cost_one e
    refine ⟨by aprice [ih.1,d],one_jet ((cb.and ce).mono fun u => u.1.mul u.2)
      (by aprice [r,ih.1,d]) ?_⟩
    have h : Ev (fderiv ℝ (fun y => f y * g y ^ n * g y) x =
      (f x * g x ^ n) • fderiv ℝ g x + g x • fderiv ℝ (fun y => f y * g y ^ n) x) :=
      (cb.and ce).mono fun u => fderiv_fun_mul (u.1.differentiableAt one_ne_zero)
        (u.2.differentiableAt one_ne_zero)
    hprice [sz h,ih.1,d,db,de]

end

/-! ### Periodizing -/

section
variable [Moment]

lemma port_val {E : Type} {f : ESU → E} (hf : Per f) (p : ESU) :
    f (port p) = f p :=
  periodic_fold (f := fun u => f (u,p.2)) (fun u => hf (u,p.2)) p.1

lemma port_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ESU → E} (hf : Per f) (i : Fin 4) (p : ESU) :
    Ederiv i f (port p) = Ederiv i f p := by
  refine port_val (fun q => ?_) p
  rw [← Ederiv_shift, show (fun z => f (ESU.shift Period.len z)) = f from funext hf]

lemma port_ride {g : ESU → Mat 4 4} {F : Weight} (hg : Per g) (hf : Per F) (p : ESU) (ζ : V 4) :
    ride g F (port p) ζ = ride g F p ζ := by
  have h : Per (H g) := fun q => by funext z; simp only [H,hg q]
  have h₁ : Per (fun x => F x ζ) := fun q => by simp only [hf q]
  have h₂ : Per (fun x => H g x ζ) := fun q => by simp only [h q]
  simp only [ride,poisson,port_val h,port_val hf,port_deriv h₁,port_deriv h₂]

variable [Horizon]

lemma inland : ink ⊆ warm :=
  Set.Icc_subset_Icc (by linarith only [L_pos]) (by linarith only [L_pos])

lemma far (r : Room) (t : ℝ) (ht : t ≤ -(Yperiod / 4) ∨ Yperiod / 4 ≤ t) :
    t ∉ ink := by
  intro m
  rcases ht with h|h <;> linarith only [h,r.1,r.2,m.1,m.2,L_pos]

omit [Horizon] in
def pan (s : Patch) (x : V 4) : Patch :=
  { s with t := s.t + (fold (s.pt x).1 - (s.pt x).1) }

omit [Horizon] in
lemma pan_pt (s : Patch) (x : V 4) : (pan s x).pt x = port (s.pt x) := by
  refine Prod.ext ?_ rfl
  dsimp only [pan,Patch.pt,port]
  ring

lemma pan_id (r : Room) {s : Patch} {x : V 4} (h : (s.pt x).1 ∈ warm) :
    pan s x = s := by
  have e : fold (s.pt x).1 = (s.pt x).1 := r.fold_eq (warm_hearth h)
  simp [pan,e]

omit [Horizon] in
lemma pan_fold (s : Patch) (x y : V 4) : port (s.pt y) = port ((pan s x).pt y) := by
  refine Prod.ext ?_ rfl
  obtain ⟨n,hn⟩ := exists_fold (s.pt x).1
  have k : ((pan s x).pt y).1 = (s.pt y).1 + n • Period.len := by
    rw [pan,hn]; dsimp only [Patch.pt]; ring
  simp only [port,k,fold_add_zsmul]

variable [Tempo]

lemma mute (W : Watch) (p : ESU) (m : p.1 ∉ ink) : W.music p = 0 := by
  funext ζ; rw [music,W.blank m,zero_mul]; rfl

lemma off (W : Watch) (p : ESU) (m : foldTime p.1 ∉ ink) : W.lamp.signal p = 0 :=
  mute W (port p) m

lemma per_signal (W : Watch) : Per W.lamp.signal := fun p =>
  congrArg W.music (Prod.ext (fold_periodic p.1) rfl)

lemma pan_sync [LocalGeoAPI] (r : Room) (W : Watch) (s : Patch) (x : V 4) :
    ∀ᶠ y in 𝓝 x, W.lamp.power (s.pt y).1 = W.cash ((pan s x).pt y).1 ∧
      W.lamp.signal (s.pt y) = W.music ((pan s x).pt y) := by
  have k : |((pan s x).pt x).1| < 3 * Yperiod / 4 := by
    rw [pan_pt]; exact (foldTime_bound (s.pt x).1).trans_lt (by linarith only [Yperiod_pos])

  filter_upwards [(pan s x).cd_pt.continuous.fst.abs.continuousAt.eventually
    (gt_mem_nhds k)] with y hy
  change W.cash (port (s.pt y)).1 = _ ∧ W.music (port (s.pt y)) = _
  rw [pan_fold s x]
  refine ⟨fold_support W.cash (fun t ht => W.blank (far r t ht)) _ hy, funext fun ζ => ?_⟩
  exact fold_support (fun t => W.music (t,((pan s x).pt y).2) ζ)
    (fun t ht => congrFun (mute W _ (far r t ht)) ζ) _ hy

end

section

variable [Scene] [Pace] [Span] [Stage]
variable {a : Hy Legs} {F : Hy Weight} {W : Hy Watch}

namespace Journey
variable (h : Journey a F W)
include h

lemma sound : Ev W.lamp.Sound := by
  filter_upwards [h.hom_freq,h.factor,h.shadow] with _ f e u
  refine ⟨fun t => W.safe (fold t),fun _ ht => W.blank ht,off W,per_signal W,?_,?_⟩
  · intro p ζ hz r hr
    by_cases m : foldTime p.1 ∈ ink
    swap
    · simp [off W p m]
    simp only [lamp,music,f (port p) (inland m) ζ hz r hr,mul_pow]
    ring
  · intro p w ζ hz r
    by_cases m : foldTime p.1 ∈ ink
    swap
    · rw [off W p m]; rfl
    have fact := (e (port p) (inland m) w).self_of_nhds
    change W.music (port p) (ζ + r • nu (port p)) = W.music (port p) ζ
    rw [music,music,fact,fact,u (port p) w ζ hz r]

variable [Sparse] [Timing] [GoodSpan]

lemma target (t : Hy ℝ) (ht : Ev (foldTime t ∈ target)) : 1 ≲[coarse] W.lamp.power t := by
  have k : Ev (fold t ∈ warm) := ht.mono fun m => ⟨m.1.trans' (by aprice [L_pos]),
    m.2.trans (by aprice [L_pos])⟩
  have e : Ev (W.lamp.power t = W.fund (fold t)) := ht.mono fun m => by
    change W.cash (foldTime t) = _
    rw [cash,steady m,one_mul]; rfl
  aprice [e,h.funded k]

variable {s : Hy Patch} {x : Hy (V 4)}
open scoped RM.BudgetPrice

omit h [Stage] in
lemma time_jet (hx : Roomy x) (m : Ev ((s.pt x).1 ∈ warm)) :
    AllJetAt faint 1 (fun y => (s.pt y).1) x := by
  have k := faint_time (m.mono (warm_hearth ·))
  dsimp only [Patch.pt] at k ⊢
  have b : s.t ≲[faint] 1 := by hprice [k,hx.size]
  ajprice [b,hx.size]

variable [LocalGeoAPI]

omit h [Stage] [Sparse] [Timing] [GoodSpan] [Pace] in
lemma dark (m : ¬Ev ((s.pt x).1 ∈ warm)) :
    Ev (∀ᶠ y in 𝓝 x, (s.pt y).1 ∉ ink) :=
  (ev_not.mpr m).mono fun q => s.cd_pt.continuous.fst.continuousAt.eventually
    (isClosed_Icc.isOpen_compl.mem_nhds (mt (inland ·) q))

lemma cash_local (s : Hy Patch) (hx : Roomy x) :
    AllJetAt coarse 1 (fun y => W.cash (s.pt y).1) x := by
  by_cases m : Ev ((s.pt x).1 ∈ warm)
  · exact ((time_jet hx m).mono_budget (Budget.subpow_le_poly ..)).comp_left (h.cash_jet m)
  exact .congr .zero ((dark m).mono fun q => q.mono fun _ m => W.blank m)

lemma power : Coeff coarse 1 (fun y => W.lamp.power y.1) := by
  refine GeoCube.coeff_iff_patch.mpr ⟨.of_forall (fun p =>
    congrArg W.cash (fold_periodic p.1)), fun s x hx => ?_⟩
  exact (h.cash_local (pan s x) (by aprice [hx])).congr
    (Timing.room.mono fun r => (pan_sync r W s x).mono fun _ e => e.1)

lemma music_local (s : Hy Patch) {ζ : Hy (V 4)} (hx : Roomy x) (hz : Nice ζ) :
    AllJetAt coarse 1 (over s W.music) (x,ζ) := by
  by_cases m : Ev ((s.pt x).1 ∈ warm)
  swap
  · refine .congr .zero ?_
    filter_upwards [dark m] with _ e
    exact ((continuous_fst.continuousAt (x := (x,ζ))).eventually e).mono fun y n =>
      congrFun (mute W _ n) y.2
  let f : Hy (V 4 → ℝ) := fun y => W.cash (s.pt y).1
  have k : AllJetAt coarse 1 f x := h.cash_local s hx
  have u : ‖(x,ζ)‖ ≲ 1 := by hprice [hx.size,hz.size]
  change AllJetAt coarse 1 (fun y => f y.1 * over s W.freq y ^ order) (x,ζ)
  ajprice [k,u,h.freq_jet s x ζ hx hz m]

lemma signal_jet (s : Hy Patch) (x ζ : Hy (V 4)) (hx : Roomy x) (hz : Nice ζ) :
    AllJetAt coarse 1 (over s W.lamp.signal) (x,ζ) :=
  (h.music_local (pan s x) hx hz).congr (Timing.room.mono fun r =>
    ((continuous_fst.continuousAt (x := (x,ζ))).eventually (pan_sync r W s x)).mono
      fun y e => congrFun e.2 y.2)

lemma halo (j : Hy Site) (hj : Ev j.active) : Halo W.lamp j := by
  let s : Hy Patch := pan j.s j.x
  let t : Hy ℝ := fold j.pt.1
  have e : Ev ((s.pt j.x).1 = t) := .of_forall fun {_} => congrArg Prod.fst (pan_pt _ _)
  have l : Ev (t ∈ lit) := hj.right
  have m : Ev ((s.pt j.x).1 ∈ lit) := (e.and l).mono fun u => u.1.symm ▸ u.2
  have u : Ev (1 ≤ W.rate t) := h.rate_one l
  refine ⟨u,h.margin l,?_⟩
  have hx : Roomy j.x := by aprice [hj.left]
  let f : Hy (V 4 → ℝ) := fun y => W.cash (s.pt y).1
  have v : f j.x ≲[faint] W.cash t :=
    .of_abs_le (e.mono fun a => le_of_eq (congrArg (fun z => |W.cash z|) a))
  have mw : Ev ((s.pt j.x).1 ∈ warm) := m.mono (lit_warm ·)
  have k : JetAt faint 1 (W.cash t * W.rate t) f j.x :=
    ((time_jet hx mw) 1).comp_left
      ((h.fine faint m).mono (.of_abs_le (e.mono fun a => by rw [a]))) (.const _)
  unfold toll
  split
  swap
  · refine ⟨f,fun y => over s W.freq y ^ order,?_,v.mono (Budget.subpow_le_poly ..),
      k.mono_budget (Budget.subpow_le_poly ..),fun ζ hz => ?_⟩
    · exact Timing.room.mono fun r => (pan_sync r W j.s j.x).mono fun _ d z => congrFun d.2 z
    ajprice [h.freq_jet s _ ζ hx hz mw]

  rename_i w
  have hw : Ev (ESU.z (s.pt j.x) = 0) := w
  obtain ⟨a,b⟩ := h.factor_size s j.x hx m hw
  have c : 1 + deriv W.fee (s.pt j.x).1 ≲[faint] W.rate t := by
    have d : Ev (deriv W.fee (s.pt j.x).1 = deriv W.fee t) :=
      e.mono fun a => congrArg _ a
    aprice [d,h.fall l]
  let g : Hy (V 4 → ℝ) := fun y => W.factor (s.pt y)
  obtain ⟨p,q⟩ := first (g := g) u order v k a (b.mono c)
  refine ⟨_,fun y => over s F y ^ order,?_,p,q,fun ζ hz => ?_⟩
  · filter_upwards [Timing.room,h.factor,mw,hw] with _ r d m w
    filter_upwards [pan_sync r W j.s j.x,
      s.cd_pt.continuous.continuousAt.eventually (d _ m w)] with y h eq ζ
    rw [over,h.2,music]
    change _ * W.freq (s.pt y) ζ ^ order = _
    rw [eq,mul_pow,← mul_assoc]
    rfl
  ajprice [h.jet s _ ζ hx hz]

end Journey
end

/-! ### The stitch -/

section
omit [Request] [Design]

public lemma pick_side (j : Hy Site) :
    ∃ b : Bool, Ev (j.side = b) ∧ Ev (onSide b j.pt) := by
  by_cases hw : Ev (0 ≤ ESU.z j.pt)
  · exact ⟨true,hw.mono (by simp [Site.side,face]),hw⟩
  have hn := ev_not.mpr hw
  exact ⟨false,hn.mono (by simp [Site.side,face]),hn.mono fun e => lt_of_not_ge e⟩

lemma partial_sub (j : Site) (i : Fin 4) {f g : ESU → Mat 4 4}
    (hf : ContDiffAt ℝ 1 (fun y => f (j.s.pt y)) j.x)
    (hg : ContDiffAt ℝ 1 (fun y => g (j.s.pt y)) j.x) :
    j.partialAt (f-g) i = j.partialAt f i - j.partialAt g i := by
  unfold Site.partialAt
  simp only [Pi.sub_apply, fderiv_fun_sub (hf.differentiableAt one_ne_zero)
    (hg.differentiableAt one_ne_zero), _root_.sub_apply]

end

namespace Journey

variable [Scene] [Stage] [LocalGeoAPI] [StageCost] [Sparse]

lemma split_size (j : Hy Site) (b : Bool) (hx : Roomy j.x) (i : Fin 4) :
    Ev (ContDiffAt ℝ 1 (fun y => splitSolder b (j.s.pt y)) j.x) ∧
    ‖j.partialAt (splitSolder b) i‖ ≲ 1 := by
  have k : AllJetAt .base 1 (fun y => splitSolder b (j.s.pt y) - 1) j.x :=
    (coeff_jet (s := j.s) hx (StageCost.solder b)).mono (by aprice [kit_tiny])
  have add := k.add (.const (show ‖(1 : Mat 4 4)‖ ≲[.base] 1 by aprice []))
  simp only [sub_add_cancel] at add
  exact ⟨cd1 add, by unfold Site.partialAt; hprice [add.fderiv.val]⟩

omit [Sparse] in
lemma split_sew (j : Hy Site) (hw : Ev j.wall) :
    Ev (splitSolder false j.pt = splitSolder true j.pt ∧
    ∀ i, j.partialAt (splitSolder false) i = j.partialAt (splitSolder true) i) := by
  filter_upwards [hw,StageCost.solder_match,split_cm true,split_cm false] with _ w m a b
  refine ⟨(m [] (by simp) _ w).symm,fun i => ?_⟩
  rw [Site.partialAt,Site.partialAt,j.s.fderiv_pt b.cmAt,j.s.fderiv_pt a.cmAt]
  exact Finset.sum_congr rfl fun k _ => congrArg _ (m [k] (by simp) _ w).symm

variable [Pace] [Span] [Timing] [GoodSpan] {a : Hy Legs} {F : Hy Weight} {W : Hy Watch}
variable (h : Journey a F W)
include h

open scoped RM.BudgetPrice Years.TimePrice

lemma wall_gap (j : Hy Site) (hj : Ev j.active) (hw : Ev j.wall) (b : Bool) :
    ‖gap a b j.pt‖ ≲[faint] N ^ (-kap) ∧ ∀ i : Fin 4,
    ‖j.partialAt (a b) i - j.partialAt (splitSolder b) i‖ ≲[faint]
      W.lamp.rate j.pt.1 * N ^ (-kap) := by
  have u := h.fall hj.right
  have e : Ev (‖gap a b j.pt‖ ≤ N ^ (-2*kap) ∧
      ∀ i, ‖Ederiv i (gap a b) j.pt‖ ≤ N ^ (-2*kap) * deriv W.fee (foldTime j.pt.1)) := by
    filter_upwards [h.seam,hw,hj,(h.low b).per,(StageCost.solder b).per] with _ s w j' p p'
    have g : Per (gap a b) := by
      intro x
      unfold gap
      simp only [Pi.sub_apply,p x,sub_left_inj.mp (p' x)]
    obtain ⟨l,d⟩ := s (port j.pt) j'.2 w b
    rw [port_val g] at l
    exact ⟨l,fun i => by rw [← port_deriv g]; exact d i⟩

  refine ⟨by price [e.left],fun i => ?_⟩
  have hx : Roomy j.x := by aprice [hj.left]
  have g : JetAt faint 1 (W.rate (foldTime j.pt.1) * N ^ (-kap))
      (fun y => gap a b (j.s.pt y)) j.x := by
    apply one_patch hx
    · filter_upwards [(h.low b).smooth,split_cm b] with _ a s
      exact (a.cmAt.of_le (by simp)).sub s.cmAt
    · change ‖gap a b j.pt‖ ≲[_] _
      price [u,e.left]
    · intro k
      change ‖Ederiv k (gap a b) j.pt‖ ≲[_] _
      have z : Ev (‖Ederiv k (gap a b) j.pt‖ ≤
          N ^ (-2*kap) * deriv W.fee (foldTime j.pt.1)) := e.mono (·.2 k)
      price [u,z]
  have d : Ev (j.partialAt (gap a b) i = j.partialAt (a b) i - j.partialAt (splitSolder b) i) := by
    filter_upwards [(h.low b).smooth,(split_size j b hx i).1] with _ a s
    exact partial_sub _ _ ((j.s.cmAt_pt (by simp)).mp (a.cmAt.of_le (by simp))) s
  simp only [Site.partialAt] at d ⊢
  change _ ≲[_] W.rate (foldTime j.pt.1) * _
  hprice [sz d,(cost_one g).2]

lemma piece (j : Hy Site) (hj : Ev j.active) (R : Hy ℝ) (hr : Ev (R = W.lamp.rate j.pt.1)) :
    ‖a j.side j.pt‖ ≲[toll j] 1 ∧
    ∀ i : Fin 4, ‖j.partialAt (a j.side) i‖ ≲[toll j] R := by
  obtain ⟨b,e,m⟩ := pick_side j
  have v : Ev (a j.side j.pt = a b j.pt) := e.mono fun u => by rw [u]
  refine ⟨by aprice [sz v,bounded_near (h.small b j.pt (m.mono on_side))],fun i => ?_⟩
  have hx : Roomy j.x := by aprice [hj.left]
  have d : Ev (j.partialAt (a j.side) i = j.partialAt (a b) i) := e.mono fun u => by rw [u]
  have one : Ev (1 ≤ W.lamp.rate j.pt.1) := h.rate_one hj.right
  unfold toll
  split
  · rename_i w
    hprice [sz d,(h.wall_gap j hj w b).2 i,(split_size j b hx i).2,one,hr]
  · have k : ‖j.partialAt (a b) i‖ ≲[coarse] 1 := by
      unfold Site.partialAt
      hprice [((h.toDeck.jet b j.s hx).fderiv (k := 1)).val]
    aprice [sz d,k,one,hr]

lemma stitch (P : Hy Pen) (j : Hy Site) (hj : Ev j.active)
    (hr : Ev (P.rate j = W.lamp.rate j.pt.1)) : Stitch P j a where
  val := (h.piece j hj _ hr).1
  deriv := (h.piece j hj _ hr).2
  jump w := by
    have e : Ev (a false j.pt - a true j.pt = gap a false j.pt - gap a true j.pt) :=
      (split_sew j w).mono fun u => by simp [gap,u.1]
    hprice [sz e,(h.wall_gap j hj w false).1,(h.wall_gap j hj w true).1]
  jump_deriv w i := by
    have e : Ev (j.partialAt (a false) i - j.partialAt (a true) i =
      (j.partialAt (a false) i - j.partialAt (splitSolder false) i) -
      (j.partialAt (a true) i - j.partialAt (splitSolder true) i)) :=
        (split_sew j w).mono fun u => by simp [u.2]
    hprice [sz e,(h.wall_gap j hj w false).2 i,(h.wall_gap j hj w true).2 i,hr]

end Journey

/-! ### Gain on the roots -/

section
variable {s : Patch} {x ζ : V 4} {g : ESU → Mat 4 4}

omit [Request] [Design] in
lemma wake_time (h : Clean g (s.pt x) ζ) :
    HasTan (x,ζ) (wake g s x ζ) (fun z => (s.pt z.1).1) 1 := by
  have m : (wake g s x ζ).1 0 = 8⁻¹ := by
    simp [wake,dx,mulVec,dotProduct,Fin.sum_univ_succ,Patch.freq,Patch.block,h.time,vecT]
  have u := (HasTan.const (x,ζ) (wake g s x ζ) s.t).add
    ((HasTan.const _ _ (8:ℝ)).mul ((HasTan.id _ _).fst.eval 0))
  rw [m,zero_mul,zero_add,zero_add,mul_inv_cancel₀ (by norm_num)] at u
  exact u

lemma song [LocalGeoAPI] [Moment] [Tempo] [Horizon] {W : Watch}
    (r : Room) (m : (s.pt x).1 ∈ warm)
    (h : Clean g (s.pt x) ζ)
    (cg : ContDiffAt ℝ 1 (over s W.lamp.signal) (x,ζ))
    (cf : ContDiffAt ℝ 1 (over s W.freq) (x,ζ))
    (d : ContDiffAt ℝ 1 W.cash (s.pt x).1) :
    ride g W.lamp.signal (s.pt x) ζ =
      deriv W.cash (s.pt x).1 * W.freq (s.pt x) ζ ^ order +
        W.cash (s.pt x).1 * (order * W.freq (s.pt x) ζ ^ (order-1) * ride g W.freq (s.pt x) ζ) := by
  have sync := pan_sync r W s x
  rw [pan_id r m] at sync
  have e : over s W.lamp.signal =ᶠ[𝓝 (x,ζ)] over s W.music :=
    ((continuous_fst.continuousAt (x := (x,ζ))).eventually sync).mono fun _ q => congrFun q.2 _
  rw [← (h.transport cg).eq,e.fderiv_eq]
  have t : HasTan (s.pt x).1 1 W.cash (deriv W.cash (s.pt x).1) :=
    ⟨d.differentiableAt one_ne_zero,rfl⟩
  exact (((wake_time h).comp t).mul ((h.transport cf).pow order)).eq

end

omit [Request] [Design] in
lemma drift_save (n : ℕ) (hn : 0 < n) (i a f u d v : ℝ)
    (hi : n * i ≤ 1/4) (ha : 0 ≤ a) (hf : 0 < f) (hu : 0 ≤ u)
    (hd : u/2*a ≤ -d) (hv : v ≤ i*u*f) :
    (-d)/2 * f^n ≤ -(d*f^n + a*(n*f^(n-1)*v)) := by
  have e : (n:ℝ)*f^(n-1)*v ≤ 1/4 * u * f^n := calc
    _ ≤ (n:ℝ)*f^(n-1)*(i*u*f) := mul_le_mul_of_nonneg_left hv (by positivity)
    _ = n*i*u*(f^(n-1)*f) := by ring
    _ ≤ _ := by
      rw [← pow_succ,Nat.sub_add_cancel hn]
      gcongr
  linarith only [mul_le_mul_of_nonneg_left e ha,
    mul_le_mul_of_nonneg_right hd (show 0 ≤ f^n from by positivity)]

namespace Journey

variable [Scene] [Pace] [Span] [Sparse] [Timing] [GoodSpan]

open scoped Years.TimePrice RM.BudgetPrice

variable [Stage] {a : Hy Legs} {F : Hy Weight} {W : Hy Watch}
variable (h : Journey a F W)
include h

lemma spare {t f : Hy ℝ} (ht : Ev (t ∈ lit))
    (lo : 1 ≲[faint] f) (pos : Ev (0 < f)) :
    Ev ((W.cash t * W.rate t) * N ^ (-kap / 1000) ≤
      (-deriv W.cash t)/2 * f^order) := by
  have u := h.fall ht
  have m : W.cash t * W.rate t ≲[faint] -deriv W.cash t := by
    aprice [u,sigma_rate]
  have e : Ev (0 ≤ -deriv W.cash t) := by aprice [u,sigma_rate.1]
  price [m,e,pos,lo]

variable [LocalGeoAPI] [DispersionAPI]

lemma gain (b : Bool) {p : Hy ESU} {ζ : Hy (V 4)} (ht : Ev (p.1 ∈ lit))
    (hs : Ev (onSide b p)) (hz : Ev (Key (cloth a b p) ζ)) :
    Ev (W.cash p.1 * W.rate p.1 * N ^ (-kap / 1000) ≤ -ride (cloth a b) W.lamp.signal p ζ) := by
  obtain ⟨s,x,hx,rfl⟩ := cover @p
  have m : Ev ((s.pt x).1 ∈ warm) := ht.mono (lit_warm ·)
  have shore := h.toDeck.shore b (hs.mono on_side) hz
  obtain ⟨lo,t⟩ := h.trip b _ _ ht hs hz
  have c := cd1 (h.signal_jet s _ _ hx shore.nice)
  have d := cd1 (h.freq_jet s _ _ hx shore.nice m)
  have i : order*iota ≤ 1/4 := by unfold order; price []
  filter_upwards [Timing.room,m,h.toDeck.clean b shore,c,d,cd1 (h.cash_jet m),
    h.spare ht lo t.left,t,h.fall ht,sigma_rate.1] with _ r m k c d g cost t u v
  rw [song r m k c d g]
  exact cost.trans (drift_save order (Nat.zero_lt_succ _) _ _ _ _ _ _
    i u.2.1 t.1 (add_nonneg v.le u.1) u.2.2.1 t.2)

lemma root : Ev (∀ b p ζ, onSide b p → foldTime p.1 ∈ lit → Key (cloth a b p) ζ →
    W.lamp.margin p.1 * N ^ (-kap / 1000) ≤ -ride (cloth a b) W.lamp.signal p ζ) := by
  refine eventually_all.mpr fun b => ev_forall.mpr fun p => ev_forall.mpr fun ζ =>
    ev_imp.mpr fun hs => ev_imp.mpr fun ht => ev_imp.mpr fun hz => ?_
  have e : Ev (Per (cloth a b)) := (h.low b).per.mono fun u q => by
    unfold cloth; rw [u q]
  have k : Ev (Key (cloth a b (port p)) ζ) := (e.and hz).mono fun u => by
    rw [port_val u.1 p]; exact u.2
  filter_upwards [h.gain b (p := port p) ht hs k,e] with _ g e
  rw [← port_ride e (per_signal W)]
  exact g

public theorem light [StageCost] : ∃ L : Hy Lamp, Bright a L :=
  ⟨_,h.toDeck,h.sound,h.power,h.target,h.signal_jet,h.halo,h.stitch,h.root⟩

end Journey

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Hour
