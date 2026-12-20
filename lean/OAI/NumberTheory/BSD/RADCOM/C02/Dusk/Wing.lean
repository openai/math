module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Realize
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Launch
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Extend

/-! # Flying a coil program -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

open OAI.NumberTheory.RankCircuits Chip Bose Filter Topology
open scoped Classical RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Polynomial

namespace Wing
variable {B A : Type} {S : Scene}


lemma congr_dev {X : Type} {l l' : Layout B X} {w w' : X → ℝ} {h h'} {f : X → A}
    (el : l = l') (ew : ∀ x, w x = w' x) :
    Device.mk X l w h f = Device.mk X l' w' h' f := by
  subst l'
  obtain rfl := funext ew
  rfl

lemma fly_pure (g : ℝ → B) (d : ℝ) (a : A) :
    fly (Device.pure a) g d = Device.pure a :=
  congr_dev (Layout.ext (fun _ x y => by
    rw [Subsingleton.elim x y]
    simp))
    (fun _ => mul_zero _)

lemma pure_supp (a : A) :
    (Device.pure (S:=ℝ) a).loc.supp = ∅ := by
  ext s; simp [Layout.supp]


variable [CommRing A]

/-- Add a mask row (one port redundant). -/
abbrev addMask (hi lo : Pair B) (c : ℝ) (x : A) (D : Device B A[X]) : Device B A :=
  (((Device.tap lo.site lo.score (C x + X)).prod D).row hi).bonus c

lemma fly_addMask (g : ℝ → B) (d : ℝ)
    (hi lo : Pair ℝ) (c : ℝ) (x : A) (D : Device ℝ A[X]) :
    fly (addMask hi lo c x D) g d =
      addMask ⟨g hi.site, d * hi.score⟩ ⟨g lo.site, d * lo.score⟩
        (d * c) x (fly D g d) := by
  refine congr_dev (by rw [Layout.map_prod,Layout.map_prod,Layout.map_atom,Layout.map_atom]; rfl) ?_
  rintro ⟨⟨n,z⟩,m⟩
  dsimp [fly]
  ring

open Spectrum Momentum


variable {p : Nat.Primes}
variable [Algebra (Cp p) A]

lemma mint_mask (i : State S p) (u : Duo S.Site) (c : ℝ) (x : A)
    (D : Device S.Site A[X]) :
    Aero.mint i.market (addMask (i.warm u.hi) (i.warm u.lo) c x D) =
      i.close u.shape (i.expose u.shape x + Aero.mint i.market D) +
        Aero.coin (i.pulse u.lo u.hi + c) := by
  rw [State.close, State.expose_duo,State.rent_pulse, add_assoc, ← map_add,
    neg_add_cancel_left, add_assoc, add_comm (i.port u.hi X)]

  change _ = i.row u.hi _ + _
  rw [State.row_port,State.port,Aero.port,← Aero.mint_prod,State.row_mint,
    addMask,Aero.mint_bonus]

variable {F : Frame S} {s a b d : ℝ} {v : F.M}

def rebate (s a b T : ℝ) := -(2*s * Real.log T + 2*s * Real.log (2*s/(b+a)))

lemma rebate_lim (t : Apex F) (x : F.M)
    (hv : ‖v‖ = 1) (hd : 0 ≤ d) (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (hw : t.w = (d*s) • v) (A' : t.a = d*a) (B' : t.b = d*b) :
    Tendsto (fun i => i.pulse (t.duo x).lo (t.duo x).hi + d * rebate s a b i.t)
      (dawn S p) (𝓝 0) := by
  rcases hd.eq_or_lt with rfl|hd
  · have eq : (t.duo x).lo = (t.duo x).hi := by simp [Apex.duo,hw,A',B']
    simpa only [eq,State.pulse_self,zero_mul,add_zero] using tendsto_const_nhds
  let u := t.duo x
  have step : Scene.Step u.lo.site u.hi.site (d * (2*s)) := by
    have eq : dist (x+t.w) (x-t.w) = d * (2*s) := by
      rw [dist_eq_norm, show _ - _ = (2:ℝ) • t.w by rw [two_smul]; abel, hw,
        norm_smul,norm_smul,hv, Real.norm_of_nonneg (mul_nonneg hd.le hs.le)]
      norm_num; ring
    rw [←eq]; exact Scene.Step.apt ..

  have gap : u.hi.score - u.lo.score = d * (b+a) := by simp [u,Apex.duo,A',B',mul_add]
  have lim := pulse_limit p u.lo u.hi step (by positivity)
    (by rw [← sub_pos,gap]; positivity)
  rw [gap,mul_div_mul_left _ _ hd.ne'] at lim
  refine (tendsto_sub_nhds_zero_iff.mpr lim).congr (fun i => ?_)
  unfold rebate u; ring


variable (p)

lemma compile (k : ℕ) (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (g : ℕ → A) :
    ∃ D : ℕ → Device ℝ A, (∀ T, Countable (D T).X) ∧
      (∀ T, (D T).loc.supp ⊆ {0,s,-s}) ∧
      ∀ {S : Scene} (F : Frame S) (x v : F.M), ‖v‖ = 1 → ∀ d, 0 ≤ d →
      ∀ t : Apex F, t.w = (d*s) • v → t.a = d*a → t.b = d*b →
        pack (fun i => Aero.mint i.market
          (fly (D i.t) (fun r => F.site (x + (d*r) • v)) d)) =
            Apex.run p x k t g := by
  induction k generalizing A a b with
  | zero =>
    refine ⟨fun _ => Device.pure 1, fun _ => inferInstanceAs (Countable Unit),
      fun _ => by rw [pure_supp]; exact Set.empty_subset _, ?_⟩
    intros
    simp [Apex.run, fly_pure]
  | succ k ih =>
    obtain ⟨D,cnt,supp,eq⟩ := ih (mul_pos (W.q_pos p) ha) (mul_pos (W.q_pos p) hb)
      (Apex.after p g)

    refine ⟨fun T => addMask ⟨-s,b/T⟩ ⟨s,-a/T⟩ (rebate s a b T) (g 0) (D T),
      fun T => inferInstanceAs (Countable ((ℕ × (D T).X) × ℕ)),
      fun T => ?_, ?_⟩
    · exact (Layout.supp_prod ..).trans (Set.union_subset
        ((Layout.supp_prod ..).trans (Set.union_subset
          ((Layout.supp_atom s _).trans (by simp)) (supp T)))
        ((Layout.supp_atom (-s) _).trans (by simp)))

    intro S F x v hv d hd t w e f
    have h := pack_coin_lim (p:=p) (A:=A) (rebate_lim t x hv hd hs ha hb w e f)
    rw [map_zero] at h
    conv => rhs; rw [← add_zero (Apex.run ..),← h]
    rw [Apex.run,← eq F x v hv d hd (t.raise p) w
      (by simp [Apex.raise,e]; ring) (by simp [Apex.raise,f]; ring),
      expose_pack, ← pack_add,close_pack,← pack_add]

    refine pack_congr (.of_forall fun i => ?_)
    change _ = i.close (t.duo x).shape (i.expose (t.duo x).shape _ + _) + _
    rw [fly_addMask, ← mint_mask]
    congr 2
    · change Pair.mk _ _ = ⟨F.site (x-t.w), t.b/i.t⟩
      simp [w,f,sub_eq_add_neg,mul_div_assoc]
    · change Pair.mk _ _ = ⟨F.site (x+t.w), -t.a/i.t⟩
      simp [w,e,←mul_neg,mul_div_assoc]


lemma index (k : ℕ) (C : ℝ) :
    ∃ j : ℤ, ∀ i : ℕ, i < k → scale p (j+i) * C ≤ Real.log p.val := by
  suffices ∀ᶠ n : ℕ in atTop, ∀ i : Fin k, scale p (-n+i.val) * C ≤ Real.log p.val by
    obtain ⟨n,h⟩ := this.exists
    exact ⟨-n,fun i hi => h ⟨i,hi⟩⟩
  rw [eventually_all]
  intro i
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (W.q_pos p).le)
    (inv_lt_one_of_one_lt₀ (W.q_gt p))).mul_const (scale p i.val)).mul_const C
  simp only [zero_mul] at lim
  filter_upwards [lim.eventually (ge_mem_nhds (Real.log_pos (W.q_gt p)))] with n h
  rw [scale_add, scale_neg]
  simpa [scale] using h

end Wing


open Spectrum Momentum

theorem realize_provider [CellAPI] : RealizeAPI := by
  constructor
  intro p α _ _ f k a b s ha hb hs R
  obtain ⟨j,hj⟩ := Wing.index p k (R * (s * (b-a)/2))
  have gj := scale_pos p j
  obtain ⟨D,cnt,supp,eq⟩ := Wing.compile p k hs
    (mul_pos gj (mul_pos hs ha)) (mul_pos gj (mul_pos hs (ha.trans hb))) (Apex.seed f j)
  refine ⟨D,cnt,supp,?_⟩
  intro S F x v hv d h
  obtain ⟨hd,hd'⟩ := h

  have ds := mul_nonneg hd hs.le
  let t : Apex F := ⟨(d*s) • v, d*s*a,d*s*b,by
    rcases hd.eq_or_lt with rfl|hd
    · left; simp
    · right
      exact ⟨smul_ne_zero (mul_pos hd hs).ne' (norm_ne_zero_iff.mp (by rw [hv]; simp)),
        by positivity,mul_le_mul_of_nonneg_left hb.le ds⟩⟩
  have prof : (fun q => d * tent a b s ⟪v,q⟫) = t.profile := by
    funext q
    unfold Apex.profile Apex.rawLine tent
    simp only [t,real_inner_smul_left]
    rw [← mul_assoc, posPart_def, mul_max_of_nonneg _ _ ds, mul_zero,
      mul_min_of_nonneg _ _ ds,posPart_def]
    ring_nf
  rw [flown,eq F x v hv d hd (t.rescore _ gj) rfl
    (by dsimp [Apex.rescore,t]; ring) (by dsimp [Apex.rescore,t]; ring),prof]
  refine t.run_seed j (fun i hi => le_trans ?_ (hj i hi))
  gcongr
  · exact (scale_pos ..).le
  rw [show (t.b-t.a)/2 = d*(s*(b-a)/2) by dsimp [t]; ring]
  exact mul_le_mul_of_nonneg_right hd' (by have := sub_pos.mpr hb; positivity)
