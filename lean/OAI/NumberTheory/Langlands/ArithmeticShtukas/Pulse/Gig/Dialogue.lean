module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveMinimize.MinAPI
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Spot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Tariff
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Vocals

/-!
# Interpolation reduction to chamber estimate
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections Meters LatticeModifications Period
open Real _root_.MeasureTheory Filter _root_.Topology

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {E : GField}

open Arith ProbabilityTheory Dub
open scoped Arena

namespace Gig
variable {B : Base} [HaveSun] [Full B.R] {N : Sky finiteKit B.R}
variable {H : House B N E} (u : Gig H.D ι κ) (G : GLift N)

def panel (u : Gig H.D ι κ) (X : Finset (Post E)) (g : E.G) : Prop :=
  X.Nonempty ∧ (∀ j ∈ X, u.s.Monitor u.z j.2) ∧
  (g = 1 ∧ X = u.V ∨ g ≠ 1 ∧ ∀ j ∈ X, g = (j.2.val.arFrob ℚ)⁻¹)

omit [HaveSun] [Full B.R] in
lemma audience (g : E.G) : ∃ X, u.panel X g := by
  by_cases e : g = 1
  · exact ⟨u.V,u.many,u.monitors,.inl ⟨e,rfl⟩⟩
  · obtain ⟨p,v,z,m⟩ := u.fed.2 g⁻¹
    refine ⟨{⟨p,v⟩},by simp,by simpa, .inr ⟨e,by simp [z]⟩⟩

def seatsMap (X : Finset (Post E)) (i : X) : FinPlace E := i.val.2.val

def target (x : ℝ) (r : Dice κ) := fog * u.score x r

def headroom :=
  ((Loop.total B (seatsMap u.V)) * (u.t * H.D.radius u.s) / u.scale)^2

variable {u} {X : Finset (Post E)} {g : E.G}

omit [HaveSun] [Full B.R] in
private lemma panel.spare (s : u.panel X g) {a w} (ap : 0 < a)
    (hw : u.headroom ≤ w)
    (high : w * u.scale ≤ Loop.total B (seatsMap X) * a) :
    Loop.total B (seatsMap X) * ((u.talk g * H.D.radius u.s)^2 / a) ≤ u.scale := by
  have up := u.scale_pos
  rcases s.2.2 with ⟨_,rfl⟩|⟨ne,_⟩
  · rename_i h
    have tp : 0 < Loop.total B (seatsMap u.V) := by
      have := u.many.to_subtype
      exact Finset.sum_pos (fun _ _ => Arith.Place.weight_pos _) Finset.univ_nonempty
    simp only [talk,ite_eq_left h]
    unfold headroom at hw
    rw [div_pow,div_le_iff₀ (pow_pos up 2)] at hw
    rw [← mul_div_assoc, div_le_iff₀ ap]
    apply le_of_mul_le_mul_left _ tp
    linarith only [hw,mul_le_mul_of_nonneg_right high up.le]
  · simpa [talk,ne] using up.le

variable [H.D.MinorLaw]

omit [HaveSun] [Full B.R] in
private lemma panel.reference (s : u.panel X g) (x : ℝ) (r : Dice κ) :
    Loop.rate g (u.target x r) ≤ fog * regret (H.D.minor X)
      (fun i : X => u.listener r (u.root + x) i g) := by
  rcases s.2.2 with ⟨rfl,rfl⟩|⟨ne,_⟩
  · simp only [Loop.rate,target,listener,talk,u.score_abs,↓reduceIte]
    exact le_refl _
  · simp only [Loop.rate,ite_eq_right ne]
    exact mul_nonneg fog_pos.le (regret_nonneg _)

variable {G} [G.Good] [H.D.Good] [B.Regular] [Panel]
  [HaveMinimize] [LMS.JTheory.{0}] [BT.AptAPI.{0}]

lemma reply (amb : Ambient B.R)
    {D : Deck B E} (large : u.headroom ≤ D.w) (spot : u.Spot G D) :
    (u.audio G).Reply D u.target := by
  have joint : Continuous (Function.uncurry u.target) :=
    continuous_const.mul u.continuous_score
  constructor
  · exact continuousOn_univ.mp (continuousOn_integral_of_compact_support
      isCompact_univ joint.continuousOn (by simp))
  · exact fun _ _ => mul_nonneg fog_pos.le (H.D.score_nn ..)
  · suffices s : ∀ f : ℝ → Dice κ → ℝ, Continuous (Function.uncurry f) →
        ∀ x, Integrable (f x) from s _ joint
    intro f h x
    exact (show Continuous (f x) from h.comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨log 2,log_pos (by norm_num),?_⟩
  intro g x b len m f fs mass
  obtain ⟨X,s⟩ := u.audience g
  let v := seatsMap X
  let w (i : X) := pl B (v i)
  have := s.1.to_subtype
  have cop : Pairwise fun i j => (w i).Coprime (w j) := by
    have sur (j : Post E) : post j.2.val = j := by
      obtain ⟨p,u,h⟩ := j; subst p; rfl
    refine fun i j ne => Base.Regular.coprime _ fun e => ne (Subtype.ext ?_)
    rw [← sur i.val, ← sur j.val]
    exact congrArg post (Place.finite.inj e)
  have lab (i : X) : g = 1 ∨ g = ((v i).arFrob ℚ)⁻¹ :=
    s.2.2.imp And.left (fun k => k.2 i i.property)
  choose seq far k using fun i : X =>
    spot i (s.2.1 _ i.property) g (lab i) b (u.root+x) f
      (len.trans_le (log_two_le_logPrime _)) m fs mass
  refine ⟨X,inferInstance,v,seq,Finset.sum_pos (fun i _ => (w i).weight_pos)
    Finset.univ_nonempty,cop,far, ?_⟩
  intro r a ap high U ur p rem ε ep
  obtain ⟨T,tp,h⟩ := ((eventually_gt_atTop (u.talk g)).and
    (eventually_all.mpr fun i => k i r a ap U ur (p i) (rem i) ε ep)).exists
  choose z q hz ref cut lo hi test using h
  refine ⟨q,lo,hi,?_,test⟩
  have dn : 0 ≤ u.talk g := by unfold talk; split; exact u.time.le; exact le_rfl
  have pos := dn.trans_lt tp
  let y := fun i : X => u.listener r (u.root+x) i g
  have cost (i) : dist (y i) 0 = u.talk g * H.D.radius u.s := by
    rw [← H.D.radius_pitch u.s u.J u.a r x]
    -- absolute frequency to x
    dsimp only [y,listener,band]; rw [add_sub_cancel_left]
    exact H.D.voice_size i.val ((s.2.1 _ i.property).pitch ..) dn
  refine (tariff G cop y (HaveMinimize.strong amb w cop).toGood z
    (div_nonneg dn pos.le) ((div_le_one pos).mpr tp.le) ap hz ref q cut cost).trans ?_
  apply sub_le_sub _ (s.reference x r)
  rw [mul_add, ← mul_div_assoc]
  exact add_le_add le_rfl (s.spare ap large high)

lemma harmony [GLift.CueAPI]
    (loops : LoopAPI B E) (store : StoreAPI B E)
    (amb : Ambient B.R) (sound : H.D.Acoustic)
    (G : GLift N) [G.Good]
    (ready : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (u : Gig H.D ι κ),
      ∀ n : ℕ, 1024 ≤ n → ∃ D : Deck B E, D.Sound ∧ D.w = n ∧ u.Spot G D) :
    H.D.HarmonyAPI := by
  obtain ⟨K,kp,run⟩ := loops
  refine ⟨max 1 (K / fog),le_max_left ..,?_⟩
  intro ι κ _ _ _ A s J a C oct pos z fed b d before size V many monitors t tp
  let u : Gig H.D ι κ := ⟨s,J,a,C,oct,pos,A,z,fed,b,d,before,size,V,many,monitors,t,tp⟩
  change ∫ x : unitInterval, ∫ r, u.score x r ≤ _ * u.scale
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) u.scale_pos.le)
  obtain ⟨n,h⟩ := exists_nat_gt (max 1024 u.headroom)
  obtain ⟨low,high⟩ := max_le_iff.mp h.le
  obtain ⟨D,ok,w,spot⟩ := ready u n (by exact_mod_cast low)
  rw [← w] at low high
  obtain ⟨U,k⟩ := store ok low n w (u.dynamic G sound)
  rw [div_mul_eq_mul_div, le_div_iff₀' fog_pos]
  simp only [← integral_const_mul]
  exact run ok low (reply amb high spot) k

end Gig

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
