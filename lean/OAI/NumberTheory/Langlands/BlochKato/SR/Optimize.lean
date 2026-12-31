module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Champ
public import OAI.NumberTheory.Langlands.BlochKato.SR.Ports.Pressure.Steep
import OAI.NumberTheory.Langlands.BlochKato.SR.Ports.Race
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Existence of optimizing sequences (SR §§51–52)

Any Book (with complete layers) gives an optimizing sequence,
assuming witness theorem. See Champ for criterion.

The result applies even if we prescribe extra provenance for
the input (see `Published`). It is explicit about where our
optimizing shots come from: shot settings applied to a campaign;
and the final pressure uses a smooth ramp modification of the
campaign pressure.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Spectrum ι}
variable (A : Device R → Prop) (K : ℝ)

@[expose] public section

/-- Stage and response choices. -/
structure Reply {G : Ground} (p : Ports ι G) where
  w : p.D.X → R.M.Space
  L : Layer R p.D
  uses : L.Uses A
  lit : p.Lit L K
  responds : L.Responds w

/-- Available campaign. -/
structure CampaignKit where
  k : ℕ
  δ : ℝ
  π : ℝ
  g : Game ι
  camp : g.Campaign A k δ K π
  P : g.p.Pressure K π
  left : Reply A K g.p
  right : Reply A K g.q

variable {A K}

/-- Like Book, also accommodating additional constraints on
which games and responses to use. -/
def Published (ρ : ℝ) (On : CampaignKit A K → Prop) : Prop :=
  ∃ᶠ k : ℕ in atTop,
    ∀ ε, 0 < ε → ∃ a, On a ∧ a.k = k ∧
      0 < a.δ ∧ a.δ ≤ ε ∧ a.π = ρ - 1/(k:ℝ)

variable {D : ℝ}

/-- One concrete optimizer setup. -/
structure Finalist (A : Device R → Prop) (hK : 0 < K) (hD : 0 ≤ D) where
  a : CampaignKit A K
  B : ℕ
  wide : 3 < B
  /-- Translation ramp end. -/
  n : ℝ
  u : ℝ
  L : ℝ
  x : a.g.G.X
  warm : 0 < L
  interior : 1 ≤ u
  ε : ℝ
  nn : 0 ≤ ε
  opt : (a.P.steep hK.le hD n).Maxes ε B u L x

variable {hK : 0 < K} {hD : 0 ≤ D}

def Finalist.champ (y : Finalist A hK hD) : Champ R K (K+D) where
  z := {
    toGame := y.a.g
    x := y.x
    B := y.B
    L := y.L
    t := Real.exp (-y.u)
    hB := by exact_mod_cast y.wide.le
    ht := Real.exp_pos _
    w := y.a.left.w
    w' := y.a.right.w
    bright := ⟨_, y.a.left.lit, y.a.left.responds⟩
    bright' := ⟨_, y.a.right.lit, y.a.right.responds⟩
  }
  proj := y.a.camp.challenge.projection
  π := y.a.π
  P := y.a.P.steep hK.le hD y.n
  ε := y.ε
  nn := y.nn
  u := y.u
  interior := y.interior
  warm := y.warm
  time := rfl
  opt := y.opt
  marginal := y.a.P.raw D y.n y.x (y.L+1) - y.a.P.raw D y.n y.x y.L
  slope := y.a.P.steep_deriv hK.le hD y.n y.x y.warm

/-- A winning sequence from published campaigns. -/
structure Finals (ρ i : ℝ) (On : CampaignKit A K → Prop)
    (y : ℕ → Finalist A hK hD) : Prop where
  win : Winning ρ i (fun j => (y j).champ)
  width : StrictMono (fun j => (y j).B)
  provenance (j) : On (y j).a
  rate (j) : (y j).a.π = ρ - 1/((y j).a.k : ℝ)
  level : Tendsto (fun j => (y j).a.k) atTop atTop
  pos (j) : 0 < (y j).a.δ
  small : Tendsto (fun j => (y j).a.δ) atTop (𝓝 0)
  ramp : Tendsto (fun j => (y j).n) atTop atTop
  heat : Tendsto (fun j => (y j).L) atTop atTop
  low : Tendsto (fun j => (y j).champ.relative) atTop (𝓝 0)

end

variable {A K} {D : ℝ} {ρ : ℝ}

public lemma Ports.Prepared.reply {G : Ground} {p : Ports ι G} {k δ : ℝ}
    (h : p.Prepared A k δ K) (cl : CompleteLayers A) : Nonempty (Reply A K p) := by
  obtain ⟨L,uses,lit⟩ := h.transfer
  obtain ⟨w,r⟩ := cl _ _ uses
  exact ⟨⟨w,L,uses,lit,r⟩⟩

public theorem Book.published (book : Book A ρ) (cl : CompleteLayers A) :
    ∃ K, 0 < K ∧ Published ρ (fun _ : CampaignKit A K => True) := by
  obtain ⟨K,hK,h⟩ := book
  refine ⟨K, hK, h.mono ?_⟩
  intro k hk ε he
  obtain ⟨δ,g,hd,hs,c⟩ := hk ε he
  obtain ⟨P⟩ := c.challenge.pressure
  obtain ⟨l⟩ := c.left.reply cl
  obtain ⟨r⟩ := c.right.reply cl
  exact ⟨⟨_,_,_,_,c,P,l,r⟩, trivial, rfl, hd, hs, rfl⟩

lemma slope_bound {C : ℝ} (x : Champ R K C) : |x.marginal| ≤ C := by
  refine le_of_tendsto x.slope.tendsto_slope_zero_right.abs ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  change 0 < d at hd
  rw [smul_eq_mul, ← div_eq_inv_mul, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  simpa only [dist_self, add_sub_cancel_left, abs_of_pos hd, zero_add] using
    x.P.lip x.z.x x.z.x x.warm.le (add_nonneg x.warm.le hd.le)

lemma relative_nn {C : ℝ} (x : Champ R K C) : 0 ≤ x.relative :=
  div_nonneg (add_nonneg (add_nonneg (abs_nonneg _) x.warm.le) dist_nonneg)
    (zero_le_one.trans x.interior)

variable [Nonempty ι]
variable {On : CampaignKit A K → Prop}

def Ready (ρ : ℝ) (On : CampaignKit A K → Prop) {hK : 0 < K} {hD : 0 ≤ D}
    (j : ℕ) (ε : ℝ) (y : Finalist A hK hD) : Prop :=
  On y.a ∧ y.a.π = ρ - 1/(y.a.k : ℝ) ∧ 0 < y.a.δ ∧ y.a.δ ≤ ε ∧
    j ≤ y.a.k ∧ j ≤ y.n ∧ j ≤ y.L ∧
    y.champ.relative ≤ ε ∧ y.champ.z.τ ≤ ε ∧
    y.champ.ε = ε ∧ y.B = j+4

lemma finite (pub : Published ρ On) (hK : 0 < K)
    (fw : FindsWitness R) (cl : CompleteLayers A) :
    ∃ (D : ℝ) (hD : 0 ≤ D),
      ∀ (j : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∃ y : Finalist A hK hD, Ready ρ On j ε y := by
  obtain ⟨C,hC,wit⟩ := fw A cl K hK
  obtain ⟨D,hD,fit⟩ := Ports.race (ι := ι) hK.le hC
  refine ⟨D,hD,?_⟩
  intro j ε he he'
  obtain ⟨k,hp,hw,hf,hk⟩ := (show ∃ᶠ k : ℕ in atTop, _ from pub).and_eventually
    (wit.and ((fit ε he he').and (eventually_ge_atTop j))) |>.exists
  obtain ⟨d,hd,w⟩ := hw
  obtain ⟨a,on_a,hk',pos,delta,rate⟩ := hp (min d ε) (lt_min hd he)
  subst k
  let B := j + 4
  have hb : 3 < B := by unfold B; omega
  have hb' : 1 ≤ (B : ℝ) := by exact_mod_cast show 1 ≤ B by omega
  have decay : Tendsto (fun n => Real.exp (-n) * thetaMass B) atTop (𝓝 0) := by
    simpa only [zero_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (thetaMass B)
  obtain ⟨n,f,hn,ht⟩ :=
    (hf a.g.p _ a.P (w _ pos (le_min_iff.mp delta).1 _ _ a.camp) _ hb').and_eventually
      ((eventually_ge_atTop (2*(j:ℝ)+1)).and (decay.eventually (ge_mem_nhds he))) |>.exists
  obtain ⟨u,L,x,hL,hu,hrel,opt⟩ := f
  have v : 1 ≤ u := by linarith
  have vp : 0 < u := zero_lt_one.trans_le v
  refine ⟨⟨a,B,hb,n,u,L,x,by linarith,v,ε,he.le,opt⟩, on_a,rate,pos,(le_min_iff.mp delta).2,hk,
    show (j:ℝ) ≤ n by linarith, show (j:ℝ) ≤ L by linarith,
    (div_le_iff₀ vp).mpr hrel, ?_, rfl,rfl⟩
  exact le_trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hu)) (thetaMass_pos hb').le) ht

/-- Obtain optimizing sequence from campaigns (even with provenance).
Witness input supplied by `findsWitness`. -/
public theorem Published.finals (pub : Published ρ On) (hK : 0 < K)
    (fw : FindsWitness R) (cl : CompleteLayers A) :
    ∃ (D : ℝ) (hD : 0 ≤ D) (i : ℝ) (y : ℕ → Finalist A hK hD),
      Finals ρ i On y := by
  obtain ⟨D,hD,fill⟩ := finite pub hK fw cl
  let e (j : ℕ) := 1 / (j+1 : ℝ)
  have all (j : ℕ) :=
    fill j (e j) (by unfold e; positivity)
      ((div_le_one (by positivity)).mpr (by linarith))
  unfold Ready at all
  choose y prov rate pos delta k ramp shift rel time defect B using all
  obtain ⟨i,_,s,hs,hi⟩ :=
    isCompact_Icc.tendsto_subseq (x := fun j => (y j).champ.marginal)
      fun j => abs_le.mp (slope_bound _)
  have se : Tendsto (fun j => e (s j)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hs.tendsto_atTop
  have ss : Tendsto (fun j => (s j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.tendsto_atTop
  have wide : StrictMono (fun j => (y (s j)).B) := by
    intro j l h
    dsimp only
    rw [B,B]
    exact Nat.add_lt_add_right (hs h) _
  have level : Tendsto (fun j => (y (s j)).a.k) atTop atTop :=
    tendsto_atTop_mono (fun _ => k _) hs.tendsto_atTop
  refine ⟨D,hD,i,fun j => y (s j),
    ?_, wide, fun _ => prov _, fun _ => rate _, level, fun _ => pos _,
    squeeze_zero (fun _ => (pos _).le) (fun _ => delta _) se,
    tendsto_atTop_mono (fun _ => ramp _) ss, tendsto_atTop_mono (fun _ => shift _) ss,
    squeeze_zero (fun _ => relative_nn _) (fun _ => rel _) se⟩
  refine ⟨hK, add_nonneg hK.le hD, tendsto_natCast_atTop_atTop.comp wide.tendsto_atTop,
    squeeze_zero (fun _ => (Shot.τpos _).le) (fun _ => time _) se,
    se.congr (fun _ => (defect _).symm), ?_, hi⟩
  change Tendsto (fun j => (y (s j)).a.π) _ _
  have low : Tendsto (fun j => 1 / ((y (s j)).a.k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp level)
  simpa only [sub_zero, ← rate] using low.const_sub ρ

/-- Construct an admissible sequence. -/
public theorem Book.traced (book : Book A ρ) (fw : FindsWitness R) (cl : CompleteLayers A) :
    Traced R ρ := by
  obtain ⟨K,hK,p⟩ := book.published cl
  obtain ⟨_,_,_,_,f⟩ := p.finals hK fw cl
  exact ⟨_,_,_,hK,f.win.admiss⟩

end OAI.NumberTheory.Langlands.BlochKato.SR
