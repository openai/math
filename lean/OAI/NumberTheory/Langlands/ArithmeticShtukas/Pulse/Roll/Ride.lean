module

public import OAI.NumberTheory.Langlands.BLine.Box.Test
public import OAI.NumberTheory.Langlands.Jensen.MarkOn
public import OAI.NumberTheory.Langlands.Mean.Mass
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Blade
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Motion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Marking
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Roll.Concert
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Dub.Harvest
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Dub.SpinAPI
import OAI.NumberTheory.Langlands.BLine.Access
import OAI.NumberTheory.Langlands.JointJensenOnCurves
import OAI.NumberTheory.Langlands.Returns
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Scope
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Tapered tape request
-/

@[expose] public section
noncomputable section

open OAI.ArithmeticGeometry.Langlands

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open Real ArithmeticIntersections Mixed Arith Dub

namespace Roll

variable {B : Base} {E : GField} {p : Nat.Primes}

structure Song (E : GField) (p : Nat.Primes) where
  v : AbovePrime E p
  x : ℝ
  b : Bar
  f : Profile E.G

namespace Song

variable (s : Song E p)

def pitch (k : ℤ) := s.x + k * log p.val
def tone (k : ℤ) : E.G := s.v.val.arFrob ℚ ^ k

def phase (k : ℤ) := s.f + s.b.tile (pitch s k) (tone s k)

lemma mass_phase (k) : (s.phase k).mass = s.f.mass + s.b.mass E := by
  rw [phase,Profile.mass_add,Bar.scale]

structure Simple (w : ℝ) : Prop where
  unram : s.v.val.absRamIdx = 1
  step : s.f.Step
  short : s.b.len ≤ log p.val
  margin : s.f.mass + s.b.mass E ≤ w-1

def request (t : ℝ) : Request E where
  g := 1
  «π» := p.val
  x := s.x
  ℓ := s.b.len
  a := s.b.age + t
  b := t
  A := s.f

def blade (t w : ℝ) : Beta.Blade p :=
  ⟨E,s.v.val,s.request t,w⟩

lemma color (t w : ℝ) (k) : (s.blade t w).color k = s.tone k :=
  one_mul _

lemma level (t k) : (s.request t).level p k (s.tone k) 1 = s.phase k := by
  simp only [request,Request.level,Request.leg,mul_one,add_sub_cancel_right]
  rfl

structure Fine (t w δ : ℝ) : Prop extends s.Simple w where
  fits : (s.request t).Fits p w
  rate : 0 < (s.request t).rate p
  mean : (s.request t).mean ≤ s.f.mass + s.b.mass E + δ

variable {s} {w δ : ℝ}

lemma fine (h : s.Simple w) (d : 0 < δ) :
    ∃ t, s.Fine t w δ := by
  let q := min (1/2) δ
  let t := q / s.b.len * voices E
  have qp : 0 < q := lt_min (by norm_num) d
  have ql : q ≤ 1/2 := min_le_left _ _
  have qp' : q ≤ δ := min_le_right _ _
  have tp : 0 < t := mul_pos (div_pos qp s.b.span) voices_pos
  have e : (E.d : ℝ) = voices E := by rw [← E.card_G,Nat.card_eq_fintype_card]; rfl
  have O : (s.request t).area = s.b.len / voices E := by rw [Request.area,e]; rfl
  have J : t * (s.request t).area = q := by
    rw [O]
    have l := s.b.span
    have v : 0 < voices E := voices_pos
    unfold t
    field_simp
  have F : s.b.age * (s.request t).area = s.b.mass E := by rw [O,Bar.mass,mul_div_assoc]
  refine ⟨t,h, ⟨h.step,tp,le_add_of_nonneg_left s.b.thick.le,s.b.span,h.short,?_⟩,
    mul_pos (mul_pos tp (exp_pos _)) (log_pos (by exact_mod_cast p.property.one_lt)), ?_⟩
  · change s.f.mass + (s.b.age + t) * _ < w
    rw [add_mul,F,J]
    linarith [h.margin]
  · change s.f.mass + (s.b.age + t - t/2) * _ ≤ _
    rw [sub_mul,add_mul,div_mul_eq_mul_div,F,J]
    linarith

lemma phase_rank (D : Deck B E) [D.Static] (h : s.Simple D.w) (k) :
    rk (D.slot (s.phase k)) = s.f.mass + s.b.mass E := by
  apply (D.slots.slot_rank _).trans
  rw [one_mul,mass_phase,min_eq_right (by linarith [h.margin])]

end Song

end Roll
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Finding a chamber aperture
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open Real ArithmeticIntersections Beta Filter
open BLine hiding Box
namespace Roll

variable {p : ℕ} [Fact p.Prime]

structure Dome (p : ℕ) [Fact p.Prime] where
  cfg : Params p
  chamber : Chamber cfg
  δ : ℝ
  cover : chamber.box.set ⊆ chamber.pad δ
  test : chamber.box.Test
  a : chamber.box.Sample → ℝ
  slope : ℝ
  slope_pos : 0 < slope
  shape : ∀ z, slope * chamber.lift δ z.val = a z
  harm : a ∈ test.h
  pos : ∀ z, 0 < a z
  tip : test.center.val = cfg.center

namespace Dome
variable (D : Dome p)

abbrev Samples := D.chamber.box.Sample
abbrev J := D.test.test

def Touches (s : ℝ) (z : D.Samples) (k : ℤ) :=
  D.cfg.Allowed k ∧ ∃ d : ℚ, 0 < d ∧ Hit p k d z ∧ D.a z ≤ s*d

structure Fits (j : ℤ) (S : Set ℤ) (s h τ : ℝ) : Prop where
  peak : D.a D.J.center = h
  center : D.Touches s D.J.center j
  access : ∀ᶠ z in D.J.source.ae, D.a z ≤ τ ∨ ∃ k ∈ S, D.Touches s z k
  slope : 100 * D.cfg.b * log p ≤ s

lemma touch_center {s} (hs : 0 < s) : D.Touches s D.J.center D.cfg.j := by
  obtain ⟨d,hd⟩ := exists_rat_gt (D.a D.J.center / s)
  refine ⟨Or.inl rfl,d,?_,?_,(div_lt_iff₀' hs).mp hd |>.le⟩
  · exact_mod_cast (div_pos (D.pos _) hs).trans hd
  · rw [show D.J.center.val = _ from D.tip]
    exact D.cfg.hit_center _

lemma loose [IsAlgClosed (C p)] (z : D.Samples) :
    ‖z.val‖ < D.cfg.loose :=
  D.chamber.loose_pad (D.cover z.property)

variable [IsAlgClosed (C p)]
variable {s τ δ : ℝ} {a : Params p}

private lemma sampled (G : Chamber a) (hδ : δ ≤ a.margin) (small : δ < τ)
    (slope : 100 * a.b * log p ≤ s) :
    ∃ J : G.box.Test, J.center.val = a.center ∧
      ∀ᶠ z : G.box.Sample in J.source.ae, G.lift δ z ≤ τ ∨
        ∃ k ∈ a.K, Hit p k (a.depth k) z ∧ G.lift δ z ≤ s * a.depth k := by
  obtain ⟨J,c,bd⟩ := BLine.Box.exists_test ⟨a.center,G.box.trunk_subset G.center_mem⟩
  refine ⟨J,congrArg Subtype.val c,bd (fun z => G.lift δ z ≤ τ ∨
      ∃ k ∈ a.K, Hit p k (a.depth k) z ∧ G.lift δ z ≤ s * a.depth k) ?_⟩
  intro x hx
  apply x.access_le
  by_cases h : x = G.box.outer.g
  · subst x
    have t := (G.tendsto (G.box.bd_subset hx)).add_const δ
    rw [G.outer_H,zero_add] at t
    exact (t.eventually (ge_mem_nhds small)).mono (fun _ => Or.inl)
  · have k := G.k_mem x hx h
    filter_upwards [G.near_cn hx] with z hz
    refine Or.inr ⟨_,k,G.hit x hx h z (hz.disk h),?_⟩
    calc
      _ ≤ 100 * a.level (G.k x) := by
        have m := a.margin_lt.trans (a.level_mono (a.jump _ k))
        dsimp only [Chamber.lift]
        linarith only [(G.levels x hx h).2,hz.upper,hδ,m,a.margin_pos]
      _ = (100*a.b*log p) * a.depth (G.k x) := by rw [a.level_eq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right slope (by exact_mod_cast (a.depth_pos _).le)

private lemma from_chamber (G : Chamber a)
    (hs : 0 < s) (tp : 0 < τ)
    {h} (hp : 0 < h) (hh : h ≤ a.centerHeight)
    (slope : 100 * a.b * log p ≤ s)
    {S : Set ℤ} (sub : ↑a.K ⊆ S) :
    ∃ D : Dome p, D.Fits a.j S s h τ := by
  let r := min a.margin (τ/2)
  have rr : r ∈ Set.Ioc 0 a.margin :=
    ⟨lt_min a.margin_pos (half_pos tp),min_le_left ..⟩
  have rt : r < τ := (min_le_right ..).trans_lt (half_lt_self tp)
  obtain ⟨J,c,picks⟩ := sampled G rr.2 rt slope
  have cover := G.subset_pad rr
  have pos (z : G.box.Sample) : 0 < G.lift r z := G.pad_pos (cover z.property)
  have high : h ≤ G.lift r J.center.val := by
    rw [c,Chamber.lift,G.center_H]
    linarith [rr.1]
  let f := h / G.lift r J.center.val
  let D : Dome p := {
    cfg := a
    chamber := G
    δ := r
    cover := cover
    test := J
    a := fun z => f * G.lift r z
    slope := f
    slope_pos := div_pos hp (pos _)
    shape := fun _ => rfl
    harm := (J.mem_h _).mpr ⟨_,((G.harm_pad r).mono cover).const_mul f,rfl⟩
    pos := fun z => mul_pos (div_pos hp (pos _)) (pos _)
    tip := c }
  refine ⟨D,div_mul_cancel₀ _ (pos _).ne',D.touch_center hs,?_,slope⟩
  apply picks.mono
  intro z hz
  have le : D.a z ≤ G.lift r z :=
    mul_le_of_le_one_left (pos z).le ((div_le_one (pos _)).mpr high)
  rcases hz with low|⟨k,hk,hit,b⟩
  · exact Or.inl (le.trans low)
  · exact Or.inr ⟨k,sub hk,Or.inr hk,_,a.depth_pos k,hit,le.trans b⟩

lemma find (chambers : Chambers) (j : ℤ)
    (hs : 0 < s) (tp : 0 < τ) {h} (hp : 0 < h)
    {S : Set ℤ} (often : ∃ᶠ k in atTop, k ∈ S) :
    ∃ D : Dome p, D.Fits j S s h τ := by
  have inf : (S ∩ Set.Ioi j).Infinite := Set.infinite_of_forall_exists_gt fun k => by
    obtain ⟨x,hx,hj,hk⟩ := (often.and_eventually
      ((eventually_gt_atTop j).and (eventually_gt_atTop k))).exists
    exact ⟨x,⟨hx,hj⟩,hk⟩
  have pp : (0 : ℚ) < p := by exact_mod_cast p_pos p
  have lp := p_log_pos p
  obtain ⟨d,dp,dk⟩ := exists_between (show (0 : ℚ) < p ^ j by positivity)
  let b := s / (100 * log p)
  have bp : 0 < b := div_pos hs (by positivity)
  let y := w p j - log p * d
  have yp : 0 < y := sub_pos.mpr (mul_lt_mul_of_pos_left (by simpa using (Rat.cast_lt (K := ℝ)).mpr dk) lp)
  obtain ⟨n,hn⟩ := exists_nat_gt (h / (b*y))
  have np : 0 < n := by exact_mod_cast (div_pos hp (mul_pos bp yp)).trans hn
  obtain ⟨K,sub,num⟩ := inf.exists_subset_card_eq n
  let a : Params p := {
    j := j
    K := K
    d := d
    b := b
    ne := Finset.card_pos.mp (num.symm ▸ np)
    jump := fun _ hk => (sub hk).2
    d_pos := dp
    d_lt := dk
    b_pos := bp }
  obtain ⟨G,_⟩ := chambers p a 1 zero_lt_one
  refine from_chamber G hs tp hp ?_ ?_ (fun _ hk => (sub hk).1)
  · change h ≤ b * K.card * y
    rw [num,mul_comm b,mul_assoc]
    exact (div_le_iff₀ (by positivity)).mp hn.le
  · change 100*(s / (100*log p))*log p ≤ s
    exact le_of_eq (by field_simp)

end Dome

end Roll
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Markings over the dome
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open Real ArithmeticIntersections Mixed Arith

namespace Roll

variable {B : Base} {E : GField} {p : Nat.Primes}

open BLine
variable (D : Dome p.val) [IsAlgClosed (Beta.C p)]

def lineOK (p : Nat.Primes) [IsAlgClosed (Beta.C p)] : Prop :=
  (Study.line (Beta.C p)).Admissible

namespace Dome

-- pass p explicitly if projection cannot infer
abbrev onAir := D.chamber.pad D.δ

lemma domain (l : lineOK p) :
    (Study.line (Beta.C p)).Domain (onAir D) :=
  ⟨l,D.chamber.isOpen_pad _,Set.subset_univ _⟩

def cue : Cue p where
  y := cpTeich
  t z := 2 * (D.slope * D.chamber.lift D.δ z)

lemma cue_good :
    ∃ r : Scope, (cue D).Good (Study.line _) (onAir D) r := by
  have sp := D.slope_pos
  have mp := D.cfg.margin_pos
  have pp := D.cfg.peak_pos
  refine ⟨⟨_,half_pos D.cfg.d_pos,2*(D.slope*(D.cfg.peak+2*D.cfg.margin)),
      by positivity,∅⟩,
    D.chamber.reg_pad _,((D.chamber.harm_pad _).const_mul _).const_mul _,
    fun h => Beta.thick (D.chamber.loose_pad h), ?_⟩
  intro z hz
  have b := (D.chamber.pad_bounds hz).2
  rw [(D.chamber.harm_pad _ _ hz).extend_pt] at b
  exact ⟨mul_nonneg (by norm_num) (mul_nonneg sp.le b.1.le),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b.2.le sp.le) (by norm_num)⟩

variable [LMS.RevalueAPI.{0}] (m : Marking B) (e : (B.prime p).Eval)

def gens : Rack.Gens e.system D.Samples :=
  Jensen.sample (m p e (Study.line _) (onAir D)) D.chamber.box

lemma joint (l : lineOK p) (j : Marking.Joint m) :
    Rack.Joint D.J e.system (gens D m e) :=
  (j p e (domain D l)).joint D.cover D.test

lemma marked {A} {x} (h : x ∈ m p e (Study.line _) (onAir D) A) :
    Rack.Mark D.J e.system (gens D m e) (fun z => x z.val) :=
  Rack.Mark.of_mem (Jensen.sample_mem h)

variable {X : Spindle B.R} {T : PlaceTower}

lemma marked_slot (l : lineOK p) (F : Flow B X) (h : F.marking T ≤ m)
    {w i} {r : Request E}
    (ok : Flow.Allowed B T w e i r) (hx : 0 < (X.X w).rank) :
    Rack.Mark D.J e.system (gens D m e)
      (fun z => (F.stream w p i r).act e hx (cpTeich z.val) (2*D.a z)) := by
  obtain ⟨q,g⟩ := cue_good D
  have k := marked D m e (h _ _ _ _ _ (Flow.Gen.play (domain D l) ok hx g))
  simpa only [Stream.play, cue, D.shape] using k

end Dome

end Roll
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Mixed ramp in the chamber
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open Real ArithmeticIntersections Mixed Arith Dub

namespace Roll

variable {B : Base} {E : GField} {p : Nat.Primes}

open Rack
variable {X : Spindle B.R} {T : PlaceTower} (F : Flow B X)
variable {w : ℝ} [(record B X E w).Static]
variable (D : Dome p.val) (s : Song E p)
local notation "L" => record B X E w

def Rise (t : ℝ) (z : D.Samples) (f : Profile E.G) :=
  ∃ k, D.Touches ((s.request t).rate p/2) z k ∧ f = s.phase k

variable [IsAlgClosed (Beta.C p)] [HaveSun] [Full B.R] [EvalRank] [BoxBranchAPI]

private lemma crest (fg : F.Good T)
    {e : (B.prime p).Eval} {i : E →+* Cp p} {t δ}
    (ok : Flow.Allowed B T w e i (s.request t))
    (norm : PlaceNorm s.v.val i) (hx : 0 < (X.X w).rank)
    (fine : s.Fine t w δ)
    {z : D.Samples} {f} (h : Rise D s t z f) :
    Meld L ((F.stream w p i (s.request t)).act e hx (cpTeich z.val) (2*D.a z))
      ((L).slot f) (D.a z) δ := by
  obtain ⟨k,⟨_,d,_,hit,bud⟩,rfl⟩ := h
  have ret : (s.request t).Return i k (s.tone k) := by
    rw [← s.color t w]
    exact Beta.Blade.color_return (b := s.blade t w) norm k
  have root := Beta.root (D.loose z)
  have ht := hit.hits root ret ok.uniform rfl
  have hh := fg.meets ok hx
  have pos := mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (D.pos z).le
  have rk := Contact.all_rank hh root pos
  have warm := Contact.all_touch hh root pos ht (by linarith only [bud])
    (show (1 : ℝ) ∈ Set.Ioc 0 1 from ⟨zero_lt_one,le_rfl⟩)
  rw [one_mul] at warm
  let x := (F.stream w p i (s.request t)).act e hx (cpTeich z.val) (2*D.a z)
  have through : stripe (A := rack L) e 0 (2*D.a z) ((L).slot (s.phase k)) ≤ x := by
    rw [← s.level t]
    exact warm
  constructor
  · exact through
  · change (rack L).dim * Ranked.rk x = 2 * D.a z * (s.request t).mean at rk
    have eq : (rack L).dim = (L).w := rankDeck L
    rw [gap,inf_eq_right.mpr through, ← eq,mul_sub,
      rk,rk_stripe e pos,Song.phase_rank _ fine.toSimple]
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith only [fine.mean]) pos

open EN

variable {K : LabelKit} {N : Sky K B.R} (G : GLift N) {A : Lab K}

def Resonant (p : Nat.Primes) [IsAlgClosed (Beta.C p)] (m : Marking B)
    {v : B.R.Place} (D : Dome p)
    (y : D.Samples → State (N.loc v) A) :=
  ∀ ω : v.Eval, Mark D.J (ω.expand (B.prime p)).system (D.gens m _)
    (fun z => ray G (B.prime p) ω (y z))

lemma ride [B.Regular] [GroupingKit B.R]
    (sec : (pl B s.v.val).SectorOf (B.prime p))
    (l : lineOK p) (fg : F.Good T)
    {m : Marking B} (j : Marking.Joint m) (sub : F.marking T ≤ m)
    {t δ} (fine : s.Fine t w δ)
    (sl : 100 * D.cfg.b * log p.val ≤ (s.request t).rate p)
    {y : D.Samples → State (N.loc (pl B s.v.val)) A}
    (res : Resonant G p m D y) :
    Staged L G (B.prime p) D.J D.a y (Rise D s t) δ := by
  intro ω
  let e := ω.expand (B.prime p)
  obtain ⟨i,mi⟩ : ∃ i : E →+* Cp p, B.Matches T e i := ⟨_,B.matches_choice ..⟩
  have norm : PlaceNorm s.v.val i := by
    have n := mi.normPlace
    rwa [B.sector_eq_iff.mpr (sec.eval.picks_expand ω)] at n
  have fit : (s.blade t w).Fits D.cfg :=
    ⟨s.v.property,fine.unram,rfl,fine.fits,sl⟩
  have ok : Flow.Allowed B T w e i (s.request t) := ⟨mi,fine.fits,fit.uniform norm⟩
  have hx : 0 < (X.X w).rank := (rack L).dim_pos
  refine ⟨_,_,D.joint m e l j,D.marked_slot m e l F sub ok hx,res ω,?_,
    fun _ _ => crest F D s fg ok norm hx fine⟩
  intro z
  rw [← Place.Eval.pt_scalarLat]
  exact e.pt_mono ((F.stream w p i (s.request t)).upper _ _)

end Roll
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
