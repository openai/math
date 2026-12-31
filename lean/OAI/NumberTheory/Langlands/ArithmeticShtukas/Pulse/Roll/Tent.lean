module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Motion
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Roll.Beacon
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Roll.Brush
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Roll.Ride
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Spot
import OAI.NumberTheory.Langlands.Study.StudyWittOps
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.Fr.Deep
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Vocals
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Voice
import OAI.NumberTheory.Langlands.FinPlace.Absolute

/-!
# Moving leg
-/

@[expose] public section
noncomputable section

open OAI.ArithmeticGeometry.Langlands

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications Period Digit Fr

namespace Roll

variable {p : ℕ} [Fact p.Prime]
local notation "R" => FrameC p
local notation "A" => AinfC p
local notation "P" => logP p
local notation "K" => Tilt p (Cp p)

open ArithmeticIntersections BLine

variable {κ : Type}

open Classical in
def drag (leg : κ) : Brush p κ where
  ink z a n := if a = leg then boxPhi p n (p-cpTeich z) else beta p n
  el z a n := if a = leg then
      let x := algebraMap A R (boxPhi p n (p-cpTeich z))
      if h : IsUnit x then h.unit else 1
    else betaU p n

variable {d : ℚ}

lemma wet_depth {x : A} (hd : 0 < d) (h : boxBracket p d ∣ x) (n : ℤ) :
    algebraMap A R (boxPhi p n x) ∈ ideal p (d * bite p n) := by
  have hp : (0 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have e : d * bite p n / logP p = (((p : ℚ)^n * d : ℚ) : ℝ) := by
    push_cast
    rw [div_eq_iff (logP_pos p).ne',bite]
    ring
  rw [ideal,Witt.Frame.algebraMap_mem_ideal,e]
  obtain ⟨b,rfl⟩ := h
  rw [map_mul,boxPhi_boxBracket]
  exact Ideal.mul_mem_right _ _ (mem_bracket_box (by positivity))

lemma beta_bracket (p : ℕ) [Fact p.Prime] (k) :
    beta p k = p - boxBracket p ((p : ℚ)^k) := by
  have hp : (0 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h : bead p k = boxTilt p ((p : ℚ)^k) :=
    Subtype.ext (boxTilt_val p (by positivity)).symm
  rw [beta,h,boxBracket_eq]

lemma phi_beta (p : ℕ) [Fact p.Prime] (k n) :
    boxPhi p n (beta p k) = beta p (n+k) := by
  have hp : (0 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [beta_bracket,map_sub,map_natCast,boxPhi_boxBracket,beta_bracket,zpow_add₀ hp.ne']

lemma linked_of_diff {x y : Rˣ} {t} (h : x.val - y.val ∈ ideal p t) :
    Linked t x y :=
  ⟨.ofEq h, .ofEq (by rw [← neg_sub]; exact neg_mem h)⟩

lemma linked_of_unit {x y : Rˣ} {t} (a : Aˣ)
    (h : x.val - algebraMap A R a * y.val ∈ ideal p t) :
    Linked t x y := by
  refine ⟨.ofApprox a h, .ofApprox (a⁻¹ : Aˣ) ?_⟩
  have m := Ideal.mul_mem_left _ (algebraMap A R ↑(a⁻¹ : Aˣ)) h
  rw [mul_sub,← mul_assoc _ _ y.val,← map_mul,Units.inv_mul,map_one,one_mul] at m
  rw [← neg_sub]
  exact neg_mem m

variable (leg : κ)

open Mixed in
lemma dash (z : K) (hd : 0 < d) (hz : Thick d (cpTeich z)) (n) :
    Wrap ((drag leg).ink z leg n) ((drag leg).el z leg n) ∧
    Linked (d * bite p n) ((drag leg).el z leg n) (ruby p) := by
  let x := algebraMap A R (boxPhi p n (p-cpTeich z))
  have a : x - p ∈ ideal p (d * bite p n) := by
    dsimp only [x]
    rw [map_sub,map_natCast,map_sub,map_natCast,sub_right_comm,sub_self,zero_sub]
    exact neg_mem (wet_depth hd hz n)
  have h : IsUnit x :=
    Witt.Frame.isUnit_of_sub_mem
      (div_pos (mul_pos (by exact_mod_cast hd) (bite_pos p n)) (logP_pos p)) a Witt.Frame.p_isUnit
  dsimp only [drag]
  rw [ite_eq_left rfl,ite_eq_left rfl,dite_eq_left h]
  exact ⟨rfl, linked_of_diff a⟩

variable {a : Beta.Params p}

lemma wet_drag [IsAlgClosed (Tilt p (Cp p))] (D : Beta.Chamber a) (δ) :
    ∃ d, Wet (Study.line K) (D.pad δ) (drag leg) d := by
  have hd := half_pos a.d_pos
  let d := ((a.d / 2 : ℚ) : ℝ)
  have dp : 0 < d := by dsimp only [d]; exact_mod_cast hd
  refine ⟨_, lt_min dp zero_lt_one, ?_, ?_, ?_⟩
  · intro i n
    by_cases h : i = leg
    · simp only [drag, ite_eq_left h]
      exact ((Study.wRegOn_const _).sub (D.reg_pad δ)).boxPhi (by simp) n
    · simp only [drag, ite_eq_right h]
      exact Study.wRegOn_const _
  · intro z hz i n
    by_cases h : i = leg
    · subst i
      exact (dash leg z hd (Beta.thick (D.loose_pad hz)) n).1
    · simp only [drag,ite_eq_right h]
      rfl
  · intro z hz i n
    by_cases h : i = leg
    · subst i
      apply (dash leg z hd (Beta.thick (D.loose_pad hz)) n).2.mono
      gcongr
      · exact (bite_pos p n).le
      · exact min_le_left _ _
    · simp only [drag,ite_eq_right h]
      exact fits_bite _ (mul_le_of_le_one_left (bite_pos p n).le (min_le_right _ _))

open Classical in
def jump (k : ℤ) (i : κ) : ℤ := if i = leg then k else 0

lemma stamp_drag [BoxBranchAPI]
    {k d z} (hz : ‖z‖ < a.loose) (hd : 0 < d) (h : Beta.Hit p k d z) :
    Stamp (drag leg) z (jump leg k) d := by
  intro i n
  by_cases e : i = leg
  · subst i
    rw [jump,ite_eq_left rfl]
    have hz' := hz.trans a.loose_lt
    obtain ⟨u,t⟩ := h.assoc hz' hd
    have t' : boxBracket p d ∣ (p-cpTeich z) - u * beta p k := by
      rw [cpTeich_eq hz'.le,mul_comm]
      exact t
    have j := wet_depth hd t' n
    rw [map_sub,map_mul,phi_beta,map_sub,map_mul] at j
    apply linked_of_unit (Units.map (boxPhi p n).toMonoidHom u)
    rw [(dash leg z (half_pos a.d_pos) (Beta.thick hz) n).1]
    simp only [drag,ite_eq_left]
    exact j
  · rw [jump,ite_eq_right e,add_zero]
    simp only [drag,ite_eq_right e]
    exact Linked.refl _

end Roll
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Physical sweep in the dome
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open Real EN ArithmeticIntersections Arith Mixed _root_.Filter Dub

namespace Roll

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {B : Base} {E : GField} [HaveSun] [Full B.R] {N : Sky finiteKit B.R}
variable {p : Nat.Primes} {G : GLift N} {H : House B N E}

def Airline (G : GLift N) (H : House B N E) (m : Marking B) :=
  ∀ (p : Nat.Primes) [IsAlgClosed (field p)] (D : Dome p)
    (e : (B.prime p).Eval),
    Swept (H.meter p e) (G.fiber 1 e) (Study.line (field p))
      D.onAir Subtype.val D.J (D.gens m e)

abbrev seat (s : Song E p) : Post E := ⟨p,s.v⟩

variable (u : Gig H.D ι κ) (r : Dice κ) (s : Song E p)

omit [HaveSun] [Full B.R] in
private lemma raised (k : ℤ) :
    (u.band r s.x).S.translate (fun i => jump u.a k i * Digit.logP p) =
      (u.band r (s.pitch k)).S := by
  classical
  suffices ∀ x y : Sheet ι κ, x.color = y.color → x.lo = y.lo → x.hi = y.hi → x = y by
    apply this
    · rfl
    all_goals
      funext i
      simp only [Sheet.translate,Pi.add_apply,u.lo,u.hi,jump,Digit.logP,Song.pitch]
      split <;> push_cast <;> ring
  rintro ⟨⟩ ⟨⟩
  simp; exact fun a b c => ⟨a,b,c⟩

omit [HaveSun] [Full B.R] in
private lemma color {k} (h : s.tone k = 1) (i) :
    (u.band r s.x).θ s.v ^ jump u.a k i = 1 := by
  classical
  rw [jump]
  split
  · unfold Scene.θ
    rw [← map_zpow,show s.v.val.arFrob ℚ ^ k = 1 from h,map_one]
  · rw [zpow_zero]

open Rack
variable [IsAlgClosed (field p)]

structure Reception (D : Dome p) (G : GLift N) (m : Marking B)
    (c d : ℝ) (y : D.Samples → State (N.loc (Dub.pl B s.v.val)) u.A) : Prop where
  reg (z) : N.reg (y z)
  volume (z ω) :
    dist (N.periscope (B.prime p) ω (y z)) 0 =
      D.a z * (c * sqrt (H.w * (u.band r s.x).S.total))
  spoke (z k) : D.Touches d z k → s.tone k = 1 →
    H.D.Says (u.band r (s.pitch k)) (seat s) u.z (c*D.a z) (y z)
  res : Resonant G p m D y

lemma antenna [Panel] [Roller] [N.Good] [N.Grouped] [BoxBranchAPI]
    [MarkGeoAPI.{0,0}] [DeleteAPI.{0,0}]
    {m} (air : Airline G H m)
    (lit : H.Lit) (sec : (pl B s.v.val).SectorOf (B.prime p))
    (line : lineOK p) (mon : u.s.Monitor u.z s.v)
    (D : Dome p) {c d lead} (cp : 0 < c)
    (l : Lead p (u.band r s.x).S lead) (bd : c*d ≤ lead) :
    ∃ y, Reception u r s D G m c d y := by
  obtain ⟨_,wet⟩ := wet_drag u.a D.chamber D.δ
  have h := u.monitor r s.x (seat s) mon
  have dom := D.domain line
  have dur : (fun z => c*D.a z) ∈ D.J.h := D.J.h.smul_mem c D.harm
  have mem : ∀ z : D.Samples, BLine.pt z.val ∈ D.onAir := fun z => D.cover z.property
  obtain ⟨y,S⟩ := beacon (j := seat s) lit sec h.1 (h.even le_rfl)
    dom.adm dom.isOpen dom.sub wet mem dur (fun z => (mul_pos cp (D.pos z)).le)
  refine ⟨y,S.reg,fun z ω => (S.volume z ω).trans ?_,?_,
    fun ω => S.marked _ _ _ (air p D _)⟩
  · ring
  intro z k t tone
  obtain ⟨_,b,bp,hit,bud⟩ := t
  have e : c*D.a z ≤ b * lead := by
    rw [mul_comm _ lead]
    apply (mul_le_mul_of_nonneg_left bud cp.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right bd (by exact_mod_cast bp.le)
  have spoke := S.stamp z l (stamp_drag u.a (D.loose z) bp hit) (color u r s tone)
    (by exact_mod_cast bp.le) (mul_pos cp (D.pos z)) e
  change H.D.Says (u.s.change (u.band r (s.pitch k)).S) _ u.z _ _
  rw [← raised]
  exact spoke

namespace Reception
variable {u r s} {D : Dome p} {m : Marking B} {c d}
    {y : D.Samples → State (N.loc (pl B s.v.val)) u.A}
    [Panel] [H.D.Good]

lemma remote (a : Reception u r s D G m c d y)
    (mon : u.s.Monitor u.z s.v) (cp : 0 < c)
    {z k} (t : D.Touches d z k) (tone : s.tone k = 1)
    (live : u.Live (s.pitch k)) :
    y z = N.sun (pl B s.v.val) (dilate (c * D.a z) (u.seed (s.pitch k) r)) := by
  have h := u.monitor r (s.pitch k) (seat s) mon
  have dur := mul_pos cp (D.pos z)
  exact (H.D.booth (seat s) h.1).unique dur.le (a.spoke z k t tone)
    (u.ticket live r (seat s) h.1 (h.even le_rfl) _ dur)

lemma receive (a : Reception u r s D G m c d y)
    (mon : u.s.Monitor u.z s.v)
    {z k} (t : D.Touches d z k) {T : ℝ} (hi : u.t ≤ T) (time : c*D.a z = T) :
    G.loc 1 (pl B s.v.val) (u.listener r (s.pitch k) (seat s) (s.tone k)) =
      interp 0 (G.loc 1 (pl B s.v.val) (y z)) (u.talk (s.tone k) / T) := by
  have h := u.monitor r (s.pitch k) (seat s) mon
  rw [← (G.loc 1 _).map_zero, ← Print.map_interp]
  congr 1
  rw [Gig.listener,Gig.talk]
  split
  next tone =>
    have tp := u.time.trans_le hi
    have b := H.D.booth (seat s) h.1
    have hz := a.spoke z k t tone
    rw [time] at hz
    have ray := b.voice_ray (h.even le_rfl) tp.le hz (div_pos u.time tp).le
      ((div_le_one tp).mpr hi)
    rw [div_mul_cancel₀ _ tp.ne'] at ray
    exact b.unique u.time.le (H.D.voiced _ h u.time.le) ray
  next =>
    have zero := H.D.voice_size (seat s) h (le_refl 0)
    rw [zero_mul,dist_eq_zero] at zero
    simp [zero]

end Reception

end Roll
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## The single site calculation
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open Real EN ArithmeticIntersections Arith Mixed _root_.Filter Dub

namespace Roll

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {B : Base} {E : GField} [HaveSun] [Full B.R] {N : Sky finiteKit B.R}
variable {p : Nat.Primes} {G : GLift N} {H : House B N E}

open Rack
variable (u : Gig H.D ι κ)
variable {X : Spindle B.R} {w : ℝ} [(record B X E w).Static]
local notation "L" => record B X E w

omit [HaveSun] in
lemma pitch_top (s : Song E p) : Tendsto s.pitch atTop atTop :=
  tendsto_atTop_add_const_left _ _ (tendsto_intCast_atTop_atTop.atTop_mul_const
    (log_pos (by exact_mod_cast p.property.one_lt)))

omit [HaveSun] in
lemma sequence (s : Song E p) :
    ∃ seq : ℕ → ℤ, Tendsto seq atTop atTop ∧ ∀ n, s.tone (seq n) = 1 := by
  let g := s.v.val.arFrob ℚ
  refine ⟨fun n => (↑(orderOf g * n) : ℤ),?_,?_⟩
  · refine tendsto_natCast_atTop_atTop.comp ?_
    exact tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ (orderOf_pos g)) tendsto_id
  · intro n
    rw [Song.tone,zpow_natCast,pow_mul,pow_orderOf_eq_one,one_pow]

variable [Panel] [H.D.Good] [G.Good] [N.Good] [N.Grouped]
variable [B.Regular] [GroupingKit B.R] [SystemGrouping B.R] [EvalRank]
variable [BoxBranchAPI] [MarkGeoAPI.{0,0}] [DeleteAPI.{0,0}] [NatTransferWorks.{0,0}]
variable [Roller]

structure StageSet (F : Flow B X) (G : GLift N) (H : House B N E) (m : Marking B) : Prop where
  joint : Marking.Joint m
  sub : F.marking H.P ≤ m
  flow : F.Good H.P
  lit : H.Lit
  air : Airline G H m
  sector {p : Nat.Primes} (v : AbovePrime E p) : (pl B v.val).SectorOf (B.prime p)
  chambers : Beta.Chambers
  line (p : Nat.Primes) [IsAlgClosed (field p)] : lineOK p

variable {F : Flow B X} {m : Marking B}

omit [HaveSun] [Panel] [EvalRank] [BoxBranchAPI] [MarkGeoAPI] [DeleteAPI]
  [NatTransferWorks] [Roller] in
lemma Dome.Touches.mono {p : ℕ} [Fact p.Prime] {D : Dome p} {s z k d}
    (a : D.Touches s z k) (h : s ≤ d) : D.Touches d z k := by
  obtain ⟨i,b,t,u,f⟩ := a
  exact ⟨i,b,t,u,f.trans (mul_le_mul_of_nonneg_right h (by exact_mod_cast t.le))⟩

open ProbabilityTheory

lemma tent [IsAlgClosed (field p)]
    (setup : StageSet F G H m)
    (s : Song E p) (simple : s.Simple w) (mon : u.s.Monitor u.z s.v) (j : ℤ)
    {seq : ℕ → ℤ} (top : Tendsto seq atTop atTop)
    (tone : ∀ n, s.tone (seq n) = 1)
    (r : Dice κ) (a : ℝ) (ha : 0 < a)
    (U : ((u.audio G).T L).Cut)
    {b : ℝ} (remote : (u.audio G).Remote L s.b (s.pitch ∘ seq) r U b)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      let v := pl B s.v.val
      ∃ (z : v.system (G.row 1 u.A)) (q : v.Lat (G.row 1 u.A).bdl),
        displacement 0 z = gaussianReal 0 (dist z 0 ^ 2).toNNReal ∧
        G.loc 1 v (u.listener r (s.pitch j) (seat s) (s.tone j)) =
          interp 0 z (u.talk (s.tone j) / T) ∧
        q.pt = chop 0 z a ∧ v.scalarLat _ (-a) ≤ q ∧ q ≤ v.scalarLat _ a ∧
        (u.audio G).test L s.f (s.phase j) U a s.v.val q ≤ 2*a*(b+ε) := by
  have bp : 0 ≤ b := by
    obtain ⟨n,_,z⟩ := remote.exists
    exact (gap_nonneg ..).trans z
  let S : Set ℤ := {k | s.tone k = 1 ∧
    gap ((u.audio G).stash L s.b (s.pitch k) r) U ≤ b ∧
    u.Live (s.pitch k) ∧ Apart s.f (s.b.tile (s.pitch k) (1 : E.G))}
  have often : ∃ᶠ k in atTop, k ∈ S := by
    refine Frequently.filter_mono ?_ top
    rw [frequently_map]
    exact (remote.and_eventually (((pitch_top s).comp top).eventually
      (u.high.and (Apart.right ..)))).mono fun n h => ⟨tone n,h.1.2,h.2⟩
  let δ := ε/3
  have dp : 0 < δ := by unfold δ; positivity
  have wp : 0 < w := (L).pos
  let τ := a*δ/w
  have tp : 0 < τ := div_pos (mul_pos ha dp) wp
  obtain ⟨t,fine⟩ := Song.fine simple dp
  have cool : Tendsto (fun T : ℝ => w*((T/a)⁻¹ / H.D.radius u.s)) atTop (nhds 0) := by
    simpa using ((tendsto_id.atTop_div_const ha).inv_tendsto_atTop.div_const
      (H.D.radius u.s)).const_mul w
  filter_upwards [cool.eventually (ge_mem_nhds dp),eventually_ge_atTop u.t] with T price hi
  let c := T/a
  have cp := div_pos (u.time.trans_le hi) ha
  obtain ⟨lead,l⟩ := get_lead p (u.band r s.x).S
  let d := min ((s.request t).rate p/2) (lead/c)
  have small : d ≤ (s.request t).rate p/2 := min_le_left ..
  have safe : c*d ≤ lead := (le_div_iff₀' cp).mp (min_le_right ..)
  obtain ⟨D,fit⟩ := Dome.find (p := p.val) setup.chambers j
    (show 0 < d from lt_min (half_pos fine.rate) (div_pos l.1 cp)) tp ha often
  have sec := setup.sector s.v
  obtain ⟨y,recp⟩ := antenna u r s setup.air setup.lit sec
    (setup.line p) mon D cp l safe
  have stage := ride F D s G sec (setup.line p) setup.flow setup.joint setup.sub fine
    ((fit.slope.trans small).trans (half_le_self fine.rate.le)) recp.res
  have center : Rise D s t D.J.center (s.phase j) :=
    ⟨_,fit.center.mono small,rfl⟩
  have calc' := concert L G sec D.harm D.pos recp.reg recp.volume stage center
    cp u.pos price dp.le U s.f bp tp.le
  rw [fit.peak] at calc'
  dsimp only
  obtain ⟨q,cq,lo,up,z⟩ := calc' (by
    filter_upwards [fit.access] with n acc
    rcases acc with low | ⟨k,⟨one,gap,live,apart⟩,touch⟩
    · exact Or.inl low
    refine Or.inr ⟨_,_,⟨k,touch.mono small,?_⟩,apart,u.seed_norm live r,gap,
      recp.remote mon cp touch one live⟩
    rw [Song.phase,one])
  refine ⟨_,q,gas G sec _ (recp.reg _) (recp.volume D.J.center),
    recp.receive mon fit.center hi ?_,cq,lo,up,z.trans ?_⟩
  · rw [fit.peak]
    exact div_mul_cancel₀ _ ha.ne'
  · change 2*a*(b+2*δ) + w*(2*(a*δ/w)) ≤ _
    rw [mul_left_comm w, mul_div_cancel₀ _ wp.ne']
    dsimp only [δ]
    exact le_of_eq (by ring)

lemma pinpoint [∀ p, IsAlgClosed (field p)]
    (setup : StageSet F G H m) :
    u.Spot G L := by
  rintro ⟨p,v⟩ mon g jump b y f short _ step size
  obtain ⟨j,eq⟩ : ∃ j : ℤ, v.val.arFrob ℚ ^ j = g := by
    rcases jump with rfl | rfl
    · exact ⟨0,zpow_zero _⟩
    · exact ⟨-1,zpow_neg_one _⟩
  let s : Song E p := ⟨v,y-j*log p.val,b,f⟩
  have pk : s.pitch j = y := sub_add_cancel ..
  have tk : s.tone j = g := eq
  have simple : s.Simple w := by
    have ram := mon.1.unram
    rw [FinPlace.ramIdx_rat] at ram
    refine ⟨ram,step,short.le,?_⟩
    rw [← s.mass_phase j,Song.phase,pk,tk]
    exact size
  obtain ⟨seq,top,tone⟩ := sequence s
  refine ⟨_,(pitch_top s).comp top,?_⟩
  dsimp only
  intro r a ha U _ p remote ε ep
  have z := tent u setup s simple mon j top tone r a ha U remote ep
  rw [Song.phase,pk,tk] at z
  exact z

end Roll
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
