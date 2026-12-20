module
public import OAI.NumberTheory.BSD.C07.Melt.Tinder
public import OAI.NumberTheory.BSD.C07.Pair.Rooting.API
public import OAI.NumberTheory.BSD.C07.Melt.Rank.Spec

import OAI.NumberTheory.BSD.C07.Melt.Branch
import OAI.NumberTheory.BSD.C07.Melt.Lift
import OAI.NumberTheory.BSD.C07.Melt.Frost
import OAI.NumberTheory.BSD.C04.Slot.Point
import OAI.NumberTheory.BSD.C14.Box.Point
import OAI.NumberTheory.ShaFiniteness.Flags.Push
import OAI.NumberTheory.BSD.C07.Pair.Mass

/-!
# Firepower of a ranked recipe

A wing of such a recipe pays against any remembered (lifted rooted) event.
It thereby adjoins to any existing specializing distributive lattice
of such events containing slot cuts (as usual, legal levels, good point).

In particular it works with just slot cuts as input; we get a single
well-behaved trial, with exact specialization on the nose.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07.Trial
open AC

section
namespace Thermos

variable [RFClosed] {S : ArithSys} {E : Geo} {ι : Type} [Finite ι]
    (T : Thermos S E ι) {m : PktMode} {c K : ℝ}

abbrev Seed (a B w) (i : ι) (x : (T.Y a B w).DCut) : Prop :=
  T.marks.Rooted S.A.genPoint B w i a x

variable {T}

private theorem Valid.sprout [RootRatioAPI] (h : T.Valid m c K)
    {a : ι → ℚ} (ha : ∀ j, 0 < a j) (B : Box) (w : ℝ) (i : ι)
    (z : (b : ι → ℚ) → Bool → (T.Y b B w).DCut)
    (panel : ∀ (b : ι → ℚ) (hb : ∀ j, 0 < b j) σ, (h.panel hb B w i).Stable (z b σ))
    (band : ∀ b : ι → ℚ, (∀ j, 0 < b j) → ∀ σ, BandStable B ((T.X b).slotCut B w) (z b σ))
    (mark : ∀ b b' : ι → ℚ, (∀ j, 0 < b j) → (∀ j, 0 < b' j) → ∀ s σ,
      ((T.mark i s b b').slot B w).fiber.dmap (z b' σ) ≤ z b σ)
    (r : ℝ)
    (sum : ∀ b : ι → ℚ, (∀ j, 0 < b j) → ∑ σ, len (z b σ) = total (T.Y b B w).DCut * r) :
    ∀ σ, T.Seed a B w i (z a σ) := by
  have hc (σ) : T.marks.Coherent S.A.genPoint B w i a (z · σ) :=
    fun b b' hb hb' s => mark b b' (hb.pos ha) (hb'.pos ha) s σ
  intro σ
  have hm {b} (hb : RootLive i a b) :
      (len (z b σ) + len (z b (!σ))) / b i =
      (c * widthMinor a i * B.m) * r := by
    have eq : len (z b σ) + len (z b (!σ)) = ∑ τ, len (z b τ) := by
      rw [Fintype.sum_bool]
      cases σ
      · exact add_comm ..
      · rfl
    have rank : total (T.Y b B w).DCut = c * widthMinor a i * B.m * b i := by
      rw [DCut.total_dcut]
      exact hb.rank h.pkt.toBase ha B w
    rw [eq, sum b (hb.pos ha), rank, mul_right_comm _ _ r,
      mul_div_cancel_right₀ _ (Rat.cast_pos.mpr hb.2).ne']
  exact ⟨(z · σ), rfl, {
    coherent := hc σ
    panel hb := panel _ (hb.pos ha) σ
    band hb := band _ (hb.pos ha) σ
    ratio := (hc σ).ratio (hc (!σ)) h.pkt.toBase h.marks ha
      (fun hb hb' => (hm hb).trans (hm hb').symm)
  }⟩

end Thermos
end

theorem dspec_scales {A : AC} [A.Tensor] (P : A.Point) (X : A.Bundle) :
    Scales (P.dspec X) 1 :=
  ⟨P.dspec_mono _, fun x => by rw [P.len_dspec, one_mul], P.dspec_bot _, P.dspec_top _⟩

theorem slot_base {A : AC} [A.Tensor] {pr : Set Nat.Primes} {X : RDiag A pr}
    {V : PlaceEnv A pr} {P : A.Point} [SlotAPI]
    (hx : X.Pre V) (hp : P.Good V.place) (B w) :
    FlatSpec (P.dspec _) (X.slotCut B w '' Set.Iic B) :=
  slot_flat (dspec_scales P _) (hx.boxLaw ..) (hx.boxLaw_dspec hp ..) (fun _ _ => rfl)

theorem FlatSpec.bandStable {L M : Type*} [RankLat L] [RankLat M]
    {B : Box} {slot : Box → L} {s : Set L} {f : L → M} {x}
    (h : FlatSpec f s) (box : BoxLaw B slot) (hs : ∀ b ≤ B, slot b ∈ s)
    (hx : x ∈ s) :
    BandStable B slot x := by
  intro l r hlr
  rw [← h.distrib (.base hx) (.base (hs l hlr.left_le)) (.base (hs r hlr.right_le)),
    (hlr.isCompl box).sup_eq_top, inf_top_eq]

open MeasureTheory in
def pulseRate (d : Dial) (B : Box) (e : Option ℝ) : ℝ :=
  (2 * ∫ z, d.pulse e z ∂B.vol) / B.m

variable [RFClosed] {ι : Type} [Finite ι] {S : ArithSys} {E : Geo}
    {d : Dial} {T : Thermos S E ι} {R : Recipe S E d}
    {X : RDiag S.A (goodPrimes E)}

structure Recipe.Light (R : Recipe S E d) : Prop where
  valid : R.Valid
  ranked : R.Ranked

namespace Nook

variable (n : Nook T R X)

def memory (B w) : Set (X.slot B w).DCut :=
  n.push B w '' {y | T.Seed n.a B w n.i y}

structure Power (m : PktMode) (c K : ℝ) : Prop extends n.Basic m c K where
  ranked : R.Ranked

namespace Power

variable {n} {m : PktMode} {c K : ℝ}
    (h : n.Power m c K)
include h

variable [SlotAPI] {B : Box} {w : ℝ}

theorem recall [RootRatioAPI] {x} (hx : Gen (n.memory B w) x) : x ∈ n.memory B w := by
  have hc := h.therm.pkt.toBase
  have hp := S.A.genPoint_good (S.goodEnv E).place
  have emb := n.push_embed B w
  induction hx with
  | bot => exact ⟨_, Marks.Rooted.bot, emb.toGrade.bot⟩
  | top => exact ⟨_, Marks.Rooted.top hc h.pos hp, emb.top⟩
  | base hx => exact hx
  | inf _ _ ih jh =>
    obtain ⟨_, hy, rfl⟩ := ih
    obtain ⟨_, hz, rfl⟩ := jh
    exact ⟨_, Marks.Rooted.inf hy hz hc h.therm.marks h.pos hp, emb.inf ..⟩
  | sup _ _ ih jh =>
    obtain ⟨_, hy, rfl⟩ := ih
    obtain ⟨_, hz, rfl⟩ := jh
    exact ⟨_, Marks.Rooted.sup hy hz hc h.therm.marks h.pos hp, emb.sup ..⟩

theorem slot {b} (hb : b ≤ B) (w) : X.slotCut B w b ∈ n.memory B w :=
  ⟨_, Marks.Rooted.slot h.therm.pkt.toBase h.pos (S.A.genPoint_good _) hb, n.push_slot B w hb⟩

omit [SlotAPI] in
theorem insulates [Horiz.PktPanelAPI] [LocalPanel.TensorAPI] (B w) :
    (∀ g r, Insulates (n.memory B w) (n.vp B w g r)) ∧
    (∀ g r, Insulates (n.memory B w) (n.hp B w g r)) := by
  apply h.toBasic.insulation
  rintro _ ⟨_, hy, rfl⟩
  exact ⟨_, Marks.Rooted.panel hy (h.pos n.i), rfl⟩

variable [BoardAPI] {P : S.A.Point}

theorem paysAt (hp : P.Good (S.goodEnv E).place) {e} (he : d.Legal B e)
    {x} (hx : x ∈ n.memory B w) (q : Fin 4) :
    Pays B (fun b => P.dspec _ (X.slotCut B w b)) d e
      (fun σ => n.wingAt B w P e (q,σ)) (P.dspec _ x) := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hr := Marks.Rooted.dspec hy h.therm.pkt.toBase h.pos hp
  have hb := hr.band (h.pos n.i)
  rw [n.dspec_push]
  have emb := n.pushAt_embed B w P
  refine Pays.intro_amp (((T.pre n.a).boxLaw_dspec hp B w).mass hb)
    h.recipe.rank_fuel_pos.le ?_ ?_
  · intro b hle
    rw [← n.push_slot B w hle, n.dspec_push, ← emb.inf, emb.len_eq]
  · simp only [pushAt, Point.hoist, wingAt, ← Point.tug_inf, Point.len_tug, h.recipe.rank_fuel]
    exact h.ranked.sum h.therm h.pos h.val hp he hr n.τ q

theorem pays {e} (he : d.Legal B e) {x} (hx : x ∈ n.memory B w) (q : Fin 4) :
    Pays B (X.slotCut B w) d e (fun σ => n.wing B w e (q,σ)) x :=
  h.paysAt (S.A.genPoint_good _) he hx q

theorem roll (w) : Roll X w d (fun B => n.wing B w) where
  single he := pays_single (fun _ hb => (h.pre.boxLaw ..).boxMass_slot hb)
    (fun _ hb => h.pays (Dial.legal_some.mpr he) (h.slot hb w))
  res hb e k := h.toBasic.wing_res hb w e k

open MeasureTheory in
theorem sum {e} (he : d.Legal B e) (w q) :
    ∑ σ, len (n.wing B w e (q,σ)) =
    total (X.slot B w).DCut * pulseRate d B e := by
  have ht : ⊤ ∈ n.memory B w := (h.pre.boxLaw ..).self ▸ h.slot (B := B) le_rfl w
  have eq := (h.pays he ht q).sum
  simp only [top_inf_eq] at eq
  rw [eq, (h.pre.boxLaw ..).boxMass_top, integral_smul_measure, ENNReal.toReal_ofReal
    (div_nonneg (total_nonneg _) B.m_pos.le), smul_eq_mul, pulseRate, mul_left_comm,
    div_mul_eq_mul_div, mul_div_assoc]

variable [RootRatioAPI]

theorem ready (hp : P.Good (S.goodEnv E).place)
    {s} (hs : s ⊆ n.memory B w) :
    Ready B (X.slotCut B w) (fun b => P.dspec _ (X.slotCut B w b)) (P.dspec _)
      s d (n.wing B w) (n.wingAt B w P) where
  le he := h.toBasic.dspec_wing_le w hp he
  pay he q _ hx := h.pays he (h.recall (hx.mono hs)) q
  pay' he q _ hx := h.paysAt hp he (h.recall (hx.mono hs)) q
  chain := n.chain B w
  split k := by
    obtain ⟨p,p',y,no,hy,hn,st⟩ := n.branch B w P k
    refine ⟨p,p',y,no,hy,hn,?_⟩
    intro x hx
    obtain ⟨_,_,rfl⟩ := hs hx
    exact st _

private theorem solo (hp : P.Good (S.goodEnv E).place) (B w) :
    FlatSpec (P.dspec _) (X.slotCut B w '' Set.Iic B ∪ levels B d (n.wing B w)) ∧
    ∀ e, d.Legal B e → ∀ k, P.dspec _ (n.wing B w e k) = n.wingAt B w P e k := by
  refine (h.ready hp (Set.Subset.refl (n.memory B w))).adjoin
    (dspec_scales P _) (fun _ _ => rfl) ?_
    (fun b hb => .base ⟨b,hb,rfl⟩) (slot_base h.pre hp B w)
  rintro _ ⟨_,hb,rfl⟩
  exact h.slot hb w

theorem armor [BarePlace.EvalGap] (hK : X.DegreeBound K) :
    n.Armor m c K :=
  h.toBasic.armor_of_exact hK (fun hp _ _ he w => (h.solo hp _ w).2 _ he)

theorem band {e} (he : d.Legal B e) (w k) :
    BandStable B (X.slotCut B w) (n.wing B w e k) :=
  (h.solo (S.A.genPoint_good _) B w).1.bandStable (h.pre.boxLaw ..)
    (fun b hb => .inl ⟨b,hb,rfl⟩) (.inr (mem_levels he k))

end Power
end Nook

variable {κ : Type} [Finite κ] {U : Thermos S E κ} {p : Plug ι κ} {m : PktMode} {c K : ℝ}

namespace Ice

/-- A flame burns on a new axis thawed from the ice. -/
structure Flame (R : Recipe S E d) (ice : Ice T U p d.aq R.fuel) (K : ℝ) : Prop where
  light : R.Light
  valid : ice.Valid
  full : ∃ c, U.Valid .full c K

namespace Flame
variable {ice : Ice T U p d.aq R.fuel} (f : ice.Flame R K)

def norm : ℝ := f.full.choose

theorem therm : U.Valid .full f.norm K := f.full.choose_spec

theorem power {a} (ha : ∀ j, 0 < a j) (τ) :
    (ice.nook R τ a).Power .full f.norm K :=
  ⟨ice.nook_basic f.therm f.light.valid ha τ, f.light.ranked⟩

variable [RootRatioAPI] [BoardAPI] [SlotAPI] [LocalPanel.TensorAPI]
include f

theorem seed (ht : T.Valid m c K)
    {a} (ha : ∀ j, 0 < a j) {B e} (he : d.Legal B e)
    (τ w i k) :
    T.Seed a B w i (ice.wing R τ a B w e k) := by
  obtain ⟨q,σ⟩ := k
  exact ht.sprout ha B w i (fun b s => ice.wing R τ b B w e (q,s))
    (fun _ hb _ => f.valid.stable_wing R τ f.therm hb ht B w i e _)
    (fun _ hb _ => (f.power hb τ).band he w _)
    (fun _ _ hb hb' _ _ => f.valid.mark_wing R τ f.therm hb hb' ..)
    (pulseRate d B e)
    (fun _ hb => (f.power hb τ).sum he w q) σ

end Flame
end Ice

/-! ## Two-trial laws -/

section
variable {L : Type*} [RankLat L] {B : Box} {d' : Dial} {slot : Box → L} {e e' : ℝ}
    {x y : Sig → L}

omit [RFClosed] in
private theorem pair_aux {z : Sig → Sig → ℝ}
    (h : Single B slot d' e' y)
    (pay : ∀ k' q, Pays B slot d e (fun σ => x (q,σ)) (y k'))
    (eqs : PairEq d e d' e' (total L / B.m) B z)
    (le : ∀ k k', z k k' ≤ len (x k ⊓ y k')) :
    PairEq d e d' e' (total L / B.m) B (fun k k' => len (x k ⊓ y k')) :=
  (pair_of_le h pay ⟨_, eqs.swap, fun k' k => by rw [inf_comm]; exact le ..⟩).swap.congr_m
    (fun _ _ => congrArg len (inf_comm ..))
end

namespace Nook.Power
variable {n : Nook T R X}
    (h : n.Power m c K)
    {d' : Dial} {R' : Recipe S E d'}
    {ice : Ice T U p d'.aq R'.fuel} (f : ice.Flame R' K)
    {B : Box}

variable [RootRatioAPI] [BoardAPI] [SlotAPI] [LocalPanel.TensorAPI]
include h f

theorem peer_memory {e'} (he' : d'.Legal B e') (τ' w k') :
    n.peer R' ice τ' B w e' k' ∈ n.memory B w :=
  ⟨_, f.seed h.therm h.pos he' τ' w n.i k', rfl⟩

omit [RootRatioAPI] [LocalPanel.TensorAPI] in
private theorem peer_roll (τ' w) :
    Roll X w d' (fun B => n.peer R' ice τ' B w) :=
  n.push_roll ((f.power h.pos τ').roll w)

private theorem joint (hp : R.Paired R')
    {e e'} (he : d.Good B e) (he' : d'.Good B e') (τ' w) :
    PairEq d e d' e' (total (X.slot B w).DCut / B.m) B
      (fun k k' => len (n.wing B w e k ⊓ n.peer R' ice τ' B w e' k')) := by
  obtain ⟨z, eqs, le⟩ := hp.lower f.therm (p.pos d'.aq_pos h.pos)
    (p.ne n.i) ((p.pad_emb ..).trans h.val) (p.pad_peg ..) he he' n.τ τ' w
  have ht : total (X.slot B w).DCut = total (R.X U (p.pad d'.aq n.a) B w ⊗ᵦ R'.fuel).DCut := by
    rw [DCut.total_dcut, DCut.total_dcut]
    exact ((n.slot B w).trans (thread ((ice.iso n.a).slot B w) R.fuel)).rank_eq
  rw [← ht] at eqs
  refine pair_aux ((h.peer_roll f τ' w).single he')
    (fun k' => h.pays (Dial.legal_some.mpr he)
      (h.peer_memory f (Dial.legal_some.mpr he') τ' w k')) eqs ?_
  intro k k'
  rw [n.peer_joint R' ice τ' B w f.valid h.pos]
  exact le k k'

theorem pair (hp : R.Paired R')
    {e e'} (he : d.Good B e) (he' : d'.Good B e') {b} (hb : b ≤ B) (τ' w) :
    PairEq d e d' e' (total (X.slot B w).DCut / B.m) b
      (fun k k' => len (X.slotCut B w b ⊓ (n.wing B w e k ⊓ n.peer R' ice τ' B w e' k'))) :=
  Roll.pair (z := fun B => n.wing B w) (z' := fun B => n.peer R' ice τ' B w)
    (h.roll w) (h.peer_roll f τ' w) h.pre he he' hb (fun a b => h.joint f hp a b τ' w)

end Nook.Power
end OAI.NumberTheory.BSD.C07.Trial
