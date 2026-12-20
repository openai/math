module
public import OAI.NumberTheory.EllipticRank.Oscillator.Kiln.Baste
public import OAI.NumberTheory.EllipticRank.Oscillator.Trial.Tally
public import OAI.NumberTheory.RankCircuits.Ramp.Brine

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}

namespace Console

open Arena.Pt HChannel

variable {n h : ℕˢ} [NeZero n] {x : Packet E ⟶ᵢ HZMod n} {p : ℝˢ}

/-- Run with height and description budgets. -/
structure Course (x : Packet E ⟶ᵢ HZMod n) (h : ℕˢ) : Prop extends Run x h where
  count : (h : ℝˢ) ≤ Q 600
  tall : Briefly h
  spanName : Briefly n
  read : Briefly x

namespace Course

theorem ferric (r : Course x h) : Ferric (expand x h) where
  count := by
    have b : 0 ≤ (h : ℝˢ) := by standardize; positivity
    rw [fin_card]; trop [r.count]
  idx := by brief [r.tall]
  alpha := by brief
  wire := by brief [r.spanName,r.read,r.tall]
  uniform := r.exp_uniform

theorem plays (r : Course x h) (b : Briefly p) : Playable (brine x p) := by
  apply playable; intro j hj
  rw [brine_val]
  exact salt_tuneful r.spanName r.log r.read (by brief [terse_tick hj,r.spanName])

variable [Oven V] {B : Obj.{0}}

theorem grain (r : Course x h) (c : Console E V)
    (m : Interior E h p) (b : Briefly p) {y : Packet E ⟶ᵢ B} {K : PipeKey E}
    (a : WideArrow y) (i : hIndep x y) (t : Tuneful K) (k : Keyed y K) :
    ((c.leaf (prod K (salt x (widthSD n p)))).d
      (c.leaf K + c.beam (crust x (lump E h p)))).val ≺ U^519 := by
  obtain ⟨l,u⟩ := m.window r.span
  obtain ⟨l',u'⟩ := lump_fit (p:=p) r.span (by trop) (by trop)
  exact c.baste r.spanName (by brief [r.tall]) (by brief [r.spanName]) r.read
    ⟨r.log,l,u,lump_dvd r.span,l',u'⟩ a i t k

/-- Baste models lane playback via digit reveal. -/
theorem foil (r : Course x h) (c : Console E V)
    (m : Middle E h p) (b : Briefly p) :
    c.Foil (expand x h) (notch E h p) (brine x p) := by
  have f := ((hSame_iff ..).mp (expand_same (x:=x) r.span)).1
  refine ⟨r.ferric, ⟨r.plays b, fun _ _ => by rw [brine_val]; exact (salt_keyed ..).of f⟩, ?_⟩
  intro C y K a i t k j hj
  rw [brine_val, ← c.beam_same (notch_crust r.span p j (by trop [stamp_bounds j]))]
  exact r.grain c (m.interior _) (by brief [terse_tick hj]) a (i.of f (.refl _)) t k

/-- Digit cost and motion estimates give a DialPair. -/
theorem tally (r : Course x h) (c : Console E V)
    {q δ : ℝˢ} (m : Middle E h p) (m' : Middle E h q)
    (b : Briefly p) (b' : Briefly q)
    (d : |p-q| ≤ 4*T) (snap : p-q-δ ≼ 1) :
    c.DialPair x (brine x p) (brine x q) (invoice E p h/2) (δ^2/2) := by
  refine ⟨by trop, HFin h, inferInstance, _, _, _, ?_,
    r.foil c m b, r.foil c m' b', ?_, (price_invoice E p).le, ?_⟩
  · exact (expand_same r.span).symm
  · rw [price_head E (by trop)]
    trop [invoice_head E (p:=p) (by trop)]
  · rw [price_stroke]
    trop [stroke_estimate (n:=h) E (by trop) (by trop) (by trop) (by trop) d,
      sq_sub_sq (p-q) δ]
