module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Upbeat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Mix

/-! Data for the comparison bound. -/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)


open Audit
variable [Venue B] {t} {F : t.Tune} {z : ℝ}

variable {ι : Type} [Fintype ι]

structure Concert (F : t.Tune) (ι : Type) [Fintype ι] where
  z : ℝ
  tune : Melodic F z
  X : t.Accent
  rules : X.Rules F
  T : ℝ
  time : 0 < T
  b : ℝ
  nonneg : 0 ≤ b
  base (I w) : 0 ≤ w → F b I w = ⊤
  I : Box L
  K : ι → Box L
  sub (i) : K i ≤ I
  mass : t.mass I = ∑ i, t.mass (K i)
  safe (i) : T ≤ (K i).lowerDepth t.p b
  chords : t.Chords
  plumb {w} : 0 ≤ w → Plumb (fun i => t.resG I (K i) w)
  split (s : Span B) {w} : s.r ∈ t.split → s.a ≤ s.b → 0 ≤ w →
    Plumb (fun i => s.red.map (t.res I (K i) w))
  V : ∀ i, (t.S (K i) 0).Cut
  rat : (t.S I 0).Rational (mix (fun i => t.resG I (K i) 0) V)
  d : ℝ
  pos : 0 < d
  n : ℕ
  last : z+t.mass I < n*d


namespace Concert
variable (c : Concert F ι) {a : ℝ}

abbrev m := t.mass c.I
abbrev W : ℝ := c.n*c.d
abbrev stage := t.S c.I c.W
abbrev room (i) := t.S (c.K i) c.W
abbrev bus (w i) := t.resG c.I (c.K i) w
abbrev mic (s : Span B) (w i) := s.red.map (t.res c.I (c.K i) w)
abbrev enter (i) := t.openSlot (c.K i) c.W
abbrev inlay (U : ∀ i, (t.S (c.K i) 0).Cut) := fun i => (c.enter i).push (U i)
abbrev onstage (x) := (t.openSlot c.I c.W).push x
abbrev root := mix (c.bus 0) c.V
abbrev all := c.onstage c.root
abbrev solo := c.inlay c.V

abbrev await (a : ℝ) : c.stage.Cut :=
  c.onstage (c.root ⊓ (t.signal c.I a).pull (play F a))

abbrev loud (i a) := slotNote F (c.K i) a
abbrev soft (i a) := c.X.dry F c.b a (c.K i) 0
abbrev wish := c.X.target F c.m c.d

lemma pm : 0 ≤ c.m := (t.mass_pos _).le
lemma pw : 0 ≤ c.W := (add_nonneg c.tune.pos c.pm).trans c.last.le

lemma lift (U) :
    c.onstage (mix (c.bus 0) U) = mix (c.bus c.W) (c.inlay U) := by
  rw [onstage,←mix_seq]
  refine Finset.sup_congr rfl (fun i _ => ?_)
  dsimp only [bus]
  rw [t.access_res c.chords (c.sub i) c.pw,Mor.seq_push]


lemma kept_i (i) (x) : rk ((c.enter i).push x) = rk x :=
  kept (t.access _ c.pw).monic _

lemma all_size : rk c.all = ∑ i, rk (c.V i) := by
  rw [kept (t.access _ c.pw).monic]
  exact (c.plumb le_rfl).size _

lemma await_base : c.await 0 = c.all := by
  have e : play F 0 = ⊤ := eq_of_le_of_rk_ge le_top (by rw [zero_rank,zero_rank])
  rw [await,e,Mor.pull_top,inf_top_eq]

lemma await_end : c.await c.W = ⊥ := by
  have l := c.tune.saved c.I c.W
  rw [c.tune.slot_short _ (lt_sub_iff_add_lt.mpr c.last)] at l
  rw [await,bot_unique l,inf_bot_eq,onstage,Mor.push_bot]

lemma envelope (a) :
    c.await a ≤ mix (c.bus c.W) (c.inlay (fun i => c.V i ⊓ c.loud i (a-c.m))) := by
  set r := a-c.m
  have e : mix (c.bus 0) (fun i => c.loud i r) = slotNote F c.I r := by
    apply eq_of_le_of_rk_ge (mix_le _ fun i => resonance_sub c.chords (play F) (c.sub i) r)
    rw [(c.plumb le_rfl).size,c.tune.slot_size,c.mass,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (c.tune.slot_size _ _).ge
  rw [←c.lift,←(c.plumb le_rfl).meet,e]
  exact Mor.push_mono _ (inf_le_inf le_rfl (c.tune.saved ..))


abbrev stand (u : ℝ) : Till c.stage :=
  ⟨t.T u,t.emit c.I c.W ≫ₐ t.edge u c.W,play F u⟩

lemma map_stand {u} (p : 0 ≤ u) (l : u ≤ c.W) :
    t.openSlot c.I c.W ≫ₐ (c.stand u).g = t.signal c.I u := by
  change _ ≫ₐ (t.S _ _).map _ (_ ≫ₐ _) = _
  rw [Bundle.map_seq,←Mor.seq_assoc]
  exact t.signal_pre _ p l

lemma spin {a u} (p : 0 ≤ a) (j : a ≤ u) (l : u ≤ c.W) :
    (c.stand u).next (c.await a) = c.await u := by
  have k : (t.signal c.I u).pull (c.stand u).y ≤ (t.signal c.I a).pull (play F a) := by
    rw [←t.signal_pre c.I p j,Mor.seq_pull (t.signal c.I u)]
    exact Mor.pull_mono _ (Mor.push_le_iff.mp (c.tune.law.pre p j).le)
  rw [Till.next,Till.demand,await,onstage,←Mor.push_inf_pull,←Mor.seq_pull,
      c.map_stand (p.trans j) l,inf_assoc,inf_of_le_right k]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Concert
