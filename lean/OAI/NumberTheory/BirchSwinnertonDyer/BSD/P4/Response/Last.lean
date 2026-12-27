module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Response.Game
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Supplies.Supply

/-!
# Obtaining ordinary seeds

The reading construction returned a seed after repetition and in the
error quotient, for each game. Starting on an ordinary light plot,
we supply the game in bumped degree. The whole construction gave a
seed on the bumped dual unary glass itself (the repeats only entered
internally through a detour). The bump here agrees strictly on scale,
twists and windows; for the integral readings we need agreement only
in the form of a liftable comparison.

This puts us in exactly the situation of Germ's mist retract and high
criterion `Supplies.of_high`. Thus the descent and adjustment to endpoint
conventions are automatic. We conclude with the seed offer thanks to
the pair and edge hypotheses. The block supply always allows the required
configurations: use the drilled forest to get a trio and hence two spare axes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Response
open P2 Log Short Germ

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
variable {α : Type} {b : Budget α} {B : α → AxBlock ℝ Unit}
  {w : α → Wrd Unit} (p : Boot C b B w)

variable (x : OTb b Unit)

local notation "bump" => b.linLe_bump
local notation "σ" => durPull Prod.fst bump

def bumped :=
  ((unaryInstrument (p.pull Prod.fst bump)).glass (x.reindex Prod.fst (bump).lin)).map hazy

lemma bumped_rig (s : Span b.u) :
    ((bumped p x).rig (σ s)).LIso (p.rig x s).misty (.refl _) := by
  have := (p.lIso_pull Prod.fst bump x s).hazy
  erw [Functor.mapIso_refl] at this
  exact this.symm

lemma cert_bumped {s m l : Span b.u} (sm : s ≤ m) (ml : m ≤ l)
    (mono : IsSplitMono (Germ.read R B w x l))
    (seed : (bumped p x).Seed (show σ s ≤ σ m from fun i => sm i.1) (σ l)) :
    Nonempty (Cert p 0 x s m l) := by
  obtain ⟨r,ret,short,lift⟩ := seed
  exact of_retract_mist sm ml mono r ret short
    (lift.replace (bumped_rig ..) (bumped_rig ..))

namespace Run

variable (s : Run b.u)

lemma margin_lo (i) : (s.c.dual i).margin Letter.lo () = -s.c.unit i := by
  simp [Response.Scale.dual, Double.minus, Letter.lo, Letter.loInt, Letter.minus]

lemma margin_hi (i) : (s.c.dual i).margin Letter.hi () = -s.c.unit i := by
  simp [Response.Scale.dual, Double.minus, Letter.hi, Letter.hiInt, Letter.minus]

lemma epi_mid (r : 1 ≤ s.r) {x : OTb b Unit}
    (wide : s.height + s.long'.val ≤ x.width ()) :
    Epi (Germ.read R B s.c.dual x s.mid) := by
  refine read_epi R B (fun i => ?_)
  rw [s.margin_lo, ← sub_eq_add_neg]
  refine le_sub_iff_add_le.mpr (le_trans ?_ (wide i))
  have m := s.mid_long' i
  have h : s.c.unit i ≤ s.height i :=
    (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right r (s.c.unit_nonneg i))
  exact (add_le_add m h).trans_eq (add_comm ..)

def Wins (q : Boot C b B s.c.dual) : Prop :=
  (bumped q (iheft () s.height)).Seed
    (show σ s.short ≤ σ s.mid from fun i => s.short_mid i.1) (σ s.long)

lemma high (r : 1 ≤ s.r) (q : Boot C b B s.c.dual)
    {J A : ℝ} (hJ : s.K + s.g ≤ J) (hA : A ≤ s.r)
    (win : s.Wins q) :
    High q s.c (-J) J A := by
  have reach : s.height ≤ s.long.val :=
    s.c.times.monotone' (by linarith [s.current,s.K_nn])
  refine ⟨s.height,s.short,s.mid,s.long,s.c.times.monotone' hA,fun i => ?_, fun i => ?_,
    fun i => ?_, cert_bumped q _ s.short_mid s.mid_long (heft_split R B ?_ ?_) win⟩
  · change s.r * Real.exp (s.c i) + _ ≤ _
    rw [← add_mul]
    exact s.c.times.monotone' (by linarith) i
  · change _ ≤ s.r * Real.exp (s.c i) + _
    rw [← add_mul]
    exact s.c.times.monotone' (by linarith [s.g_nn]) i
  · change s.r * Real.exp (s.c i) + _ ≤ _
    rw [← add_mul]
    exact s.c.times.monotone' (by linarith [s.current,s.K_nn]) i
  · intro i
    rw [s.margin_lo,neg_neg]
    exact (one_mul _).symm.trans_le (s.c.times.monotone' r i)
  · intro i
    rw [s.margin_hi, ← sub_eq_add_neg]
    exact le_trans (sub_le_self _ (s.c.unit_nonneg i)) (reach i)

end Run

/-- For the reduction we fix an edge/pad and bounds on price and
edge endpoint once and for all. -/
lemma Return.finish (C : Catalog R M n) (f : Return)
    (U : AxBlock ℝ Unit → Prop) (hU : ∀ X, U X → M.Allows X)
    (p K : ℝ) (hp : 0 ≤ p) (hK : 0 ≤ K)
    (go : ∀ {α : Type} (b : Budget α), b.Light →
      ∀ B, (∀ i, U (B i)) →
      ∀ s : Run b.u, s.toReturn = f → s.p = p → s.K = K → 1 ≤ s.r →
      ∀ q : Boot C b B s.c.dual, s.Wins q) :
    ∃ g, 2 ≤ g ∧ Offers R U Double.minus 0 g := by
  refine ⟨max (K + f.g) 2, le_max_right .., Supplies.of_high ?_⟩
  intro α b B hb hB c hc
  let c' : Scale b.u := ⟨c,hc⟩
  have q : Boot C b B c'.dual :=
    c'.fixed_dual.boot C b (fun i => hU _ (hB i))
  refine ⟨_,_,C,q,fun A _ => ?_⟩
  obtain ⟨z,hf,hp,hK,hr⟩ := f.schedule p K (max 1 A) hp hK
  let s : Run b.u := ⟨z,c'⟩
  have h : 1 ≤ s.r := le_trans (le_max_left ..) hr
  exact s.high h q
    ((add_le_add hK.le (congrArg Return.g hf).le).trans (le_max_left ..))
    ((le_max_right ..).trans hr) (go b hb B hB s hf hp hK h q)

end BSD.P4.Response

namespace BSD.P4.Response
open P2 Log Short Germ _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {α : Type} {b : Budget α} {R : Realization}

lemma Scale.upper {u : α → ℝ} (c : Scale u) {x y z : ℝ} (h : x + y ≤ z) (i) :
    c.times x i + y * Real.exp (c i) ≤ c.times z i :=
  ((add_mul ..).symm).trans_le (c.times.monotone' h i)

lemma Scale.lower {u : α → ℝ} (c : Scale u) {x y z : ℝ} (h : z ≤ x + y) (i) :
    c.times z i ≤ c.times x i + y * Real.exp (c i) :=
  (c.times.monotone' h i).trans_eq (add_mul ..)

namespace Game
variable (g : Game R b)

lemma positive_range : Range (2-g.e.η) (2+g.e.η) g.c g.v₀ g.coin g.P g.P where
  sm := g.coin_le.trans g.H_P
  ml := le_rfl
  short i := (g.small_coin i).trans (g.c.lower (by unfold Chord.v₀ Chord.η; linarith [g.e.m_pos]) i)
  detect := g.c.upper (by unfold Chord.v₀ Chord.η; linarith [g.tall,g.e.m_pos])
  bound := ⟨_,fun _ => le_rfl⟩

lemma extension_range : Range (2-g.e.η) (2+g.e.η) g.c g.retHeight g.P' g.P (g.P + g.P') where
  sm := g.c.span_le (by linarith [g.e.m_pos])
  ml := le_self_add
  short := g.c.lower (by unfold Schedule.v Chord.η; linarith [g.e.m_pos])
  detect := g.c.upper (by unfold Schedule.v Chord.η; linarith [g.e.m_pos])
  bound := ⟨_,fun i => (add_mul g.L (g.L - g.e.m) (Real.exp (g.c i))).symm.le⟩

end Game

variable {M : ModelPlan} {I : Type}

lemma cabin_restrict (F : M.Forest)
    {A B : α → AxBlock ℝ I} {Y D}
    (cab : Cabin (F.plan M) B Y A D) :
    Cabin M B Y A D :=
  ⟨fun i => F.allows (cab.allowsB i), fun i => F.allows (cab.allowsY i),
    fun i => F.allows (cab.allowsA i), fun i => F.allows (cab.allowsD i),
    cab.foyer,cab.shrink,cab.sub⟩

lemma space_restrict (F : M.Forest) {B : α → AxBlock ℝ I} {Y}
    (s : Space (F.plan M) B Y) :
    Space M B Y :=
  let ⟨_,_,c⟩ := s
  ⟨_,_,cabin_restrict F c⟩

variable [R.World] {n : ℕ∞} (C : Catalog R M n) (F : M.Forest)

abbrev PairSupply (R : Realization) [R.World] {M : ModelPlan} (F : M.Forest) (e : Chord) :=
  Supplies R (F.plan M).Allows (Double.Y ()) (fun _ => 0) (2-e.η) (2+e.η)

lemma Game.pair_cert (g : Game R b) (pos : PairSupply R F g.e)
    {Y} (hY : ∀ i, (F.plan M).Allows (Y i))
    {v s m l} (r : Range (2-g.e.η) (2+g.e.η) g.c v s m l)
    (q : Boot C b.bump Y g.spareWord.word) :
    Nonempty (Cert q g.spareWord.baton (iheft () v) s m l) :=
  Supplies.iff_zero.mp pos g.lightPlot.bump hY g.c.lin r g.c.fixed_positive C q

/-- Play the game at an allowed wall. For edge and pair supplies we
use the drilled forest, allowing also the two spare axes. -/
lemma Game.play (g : Game R b)
    (pos : PairSupply R F.drill g.e)
    (edge : g.e.Seeds C (F.drill.plan M).Allows g.e.v₀ g.K)
    {B} (hB : ∀ i, (F.plan M).Allows (B i))
    (q : Boot C b.bump B g.c.dual) :
    (((unaryInstrument q).glass g.lo).map hazy).Seed g.short_mid g.long := by
  choose A Y W trio using fun i => F.trio (P:=M) (hB i) ()
  obtain ⟨D,cab,space⟩ := cabin_trio trio
  have cb := cabin_restrict _ cab
  have hw i := (trio i).allowsZ
  have bw := g.spareWord.boot C (fun i => F.drill.allows (hw i))
  exact g.win C cb (space_restrict _ space)
    ⟨bw, (g.pair_cert C _ pos hw g.extension_range bw).map (fun z => z.ticket)⟩
    (g.pair_cert C _ pos cab.allowsY g.positive_range _)
    (g.epi_mid g.one_le g.hi_width.ge)
    (edge g.r g.large g.lightPlot.bump cab.allowsD cb.allowsD _ _ _ _ _ rfl rfl rfl)
    q

lemma Run.play (s : Run b.u) (hr : 2 ≤ s.p) (hb : b.Light)
    (pos : PairSupply R F.drill s.e)
    (edge : s.e.Seeds C (F.drill.plan M).Allows s.e.v₀ s.K)
    {B} (hB : ∀ i, (F.plan M).Allows (B i))
    (q : Boot C b B s.c.dual) :
    s.Wins q := by
  have lin : Lin (rate₀ b) (s.c ∘ Prod.fst) := s.c.lin.comp Prod.fst
  let g : Game R b :=
    ⟨⟨s.toSchedule,⟨_,lin.mono b.linLe_bump.lin⟩⟩,hb,lin,hr⟩
  exact g.play C F pos edge (B:=B ∘ Prod.fst) (fun i => hB i.1)
    (q.pull Prod.fst b.linLe_bump)

lemma offers_of_pair
    (pos : ∀ e, PairSupply R F.drill e)
    (edge : ∀ e : Chord, ∃ K, 0 ≤ K ∧ e.Seeds C (F.drill.plan M).Allows e.v₀ K) :
    ∃ g, 2 ≤ g ∧ Offers R (F.plan M).Allows Double.minus 0 g := by
  obtain ⟨f,_⟩ := (Classical.ofNonempty : Chord).returns
  obtain ⟨K,hK,seed⟩ := edge f.e
  refine f.finish C _ (fun _ => F.allows) 2 K (by norm_num) hK ?_
  rintro α b hb B hB s rfl hp rfl _
  exact s.play C F hp.ge hb (pos _) seed hB

end BSD.P4.Response

end OAI.NumberTheory.BirchSwinnertonDyer
