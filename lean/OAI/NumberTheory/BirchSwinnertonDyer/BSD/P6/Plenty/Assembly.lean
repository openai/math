module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Plenty
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Apex.Campaign
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Essential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Exception
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul.Fresh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Space.RankLattice
public import Mathlib.Order.Filter.Cocardinal


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
open _root_.CategoryTheory CategoryTheory P3.Vol P3.Germ Filter Set MeasureTheory
open scoped ENNReal

namespace Plenty

open P3 SharedCat
open Koszul Motion P4 P3.Mask

variable {C : Context} {s : Finset ℝ} {k : ℤ} {X : Aim C.R.W.arch k} (p : Plenty C s X)

local instance {I : Type} : CountableInterFilter (cocountable : Filter I) where
  countable_sInter_mem U hu h := by
    rw [mem_cocountable,compl_sInter,sUnion_image]
    exact hu.biUnion fun i hi => mem_cocountable.mp (h i hi)

local instance : (cocountable : Filter p.F).NeBot := by
  constructor
  intro e
  have : (∅ : Set p.F) ∈ cocountable := by rw [e]; simp
  rw [mem_cocountable,compl_empty,countable_univ_iff] at this
  exact p.many this

/-- Placement law. -/
public abbrev l (a : p.F) := Apex.law a.1

/-- Cocountable then a.e. placement. -/
public abbrev net := fiberFilter cocountable p.l

public theorem net_neBot : p.net.NeBot := by infer_instance

public abbrev arm (D : Disk) (i : p.Slot) : C.R.W.arch.Space := mark D (p.q i)
@[expose] public def family (D : Disk) (a : p.F) : C.R.W.arch.Space := essentialSup (p.l a) fun i => p.arm D ⟨a,i⟩
@[expose] public def Z (D : Disk) : C.R.W.arch.Space := essentialSup cocountable (p.family D)

@[expose] public def surviving (D : Disk) (i : p.Slot) : Prop :=
  p.arm D i ≤ p.family D i.1 ∧ p.family D i.1 ≤ p.Z D ∧ Apex.OnFloor i.1.1 i.2

lemma disjoint {a b : p.F} (h : a ≠ b) : Disjoint a.1 b.1 :=
  p.apart a.2 b.2 (fun e => h (Subtype.ext e))

public abbrev axes (a : p.F) := physical (C.model.spread a.1)

lemma apart_axes {a b : p.F} (h : a ≠ b) : Disjoint (p.axes a) (p.axes b) :=
  physical_disjoint ((p.zone a).spread_disjoint (p.zone b) (p.disjoint h))

lemma avoid {e : Set ℝ} (he : e.Countable) :
    ∀ᶠ a : p.F in cocountable, Disjoint (p.axes a) e := by
  have (x : ℝ) : ∀ᶠ a : p.F in cocountable, x ∉ p.axes a := by
    apply mem_cocountable.mpr
    simpa only [_root_.Set.compl_ofPred,not_not] using
      (Set.Subsingleton.countable (s := {a : p.F | x ∈ p.axes a})
        (fun _ ha _ hb => by_contra fun h => disjoint_left.mp (p.apart_axes h) ha hb))
  filter_upwards [(eventually_countable_ball he).mpr (fun x _ => this x)] with a ha
  exact disjoint_right.mpr ha

lemma survivors (D : Disk) : ∀ᶠ i in p.net, p.surviving D i :=
  eventually_fiberFilter.mpr <|
    (eventually_le_essentialSup (F := p.family D) (Ban.Space.dim_strictMono C.R.W.finite)).mono
      fun _ ha =>
        ((eventually_le_essentialSup (Ban.Space.dim_strictMono C.R.W.finite)).and (Apex.on_floor _)).mono
          fun _ hi => ⟨hi.1,ha,hi.2⟩

lemma Z_le {D : Disk} {V : C.R.W.arch.Space} (h : ∀ᶠ i in p.net, p.arm D i ≤ V) : p.Z D ≤ V := by
  have e : essentialSup p.net (p.arm D) = p.Z D :=
    essentialSup_fiberFilter (Ban.Space.dim_strictMono C.R.W.finite)
  rw [← e]
  exact essentialSup_le h

public lemma retained_family {D : Disk} (hd : 0 < D.r) (a : p.F) (e : Set ℝ)
    (ha : Disjoint (p.axes a) e) : TrekStable e (p.family D a) := by
  refine Apex.retains (p.size a) (ha.mono_left ?_) D.c (fun k => Desk.bump D k)
    (K := fun i => p.arm D ⟨a,i⟩) (p.batch a).walks
    (fun i => local_tests C.R.W.finite ((p.batch a).model i) hd)
  exact physical_mono (C.model.subset_spread _)

lemma retained {D : Disk} (hd : 0 < D.r) {e : Set ℝ} (he : e.Countable) :
    TrekStable e (p.Z D) :=
  essentialSup_induct (Ban.Space.dim_strictMono C.R.W.finite) (mask_join _ _)
    ((p.avoid he).mono fun a ha => p.retained_family hd a _ ha)

lemma frequent {D : Disk} (hp : p.Z D ≠ ⊥) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∃ᶠ i in p.net, c < (p.arm D i).rank := by
  by_contra! h
  apply hp
  rw [← le_bot_iff]
  apply p.Z_le

  obtain ⟨u,_,b,lim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ≥0∞)
  filter_upwards [eventually_countable_forall.mpr fun n => h _ (b n).1] with i hi
  rw [le_bot_iff, ← Ban.Space.rank_zero_iff]
  exact le_antisymm (ge_of_tendsto lim (.of_forall hi)) zero_le

/-- Dichotomy by rigidity. -/
public lemma dichotomy {D : Disk} (hd : 0 < D.r) (hp : p.Z D ≠ ⊥) : p.Z D = ⊤ := by
  obtain ⟨c,hc,h⟩ := p.frequent hp
  refine solid _ _ D hd (fun _ he => p.retained hd he) ⟨c,hc,fun e he => ?_⟩
  have off : ∀ᶠ i in p.net, Disjoint (p.axes i.1) e :=
    eventually_fiberFilter.mpr ((p.avoid he).mono fun _ ha => .of_forall fun _ => ha)
  obtain ⟨i,hi,s,di⟩ := (h.and_eventually ((p.survivors D).and off)).exists
  exact ⟨_,_,(p.batch i.1).model i.2, di, (p.batch i.1).supported i.2,
    s.1.trans s.2.1,hi⟩

def gain (V T : C.R.W.arch.Space) := (V ⊔ T).dim - V.dim

lemma gain_mono {V L : C.R.W.arch.Space} (h : V ≤ L) (T : C.R.W.arch.Space) : gain L T ≤ gain V T := by
  have d : (V ⊓ T).dim ≤ (L ⊓ T).dim :=
    Ban.Space.dim_mono C.R.W.finite (inf_le_inf_right _ h)
  unfold gain
  linarith [Ban.Space.dim_sup_add_dim_inf V T C.R.W.finite, Ban.Space.dim_sup_add_dim_inf L T C.R.W.finite]

def eligible (D : Disk) (t : Set p.F) (i : p.Slot) : Prop :=
  p.surviving D i ∧ i.1 ∉ t

lemma abundant (D : Disk) {t : Set p.F} (ht : t.Countable) :
    ∀ᶠ i in p.net, p.eligible D t i := by
  refine (p.survivors D).and (eventually_fiberFilter.mpr ?_)
  have : ∀ᶠ a in cocountable, a ∉ t := by
    change tᶜ ∈ cocountable
    simpa [mem_cocountable] using ht
  exact this.mono fun _ ha => .of_forall fun _ => ha

lemma pick (D : Disk) {t : Set p.F} (ht : t.Countable) (V : C.R.W.arch.Space) :
    ∃ i, p.eligible D t i ∧
      ∀ j, p.eligible D t j → gain V (p.arm D j) ≤ 2 * gain V (p.arm D i) := by
  let s := (fun i => gain V (p.arm D i)) '' {i | p.eligible D t i}
  have b : BddAbove s := by
    refine ⟨gain V ⊤,?_⟩
    rintro _ ⟨i,_,rfl⟩
    exact sub_le_sub_right (Ban.Space.dim_mono C.R.W.finite (sup_le_sup_left le_top _)) _
  have h j (hj : p.eligible D t j) : gain V (p.arm D j) ≤ sSup s :=
    le_csSup b ⟨j,hj,rfl⟩
  obtain ⟨i,hi⟩ := (p.abundant D ht).exists
  rcases le_or_gt (sSup s) 0 with he|he
  · refine ⟨i,hi,fun j hj => (h j hj).trans (he.trans ?_)⟩
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Ban.Space.dim_mono C.R.W.finite le_sup_left))
  · have n : s.Nonempty := ⟨_,i,hi,rfl⟩
    obtain ⟨_,⟨j,hj,rfl⟩,d⟩ := exists_lt_of_lt_csSup n (half_lt_self he)
    exact ⟨j,hj,fun l hl => (h l hl).trans (by linarith)⟩

/-- We can fix one sequence of kernels in distinct families for all
degrees, subdisks, precision filters and coefficient quotients under test.
Take at least half the possible dimension gain at each step (continue
making choices also if that gain becomes zero). -/
lemma greedy (D : Disk) :
    ∃ (g : ℕ → C.R.W.arch.Space) (t : ℕ → Set p.F) (i : ℕ → p.Slot),
      g 0 = ⊥ ∧ (∀ n, g (n+1) = g n ⊔ p.arm D (i n)) ∧
      (∀ n, p.eligible D (t n) (i n)) ∧
      (∀ n, t (n+1) = insert (i n).1 (t n)) ∧
      t 0 = ∅ ∧
      (∀ n j, p.eligible D (t n) j → gain (g n) (p.arm D j) ≤ 2 * gain (g n) (p.arm D (i n))) ∧
      p.Z D ≤ ⨆ n, g n := by
  let State := C.R.W.arch.Space × {t : Set p.F // t.Countable}
  choose f hf hf' using fun s : State => p.pick D s.2.2 s.1
  let next (s : State) : State :=
    ⟨s.1 ⊔ p.arm D (f s),
     insert (f s).1 s.2.1, s.2.2.insert _⟩
  let s : ℕ → State := Nat.rec ⟨⊥,∅,countable_empty⟩ (fun _ => next)
  let g n := (s n).1
  let L := ⨆ n, g n
  refine ⟨g,fun n => (s n).2.1,fun n => f (s n),rfl,fun _ => rfl,fun n => hf (s n),
          fun _ => rfl,rfl,fun n => hf' (s n),p.Z_le ?_⟩
  filter_upwards [eventually_countable_forall.mpr fun n => p.abundant D (s n).2.2] with j hj
  let T := p.arm D j
  change T ≤ L
  by_contra h
  have e : 0 < gain L T :=
    sub_pos.mpr (Ban.Space.dim_strictMono C.R.W.finite
      (lt_of_le_of_ne le_sup_left (fun q => h (sup_eq_left.mp q.symm))))
  have step (n : ℕ) : gain L T ≤ 2 * ((g (n+1)).dim - (g n).dim) :=
    (gain_mono (le_iSup g n) T).trans (hf' _ j (hj n))
  have total (n : ℕ) : n * gain L T ≤ 2 * ((g n).dim - (g 0).dim) := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      linarith [step n]
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * (L.dim - (g 0).dim) / gain L T)
  apply ((div_lt_iff₀ e).mp hn).not_ge
  exact (total n).trans (by linarith [show (g n).dim ≤ L.dim from Ban.Space.dim_mono C.R.W.finite (le_iSup g n)])


lemma commute {a b : Finset ℝ} (ha : C.Zone a) (hb : C.Zone b) (h : Disjoint a b) :
    CommuteAll (C.RS a : Set (End C.R.W.arch)) (C.RS b) :=
  fun _ hx _ hy => ha.RS_comm hb h hx hy

/-- Projected cycles are boundaries in growth germs on all stable
quotients, in all degrees tested by this target. -/
@[expose] public def Succeeds (C : Context) (X : Aim C.R.W.arch k) (D : Disk) : Prop :=
  ∀ j (hj : j+1 ≤ k) i (U : C.R.W.arch.Space),
    (∀ a, C.Zone a → Stabilizes (C.RS a) U) →
      ∃ hu : (X.target j hj).Supported (preserves U),
        (realize i D).Win ((X.target j hj).quotient hu)

public lemma win {D : Disk} (hd : 0 < D.r) (hp : p.Z D ≠ ⊥) :
    ∀ d ≤ D, Succeeds C X d := by
  obtain ⟨g,t,i,h0,hg,hi,ht,_,_,endgame⟩ := p.greedy D
  rw [p.dichotomy hd hp] at endgame
  intro d hsub j hj v U hU
  let V n := U ⊔ g n
  have h0' : V 0 = U := by simp [V,h0]
  have step' n : V (n+1) = V n ⊔ p.arm D (i n) := by simp [V,hg,sup_assoc]
  have acts (n : ℕ) : ∀ a ∉ t n, Stabilizes (C.RS (s ∪ a.1)) (V n) := by
    induction n with
    | zero => rw [h0']; exact fun _ _ => hU _ (p.home.union (p.zone _))
    | succ n ih =>
      rw [ht,step']
      intro a ha
      let b := (i n).1
      refine (ih a (fun h => ha (Or.inr h))).sup
        (stable C.R.W.finite _ _ _ ((p.batch b).supported _) ?_)
      refine commute (p.zone b) (p.home.union (p.zone a)) ?_
      exact Finset.disjoint_union_right.mpr
        ⟨p.off b,p.disjoint (fun h => ha (Or.inl h.symm))⟩
  have ready n := acts n _ (hi n).2
  rw [← h0']
  have sj := p.imp.target j hj
  have dj n : (X.target j hj).Supported (preserves (V n)) :=
    sj.tameMono ((ready n).mono (C.RS_mono Finset.subset_union_left))
  refine ⟨dj 0, Run.finish (flat v d) LengthInf.faithful C.R.W.finite.rank_ne_top V
    (monotone_nat_of_le_succ fun n => by rw [step']; exact le_sup_left)
    (top_unique (endgame.trans (iSup_mono fun _ => le_sup_right)))
    dj (monotone_nat_of_le_succ fun n => ?_)⟩
  let a := (i n).1
  have hq := (p.batch a).supported (i n).2
  obtain ⟨c,hc⟩ := (p.batch a).cert (i n).2
  exact step _ _ hsub C.R.W.finite _ _ _ _ (step' n) (c.cert j hj) _ _
    (hq.tameMono ((ready n).mono (C.RS_mono Finset.subset_union_right)))
    ((hc.cert j hj).tameMono (ready n))
    _ _ hq sj (commute (p.zone a) p.home (p.off a))


/-- Single-measure budget paid by a detector. -/
@[expose] public def bill (i : p.Slot) : Measure ℂ :=
  (permitted (p.q i).p).rank⁻¹ • curvature (p.q i)

/-- An allowed placement surviving simultaneously on all listed disks. -/
@[expose] public def Loyal (i : p.Slot) : Prop :=
  Apex.OnFloor i.1.1 i.2 ∧ ∀ j, p.surviving (Listed.test j) i

public theorem loyal : ∀ᶠ i in p.net, p.Loyal i :=
  Eventually.and
    (eventually_fiberFilter.mpr (.of_forall fun a => Apex.on_floor a.1))
    (eventually_countable_forall.mpr fun _ => p.survivors _)

/-- Almost any one detector pays for all disks. -/
public theorem detect {i : p.Slot} (h : p.Loyal i) :
    Blue (p.bill i) 3 ∧
      ∀ D : Disk, 0 < D.r → p.bill i D.set < 1 → Succeeds C X D := by
  refine Listed.one_detector
    (curvature_blue C.R.W.finite _ ((p.batch i.1).model i.2))
    (rank_permitted_pos _ (p.q i).idem (p.pos i)) ?_
  intro j hμ d hsub _
  have hi := h.2 j
  let D := Listed.test j
  refine p.win (Listed.test_pos j) (fun h => ?_) d hsub
  have price : (permitted (p.q i).p).rank ≤ (p.Z D).rank + curvature (p.q i) D.set :=
    (mark_bound D C.R.W.finite _).trans (add_le_add
      (Ban.Space.rank_mono (hi.1.trans hi.2.1)) le_rfl)
  rw [h,Ban.Space.rank_bot,zero_add] at price
  exact hμ.not_ge price

end Plenty
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
