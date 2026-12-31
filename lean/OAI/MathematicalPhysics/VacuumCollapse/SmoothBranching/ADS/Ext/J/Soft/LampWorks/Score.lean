module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.LampWorks.Hearth

/-!
# Edge constraint solver

* The constraint table operator.
* Cancel Y mean using the key field.
* Contraction, also restoring ordinary constraints.
* Symmetric choice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.LampWorks

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped XPay

/-!
## Voices at the edge
-/

section
open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {G M B : Rest} {xe : K} {η p d d' : ℝ}
variable {i j : Beat} {h k : Chord} {f g : Seal}
variable {D R : Type} [Reps D R] {U : Set D}

/-- The two factors of a settle input. -/
structure Accord (s : Stage) (xe : K) (h : Chord) : Prop where
  lifts : Lifts (Function.uncurry h)
  tick : TickSupport s h
  sleeve (i : Beat) : Sleeve s (0.02 * s.w) i (h i)
  sym (i : Beat) : SymF (h i)
  hums (i : Beat) : Hums s xe (h i)

structure Melody (s : Stage) (f : Seal) : Prop where
  lifts : Lifts (Function.uncurry f)
  tick : TickSupport s f
  uniform (i : Beat) : UniformZ s.bandN (f i)
  twist (i : Beat) (u k : K) : IntK k →
    f i (u + 2 * K.pi * k) = KC.wave ((lab s i).ell * k) • f i u

theorem settle_iff : SettleIn s xe h f ↔ Accord s xe h ∧ Melody s f :=
  ⟨fun ⟨a,b,c,d,e,g,u,v,w⟩ => ⟨⟨a,c,e,g,u⟩,⟨b,d,v,w⟩⟩,
    fun ⟨⟨a,c,e,g,u⟩,⟨b,d,v,w⟩⟩ => ⟨a,b,c,d,e,g,u,v,w⟩⟩

section
variable {V : Type} [Zero V] {x : Beat → V}

theorem tick_supp_iff : TickSupport s x ↔ ∀ i, ¬ Tick s i → x i = 0 :=
  forall_congr' fun _ => not_imp_comm

theorem tick_van (hx : TickSupport s x) (hi : ¬ Tick s i) : x i = 0 :=
  tick_supp_iff.mp hx i hi

end

section
variable {V : Type} [AddCommMonoid V] {x y : Beat → V}

theorem tick_add (hx : TickSupport s x) (hy : TickSupport s y) : TickSupport s (x+y) :=
  tick_supp_iff.mpr fun i hi => by rw [Pi.add_apply, tick_van hx hi, tick_van hy hi, zero_add]

theorem tick_smul [Module KC V] (hx : TickSupport s x) (c : KC) : TickSupport s (c • x) :=
  tick_supp_iff.mpr fun i hi => by rw [Pi.smul_apply, tick_van hx hi, smul_zero]

end

namespace Melody

theorem zero : Melody s 0 where
  lifts := .const _
  tick := tick_supp_iff.mpr fun _ _ => rfl
  uniform _ := .const _
  twist _ _ _ _ := (smul_zero ..).symm

theorem add (hf : Melody s f) (hg : Melody s g) : Melody s (f+g) where
  lifts := hf.lifts.add hg.lifts
  tick := tick_add hf.tick hg.tick
  uniform i := (hf.uniform i).add' (hg.uniform i)
  twist i u n hi := by
    simp only [Pi.add_apply, smul_add, hf.twist i u n hi, hg.twist i u n hi]

theorem smul (hf : Melody s f) (c : KC) : Melody s (c • f) where
  lifts := (LiftsOn.const c).smul hf.lifts
  tick := tick_smul hf.tick _
  uniform i := (UniformZ.const c).smul (hf.uniform i)
  twist i u n hi := by
    simp only [Pi.smul_apply, hf.twist i u n hi]
    exact smul_comm ..

theorem neg (hf : Melody s f) : Melody s (-f) := by
  simpa only [neg_smul, one_smul] using hf.smul (-1)

theorem sub (hf : Melody s f) (hg : Melody s g) : Melody s (f-g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

end Melody

namespace Accord

theorem zero : Accord s xe 0 where
  lifts := .const _
  tick := tick_supp_iff.mpr fun _ _ => rfl
  sleeve _ := .zero
  sym _ := .zero
  hums _ _ := .const _

theorem add (hh : Accord s xe h) (hk : Accord s xe k) : Accord s xe (h+k) where
  lifts := hh.lifts.add hk.lifts
  tick := tick_add hh.tick hk.tick
  sleeve i := (hh.sleeve i).add (hk.sleeve i)
  sym i := (hh.sym i).add (hk.sym i)
  hums i u := (hh.hums i u).add (hk.hums i u)

theorem smul (hh : Accord s xe h) (c : KC) : Accord s xe (c • h) where
  lifts := (LiftsOn.const c).smul hh.lifts
  tick := tick_smul hh.tick _
  sleeve i := (hh.sleeve i).const_smul c
  sym i := (hh.sym i).const_smul c
  hums i u := (Hol.const c).smul' (hh.hums i u)

theorem neg (hh : Accord s xe h) : Accord s xe (-h) := by
  simpa only [neg_smul, one_smul] using hh.smul (-1)

theorem sub (hh : Accord s xe h) (hk : Accord s xe k) : Accord s xe (h-k) := by
  rw [sub_eq_add_neg]; exact hh.add hk.neg

theorem rows (hh : Accord s xe h) (V) : Rows h V :=
  hh.lifts.mono (Set.subset_univ _)

theorem reg (hh : Accord s xe h) (i : Beat) : Reg (h i) := (hh.sleeve i).reg
theorem flo (hh : Accord s xe h) (i : Beat) : Flo (lab s i) (h i) := (hh.sleeve i).flo

theorem some [ReedRows] (hh : Accord s xe h) (hs : s.Valid) : ∃ p, Price p h := by
  obtain ⟨p,a,_⟩ := ReedRows.some hs (settle_iff.mpr ⟨hh,.zero⟩)
  exact ⟨p,a⟩

variable [ArcTheory] [PlaneTheory] [IntegrationTheory] [ElemTheory]

theorem complete (hs : s.Valid) : CompleteZ {h | Accord s xe h} := by
  apply LampWorks.complete
  intro h a
  refine ⟨?_,tick_supp_iff.mpr fun i hi => a.vanishes fun _ hh => tick_van hh.tick hi,
    fun i => Sleeve.limit hs (a.map (· i) (fun _ hh => hh.sleeve i) (fun _ _ e => e.apply i)),
    fun i => ?_,fun i u => ?_⟩
  · exact (a.map Function.uncurry (fun _ hh => hh.lifts)
      (fun _ _ e (p : Beat × K4) => (e.apply p.1).apply p.2)).lifts fun _ l => l
  · exact (a.map (· i) (fun _ hh => hh.sym i) (fun _ _ e => e.apply i)).sym fun _ hh => hh
  · exact (a.map (fun k => onSlice (k i)) (fun _ hh => hh.hums i u)
      (fun _ _ e _ => (e.apply i).apply _)).hol fun _ hh => hh

omit [PlaneTheory] [IntegrationTheory] in
theorem tube (hh : Accord s xe h) (hs : s.Valid) (i : Beat) :
    Tube 1 s.bandN s.bandN xe s.bandN (h i) := by
  by_cases hi : Tick s i
  · have c := Tick.price hi hs
    exact (cone_one.mpr (hh.hums i)).tube (.one (bandN_pos s).le)
      (hh.flo i) c.fst.fst c.fst.snd
  · rw [tick_van hh.tick hi]
    exact .zero

omit [PlaneTheory] [IntegrationTheory] in
theorem around (hh : Accord s xe h) (hs : s.Valid) (i : Beat) : Around s.bandN xe (h i) :=
  fun X hx => (hh.tube hs i).hol_disc_one le_rfl le_rfl le_rfl (by rw [hx]; exact mem_disc_self ..)

theorem uniform (hh : Accord s xe h) (hs : s.Valid) (i : Beat) :
    UniformZ (tolerance s) (h i) := by
  by_cases hi : Tick s i
  · exact ((hh.sleeve i).uniform hs hi (by xpay s.weight_pos [])).mono'
      (by xpay s.weight_pos [])
  · rw [tick_van hh.tick hi]
    exact .const _

variable [GenericTheory]

theorem strike_reg (hh : Accord s xe h) (hs : s.Valid) : Reg (strikeChord s h) :=
  ⟨_,uniform_cast (μ := s.beats) (hh.rows _) (fun i _ => hh.uniform hs i)⟩

end Accord

/-- The spread condition preserves silence on each cluster. -/
def Cluster (s : Stage) (i j : Beat) :=
  i.2 = j.2 ∧ Price (-s.fy s.b') (i.1.val - j.1.val)

namespace Cluster

theorem refl : Cluster s i i := ⟨rfl, by rw [sub_self]; exact .zero⟩

theorem symm (e : Cluster s i j) : Cluster s j i := ⟨e.1.symm, by simpa only [neg_sub] using e.2.neg⟩

theorem trans {j'} (e : Cluster s i j) (e' : Cluster s j j') : Cluster s i j' :=
  ⟨e.1.trans e'.1,by simpa only [sub_add_sub_cancel] using e.2.add e'.2⟩

theorem neg (e : Cluster s i j) : Cluster s (-i) (-j) := by
  refine ⟨congrArg Neg.neg e.1, ?_⟩
  simpa only [Prod.fst_neg, Zed.val_neg, neg_sub_neg] using e.symm.2

theorem spark : Cluster s spark 0 :=
  ⟨rfl, by
    simp only [Prod.fst_zero, Zed.val_zero, sub_zero, Zed.val_one]
    exact Price.one.mono (by xpay s.weight_pos [])⟩

theorem tick (e : Cluster s i j) (hj : Tick s j) : Tick s i := by
  refine ⟨e.1 ▸ hj.1, ?_, ?_⟩
  · rw [Beat.pair_fst, ← sub_add_cancel i.1.val j.1.val]
    exact (e.2.mono (by xpay s.weight_pos [])).add hj.2.fst
  · rw [Beat.pair_snd,e.1]; exact hj.2.snd

end Cluster

def Quiet {V : Type} [Zero V] (s : Stage) (i : Beat) (x : Beat → V) :=
  ∀ ⦃j⦄, Cluster s j i → x j = 0

namespace Quiet

variable {V : Type} [AddCommGroup V] {x y : Beat → V}

theorem zero : Quiet s i (0 : Beat → V) := fun _ _ => rfl

theorem add (hx : Quiet s i x) (hy : Quiet s i y) : Quiet s i (x+y) :=
  fun _ e => by rw [Pi.add_apply, hx e, hy e, zero_add]

theorem sub (hx : Quiet s i x) (hy : Quiet s i y) : Quiet s i (x-y) :=
  fun _ e => by rw [Pi.sub_apply, hx e, hy e, sub_self]

theorem smul [Module KC V] (hx : Quiet s i x) (c : KC) : Quiet s i (c • x) :=
  fun _ e => by rw [Pi.smul_apply, hx e, smul_zero]

theorem limit [Prices V] [PriceGroup V] (a : Approach x (Quiet s i)) : Quiet s i x :=
  fun _ e => a.vanishes fun _ hh => hh e

end Quiet

/-- Quality of a correction chord. -/
structure Verse (s : Stage) (G : Rest) (xe : K) (d d' : ℝ) (h : Chord) : Prop
    extends Accord s xe h where
  narrow (i : Beat) : Sleeve s d' i (h i)
  normal (i : Beat) : NormalF (h i)
  filmy (i : Beat) : Filmy s (h i)
  surface (i : Beat) (X) : X ∈ gap s d → surface s G (h i) X = 0

namespace Verse

theorem of_climb [ArcTheory] [IntegrationTheory] [PlaneTheory]
    (hs : s.Valid) (e : Margin s xe d d')
    (l : Lifts (Function.uncurry h)) (t : TickSupport s h)
    (r : ∀ i, Climb s G xe d d' i (f i) (h i)) :
    Verse s G xe d d' h := by
  have sl i := (r i).shell.sleeve hs (r i).profile (r i).support e.floor
  exact {
    lifts := l
    tick := t
    sleeve := fun i => (sl i).mono e.outer
    sym := fun i => (r i).normal.sym
    hums := fun i => (r i).shell.hums _
    narrow := sl
    normal := fun i => (r i).normal
    filmy := fun i => (r i).shell.filmy hs
      ((r i).support.trans (gap_subset e.floor))
    surface := fun i => (r i).surface
  }

variable [ProfileTheory]

theorem add (hh : Verse s G xe d d' h) (hk : Verse s G xe d d' k)
    (b : Bare s G) : Verse s G xe d d' (h+k) where
  toAccord := hh.toAccord.add hk.toAccord
  narrow i := (hh.narrow i).add (hk.narrow i)
  normal i := (hh.normal i).add (hk.normal i)
  filmy i := (hh.filmy i).add (hk.filmy i)
  surface i X hx := by
    rw [Soft.surface, Pi.add_apply,
      b.medium.live.fieldLive.L_add (hh.reg i) (hk.reg i), keepOff_add, Pi.add_apply]
    exact (congrArg₂ _ (hh.surface i X hx) (hk.surface i X hx)).trans (zero_add _)

theorem smul (hh : Verse s G xe d d' h) (c : KC)
    (b : Bare s G) : Verse s G xe d d' (c • h) where
  toAccord := hh.toAccord.smul c
  narrow i := (hh.narrow i).const_smul c
  normal i := (hh.normal i).const_smul c
  filmy i := (hh.filmy i).const_smul c
  surface i X hx := by
    rw [Soft.surface, Pi.smul_apply,
      b.medium.live.fieldLive.L_smul (hh.reg i), keepOff_smul, Pi.smul_apply]
    exact (congrArg (c • ·) (hh.surface i X hx)).trans (smul_zero _)

end Verse

theorem climb_zero [ProfileTheory] (b : Bare s G) :
    Climb s G xe d d' i 0 0 where
  profile := .zero
  shell := Shell.zero
  support := by simp
  normal := .zero
  surface _ _ := by rw [surface,b.medium.live.fieldLive.L_zero,keepOff_zero]; rfl
  tune := by
    funext u j
    simp [tuneRow,row,b.medium.live.fieldLive.L_zero]

section Family
omit [Zoom] [Request] [Design] [Forecast]

variable {A V C S T W E F : Type}
variable [Reps A S] [Reps C T] [Reps V W] [Reps E F]
variable {x y : D → A → C → V}

theorem bconst {z : A → C → V} (hz : Lifts (Function.uncurry z)) :
    Blocks (fun _ => z) U :=
  Rows.rconst hz

theorem brows (hx : Blocks x U) {P : Set E} {m : E → D} {a : E → A}
    (lm : LiftsOn m P) (la : LiftsOn a P) (e : Set.MapsTo m P U) :
    Rows (fun u => x (m u) (a u)) P :=
  (Rows.pull hx lm e).rcomp ((Rows.ofLiftsOn la).rpair (Rows.rconst .id))

theorem bflat : Blocks x U ↔ Rows (fun da : D × A => x da.1 da.2) (U ×ˢ Set.univ) :=
  ⟨fun hx => brows hx LiftsOn.id.fst LiftsOn.id.snd (fun _ h => h.1),
    fun hx => hx.evalOn (LiftsOn.id.fst.pair LiftsOn.id.snd.fst)
      LiftsOn.id.snd.snd fun _ h => ⟨h.1,trivial⟩⟩

theorem bmono {P : Set D} (hx : Blocks x U) (e : P ⊆ U) : Blocks x P :=
  Rows.rmono hx e

theorem bsmul [SMul E V] [SMul F W] [RepsSMul E F V W]
    (hx : Blocks x U) {c : D → E} (hc : LiftsOn c U) :
    Blocks (fun u => c u • x u) U :=
  Rows.rsmul hx hc

variable [AddCommGroup V] [AddCommGroup W] [RepsGroup V W]

theorem badd (hx : Blocks x U) (hy : Blocks y U) :
    Blocks (fun u => x u + y u) U :=
  Rows.radd hx hy

theorem bsub (hx : Blocks x U) (hy : Blocks y U) :
    Blocks (fun u => x u - y u) U :=
  Rows.rsub hx hy

end Family

/-- Equation at the edge up to a leak in component 1. -/
def Ending (s : Stage) (B : Rest) (xe : K) (h : Chord) (f : Seal) :=
  ∃ leak : KC, ∀ X : K4, X 2 = xe → ∀ j,
    row B (strikeChord s h) X j = strikeSeal s f X j + if j = 1 then leak else 0

abbrev Finish := Chord → Seal → Chord

structure Finished (s : Stage) (G B : Rest) (xe : K) (η d d' : ℝ)
    (op : Finish) : Prop where
  verse {h : Chord} {f : Seal} : Accord s xe h → Melody s f → Verse s G xe d d' (op h f)
  ending {h : Chord} {f : Seal} : Accord s xe h → Melody s f → Ending s B xe (h + op h f) f
  quiet {h : Chord} {f : Seal} {i : Beat} : Accord s xe h → Melody s f → Quiet s i h → Quiet s i f →
    Quiet s i (op h f)
  price {h : Chord} {f : Seal} {p : ℝ} : Accord s xe h → Melody s f → Price p h → Price (p+η) f →
    Price (p - toll s) (op h f)
  add {h k : Chord} {f g : Seal} : Accord s xe h → Accord s xe k → Melody s f → Melody s g →
    op (h+k) (f+g) = op h f + op k g
  smul {h : Chord} {f : Seal} (c : KC) : Accord s xe h → Melody s f →
    op (c • h) (c • f) = c • op h f
  blocks {D R : Type} [Reps D R] {U : Set D} {h : D → Chord} {f : D → Seal} :
    Blocks h U → Blocks f U → (∀ u ∈ U, Accord s xe (h u)) → (∀ u ∈ U, Melody s (f u)) →
    Blocks (fun u => op (h u) (f u)) U

/-! ### Edge operator on chords -/

open Soft.Cauchy (mixed_zero mixed_add mixed_smul mixed_bar mixed_rev liftsOn_mixed rows_L)

omit [Request] [Design] [Forecast] in
theorem hol_shift_slice {A : Type} [Arcs A] {F : K4 → A} {w : ℝ} {u : K} (S : K4)
    (q : Hol F (disc w (section4 xe u + S))) :
    Hol (fun t => F (section4 xe t + S)) (disc w u) := by
  have p : Hol (fun Y => F (Y + S)) (disc w (section4 xe u)) :=
    q.comp (Hol.id.add (.const S)) fun _ hy => by
      rw [mem_disc, add_sub_add_right_eq_sub]
      exact mem_disc.mp hy
  exact (hol_slice_of_disc p).comp ((Hol.const xe).pair .id)
    (fun _ hy => ⟨mem_disc_self,hy⟩)

namespace Medium

section
variable [ProfileTheory]
variable (v : Medium s B) {f g : MF}
include v

theorem zero_row : row B 0 = 0 :=
  show mixed B (B.L 0) = 0 by rw [v.live.fieldLive.L_zero, mixed_zero]

theorem add_row (hf : Reg f) (hg : Reg g) :
    row B (f+g) = row B f + row B g := by
  change mixed B (B.L _) = _
  rw [v.live.fieldLive.L_add hf hg, mixed_add]; rfl

theorem smul_row (hf : Reg f) (c : KC) : row B (c • f) = c • row B f := by
  change mixed B (B.L _) = _
  rw [v.live.fieldLive.L_smul hf, mixed_smul]; rfl

theorem bar_row (hf : Reg f) (X j) :
    row B (bar f) X j = conj (row B f X j) := by
  change mixed B (B.L _) X j = _
  rw [v.live.fieldLive.L_bar hf, mixed_bar]; rfl

theorem rev_row (hf : Reg f) (sy : SymF f) (X j) :
    row B (revF f) X j = revWeight j • row B f (rev X) j := by
  change mixed B (B.L _) X j = _
  rw [v.live.fieldLive.L_rev v.reversible hf sy, mixed_rev v.reversible]; rfl

theorem lifts_row (hf : Reg f) : Lifts (row B f) :=
  liftsOn_mixed (G := fun _ => B) (f := fun _ => B.L f) (X := id)
    v.young.lifts (v.live.fieldLive.reg_L hf).lifts

theorem rows_row [ArcTheory] [TransferTheory] [FilterTheory] {x : D → MF} {w}
    (l : Rows x U) (u : ∀ a ∈ U, UniformZ w (x a)) :
    Rows (fun a => row B (x a)) U :=
  liftsOn_mixed (G := fun _ => B) (f := fun a : D × K4 => B.L (x a.1)) (X := Prod.snd)
    (LiftsOn.id.snd.post v.young.lifts) (rows_L v.live l u)

end

end Medium

abbrev voice (s : Stage) (B : Rest) (h : Chord) (j i : Beat) :=
  flash s j i (row B (h j))

/-- Edge constraint map. The letter `j` indexes chord inputs; `i` indexes seal output. -/
def edge (s : Stage) (B : Rest) (xe : K) (h : Chord) : Seal :=
  fun i u => ∫ᶻ j, voice s B h j i (section4 xe u) ∂s.beats

namespace Medium

variable [ProfileTheory] (v : Medium s B)
include v

theorem silence (z : h j = 0) : voice s B h j i = 0 := by
  rw [voice, z, v.zero_row, flash_zero]

omit [ProfileTheory] v in
theorem edge_vanish (z : ∀ j, voice s B h j i = 0) : edge s B xe h i = 0 := by
  funext u; simp only [edge,z,Pi.zero_apply,integralZ_zero]

theorem edge_zero : edge s B xe 0 = 0 :=
  funext fun _ => edge_vanish fun _ => v.silence rfl

theorem edge_add (a : Accord s xe h) (b : Accord s xe k) :
    edge s B xe (h+k) = edge s B xe h + edge s B xe k := by
  funext i u
  simp only [Pi.add_apply, edge, voice, v.add_row (a.reg _) (b.reg _), flash_add, integralZ_add]

theorem edge_smul (a : Accord s xe h) (c : KC) :
    edge s B xe (c • h) = c • edge s B xe h := by
  funext i u
  simp only [Pi.smul_apply, edge, voice, v.smul_row (a.reg _), flash_smul, integralZ_csmul]

theorem edge_sub (a : Accord s xe h) (b : Accord s xe k) :
    edge s B xe (h-k) = edge s B xe h - edge s B xe k :=
  eq_sub_of_add_eq (by rw [← v.edge_add (a.sub b) b, sub_add_cancel])

variable [ArcTheory] [TransferTheory] [FilterTheory]

omit [ProfileTheory] in
theorem alert (a : Accord s xe h) (j) : Alert s j (row B (h j)) :=
  alert_row v.live v.quick (a.reg j) (a.flo j)

section
variable [ElemTheory] [FourierTheory]

theorem cluster (hs : s.Valid) (a : Accord s xe h) (ne : voice s B h j i ≠ 0) :
    Cluster s i j ∧ h j ≠ 0 := by
  obtain ⟨e,q⟩ := (v.alert a j).width hs (v.lifts_row (a.reg j))
    (hol_glance_row hs v.live v.young (a.reg j) (a.flo j)) ne
  have t : reach s ≤ s.fy s.b' := (reach_lt hs).le.trans (by xpay s.weight_pos [])
  exact ⟨⟨e, q.mono (neg_le_neg t)⟩,fun z => ne (v.silence z)⟩

theorem voice_tick (hs : s.Valid) (a : Accord s xe h) (j) :
    TickSupport s (voice s B h j) := fun _ ne =>
  let p := v.cluster hs a ne
  p.1.tick (a.tick j p.2)

theorem edge_tick (hs : s.Valid) (a : Accord s xe h) :
    TickSupport s (edge s B xe h) :=
  tick_supp_iff.mpr fun _ hi => edge_vanish fun j => tick_van (v.voice_tick hs a j) hi

theorem edge_quiet (hs : s.Valid) (a : Accord s xe h) (z : Quiet s i h) :
    Quiet s i (edge s B xe h) :=
  fun _ e => edge_vanish fun _ => of_not_not fun ne =>
    let p := v.cluster hs a ne
    p.2 (z (p.1.symm.trans e))

end

variable [ElemTheory] [IntegrationTheory]

section
omit [TransferTheory] [FilterTheory]

theorem voice_hol (hs : s.Valid) (a : Accord s xe h) (j i u) :
    Hol (fun t => voice s B h j i (section4 xe t)) (disc s.bandN u) := by
  refine hol_flash (s := s) (X := section4 xe) (v.lifts_row (a.reg j)) ?_ j i
  intro r
  let S := step s r
  have hx : (section4 xe u + S) 2 = xe := add_zero _
  have q := hol_row (.disc ..) v.live
    ((v.young.uniform.mono' (filament_le_band _)).hol _) (a.around hs j _ hx)
  exact hol_shift_slice S q

end

variable [PlaneTheory] [GenericTheory]

theorem edge_blocks (hs : s.Valid) {h : D → Chord}
    (l : Blocks h U) (a : ∀ m ∈ U, Accord s xe (h m)) :
    Blocks (fun m => edge s B xe (h m)) U := by
  apply LiftsOn.integralZ_finite (μ := s.beats)
    (f := fun (p : D × Beat × K) j => voice s B (h p.1) j p.2.1 (section4 xe p.2.2))
  exact lifts_flash s LiftsOn.id.snd LiftsOn.id.fst.snd.fst
    (v.rows_row (brows l LiftsOn.id.fst.fst LiftsOn.id.snd fun _ h => h.1.1)
      (fun _ hm => (a _ hm.1.1).uniform hs _))
    (liftsOn_section (.const xe) LiftsOn.id.fst.snd.snd)

theorem edge_lifts (hs : s.Valid) (a : Accord s xe h) :
    Lifts (Function.uncurry (edge s B xe h)) :=
  Rows.slice (v.edge_blocks hs (U := Set.univ) (bconst a.lifts) (fun _ _ => a))
    (Set.mem_univ (0:K))

theorem voice_liftsOn (hs : s.Valid) (a : Accord s xe h)
    {j i : D → Beat} {X : D → K4}
    (lj : LiftsOn j U) (li : LiftsOn i U) (lx : LiftsOn X U) :
    LiftsOn (fun m => voice s B h (j m) (i m) (X m)) U :=
  lifts_flash s lj li
    (v.rows_row ((a.rows Set.univ).pull lj fun _ _ => trivial)
      (fun _ _ => a.uniform hs _)) lx

variable [FourierTheory]

omit [ElemTheory] [PlaneTheory] [IntegrationTheory] [GenericTheory] in
theorem voice_flo (hs : s.Valid) (a : Accord s xe h) (j i : Beat) :
    Flo (lab s i) (voice s B h j i) :=
  (v.alert a j).flo hs (v.lifts_row (a.reg j)) i

theorem melody (hs : s.Valid) (a : Accord s xe h) : Melody s (edge s B xe h) where
  lifts := v.edge_lifts hs a
  tick := v.edge_tick hs a
  uniform i := by
    refine ⟨((LiftsOn.const i).pair .id).post (v.edge_lifts hs a), fun u => ?_⟩
    exact hol_integralZ (fun j _ => v.voice_hol hs a j i u)
      (fun t _ => (v.voice_liftsOn hs a .id (.const i) (.const (section4 xe t))).integrableZ)
  twist i u k hk := by
    rw [edge, edge, ← integralZ_csmul]
    refine integralZ_congr fun j _ => ?_
    rw [Cauchy.section_shift_angle, v.voice_flo hs a j i _ _ _ _ hk,
      ph, mul_zero, mul_zero, add_zero, zero_add]
    rfl

theorem sound (hs : s.Valid) (a : Accord s xe h) {X} (hx : X 2 = xe) :
    strikeSeal s (edge s B xe h) X = row B (strikeChord s h) X :=
  calc
    _ = ∫ᶻ i, ∫ᶻ j, voice s B h j i X ∂s.beats ∂s.beats := by
      refine integralZ_congr fun i _ => ?_
      rw [edge, ← integralZ_csmul]
      refine integralZ_congr fun j _ => ?_
      exact hx ▸ ((v.voice_flo hs a j i).from_section X).symm
    _ = ∫ᶻ j, ∫ᶻ i, voice s B h j i X ∂s.beats ∂s.beats :=
      integralZ_swap_finite (v.voice_liftsOn hs a LiftsOn.id.snd LiftsOn.id.fst (.const X))
    _ = ∫ᶻ j, row B (h j) X ∂s.beats :=
      integralZ_congr fun j _ => (v.alert a j).combine hs
        (v.lifts_row (a.reg j)) (v.voice_tick hs a j) X
    _ = _ := funext fun l => (integralZ_apply ..).trans
      (row_cast (a.rows _) (fun i _ => a.uniform hs i) v.live X l).symm

omit [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory]
    [IntegrationTheory] [PlaneTheory] in
theorem edge_static (st : Still B.g) (hs : s.Valid) (a : Accord s xe h) (i : Beat) :
    edge s B xe h i = tuneRow B xe (h i) := by
  have r (j) : Flo (lab s j) (row B (h j)) :=
    Cauchy.flo_mixed st ((v.valid st).field.flo_L (a.reg j) (a.flo j))
  funext u
  rw [edge, spot s _ i]
  · rw [voice, flash_flo hs rfl (r i), ite_eq_left rfl]
    rfl
  · intro j ne; rw [voice, flash_flo hs rfl (r j), ite_eq_right (Ne.symm ne)]; rfl
  · exact fun ne => tick_mem (a.tick i fun z => ne (congrFun (v.silence z) _))

theorem edge_lip (hs : s.Valid) (m : Medium s M) (st : Still M.g)
    {δ} (cl : ClosePilot B M δ) (a : Accord s xe h) (hp : Price p h) :
    Price (p+δ-s.fy 1000) (edge s B xe h - edge s M xe h) := by
  let q := p+δ - 111*tolerance s
  have pv (j i) : Price q (voice s B h j i - voice s M h j i) := by
    have a' : voice s B h j i - voice s M h j i =
        flash s j i (row B (h j) - row M (h j)) :=
      sub_eq_of_eq_add (by rw [voice, voice, ← flash_add, sub_add_cancel])
    rw [a']
    exact price_flash hs j i
      ((v.lifts_row (a.reg j)).sub (m.lifts_row (a.reg j)))
      (v.row_lip m st cl (a.uniform hs j) (hp.apply j))
  intro i u
  rw [Pi.sub_apply, Pi.sub_apply, edge, edge, ← integralZ_sub]
  exact (Stage.price_beats
    ((v.voice_liftsOn hs a .id (.const i) (.const (section4 xe u))).sub
      (m.voice_liftsOn hs a .id (.const i) (.const _)))
    (fun j _ => (pv j i).apply (section4 xe u))).mono
    (by unfold q; rw [sub_sub]; exact sub_le_sub_left (by xpay s.weight_pos []) _)

end Medium

/-! ### Cancelling the Y obstruction -/

/-- DC of a seal. Component 0 corresponds to the (broken) fast translation.
Component 1 corresponds to the other Killing direction. -/
def dc (l : Fin 4) : Seal →ₗ[KC] KC where
  toFun f := mean (fun u => f 0 u l)
  map_add' f g := mean_add (fun u => f 0 u l) (fun u => g 0 u l)
  map_smul' c f := mean_cmul c (fun u => f 0 u l)

theorem Melody.dc_price [GenericTheory] [IntegrationTheory]
    (m : Melody s f) (pf : Price p f) (l) : Price p (dc l f) :=
  price_mean ((m.uniform 0).lifts.apply l) fun u => pf 0 u l

omit [Request] [Design] [Forecast] in
theorem dc_lifts [GenericTheory] [IntegrationTheory]
    {f : D → Seal} (b : Blocks f U) (l) :
    LiftsOn (fun m => dc l (f m)) U :=
  ((brows b .id (.const 0) (fun _ h => h)).rapply l).mean

omit [Request] [Design] [Forecast] in
theorem dc_vanish (z : f 0 = 0) (l) : dc l f = 0 := by
  change mean (fun u => f 0 u l) = 0
  rw [z]
  exact mean_const 0

structure Venue (s : Stage) (G M B : Rest) (xe : K) (η d d' : ℝ) : Prop
    extends Lit s G M B xe η where
  margin : Margin s xe d d'

namespace Venue

local notation "CA" => edge s (pen s G) xe
local notation "CB" => edge s B xe
local notation "CM" => edge s M xe

variable (v : Venue s G M B xe η d d')
include v

def testingChord (_ : Venue s G M B xe η d d') : Chord :=
  fun i => if i = -spark then clip s G d' else 0

def adjust (h : Chord) (f : Seal) : Chord :=
  (dc 0 (f - CB h) / current s G B xe) • v.testingChord

/-- The map entering the climb, besides the improved-cost term `-CA h₀`. -/
def prepare (h : Chord) (f : Seal) : Seal :=
  f - (CB (h + v.adjust h f) - CA (h + v.adjust h f))

theorem tick_testing : Tick s (-spark) :=
  ((Snug.spark v.stage).neg.peek v.stage).tick

variable [ProfileTheory]

theorem adjust_add (a : Accord s xe h) (b : Accord s xe k) (f g : Seal) :
    v.adjust (h+k) (f+g) = v.adjust h f + v.adjust k g := by
  unfold adjust
  rw [v.mediumB.edge_add a b, add_sub_add_comm, map_add, add_div, add_smul]

theorem adjust_smul (a : Accord s xe h) (c : KC) (f : Seal) :
    v.adjust (c • h) (c • f) = c • v.adjust h f := by
  unfold adjust
  rw [v.mediumB.edge_smul a, ← smul_sub, map_smul, smul_eq_mul, mul_div_assoc, mul_smul]

variable [GenericTheory]

theorem test_dc : dc 0 (CB v.testingChord) = current s G B xe := by
  change mean (fun u => CB v.testingChord 0 u 0) = _
  rw [current, mean_dc s (j := -spark) _ _ (by simp [spark])]
  apply mean_congr
  intro u
  rw [edge, spot s _ (-spark)]
  · have e : (0 : Beat).2 = (-spark).2 := by simp [spark]
    rw [voice, testingChord, ite_eq_left rfl, flash, flash, ite_eq_left e, ite_eq_left e, integralZ_apply]
    refine integralZ_congr fun t _ => ?_
    have hx : (section4 xe u + step s t) 2 = xe := add_zero _
    rw [glance, glance, v.margin.clip_row _ hx]; rfl
  · intro j ne
    rw [v.mediumB.silence (by rw [testingChord, ite_eq_right ne])]
    rfl
  · exact fun _ => tick_mem v.tick_testing

section
variable [FourierTheory]

theorem horizontal (a : Accord s xe h) (i) :
    CA h i = tuneRow (pen s G) xe (h i) :=
  v.medium.edge_static v.good.valid.still v.stage a i

variable [Surface]

theorem stationary (a : Accord s xe h) : dc 0 (CM h) = 0 := by
  have t := Surface.torque (v.mediumM.valid v.stillM) v.mediumM.gaussian
  change mean (fun u => CM h 0 u 0) = 0
  rw [v.mediumM.edge_static v.stillM v.stage a]
  exact t.toric_mean (a.reg _) (a.sym _) (Flo.still (lab_zero s ▸ a.flo 0))
    (v.atEdge v.clearM) _ (Or.inl rfl)

end

variable [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory]

section
omit [GenericTheory]
variable [FourierTheory]

theorem adjust_quiet (a : Accord s xe h) (z : Quiet s i h) (y : Quiet s i f) :
    Quiet s i (v.adjust h f) := by
  intro j e
  by_cases q : j = -spark
  · have t : Cluster s j 0 := by simpa only [q, neg_zero] using Cluster.spark (s := s) |>.neg
    have x := y.sub (v.mediumB.edge_quiet v.stage a z)
    rw [adjust,dc_vanish (x (t.symm.trans e)),zero_div,zero_smul]; rfl
  · rw [adjust,Pi.smul_apply,testingChord,ite_eq_right q,smul_zero]

end

variable [Surface] [IntegrationTheory] [Kick]

theorem climbs_testing (i) : Climb s G xe d d' i 0 (v.testingChord i) := by
  by_cases e : i = -spark
  · subst i
    rw [testingChord, ite_eq_left rfl]
    exact v.margin.rung v.toBare
  · rw [testingChord, ite_eq_right e]
    exact climb_zero v.toBare

theorem verse_testing [PlaneTheory] : Verse s G xe d d' v.testingChord := by
  refine Verse.of_climb v.stage v.margin ?_ ?_ (f := 0) v.climbs_testing
  · have l := (v.margin.rung v.toBare).profile.reg.lifts
    refine ((LiftsOn.id.fst.eq (.const (-spark))).if_then_else
      (LiftsOn.id.snd.post l) (.const 0)).congr fun _ _ => ?_
    dsimp only [Function.uncurry, testingChord]
    split <;> rfl
  · intro i ne
    by_cases e : i = -spark
    · exact e.symm ▸ v.tick_testing
    · exact (ne (ite_eq_right e)).elim

theorem price_testing : Price (-fare s) v.testingChord := by
  intro i
  rw [testingChord]
  split
  · exact Margin.clip_price v.toBare
  · exact .zero

variable [PlaneTheory]

theorem adjust_verse (h f) : Verse s G xe d d' (v.adjust h f) :=
  v.verse_testing.smul _ v.toBare

theorem adjust_blocks {h : D → Chord} {f : D → Seal}
    (bh : Blocks h U) (bf : Blocks f U) (a : ∀ m ∈ U, Accord s xe (h m)) :
    Blocks (fun m => v.adjust (h m) (f m)) U := by
  simp only [adjust, div_eq_mul_inv]
  exact bsmul (bconst v.verse_testing.lifts)
    ((dc_lifts (bsub bf (v.mediumB.edge_blocks v.stage bh a)) 0).mul (.const _))

theorem add_adjust (a : Accord s xe h) (f) : Accord s xe (h + v.adjust h f) :=
  a.add (v.adjust_verse h f).toAccord

theorem prepare_add (a : Accord s xe h) (b : Accord s xe k) (f g) :
    v.prepare (h+k) (f+g) = v.prepare h f + v.prepare k g := by
  have r := v.add_adjust a f
  have t := v.add_adjust b g
  rw [prepare,v.adjust_add a b,add_add_add_comm h,
    v.mediumB.edge_add r t,v.medium.edge_add r t,
    add_sub_add_comm (CB _),add_sub_add_comm]
  rfl

theorem prepare_smul (a : Accord s xe h) (c : KC) (f) :
    v.prepare (c • h) (c • f) = c • v.prepare h f := by
  have r := v.add_adjust a f
  rw [prepare,v.adjust_smul a,← smul_add,v.mediumB.edge_smul r,v.medium.edge_smul r,
    ← smul_sub,← smul_sub]
  rfl

theorem prepare_blocks {h : D → Chord} {f : D → Seal}
    (bh : Blocks h U) (bf : Blocks f U) (a : ∀ m ∈ U, Accord s xe (h m)) :
    Blocks (fun m => v.prepare (h m) (f m)) U :=
  let r := fun m hm => v.add_adjust (a m hm) (f m)
  let b := badd bh (v.adjust_blocks bh bf a)
  bsub bf (bsub (v.mediumB.edge_blocks v.stage b r) (v.medium.edge_blocks v.stage b r))

variable [FourierTheory]

theorem adjust_horizontal (h f) : CA (v.adjust h f) = 0 := by
  have q : CA v.testingChord = 0 :=
    funext fun i => (v.horizontal v.verse_testing.toAccord i).trans (v.climbs_testing i).tune
  rw [adjust,v.medium.edge_smul v.verse_testing.toAccord,q,smul_zero]

theorem prepare_melody (a : Accord s xe h) (m : Melody s f) :
    Melody s (v.prepare h f) :=
  let r := v.add_adjust a f
  m.sub ((v.mediumB.melody v.stage r).sub (v.medium.melody v.stage r))

theorem prepare_quiet (a : Accord s xe h) (z : Quiet s i h) (y : Quiet s i f) :
    Quiet s i (v.prepare h f) :=
  let r := v.add_adjust a f
  let x := z.add (v.adjust_quiet a z y)
  y.sub ((v.mediumB.edge_quiet v.stage r x).sub (v.medium.edge_quiet v.stage r x))

theorem prepare_eq (a : Accord s xe h) (f) :
    v.prepare h f = (f - CB (h + v.adjust h f)) + CA h := by
  rw [prepare,v.medium.edge_add a (v.adjust_verse h f).toAccord,v.adjust_horizontal,add_zero]
  simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]

variable [Edge] [RoundKit]

theorem adjust_cancels (a : Accord s xe h) (f) :
    dc 0 (f - CB (h + v.adjust h f)) = 0 := by
  rw [v.mediumB.edge_add a (v.adjust_verse h f).toAccord, ← sub_sub, adjust,
    v.mediumB.edge_smul v.verse_testing.toAccord,map_sub,map_smul,v.test_dc,smul_eq_mul,
    div_mul_cancel₀ _ v.exact_current.ne_zero, sub_self]

theorem adjust_price (a : Accord s xe h) (m : Melody s f)
    (ph : Price p h) (pf : Price (p+η) f) :
    Price (p - toll s / 2) (v.adjust h f) := by
  have r := (v.mediumB.melody v.stage a).sub (v.mediumM.melody v.stage a)
  have q := r.dc_price
    (v.mediumB.edge_lip v.stage v.mediumM v.stillM v.closeBM a ph) 0
  rw [map_sub,v.stationary a,sub_zero] at q
  rw [adjust,map_sub]
  have n : 0 ≤ fare s + s.fy 1000 := by xpay s.weight_pos []
  have t : fare s + s.fy 1000 + (shrink s + coast s) + fare s ≤ toll s / 2 :=
    by xpay s.weight_pos []
  have u := ((m.dc_price pf 0).mono (by linarith only [n])).sub q
  exact ((u.div v.exact_current.low).smul v.price_testing).mono
    (by linarith only [t,value_le v.stage])

theorem prepare_price (a : Accord s xe h) (m : Melody s f)
    (ph : Price p h) (pf : Price (p+η) f) :
    Price (p + budget s / 2) (v.prepare h f) := by
  have q := v.adjust_price a m ph pf
  have t : budget s / 2 ≤ grade s - s.fy 1000 - toll s / 2 := by xpay s.weight_pos []
  have u := v.mediumB.edge_lip v.stage v.medium v.good.valid.still v.closeB
    (v.add_adjust a f)
    ((ph.mono (by linarith only [toll_pos s])).add q)
  have n : budget s / 2 ≤ η := le_trans (by xpay s.weight_pos []) v.budget_le
  exact (pf.mono (by linarith only [n])).sub (u.mono (by linarith only [t]))

end Venue

end

/-!
## Restoring both constraints (mod axial DC)
-/

section
open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {G M B : Rest} {xe : K} {η p d d' : ℝ}
variable {i j : Beat} {h k : Chord} {f g : Seal}
variable {D R : Type} [Reps D R] {U : Set D}

/-- The two-dimensional DC projection dropped for compatibility of climbs. -/
def soundboard (f : Seal) : Fin 4 → KC :=
  fun l => if l = 0 ∨ l = 1 then dc l f else 0

def lost : Seal →ₗ[KC] Seal where
  toFun f i _ := if i = 0 then soundboard f else 0
  map_add' f g := by
    funext i u
    simp only [Pi.add_apply]
    split
    · funext l
      simp only [soundboard,Pi.add_apply,map_add]
      split
      · rfl
      · exact (add_zero _).symm
    · exact (add_zero _).symm
  map_smul' c f := by
    funext i u
    simp only [Pi.smul_apply, RingHom.id_apply]
    split
    · funext l
      simp only [soundboard,Pi.smul_apply,map_smul]
      split
      · rfl
      · exact (smul_zero _).symm
    · exact (smul_zero _).symm

def ready : Seal →ₗ[KC] Seal := LinearMap.id - lost

def strum (s : Stage) (X : K4) : Seal →ₗ[KC] (Fin 4 → KC) where
  toFun f := strikeSeal s f X
  map_add' _ _ := by simp only [strikeSeal,Pi.add_apply,smul_add,integralZ_add]
  map_smul' c f := by
    rw [strikeSeal,strikeSeal,RingHom.id_apply,← integralZ_csmul]
    exact integralZ_congr fun i _ => smul_comm _ c (f i _)

namespace Lost

section
omit [Request] [Design] [Forecast]

theorem eval (f i u) : lost f i u = if i = 0 then soundboard f else 0 := rfl

theorem vanish (z : f i = 0) : lost f i = 0 := by
  funext u
  rw [eval]
  split
  · subst i
    funext l
    simp only [soundboard,dc_vanish z,ite_self]; rfl
  · rfl

theorem installed (f) {l} (h : l = 0 ∨ l = 1) :
    dc l (lost f) = dc l f := by
  change mean (fun u => lost f 0 u l) = _
  simp only [eval, ite_true, soundboard, ite_eq_left h, mean_const]

theorem armed (f) {l} (h : l = 0 ∨ l = 1) : dc l (ready f) = 0 :=
  show dc l (f - lost f) = 0 by rw [map_sub,installed f h,sub_self]

theorem of_mean (h : ∀ l, l = 0 ∨ l = 1 → dc l f = 0) : ready f = f := by
  have e : soundboard f = 0 := by
    funext l; rw [soundboard]; split
    · exact h l (by assumption)
    · rfl
  change f - lost f = f
  have z : lost f = 0 := by funext i u; rw [eval,e,ite_self]; rfl
  rw [z,sub_zero]

theorem blocks [GenericTheory] [IntegrationTheory]
    {f : D → Seal} (h : Blocks f U) : Blocks (fun m => ready (f m)) U := by
  have r : LiftsOn (fun m => soundboard (f m)) U := by
    refine LiftsOn.pi fun l => ?_
    by_cases e : l = 0 ∨ l = 1
    · simpa only [soundboard, ite_eq_left e] using dc_lifts h l
    · simp only [soundboard, ite_eq_right e]; exact .const _
  have q : Blocks (fun m => lost (f m)) U :=
    (LiftsOn.id.snd.fst.eq (.const 0)).if_then_else
      (r.comp LiftsOn.id.fst (fun _ hm => hm.1)) (.const _)
  exact bsub h q

end

theorem tune (m : Melody s f) (e : Tick s i) :
    TuneIn s s.bandN i (ready f i) where
  tick := e
  uniform := (m.uniform i).sub' (.const _)
  twist u k hk := by
    have t : KC.wave ((lab s i).ell * k) • lost f i u = lost f i u := by
      rw [eval]
      split
      · subst i; rw [lab_zero]
        change KC.wave (0*k) • _ = _
        simp
      · exact smul_zero _
    change f i _ - lost f i u = _ • (f i u - lost f i u)
    rw [smul_sub,t,m.twist _ _ _ hk]
  mean_zero z l hl := by subst i; exact armed f hl

theorem price [GenericTheory] [IntegrationTheory] (m : Melody s f)
    (pf : Price p f) : Price p (ready f) := by
  have t : Price p (lost f) := by
    intro i u; rw [eval]; split
    · intro l; rw [soundboard]; split
      · exact m.dc_price pf l
      · exact .zero
    · exact .zero
  exact pf.sub t

theorem sound [GenericTheory] (s : Stage) (f) (X) :
    strikeSeal s (lost f) X = soundboard f := by
  rw [strikeSeal,spot s _ 0 _ (fun _ => tick_mem tick_zero)]
  · rw [eval,ite_eq_left rfl,lab_zero,ph_zero,one_smul]
  · intro i ne; rw [eval,ite_eq_right ne,smul_zero]

end Lost

local notation "CA" => edge s (pen s G) xe
local notation "CB" => edge s B xe

structure Hall (s : Stage) (G M B : Rest) (xe : K) (η d d' : ℝ)
    (up : Seal → Chord) : Prop extends Venue s G M B xe η d d' where
  verse {f : Seal} : Melody s f → Verse s G xe d d' (up f)
  takes {f : Seal} : Melody s f → edge s (pen s G) xe (up f) = ready f
  price {f : Seal} {p : ℝ} : Melody s f → Price p f → Price (p - budget s / 4) (up f)
  improved {h : Chord} {p : ℝ} : Accord s xe h → Price p h →
    Price (p - toll s / 2) (up (edge s (pen s G) xe h))
  quiet {f : Seal} {i : Beat} : Quiet s i f → Quiet s i (up f)
  add {f g : Seal} : Melody s f → Melody s g → up (f+g) = up f + up g
  smul {f : Seal} (c : KC) : Melody s f → up (c • f) = c • up f
  blocks {D R : Type} [Reps D R] {U : Set D} {f : D → Seal} :
    Blocks f U → (∀ m ∈ U, Melody s (f m)) → Blocks (fun m => up (f m)) U

def SongUpgrade : Prop :=
  Upgrade fun a : Song => ∃ m : K, ∀ u k, IntK k →
    a (u + 2*K.pi*k) = KC.wave (m*k) • a u

namespace Stair

open Classical in
def liftOne (s : Stage) (r : Beat → Song → MF) (i : Beat) (a : Song) :=
  if Tick s i then r i a else 0

def liftAll (s : Stage) (r : Beat → Song → MF) (f : Seal) : Chord :=
  fun i => liftOne s r i (ready f i)

variable {r : Beat → Song → MF}

local notation "up" => liftAll s r

omit [Request] [Design] [Forecast] in
theorem ready_zero (z : f i = 0) : ready f i = 0 :=
  show f i - lost f i = 0 by rw [Lost.vanish z,z,sub_self]

theorem tick (f) : TickSupport s (up f) := tick_supp_iff.mpr fun _ n => ite_eq_right n

theorem yes (e : Tick s i) (f) : up f i = r i (ready f i) := ite_eq_left e

variable (b : ClimbSpec s G xe d d' r)
include b

theorem zero (i : Beat) : liftOne s r i 0 = 0 := by
  by_cases e : Tick s i
  · rw [liftOne,ite_eq_left e]
    have t := Lost.tune (Melody.zero (s := s)) e
    rw [map_zero] at t
    simpa only [zero_smul] using b.smul 0 t
  · exact ite_eq_right e

theorem quiet (z : Quiet s i f) : Quiet s i (up f) :=
  fun j e => by rw [liftAll,ready_zero (z e),zero b]

theorem add (m : Melody s f) (n : Melody s g) : up (f+g) = up f + up g := by
  funext i
  rw [Pi.add_apply]
  by_cases e : Tick s i
  · rw [yes e,yes e,yes e,map_add,Pi.add_apply]
    exact b.add (Lost.tune m e) (Lost.tune n e)
  · rw [tick_van (tick _) e, tick_van (tick _) e, tick_van (tick _) e, zero_add]

theorem smul (c : KC) (m : Melody s f) : up (c • f) = c • up f := by
  funext i
  rw [Pi.smul_apply]
  by_cases e : Tick s i
  · rw [yes e,yes e,map_smul,Pi.smul_apply]
    exact b.smul c (Lost.tune m e)
  · rw [tick_van (tick _) e, tick_van (tick _) e, smul_zero]

theorem climb [ProfileTheory] (g : Bare s G) (m : Melody s f) (i) :
    Climb s G xe d d' i (ready f i) (up f i) := by
  by_cases e : Tick s i
  · rw [yes e]
    exact b.solves (Lost.tune m e)
  · rw [tick_van (tick _) e, ready_zero (tick_van m.tick e)]
    exact climb_zero g

variable [GenericTheory] [IntegrationTheory]

theorem price_one (hs : s.Valid) {a} (t : TuneIn s s.bandN i a)
    (pa : Price p a) :
    Price (p - budget s / 4) (liftOne s r i a) := by
  let q := budget s / 8
  have q0 : 0 ≤ q := by unfold q; xpay s.weight_pos []
  have g : Pays s i (p-q) a := by
    refine ⟨pa.mono (sub_le_self _ q0), fun _ ni l _ => ?_⟩
    have pe : Price (-q) (lab s i).ell⁻¹ := by
      rw [lab_ell,mul_inv]
      exact (hs.frame.drift.τ_inv_price.mul
        (hs.low_sound (t.tick.mono (by xpay s.weight_pos [])) ni).inv).mono
        (by unfold q; xpay s.weight_pos [])
    exact (pe.smul ((price_coeff _ (t.uniform.lifts.apply l) (fun u => pa u l)).apply 0)).mono
      (by rw [sub_eq_add_neg,add_comm])
  rw [liftOne,ite_eq_left t.tick]
  exact (b.price t g).mono (by
    rw [sub_sub]
    exact sub_le_sub_left (by unfold q; xpay s.weight_pos []) _)

theorem price (hs : s.Valid) (m : Melody s f) (pf : Price p f) :
    Price (p - budget s / 4) (up f) := by
  intro i
  by_cases e : Tick s i
  · exact price_one b hs (Lost.tune m e) ((Lost.price m pf).apply i)
  · rw [tick_van (tick _) e]; exact .zero

theorem blocks (u : SongUpgrade) (hs : s.Valid) {f : D → Seal}
    (l : Blocks f U) (m : ∀ a ∈ U, Melody s (f a)) :
    Blocks (fun a => up (f a)) U := by
  have l' := bflat.mp (Lost.blocks l)
  refine bflat.mpr (u (TuneIn s s.bandN) (fun _ _ t => ⟨_, t.twist⟩)
    (liftOne s r) (zero b) (fun _ _ _ => price_one b hs) LiftsOn.id.snd l' ?_ ?_)
  · rintro ⟨a,i⟩ ⟨ha,_⟩
    by_cases e : Tick s i
    · exact Or.inl (Lost.tune (m a ha) e)
    · exact Or.inr (ready_zero (tick_van (m a ha).tick e))
  · intro V sub t p pf
    exact (b.rows LiftsOn.id.snd (l'.rmono sub) t pf).rcongr fun a ha =>
      (ite_eq_left (t a ha).tick).symm

end Stair

variable [ProfileTheory] [GenericTheory] [FourierTheory]

namespace Venue

variable (v : Venue s G M B xe η d d')
include v

section
variable [Ladder]

theorem horizontal_pays (a : Accord s xe h) (ph : Price p h) (e : Tick s i) :
    TuneIn s s.bandN i (CA h i) ∧ Pays s i (p - localToll s) (CA h i) := by
  rw [v.horizontal a]
  exact Ladder.pays v.stage v.calm (v.priceXe.mono (by xpay s.weight_pos [])) e
    (a.reg _) (a.sym _) (a.flo _) (a.hums _) (ph.apply _)

theorem improved {r} (b : ClimbSpec s G xe d d' r) (a : Accord s xe h) (ph : Price p h) :
    Price (p - toll s / 2) (Stair.liftAll s r (CA h)) := by
  have z : ready (CA h) = CA h :=
    Lost.of_mean ((v.horizontal_pays a ph tick_zero).1.mean_zero rfl)
  intro i
  by_cases e : Tick s i
  · rw [Stair.yes e,z]
    obtain ⟨t,pay⟩ := v.horizontal_pays a ph e
    exact (b.price t pay).mono (by
      rw [sub_sub]
      exact sub_le_sub_left (by xpay s.weight_pos []) _)
  · rw [tick_van (Stair.tick _) e]; exact .zero

theorem hall [IntegrationTheory] [ArcTheory] [PlaneTheory]
    (u : SongUpgrade) : ∃ op, Hall s G M B xe η d d' op := by
  obtain ⟨r,b⟩ := Ladder.climb v.stage v.calm v.margin.toEase v.margin.edge
  have q {f} (m : Melody s f) : Verse s G xe d d' (Stair.liftAll s r f) :=
    Verse.of_climb v.stage v.margin
      (Rows.slice (Stair.blocks b u v.stage (U := Set.univ) (bconst m.lifts)
        (fun _ _ => m)) (Set.mem_univ (0:K))) (Stair.tick _) (Stair.climb b v.toBare m)
  exact ⟨_, {
    toVenue := v
    verse := q
    takes := fun m => funext fun i => (v.horizontal (q m).toAccord i).trans
      (Stair.climb b v.toBare m i).tune
    price := Stair.price b v.stage
    improved := v.improved b
    quiet := Stair.quiet b
    add := Stair.add b
    smul := Stair.smul b
    blocks := Stair.blocks b u v.stage
  }⟩

end

end Venue

namespace Hall

variable {up : Seal → Chord} (v : Hall s G M B xe η d d' up)
variable {x y : Chord}
include v

/-- If the correction chord is taken as `x + adjust (h+x) f`,
the desired A-edge of `x` (modulo DC) is `target h f x`. -/
def target (h : Chord) (f : Seal) (x : Chord) : Seal :=
  v.prepare (h+x) f - CA h

def nextChord (h : Chord) (f : Seal) (x : Chord) : Chord :=
  up (v.target h f x)

def center (h : Chord) (f : Seal) :=
  fixedZ (v.nextChord h f) {x | Accord s xe x}

def finale (h : Chord) (f : Seal) : Chord :=
  v.center h f + v.adjust (h + v.center h f) f

omit [ProfileTheory] [GenericTheory] [FourierTheory] in
theorem sub (m : Melody s f) (n : Melody s g) : up (f-g) = up f - up g :=
  eq_sub_of_add_eq (by rw [← v.add (m.sub n) n,sub_add_cancel])

variable [PlaneTheory] [ArcTheory] [IntegrationTheory] [ElemTheory]
variable [TransferTheory] [FilterTheory] [Surface] [Kick]

theorem target_melody (a : Accord s xe h) (m : Melody s f) (c : Accord s xe x) :
    Melody s (v.target h f x) :=
  (v.prepare_melody (a.add c) m).sub (v.medium.melody v.stage a)

theorem step (a : Accord s xe h) (m : Melody s f) (c : Accord s xe x) :
    Verse s G xe d d' (v.nextChord h f x) :=
  v.verse (v.target_melody a m c)

theorem step_add (a : Accord s xe h) (m : Melody s f) (c : Accord s xe x)
    (b : Accord s xe k) (n : Melody s g) (t : Accord s xe y) :
    v.nextChord (h+k) (f+g) (x+y) = v.nextChord h f x + v.nextChord k g y := by
  unfold nextChord
  rw [← v.add (v.target_melody a m c) (v.target_melody b n t), target, add_add_add_comm h,
    v.prepare_add (a.add c) (b.add t), v.medium.edge_add a b, add_sub_add_comm]
  rfl

theorem step_smul (a : Accord s xe h) (m : Melody s f) (c : Accord s xe x) (z : KC) :
    v.nextChord (z • h) (z • f) (z • x) = z • v.nextChord h f x := by
  unfold nextChord
  rw [← v.smul z (v.target_melody a m c), target, ← smul_add, v.prepare_smul (a.add c),
    v.medium.edge_smul a, ← smul_sub]
  rfl

theorem step_quiet (a : Accord s xe h) (c : Accord s xe x)
    (rh : Quiet s i h) (rf : Quiet s i f) (rx : Quiet s i x) :
    Quiet s i (v.nextChord h f x) :=
  v.quiet ((v.prepare_quiet (a.add c) (rh.add rx) rf).sub
    (v.medium.edge_quiet v.stage a rh))

theorem step_blocks {h x : D → Chord} {f : D → Seal}
    (a : ∀ u ∈ U, Accord s xe (h u)) (m : ∀ u ∈ U, Melody s (f u))
    (c : ∀ u ∈ U, Accord s xe (x u))
    (bh : Blocks h U) (bf : Blocks f U) (bx : Blocks x U) :
    Blocks (fun u => v.nextChord (h u) (f u) (x u)) U :=
  v.blocks
    (bsub (v.prepare_blocks (badd bh bx) bf (fun _ e => (a _ e).add (c _ e)))
      (v.medium.edge_blocks v.stage bh a))
    (fun _ e => v.target_melody (a _ e) (m _ e) (c _ e))

variable [Edge] [RoundKit]

theorem seed_price (a : Accord s xe h) (m : Melody s f)
    (ph : Price p h) (pf : Price (p+η) f) :
    Price (p - toll s / 2) (v.nextChord h f 0) := by
  have t := v.prepare_melody a m
  have r := v.price t (v.prepare_price a m ph pf)
  rw [nextChord,target,add_zero,v.sub t (v.medium.melody v.stage a)]
  have n : 0 < budget s := by xpay s.weight_pos []
  exact (r.mono (by linarith only [n, toll_pos s])).sub (v.improved a ph)

theorem lip (a : Accord s xe h) (m : Melody s f) :
    PriceLip (budget s / 4) (v.nextChord h f) {x | Accord s xe x} := by
  rintro x (c : Accord s xe _) y (t : Accord s xe _) p hp
  have e := v.step_add Accord.zero Melody.zero (c.sub t) a m t
  rw [zero_add,zero_add,sub_add_cancel] at e
  rw [e,add_sub_cancel_right,nextChord,target,zero_add,v.medium.edge_zero,sub_zero]
  exact (v.price (v.prepare_melody (c.sub t) Melody.zero)
    (v.prepare_price (c.sub t) Melody.zero hp .zero)).mono (by linarith only)

theorem closes (a : Accord s xe h) (m : Melody s f) (c : Accord s xe x)
    (fix : v.nextChord h f x = x) :
    Ending s B xe (h+x+v.adjust (h+x) f) f := by
  let t := v.target h f x
  let y := h+x+v.adjust (h+x) f
  have eq : CA x = t - lost t :=
    (congrArg (CA) fix.symm).trans (v.takes (v.target_melody a m c))
  have et : t = f - CB y + CA x := by
    unfold t target
    rw [v.prepare_eq (a.add c), v.medium.edge_add a c]
    unfold y
    abel
  have ey : f - CB y = lost t :=
    add_right_cancel (b := CA x) (et.symm.trans (by rw [eq,add_sub_cancel]))
  have z : dc 0 t = 0 := by
    rw [← Lost.installed _ (Or.inl rfl), ← ey]
    exact v.adjust_cancels (a.add c) f
  refine ⟨-dc 1 t, fun X hx l => ?_⟩
  have e : strum s X f - row B (strikeChord s y) X = soundboard t := by
    have w : strum s X (CB y) = row B (strikeChord s y) X :=
      v.mediumB.sound v.stage (v.add_adjust (a.add c) f) hx
    rw [← w, ← map_sub, ey]; exact Lost.sound ..
  have r : (if l = 1 then -dc 1 t else 0) = -(soundboard t l) := by
    by_cases g : l = 0
    · subst l; simp [soundboard,z]
    simp only [soundboard,g,false_or]
    split
    · subst l; rfl
    · rw [neg_zero]
  change row B (strikeChord s y) X l = strum s X f l + _
  rw [r, ← e, Pi.sub_apply, ← sub_eq_add_neg, sub_sub_cancel]

variable [ReedRows]

theorem basin (a : Accord s xe h) (m : Melody s f) :
    BasinZ (v.nextChord h f) {x | Accord s xe x} where
  nonempty := ⟨_,Accord.zero⟩
  complete := Accord.complete v.stage
  finite _ hx _ hy := (Accord.sub hx hy).some v.stage
  mapsTo := fun _ c => (v.step a m c).toAccord
  contraction := ⟨_,by xpay s.weight_pos [],v.lip a m⟩

theorem center_accord (a : Accord s xe h) (m : Melody s f) :
    Accord s xe (v.center h f) :=
  (v.basin a m).mem

theorem center_fixed (a : Accord s xe h) (m : Melody s f) :
    v.nextChord h f (v.center h f) = v.center h f :=
  (v.basin a m).fixed

theorem center_add (a : Accord s xe h) (b : Accord s xe k)
    (m : Melody s f) (n : Melody s g) :
    v.center (h+k) (f+g) = v.center h f + v.center k g := by
  have c := v.center_accord a m
  have t := v.center_accord b n
  refine (v.basin (a.add b) (m.add n)).eq (c.add t) ?_
  rw [v.step_add a m c b n t,v.center_fixed a m,v.center_fixed b n]

theorem center_smul (z : KC) (a : Accord s xe h) (m : Melody s f) :
    v.center (z • h) (z • f) = z • v.center h f := by
  have c := v.center_accord a m
  refine (v.basin (a.smul z) (m.smul z)).eq (c.smul z) ?_
  rw [v.step_smul a m c,v.center_fixed a m]

theorem iterate_accord (a : Accord s xe h) (m : Melody s f) (n) :
    Accord s xe ((v.nextChord h f)^[n] 0) :=
  (v.basin a m).mapsTo.iterate n Accord.zero

theorem center_quiet (a : Accord s xe h) (m : Melody s f)
    (rh : Quiet s i h) (rf : Quiet s i f) :
    Quiet s i (v.center h f) := by
  refine Quiet.limit fun p => ?_
  obtain ⟨n,hn⟩ := ((v.basin a m).convs Accord.zero p).exists
  refine ⟨_, ?_, hn⟩
  clear hn
  dsimp only
  induction n with
  | zero => exact Quiet.zero
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact v.step_quiet a (v.iterate_accord a m n) rh rf ih

theorem center_blocks {h : D → Chord} {f : D → Seal}
    (bh : Blocks h U) (bf : Blocks f U)
    (a : ∀ u ∈ U, Accord s xe (h u)) (m : ∀ u ∈ U, Melody s (f u)) :
    Blocks (fun u => v.center (h u) (f u)) U := by
  let xs (n : ℕ) u := (v.nextChord (h u) (f u))^[n] 0
  have bx (n) : Blocks (xs n) U := by
    induction n with
    | zero => exact LiftsOn.const _
    | succ n ih =>
        simp only [xs, Function.iterate_succ_apply']
        exact v.step_blocks a m
          (fun _ e => v.iterate_accord (a _ e) (m _ e) n) bh bf ih
  refine ReedRows.blocks v.stage bh bf (fun _ e => settle_iff.mpr ⟨a _ e,m _ e⟩) ?_
  intro V sub p pf
  let p' := min p (p-η)
  let r := p' - toll s / 2
  refine Rows.rlimit fun q => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt ((q-r)/(budget s / 4))
  have le : q ≤ r + n*(budget s / 4) :=
    (sub_le_iff_le_add'.mp ((div_lt_iff₀ (by xpay s.weight_pos [])).mp hn).le)
  refine ⟨_, bmono (bx n) sub, fun u e => ?_⟩
  have g := a u (sub e)
  have t := m u (sub e)
  have hp : Price r (v.nextChord (h u) (f u) 0 - 0) := by
    rw [sub_zero]
    exact v.seed_price g t ((pf u e).1.mono (min_le_left ..))
      ((pf u e).2.mono (le_sub_iff_add_le.mp (min_le_right ..)))
  have z := ((v.basin g t).price_iterate (v.lip g t) Accord.zero hp n).mono le
  have z' : Price q (xs n u - v.center (h u) (f u)) := by
    rw [← neg_sub]; exact z.neg
  exact fun ix => z' ix.1 ix.2

theorem finished : Finished s G B xe η d d' v.finale where
  verse {h f} a m :=
    have c : Verse s G xe d d' (v.center h f) := by
      rw [← v.center_fixed a m]
      exact v.step a m (v.center_accord a m)
    c.add (v.adjust_verse _ _) v.toBare
  ending a m := by
    rw [finale,← add_assoc]
    exact v.closes a m (v.center_accord a m) (v.center_fixed a m)
  quiet a m rh rf :=
    let z := v.center_quiet a m rh rf
    z.add (v.adjust_quiet (a.add (v.center_accord a m)) (rh.add z) rf)
  price {h f p} a m ph pf := by
    have c : Price (p - toll s / 2) (v.center h f) := by
      have e := (v.basin a m).price_fixed_iff (p := p - toll s / 2) Accord.zero
      rw [sub_zero,sub_zero] at e
      exact e.mpr (v.seed_price a m ph pf)
    have t := toll_pos s
    have g := v.adjust_price (a.add (v.center_accord a m)) m
      ((ph.mono (by linarith only [t])).add c) (pf.mono (by linarith only [t]))
    exact (c.mono (by linarith only [t])).add (g.mono (by linarith only))
  add {h k f g} a b m n := by
    unfold finale
    rw [v.center_add a b m n,add_add_add_comm h,
      v.adjust_add (a.add (v.center_accord a m)) (b.add (v.center_accord b n))]
    exact add_add_add_comm ..
  smul z a m := by
    unfold finale
    rw [v.center_smul z a m, ← smul_add, v.adjust_smul (a.add (v.center_accord a m)),
      ← smul_add]
  blocks bh bf a m :=
    let bx := v.center_blocks bh bf a m
    badd bx (v.adjust_blocks (badd bh bx) bf
      (fun _ e => (a _ e).add (v.center_accord (a _ e) (m _ e))))

end Hall

theorem Venue.play [PlaneTheory] [ArcTheory] [IntegrationTheory] [ElemTheory]
    [TransferTheory] [FilterTheory] [Surface] [Kick] [Edge] [RoundKit] [ReedRows] [Ladder]
    (v : Venue s G M B xe η d d') (u : SongUpgrade) :
    ∃ op, Finished s G B xe η d d' op := by
  obtain ⟨_,w⟩ := v.hall u
  exact ⟨_,w.finished⟩

end

/-!
## Symmetric choice of the edge solver
-/

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {G M B : Rest} {xe : K} {η p d d' : ℝ}
variable {i j : Beat} {h k : Chord} {f g : Seal}
variable {D R : Type} [Reps D R] {U : Set D}

namespace Mirror

variable (t : Bool)

/-! `false` acts by conjugation, `true` by reversal. -/

def field : Bool → KC → KC
  | false => conj
  | true => id

def chord : Bool → Chord → Chord
  | false => conjChord
  | true => revChord

def stamp : Bool → Seal → Seal
  | false => conjSeal
  | true => revSeal

section
omit [Request] [Design] [Forecast]

theorem field_invol (z) : field t (field t z) = z := by cases t <;> simp [field]

theorem chord_invol (h) : chord t (chord t h) = h := by
  funext i
  cases t
  · simp only [chord,conjChord,neg_neg,bar_bar]
  · simp only [chord,revChord,neg_neg,revF_revF]

theorem chord_comm (h) :
    chord false (chord true h) = chord true (chord false h) :=
  funext fun _ => bar_revF _

theorem chord_add (h k) : chord t (h+k) = chord t h + chord t k := by
  funext i; cases t
  · exact bar_add ..
  · exact revF_add ..

theorem chord_smul (z h) : chord t (z • h) = field t z • chord t h := by
  funext i; cases t
  · exact bar_smul ..
  · exact revF_smul z (h _)

theorem chord_van (e : h (-i) = 0) : chord t h i = 0 := by
  cases t
  · rw [chord,conjChord,e,bar_zero]
  · rw [chord,revChord,e,revF_zero]

theorem chord_price (ph : Price p h) : Price p (chord t h) := by
  intro i; cases t
  · exact price_bar_iff.mpr (ph.apply _)
  · exact price_revF _ (ph.apply _)

theorem stamp_invol (f) : stamp t (stamp t f) = f := by
  funext i u l; cases t
  · simp [stamp,conjSeal]
  · simp only [stamp,revSeal,neg_neg,← mul_smul,revWeight_self,one_smul]

theorem stamp_comm (f) : stamp false (stamp true f) = stamp true (stamp false f) := by
  funext i u l; simp [stamp,revSeal,conjSeal,Algebra.smul_def]

theorem stamp_add (f g) : stamp t (f+g) = stamp t f + stamp t g := by
  funext i u l; cases t
  · exact map_add conj (f _ _ _) (g _ _ _)
  · exact smul_add _ (f _ _ _) (g _ _ _)

theorem stamp_smul (z f) : stamp t (z • f) = field t z • stamp t f := by
  funext i u l; cases t
  · exact map_mul conj z (f _ _ _)
  · exact smul_comm _ z (f _ _ _)

theorem stamp_van (e : f (-i) = 0) : stamp t f i = 0 := by
  funext u l; cases t
  · rw [stamp,conjSeal,e]; exact map_zero _
  · rw [stamp,revSeal,e]; exact smul_zero _

theorem stamp_price (pf : Price p f) : Price p (stamp t f) := by
  intro i u l; cases t
  · exact (pf _ _ _).conj
  · exact ((price_revWeight _).smul (pf _ _ _)).mono (zero_add _).ge

theorem beat_neg : Lifts (fun i : Beat => -i) :=
  LiftsOn.id.neg

theorem chord_blocks {h : D → Chord} (bh : Blocks h U) :
    Blocks (fun m => chord t (h m)) U := by
  cases t
  · refine LiftsOn.matrix fun i j => ?_
    exact ((bh.comp (LiftsOn.id.fst.pair
      ((LiftsOn.id.snd.fst.post beat_neg).pair LiftsOn.id.snd.snd))
      (fun _ e => ⟨e.1,trivial⟩)).entry i j).conj
  · have r : Lifts rev := Reg.id.pre_rev.lifts
    refine LiftsOn.matrix fun i j => ?_
    exact (LiftsOn.const _).smul ((bh.comp (LiftsOn.id.fst.pair
      ((LiftsOn.id.snd.fst.post beat_neg).pair (LiftsOn.id.snd.snd.post r)))
      (fun _ e => ⟨e.1,trivial⟩)).entry i j)

theorem stamp_blocks {f : D → Seal} (bf : Blocks f U) :
    Blocks (fun m => stamp t (f m)) U := by
  cases t
  · exact LiftsOn.pi fun l => ((bf.comp (LiftsOn.id.fst.pair
      ((LiftsOn.id.snd.fst.post beat_neg).pair LiftsOn.id.snd.snd))
      (fun _ e => ⟨e.1,trivial⟩)).apply l).conj
  · exact LiftsOn.pi fun l => (LiftsOn.const _).smul ((bf.comp (LiftsOn.id.fst.pair
      ((LiftsOn.id.snd.fst.post beat_neg).pair LiftsOn.id.snd.snd.neg))
      (fun _ e => ⟨e.1,trivial⟩)).apply l)

end

theorem chord_quiet (rh : Quiet s i h) : Quiet s (-i) (chord t h) :=
  fun _ e => chord_van _ (rh (neg_neg i ▸ e.neg))

theorem stamp_quiet (rf : Quiet s i f) : Quiet s (-i) (stamp t f) :=
  fun _ e => stamp_van _ (rf (neg_neg i ▸ e.neg))

theorem no_tick (hi : ¬ Tick s i) : ¬ Tick s (-i) :=
  fun e => hi (neg_neg i ▸ e.neg)

theorem melody (m : Melody s f) : Melody s (stamp t f) := by
  have l := Rows.slice (stamp_blocks t (U := Set.univ) (bconst m.lifts))
    (Set.mem_univ (0:K))
  refine ⟨l, tick_supp_iff.mpr (fun i hi => stamp_van _ (tick_van m.tick (no_tick hi))),
    fun i => ⟨((LiftsOn.const i).pair .id).post l, fun u => ?_⟩, ?_⟩
  · cases t
    · exact hol_pi_iff.mpr fun j => (((m.uniform (-i)).apply j).hol u).linear
        (starLinearEquiv K (A := KC)).toLinearMap
    · have r : Set.MapsTo (fun x => -x) (disc s.bandN u) (disc s.bandN (-u)) := by
        intro x hx
        simpa only [mem_disc,neg_sub_neg,neg_sub] using (mem_disc.mp hx).neg
      exact hol_pi_iff.mpr fun j => (Hol.const (revWeight j)).smul
        ((((m.uniform (-i)).apply j).hol (-u)).comp Hol.id.neg r)
  · intro i u k hk
    have e : (lab s (-i)).ell = -(lab s i).ell := by rw [lab_neg]; rfl
    funext j; cases t
    · simp only [stamp,conjSeal,m.twist (-i) u k hk,Pi.smul_apply,smul_eq_mul,
        map_mul,KC.conj_wave,e,neg_mul,neg_neg]
    · rw [stamp,Pi.smul_apply,revSeal,revSeal,neg_add,← mul_neg,
        m.twist _ _ _ hk.neg,Pi.smul_apply,e,neg_mul_neg]
      exact smul_comm ..

theorem sleeve (hs : s.Valid) (a : Sleeve s d (-i) (h (-i))) :
    Sleeve s d i (chord t h i) := by
  cases t
  · simpa only [neg_neg] using! a.bar
  · simpa only [neg_neg] using! a.revF hs

variable [ArcTheory] [ElemTheory]

theorem accord (hs : s.Valid) (a : Accord s xe h) : Accord s xe (chord t h) where
  lifts := Rows.slice (chord_blocks t (U := Set.univ) (bconst a.lifts)) (Set.mem_univ (0:K))
  tick := tick_supp_iff.mpr fun i hi => chord_van _ (tick_van a.tick (no_tick hi))
  sleeve i := sleeve t hs (a.sleeve (-i))
  sym i := by
    cases t
    · exact (a.sym (-i)).bar
    · exact (a.sym (-i)).revF
  hums i := by
    have grid := Grid.one (bandN_pos s).le
    have r := a.tube hs (-i)
    cases t
    · exact cone_one.mp (r.bar.cone grid)
    · exact cone_one.mp ((r.revF grid).cone grid)

theorem verse [ProfileTheory] (b : Bare s G) (r : Verse s G xe d d' h) :
    Verse s G xe d d' (chord t h) where
  toAccord := accord t b.stage r.toAccord
  narrow i := sleeve t b.stage (r.narrow (-i))
  normal i := by
    cases t
    · exact (r.normal (-i)).bar
    · exact (r.normal (-i)).revF
  filmy i := by
    cases t
    · exact (r.filmy (-i)).bar
    · exact (r.filmy (-i)).revF b.stage
  surface i X hx := by
    have l := b.medium.live.fieldLive
    cases t
    · rw [chord,conjChord,surface,l.L_bar (r.reg _),← bar_keepOff,Cauchy.bar_eq]
      exact (congrArg Cauchy.barMat (r.surface _ X hx)).trans (map_zero _)
    · rw [chord,revChord,surface,l.L_rev b.medium.reversible (r.reg _) (r.sym _),
        ← revF_keepOff,Cauchy.revF_eq]
      exact (congrArg Cauchy.revMat (r.surface _ (rev X) hx)).trans (map_zero _)

end Mirror

open Mirror

theorem seal_integrand (m : Melody s f) (X : K4) :
    LiftsOn (fun i => ph (lab s i) (X 0) (X 1) 0 • f i (X 3)) s.beats.set := by
  have l := LiftsOn.id.post (U := s.beats.set) (lab_lifts s)
  have p := ((l.fst.fst.mul (.const (X 0))).add
    (l.fst.snd.mul (.const (X 1)))).add
    ((LiftsOn.const (2*K.pi)).mul (l.snd.mul (.const 0)))
  exact p.phase.smul ((LiftsOn.id.pair (.const (X 3))).post m.lifts)

variable [GenericTheory]

theorem seal_conj (m : Melody s f) (X j) :
    strikeSeal s (conjSeal f) X j = conj (strikeSeal s f X j) := by
  rw [strikeSeal,strikeSeal, ← Stage.beats_neg (seal_integrand m X),
    integralZ_apply,integralZ_apply,conj_integralZ]
  refine integralZ_congr fun i _ => ?_
  simp only [Pi.smul_apply,conjSeal,smul_eq_mul,map_mul,conj_ph,lab_neg,neg_neg]

theorem seal_rev (m : Melody s f) (X j) :
    strikeSeal s (revSeal f) X j = revWeight j • strikeSeal s f (rev X) j := by
  rw [strikeSeal,strikeSeal, ← Stage.beats_neg (seal_integrand m (rev X)),
    integralZ_apply,integralZ_apply,← integralZ_smul]
  refine integralZ_congr fun i _ => ?_
  have e : ph (lab s (-i)) (rev X 0) (rev X 1) 0 = ph (lab s i) (X 0) (X 1) 0 := by
    rw [lab_neg]
    simp [ph,rev,Label.b,Label.q]
  rw [e,Pi.smul_apply,Pi.smul_apply,revSeal,smul_comm]
  rfl

namespace Ending

variable [ProfileTheory] [PlaneTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]
variable (hs : s.Valid) (v : Medium s B)
include hs v

theorem reflect (e : Ending s B xe h f) (a : Accord s xe h) (m : Melody s f) (t : Bool) :
    Ending s B xe (chord t h) (stamp t f) := by
  have l := a.strike_reg hs
  obtain ⟨z,q⟩ := e
  cases t
  · refine ⟨conj z, fun X hx j => ?_⟩
    rw [chord,stamp,← bar_chord (a.rows _),v.bar_row l,q X hx,map_add,seal_conj m]
    split
    · rfl
    · rw [map_zero]
  · refine ⟨revWeight 1 • z, fun X hx j => ?_⟩
    have y : SymF (strikeChord s h) := sym_cast fun i _ => a.sym i
    rw [chord,stamp,← rev_chord (a.rows _),v.rev_row l y,q (rev X) hx,smul_add,seal_rev m]
    split
    · subst j; rfl
    · rw [smul_zero]

theorem add (e : Ending s B xe h f) (e' : Ending s B xe k g)
    (a : Accord s xe h) (b : Accord s xe k) :
    Ending s B xe (h+k) (f+g) := by
  obtain ⟨z,q⟩ := e
  obtain ⟨w,r⟩ := e'
  refine ⟨z+w, fun X hx j => ?_⟩
  have p : strikeChord s (h+k) = strikeChord s h + strikeChord s k :=
    funext fun Y => integralZ_add s.beats (fun i => h i Y) (fun i => k i Y)
  have t : strikeSeal s (f+g) X = strikeSeal s f X + strikeSeal s g X := map_add (strum s X) f g
  rw [p,v.add_row (a.strike_reg hs) (b.strike_reg hs),Pi.add_apply,Pi.add_apply,
    q X hx,r X hx,t,Pi.add_apply,add_add_add_comm]
  split
  · rfl
  · rw [add_zero]

theorem smul (e : Ending s B xe h f) (a : Accord s xe h) (c : KC) :
    Ending s B xe (c • h) (c • f) := by
  obtain ⟨z,q⟩ := e
  refine ⟨c • z, fun X hx j => ?_⟩
  have p : strikeChord s (c • h) = c • strikeChord s h :=
    funext fun Y => integralZ_csmul s.beats c (fun i => h i Y)
  have t : strikeSeal s (c • f) X = c • strikeSeal s f X := map_smul (strum s X) c f
  rw [p,v.smul_row (a.strike_reg hs),Pi.smul_apply,Pi.smul_apply,q X hx,
    smul_add,t,Pi.smul_apply]
  split
  · rfl
  · rw [smul_zero]

end Ending

namespace Finished

abbrev half : KC := 2⁻¹

def reflectOp (t : Bool) (F : Finish) : Finish :=
  fun h f => chord t (F (chord t h) (stamp t f))

def average (F G : Finish) : Finish :=
  fun h f => half • (F h f + G h f)

def smooth (t : Bool) (F : Finish) := average F (reflectOp t F)

def Respects (t : Bool) (F : Finish) : Prop :=
  ∀ h f, F (chord t h) (stamp t f) = chord t (F h f)

variable {F F' : Finish}

section
omit [GenericTheory] [Request] [Design] [Forecast]

theorem chord_half (t) (h) : chord t (half • h) = half • chord t h := by
  have e : field t half = half := by cases t <;> simp [field,half,map_ofNat]
  rw [chord_smul,e]

theorem respects (t F) : Respects t (smooth t F) := by
  intro h f
  simp only [smooth,average,reflectOp,chord_half,chord_add,chord_invol,stamp_invol]
  rw [add_comm]

theorem respects_second (r : Respects true F) : Respects true (smooth false F) := by
  intro h f
  unfold smooth average reflectOp
  rw [chord_half,chord_add,chord_comm h,stamp_comm,r,r,chord_comm]

theorem twice {A : Type} [AddCommGroup A] [Module KC A] (x : A) :
    half • (x+x) = x := by
  rw [← two_smul KC,smul_smul,inv_mul_cancel₀ (by norm_num : (2:KC) ≠ 0),one_smul]

end

variable [ProfileTheory] [PlaneTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]
variable (b : Bare s G) (v : Medium s B)
include b v

theorem reflect (t : Bool) (w : Finished s G B xe η d d' F) :
    Finished s G B xe η d d' (reflectOp t F) where
  verse a m := Mirror.verse t b (w.verse (accord t b.stage a) (melody t m))
  ending a m := by
    have a' := accord t b.stage a
    have m' := melody t m
    have e := (w.ending a' m').reflect b.stage v
      (a'.add (w.verse a' m').toAccord) m' t
    rw [chord_add,chord_invol,stamp_invol] at e
    exact e
  quiet a m rh rf := by
    have z := chord_quiet t (w.quiet (accord t b.stage a) (melody t m)
      (chord_quiet t rh) (stamp_quiet t rf))
    rw [neg_neg] at z
    exact z
  price a m ph pf := chord_price t (w.price (accord t b.stage a) (melody t m)
    (chord_price t ph) (stamp_price t pf))
  add a c m n := by
    rw [reflectOp,chord_add,stamp_add,w.add (accord t b.stage a)
      (accord t b.stage c) (melody t m) (melody t n),chord_add]
    rfl
  smul z a m := by
    rw [reflectOp,chord_smul,stamp_smul,w.smul _ (accord t b.stage a) (melody t m),
      chord_smul,field_invol]
    rfl
  blocks bh bf a m :=
    chord_blocks t (w.blocks (chord_blocks t bh) (stamp_blocks t bf)
      (fun _ e => accord t b.stage (a _ e)) (fun _ e => melody t (m _ e)))

theorem mix (w : Finished s G B xe η d d' F) (w' : Finished s G B xe η d d' F') :
    Finished s G B xe η d d' (average F F') where
  verse a m := ((w.verse a m).add (w'.verse a m) b).smul half b
  ending {h f} a m := by
    have c := a.add (w.verse a m).toAccord
    have c' := a.add (w'.verse a m).toAccord
    have e := ((w.ending a m).add b.stage v (w'.ending a m) c c').smul b.stage v
      (c.add c') half
    rw [twice f,add_add_add_comm,smul_add,twice h] at e
    exact e
  quiet a m rh rf := ((w.quiet a m rh rf).add (w'.quiet a m rh rf)).smul half
  price a m ph pf := by
    have q : Price 0 half := by simpa only [map_inv₀,map_ofNat] using Price.complex (2⁻¹)
    exact (q.smul ((w.price a m ph pf).add (w'.price a m ph pf))).mono (zero_add _).ge
  add a c m n := by
    rw [average,w.add a c m n,w'.add a c m n,add_add_add_comm,smul_add]
    rfl
  smul z a m := by
    rw [average,w.smul z a m,w'.smul z a m,← smul_add,smul_comm]; rfl
  blocks bh bf a m := bsmul (badd (w.blocks bh bf a m) (w'.blocks bh bf a m)) (.const _)

theorem smoothed (w : Finished s G B xe η d d' F) (t : Bool) :
    Finished s G B xe η d d' (smooth t F) :=
  w.mix b v (w.reflect b v t)

end Finished

open Finished

omit [GenericTheory] in
theorem Finished.settles {F} (w : Finished s G B xe η d d' F)
    (fc : Respects false F) (fr : Respects true F)
    (lam : B.lam = (pen s G).lam) :
    SettleSpec s G η xe (pop s B) d d' F where
  solves {h f} t := by
    obtain ⟨a,m⟩ := settle_iff.mp t
    have r := w.verse a m
    refine ⟨r.tick,r.narrow,r.normal,r.filmy,r.lifts,r.surface,?_,?_⟩
    · intro i ne
      by_contra n
      have rh : Quiet s i h := fun j e => of_not_not fun z => n ⟨j,Or.inl z,e⟩
      have rf : Quiet s i f := fun j e => of_not_not fun z => n ⟨j,Or.inr z,e⟩
      exact ne (w.quiet a m rh rf .refl)
    · rw [pen_pop lam]
      exact w.ending a m
  price t := w.price (settle_iff.mp t).1 (settle_iff.mp t).2
  zero := by simpa only [zero_smul] using w.smul 0 .zero .zero
  add t t' := w.add (settle_iff.mp t).1 (settle_iff.mp t').1
    (settle_iff.mp t).2 (settle_iff.mp t').2
  smul z t := w.smul z (settle_iff.mp t).1 (settle_iff.mp t).2
  conjugate _ := fc _ _
  rev _ := fr _ _
  blocks bh bf t := w.blocks bh bf (fun _ e => (settle_iff.mp (t _ e)).1)
    (fun _ e => (settle_iff.mp (t _ e)).2)

variable [ProfileTheory] [PlaneTheory] [ArcTheory] [IntegrationTheory] [ElemTheory]
  [TransferTheory] [FilterTheory] [FourierTheory]
  [Surface] [Kick] [Edge] [RoundKit] [ReedRows] [Ladder]

theorem Lit.flame (v : Lit s G M B xe η) (u : SongUpgrade) :
    Flame s G η xe (pop s M) (pop s B) where
  through := v.mediumB.through_pop v.clearB v.lamB
  lattice := v.mediumB.lattice_pop
  price := v.pop_price
  lamp := by
    constructor
    intro d d' e p
    obtain ⟨F,w⟩ := (Venue.mk v ⟨e,p⟩).play u
    have g := (w.smoothed v.toBare v.mediumB true).smoothed v.toBare v.mediumB false
    exact Classical.epsilon_spec ⟨_, g.settles (respects false _)
      (respects_second (respects true F)) v.lamB⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.LampWorks
