module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Sat.Tableau
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Anchored.UL
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Ornament.Persist

/-!
# Ultralimit endpoints and compactness

We pass a flight to its ultralimit, producing a step with dyadic
spreads (`turning`). This determines the compactness argument too:
advance each candidate once by such a step before taking a limit,
to avoid tightness problems at generic sites.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT

open CategoryTheory MonoidalCategory
open P2.Count (Scale)

namespace Sat

variable {P : Places} {G H K : Rig} {σ : Scale}
variable {A B : Label σ} {j : Option P}
variable {X : Anchored P G σ} {Y : Anchored P H σ} {Z : Anchored P K σ}

open Raw _root_.Filter Filter Topology Anchored

section Limit

variable {I : Type} [Nonempty I] {D : I → Rig} {B : ∀ i, Anchored P (D i) σ}
variable {l : Ultrafilter I} {f : ∀ i, Step X (B i)}

/-- The images of centered generic points have the tightness needed in
the ultralimit of the targets (boundedness is automatic). -/
structure Clear (l : Ultrafilter I) (f : ∀ i, Step X (B i)) : Prop where
  fits {A : Label σ} {x : X.st none A} : Centered x → Fits l B (fun i => (f i).map none x)

namespace Clear

variable (h : Clear l f)
include h

lemma slot {x : X.st j A} (hx : Centered x) :
    Slot l B (load l B (fun i => (f i).map j x)) (fun i => (f i).map j x) := by
  have hb : UL.Bd l 0 (fun i => (f i).map j x) :=
    ⟨_, .of_forall fun i => (dist_comm ..).trans_le ((f i).norm_map hx).le⟩
  cases j
  · exact slot_none l B hb (h.fits hx)
  · exact slot_some l B hb

lemma tuned : Tuned l B := by
  intro A t
  have hx := h.fits (X.centered_c none (Set.mem_univ t) A)
  simp only [Step.map_c] at hx
  exact hx

def step : Step X (ul l B h.tuned) where
  map j {_} x := load l B (fun i => (f i).map j x)
  centered hx := (h.slot hx).centered (.of_forall fun i => (f i).centered hx)
  dist_map hx hy := tendsto_nhds_unique_of_eventuallyEq
    ((h.slot hx).dist_lim (h.slot hy)) tendsto_const_nhds
    (.of_forall fun i => (f i).dist_map hx hy)
  map_c j t A := (h.slot (X.centered_c j (Set.mem_univ t) A)).eq
    (slot_c h.tuned j t A) (.of_forall fun i => (f i).map_c ..)
  map_act e := fun hx => (h.slot (hx.as_act e)).eq ((h.slot hx).act e)
    (.of_forall fun i => (f i).map_act e hx)
  map_ten hx hy := (h.slot (hx.as_ten hy)).eq ((h.slot hx).ten (h.slot hy))
    (.of_forall fun i => (f i).map_ten hx hy)
  map_R v {A x} hx := (h.slot (j := some v) (A := A) (x := X.R v x) ((X.centered_R v _).mpr hx)).eq ((h.slot hx).R v)
    (.of_forall fun i => (f i).map_R v hx)
  h_le hx := (h.slot hx).h_le (.of_forall fun i => (f i).h_le hx)

end Clear

lemma clear_const (X : Anchored P G σ) (l : Ultrafilter I) :
    Clear l (fun _ => Step.id X) := by
  constructor
  intro A x _
  have h := HSystem.sits_diag_gen (T := X.toHSystem) l x
  exact h.mem

end Limit

namespace Flight

variable {F : Flight P G σ} {l : Ultrafilter ℕ}

lemma Coasts.misty (hl : (l : Filter ℕ) ≤ atTop) {k}
    {x : Row F.stop none A} (hx : F.Coasts k x) :
    Misty l (fun i => (F.stop i).gen) ((array l F.stop).F.obj A) x := by
  obtain ⟨r,hd,hμ⟩ := hx.limits
  exact ⟨r,hd.mono_left hl,hμ.mono_left hl⟩

variable (F)

lemma clearFlight (hl : (l : Filter ℕ) ≤ atTop) : Clear l F.step :=
  ⟨fun hx => ((coasts_map 0 hx).misty hl).near⟩

theorem turns (hl : (l : Filter ℕ) ≤ atTop) :
    Turns (F.clearFlight hl).step := by
  intro A
  refine F.hasDyadic _ (load l F.stop) (fun _ _ => rfl) ?_ ?_
  · intro k x y hx hy
    exact tendsto_nhds_unique_of_eventuallyEq
      ((hx.misty hl).sits.dist_lim (hy.misty hl).sits) tendsto_const_nhds
      (((eventually_ge_atTop k).filter_mono hl).mono fun _ hi => hx.distance hy hi)
  · intro k x hx
    exact (hx.misty hl).sits.fog (hx.misty hl)

end Flight

theorem turning (o : Ornament P) (σ : Scale) : HasTurns o σ := by
  intro G X h
  obtain ⟨F,rfl,hF⟩ := flight o h
  obtain ⟨l,hl⟩ : ∃ l : Ultrafilter ℕ, (l : Filter ℕ) ≤ atTop := ⟨_, Ultrafilter.of_le _⟩
  exact ⟨_, ul l F.stop (F.clearFlight hl).tuned, Ornament.On.ul l hF, _, F.turns hl⟩

/-! ### The limit ballot -/

variable {o : Ornament P}
variable {I : Type} [Nonempty I] {l : Ultrafilter I}

lemma phi_lim {D : I → Rig} {B : ∀ i, Anchored P (D i) σ}
    (g : Tuned l B) (s : Finset P)
    {z : ∀ j, (array l B).st j A} {zz : ∀ i j, (B i).st j A}
    {x : (array l B).st none A} {xx : Row B none A}
    (hz : ∀ j, Slot l B (z j) (fun i => zz i j)) (hx : Slot l B x xx) :
    ∃ r, phi (ul l B g) s z x ≤ r ∧
      Tendsto (fun i => phi (B i) s (zz i) (xx i)) l (𝓝 r) := by
  obtain ⟨r,hr,lim⟩ := Sits.aug_lim (T := fun i => (B i).toHSystem) hx.gen s
    (z := fun i v => zz i (some v)) (fun v => (hz (some v)).loc)
  refine ⟨_, add_le_add_left (add_le_add_left hr _) _, (lim.add ?_).add ?_⟩
  · exact (WithTop.continuous_coe.tendsto _).comp (hx.pair_lim (hz none)).neg
  · exact (WithTop.continuous_coe.tendsto _).comp ((hx.norm_lim.pow 2).div_const 2)

section
variable {ns : I → Model o X} (h : Clear l (fun i => (ns i).first))

lemma mark (h : Clear l (fun i => (ns i).first)) :
    o.On (ul l (fun i => (ns i).world) h.tuned).toHSystem :=
  Ornament.On.ul l fun i => (ns i).mark

abbrev gather : Model o X :=
  ⟨_, _, mark h, h.step⟩

def Pool {s : Site P σ} (x : Point (gather h).world s)
    (xx : ∀ i, Point (ns i).world s) : Prop :=
  Slot l (fun i => (ns i).world) x.1 (fun i => (xx i).1)

lemma Pool.slot {h : Clear l (fun i => (ns i).first)} {s : Site P σ}
    {x : Point (gather h).world s} {xx} (hx : Pool h x xx) :
    Slot l (fun i => (ns i).world) x.1 (fun i => (xx i).1) := hx

lemma run_pool (t : Build X) (a : Packet (gather h).world t.args)
    (aa : ∀ i, Packet (ns i).world t.args)
    (ha : ∀ j, Pool h (a j) (fun i => aa i j)) :
    Pool h (t.run (gather h) a) (fun i => t.run (ns i) (aa i)) := by
  cases t with
  | copy _ x => exact h.slot x.2
  | move _ e => exact (ha ()).slot.act e
  | tensor => exact (ha false).slot.ten (ha true).slot
  | specialize v => exact (ha ()).slot.R v
  | blend _ r => exact (ha false).slot.mix (ha true).slot r
  | dilate _ r => exact (ha ()).slot.scale r

lemma score_gather (t : Request X)
    (a : Packet (gather h).world t.args) (b : Packet (gather h).world t.outs)
    (aa : ∀ i, Packet (ns i).world t.args) (bb : ∀ i, Packet (ns i).world t.outs)
    (ha : ∀ j, Pool h (a j) (fun i => aa i j))
    (hb : ∀ j, Pool h (b j) (fun i => bb i j))
    {v : EReal} (hv : ∀ᶠ i in (l : Filter I), score (ns i) t (aa i) (bb i) ≤ v) :
    score (gather h) t a b ≤ v := by
  cases t with
  | build t =>
    exact le_of_tendsto (EReal.tendsto_coe.mpr
      ((hb ()).slot.dist_lim (run_pool h t a aa ha).slot)) hv
  | close _ r =>
    rw [score]
    simp only [score] at hv
    exact iSup_le fun n => le_of_tendsto
      (EReal.tendsto_coe.mpr (((hb ()).slot.dist_lim (ha n).slot).sub_const (r n)))
      (hv.mono fun i hi => (le_iSup _ n).trans hi)
  | split =>
    exact le_of_tendsto (EReal.tendsto_coe.mpr
      ((ha ()).slot.dist_lim ((hb false).slot.ten (hb true).slot))) hv
  | opt A s =>
    obtain ⟨_,hr,lim⟩ := phi_lim h.tuned s (zz := fun i j => (aa i j).1)
      (fun j => (ha j).slot) (hb ()).slot
    exact ((ext_le_ext ..).mpr hr).trans
      (le_of_tendsto ((continuous_ext.tendsto _).comp lim) hv)

end

/-- Obtain a limit ballot assuming advancement to models with
tight first maps and Gaussian generic images. -/
lemma ballot {ms ns : I → Model o X}
    (h : Clear l (fun i => (ns i).first))
    (q : ∀ i, (tableau o X).Map (ms i) (ns i))
    (fog : ∀ i A (x : Point (ms i).world (none,A)), Fog ((q i).send x).1) :
    Nonempty ((tableau o X).Limit l ms) := by
  have ready (s : Site P σ) (xx : ∀ i, Point (ms i).world s) :
      ∃ x : Point (gather h).world s, (tableau o X).Bd xx →
        Pool h x (fun i => (q i).send (xx i)) := by
    rcases s with ⟨j,A⟩
    by_cases hb : (tableau o X).Bd xx
    swap
    · exact ⟨⟨0,centered_zero⟩, fun k => (hb k).elim⟩
    obtain ⟨n,hn⟩ := hb
    let B := fun i => (ns i).world
    let z : Row B j A := fun i => ((q i).send (xx i)).1
    have hz : UL.Bd l 0 z :=
      ⟨n,.of_forall fun i => (dist_comm ..).trans_le ((q i).small (hn i))⟩
    have k : Slot l B (load l B z) z := by
      cases j
      · have mist : Misty l (fun i => (B i).gen) ((array l B).F.obj A) z :=
          .of_fog hz (.of_forall fun i => fog i A (xx i))
        exact mist.sits
      · exact slot_some l B hz
    exact ⟨⟨_, k.centered (.of_forall fun i => ((q i).send (xx i)).2)⟩, fun _ => k⟩
  choose lim hl using ready
  exact ⟨{
    target := gather h
    lim := lim _
    small _ hx := le_of_tendsto (hl _ _ ⟨_,hx⟩).slot.norm_lim
      (.of_forall fun i => (q i).small (hx i))
    cost_le t a b ha hb _ hv := score_gather h t _ _
      (fun i j => (q i).send (a i j)) (fun i j => (q i).send (b i j))
      (fun j => hl _ _ (ha j)) (fun j => hl _ _ (hb j))
      (hv.mono fun i hi => ((q i).cost_le t _ _).trans hi) }⟩

lemma clear_of_fog {D : I → Rig} {B : ∀ i, Anchored P (D i) σ}
    (l : Ultrafilter I) (f : ∀ i, Step X (B i))
    (hf : ∀ i A (x : X.st none A), Centered x → Fog ((f i).map none x)) :
    Clear l f := by
  constructor
  intro A x hx
  have h : Misty l (fun i => (B i).gen) ((array l B).F.obj A) (fun i => (f i).map none x) :=
    .of_fog ⟨_, .of_forall fun i => (dist_comm ..).trans_le ((f i).norm_map hx).le⟩
      (.of_forall fun i => hf i A x hx)
  exact h.near

theorem compact (o : Ornament P) (X : Anchored P G σ) : Compact o X := by
  intro I _ l ms
  have (i : I) : ∃ (N : Model o X) (q : (tableau o X).Map (ms i) N),
      (∀ A (x : X.st none A), Centered x → Fog (N.first.map none x)) ∧
      (∀ A (x : Point (ms i).world (none,A)), Fog (q.send x).1) := by
    obtain ⟨_,_,h,f,t⟩ := turning o σ (ms i).world (ms i).mark
    exact ⟨(ms i).more f h, advance _ f h,
      fun _ _ hx => t.fog ((ms i).first.centered hx), fun _ x => t.fog x.2⟩
  choose ns q first fog using this
  exact ballot (ns := ns) (clear_of_fog l _ first) q fog

end Sat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
