module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.YLease
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Lyric
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Kit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rigging
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Boarded

import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Clear.Bites
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Woven
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Stamps
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.OK.Glaze
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Taps
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Widths
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Slatted
import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Trellis
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Accuracy

/-!
# Completing the lease and manifest proofs

Finish the remaining transports and wiring. See `Overture.program`
and `getOverture`.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

open Studio Scale Pixel

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [HasContact K]
variable {R : Rates K} {A : Aura K} {I : ℕ → Type}

/-!
## Handing off receipts

We relax the fee on a receipt by pushing the source vector along
the directed system. A manifest declaration handles promotion.
For a guided deterministic fleet, this identifies the window
action with the move.
-/

section Handoff

open Lens Fabric
open scoped ENNReal

variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}
variable {U : Raw P b T}
variable {l : Line U I R} {a : Dust (U.F I)}

local notation "bar₀" => P.hbar I b
local notation "sc₀" => hyperScore I K

variable {w : Writer (U.F I)} {p : Entry I K}
variable {z : Zrows p.brush.teeth} {X Y : U.ambient I} {t t' : HD I K}

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
open Score in
theorem bill_at_root (t : HD I K) : t + (sc₀).bill .root = t := by
  simp [bill]

theorem Writer.Receipts.at_root
    (recpt : w.Receipts l)
    (valid : p.Valid R)
    (ht : (bar₀).High t) (ht' : (bar₀).High t') (k : t + p.fee ≤ t')
    (hx : X ∈ U.w t) (h : p.Inscribed l t' z X Y) :
    (w.op p z).Writes t t' (eta _ _ X) (eta _ _ Y) := by
  have le : t ≤ t'-p.fee := le_sub_iff_add_le.mpr k
  have hi := ht.up l.seed.ok le (ht'.1.sub ((bar₀).null_mark _ _))
  have f : (w.op p z).Writes (t'-p.fee) t' (eta _ _ X) (eta _ _ Y) := by
    have g := recpt p valid z _ (bill_at_root _) hi (l.mono ht hi le hx)
      (Y := Y) (by rwa [sub_add_cancel])
    rwa [sub_add_cancel] at g
  refine ⟨k,U.tap_mem l.seed (bill_at_root _) ht hx,f.tgt,?_⟩
  rw [← (w.op p z).pre_apply le f.fits,up_rf]
  exact f.eqn

variable {m : Mask a.X} {L : LieQuotient K} {S : Finset (Place ℚ)} {F : Fleet a.X}

theorem Writer.handoff
    (recpt : w.Receipts l) (decl : w.Declares R m)
    (gu : m.Guides L S F) (det : m.Deterministic L S)
    (valid : p.Valid R)
    {r α} (envoy : Envoy S p.x p.y p.edge r) (letter : Letter L α) (le : p.fee ≤ r)
    {d : HZ} {v} (hd : Q.intReal ≤ d.intReal) (round : Round d z v)
    (tags : p.Exhibits v (fun _ _ => α))
    (ht : (bar₀).High t) (ht' : (bar₀).High t') (k : t + r ≤ t')
    (hx : X ∈ U.w t) (h : p.Inscribed l t' z X Y)
    {X' : ((U.F I).w t).space} {Y' : ((U.F I).w t').space}
    (ex : X'.val = eta _ _ X) (ey : Y'.val = eta _ _ Y)
    (g : a.Good {p.wall}) {e x} (he : Den e)
    (rep : (g.win t).Rep e (((U.F I).rf {p.wall} t).f X') x) :
    (g.win t').Rep (d*e) (((U.F I).rf {p.wall} t').f Y')
      (((F.move α p.x p.y p.edge r).map k).f x) := by
  obtain ⟨_,o,prom,gear⟩ := decl p valid hd round
  have eq : F.move α p.x p.y p.edge r = o.pay le :=
    det letter envoy (gu letter envoy) ((gear _ tags).pay le)
  have le' := (add_le_add_right le _).trans k
  have f := recpt.at_root valid ht ht' le' hx h
  rw [← ex,← ey] at f
  rw [eq, ← f.eqn]
  exact prom.rep le' he rep

end Handoff

/-!
## Proof of the lease and manifest

Transport etching hypotheses: through ink they become
respectively remnants and an inscription on a high tap.
Thus the face results and the writer handoff apply.
-/

section Leaseholder

open Filter

local notation "F" => A.ink.F I
local notation "D" => A.ink.dust I A.veil

variable (A I R) in
/-- Prerequisites on the grids, geometry, taps and slots. -/
structure Overture : Prop where
  clear : A.ink.Clear I
  line : Line A.ink I R
  liftable : Liftable A.ink I R
  ready : ∀ p : Entry I K, p.Valid R → p.Ready (A.ink.dust I A.veil)
  covered (s) : ((A.ink.dust I A.veil).fog s).Covered
  focus : FocusAPI K
  ghost : Light.GhostAPI R

variable {h : A.StageLights R} {q : QBatch I}

namespace Entry

variable {p : Entry I K} {d d' : HD I K} {f f' : ∀ n, I n → Paint K}
variable {t : A.Tableau d f} {t' : A.Tableau d' f'}
variable {X Y : A.ink.ambient I} {Z : (A.ink.F I).W d} {Z' : (A.ink.F I).W d'}

theorem ToothLow.trove {r} (low : p.ToothLow h q t Z r)
    (hr : ∀ᶠ n in uf.f, 1 ≤ r n)
    (hx : Z.val = Lens.eta _ _ X) :
    Trove A p d r X := by
  unfold ToothLow at low
  filter_upwards [low,h.readEtch_compat q t Z hx,A.T.eventually hr,A.T.eventually t.quarto,
    A.T.eventually t.draw.eventually] with ω low ink one hi eq
  intro n i
  rw [eq i]
  intro j
  obtain ⟨v,hv,g⟩ := low i j
  refine ⟨v,hv,?_⟩
  rw [← ink]
  exact (parchment h).daub_sub (hi i) (Subtype.property _)
    ((parchment h).room (hi i).high one hv) g

theorem ToothMove.inscribed (l : Line A.ink I R)
    {z} (m : p.ToothMove h q t t' Z Z' z) (le : d ≤ d')
    (hx : Z.val = Lens.eta _ _ X) (hy : Z'.val = Lens.eta _ _ Y)
    (y : Y ∈ A.ink.w d') :
    p.Inscribed l d' z X Y := by
  unfold ToothMove at m
  have k := A.T.eventually ((t.draw.le t'.draw).mp le)
  filter_upwards [m,h.readEtch_compat q t Z hx,h.readEtch_compat q t' Z' hy,k,
    A.ink.mem_w.mp y,A.T.eventually t'.quarto,A.T.eventually t'.draw.eventually]
    with ω g ink ink' le y hi eq i
  refine ⟨y i,fun j => ?_⟩
  dsimp only
  rw [eq i,← ink,← ink']
  exact (parchment h).daub_match (hi i).1
    (h.mono _ (le i).1 (Subtype.property _)) (Subtype.property _) (g i j)

end Entry

namespace Overture

variable (o : Overture R A I)
include o

private theorem tap {d f} (t : A.Tableau d f) (Z : (F).W d) :
    ∃ X ∈ A.ink.w d, Z.val = Lens.eta _ _ X := by
  obtain ⟨x,y,e⟩ := ((o.clear.ok.cast I).w_high _ t.high).ge Z.property
  exact ⟨x,y,e.symm⟩

variable [Grid.Theory]

private theorem low (face : A.dye.Face R)
    {p : Entry I K} (v : p.Valid R) (ok : (D).OK)
    {d f} {t : A.Tableau d f} {Z r s} (b : BudgetedAt r s)
    (low : p.ToothLow h q t Z r) :
    ((F).castZ {p.wall} d Z).val ∈ (ok.ball {p.wall} d).b s := by
  obtain ⟨X,hx,e⟩ := o.tap t Z
  have mir := (low.trove b.one e).mirrorsLow h o.clear face o.line t.canonical b
  have k := mir.ball v (o.ready p v) (o.covered s) o.focus (bill_at_root d) t.high hx
  rwa [(F).castZ_val, show (⟨Z.val,Z.property.1⟩ : ((F).w d).space) =
    ⟨_,A.ink.tap_mem o.line.seed (bill_at_root d) t.high hx⟩ from Subtype.ext e]

theorem program (h : A.StageLights R) (face : A.dye.Face R) (q : QBatch I)
    {m : Mask (D).X} (b : m.Bottom) :
    m.Manifest R ∧ ∀ {l S M}, m.Guides l S M → m.Deterministic l S → YLease h q l S M := by
  obtain ⟨_,receipt,decl⟩ := b.launch o.line o.liftable o.ready o.focus
  refine ⟨⟨_,decl,receipt.resonates (rehearsed h o.clear face o.line o.ghost)⟩,?_⟩
  intro l S M gu det
  constructor
  · intro p v ok d f t Z s r hs hr qp
    exact o.low face v ok ⟨hs,hr,qp⟩
  · intro p v g r α env fee letter a z w large round tags d d' f f' k t t' Z Z' read e x he rep
    obtain ⟨X,hx,x⟩ := o.tap t Z
    obtain ⟨Y,hy,y⟩ := o.tap t' Z'
    have le : d ≤ d' := (le_add_of_nonneg_right env.fee_nonneg).trans k
    exact Writer.handoff receipt decl gu det v env letter fee large round tags t.high t'.high k
      hx (read.inscribed o.line le x y hy) (X' := ⟨_,Z.property.1⟩) (Y' := ⟨_,Z'.property.1⟩)
      x y g he rep

end Overture
end Leaseholder

/-!
## Volume and liftability
-/

section Wiring

open Filter
open scoped ENNReal _root_.Topology

variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}
variable {U : Raw P b T}

local notation "bar₀" => P.hbar I b

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
/-- Volume bound suffices to absorb the loss from pie gaps. -/
theorem quiet
    (h : U.OK) (q : QBatch I) (t : HD I K) (ht : (bar₀).High t)
    (qp : QP' (fun n => ∑ᶠ i, Raw.vol P b (reps t n i))) :
    Tendsto (fun n =>
      s n * ∑ᶠ i, ENNReal.ofReal (blur n) * (E n).length (U.X n (reps t n i)))
      uf.f (𝓝 0) := by
  have := q.finite
  let v n i := Raw.vol P b (reps t n i)
  have nn (n i) : 0 ≤ v n i := finprod_nonneg fun _ =>
    div_nonneg (le_max_right ..) (h.pos _).le
  have qp : QP' (fun n => (s n).toReal * U.c n * ∑ᶠ i, v n i) := by
    change QP (uf.cls (fun n => (s n).toReal * U.c n) * uf.cls (fun n => ∑ᶠ i, v n i))
    exact QP.mul h.qp qp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds weight_tendsto
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [blur_space' qp 1, (((draw t).high P b).mp ht)] with n k hi
  have d : 0 < (Scale.q n : ℝ) := by exact_mod_cast zero_lt_one.trans (q_gt_one n)
  have est : ((s n).toReal * U.c n * ∑ᶠ i, v n i) * blur n ≤ (unit n)⁻¹ := by
    rw [pow_one] at k
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (blur_pos n).le).trans
      (k.trans (inv_anti₀ (unit_pos n) (Real.log_le_self d.le)))
  apply le_trans _ (ENNReal.ofReal_le_ofReal est)
  refine le_of_eq ?_
  rw [← mul_finsum, mul_comm _ (blur n), ENNReal.ofReal_mul (blur_pos n).le]
  rw [mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (h.finite n), mul_left_comm]
  congr 2
  let := Fintype.ofFinite (I n)
  rw [mul_finsum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (h.nonneg n) (nn n i))]
  exact Finset.sum_congr rfl fun i _ => h.length _ _ (hi i)

theorem liftable (l : Line U I R)
    (sl : ∀ n x, Slatted (U.X n) (P.bar b).High (mark x))
    (gen : ∀ d, (bar₀).Generated (fun e => ((U.F I).w e).space) d)
    (cov : (U.F I).Covered) :
    Liftable U I R where
  sl := sl
  gen := gen
  late _ v := v.late_ample P b l.seed.ok
  boost p v q a _ hi := by
    obtain ⟨u,w,h,h'⟩ := v.widen P b a l.seed.ok hi
    exact ⟨u,((w.waive cov).cut (p.cuts_subset q)).monic,h,h'⟩

end Wiring

/-!
## Getting all the prerequisites together

From Boarded and the geometric, grid and frame tools.
-/

section GetOverture

open Fabric

namespace Entry
variable [ForestTheorem]
variable {B : Type} [Ring B] {F : Fabric B (HD I K)}
variable {p : Entry I K} {panel : Panel K}

/-- Splice a fleetline buoy as a first test. -/
private theorem first (fleet : FleetlineAPI K)
    (h : F.Loom (panel.bed I) (hRoad I K)) (loupe : F.Loupe)
    (v : p.Valid R) :
    F.Spots {p.wall} (fun S => ∃ a : Buoy I K, a.Floats ∧ S = {mark p.x a.pole,p.wall}) := by
  let l : Route (HP I K) (HS I K) := .cons (.edge p.y p.x (turn p.edge)) .nil

  have hl : l.Legal (hRoad I K) := by
    have road : hRoad I K p.y p.x (turn p.edge) := v.2.short.turn
    simp [l,v.1.symm,road,turn_nonneg.mpr v.2.nn]
  have hi : p.x ∉ l.pay := by simp [l,v.1]
  have eq : l.cuts = {p.wall} := by simp [l,wall]
  rw [← eq]
  intro d z t
  apply h.strict_far h.bounds loupe hl hi z
  intro k
  obtain ⟨a,g,-,w⟩ := fleet.wide k
  exact ⟨_,a.pole_nonneg,w,t _ ⟨a,g,by rw [eq]⟩
    (F.covers_subset (Set.subset_insert ..))⟩

/-- Then propagate across the edge to see a pair. -/
private theorem spot (fleet : FleetlineAPI K)
    (u : panel.Use F) (loupe : F.Loupe)
    (v : p.Valid R) (mesh : Mesh K) :
    F.Spots {p.wall} (p.tests mesh) := by
  apply (first fleet u.loom loupe v).trans
  rintro _ ⟨a,fa,rfl⟩ -
  obtain ⟨b,-,-,prop⟩ := fleet.propagate fa v.2.nn v.2.short
  let q : Duo I K := ⟨p.x,p.y,a,b,mesh,v.1⟩
  have g := u.guard (.seam_mark v.1 v.2.nn a.pole_nonneg v.2.short) (prop le_rfl v.1)
  rw [Set.pair_comm] at g
  have j : {mark p.x a.pole,p.wall} ⊆ p.cut q := by
    rintro _ (rfl|rfl)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert ..)
    · exact Set.mem_insert ..

  refine Spots.of_cover ⟨q,⟨rfl,rfl⟩,rfl,rfl⟩ (F.covers_subset j) (Covers.ofGuards ?_)
  rintro _ (rfl|rfl|rfl) nn
  · exact F.guard_mem (Set.mem_insert_of_mem _ rfl) nn
  · exact F.guard_mem (Set.mem_insert ..) nn
  · exact g

end Entry

local notation "D" => A.ink.dust I A.veil

theorem getOverture (rig : Rigging) (kit : Kit R)
    (h : A.StageLights R) (c : A.ink.Clear I) (air : A.ink.Air I)
    {panel : Panel K} (board : (D).Boarded panel.Use) : Overture R A I := by
  cases rig
  have line : Line A.ink I R := {
    c.ok with
    signed n := h.fixture.decorated.signed _
    test := HaveRect.test _
    glue := kit.packet
    finiteI := c.batch.finite
    quiet _ ht := quiet c.ok c.batch _ ht (c.good ht).qp
  }
  have lift := liftable line (fun n => (c.ok.source n).slatted)
    ((A.P.woven I A.b).generate (c.ok.fueled air c.batch)) board.raw.loom.covered
  refine ⟨c,line,lift,?_,fun s => (board.fog_use s).loom.covered,kit.focus,kit.ghost⟩
  intro p v
  have fog (s) : ((D).fog s).Loupe :=
    c.bite_loupe air (board.cloud s) board.root (board.toOK.b_le s)
  exact v.ready (Entry.spot kit.fleetline board.raw (c.ok.loupe I) v)
    (fun mesh s => Entry.spot kit.fleetline (board.fog_use s) (fog s) v mesh)
    (fun _ forest => board.good (fun _ u => u.loom.reg forest))
    board.raw.toHWeft board.X_use.toHWeft

end GetOverture

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
