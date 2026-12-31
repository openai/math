module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Pages
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Basic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Column.Realize

/-!
# The concrete pages with primitives

Apply the cell-wise and stack-wise primitive calculus in Chronicle.
Seams are needed not just on pins (physical cells), but virtually.
The Euler–Maclaurin cell-step identity gives exactly this.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

/-!
## Uniqueness on a fiber

Paper II. If strip derivatives vanish and values agree across all joins
(also for virtual cells), then the function is constant through.
For propagation across many cells in a block, we use that a field
short-periodic in virtual y is constant in y.
-/

@[expose] public noncomputable section

namespace HarmonicTransfer.FiberEquations

open Analysis.AsymptoticField Set
open scoped FastPack

private theorem chain {α : Type} (rank : α → ℕ) (a : α)
    (h : ∀ i, i = a ∨ ∃ j, rank j + 1 = rank i)
    {A : Type} (f : α → A) (step : ∀ j i, rank j + 1 = rank i → f j = f i)
    (i) : f i = f a := by
  induction e : rank i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    rcases h i with rfl | ⟨j, hj⟩
    · rfl
    exact (step _ _ hj).symm.trans (ih _ (Nat.succ_le_iff.mp (hj.trans e).le) _ rfl)

variable [Scale] {A : Type} {i o : A}
variable {f : Block → Strip → 𝓡 → 𝓡 → A}

theorem Join.post {B : Type} (h : Join i f o) (g : A → B) :
    Join (g i) (fun b s y q => g (f b s y q)) (g o) where
  inner := congrArg g h.inner
  outer := congrArg g h.outer
  kiss k := congrArg g (h.kiss k)

theorem Join.const_of_q (h : Join i f o)
    (hq : ∀ b s, ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom,
      f b s y q = f b s y s.start)
    (hy : ∀ b, (∀ y ∈ yBand.dom, f b .lf (y + eta) Strip.lf.start = f b .lf y Strip.lf.start) →
      ∀ y ∈ yBand.dom, f b .lf y Strip.lf.start = f b .lf 0 Strip.lf.start) :
    o = i ∧ ∀ b s, ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom, f b s y q = i := by
  let v b y := f b .lf y Strip.lf.start
  have one (b s) {y q} (ym : y ∈ yBand.dom) (qm : q ∈ qBand.dom) :
      f b s y q = v b y := by
    refine (hq b s y ym q qm).trans ?_
    refine chain Strip.rank .lf (by decide) (fun t => f b t y t.start) ?_ s
    exact fun a c ha => (hq _ a _ ym _ a.stop_mem).symm.trans (h.kiss (.strip b a c ha ym))
  have many (b : Block) : ∀ y ∈ yBand.dom, v b y = v b 0 := by
    cases hb : b.edge with
    | true => exact fun _ ym => h.kiss (.edge b hb ym)
    | false =>
      refine hy b fun _ ym => Eq.trans (h.kiss (.cell b hb ym)).symm ?_
      exact one b .rf ym Strip.rf.stop_mem
  have all (b) : v b 0 = i := by
    refine Eq.trans ?_ h.inner
    refine chain Block.rank .inner (by decide) (fun c => v c 0) ?_ b
    intro a c ha
    have ym := a.pre_end_mem
    exact (many a _ ym).symm.trans ((one a .rf ym Strip.rf.stop_mem).symm.trans
      (h.kiss (.block a c ha)))
  exact ⟨h.outer.symm.trans ((one _ _ zero_mem_yBand Strip.rf.stop_mem).trans (all _)),
    fun b s _ ym _ qm => (one b s ym qm).trans ((many b _ ym).trans (all b))⟩

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
  [NormedSpace 𝓡 X] {a : Tile X} {x : X} {y q : Band}

theorem Join.of_dq_fld {i o} (f : Block → Strip → TrigonometricField ((a.prod y.tile).prod q.tile))
    (hy : y.dom = yBand.dom) (hq : q.dom = qBand.dom) (hw : ‖eta‖ < y.radius) (hx : x ∈ a.dom)
    (hj : Join i (fun b s t u => f b s ((x, t), u)) o)
    (hd : ∀ b s, ∀ t ∈ yBand.dom, ∀ u ∈ qBand.dom,
      TrigonometricField.pd (0, 1) (f b s) ((x, t), u) = 0) :
    o = i ∧ ∀ b s, ∀ t ∈ yBand.dom, ∀ u ∈ qBand.dom, f b s ((x, t), u) = i := by
  apply hj.const_of_q
  · intro b s t ht u hu
    have ht' : (x, t) ∈ (a.prod y.tile).dom := ⟨hx, show t ∈ y.dom from hy.symm ▸ ht⟩
    exact q.const_of_pd (f b s) ht' (fun v hv => hd b s t ht v (hq ▸ hv))
      (hq.symm ▸ hu) (hq.symm ▸ s.start_mem)
  · intro b step t ht
    let g : TrigonometricField (a.prod y.tile) := TrigonometricField.slice Strip.lf.start (f b .lf)
    have e {r} (hr : r ∈ y.dom) : g (x, r) = f b .lf ((x, r), Strip.lf.start) :=
      TrigonometricField.slice_apply _
        (show Strip.lf.start ∈ q.dom from hq.symm ▸ Strip.lf.start_mem) ⟨hx, hr⟩
    have ht' : t ∈ y.dom := hy.symm ▸ ht
    have hz : 0 ∈ y.dom := hy.symm ▸ zero_mem_yBand
    rw [← e ht', ← e hz]
    refine y.periodic_const g hw (cpowN_pos _).ne' hx (fun r hr => ?_) ht' hz
    rw [e (y.add_mem_radius hr hw.le), e hr]
    exact step r (hy ▸ hr)

theorem Join.of_dq_pkt {i o} (f : Block → Strip → Packet ((a.prod y.tile).prod q.tile))
    (hy : y.dom = yBand.dom) (hq : q.dom = qBand.dom) (hw : ‖eta‖ < y.radius) (hx : x ∈ a.dom)
    (hj : Join i (fun b s t u => Packet.ev ((x, t), u) (f b s)) o)
    (hd : ∀ b s, ∀ t ∈ yBand.dom, ∀ u ∈ qBand.dom,
      Packet.ev ((x, t), u) (Packet.pd (0, 1) (f b s)) = 0) :
    o = i ∧ ∀ b s, ∀ t ∈ yBand.dom, ∀ u ∈ qBand.dom, Packet.ev ((x, t), u) (f b s) = i := by
  have h (l : Label) := Join.of_dq_fld (fun b s => f b s l) hy hq hw hx
    (i := i l) (o := o l) (hj.post (· l))
    (fun b s t ht u hu => congrArg (fun p : Pack Label 𝓒 => p l) (hd b s t ht u hu))
  exact ⟨Pack.ext fun l => (h l).1, fun b s t ht u hu => Pack.ext fun l =>
    (h l).2 b s t ht u hu⟩

end HarmonicTransfer.FiberEquations

end

noncomputable section
namespace HarmonicTransfer.FiberEquations

open Analysis.AsymptoticField

section Sound

/-!
## Soundness for physical and packet pages

Horizontal derivatives are local, even in tests across joins:
use that trace to a site commutes with horizontal derivatives,
reducing to locality on the base. Locality for vertical derivatives
requires no openness horizontally, so we use slices again.
-/

namespace Page

variable [Scale]
variable {X B L E : Type} [NormedCommRing B] [NormedAlgebra 𝓒 B]
  [NormedCommRing L] [NormedAlgebra 𝓒 L] [NormedCommRing E]
  {p : Page X B L E} {s t : Set X}
variable [TopologicalSpace X]

/-- Locality and slices to prove locality on the layer and across joins. -/
structure Slices (p : Page X B L E) : Prop where
  base (a) {s f g} : p.Patch s → p.Base s f g → p.Base s (p.dh a f) (p.dh a g)
  trace (b i) {y q} : y ∈ yBand.dom → q ∈ qBand.dom → ∃ e : L → B,
    (∀ f x, x ∈ p.dom → p.lev x b i y q f = p.ev x (e f)) ∧
    (∀ a f, e (p.dhL a f) = p.dh a (e f))

lemma Slices.site (h : p.Slices) (a i f o) (b : Site) :
    ∃ g, ∀ x ∈ p.dom,
      p.site x b (i, f, o) = p.ev x g ∧
      p.site x b (p.dh a i, p.dhL a f, p.dh a o) = p.ev x (p.dh a g) := by
  cases b with
  | inner => exact ⟨i, fun _ _ => ⟨rfl, rfl⟩⟩
  | outer => exact ⟨o, fun _ _ => ⟨rfl, rfl⟩⟩
  | layer b j y hy q hq =>
    obtain ⟨e, E, D⟩ := h.trace b j hy hq
    exact ⟨_, fun x hx => ⟨E f x hx, D a f ▸ E _ x hx⟩⟩

lemma Slices.joins (h : p.Slices) (a) {s i f o} (hs : p.Patch s) (hj : p.Joins s i f o) :
    p.Joins s (p.dh a i) (p.dhL a f) (p.dh a o) := by
  refine joins_of_link fun x hx b c l => ?_
  obtain ⟨f₁, e⟩ := h.site a i f o b
  obtain ⟨f₂, e'⟩ := h.site a i f o c
  rw [(e x (hs.sub hx)).2, (e' x (hs.sub hx)).2]
  refine h.base a hs ?_ x hx
  intro x hx
  rw [← (e x (hs.sub hx)).1, ← (e' x (hs.sub hx)).1]
  exact hj.link hx l

lemma Slices.layer (h : p.Slices) (a) {s f g} (hs : p.Patch s) (hl : p.Layer s f g) :
    p.Layer s (p.dhL a f) (p.dhL a g) := by
  intro x hx b i y hy q hq
  obtain ⟨e, E, D⟩ := h.trace b i hy hq
  rw [E _ x (hs.sub hx), E _ x (hs.sub hx), D, D]
  refine h.base a hs ?_ x hx
  intro x hx
  rw [← E _ x (hs.sub hx), ← E _ x (hs.sub hx)]
  exact hl x hx b i y hy q hq

end Page

open scoped FastPack

variable [Scale]
variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {b : Tile X}

open Set

lemma pd_local (v : X) {s} (hs : IsOpen s) {f g : TrigonometricField b}
    (h : EqOn f g s) {x} (hx : x ∈ s) (hb : x ∈ b.dom) :
    TrigonometricField.pd v f x = TrigonometricField.pd v g x :=
  TrigonometricField.pd_congr hb hb (h.eventuallyEq_of_mem (hs.mem_nhds hx)) v

section Fields

variable {Y Q : Tile 𝓡} {x : X} {y q : 𝓡}

abbrev tr (y q : 𝓡) : TrigonometricField ((b.prod Y).prod Q) →L[𝓒] TrigonometricField b :=
  (TrigonometricField.slice y).comp (TrigonometricField.slice q)

lemma ev_tr (f : TrigonometricField ((b.prod Y).prod Q))
    (hx : x ∈ b.dom) (hy : y ∈ Y.dom) (hq : q ∈ Q.dom) :
    f ((x, y), q) = tr y q f x :=
  ((TrigonometricField.slice_apply _ hy hx).trans (TrigonometricField.slice_apply _ hq ⟨hx, hy⟩)).symm

lemma tr_pd (f : TrigonometricField ((b.prod Y).prod Q)) (v : X) (y q) :
    tr y q (TrigonometricField.pd ((v, 0), 0) f) = TrigonometricField.pd v (tr y q f) := by
  simp only [tr, ContinuousLinearMap.comp_apply, TrigonometricField.pd_slice]

abbrev up : TrigonometricField b →L[𝓒] TrigonometricField
    ((b.prod Y).prod Q) := TrigonometricField.fst.comp TrigonometricField.fst

lemma ev_up (f : TrigonometricField b) (hx : x ∈ b.dom) (hy : y ∈ Y.dom) (hq : q ∈ Q.dom) :
    up (Y := Y) (Q := Q) f ((x, y), q) = f x :=
  (TrigonometricField.fst_apply (a := b.prod Y) (x := ((x, y), q)) _ ⟨⟨hx, hy⟩, hq⟩).trans
    (TrigonometricField.fst_apply _ ⟨hx, hy⟩)

lemma pd_up (f : TrigonometricField b) (v) :
    TrigonometricField.pd v (up (Y := Y) (Q := Q) f) = up (TrigonometricField.pd v.1.1 f) := by
  simp only [up, ContinuousLinearMap.comp_apply, TrigonometricField.pd_fst]

lemma dq_up (f : TrigonometricField b) :
    TrigonometricField.pd (0, 1) (up (Y := Y) (Q := Q) f) = 0 :=
  TrigonometricField.pd_fst_eq_zero _ rfl

end Fields

section Physical

attribute [local instance high] cacheFVol

variable [CellCap b] (et ex ea : X)

lemma fld_h (a) :
    (fld b et ex ea).dh a = TrigonometricField.pd (Column.fldDir et ex ea a) := by
  cases a <;> rfl

lemma fld_L (a f B i) :
    (fld b et ex ea).dhL a f B i = TrigonometricField.pd
      ((Column.fldDir et ex ea a, 0), 0) (f B i) := by
  cases a <;> rfl

lemma fld_slices : (fld b et ex ea).Slices where
  base a _ _ _ hs h := by
    rw [fld_h]
    exact fun x hx => pd_local _ hs.isOpen (fun x hx => h x hx) hx (hs.sub hx)
  trace B i y q hy hq :=
    ⟨fun f => tr y q (f B i), fun f _ hx => ev_tr (f B i) hx hy hq, fun a f => by
      simp only [fld_L, fld_h, tr_pd]⟩

lemma fld_lift (f B i) :
    (fld b et ex ea).lift f B i = up f :=
  liftF_apply f B i

theorem fld_sound : (fld b et ex ea).Sound where
  open_dom := b.isOpen
  extB := TrigonometricField.ext
  extL := fun h => funext₂ fun B i =>
    TrigonometricField.ext fun ((x, y), q) hx => h x hx.1.1 B i y hx.1.2 q hx.2
  norm_ev_le x f := TrigonometricField.norm_apply_le f x
  norm_lev_le x B i y q f := (TrigonometricField.norm_apply_le _ _).trans (strip_norm_le f B i)
  ev_alg _ _ := rfl
  lev_alg _ _ _ _ _ _ := rfl
  lev_lift f B i x y q hx hy hq := by
    rw [fld_lev, fld_lift]
    exact ev_up f hx hy hq
  lev_pitch _ _ _ _ _ := rfl
  dh_mul _ _ _ := by rw [fld_h, TrigonometricField.pd_mul]
  dhL_mul _ _ _ := by
    funext B i
    simp only [Pi.add_apply, Pi.mul_apply, fld_L, TrigonometricField.pd_mul]
  dq_mul _ _ := funext₂ fun _ _ => TrigonometricField.pd_mul ..
  dh_comm _ _ _ := by rw [fld_h, fld_h]; exact TrigonometricField.pd_comm ..
  dhL_comm _ _ _ := by
    funext B i
    simp only [fld_L]
    exact TrigonometricField.pd_comm ..
  dq_dhL _ _ := by
    funext B i
    simp only [fld_L, fld_dq]
    exact TrigonometricField.pd_comm ..
  dhL_lift _ _ := by
    funext B i
    rw [fld_L, fld_lift, fld_lift, pd_up, fld_h]
  dq_lift _ := by
    funext B i
    rw [fld_dq, fld_lift, dq_up]
    rfl
  dhL_pitch _ := by
    funext B i
    rw [fld_L]
    exact TrigonometricField.pd_const ..
  dq_pitch := funext₂ fun _ _ => TrigonometricField.pd_const ..
  base_dh := (fld_slices ..).base
  layer_dh := (fld_slices ..).layer
  layer_dq {_ f g} hs h x hx B i y hy _ hq :=
    vertical_congr (f B i) (g B i) ⟨hs hx, hy⟩ hq (h x hx B i y hy)
  joins_dh := (fld_slices ..).joins

end Physical

section Packet

/-- A tile direction or the angle (`none`). -/
def d : Option X → Packet b →L[𝓒] Packet b
  | some v => Packet.pd v
  | none => Packet.da

lemma d_mul (a) (f g : Packet b) : d a (f * g) = d a f * g + f * d a g := by
  cases a
  · exact Packet.da_mul ..
  · exact Packet.pd_mul ..

lemma d_comm (a a') (f : Packet b) : d a (d a' f) = d a' (d a f) := by
  cases a <;> cases a'
  · rfl
  · exact (Packet.pd_da ..).symm
  · exact Packet.pd_da ..
  · exact Packet.pd_comm ..

lemma d_local (a) {f g : Packet b} {s} (hs : IsOpen s)
    (h : ∀ x ∈ s, Packet.ev x f = Packet.ev x g) {x} (hx : x ∈ s) (hb : x ∈ b.dom) :
    Packet.ev x (d a f) = Packet.ev x (d a g) := by
  refine Pack.ext fun i => ?_
  have e : EqOn (f i) (g i) s := fun x hx => DFunLike.congr_fun (h x hx) i
  cases a
  · exact congrArg (Label.im i • ·) (e hx)
  · exact pd_local _ hs e hx hb

lemma d_constant (a) (z : 𝓒) : d a (algebraMap _ (Packet b) z) = 0 :=
  Leibniz.alg _ (d_mul _) _

lemma pkt_alg (x) (z : 𝓒) :
    Packet.ev x (algebraMap _ (Packet b) z) = algebraMap _ _ z := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    ← map_one (Packet.ev x : Packet b →+* _)]
  rfl

variable {Y Q : Tile 𝓡}

def horizontal (a : Option X) : Option ((X × 𝓡) × 𝓡) := a.map fun v => ((v, 0), 0)

lemma d_up (a) (f : Packet b) :
    d (horizontal a) (Pack.map (up (Y := Y) (Q := Q)) f) = Pack.map up (d a f) := by
  cases a with
  | none => exact Packet.da_map ..
  | some v => exact Pack.ext fun _ => pd_up _ ((v, 0), 0)

lemma tr_d (a y q) (f : Packet ((b.prod Y).prod Q)) :
    Pack.map (tr y q) (d (horizontal a) f) = d a (Pack.map (tr y q) f) := by
  cases a with
  | none => exact (Packet.da_map ..).symm
  | some v => exact Pack.ext fun _ => tr_pd _ v y q

attribute [local instance high] cacheSampleRing cacheSample

variable (et ex : X)
  (m : SampleVol b Y Q →L[𝓒] SampleVol b Y Q)
  (t : SampleVol b Y Q →L[𝓒] Packet b)

abbrev sample := packet b Y Q et ex (sampleLift b Y Q) m t

def pdirection : Axis → Option X
  | .time => some et
  | .space => some ex
  | .angle => none

lemma p_h (a) : (sample et ex m t).dh a = d (pdirection et ex a) := by
  cases a <;> rfl

lemma p_L (a f B i) :
    (sample et ex m t).dhL a f B i = d (horizontal (pdirection et ex a)) (f B i) := by
  cases a <;> rfl

lemma p_q (f B i) : (sample et ex m t).dq f B i = d (some (0, 1)) (f B i) := rfl

variable (hY : Y.dom = yBand.dom) (hQ : Q.dom = qBand.dom)
include hY hQ

lemma p_slices : (sample et ex m t).Slices where
  base a _ _ _ hs h := by
    rw [p_h]
    exact fun x hx => d_local _ hs.isOpen h hx (hs.sub hx)
  trace B i y q hy hq := by
    rw [← hY] at hy
    rw [← hQ] at hq
    refine ⟨fun f => Pack.map (tr y q) (f B i),
      fun f _ hx => Pack.ext fun j => ev_tr (f B i j) hx hy hq, ?_⟩
    intro a f
    simp only [p_L, p_h, tr_d]

lemma sample_sound : (sample et ex m t).Sound where
  open_dom := b.isOpen
  extB := Packet.ext_ev
  extL := fun h => funext₂ fun B i => Packet.ext_ev fun ((x, y), q) hx => by
    have hy : y ∈ Y.dom := hx.1.2
    have hq : q ∈ Q.dom := hx.2
    exact h x hx.1.1 B i y (hY ▸ hy) q (hQ ▸ hq)
  norm_ev_le x f := Packet.norm_ev_le x f
  norm_lev_le x B i y q f := (Packet.norm_ev_le _ _).trans (strip_norm_le f B i)
  ev_alg _ _ := pkt_alg ..
  lev_alg _ _ _ _ _ _ := pkt_alg ..
  lev_lift f B i x y q hx hy hq := by
    rw [← hY] at hy
    rw [← hQ] at hq
    exact Pack.ext fun j => ev_up (f j) hx hy hq
  lev_pitch _ _ _ _ _ := pkt_alg ..
  dh_mul _ _ _ := by rw [p_h, d_mul]
  dhL_mul _ _ _ := by
    funext B i
    simp only [Pi.add_apply, Pi.mul_apply, p_L, d_mul]
  dq_mul _ _ := funext₂ fun _ _ => Packet.pd_mul ..
  dh_comm _ _ _ := by rw [p_h, p_h]; exact d_comm ..
  dhL_comm _ _ _ := by
    funext B i
    simp only [p_L]
    exact d_comm ..
  dq_dhL _ _ := by
    funext B i
    simp only [p_L, p_q]
    exact d_comm ..
  dhL_lift _ _ := by
    funext B i
    rw [p_L, p_h]
    exact d_up ..
  dq_lift f := funext₂ fun _ _ => Pack.ext fun j => dq_up (f j)
  dhL_pitch _ := by
    funext B i
    rw [p_L]
    exact d_constant ..
  dq_pitch := funext₂ fun _ _ => d_constant (some (0, 1)) _
  base_dh := (p_slices _ _ _ _ hY hQ).base
  layer_dh := (p_slices _ _ _ _ hY hQ).layer
  layer_dq {_ f g} hs h x hx B i y hy q hq :=
    Pack.ext fun j =>
      vertical_congr (f B i j) (g B i j) ⟨hs hx, hY.symm ▸ hy⟩ (hQ.symm ▸ hq)
        (fun q hq => DFunLike.congr_fun (h x hx B i y hy q (hQ ▸ hq)) j)
  joins_dh := (p_slices _ _ _ _ hY hQ).joins

theorem sample_page : (pktSample b Y Q et ex).Sound :=
  sample_sound _ _ _ _ hY hQ

end Packet

attribute [local instance high] cacheVol

theorem pkt_sound [CellCap b] (et ex : X) : (pkt b et ex).Sound := by
  unfold pkt
  rw [Column.liftV_sample]
  exact sample_sound _ _ _ _ rfl rfl

end Sound

open scoped FastPack

variable [Scale]
variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-! ## Stack primitives -/

attribute [local instance high] cacheVol cacheFVol

variable {b : Tile X} [CellCap b]

lemma pkt_stack (et ex : X) : (pkt b et ex).Stack where
  toSound := pkt_sound et ex
  joins_mount f := fun _ hx => {
    inner := ev_first_mount f hx
    outer := ev_last_mount f hx
    kiss k := k.ev_mount f hx
  }
  dq_mount f := funext₂ fun B i => (dq_mount_real f B i).trans
    ((algebraMap_smul 𝓒 _ _).symm.trans (Algebra.smul_def _ _))
  join_unique {s f o} hs hj hd := by
    have j {x} (hx : x ∈ s) := Join.of_dq_pkt f rfl rfl eta_short
      (hs hx) (hj x hx) (fun a i z hz q hq => (hd x hx a i z hz q hq).trans (map_zero _))
    refine ⟨fun x hx a i z hz q hq => ?_, fun _ hx => (j hx).1⟩
    rw [map_zero, ← map_zero ((pkt b et ex).ev x)]
    exact (j hx).2 a i z hz q hq

lemma fld_stack (et ex ea : X) : (fld b et ex ea).Stack where
  toSound := fld_sound et ex ea
  joins_mount f := fun _ hx => {
    inner := first_mountF f hx
    outer := last_mountF f hx
    kiss k := k.q_mountF f hx
  }
  dq_mount f := funext₂ fun B i => (dq_mountF f B i).trans
    ((algebraMap_smul 𝓒 _ _).symm.trans (Algebra.smul_def _ _))
  join_unique {s f o} hs hj hd := by
    have j {x} (hx : x ∈ s) := Join.of_dq_fld f rfl rfl eta_short
      (hs hx) (hj x hx) (hd x hx)
    exact ⟨fun _ hx => (j hx).2, fun _ hx => (j hx).1⟩

omit [Scale] in
public theorem pagesTheory : PagesTheory where
  fld_stack := @fld_stack
  pkt_stack := @pkt_stack
  pktSample_sound _ _ _ hy hq et ex := sample_page et ex hy hq

end HarmonicTransfer.FiberEquations

end

end OAI.MathematicalPhysics.NavierStokes
