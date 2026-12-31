module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MemoryStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MemoryGeometry
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Relations

/-!
# Phase memory: using the API

Specializations, pointwise/plain operations and bookkeeping lemmas.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace HarmonicTransfer

open Analysis.AsymptoticField Filter Set Topology Memory Packet
open scoped FastPack

variable [Scale] {c : Chart}

/-!
### Vertical operations at plain rates

We can operate on the plain (low only) output of a complete lane integral: take vertical
(y) primitives, and apply Euler-Maclaurin operators for the discrete array of cells.
We use field and packet operations of Cell. Also a simpler version of lane primitives
themselves for plain packets.
-/

namespace Packet.Pays

variable {X : Type} {X₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {b : Tile X} {x : X} {D : Set X} {m : 𝓡 → ℝ} {r n : ℝ}

private theorem plain_jet {f : Packet b} (h : Pays (.box D x) f n) (hD : 0 ∈ D) (i : Label) :
    JetBound D (f i) x (n * LWeight.low.w i) := by
  let := b.model; let := b.finite
  have hj := (h.sees i).cjet hD
  rwa [Key.dem_box] at hj

local notation "box(" D ", " r ")" => Key.box (Set.prod D (Set.ofPred (fun d : 𝓡 => ‖d‖ ≤ r)))

section
variable (k : Band) {f : Packet (b.prod k.tile)}

private theorem band_across (hx : x ∈ b.dom) (i : Label) :
    Across (fun z p => f i (z, p)) x k.dom :=
  ⟨_, b.isOpen, hx, (f i).reg⟩

variable (hD : 0 ∈ D) (hr : 0 ≤ r)
    (hf : ∀ p ∈ k.dom, Pays (box(D, r) (x, p)) f (m p))
include hD hr hf

private theorem band_part {a y : 𝓡} (ha : a ∈ k.dom) (hy : y ∈ k.dom) (hb : Budget a y m n)
    {g : Packet (b.prod k.tile)}
    (hg : ∀ i z, z ∈ b.dom → ∀ q ∈ k.dom, g i (z, q) = intervalIntegral a q (fun p => f i (z, p))) :
    Pays (box(D, r) (x, y)) g (max n (r * m y)) := by
  have hx := (hf y hy).mem
  let := b.model; let := b.finite
  refine ⟨hx, fun i => ?_⟩
  rw [Key.dem_box, max_mul_of_nonneg _ _ ((box(D, r) _).weight.nonneg _), mul_assoc]
  refine Key.Sees.box (((band_across k (f := f) hx.1 i).endpt k.tile.isOpen k.ordConnected ha hy
    (hb.mul_const (LWeight.low.nonneg i)) hD hr
    (fun t ht => (hf _ (k.ordConnected.uIcc_subset ha hy ht)).plain_jet
      ⟨hD, norm_zero.trans_le hr⟩ i)).congr ?_)
  filter_upwards [(b.prod k.tile).isOpen.mem_nhds hx] with z hz using hg i z.1 hz.1 z.2 hz.2

private theorem total {l u : 𝓡} (hl : l ∈ k.dom) (hu : u ∈ k.dom) (hb : Budget l u m n) :
    Pays (.box D x) (Pack.map (k.integ l u) f) n := by
  let := b.model; let := b.finite
  have hx : x ∈ b.dom := (hf l hl).mem.1
  have hi := k.ordConnected.uIcc_subset hl hu
  refine ⟨hx, fun i => ?_⟩
  rw [Key.dem_box, Pack.map_apply]
  refine Key.Sees.box (((band_across k (f := f) hx i).complete hi
    (hb.mul_const (LWeight.low.nonneg i)) ?_).congr ?_)
  · intro t ht
    exact ((hf t (hi ht)).plain_jet ⟨hD, norm_zero.trans_le hr⟩ i).left
      (fun _ hv => ⟨hv, norm_zero.trans_le hr⟩)
  · filter_upwards [b.isOpen.mem_nhds hx] with z hz using k.integ_apply (f i) hl hu hz

end

section
variable {f : b.Ypk}

/-- Euler-Maclaurin correction is small along fibers. -/
theorem emY_sub_box {D' : Set (X × 𝓡)}
    (hf : ∀ y ∈ yBand.dom, Pays (.box D' (x, y)) f n) (hD : 0 ∈ D')
    {y} (hy : y ∈ yBand.dom) :
    Pays (.box D' (x, y)) (emY f - f) (‖eta‖ / yBand.radius * n) := by
  have hx := (hf y hy).mem
  let := b.model
  refine ⟨hx, fun i => ?_⟩
  rw [Key.dem_box, mul_assoc, Pack.sub_apply, emY, Pack.map_apply]
  refine Key.Sees.box ⟨(TrigonometricField.jet _ hx).reg, fun vs hv => ?_⟩
  have e (ls) : yBand.em eta (TrigonometricField.pds ls (f i)) =
    TrigonometricField.pds ls (yBand.em eta (f i)) := by
    induction ls with
    | nil => rfl
    | cons v vs ih =>
      simp only [TrigonometricField.pds, ContinuousLinearMap.comp_apply]
      rw [yBand.em_pd eta_short, ih]
  change (x, y) ∈ b.ySlab.dom at hx
  rw [← TrigonometricField.pds_apply _ _ hx, map_sub, ← e]
  refine yBand.point_em_sub _ hx.1 (fun p hp => ?_) eta_short hy
  rw [TrigonometricField.pds_apply _ _ (show (x, p) ∈ b.ySlab.dom from (hf p hp).mem)]
  exact ((hf p hp).plain_jet hD i).bound vs hv

variable (hD : 0 ∈ D) (hr : 0 ≤ r)
    (hf : ∀ p ∈ yBand.dom, Pays (box(D, r) (x, p)) f (m p))
include hD hr hf

theorem intY_box (e : Block) (hb : Budget 0 e.len m n) :
    Pays (.box D x) (intY e f) n :=
  total yBand hD hr hf zero_mem_yBand e.len_mem hb

theorem priY_box {y} (hy : y ∈ yBand.dom) (hb : Budget 0 y m n) :
    Pays (box(D, r) (x, y)) (priY f) (max n (r * m y)) :=
  band_part yBand hD hr hf zero_mem_yBand hy hb fun i z hz q hq => by
    rw [priY, Pack.map_apply]
    exact yBand.prim_apply _ hz hq

end

section
variable [CellCap b] {f : b.Qpkt} {z : X × 𝓡} {P' : Set (X × 𝓡)}
    (hP : 0 ∈ P') (hr : 0 ≤ r)
    (hf : ∀ p ∈ qBand.dom, Pays (box(P', r) (z, p)) f (m p))
include hP hr hf

theorem intQ_box (hb : Budget qBand.lo qBand.hi m n) :
    Pays (.box P' z) (intQ f) n :=
  total b.qBand hP hr hf b.qBand.lo_mem b.qBand.hi_mem hb

theorem loQ_box {q} (hq : q ∈ qBand.dom) (hb : Budget qBand.lo q m n) :
    Pays (box(P', r) (z, q)) (loQ f) (max n (r * m q)) :=
  band_part b.qBand hP hr hf b.qBand.lo_mem hq hb fun i x hx p hp => by
    rw [loQ, Pack.map_apply]
    exact b.qBand.prim_apply _ hx hp

theorem hiQ_box {q} (hq : q ∈ qBand.dom) (hb : Budget q qBand.hi m n) :
    Pays (box(P', r) (z, q)) (hiQ f) (max n (r * m q)) := by
  rw [← neg_neg (hiQ f)]
  refine (band_part b.qBand hP hr hf b.qBand.hi_mem hq hb.symm ?_).neg
  intro i x hx p hp
  rw [hiQ, Pack.neg_apply, Pack.map_apply, TrigonometricField.neg_apply, b.qBand.upper_apply _ hx hp]
  exact (intervalIntegral_symm (b.qBand.ni_interval _ hx hp b.qBand.hi_mem)).symm

end
end Packet.Pays

/-! ### Chart estimates -/

namespace Packet.Pays

variable {b : Tile TZ} {m : ℝ}

lemma liftY {f : Packet b} {x : TZ} (hf : Pays (c.box x) f m)
    {y} (hy : y ∈ yBand.dom) :
    Pays (c.boxY (x, y)) (liftY f) m := by
  have hx : (x, y) ∈ b.ySlab.dom := ⟨hf.mem, hy⟩
  exact hf.fst_box (c.dir_zero _) hx (fun _ h => h.1)

section

variable [CellCap b]

lemma liftQ {f : b.Ypk} {x : TZY} (hf : Pays (c.boxY x) f m)
    {q} (hq : q ∈ qBand.dom) :
    Pays (c.boxQ (x, q)) (liftQ f) m := by
  have hx : (x, q) ∈ b.qSlab.dom := ⟨hf.mem, hq⟩
  exact hf.fst_box (c.dirY_zero _) hx (fun _ h => h.1)

lemma proto (c : Chart) (a : Atlas) {x} (hx : x ∈ b.qSlab.dom) :
    Pays (c.boxQ x) (a.proto : b.Qpkt) (max 1 ‖a.v x.2‖) := by
  apply single_zero hx
  refine Key.Sees.box (((a.jet _ hx.2).comp_snd (p := x) (fun _ hd => le_trans hd.2
    c.inv_B_le)).ofReal.congr ?_)
  filter_upwards [b.qSlab.isOpen.mem_nhds hx] using fun _ hz => a.protoFld_apply hz

end

private lemma dirs {x : TZ} {d : 𝓡}
    (h : ‖d‖ ≤ (c.τ x.1)⁻¹) : d • Frame.et ∈ c.dir x :=
  ⟨by simpa [Frame.et_base], by simpa [Frame.et_base] using (c.dir_zero x).2⟩

private lemma dirz {x : TZ} {d : 𝓡}
    (h : ‖d‖ ≤ (c.ζ x)⁻¹) : d • Frame.ez ∈ c.dir x :=
  ⟨by simpa [Frame.ez_base] using (c.dir_zero x).1, by simpa [Frame.ez_base]⟩

section

variable {f : Packet b} {x : TZ}

lemma dt_box (hf : Pays (c.box x) f m) :
    Pays (c.box x) (dt f) (c.τ x.1 * m) :=
  hf.pd_cost (c.dir_zero _) (c.τ_pos _) fun _ hd => dirs hd

lemma dz_box (hf : Pays (c.box x) f m) :
    Pays (c.box x) (dz f) (c.ζ x * m) :=
  hf.pd_cost (c.dir_zero _) (c.ζ_pos _) fun _ hd => dirz hd

end

section

variable {f : b.Ypk} {x : TZY}

lemma dz_boxY (hf : Pays (c.boxY x) f m) :
    Pays (c.boxY x) (dz f) (c.ζ x.1 * m) :=
  hf.pd_cost (c.dirY_zero _) (c.ζ_pos _) fun d hd => ⟨dirz hd, by
    simpa [Frame.ez_prod] using (c.dirY_zero x).2⟩

end

section
variable [CellCap b] {f : b.Qpkt} {x : TZYQ}

lemma dt_boxQ (hf : Pays (c.boxQ x) f m) :
    Pays (c.boxQ x) (dt f) (c.τ x.1.1.1 * m) :=
  hf.pd_cost (c.dirQ_zero _) (c.τ_pos _) fun d hd => ⟨⟨dirs hd, by
    simpa [Frame.et_prod] using (c.dirQ_zero x).1.2⟩,
    by simpa [Frame.et_prod] using (c.dirQ_zero x).2⟩

lemma dz_boxQ (hf : Pays (c.boxQ x) f m) :
    Pays (c.boxQ x) (dz f) (c.ζ x.1.1 * m) :=
  hf.pd_cost (c.dirQ_zero _) (c.ζ_pos _) fun d hd => ⟨⟨dirz hd, by
    simpa [Frame.ez_prod] using (c.dirQ_zero x).1.2⟩,
    by simpa [Frame.ez_prod] using (c.dirQ_zero x).2⟩

end

section

variable {f : b.Ypk} {x : TZ}

lemma emY_sub (h : ∀ y ∈ yBand.dom, Pays (c.boxY (x, y)) f m) {y} (hy : y ∈ yBand.dom) :
    Pays (c.boxY (x, y)) (emY f - f) (‖eta‖ / yBand.radius * m) :=
  emY_sub_box h (c.dirY_zero _) hy

lemma emY (h : ∀ y ∈ yBand.dom, Pays (c.boxY (x, y)) f m) {y} (hy : y ∈ yBand.dom) :
    Pays (c.boxY (x, y)) (emY f) m := by
  have hs := (emY_sub h hy).mono (mul_le_of_le_one_left (h y hy).nonneg
    ((div_le_one yBand.radius_pos).mpr eta_short.le))
  simpa using hs.add_same (h y hy)

lemma intY (h : ∀ y ∈ yBand.dom, Pays (c.boxY (x, y)) f m) (e : Block) :
    Pays (c.box x) (intY e f) (‖e.len‖ * m) :=
  intY_box (c.dir_zero _) c.y_pos.le h e
    (by simpa using Budget.const 0 e.len (h _ zero_mem_yBand).nonneg)

/-- Bounds scaled by block length. -/
lemma lowY (h : ∀ y ∈ yBand.dom, Pays (c.boxY (x, y)) f m) (e : Block)
    {y : 𝓡} (hy : y ∈ yBand.dom) :
    Pays (c.boxY (x, y)) (lowY e f) (‖e.len‖ * m) := by
  have hm := (h y hy).nonneg
  rw [lowY_apply]
  split
  · exact (zero (h y hy).mem).mono (mul_nonneg (norm_nonneg _) hm)
  · rename_i he
    rw [Block.len_eq_one (by simpa using he), norm_one, one_mul]
    exact (priY_box (c.dir_zero _) c.y_pos.le h hy (Budget.const _ _ hm)).mono (max_le
      (mul_le_of_le_one_left hm (by simpa using yBand.norm_le hy))
      (mul_le_of_le_one_left hm c.y_le))

lemma uppY (h : ∀ y ∈ yBand.dom, Pays (c.boxY (x, y)) f m) (e : Block)
    {y : 𝓡} (hy : y ∈ yBand.dom) :
    Pays (c.boxY (x, y)) (uppY e f) (‖e.len‖ * m) := by
  rw [uppY_apply]
  exact (((intY h e).liftY hy).sub (lowY h e hy)).mono (max_le le_rfl le_rfl)

lemma uppY_tail (h : ∀ y ∈ yBand.dom, Pays (c.boxY (x, y)) f m)
    {e : Block} (he : e.edge = false) {y : 𝓡} (hy : y ∈ yBand.dom) :
    Pays (c.boxY (x, y)) (HarmonicTransfer.uppY e f) (max ‖1-y‖ c.y * m) := by
  have hm := (h y hy).nonneg
  rw [max_mul_of_nonneg _ _ hm]
  rw [← neg_neg (HarmonicTransfer.uppY e f)]
  exact (band_part yBand (c.dir_zero _) c.y_pos.le h yBand.hi_mem hy
    (Budget.const y 1 hm).symm (neg_uppY he _)).neg

end

section
variable [CellCap b] [LanePrimitive] {f : b.Qpkt} {x : TZY} {a : Atlas}
  (hc : c.Good x.1.1)
  (h : ∀ q ∈ qBand.dom, Pays (c.key a (x, q)) f m)
include hc h

lemma intQ : Pays (c.boxY x) (intQ f) m :=
  let hm := (h _ qBand.lo_mem).nonneg
  (intQ_budget hc h (Budget.const _ _ hm)).mono
    (mul_le_of_le_one_left hm qBand.norm_len)

lemma loQ {q : 𝓡} (hq : q ∈ qBand.dom) : Pays (c.key a (x, q)) (loQ f) m :=
  let hm := (h _ hq).nonneg
  (loQ_budget hc h hq (Budget.const _ _ hm)).mono (max_le
    (mul_le_of_le_one_left hm (qBand.diam qBand.lo_mem hq))
    (mul_le_of_le_one_left hm c.inv_B_le))

lemma hiQ {q : 𝓡} (hq : q ∈ qBand.dom) : Pays (c.key a (x, q)) (hiQ f) m :=
  let hm := (h _ hq).nonneg
  (hiQ_budget hc h hq (Budget.const _ _ hm)).mono (max_le
    (mul_le_of_le_one_left hm (qBand.diam hq qBand.hi_mem))
    (mul_le_of_le_one_left hm c.inv_B_le))

lemma priQ (s : Strip) {q : 𝓡} (hq : q ∈ qBand.dom) :
    Pays (c.key a (x, q)) (priQ s f) m := by
  rw [HarmonicTransfer.priQ]
  split
  · exact hiQ hc h hq
  · exact loQ hc h hq

end

end Packet.Pays

/-! ### Periodicity under free transport -/

namespace Span

variable (w : Span)

variable [Retarded]

lemma roll_apply {v : 𝓡} (hv : ‖v‖ ≤ 1) (f : Packet w.slab)
    (i : Label) {x : TZ} (hx : x ∈ w.slab.dom) :
    w.roll v f i x = intervalIntegral w.lo x.1 (fun s => w.fade s • f i (ray v x s)) :=
  w.rollFld_apply hv (f i) hx

lemma rollQ_apply [CellCap w.slab] (hs : w.Small) (a : Atlas) (f : w.slab.Qpkt)
    (i : Label) {x} (hx : x ∈ w.slab.qSlab.dom) :
    w.rollQ a f i x = intervalIntegral w.lo x.1.1.1 (fun s => w.fade s • f i (a.ray x s)) :=
  w.rollQFld_apply hs a (f i) hx
end Span

namespace Span

variable {w : Span}

theorem before_mem {t} (ht : t ∈ w.tile.dom) : uIcc w.lo t ⊆ w.tile.dom :=
  w.ordConnected.uIcc_subset w.lo_mem ht

theorem ray_mem (v) {x} (hx : x ∈ w.slab.dom) {s} (hs : s ∈ uIcc w.lo x.1) :
    ray v x s ∈ w.slab.dom := ⟨before_mem hx.1 hs, trivial⟩

theorem rayQ_mem [CellCap w.slab] (a : Atlas) {x} (hx : x ∈ w.slab.qSlab.dom)
    {s} (hs : s ∈ uIcc w.lo x.1.1.1) : a.ray x s ∈ w.slab.qSlab.dom :=
  ⟨⟨ray_mem _ hx.1.1 hs, hx.1.2⟩, hx.2⟩

theorem da_roll (w : Span) (v) (f) : Packet.da (w.roll v f) = w.roll v (Packet.da f) :=
  Pack.ext fun _ => (map_smul (w.rollFld v) _ _).symm

end Span

namespace Packet.ZPeriodic

variable {w : Span} {p : 𝓡}

private lemma path (v) (x : TZ) (s) :
    ray v (x + (0, p)) s = ray v x s + (0, p) := by
  simp [ray, add_right_comm]

private lemma pathQ (a : Atlas) (x : TZYQ) (s) :
    a.ray (x + (((0, p), 0), 0)) s = a.ray x s + (((0, p), 0), 0) := by
  simp [Atlas.ray, path]

variable [Retarded]

theorem roll {f : Packet w.slab} (h : ZPeriodic p f) {v} (hv : ‖v‖ ≤ 1) :
    ZPeriodic p (w.roll v f) := by
  simp [ZPeriodic, Frame.ez_base] at h ⊢
  intro i x hx hx'
  rw [w.roll_apply hv _ _ hx', w.roll_apply hv _ _ hx, Prod.fst_add, add_zero]
  refine intervalIntegral_congr (fun s hs => ?_)
  have hs' := Span.ray_mem v hx' (s := s) (by rw [Prod.fst_add, add_zero]; exact hs)
  rw [path] at hs' ⊢
  rw [h i (Span.ray_mem v hx hs) hs']

theorem rollQ [CellCap w.slab] {f : w.slab.Qpkt} (h : ZPeriodic p f) (h₀ : w.Small)
    (a : Atlas) : ZPeriodic p (w.rollQ a f) := by
  simp [ZPeriodic, Frame.ez_prod, Frame.ez_base] at h ⊢
  intro i x hx hx'
  have t : (x + (((0, p), 0), 0)).1.1.1 = x.1.1.1 := add_zero _
  rw [w.rollQ_apply h₀ _ _ _ hx', w.rollQ_apply h₀ _ _ _ hx, t]
  refine intervalIntegral_congr (fun s hs => ?_)
  have hs' := Span.rayQ_mem a hx' (by rw [t]; exact hs)
  rw [pathQ] at hs' ⊢
  rw [h i (Span.rayQ_mem a hx hs) hs']

end Packet.ZPeriodic

/-! ### Horizontal constancy of cruising speed -/

namespace Memory.Atlas

variable (a : Atlas) {b : Tile TZ} [CellCap b]

theorem pd_proto {d : TZYQ} (hd : d.2 = 0) :
    Packet.pd d (a.proto : b.Qpkt) = 0 := by
  rw [proto, Packet.pd_single, protoFld, TrigonometricField.pd_snd_eq_zero _ hd, Pack.single_zero]

theorem dt_proto : Packet.dt (a.proto : b.Qpkt) = 0 := a.pd_proto rfl

theorem dz_proto : Packet.dz (a.proto : b.Qpkt) = 0 := a.pd_proto rfl

theorem da_proto : Packet.da (a.proto : b.Qpkt) = 0 := by
  rw [proto, Packet.da_single, map_zero, zero_smul, Pack.single_zero]

theorem periodic_proto (p : 𝓡) : Packet.ZPeriodic p (a.proto : b.Qpkt) := by
  refine Packet.periodic_single _ (fun x h k => ?_)
  rw [protoFld_apply _ k, protoFld_apply _ h, Prod.snd_add, Prod.smul_snd,
    show (Frame.ez : TZYQ).2 = 0 from rfl, smul_zero, add_zero]

end Memory.Atlas
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
