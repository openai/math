module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VerticalPacketOperators
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ContinuousStripCoordinate

/-!
# Full-stack primitives

These encode the layer integration on all strips of all blocks in §A16.
`mount` is the lower primitive (virtual off-grid heights are filled in using
`emY`; see `HarmonicTransfer.Integral`). At orientation reversals the primitive always
uses positive width: a derivative in the local `q` therefore recovers the
density times `eta * s.sgn`.

First the definitions for packet data, then the seam properties. Finally the
plain-field versions: obtained by putting the data on a single mode. We
record their formulas in terms of ordinary strip integrals as well.
Bounds (including locality) and horizontal commutations are in `OpVert`.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter Topology

variable [Scale]

open scoped FastPack
open ContinuousLinearMap

variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {a : Tile X}

variable [CellCap a]

/-- Strip data over the layer. -/
abbrev Tile.Vol (a : Tile X) [CellCap a] := Block → Strip → a.Qpkt

abbrev Vol := slab.Vol

/-- Effective density per block: strip total with Euler-Maclaurin correction. -/
def effY : (Strip → a.Qpkt) →L[𝓒] a.Ypk := emY.comp totalQ

def effV : a.Vol →L[𝓒] (Block → a.Ypk) := .pi fun b => effY.comp (proj b)

/-- Integral over all strips, cells, blocks. -/
def totalV : a.Vol →L[𝓒] Packet a := totalY.comp effV

/-- Incomplete integral from the leading face to a variable point of the stack. -/
def mount : a.Vol →L[𝓒] a.Vol :=
  .pi fun b => .pi fun s =>
    liftQ.comp ((startY b).comp effV) + eta • ((startQ s).comp (proj b))

/-- Constant in all vertical variables. -/
def liftV : Packet a →L[𝓒] a.Vol :=
  .pi fun _ => .pi fun _ => liftQ.comp liftY

/-- Evaluation at a single strip point. -/
def StripGridPoint.dip (p : StripGridPoint) (q : 𝓡) : a.Vol →L[𝓒] Packet a :=
  (dipY p.y).comp ((dipQ q).comp ((proj p.strip :
     (Strip → a.Qpkt) →L[𝓒] a.Qpkt).comp (proj p.block)))

/-- Agree at strip endpoints. -/
@[expose] def Tile.Vol.Seam (f : a.Vol) : Prop :=
  ∀ ⦃p p' : StripGridPoint⦄, p.Adj p' →
    p.dip p.strip.stop f = p'.dip p'.strip.start f

theorem effY_apply (f : Strip → a.Qpkt) : effY f = emY (totalQ f) := by
  simp only [effY, comp_apply]

@[simp]
theorem effV_apply (f : a.Vol) (b : Block) : effV f b = effY (f b) := by
  simp only [effV, pi_apply, comp_apply, proj_apply]

theorem totalV_apply (f : a.Vol) : totalV f = totalY (effV f) := by
  simp only [totalV, comp_apply]

theorem mount_apply (f : a.Vol) (b : Block) (s : Strip) :
    mount f b s = liftQ (startY b (effV f)) + eta • startQ s (f b) := by
  simp only [mount, pi_apply, add_apply, smul_apply, comp_apply, proj_apply]

@[simp]
theorem liftV_apply (f : Packet a) (b : Block) (s : Strip) :
    liftV f b s = liftQ (liftY f) := by
  simp only [liftV, pi_apply, comp_apply]

theorem StripGridPoint.dip_apply (p : StripGridPoint) (q : 𝓡) (f : a.Vol) :
    p.dip q f = dipY p.y (dipQ q (f p.block p.strip)) := by
  simp only [dip, comp_apply, proj_apply]

/-! ## Vertical derivative and faces -/

theorem dq_mount_real (f : a.Vol) (b : Block) (s : Strip) :
    dq (mount f b s) = (eta * s.sgn) • f b s := by
  simp only [mount_apply, map_add, dq_liftQ, ContinuousLinearMap.map_smul_of_tower,
    dq_startQ, zero_add, mul_smul]

private theorem sgn_eq (s : Strip) :
    algebraMap 𝓡 𝓒 s.sgn = s.sgn := by
  unfold Strip.sgn
  split
  · rw [map_neg, map_one]
  · rw [map_one]

theorem dq_mount (f : a.Vol) (b : Block) (s : Strip) :
    dq (mount f b s) = ((eta : 𝓒) * s.sgn) • f b s := by
  rw [dq_mount_real, ← algebraMap_smul 𝓒, map_mul, sgn_eq]

theorem Tile.Vol.norm_apply_le (f : a.Vol) (b : Block) (s : Strip) :
    ‖f b s‖ ≤ ‖f‖ :=
  (norm_le_pi_norm _ _).trans (norm_le_pi_norm f b)

theorem Tile.Vol.norm_le_iff (f : a.Vol) {R : ℝ} :
    ‖f‖ ≤ R ↔ ∀ b s, ‖f b s‖ ≤ R := by
  simp only [pi_norm_le_iff_of_nonempty]

@[simp] theorem liftV_one : liftV (a := a) 1 = 1 := by
  funext b s; simp only [liftV_apply, liftY_one, liftQ_one, Pi.one_apply]

theorem liftV_mul (f g : Packet a) : liftV (f * g) = liftV f * liftV g := by
  funext b s; simp only [Pi.mul_apply, liftV_apply, liftY_mul, liftQ_mul]

@[simp] theorem StripGridPoint.dip_one (p : StripGridPoint) (q : 𝓡) : p.dip (a := a) q 1 = 1 := by
  simp only [dip_apply, Pi.one_apply, dipY_one, dipQ_one]

theorem StripGridPoint.dip_mul (p : StripGridPoint) (q : 𝓡) (f g : a.Vol) :
    p.dip q (f * g) = p.dip q f * p.dip q g := by
  simp only [dip_apply, Pi.mul_apply, dipY_mul, dipQ_mul]

@[simp] theorem StripGridPoint.dip_liftV (p : StripGridPoint) (q : 𝓡) (f : Packet a) :
    p.dip q (liftV f) = f := by
  simp only [dip_apply, liftV_apply, dipY_liftY, dipQ_liftQ]

theorem seam_liftV (f : Packet a) : Tile.Vol.Seam (liftV f) := by
  intro p p' _; simp only [StripGridPoint.dip_liftV]

theorem Tile.Vol.Seam.add {f g : a.Vol} (hf : Seam f) (hg : Seam g) :
    Seam (f + g) := by
  intro p p' h; simp only [map_add, hf h, hg h]

theorem Tile.Vol.Seam.neg {f : a.Vol} (hf : Seam f) : Seam (-f) := by
  intro p p' h; simp only [map_neg, hf h]

theorem Tile.Vol.Seam.sub {f g : a.Vol} (hf : Seam f) (hg : Seam g) :
    Seam (f - g) := by
  intro p p' h; simp only [map_sub, hf h, hg h]

/-! ### Boundary and seam values of the primitive -/

section

omit [Scale]

variable {I M : Type} [Fintype I] [LinearOrder I] [AddCommMonoid M]

private theorem prefix_empty (f : I → M) {i} (h : ∀ j, i ≤ j) :
    ∑ j with j < i, f j = 0 :=
  Finset.sum_eq_zero fun j hj => ((h j).not_gt (Finset.mem_filter.mp hj).2).elim

private theorem prefix_add (f : I → M) (i : I) :
    (∑ j with j < i, f j) + f i = ∑ j with j ≤ i, f j := by
  have e : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
    ext j
    simp [le_iff_eq_or_lt]
  rw [e, Finset.sum_insert (by simp), add_comm]

private theorem prefix_last (f : I → M) {i} (h : ∀ j, j ≤ i) :
    (∑ j with j ≤ i, f j) = ∑ j, f j := by
  rw [Finset.filter_true_of_mem (fun j _ => h j)]

end

/-- Bookkeeping variant of `startY`: include the primitive even on edges.
Then `y = b.len` gives the end of the block; the primitives agree on cells. -/
@[expose] def prefixY (i : Block) (f : Block → a.Ypk) : a.Ypk :=
  liftY (∑ j with j < i, intY j (f j)) + priY (f i)

section

omit [CellCap a]

theorem dipY_prefixY {b : Block} {y : 𝓡} (hy : b.edge → y = 0) (f : Block → a.Ypk) :
    dipY y (startY b f) = dipY y (prefixY b f) := by
  rw [startY_apply, prefixY, lowY_apply]
  split
  · rename_i hb
    rw [hy hb, map_add, map_add, map_zero, dipY_zero_priY]
  · rfl

theorem dipY_left (b : Block) (f : Block → a.Ypk) :
    dipY 0 (prefixY b f) = ∑ j with j < b, intY j (f j) := by
  simp only [prefixY, map_add, dipY_liftY, dipY_zero_priY, add_zero]

theorem dipY_right (b : Block) (f : Block → a.Ypk) :
    dipY b.len (prefixY b f) = ∑ j with j ≤ b, intY j (f j) := by
  simp only [prefixY, map_add, dipY_liftY, dipY_len_priY]
  exact prefix_add (fun j => intY j (f j)) b

end

theorem dipQ_left (s : Strip) (f : Strip → a.Qpkt) :
    dipQ s.start (startQ s f) = ∑ j with j < s, intQ (f j) := by
  simp only [startQ_apply, map_add, dipQ_liftQ, dipQ_start_priQ, add_zero]

theorem dipQ_right (s : Strip) (f : Strip → a.Qpkt) :
    dipQ s.stop (startQ s f) = ∑ j with j ≤ s, intQ (f j) := by
  simp only [startQ_apply, map_add, dipQ_liftQ, dipQ_stop_priQ]
  exact prefix_add (fun j => intQ (f j)) s

theorem prefixY_eff_step (b : Block) (f : a.Vol) {y} (hy : y ∈ yBand.dom) :
    dipY y (prefixY b (effV f)) + eta • dipY y (totalQ (f b)) =
      dipY (y + eta) (prefixY b (effV f)) := by
  simp only [prefixY, map_add, dipY_liftY]
  rw [add_assoc]
  refine congrArg (_ + ·) ?_
  rw [effV_apply, effY_apply, ← priY_emY_step (totalQ (f b)) hy, add_sub_cancel]

namespace LayerCharging

private def Face.sip (p : Face) (f : a.Vol) :=
  dipY p.y (dipQ p.q (f p.block p.strip))

private theorem sip_mount (f : a.Vol) (p : Face) :
    p.sip (mount f) =
      dipY p.y (startY p.block (effV f)) +
      eta • dipY p.y (dipQ p.q (startQ p.strip (f p.block))) := by
  simp only [Face.sip, mount_apply, map_add, dipQ_liftQ,
    ContinuousLinearMap.map_smul_of_tower]

private theorem left (f : a.Vol) (b y) :
    (Face.mk b .lf y false).sip (mount f) = dipY y (startY b (effV f)) := by
  have he : ∀ j : Strip, .lf ≤ j := fun _ => Nat.zero_le _
  simp only [sip_mount, Face.q, Bool.false_eq_true, ↓reduceIte, dipQ_left,
    prefix_empty _ he, map_zero, smul_zero, add_zero]

private theorem right (f : a.Vol) (b : Block) {y} (hy : y ∈ yBand.dom) (he : b.edge → y = 0) :
    (Face.mk b .rf y true).sip (mount f) = dipY (y + eta) (prefixY b (effV f)) := by
  have hr : ∀ j : Strip, j ≤ .rf := by intro j; cases j <;> decide
  simp only [sip_mount, Face.q, ↓reduceIte, dipQ_right,
    prefix_last _ hr, ← totalQ_apply,
    dipY_prefixY he, prefixY_eff_step _ _ hy]

/-- The primitive respects even the extended seams needed for charging. -/
private theorem Kiss.sip_mount {p p' : Face} (hk : Kiss p p') (f : a.Vol) :
    p.sip (mount f) = p'.sip (mount f) := by
  have hy := hk.y_left
  cases hk with
  | strip _ s s' adj =>
    have h (j : Strip) : j ≤ s ↔ j < s' := by
      change j.rank ≤ s.rank ↔ j.rank < s'.rank
      rw [← adj, Nat.lt_succ_iff]
    simp only [LayerCharging.sip_mount, Face.q, Bool.false_eq_true, ↓reduceIte,
      dipQ_left, dipQ_right, h]
  | cell b hb hy =>
    rw [right _ _ hy (by simp [hb]), left, dipY_prefixY (b := b) (by simp [hb])]
  | edge b he =>
    simp only [left, startY_apply, lowY_apply, he, ↓reduceIte, add_zero, dipY_liftY]
  | block b b' adj =>
    have he (hb : b.edge) : b.len - eta = 0 := by rw [Block.len_eq_eta hb, sub_self]
    rw [right _ _ hy he, sub_add_cancel, dipY_right, left, dipY_prefixY (fun _ => rfl),
      dipY_left]
    have h (j : Block) : j ≤ b ↔ j < b' := by
      change j.rank ≤ b.rank ↔ j.rank < b'.rank
      rw [← adj, Nat.lt_succ_iff]
    simp only [h]

private theorem Face.sip_first (f : a.Vol) : Face.first.sip (mount f) = 0 := by
  rw [Face.first, left, dipY_prefixY (fun _ => rfl), dipY_left]
  exact prefix_empty _ fun _ => Nat.zero_le _

private theorem Face.sip_last (f : a.Vol) : Face.last.sip (mount f) = totalV f := by
  have e : 0 + eta = Block.outer.len := zero_add _
  rw [Face.last, right _ _ zero_mem_yBand (fun _ => rfl), e, dipY_right,
    totalV_apply, totalY_apply]
  exact prefix_last _ (by intro j; cases j <;> decide)

private theorem Face.read (p : Face) (hy : p.y ∈ yBand.dom)
    (f : a.Vol) {x} (hx : x ∈ a.dom) :
    Packet.ev ((x, p.y), p.q) (f p.block p.strip) = Packet.ev x (p.sip f) :=
  Pack.ext fun i =>
    ((dipY_apply _ i hx hy).trans (dipQ_apply (f p.block p.strip) i ⟨hx, hy⟩ p.q_mem)).symm

theorem Kiss.ev_mount {p p' : Face} (hk : Kiss p p') (f : a.Vol) {x} (hx : x ∈ a.dom) :
    Packet.ev ((x, p.y), p.q) (mount f p.block p.strip) =
      Packet.ev ((x, p'.y), p'.q) (mount f p'.block p'.strip) := by
  rw [p.read hk.y_left _ hx, p'.read hk.y_right _ hx, hk.sip_mount]

end LayerCharging
open LayerCharging

theorem ev_first_mount (f : a.Vol) {x} (hx : x ∈ a.dom) :
    Packet.ev ((x, 0), Strip.lf.start) (mount f .inner .lf) = Packet.ev x (0 : Packet a) := by
  have h := Face.first.read zero_mem_yBand (mount f) hx
  rw [Face.sip_first] at h
  simpa only [Face.first, Face.q, Bool.false_eq_true, ↓reduceIte] using h

theorem ev_last_mount (f : a.Vol) {x} (hx : x ∈ a.dom) :
    Packet.ev ((x, 0), Strip.rf.stop) (mount f .outer .rf) = Packet.ev x (totalV f) := by
  have h := Face.last.read zero_mem_yBand (mount f) hx
  rw [Face.sip_last] at h
  simpa only [Face.last, Face.q, ↓reduceIte] using h

theorem seam_mount (f : a.Vol) : Tile.Vol.Seam (mount f) := by
  intro _ _ h
  simpa only [Face.sip, StripGridPoint.face, Face.q, Bool.false_eq_true, ↓reduceIte, StripGridPoint.dip_apply]
    using h.kiss.sip_mount f

theorem first_mount (f : a.Vol) :
    StripGridPoint.first.dip StripGridPoint.first.strip.start (mount f) = 0 := by
  simpa only [StripGridPoint.dip_apply, StripGridPoint.first, Face.first, Face.q, Face.sip,
    Bool.false_eq_true, ↓reduceIte] using Face.sip_first f

theorem last_mount (f : a.Vol) :
    StripGridPoint.last.dip StripGridPoint.last.strip.stop (mount f) = totalV f := by
  simpa only [StripGridPoint.dip_apply, StripGridPoint.last, Face.last, Face.q, Face.sip, ↓reduceIte] using
    Face.sip_last f

/-! ## Plain fields -/

abbrev Tile.FVol (a : Tile X) [CellCap a] := Block → Strip → TrigonometricField a.qSlab

def coeffV (i : Label) : a.Vol →L[𝓒] a.FVol :=
  .piMap fun _ => .piMap fun _ => Pack.proj 𝓒 i

def singleV (i : Label) : a.FVol →L[𝓒] a.Vol :=
  .piMap fun _ => .piMap fun _ => Pack.singleL 𝓒 i

def liftF : TrigonometricField a →L[𝓒] a.FVol :=
  (coeffV 0).comp (liftV.comp (Pack.singleL 𝓒 0))

def totalF : a.FVol →L[𝓒] TrigonometricField a :=
  (Pack.proj 𝓒 0).comp (totalV.comp (singleV 0))

def mountF : a.FVol →L[𝓒] a.FVol :=
  (coeffV 0).comp (mount.comp (singleV 0))

@[simp] theorem coeffV_apply (i) (f : a.Vol) (b) (s) :
    coeffV i f b s = f b s i := by
  simp only [coeffV, coe_piMap', Pi.map, Pack.proj_apply]

@[simp] theorem singleV_apply (i) (f : a.FVol) (b) (s) :
    singleV i f b s = Pack.single i (f b s) := by
  simp only [singleV, coe_piMap', Pi.map, Pack.singleL_apply]

theorem liftF_eq (f : TrigonometricField a) : liftF f = coeffV 0 (liftV (Pack.single 0 f)) := by
  simp only [liftF, comp_apply, Pack.singleL_apply]

theorem totalF_eq (f : a.FVol) : totalF f = totalV (singleV 0 f) 0 := by
  simp only [totalF, comp_apply, Pack.proj_apply]

theorem mountF_eq (f : a.FVol) : mountF f = coeffV 0 (mount (singleV 0 f)) := by
  simp only [mountF, comp_apply]

theorem liftF_apply (f : TrigonometricField a) (b s) :
    liftF f b s = TrigonometricField.fst (TrigonometricField.fst f) := by
  rw [liftF_eq, coeffV_apply, liftV_apply, liftQ_coeff, liftY_coeff, Pack.single_self]

theorem coeffV_liftV (f : Packet a) (i) : coeffV i (liftV f) = liftF (f i) := by
  funext b s; rw [coeffV_apply, liftV_apply, liftQ_coeff, liftY_coeff, liftF_apply]

theorem LayerCharging.Kiss.q_mountF {p p' : Face} (hk : Kiss p p') (f : a.FVol) {x} (hx : x ∈ a.dom) :
    mountF f p.block p.strip ((x, p.y), p.q) =
      mountF f p'.block p'.strip ((x, p'.y), p'.q) := by
  simp only [mountF_eq, coeffV_apply]
  exact DFunLike.congr_fun (hk.ev_mount (singleV 0 f) hx) 0

theorem first_mountF (f : a.FVol) {x} (hx : x ∈ a.dom) :
    mountF f .inner .lf ((x, 0), Strip.lf.start) = 0 := by
  rw [mountF_eq, coeffV_apply]
  exact DFunLike.congr_fun (ev_first_mount (singleV 0 f) hx) 0

theorem last_mountF (f : a.FVol) {x} (hx : x ∈ a.dom) :
    mountF f .outer .rf ((x, 0), Strip.rf.stop) = totalF f x := by
  rw [mountF_eq, coeffV_apply, totalF_eq]
  exact DFunLike.congr_fun (ev_last_mount (singleV 0 f) hx) 0

theorem dq_mountF (f : a.FVol) (b s) :
    TrigonometricField.pd (0, 1) (mountF f b s) = (eta * s.sgn) • f b s := by
  rw [mountF_eq, coeffV_apply, ← dq_coeff, dq_mount_real, Pack.smul_apply, singleV_apply,
    Pack.single_self]

/-! ### Decomposing the field primitives into parts -/

@[expose] public section

namespace StackParts

variable (f : a.FVol)

/-- Total of density over strips in one cell (still to be multiplied by η). -/
def line (b : Block) : TrigonometricField a.ySlab := ∑ i, a.qBand.total (f b i)

def corrected (b : Block) := yBand.em eta (line f b)

/-- Integral over a block. -/
def full (b : Block) := yBand.integ 0 b.len (corrected f b)

/-- Like `full`, but from the start of the block up to a cell. -/
def half (b : Block) := if b.edge then 0 else yBand.prim (corrected f b)

/-- Integral from the bottom of the stack up to the start of a cell. -/
def plate (b : Block) := TrigonometricField.fst (∑ j with j < b, full f j) + half f b

/-- Incomplete integral within a single cell (still to be multiplied by η). -/
def tip (b : Block) (i : Strip) : TrigonometricField a.qSlab :=
  TrigonometricField.fst (∑ j with j < i, a.qBand.total (f b j)) +
    if i.down then a.qBand.upper (f b i) else a.qBand.prim (f b i)

private lemma coeff_eff (b) : effV (singleV 0 f) b 0 = corrected f b := by
  simp only [effV_apply, effY_apply, emY_coeff, totalQ_apply, Pack.sum_apply,
    intQ_coeff, singleV_apply, Pack.single_self]
  rfl

lemma total_eq : totalF f = ∑ b, full f b := by
  simp only [totalF_eq, totalV_apply, totalY_apply, Pack.sum_apply, intY_coeff, coeff_eff]
  rfl

private lemma coeff_low (b) : lowY b (effV (singleV 0 f) b) 0 = half f b := by
  rw [lowY_apply, half]; split
  · rfl
  · rw [priY_coeff, coeff_eff]

private lemma coeff_pri (b i) : priQ i (singleV 0 f b i) 0 =
    if i.down then a.qBand.upper (f b i) else a.qBand.prim (f b i) := by
  rw [priQ]; split
  · rw [hiQ_coeff, singleV_apply, Pack.single_self]
  · rw [loQ_coeff, singleV_apply, Pack.single_self]

private lemma coeff_tip (b i) : startQ i (singleV 0 f b) 0 = tip f b i := by
  simp only [startQ_apply, Pack.add_apply, liftQ_coeff, Pack.sum_apply, intQ_coeff,
    coeff_pri]
  simp only [singleV_apply, Pack.single_self]
  rfl

lemma mount_eq (b i) : mountF f b i = TrigonometricField.fst (plate f b) + eta • tip f b i := by
  simp only [mountF_eq, coeffV_apply, mount_apply, startY_apply, Pack.add_apply,
    liftQ_coeff, liftY_coeff, Pack.sum_apply, intY_coeff, coeff_eff, coeff_low,
    Pack.smul_apply, coeff_tip]
  rfl

end StackParts
end

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
