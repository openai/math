module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.MerInterior
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ReducedTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ScreenWall

/-!
# Microscope for the a priori estimate

Local access to the weighted norm. By the characterization
in `Reduced.Cost` it's measured in local tests at every center.
Here we give ways to check or use these tests.

* At regular points (weight bounds above and below) the test
  amounts to ordinary Hölder control on the domain.
* At the asymptotic end it's ordinary Hölder control after
  dilating to unit scale and compensating by the decay weight,
  which lets us apply interior Schauder directly.
* At the meridian circle, we keep the extra square-root factor
  in the weight.

Here too the common end of the two a priori estimates (scene
of normalized infinitesimal data; far estimates; real
norm-improvement argument to conclude from a gain in an auxiliary
norm under this normalization). And local chart controls including
the passage from trimmed domains to both charts for the bolt.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open scoped Real ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Ax Chart Engine Ell.Reg Filter Ultra

namespace Engine

namespace Apriori

variable {α p : ℝ}

lemma p_open (hp : GoodP p) : p ∈ Set.Ioo 0 1 :=
  ⟨lt_of_lt_of_le (by norm_num) hp.1, hp.2.trans_lt (by norm_num)⟩

lemma α_open (ha : Goodα α) : α ∈ Set.Ioo 0 1 :=
  ⟨ha.1, ha.2.trans_lt (by norm_num)⟩

lemma α_closed (ha : Goodα α) : α ∈ Set.Icc 0 1 :=
  Set.Ioo_subset_Icc_self (α_open ha)

/-- Positive, appreciable and limited. -/
def UnitSize (x : Hy ℝ) : Prop :=
  ∃ a : ℝ, Lim x a ∧ 0 < a

section
open SmoothBranching.Extensions
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : ℕ} {U : Hy (V 4) → Prop} {u : Hy (V 4 → E)}
  {c d : Hy ℝ}

namespace UnitSize

variable {x y : Hy ℝ}

lemma const {a : ℝ} (h : 0 < a) : UnitSize a := ⟨a,.const a,h⟩

lemma pos (h : UnitSize x) : Ev (0 < x) :=
  let ⟨_,l,p⟩ := h
  (Lim.const 0).lt l p

lemma congr (h : UnitSize x) (e : Ev (x = y)) : UnitSize y :=
  let ⟨_,l,p⟩ := h
  ⟨_,l.congr e,p⟩

lemma bnd (h : UnitSize x) : x ≲ 1 := by
  obtain ⟨_,l,_⟩ := h
  exact l.bnd

lemma inv (h : UnitSize x) : UnitSize x⁻¹ :=
  let ⟨_,l,p⟩ := h
  ⟨_,l.inv p.ne',inv_pos.mpr p⟩

lemma mul (h : UnitSize x) (g : UnitSize y) : UnitSize (x*y) :=
  let ⟨_,l,p⟩ := h
  let ⟨_,l',p'⟩ := g
  ⟨_,l.mul l',mul_pos p p'⟩

lemma sqrt (h : UnitSize x) : UnitSize √x :=
  let ⟨_,l,p⟩ := h
  ⟨_,l.tendsto.sqrt,Real.sqrt_pos.mpr p⟩

lemma rpow (h : UnitSize x) (p : ℝ) : UnitSize (x^p) :=
  let ⟨_,l,hp⟩ := h
  ⟨_,l.rpow p (.inl hp.ne'), Real.rpow_pos_of_pos hp _⟩

lemma hc (h : UnitSize x) (hu : HC α m U (fun y => x • u y) c) : HC α m U u c := by
  refine (hu.const_smul h.inv.bnd).of_one_mul.congr_f ?_
  filter_upwards [h.pos] with i hi
  exact funext fun _ => inv_smul_smul₀ hi.ne' _

end UnitSize

variable {Z : Hy Zone} {x : Hy (V 4)}

def XAt (Z : Hy Zone) (x : Hy (V 4)) (α : ℝ) (u : Hy (V 4 → E)) (c : Hy ℝ) : Prop :=
  HC α 0 (Zone.microSet Z x) (Z.xQty u x ∘ Z.rescale x) c

def YAt (Z : Hy Zone) (x : Hy (V 4)) (α : ℝ) (u : Hy (V 4 → E)) (c : Hy ℝ) : Prop :=
  HC α 0 (Zone.microSet Z x) (Z.yQty u x ∘ Z.rescale x) c

structure CompactLens (Z : Hy Zone) (x : Hy (V 4)) : Prop where
  r : UnitSize (Z.r x)
  w : UnitSize (Z.w x)
  pos : Ev (0 < Z.l x)
  len : Z.l x ≲ 1

structure Wide (Z : Hy Zone) (x : Hy (V 4)) : Prop extends CompactLens Z x where
  width : UnitSize (Z.l x)

lemma CompactLens.top (h : CompactLens Z x) :
    ∃ a : Hy ℝ, UnitSize a ∧ Ev (a * √(Z.l x) = Z.top x) := by
  refine ⟨_, ((h.w.mul h.r).mul h.r).mul h.r.sqrt.inv, ?_⟩
  filter_upwards [h.pos] with i hl
  rw [Zone.top, Zone.σ, Real.sqrt_div hl.le, div_eq_mul_inv, mul_right_comm _ _ (Real.sqrt _),
    ← mul_assoc, sq, ← mul_assoc]

lemma Wide.top_unit (h : Wide Z x) : UnitSize (Z.top x) := by
  obtain ⟨_,ha,e⟩ := h.toCompactLens.top
  exact (ha.mul h.width.sqrt).congr e

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.HC.tight_smul (hu : HC α m U u c)
    (h : d ≲ 1) : HC α m U (fun y => d • u y) c :=
  (hu.const_smul h).of_one_mul

def Spot (Z : Hy Zone) (x y : Hy (V 4)) : Prop :=
  Halo x y ∧ Ev (y ∈ Z.set)

lemma CompactLens.comp (h : CompactLens Z x) (ha : 0 ≤ α)
    (hu : HC α m (Spot Z x) u c) :
    HC α m (Zone.microSet Z x) (u ∘ Z.rescale x) c := by
  refine hu.comp_zoom x ha h.len fun t ht => ⟨?_,ht.2⟩
  obtain ⟨_,hl⟩ := Lim.of_bnd h.len
  simpa [Halo, zoom, dist_eq_norm] using (hl.smul ht.1.lim).halo

lemma CompactLens.x_of_sqrt (h : CompactLens Z x) (ha : 0 ≤ α)
    (hu : HC α 1 (Spot Z x) u c)
    (hh : HC α 0 (Zone.microSet Z x) (fun t => √(Z.l x) • hess u (Z.rescale x t)) c) :
    XAt Z x α u c := by
  obtain ⟨_,ga,e⟩ := h.top
  refine ((h.comp ha (hu.lower (Nat.zero_le _))).tight_smul h.w.bnd).prodMk
    (((h.comp ha hu.grad).tight_smul (h.w.mul h.r).bnd).prodMk ?_)
  refine (hh.tight_smul ga.bnd).congr_f ?_
  filter_upwards [e] with i e
  funext t
  rw [← mul_smul, e]
  rfl

lemma CompactLens.x_of_hc (h : CompactLens Z x) (ha : 0 ≤ α)
    (hu : HC α 2 (Spot Z x) u c) :
    XAt Z x α u c := by
  obtain ⟨_,hl⟩ := Lim.of_bnd h.len
  exact h.x_of_sqrt ha (hu.lower (by decide)) ((h.comp ha hu.hess).tight_smul (Lim.bnd hl.tendsto.sqrt))

lemma CompactLens.sqrt_of_y (h : CompactLens Z x)
    (hy : YAt Z x α u c) :
    HC α 0 (Zone.microSet Z x) (fun t => √(Z.l x) • u (Z.rescale x t)) c := by
  obtain ⟨_,ga,e⟩ := h.top
  refine ga.hc (HC.congr_f hy ?_)
  filter_upwards [e] with i e
  funext t
  rw [← mul_smul, e]
  rfl

lemma Wide.decomp (h : Wide Z x) (ha : 0 ≤ α)
    (hu : HC α m (Zone.microSet Z x) (u ∘ Z.rescale x) c) :
    HC α m (Spot Z x) u c := by
  let a : Hy (V 4) := -((Z.l x)⁻¹ • x)
  have e : Ev (∀ y, Z.rescale x (zoom a (Z.l x)⁻¹ y) = y) := by
    filter_upwards [h.pos] with i hi y
    simp [a, Zone.rescale, zoom, smul_add, smul_inv_smul₀ hi.ne']
  refine (hu.comp_zoom a ha h.width.inv.bnd (fun y hy => ⟨?_,?_⟩)).congr_f ?_
  · have hy' : Lim (y-x) 0 := Lim.of_tiny (by simpa [Halo, dist_eq_norm] using hy.1)
    obtain ⟨_,l,_⟩ := h.width.inv
    simpa [a, zoom, smul_sub, sub_eq_neg_add] using (l.smul hy').halo
  · filter_upwards [e,hy.2] with i e h; rwa [e]
  · filter_upwards [e] with i e; funext t; simp [e]

lemma hc_of_grad
    (hd : ∀ y : Hy (V 4), U y → Ev (ContDiffAt ℝ 1 u y))
    (hu : HC α 0 U u c) (hg : HC α 0 U (grad u) c) :
    HC α 1 U u c :=
  HC.assembly hd hu.val hu.diff (by intro n e i; rw [show n = 0 by omega]; exact hg.apply i)

lemma hc_of_hess
    (hd : ∀ y : Hy (V 4), U y → Ev (ContDiffAt ℝ 2 u y))
    (hu : HC α 0 U u c) (hg : HC α 0 U (grad u) c) (hh : HC α 0 U (hess u) c) :
    HC α 2 U u c := by
  refine HC.assembly hd hu.val hu.diff ?_
  intro n e i
  obtain rfl : n = 1 := by omega
  exact hc_of_grad (fun y hy => (hd y hy).mono fun h => h.pd i le_rfl)
    (hg.apply i) (HC.pi fun j => (hh.apply j).apply i)

lemma Wide.hc_of_x (h : Wide Z x) (ha : 0 ≤ α)
    (hd : ∀ y : Hy (V 4), Spot Z x y → Ev (ContDiffAt ℝ 2 u y))
    (hx : XAt Z x α u c) :
    HC α 2 (Spot Z x) u c :=
  hc_of_hess hd (h.decomp ha (h.w.hc (HC.fst hx)))
    (h.decomp ha ((h.w.mul h.r).hc (HC.snd hx).fst))
    (h.decomp ha (h.top_unit.hc (HC.snd hx).snd))

lemma Wide.hc_of_y (h : Wide Z x) (ha : 0 ≤ α)
    (hy : YAt Z x α u c) :
    HC α 0 (Spot Z x) u c :=
  h.decomp ha (h.top_unit.hc hy)

abbrev AllX (Z : Hy Zone) (α : ℝ) (u : Hy (V 4 → E)) (c : Hy ℝ) :=
  ∀ x : Hy (V 4), Ev (x ∈ Z.set) → XAt Z x α u c

abbrev AllY (Z : Hy Zone) (α : ℝ) (u : Hy (V 4 → E)) (c : Hy ℝ) :=
  ∀ x : Hy (V 4), Ev (x ∈ Z.set) → YAt Z x α u c

lemma all_x (hz : Ev Z.OK) (ha : 0 ≤ α)
    (hu : Ev (∀ x ∈ Z.set, ContDiffAt ℝ 2 u x))
    (h : Ev (Z.BdX α c u)) : AllX Z α u c := by
  refine (Zone.micro_x_iff hz ha hu).mpr ⟨1,zero_lt_one,?_⟩
  filter_upwards [h] with i b
  rw [one_mul]
  exact b.mono (le_abs_self _)

lemma all_y (hz : Ev Z.OK) (ha : 0 ≤ α)
    (hu : Ev (∀ x ∈ Z.set, ContDiffAt ℝ 0 u x))
    (h : Ev (Z.BdY α c u)) : AllY Z α u c := by
  refine (Zone.micro_y_iff hz ha hu).mpr ⟨1,zero_lt_one,?_⟩
  filter_upwards [h] with i b
  rw [one_mul]
  exact b.mono (le_abs_self _)

lemma bd_of_all_x (hz : Ev Z.OK) (ha : 0 ≤ α) (h : AllX Z α u 1) :
    ∃ C : ℝ, 0 < C ∧ Ev (Z.BdX α C u) := by
  simpa only [Zone.BdX, abs_one, mul_one] using Zone.bound_of_micro
    (P := fun z => z.xQty u) (D := 1) hz ha (.of_forall (Zone.coherent_xQty _)) h

lemma hc_zero_congr {v : Hy (V 4 → E)} (h : HC α 0 U u c)
    (hd : ∀ y : Hy (V 4), U y → Ev (ContDiffAt ℝ 0 v y))
    (e : ∀ y : Hy (V 4), U y → Ev (u y = v y)) :
    HC α 0 U v c := by
  refine HC.order_zero hd (fun y hy => (h.val y hy).congr
    ((e y hy).mono (congrArg _)) (.of_forall rfl)) ?_
  intro y hy z hz
  refine (h.diff y hy z hz).congr ?_ (.of_forall rfl)
  filter_upwards [e y hy,e z hz] with i e f
  rw [e,f]

/-! ## Common part of the estimates on the two radial domains

`strip b p l R` is the zone with lower radial bound `b`, weight
power `p` and length scale `l`, truncated at radius `R` (zero for
no truncation). We'll isolate arguments that work on any such strip.
-/

def strip (b p : ℝ) (l : V 4 → ℝ) (R : ℝ) : Zone :=
  ⟨band b R, p, srad, l⟩

def ValBd (b p R : ℝ) (u : V 4 → E) (c : ℝ) : Prop :=
  ∀ x ∈ band b R, ‖srad x ^ p • u x‖ ≤ c

/-- Set-up with normalized value control and a controlled source. -/
structure Controlled (k : Rank) (b p : ℝ) (l : V 4 → ℝ) (R α c : ℝ) (u : V 4 → k.R) : Prop where
  range : b ∈ Set.Icc 2.1 3
  ok (r) : (strip b p l r).OK
  len_time : ∀ x, l (reset x) = l x
  len_far : ∀ x, 5 ≤ srad x → l x = srad x
  unique : UniqueDiffOn ℝ (band b R)
  cd : ∀ x ∈ band b R, ContDiffAt ℝ ∞ u x
  cd_op : ∀ x ∈ band b R, ContDiffAt ℝ 0 (schwarzOp k u) x
  time : ∀ x ∈ band b R, StationaryAt u x
  outer : Outer R u
  val : ValBd b p R u 1
  y : (strip b p l R).BdY α c (schwarzOp k u)

end

variable {k : Rank} {b : ℝ}

lemma band_half {R : ℝ} : band b (R/2) ⊆ band b R := by
  intro x hx
  refine ⟨hx.1, hx.2.imp (by simp) ?_⟩
  intro h
  linarith [srad_nonneg x]

lemma band_shift {R : ℝ} {x : V 4} (hx : x ∈ band b R) (t) :
    shiftT t x ∈ band b R := by simpa only [band,Set.mem_ofPred_eq,srad_shiftT]

lemma zoom_cd {m : ℕ∞ω} (x r y) : ContDiffAt ℝ m (zoom (n:=4) x r) y := by unfold zoom; fun_prop

namespace Controlled

section

variable {l : V 4 → ℝ} {R c : ℝ} {u : V 4 → k.R} {x : V 4}
  (h : Controlled k b p l R α c u)
include h

lemma jet_time (hx : x ∈ band b R) : StationaryAt (jetTwo u) x := by
  intro t
  rw [shiftT_eq_add_smul, add_comm, ← jetTwo_translate]
  refine jetTwo_eqOn ?_ ((h.cd _ hx).of_le (by decide)) h.unique hx ?_
  · refine ContDiffAt.comp (f := fun y => _ + y) x ?_ (by fun_prop)
    rw [add_comm, ← shiftT_eq_add_smul]
    exact (h.cd _ (band_shift hx _)).of_le (by decide)
  · intro y hy
    dsimp only
    rw [add_comm, ← shiftT_eq_add_smul, h.time y hy _]

local notation "Z" => strip b p l R

lemma rescale_time (t) :
    (Z).rescale (reset x) t = shiftT (-x 0) ((Z).rescale x t) := by
  change reset x + l (reset x) • _ = _
  rw [h.len_time, reset, shiftT_eq_add_smul, add_right_comm, ← shiftT_eq_add_smul]
  rfl

lemma qty_time {t} (ht : (Z).rescale x t ∈ band b R) :
    (Z).xQty u (reset x) ((Z).rescale (reset x) t) = (Z).xQty u x ((Z).rescale x t) := by
  rw [Zone.xQty,Zone.xQty,h.rescale_time,h.jet_time ht _]
  simp only [strip, Zone.scaled, Zone.w, Zone.top, Zone.σ, reset_srad,h.len_time]

lemma end_subset : band 5 R ⊆ band b R := fun _ hx =>
  ⟨(h.range.2.trans (by norm_num)).trans hx.1,hx.2⟩

lemma top_far (hx : 5 ≤ srad x) :
    (Z).top x = srad x ^ p * srad x ^ 2 := by
  have hp : 0 < srad x := lt_of_lt_of_le (by norm_num) hx
  simp [strip, Zone.top, Zone.σ, Zone.w, h.len_far x hx, hp.ne']

lemma end_data : EndData k p R c u where
  cd _ hx := (h.cd _ (h.end_subset hx)).of_le (by decide)
  time _ hx := h.time _ (h.end_subset hx)
  val _ hx := h.val _ (h.end_subset hx)
  outer := h.outer
  rhs x hx := by
    rw [← h.top_far hx.1]
    exact h.y.bound x (h.end_subset hx)

lemma rescale_far (hx : 5 ≤ srad x) : (Z).rescale x = zoom x (srad x) := by
  funext t
  simp [Zone.rescale, strip, h.len_far x hx, zoom]

lemma op_far (hx : 5 ≤ srad x) :
    (Z).yQty (schwarzOp k u) x ∘ (Z).rescale x = L k (dilated x) (enlarge p u x) := by
  funext t
  rw [Function.comp_apply, h.rescale_far hx, L_enlarge, Zone.yQty, h.top_far hx]

lemma quantity_far (hx : 5 ≤ srad x) :
    (Z).xQty u x ∘ (Z).rescale x = jetTwo (enlarge p u x) := by
  funext t
  rw [Function.comp_apply, h.rescale_far hx, Zone.xQty, Zone.scaled, h.top_far hx, enlarge,
    jetTwo_smul]
  unfold zoom
  rw [jetTwo_zoom]
  exact Prod.ext rfl (Prod.ext (mul_smul ..) (mul_smul ..))

lemma inside (hx : x ∈ band b (R/2)) (hr : 5 ≤ srad x)
    {t} (ht : t ∈ Metric.ball (0 : V 4) (1/512)) :
    zoom x (srad x) t ∈ band b R ∧ ‖enlarge p u x t‖ ≤ 2 := by
  let y := zoom x (srad x) t
  have hx' : x ∈ (Z).set := band_half hx
  have hz := h.ok R
  have hd : dist y x ≤ (Z).l x / 512 := by
    rw [show y = (Z).rescale x t by rw [h.rescale_far hr]]
    exact hz.dist_center hx' ht
  have hd' : dist y x ≤ srad x / 512 := by simpa [strip,h.len_far x hr] using hd
  have hy : y ∈ (Z).set := by
    obtain ⟨hl,hu⟩ := abs_le.mp (belt_srad_lip y x)
    refine ⟨h.range.2.trans ?_,hx.2.imp (by simp) ?_⟩
    · linarith
    · intro hy; linarith
  have sm := hz.smaller hx' hy (by linarith [hz.pos hx'])
  refine ⟨hy, ?_⟩
  have hv : ‖(Z).w y • u y‖ ≤ 1 := h.val y hy
  change ‖(Z).w x • u y‖ ≤ 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hz.wpos hx')]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hz.wpos hy)] at hv
  exact (mul_le_mul_of_nonneg_right sm.w_le (norm_nonneg _)).trans
    (by rw [mul_assoc]; simpa using mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2))

end

end Controlled

/-- The normalized small-data regime used to prove a gain of
one-half in an auxiliary norm. -/
structure Scene (k : Rank) (b p : ℝ) (l : Hy (V 4 → ℝ)) (R : Hy ℝ) (α : ℝ)
    (c : Hy ℝ) (u : Hy (V 4 → k.R)) : Prop where
  holder : Goodα α
  exhaust : Exhaust R
  small : c ≺ 1
  data : Ev (Controlled k b p l R α c u)

namespace Scene

variable {R c : Hy ℝ} {l : Hy (V 4 → ℝ)} {u : Hy (V 4 → k.R)} {x : Hy (V 4)}
  (h : Scene k b p l R α c u)

local notation "Z" => strip b p l R

include h

lemma range : b ∈ Set.Icc 2.1 3 := by
  obtain ⟨_,hh⟩ := h.data.exists
  exact hh.range

lemma pos : 0 < b := lt_of_lt_of_le (by norm_num) h.range.1

lemma ok (r : Hy ℝ) : Ev ((strip b p l r).OK) :=
  h.data.mono fun h => h.ok _

lemma decay : GoodP p := by
  obtain ⟨_,hz⟩ := (h.ok R).exists
  exact hz.decay

lemma measures : AllY Z α (schwarzOp k u) c :=
  all_y (h.ok R) h.holder.1.le (h.data.mono fun h => h.cd_op) (h.data.mono fun h => h.y)

lemma of_reset (g : XAt Z (reset x) α u 1) : XAt Z x α u 1 := by
  refine hc_zero_congr (HC.subset g ?_) ?_ ?_
  · intro t ht
    refine ⟨ht.1,?_⟩
    filter_upwards [h.data,ht.2] with i h ht
    rw [h.rescale_time]
    exact band_shift ht _
  · intro t ht
    filter_upwards [h.data,ht.2] with i h ht
    exact ((Z).cd_xQty x (h.cd _ ht) (by decide)).comp t (zoom_cd ..)
  · intro t ht
    filter_upwards [h.data,ht.2] with i h ht
    exact h.qty_time ht

lemma far [InteriorTheory] (hx : Ev (x ∈ band b (R/2))) (hr : Ev (5 ≤ srad x)) :
    XAt Z x α u 1 := by
  let v : Hy (V 4 → k.R) := enlarge p u x
  have inb (t : Hy (V 4)) (ht : Halo 0 t) :=
    (((h.data.and hx).and hr).and (ht.ball (by norm_num : (0:ℝ) < 1/512))).mono
      (fun ⟨⟨⟨h,hx⟩,hr⟩,ht⟩ => h.inside hx hr ht)
  suffices HAt α 2 0 v by
    refine ((this.state).subset fun _ ht => ht.1).congr_f ?_
    filter_upwards [h.data,hr] with i h hr
    exact (h.quantity_far hr).symm
  have ha := α_open h.holder
  obtain ⟨hg,G,hG,hxG⟩ := InteriorTheory.far_bg 2 ha
    (hr.mono fun h => le_trans (by norm_num) h)
  have he : Halo G (dilated x 0) := by simpa [dilated,zoom] using hxG
  refine InteriorTheory.boost (m:=0) ha hG he hg
    (f := L k (dilated x) v) ?_ ?_ ?_ ?_ (fun _ _ => .of_forall rfl)
  · have ym := h.measures x (hx.mono fun h => band_half h)
    refine ((HC.subset ym (fun t ht => ⟨ht,?_⟩)).mono h.small.bound).congr_f ?_
    · filter_upwards [h.data,hr,inb t ht] with i h hr hb
      rw [h.rescale_far hr]
      exact hb.1
    · filter_upwards [h.data,hr] with i h hr
      exact h.op_far hr
  · refine exists_hc (α_closed h.holder) fun t ht => ?_
    filter_upwards [h.data,inb t ht] with i h hb
    exact ((((h.cd _ hb.1).comp t (zoom_cd ..)).const_smul (srad x ^ p))).of_le (by decide)
  · exact fun t ht => (Bound.of_le (.of_forall (norm_nonneg _)) ((inb t ht).mono And.right)).trans
      (Bound.const 2)
  · intro t ht
    filter_upwards [h.data,inb t ht] with i h hb
    exact stationary_enlarge (h.time _ hb.1)

/-- It suffices to bound X at compact centers; the conclusion
is on the half-domain (which avoids needing higher-derivative
bounds near a truncation). -/
lemma upgrade [InteriorTheory]
    (hc : ∀ (x : Hy (V 4)) (a : V 4), Ev (x ∈ band b R) → Lim x a → XAt Z x α u 1) :
    ∃ C : ℝ, 0 < C ∧ Ev ((strip b p l (R/2)).BdX α C u) := by
  refine bd_of_all_x (h.ok _) h.holder.1.le fun x hx => ?_
  suffices XAt Z x α u 1 from HC.subset this fun _ ht => ⟨ht.1,ht.2.mono fun h => band_half h⟩
  apply h.of_reset
  have hx' : Ev (reset x ∈ band b (R/2)) := hx.mono fun h => band_reset h
  rcases center_cases _ (.of_forall (reset_time x)) with hf | ⟨a,ha⟩
  · exact h.far hx' (near_atTop.mp hf 5)
  · exact hc _ _ (hx'.mono fun h => band_half h) ha

/-- If values are infinitesimal on compacta, they satisfy a
half-size bound, without shrinking the domain. -/
lemma small_val [Kerr.BLTheory] [Kerr.BLExtraTheory]
    (hc : ∀ (x : Hy (V 4)) (a : V 4), Ev (x ∈ band b R) → Lim x a → Lim (u x) 0) :
    Ev (ValBd b p R u (1/2)) := by
  unfold ValBd
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  suffices Lim (srad x ^ p • u x) 0 from
    (this.norm.lt (Lim.const _) (by norm_num)).mono le_of_lt
  have hx' : Ev (reset x ∈ band b R) := hx.mono fun h => band_reset h
  rcases center_cases _ (.of_forall (reset_time x)) with hf | ⟨a,ha⟩
  · simp only [reset_srad] at hf
    exact EndData.decay (p_open h.decay) (h.data.mono fun h => h.end_data) h.small
      (fun y a hy => hc y a ((h.data.and hy).mono fun ⟨h,hy⟩ => h.end_subset hy))
      (((near_atTop.mp hf 5).and hx).mono fun ⟨h,hx⟩ => ⟨h,hx.2⟩)
  · have hw := ha.srad.rpow p (.inr (p_open h.decay).1.le)
    simp only [reset_srad] at hw
    have hu : Lim (u x) 0 := (hc _ _ hx' ha).congr
      ((h.data.and hx).mono fun ⟨h,hx⟩ => h.time _ hx _)
    simpa using hw.smul hu

end Scene

end Apriori

namespace Exhaust

variable {R : Hy ℝ} {x : Hy (V 4)} {a : V 4}

lemma large (h : Exhaust R) (B : ℝ) : Ev (R = 0 ∨ B ≤ R) := by
  rcases h with h | h
  · exact h.mono Or.inl
  · exact (near_atTop.mp h B).mono Or.inr

lemma good (h : Exhaust R) : Ev (GoodR R) := h.large 10

lemma zero : Exhaust 0 := .inl (.of_forall rfl)

lemma half (h : Exhaust R) : Exhaust (R/2) := by
  rcases h with h | h
  · exact .inl (h.mono fun e => by simp [e])
  · exact .inr (h.tendsto.atTop_div_const (by norm_num))

lemma room (h : Exhaust R) (hx : Lim x a) : Ev (R = 0 ∨ srad x ≤ R) := by
  let B := srad a + 1
  filter_upwards [h.large B, hx.srad.lt (Lim.const B) (lt_add_one _)] with i hr hx
  exact hr.imp_right (le_trans hx.le)

lemma band (h : Exhaust R) {b} (hx : Lim x a) (ha : b < srad a) :
    Ev (x ∈ band b R) :=
  ((Lim.const b).lt hx.srad ha).and (h.room hx) |>.mono fun g => ⟨g.1.le,g.2⟩

lemma bolt (h : Exhaust R) (hx : Lim x a) (ha : a ∈ extDom) :
    Ev (x ∈ boltDom R) :=
  ((Lim.const 2).lt hx.srad ha).and (h.room hx)

end Exhaust

namespace Lim

lemma compact {E : Type} [PseudoMetricSpace E] {s : Set E} (hc : IsCompact s)
    {x : Hy E} (hx : Ev (x ∈ s)) :
    ∃ a ∈ s, Lim x a :=
  hc.ultrafilter_le_nhds (ultra.map (@x)) (le_principal_iff.mpr hx)

variable {x : Hy (V 4)} {a : V 4}

lemma inside_wick (h : Lim x a) (ha : a ∈ wickDom) : Ev (x ∈ wickDom) :=
  h.ev (isOpen_wickDom.mem_nhds ha)

lemma inside_wick_trim (h : Lim x a) (ha : rho a < 0.15) : Ev (x ∈ wickTrim) :=
  ((h.map continuous_rho.continuousAt).lt (.const _) ha).mono le_of_lt

lemma of_wick_trim (hx : Ev (x ∈ wickTrim)) : ∃ a ∈ wickTrim, Lim x a :=
  compact (compact_rho _) hx

lemma from_band {R : Hy ℝ} {b} (h : Lim x a) (hx : Ev (x ∈ band b R)) :
    b ≤ Ax.srad a :=
  (Lim.const _).le h.srad (hx.mono fun g => g.1)

lemma bolt_len {t : Hy ℝ} {b} (ht : Lim t b) (h : Lim x a) :
    Lim (boltLen t x) (boltLen b a) := by
  have h1 := ht.rpow 0.9 (.inr (by norm_num))
  have h2 := (h.srad.sub (Lim.const 3)).abs
  have h3 := (h.map (continuous_apply 3).continuousAt).abs
  exact h.srad.tendsto.min ((Lim.const 4).mul ((h1.add h2).add h3))

end Lim

namespace Apriori

variable {α b p : ℝ} {R c s : Hy ℝ} {x : Hy (V 4)} {a : V 4} {k : Rank}

lemma wide_strip {l : Hy (V 4 → ℝ)} (hr : UnitSize (srad x)) (hl : UnitSize (l x)) :
    Wide (strip b p l R) x :=
  ⟨⟨hr,hr.rpow _,hl.pos,hl.bnd⟩,hl⟩

lemma wide_screen (hx : Lim x a) (ha : 3 ≤ srad a) :
    Wide (screenZ p R) x :=
  have hr : UnitSize (srad x) := ⟨_,hx.srad,lt_of_lt_of_le (by norm_num) ha⟩
  wide_strip hr hr

lemma wide_bolt_one (hx : Lim x a) (ha : 0 < srad a) :
    Wide (boltZ 1 R) x :=
  have hr : UnitSize (srad x) := ⟨_,hx.srad,ha⟩
  wide_strip hr (hr.congr (.of_forall (boltLen_one _).symm))

lemma lim_of_h (hs : Ev (GoodH s)) : ∃ b, Lim s b ∧ 0 ≤ b := by
  have hb : Ev (s ∈ Set.Icc 0 1) := hs.mono fun h => ⟨h.1.le,h.2⟩
  obtain ⟨b,hm,hl⟩ := Lim.compact isCompact_Icc hb
  exact ⟨b,hl,hm.1⟩

lemma wide_bolt (hx : Lim x a) (ha : a ∈ extDom) (hs : Ev (GoodH s)) (hne : srad a ≠ 3) :
    Wide (boltZ s R) x := by
  have hr : 0 < srad a := lt_trans (by norm_num) ha
  obtain ⟨b,hb,hb0⟩ := lim_of_h hs
  refine wide_strip ⟨_,hx.srad,hr⟩ ⟨_,hb.bolt_len hx,lt_min hr ?_⟩
  have hd : 0 < |srad a - 3| := abs_pos.mpr (sub_ne_zero.mpr hne)
  unfold radius
  positivity

lemma wide_wick : Wide wickZ x :=
  have h := UnitSize.const (show (0:ℝ) < 1 from zero_lt_one)
  ⟨⟨h,h.rpow _,h.pos,h.bnd⟩,h⟩

section
open scoped Ultra.Grow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : Hy (V 4 → E)}
  {U : Hy (V 4) → Prop} {m : ℕ} {Z : Hy Zone}

lemma renorm_hc (hc : Ev (0 < c)) :
    HC α m U v c ↔ HC α m U (c⁻¹ • v) 1 := by
  constructor
  · intro h
    refine (h.const_smul (Bound.refl _)).mono ?_
    ugrow [hc]
  · intro h
    refine (h.const_smul (Bound.refl c)).of_mul_one.congr_f ?_
    filter_upwards [hc] with i hi
    exact funext fun _ => smul_inv_smul₀ hi.ne' _

lemma spot_of_bd (hz : Ev Z.OK) (ha : Goodα α)
    (hd : Ev (∀ y ∈ Z.set, ContDiffAt ℝ 2 v y)) (hv : Ev (Z.BdX α c v))
    (hw : Wide Z x) (hx : Ev (x ∈ Z.set)) :
    HC α 2 (Spot Z x) v c :=
  hw.hc_of_x ha.1.le (fun _ hy => (hd.and hy.2).mono fun ⟨h,hy⟩ => h _ hy)
    (all_x hz ha.1.le hd hv x hx)

lemma halo_of_bd (hz : Ev Z.OK) (ha : Goodα α)
    (hd : Ev (∀ y ∈ Z.set, ContDiffAt ℝ 2 v y)) (hv : Ev (Z.BdX α c v))
    (hw : Wide Z x) (hx : ∀ y : Hy (V 4), Halo x y → Ev (y ∈ Z.set)) :
    HC α 2 (Halo x) v c :=
  (spot_of_bd hz ha hd hv hw (hx _ (Halo.refl _))).subset fun y hy => ⟨hy,hx y hy⟩

end

/-- Local bounds at all regular points, possibly treating the
sphere of radius three as exceptional. -/
structure BothLocal (singular : Prop) (α : ℝ) (m : ℕ) (u : Hy (Pair k)) (c : Hy ℝ) : Prop where
  ext (a : V 4) : a ∈ extDom → (singular → srad a ≠ 3) → HC α m (Halo a) (Prod.fst u) c
  wick (a : V 4) : a ∈ wickDom → HC α m (Halo a) (Prod.snd u) c

lemma thick_ext (ha : 2.1 < srad a) : a ∈ extDom := lt_trans (by norm_num) ha

lemma thick_wick (ha : rho a < 0.15) : a ∈ wickDom := wickTrim_sub ha.le

lemma BothLocal.untrim [ReductionTheory] {m : ℕ} {singular : Prop} {u : Hy (Pair k)}
    (ha : Goodα α) (hl : Ev (Linked u)) (hc : Ev (0 < c))
    (he : ∀ a : V 4, 2.1 < srad a → (singular → srad a ≠ 3) → HC α m (Halo a) (Prod.fst u) c)
    (hw : ∀ a : V 4, rho a < 0.15 → HC α m (Halo a) (Prod.snd u) c) :
    BothLocal singular α m u c := by
  obtain ⟨ie,iw⟩ := ReductionTheory.untrim (m:=m) (u := c⁻¹ • u) ha
    (hl.mono fun h => h.smul _)
    (fun x hx hr => (renorm_hc hc).mp (he x hx (fun _ => (hr.trans (by norm_num)).ne)))
    (fun x hx => (renorm_hc hc).mp (hw x hx))
  refine ⟨?_,fun a h => (renorm_hc hc).mpr (iw a h)⟩
  intro a h hne
  rcases lt_or_ge 2.1 (srad a) with hr | hr
  · exact he a hr hne
  · exact (renorm_hc hc).mpr (ie a ⟨h,hr.trans_lt (by norm_num)⟩)

lemma bothLocal_compact [ReductionTheory] {u : Hy (Pair k)} {C : ℝ}
    (ha : Goodα α) (hr : Exhaust R) (hd : Ev (BWeak k R u)) (hb : Ev (BBdX α 1 R C u)) :
    BothLocal False α 2 u 1 := by
  refine .untrim ha (hd.mono fun h => h.linked) (.of_forall (by simp)) ?_ ?_
  · intro a hx _
    exact (halo_of_bd (.of_forall (boltZ_ok zero_lt_one)) ha
      (hd.mono fun h _ hx => h.cd _ (boltTrim_sub hx)) (hb.mono fun h => h.fst)
      (wide_bolt_one (.const _) (lt_trans (by norm_num) hx)) (fun _ hy => hr.band hy.lim hx)).mono (.const C)
  · intro a hx
    exact (halo_of_bd (.of_forall wickZ_ok) ha
      (hd.mono fun h _ hx => h.wick_cd _ (wickTrim_sub hx)) (hb.mono fun h => h.snd)
      wide_wick (fun _ hy => hy.lim.inside_wick_trim hx)).mono (.const C)

lemma collar_compact {u : Hy (V 4 → k.R)} {C : ℝ}
    (ha : Goodα α) (hp : GoodP p) (hr : Exhaust R) (hd : Ev (SWeak k R u))
    (hb : Ev (SBdX α p R C u)) (hx : a ∈ screenDom 0) :
    HC α 2 (Face.collar 0 a) u 1 := by
  have he (y : Hy (V 4)) (hy : Face.collar 0 a y) : Ev (y ∈ screenDom R) :=
    (hy.2.and (hr.room hy.1.lim)).mono fun ⟨h,hr⟩ => ⟨h.1,hr⟩
  exact ((spot_of_bd (.of_forall (screenZ_ok hp)) ha (hd.mono fun h => h.cd) hb
    (wide_screen (.const a) hx.1) (he a ⟨.refl _, .of_forall hx⟩)).mono (.const C)).subset
    fun y hy => ⟨hy.1,he _ hy⟩

lemma bl_metric [Kerr.BLTheory] (ha : a ∈ extDom) : Coord.IsMetricAt ω (Kerr.bl 0) a :=
  Kerr.metric_bl (show |(0:ℝ)| < 1 by norm_num) (by simpa [extDom] using ha)

lemma bl_boost [Kerr.BLTheory] [InteriorTheory] {u f : Hy (V 4 → k.R)} {m : ℕ}
    (ha : Goodα α) (hx : a ∈ extDom)
    (hf : HC α m (Halo a) f c)
    (hu : ∃ D : Hy ℝ, HC α 2 (Halo a) u D)
    (hv : ∀ y : Hy (V 4), Halo a y → ‖u y‖ ≲ c)
    (hs : ∀ y : Hy (V 4), Halo a y → Ev (StationaryAt u y))
    (he : ∀ y : Hy (V 4), Halo a y → Ev (schwarzOp k u y = f y)) :
    HC α (m+2) (Halo a) u c :=
  InteriorTheory.boost (α_open ha) (InteriorTheory.static_bl hx) (.refl _)
    (hAt_of_cd (α_closed ha) ((bl_metric hx).contDiffAt.of_le le_top)) hf hu hv hs he

namespace Scene

variable {l : Hy (V 4 → ℝ)} {u : Hy (V 4 → k.R)}
  (h : Scene k b p l R α c u)
local notation "Z" => strip b p l R
include h

lemma to_ext (hx : b ≤ srad a) : a ∈ extDom :=
  lt_of_lt_of_le (by norm_num) (h.range.1.trans hx)

lemma val (hx : Ev (x ∈ band b R)) (ha : Lim x a) : ‖u x‖ ≲ 1 := by
  have hw : UnitSize (srad x ^ p) :=
    (show UnitSize (srad x) from ⟨_,ha.srad,h.pos.trans_le (ha.from_band hx)⟩).rpow p
  refine (Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans hw.inv.bnd
  filter_upwards [h.data,hx,hw.pos] with i h hx hp
  have hv := h.val _ hx
  rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hp, ← le_inv_mul_iff₀ hp,mul_one] at hv

lemma source (hx : Ev (x ∈ band b R)) (hw : Wide Z x) :
    HC α 0 (Spot Z x) (schwarzOp k u) c :=
  hw.hc_of_y h.holder.1.le (h.measures x hx)

lemma interior_source (hx : b < srad a) (hw : Wide Z a) :
    HC α 0 (Halo a) (schwarzOp k u) c :=
  (h.source (h.exhaust.band (.const a) hx) hw).subset fun _ hy => ⟨hy,h.exhaust.band hy.lim hx⟩

lemma interior_cd (hx : b < srad a) {y : Hy (V 4)} (hy : Halo a y) :
    Ev (ContDiffAt ℝ ∞ u y) :=
  (h.data.and (h.exhaust.band hy.lim hx)).mono fun ⟨h,hy⟩ => h.cd _ hy

lemma interior_time (hx : b < srad a) {y : Hy (V 4)} (hy : Halo a y) :
    Ev (StationaryAt u y) :=
  (h.data.and (h.exhaust.band hy.lim hx)).mono fun ⟨h,hy⟩ => h.time _ hy

lemma interior [InteriorTheory] [Kerr.BLTheory] (hx : b < srad a) (hw : Wide Z a) :
    HAt α 2 a u :=
  bl_boost h.holder (h.to_ext hx.le)
    ((h.interior_source hx hw).mono h.small.bound)
    (exists_hc (α_closed h.holder) fun _ hy => (h.interior_cd hx hy).mono fun g => g.of_le (by decide))
    (fun _ hy => h.val (h.exhaust.band hy.lim hx) hy.lim)
    (fun _ hy => h.interior_time hx hy) (fun _ _ => .of_forall rfl)

lemma lens (hx : Ev (x ∈ band b R)) (ha : Lim x a) : CompactLens Z x :=
  have hz := (h.ok R).and hx
  have hr : UnitSize (srad x) := ⟨_,ha.srad,h.pos.trans_le (ha.from_band hx)⟩
  have hp := hz.mono fun ⟨hz,hx⟩ => hz.pos hx
  ⟨hr,hr.rpow _,hp,(Bound.of_le (hp.mono le_of_lt)
    (hz.mono fun ⟨hz,hx⟩ => hz.le hx)).trans hr.bnd⟩

end Scene

end Apriori

namespace Apriori

/-! ## Improvement scheme

To bound the desired norm by the data it suffices to gain a
factor two in an auxiliary norm at unit cost with infinitesimal
data (and at the same time bound the desired norm). -/

variable {X : Type} [MulAction ℝ X]

structure Homogeneous (P : X → ℝ → Prop) : Prop where
  mono {x c d} : P x c → c ≤ d → P x d
  smul {x c r} : P x c → 0 < r → P (r • x) (r * c)

private theorem of_gain {M : ℝ} (hp : 0 < M)
    {P A B : X → ℝ → Prop}
    (hP : Homogeneous P) (hA : Homogeneous A) (hB : Homogeneous B)
    (hc : ∀ x, IsClosed {c | B x c})
    (gain : ∀ x, P x M⁻¹ → A x 1 → A x (1/2) ∧ B x M)
    {x : X} {c : ℝ} (hn : 0 ≤ c) (hx : P x c) (he : ∃ d, A x d) :
    B x (M^2*c) := by
  have step (t) (ht : M*c < t) (ha : A x t) : A x (t/2) ∧ B x (t*M) := by
    have pt := lt_of_le_of_lt (mul_nonneg hp.le hn) ht
    have g : P (t⁻¹ • x) M⁻¹ := hP.mono (hP.smul hx (inv_pos.mpr pt)) (by
      rw [inv_mul_le_iff₀ pt, ← div_eq_mul_inv, le_div_iff₀' hp]
      exact ht.le)
    obtain ⟨a,b⟩ := gain _ g (by simpa [pt.ne'] using hA.smul ha (inv_pos.mpr pt))
    constructor
    · simpa [smul_smul,pt.ne',div_eq_mul_inv] using hA.smul a pt
    · simpa [smul_smul,pt.ne'] using hB.smul b pt
  obtain ⟨d,hd⟩ := he
  have halve (n : ℕ) (t) (ht : M*c < t) (high : d ≤ 2^n * t) : A x t := by
    induction n generalizing t with
    | zero => exact hA.mono hd (by simpa using high)
    | succ n ih =>
      have dbl : M*c < 2*t := by linarith [mul_nonneg hp.le hn]
      rw [pow_succ,mul_assoc] at high
      simpa using (step _ dbl (ih _ dbl high)).1
  have h : Tendsto (fun t => t*M) (𝓝[>] (M*c)) (𝓝 (M*c*M)) :=
    (continuous_id.mul continuous_const).continuousAt.continuousWithinAt
  rw [sq,mul_right_comm M M c]
  refine (hc x).mem_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have pt := lt_of_le_of_lt (mul_nonneg hp.le hn) ht
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (d/t) (by norm_num : (1:ℝ) < 2)
  exact (step t ht (halve n t ht ((div_le_iff₀ pt).mp h.le))).2

theorem estimate {I : Type} (P A B : ℝ → I → X → ℝ → Prop)
    (hP : ∀ R, GoodR R → ∀ i, Homogeneous (P R i))
    (hA : ∀ R i, Homogeneous (A R i))
    (hB : ∀ R i, Homogeneous (B R i))
    (hc : ∀ R i x, IsClosed {c | B R i x c})
    (gain : ∀ (R : Hy ℝ) (i : Hy I) (x : Hy X) (c : Hy ℝ), Exhaust R →
      Ev (0 < c) → c ≺ 1 → Ev (P R i x c) → Ev (A R i x 1) →
      Ev (A R i x (1/2)) ∧ ∃ C : ℝ, Ev (B R i x C)) :
    ∃ C R₀ : ℝ, 0 < C ∧ 20 ≤ R₀ ∧
      ∀ (R : ℝ), (R = 0 ∨ R₀ ≤ R) → ∀ i x c,
        0 ≤ c → P R i x c → (∃ d, A R i x d) → B R i x (C*c) := by
  let test (M : ℝ) := ∀ R, (R = 0 ∨ M ≤ R) → ∀ i x,
    P R i x M⁻¹ → A R i x 1 → A R i x (1/2) ∧ B R i x M
  suffices ∃ M, 20 ≤ M ∧ test M by
    obtain ⟨M,hM,ht⟩ := this
    have hp : 0 < M := lt_of_lt_of_le (by norm_num) hM
    exact ⟨M^2,M,pow_pos hp _,hM,fun R hr i _ _ =>
      of_gain hp (hP R (hr.imp_right ((le_trans (by norm_num) hM).trans)) i)
        (hA R i) (hB R i) (hc R i) (ht R hr i)⟩
  obtain ⟨N,hN,_⟩ := overspill (fun _ => True) (fun _ => .of_forall trivial)
  let M : Hy ℝ := N
  have hM : Near atTop M := hN.map tendsto_natCast_atTop_atTop
  suffices Ev (test M) by
    obtain ⟨_,h,h'⟩ := ((near_atTop.mp hM 20).and this).exists
    exact ⟨_,h,h'⟩
  unfold test
  refine ev_forall.mpr fun R => ev_imp.mpr fun hr => ev_forall.mpr fun i => ev_forall.mpr fun x =>
    ev_imp.mpr fun hp => ev_imp.mpr fun ha => ?_
  have he : Exhaust R := (ev_or.mp hr).imp_right fun h => tendsto_atTop_mono' _ h hM.tendsto
  obtain ⟨h1,C,h2⟩ := gain R i x M⁻¹ he
    ((hM.ev (eventually_gt_atTop 0)).mono fun h => inv_pos.mpr h)
    (Lim.lit (hM.map tendsto_inv_atTop_zero)) hp ha
  filter_upwards [h1,h2,near_atTop.mp hM C] with _ ha hb hc
  exact ⟨ha,(hB R i).mono hb hc⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : V 4 → E} {b p R : ℝ}

lemma val_homogeneous : Homogeneous (ValBd (E:=E) b p R) where
  mono h e x hx := (h x hx).trans e
  smul {u c r} h hr x hx := by
    rw [Pi.smul_apply, smul_comm _ r, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (h x hx) hr.le

lemma val_finite (hp : 0 < p) (hc : ContinuousOn u (band b R))
    (ht : ∀ x ∈ band b R, StationaryAt u x) (hf : R = 0 → Fades p u) :
    ∃ c, ValBd b p R u c := by
  let v (x) := ‖srad x ^ p • u x‖
  have hv : ContinuousOn v (band b R) :=
    ((continuous_srad.rpow_const fun _ => .inr hp.le).continuousOn.smul hc).norm
  obtain ⟨B,C,h⟩ : ∃ B C, ∀ x ∈ band b R, B < srad x → v x ≤ C := by
    by_cases he : R = 0
    · obtain ⟨C,h⟩ := hf he
      refine ⟨5,C,fun x _ hx => ?_⟩
      have hr : 0 < srad x := lt_trans (by norm_num) hx
      have hw : 0 < srad x ^ p := Real.rpow_pos_of_pos hr _
      unfold v
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw, ← le_div_iff₀' hw,
        div_eq_mul_inv, ← Real.rpow_neg hr.le]
      exact h x hx.le
    · exact ⟨R,0,fun _ hx hr => (hr.not_ge (hx.2.resolve_left he)).elim⟩
  obtain ⟨D,hd⟩ := ((isCompact_closedBall 0 B).inter_right band_closed).bddAbove_image
    (hv.mono Set.inter_subset_right)
  refine ⟨max C D,fun x hx => ?_⟩
  rcases lt_or_ge B (srad x) with hr | hr
  · exact (h x hx hr).trans (le_max_left ..)
  · have e : v (reset x) = v x := by unfold v; rw [reset_srad, reset, ht x hx _]
    exact le_trans (hd ⟨_,⟨reset_ball hr,band_reset hx⟩,e⟩) (le_max_right ..)

lemma closed_bd (α) (u : V 4 → E) (Z : Zone) : IsClosed {c | Z.BdX α c u} := by
  refine isClosed_iff_frequently.mpr fun c hc => ?_
  change ∃ᶠ d in 𝓝 c, Z.BdX α d u at hc
  constructor
  · intro x hx
    exact (isClosed_iff_frequently.mp isClosed_Ici) c (hc.mono fun _ h => h.bound x hx)
  · intro x hx y hy hxy
    exact (isClosed_iff_frequently.mp (isClosed_le continuous_const
      (continuous_id.mul continuous_const))) c (hc.mono fun _ h => h.holder x hx y hy hxy)

end Apriori
end Engine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
