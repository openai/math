module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.TensorError
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz

/-!
# Freezing the error tensor, pricing and final proof of `GravityAPI`

Pointwise jet estimates on the coefficients of the second variation,
through any fixed number of derivatives. For a shell backdrop we get
a *pair* of envelopes: an amplitude and a smaller one that applies
when a scaled derivative lands. Either can be summed against shell
traces (with different frequency factors). For trial metrics we
allow an extra regular perturbation, with the scale of control of
its derivatives a free parameter.

We freeze the coefficients in jets taken on this variable scale,
while keeping the internal Einstein jets scaled at the distinguished
scale `r`. We use the following structural feature: with the two
variation slots both of order zero, the coefficient vanishes when
evaluated at a constant jet. In that case even at zeroth order we
get the smaller envelope (plus a regular term).

Finally combine with the ticket transfer estimates. We assume the
local wave estimates of `WaveAPI`, in particular for shell traces.
The result is packaged as `Duo.gain` (and `Duo.base` for plain size)
and `Trio.gain`. Composition with the X/Y norms in the
final sections uses price lemmas for selected frequencies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open MeasureTheory Set Micro Cyl Gauge Ultra Zoom
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

namespace TensorError
open scoped FilterAll Ultra.Auction Ultra.Grow
open Render Render.Gravity EAlg WJ Filter Topology

local notation "Fld" => V 4 → ℝ
local notation "I" => Fin 10

section

/-! ## Two-price jet calculation -/

section
open SmoothBranching.Extensions

variable [Zoom] {n : ℕ} {σ A D P : Hy ℝ} {x : Hy (V 4)}

/-- Freezing at a vector `v`, the remainder costs `D`. -/
structure Ice (n : ℕ) (σ : Hy ℝ) (x : Hy (V 4)) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Hy (V 4 → E)) (v : Hy E) (A D : Hy ℝ) : Prop where
  discount : D ≲[subp] A
  value : ‖v‖ ≲[subp] A
  rem : Focal subp n σ (fun y => f y - v) x D

namespace Ice

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Hy (V 4 → E)} {v : Hy E}

omit [Zoom] in
lemma pds_sub_c {l : List (Fin 4)} (h : l ≠ []) (f : V 4 → E) (v : E) :
    pds l (fun y => f y - v) = pds l f := by
  induction l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton l i _ =>
    simp only [pds_append, pds_cons, pds_nil]
    congr 1
    funext y
    simp [pd, fderiv_sub_const]

lemma raw (h : Ice n σ x f v A D) : Focal subp n σ f x A :=
  ((h.rem.jet.mono h.discount).add (.const h.value)).congr
    (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

lemma fine (h : Ice n σ x f v A D) (l) (hl : List.length l ≤ n)
    (hz : l = [] → Ev (v = 0)) :
    σ^l.length * ‖pds l f x‖ ≲[subp] D := by
  refine bsub ?_ (h.rem.scaled_pds l hl)
  by_cases g : l = []
  · exact (hz g).mono fun h => by simp [h]
  · exact .of_forall (by intro; rw [pds_sub_c g])

lemma smooth [Early] (h : Ice n σ x f v 1 D) (s : D ≺[subp] 1)
    {c : Hy E} (g : Casts v c) {F : E → ℝ} (b : Ev (ContDiffAt ℝ ∞ F c)) :
    Ice n σ x (F ∘ f) (F v) 1 D :=
  ⟨h.discount, (g.jet b).val, jet_pass (.const h.value) h.rem.jet s g b⟩

lemma map (h : Ice n σ x f v A D) (L : E →L[ℝ] ℝ) :
    Ice n σ x (L ∘ f) (L v) A D :=
  ⟨h.discount, by
    ugrow [Ev.of_forall (L.le_opNorm v), h.value],
   (h.rem.jet.map L).congr (.of_forall (.of_forall fun _ => (map_sub L ..).symm))⟩

end

variable {f g : Hy Fld} {v w : Hy ℝ}

lemma mul (h : Ice n σ x f v 1 D) (i : Ice n σ x g w A P)
    (c : D * A ≲[subp] P) : Ice n σ x (f*g) (v*w) A P := by
  refine ⟨i.discount, ?_, ?_⟩
  · simp only [norm_mul]
    ugrow [h.value, i.value]
  refine (((h.rem.jet.mul i.raw.jet (.const _)).mono c).add
    (((JetAt.const h.value).mul i.rem.jet (.const _)).mono (by ugrow []))).congr ?_
  refine .of_forall (.of_forall fun y => ?_)
  simp only [scope, Pi.mul_apply]
  ring

end Ice

omit [Zoom] in
lemma list_small {l : Hy (List (Fin 4))} (hl : Ev (l.length ≤ n)) :
    ∃ L : List (Fin 4), L.length ≤ n ∧ Ev (l = L) := by
  have hf : (Set.ofPred fun p : List (Fin 4) => p.length ≤ n).Finite := by
    refine (finite_iUnion (fun i : Fin (n+1) =>
      finite_range (fun g : Fin i → Fin 4 => List.ofFn g))).subset fun p hp => ?_
    exact mem_iUnion.mpr ⟨⟨p.length, Nat.lt_succ_of_le hp⟩, p.get, List.ofFn_get p⟩
  by_contra! h
  have e : Ev (∀ L : List (Fin 4), L.length ≤ n → l ≠ L) :=
    hf.eventually_all.mpr fun L g => ev_not.mpr (h L g)
  obtain ⟨_, h, g⟩ := (e.and hl).exists_point
  exact h _ g rfl

lemma focal_of {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} (c : Ev (ContDiffAt ℝ n f x))
    (h : ∀ l, List.length l ≤ n → σ^l.length * ‖pds l f x‖ ≲[subp] D) :
    Focal subp n σ f x D := by
  refine JetAt.of_pds (c.mono scope_cd) (fun l hl => ?_) (.const _)
  simp only [pds_scope, Pi.smul_apply, scope_center, norm_smul, Real.norm_eq_abs]
  obtain ⟨L,g,e⟩ := list_small hl
  refine bsub (e.mono fun a => congrArg (fun l => |_ ^ List.length l| * ‖pds l f x‖) a) ?_
  ugrow [h L g]

variable [Depth]

/-- `n` derivatives scaled at `σ` on top of two scaled at `r`.
Pay `A` for zeroth order and `D` for positive orders. -/
structure Texture (n : ℕ) (σ : Hy ℝ) (x : Hy (V 4)) (f : Hy Tensor)
    (A D : Hy ℝ) : Prop where
  cd : Ev (ContDiffAt ℝ ↑(n+2 : ℕ) f x)
  base : ‖f x‖ ≲[subp] A
  rows (l d) (hl : List.length l ≤ n) (hd : List.length d ≤ 2) (pos : 0 < (l++d).length) :
    σ^l.length * r^d.length * ‖pds (l++d) f x‖ ≲[subp] D

omit [Zoom] [Depth] in
lemma blank_norm (v) : ‖blank v‖ = ‖v‖ := by simp [blank, Prod.norm_mk]

namespace Texture

variable {f g : Hy Tensor} (h : Texture n σ x f A D)
include h

lemma mono {A' D' : Hy ℝ} (a : A ≲[subp] A') (d : D ≲[subp] D') :
    Texture n σ x f A' D' :=
  ⟨h.cd, h.base.trans a, fun _ _ l k p => (h.rows _ _ l k p).trans d⟩

lemma cd_short (m : ℕ) (le : m ≤ n + 2) :
    Ev (ContDiffAt ℝ m f x) := h.cd.mono fun g => g.of_le (by exact_mod_cast le)

lemma add (i : Texture n σ x g A D) : Texture n σ x (f+g) A D := by
  refine ⟨(h.cd.and i.cd).mono fun a => a.1.add a.2, ?_, ?_⟩
  · simp only [Pi.add_apply]
    ugrow [h.base, i.base, Ev.of_forall (norm_add_le (f x) (g x))]
  intro l d hl hd pos
  have le : (l++d).length ≤ n + 2 := by simpa using Nat.add_le_add hl hd
  have b : Ev (‖pds (l++d) (f+g) x‖ ≤ ‖pds (l++d) f x‖ + ‖pds (l++d) g x‖) :=
    ((h.cd_short _ le).and (i.cd_short _ le)).mono fun a =>
      (pds_add a.1 a.2).symm ▸ norm_add_le _ _
  aprice [b,h.rows l d hl hd pos,i.rows l d hl hd pos]

lemma smul {t : Hy ℝ} (ht : t ≲[subp] 1) : Texture n σ x (t • f) A D := by
  refine ⟨h.cd.mono fun c => c.const_smul t, ?_, ?_⟩
  · simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    ugrow [ht,h.base]
  intro l d hl hd pos
  simp only [pds_const_smul, norm_smul, Real.norm_eq_abs]
  ugrow [ht,h.rows l d hl hd pos]

lemma freeze (discount : D ≲[subp] A) :
    Ice n σ x (paint r f) (blank (f x)) A D := by
  refine ⟨discount, by simp only [blank_norm]; exact h.base, ?_⟩
  have dirs (d : List (Fin 4)) (hd : d.length ≤ 2) (p : 0 < d.length) :
      Focal subp n σ (fun y => r^d.length • pds d f y - 0) x D := by
    simp only [sub_zero]
    refine focal_of (h.cd.mono fun c => (c.pds d ?_).const_smul _) ?_
    · exact_mod_cast Nat.add_le_add_left hd n
    intro l hl
    simp only [pds_fun_const_smul, norm_smul, Real.norm_eq_abs, ← pds_append]
    ugrow [h.rows l d hl hd (by simp; omega)]
  have zero : Focal subp n σ (fun y => f y - f x) x D := by
    refine focal_of ((h.cd_short n (by omega)).mono fun c => c.sub contDiffAt_const) ?_
    intro l hl
    by_cases e : l = []
    · simp [e]
      ugrow []
    simp only [Ice.pds_sub_c e]
    simpa using h.rows l [] hl (by simp) (by simp; exact List.length_pos_iff.mpr e)
  unfold Focal scope
  simp only [paint, scaleJet2, j2, scaleJet1, j1, blank, Prod.mk_sub_mk]
  refine (zero.jet.prodMk (.pi (fun i => ?_))).prodMk (.pi fun i => .pi fun j => ?_)
  · simpa only [List.length_singleton, pow_one] using! (dirs [i] (by simp) (by simp)).jet
  · exact (dirs [i,j] le_rfl (by simp)).jet

end Texture

/-- A frozen-coefficient estimate for the layer. -/
structure Glaze (n : ℕ) (σ : Hy ℝ) (x : Hy (V 4)) (f : Hy Tensor) (D : Hy ℝ) : Prop where
  layerIce (η : Fld) (hη : TestMask η) (i : I) (a b : Slot) :
    ∃ v : Hy ℝ, Ice n σ x (η • layer i a b r f) v 1 D ∧
      (a.len = 0 → b.len = 0 → Ev (v = 0))

lemma Texture.glaze [Early] {f g : Hy Tensor}
    (h : Texture n σ x f 1 D) (hx : Ev (x ∈ ringSet)) (hg : GoodMetric (met g))
    (close : dist (f x) (g x) ≺[Zoom.mac] 1)
    (tiny : D ≺[subp] 1) (speed : σ ≲[subp] D) : Glaze n σ x f D := by
  obtain ⟨u, hu, hs, hd⟩ := near_std_sliced hg (hx.mono ring_ne)
  have p : Casts (f x) u := Casts.close ⟨hu,hd⟩ close
  have near : Casts (blank (f x)) (blank u) := by
    refine ⟨hu.map _, (nearAt_nhds_iff (hu.map _)).mp ?_⟩
    exact p.near.map (.const blank)
      (.of_forall fun h => (show ContinuousAt blank u by unfold blank; fun_prop) h)
  have rich : Ev (Rich (blank u)) := hs.mono fun h => h.det_ne
  have ok : Ev (Rich (blank (f x))) :=
    near.near.ev (.const Rich) (rich.mono Rich.near)

  obtain ⟨y, shadow, hy⟩ := Casts.exists_of (.const ringSet) (.of_forall fun g => ring_compact g) hx
  have d : D ≲[subp] 1 := by ugrow [tiny]
  have pos : Ice n σ x id x 1 D := by
    refine ⟨d, by ugrow [hx.mono ring_norm], ?_⟩
    unfold Focal scope
    simp only [id_eq, add_sub_cancel_left]
    exact ((JetAt.id (by simp; ugrow [])).const_smul speed).mono (by ugrow [])

  constructor
  intro η hη i a b
  have m := pos.smooth tiny shadow (F := η) (.of_forall hη.smooth.contDiffAt)
  have r := pos.smooth tiny shadow (F := fun x => rad x ^ 2)
    (hy.mono fun h => (contDiffAt_rad (ring_ne h)).pow 2)
  have c := (h.freeze d).smooth tiny near (F := pigment i a b)
    (rich.mono fun h => smooth_pigment h i a b)
  have e : D * 1 ≲[subp] D := by ugrow []
  refine ⟨_, m.mul (r.mul c e) e, fun a b => ?_⟩
  exact ok.mono fun h => by rw [pigment_blank h a b, mul_zero, mul_zero]

variable {η : Fld}

omit [Depth] in
lemma Ice.note_est {c : Hy Fld} {v : Hy ℝ} (h : Ice n σ x (η • c) v A D)
    (l) (hl : List.length l = n) :
    note σ η c l x ≲[subp] A ∧
      ((n = 0 → Ev (v = 0)) → note σ η c l x ≲[subp] D) := by
  have a := h.raw.scaled_pds l hl.le
  simp only [Real.norm_eq_abs] at a
  unfold note
  refine ⟨by ugrow [a], fun c => ?_⟩
  have b := h.fine l hl.le (fun e => c (by rw [← hl, e]; rfl))
  simp only [Real.norm_eq_abs] at b
  ugrow [b]

namespace Glaze

variable {f : Hy Tensor} (h : Glaze n σ x f D)
include h

lemma notes (hη : TestMask η) (i : I) (a b : Slot) (l) (hl : List.length l = n) :
    note σ η (layer i a b r f) l x ≲[subp] 1 ∧
      (a.len = 0 → b.len = 0 → note σ η (layer i a b r f) l x ≲[subp] D) :=
  let ⟨_, t, z⟩ := h.layerIce η hη i a b
  ⟨(t.note_est _ hl).1, fun ea eb => (t.note_est _ hl).2 fun _ => z ea eb⟩

omit h [Zoom] [Depth] in
lemma blank_high (a : Slot) (ha : a.len ≠ 0) (v) : a.coord (blank v) = 0 := by
  rcases a with ⟨i, _|⟨j, _|k⟩⟩
  · exact (ha rfl).elim
  · rfl
  · rfl

lemma embers_notes (hη : TestMask η) {u : Hy Tensor} (q : Texture n σ x u A P)
    (discount : P ≲[subp] A) (match_cost : D*A ≲[subp] P)
    (i : I) (a b : Slot) (l) (hl : List.length l = n) :
    note σ η (embers i a b r f u) l x ≲[subp] A ∧
      ((n = 0 → b.len = 0) → note σ η (embers i a b r f u) l x ≲[subp] P) := by
  obtain ⟨v,t,z⟩ := h.layerIce η hη i a b
  have e := t.mul ((q.freeze discount).map a.coord) match_cost
  have eq : @Eq (Hy Fld) (η • embers i a b r f u)
      ((η • layer i a b r f) * (a.coord ∘ paint r u)) := by
    funext _ y
    simp only [Pi.mul_apply, Function.comp_apply, paint_coord, embers, Pi.smul_apply,
      smul_eq_mul, mul_assoc]
  rw [← eq] at e
  refine ⟨(e.note_est l hl).1, fun p => (e.note_est l hl).2 fun g => ?_⟩
  by_cases ea : a.len = 0
  · exact (z ea (p g)).mono fun h => by rw [h, zero_mul]
  · exact .of_forall (by intro; rw [blank_high a ea, mul_zero])

end Glaze

/-! ## Shell envelopes -/

structure Wrap where
  w : Hy ℝ
  cells : Hy (Finset ShellData)

namespace Wrap

/-- The i = 0 envelope for the size, i = 1 for positive-order derivatives.
On overlap, we simply add the envelopes. -/
def tick (E : Wrap) (i : ℕ) : Hy (ShellData → ℝ) :=
  fun s => |E.w * (r/s.R) * (r/s.d)^i|

def piece (E : Wrap) (i : ℕ) : Hy (ShellData → Fld) :=
  fun s => s.A.indicator (fun _ => E.tick i s)

def bill (E : Wrap) (i : ℕ) : Hy Fld := fun x => ∑ s ∈ E.cells, E.piece i s x

structure Valid (E : Wrap) (g : Hy Coeff) (θ : Hy ℝ) : Prop where
  amount : E.w * (E.cells.card : ℝ) ≲[subp] θ
  slot (s : Hy ShellData) (hs : Ev (s ∈ E.cells)) :
    IsShell g s.d s.R s.A ∧ r ≲[subp] s.d

lemma piece_nonneg (E : Wrap) (i) : Ev (∀ s x, 0 ≤ E.piece i s x) :=
  .of_forall fun _ _ => indicator_nonneg (fun _ _ => abs_nonneg _) _

lemma nn (E : Wrap) (i) (x : Hy (V 4)) : Ev (0 ≤ E.bill i x) :=
  (E.piece_nonneg i).mono fun h => Finset.sum_nonneg fun _ _ => h _ _

variable {E : Wrap} {s : Hy ShellData}

lemma piece_on (E : Wrap) (i) (h : Ev (x ∈ s.A)) :
    Ev (E.piece i s x = |E.w * (r/s.R) * (r/s.d)^i|) :=
  h.mono fun t => indicator_of_mem t _

lemma piece_out (E : Wrap) (i) (h : ¬ Ev (x ∈ s.A)) :
    Ev (E.piece i s x = 0) :=
  (ev_not.mpr h).mono fun t => indicator_of_notMem t _

lemma tick_bound (i) (hs : Ev (s ∈ E.cells)) (hx : Ev (x ∈ s.A)) :
    E.w * (r/s.R) * (r/s.d)^i ≲[subp] E.bill i x :=
  ⟨1, subp.const _, .of_forall one_pos, filter_all _ => by
    rw [one_mul, abs_of_nonneg ¡(E.nn i x), ← ¡(E.piece_on i hx)]
    exact Finset.single_le_sum (f := fun s => E.piece i s x)
      (fun _ _ => (¡(E.piece_nonneg i)) _ _) ¡hs⟩

lemma bill_bound (i : ℕ) {f : Hy (ShellData → ℝ)}
    (hf : Ev (∀ s, 0 ≤ f s))
    (h : ∀ s : Hy ShellData, Ev (s ∈ E.cells) → D * E.piece i s x ≲[subp] f s) :
    D * E.bill i x ≲[subp] ∑ s ∈ E.cells, f s := by
  obtain ⟨c,a,b,t⟩ := subp.uniform (fun s => s ∈ E.cells) (fun s => D * E.piece i s x) f h
  refine ⟨c,a,b, ?_⟩
  filter_upwards [t,hf] with _ t hf
  rw [abs_of_nonneg (Finset.sum_nonneg (fun s _ => hf s)), Finset.mul_sum, bill, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum
    fun s hs => by simpa only [abs_of_nonneg (hf s)] using t s hs)

namespace Valid

variable {g : Hy Coeff} {θ : Hy ℝ} (v : E.Valid g θ) (x : Hy (V 4))
include v

lemma bound : E.bill 0 x ≲[subp] θ := by
  have t : 1 * E.bill 0 x ≲[subp] ∑ _s ∈ E.cells, |E.w| := by
    refine bill_bound _ (.of_forall fun _ => abs_nonneg _) fun s hs => ?_
    obtain ⟨h,p⟩ := v.slot s hs
    by_cases hx : Ev (x ∈ s.A)
    · aprice [E.piece_on 0 hx, p, h.sizes]
    · aprice [E.piece_out 0 hx]
  simp only [Finset.sum_const,nsmul_eq_mul] at t
  ugrow [t,v.amount]

lemma down : E.bill 1 x ≲[subp] E.bill 0 x := by
  suffices 1 * E.bill 1 x ≲[subp] E.bill 0 x by ugrow [this]
  refine bill_bound _ ((E.piece_nonneg 0).mono fun h s => h s _) fun s hs => ?_
  obtain ⟨h,p⟩ := v.slot s hs
  by_cases hx : Ev (x ∈ s.A)
  · aprice [E.piece_on 1 hx,E.piece_on 0 hx, p, h.sizes]
  · aprice [E.piece_out 1 hx]

lemma up : r * E.bill 0 x ≲[subp] E.bill 1 x := by
  refine bill_bound _ ((E.piece_nonneg 1).mono fun h s => h s _) fun s hs => ?_
  obtain ⟨h,p⟩ := v.slot s hs
  by_cases hx : Ev (x ∈ s.A)
  · aprice [E.piece_on 1 hx,E.piece_on 0 hx, p, h.sizes]
  · aprice [E.piece_out 0 hx]

end Valid

structure Covers (E : Wrap) (η : Fld) (u : Hy Tensor) : Prop where
  covers (x : Hy (V 4)) (hx : Ev (x ∈ tsupport η)) (n : ℕ) :
    Ev (jnorm n u x ≠ 0) → ∃ s : Hy ShellData, Ev (s ∈ E.cells) ∧ Ev (x ∈ s.A) ∧
      jnorm n u x ≲[subp] E.w * r / (s.R * s.d^n)

end Wrap

lemma shield_wrap {g : Hy Coeff} {θ : Hy ℝ} {u : Hy Tensor} (hη : TestMask η)
    (h : Shield g u θ) (j : Hy ℤ) :
    ∃ E : Wrap, E.Valid (torMet g j) θ ∧ E.Covers η (recenter j u) := by
  obtain ⟨w,s,t,p,q⟩ := h _ hη.isCompact hη.supp j
  exact ⟨⟨w,s⟩, ⟨show w * (s.card : ℝ) ≲[subp] θ by aprice [t], p⟩, ⟨q⟩⟩

omit [Zoom] [Depth] in
lemma at_support (hη : TestMask η) (hx : Ev (x ∈ tsupport η)) : Ev (x ∈ ringSet) :=
  hx.mono fun t => interior_subset (hη.supp t)

namespace Wrap.Covers

variable {g : Hy Coeff} {θ : Hy ℝ} {u : Hy Tensor} {E : Wrap} (h : E.Covers η u)
  (v : E.Valid g θ) (hx : Ev (x ∈ tsupport η))
include h v hx

lemma charge (n i : ℕ) (le : i ≤ n) :
    r^n * jnorm n u x ≲[subp] E.bill i x := by
  by_cases pos : Ev (jnorm n u x ≠ 0)
  · obtain ⟨s,p,q,b⟩ := h.covers _ hx n pos
    obtain ⟨m,d⟩ := v.slot _ p
    aprice [le, m.sizes, d, b, tick_bound i p q]
  · have e : Ev (jnorm n u x = 0) := not_not.mp (pos ∘ ev_not.mpr)
    aprice [e]

lemma texture (cd : Ev (ContDiffAt ℝ ↑(n+2 : ℕ) u x)) (speed : σ ≲[subp] r) :
    Texture n σ x u (E.bill 0 x) (E.bill 1 x) := by
  have row (l : List (Fin 4)) (len : l.length ≤ n+2) :
      Ev (‖pds l u x‖ ≤ jnorm l.length u x) :=
    cd.mono fun t => norm_pds_le_jnorm (t.of_le (by exact_mod_cast len)) le_rfl
  refine ⟨cd, ?_, ?_⟩
  · have b : Ev (‖u x‖ ≤ jnorm 0 u x) := row [] (by simp)
    aprice [b, h.charge v hx 0 0 le_rfl]
  intro l d hl hd pos
  have b := row (l++d) (by simpa using Nat.add_le_add hl hd)
  have c := h.charge v hx _ 1 pos
  simp only [List.length_append] at b c
  simp only [pow_add] at c
  refine Budget.Bound.trans ?_ c
  exact ((speed.pow _).mul .rfl).mul (.of_le (.of_forall (norm_nonneg _)) b)

end Wrap.Covers

variable [Early] [Slow]

lemma texture_base {g : Hy Tensor} (h : GoodMetric (met g)) (j : Hy ℤ)
    (hx : Ev (x ∈ ringSet)) (speed : σ ≲[subp] r) :
    Texture n σ x (recenter j g) 1 r := by
  have p (k : ℕ) := recenter_jet (h.base_mac k) j hx
  refine ⟨(p _).cd, (p 0).val, fun l d _ _ pos => ?_⟩
  have b := (JetAt.pds (k:=0) (l++d) (p _)).val
  simp only [List.length_append] at pos
  refine Budget.Bound.mul_right ?_ b
  refine ((speed.pow _).mul .rfl).trans ?_
  simp only [← pow_add]
  exact .of_le (.mono r_pos fun h => pow_nonneg h.le _)
    (filter_all _ => pow_le_of_le_one (¡r_pos).le (¡r_lt).le pos.ne')

/-! ## Input coefficients, including along paths -/

/-- Enough scale control to differentiate the trial member.
Besides the n derivatives at σ-scale, reserve four powers of
the basic `tau` for the two slot derivatives and sup norm. -/
structure Lens (w : Hy (ℝ → ℝ)) (n : ℕ) (σ : Hy ℝ) : Prop where
  speed : σ ≲[subp] r
  cost (k : Hy ℝ) (ok : Ev (1 ≤ k)) (m : ℕ) (le : m ≤ n) :
    (σ*k)^m * tau r k^4 ≲[subp] w k

structure Grade (w : Hy (ℝ → ℝ)) : Prop where
  moderate : Moderate w
  start : Lens w 0 r

structure Ink (g : Hy Coeff) (η : Fld) (c : Hy Fld) : Prop where
  good : GoodTor g
  mask : TestMask η
  cd (n : ℕ) : Ev (OffReg n c)

/-- Coefficient for use with two atoms (slot 1 filled with the shell perturbation). -/
structure Duo (g : Hy Coeff) (θ : Hy ℝ) (η : Fld) (c : Hy Fld) (d : ℕ) : Prop
    extends Ink g η c where
  low : d ≤ 2
  estimates : ∃ E : Wrap, E.Valid g θ ∧
    ∀ l (x : Hy (V 4)), note r η c l x ≲[subp] E.bill 0 x ∧
      ((l.length = 0 → d = 0) → note r η c l x ≲[subp] E.bill 1 x)

/-- Coefficient for use with three atoms. -/
structure Trio (g : Hy Coeff) (w : Hy (ℝ → ℝ)) (η : Fld) (c : Hy Fld)
    (d e : ℕ) : Prop extends Ink g η c where
  low : d ≤ 2 ∧ e ≤ 2
  estimates : ∃ E : Wrap, E.Valid g 1 ∧
    ∀ (σ : Hy ℝ) l, Lens w l.length σ → ∀ x : Hy (V 4),
      note σ η c l x ≲[subp] 1 ∧
        (d = 0 → e = 0 → note σ η c l x ≲[subp] √r + E.bill 1 x)

variable {g G f u v : Hy Tensor} {θ t : Hy ℝ} {w : Hy (ℝ → ℝ)}

structure Guest (g : Hy Tensor) (w : Hy (ℝ → ℝ)) (u : Hy Tensor) : Prop where
  fine : Fine u
  cost : u ≲g[poly, X (met g) w] r ^ (1.79 : ℝ)

section
omit [Zoom] [Depth] [Early] [Slow]

lemma fine_add (p : Fine u) (q : Fine v) : Fine (u+v) :=
  fun n => ((p n).and (q n)).mono fun h => (cdGauge_valid _).add_mem h.1 h.2

lemma fine_sub (p : Fine u) (q : Fine v) : Fine (u-v) :=
  fun n => ((p n).and (q n)).mono fun h => (cdGauge_valid _).sub_mem h.1 h.2

lemma fine_smul (p : Fine u) (t : Hy ℝ) : Fine (t • u) :=
  fun n => (p n).mono ((cdGauge_valid _).smul_mem t)

lemma center_ne (j : Hy ℤ) (hx : Ev (x ≠ 0)) : Ev (dy j x ≠ 0) :=
  hx.mono fun h => smul_ne_zero (by positivity) h

end

omit [Depth] [Early] [Slow] in
lemma t_bound (ht : Ev (t ∈ Icc (0:ℝ) 1)) : t ≲[subp] 1 :=
  .of_le (ht.mono And.left) (ht.mono And.right)

structure Pinned (g f : Hy Tensor) : Prop where
  ref : GoodMetric (met g)
  fine : Fine f
  close (x : Hy (V 4)) (hx : Ev (x ≠ 0)) : dist (f x) (g x) ≺[Zoom.mac] 1

section
omit [Depth] [Early] [Slow]

lemma Pinned.good (p : Pinned g f) : Ev (Good f) :=
  good_of_close p.ref p.close

lemma Pinned.centered (p : Pinned g f) (j : Hy ℤ) :
    Pinned (recenter j g) (recenter j f) :=
  ⟨p.ref.recentered j, p.fine.recentered j, fun _ hx => p.close _ (center_ne j hx)⟩

lemma route_of (fu : Fine u) (fv : Fine v)
    (h : ∀ t : Hy ℝ, Ev (t ∈ Icc (0:ℝ) 1) → Pinned g (u + t • v)) (j : Hy ℤ) :
    Ev (Route (recenter j u) (recenter j v)) := by
  have b : Ev (∀ t ∈ Icc (0:ℝ) 1, Good (recenter j u + t • recenter j v)) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht => ((h t ht).centered j).good
  exact filter_all _ =>
    ⟨¡(fine_off (fu.recentered j) _), ¡(fine_off (fv.recentered j) _), ¡b⟩

end

section
variable (p : Backdrop g G θ)
include p

omit [Early] [Slow] in
lemma base_fine : Fine g := p.ref.base_mac.fine
omit [Early] [Slow] in
lemma change_fine : Fine (G-g) := fine_sub p.fine (base_fine p)
omit [Slow] in
lemma theta : θ ≺[subp] 1 := by tempoB [p.small]

lemma shell_pin (ht : Ev (t ∈ Icc (0:ℝ) 1)) : Pinned g (g + t • (G-g)) := by
  refine ⟨p.ref, fine_add (base_fine p) (fine_smul (change_fine p) _), fun x hx => ?_⟩
  simp only [dist_eq_norm, Pi.add_apply, Pi.smul_apply, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs]
  tempoB [p.shield.sup hx, theta p, t_bound ht]

lemma shell_route (j : Hy ℤ) : Ev (Route (recenter j g) (recenter j (G-g))) :=
  route_of (base_fine p) (change_fine p) (fun _ => shell_pin p) j

omit [Early] [Slow] in
lemma change_texture {j : Hy ℤ} {E : Wrap} (hη : TestMask η)
    (v : E.Valid (torMet (met g) j) θ) (h : E.Covers η (recenter j (G-g)))
    (hx : Ev (x ∈ tsupport η)) (speed : σ ≲[subp] r) :
    Texture n σ x (recenter j (G-g)) (E.bill 0 x) (E.bill 1 x) :=
  h.texture v hx (filter_all _ =>
    (¡(fine_off ((change_fine p).recentered j) _)) _ (ring_ne ¡(at_support hη hx))) speed

lemma duo_shell (hη : TestMask η) (j : Hy ℤ) (ht : Ev (t ∈ Icc (0:ℝ) 1))
    (i : I) (a b : Slot) :
    Duo (torMet (met g) j) θ η
      (embers i a b r (recenter j g + t • recenter j (G-g)) (recenter j (G-g))) b.len := by
  have pin : Pinned (recenter j g) (recenter j g + t • recenter j (G-g)) :=
    (shell_pin p ht).centered j
  refine ⟨⟨p.ref.torMet_good _, hη, fun n => ?_⟩, b.len_le, ?_⟩
  · exact filter_all _ => embers_cd ¡(fine_off pin.fine _) ¡pin.good
      ¡(fine_off ((change_fine p).recentered j) _) _ _ _ _
  obtain ⟨E,v,h⟩ := shield_wrap hη p.shield j
  refine ⟨E,v, fun l x => ?_⟩
  by_cases hx : Ev (x ∈ tsupport η)
  swap
  · have z := (ev_not.mpr hx).mono (note_out r η
      (embers i a b r (recenter j g + t • recenter j (G-g)) (recenter j (G-g))) l)
    exact ⟨by ugrow [z], fun _ => by ugrow [z]⟩
  have q := at_support hη hx
  have u := change_texture (n:=l.length) p hη v h hx .rfl
  have htiny := theta p
  have ha := v.bound x
  have hb := v.down x
  have nn := E.nn 1 x
  have d : Texture l.length r x (recenter j g + t • recenter j (G-g)) 1
      (r + E.bill 1 x) :=
    ((texture_base p.ref j q .rfl).mono .rfl (by tempoR [nn])).add
      ((u.smul (t_bound ht)).mono (by ugrow [ha,htiny]) (by tempoR [nn]))
  exact (d.glaze q pin.ref (pin.close _ (q.mono ring_ne))
    (by tempoR [ha,hb,htiny]) (by tempoR [nn])).embers_notes hη u hb
      (by ugrow [v.up x,ha,htiny]) i a b l rfl

end

namespace Guest

section
omit [Early] [Slow]

lemma zero : Guest g w 0 :=
  ⟨fun _ => .of_forall (cdGauge_valid _).zero_mem, x_ok.zero⟩

lemma slide (p : Guest g w u) (q : Guest g w v) (ht : Ev (t ∈ Icc (0:ℝ) 1)) :
    Guest g w (v + t • (u-v)) :=
  ⟨fine_add q.fine (fine_smul (fine_sub p.fine q.fine) _),
   x_ok.add q.cost ((x_ok.smul ((t_bound ht).mono subp_poly) (x_ok.sub p.cost q.cost)).trans
     (by ugrow []))⟩

end

variable (q : Guest g w u) (hw : Grade w)
include q hw

omit [Slow] in
lemma weaker : u ≲g[poly, X (met g) (tw r 2)] r ^ (1.79 : ℝ) := by
  refine q.cost.xMono (fun k hk => ?_)
  have a := hw.start.cost k hk 0 le_rfl
  unfold tau at a
  unfold tw tau
  ugrow [hk,r_pos,a,subp_poly]

variable [Deep] [CylAPI]

lemma pin (p : Backdrop g G θ) : Pinned g (G + u) :=
  ⟨p.ref, fine_add p.fine q.fine, p.close_add (q.weaker hw)⟩

attribute [local instance] kernels torAPI
variable [WaveAPI]

lemma texture (hg : GoodMetric (met g)) (hη : TestMask η) (hx : Ev (x ∈ tsupport η))
    (lens : Lens w n σ) (j : Hy ℤ) :
    Texture n σ x (recenter j u) √r √r := by
  obtain ⟨χ,hχ,e⟩ := hη.enlarge
  have bound (l d) (hl : List.length l ≤ n) (hd : List.length d ≤ 2) :
      σ^l.length * r^d.length * ‖pds (l++d) (recenter j u) x‖ ≲[subp] √r := by
    refine bsub (hx.mono fun t => congrArg (fun z => _ * ‖z‖)
      ((patch_near hη e u j t).pds_eq)) ?_
    have good := hg.torMet_good j
    have b := xt_diff good hw.moderate subp_poly
      (((spaces subp_poly).x_bridge hg hw.moderate).look hχ q.cost j)
      (fine_look q.fine hχ j) (l++d)
    obtain ⟨C,c,diff⟩ := b.spend subp
    obtain ⟨k,m,z,_,hz,s⟩ := select_atom diff good.inv (mod_diff hw.moderate _)
      (.of_forall (Admits.eval x))
    have sup := (WaveAPI.est good (by norm_num) (.ofAtom hz)).sup x
    have hk := hz.mono Atom.k1
    have log := logFee_tau hk (by norm_num : (0:ℝ) < 1/3)
    have cost := lens.cost k hk _ hl
    simp only [List.length_append,pow_add] at s
    unfold tau at cost log
    have dd : (r*k)^d.length ≲[subp] (1+r*k)^2 := by aprice [hk,r_pos,hd]
    simp only [mul_pow] at cost dd
    ugrow [subp_poly,poly_far,r_pos,r_small,s,hk,sup,log,c,cost,dd]
  refine ⟨?_, by simpa using bound [] [] (by simp) (by simp), fun l d a b _ => bound l d a b⟩
  exact filter_all _ => (¡(fine_off (q.fine.recentered j) _)) _ (ring_ne ¡(at_support hη hx))

lemma trio (p : Backdrop g G θ) (hη : TestMask η) (j : Hy ℤ)
    (i : I) (a b : Slot) :
    Trio (torMet (met g) j) w η (layer i a b r (recenter j (G+u))) a.len b.len := by
  have pin := (q.pin hw p).centered j
  refine ⟨⟨p.ref.torMet_good _, hη, fun n => ?_⟩, ⟨a.len_le,b.len_le⟩, ?_⟩
  · exact filter_all _ => layer_cd ¡(fine_off pin.fine _) ¡pin.good _ _ _ _
  obtain ⟨E,v,h⟩ := shield_wrap hη p.shield j
  have tiny := theta p
  refine ⟨E, ⟨by ugrow [tiny,v.amount], v.slot⟩, fun σ l lens x => ?_⟩
  by_cases hx : Ev (x ∈ tsupport η)
  swap
  · have z := (ev_not.mpr hx).mono (note_out σ η (layer i a b r (recenter j (G+u))) l)
    exact ⟨by ugrow [z], fun _ _ => by ugrow [z]⟩
  have m := at_support hη hx
  have ha := v.bound x
  have hb := v.down x
  have nn := E.nn 1 x
  have d1 := texture_base (n:=l.length) p.ref j m lens.speed
  have d2 := change_texture (n:=l.length) p hη v h hx lens.speed
  have d3 := q.texture hw p.ref hη hx lens j
  have sr : r ≲[subp] √r + E.bill 1 x := by tempoR [nn]
  have both : Texture l.length σ x (recenter j (g + (G-g))) 1 (√r + E.bill 1 x) :=
    (d1.mono .rfl sr).add (d2.mono (by ugrow [ha,tiny]) (by ugrow [nn]))
  simp only [add_sub_cancel] at both
  have all : Texture l.length σ x (recenter j (G+u)) 1 (√r + E.bill 1 x) :=
    both.add (d3.mono (by tempoR []) (by ugrow [nn]))
  exact (all.glaze m pin.ref (pin.close _ (m.mono ring_ne)) (by tempoR [tiny,ha,hb])
    (lens.speed.trans sr)).notes hη i a b l rfl

end Guest

variable [Deep] [CylAPI] (p : Backdrop g G θ) (hw : Grade w)
  (q : Guest g w u) (s : Guest g w v)
include p hw q s

lemma guest_pin (ht : Ev (t ∈ Icc (0:ℝ) 1)) :
    Pinned g (G+v+t • (u-v)) := by
  simpa only [add_assoc] using (q.slide s ht).pin hw p

lemma guest_route (j : Hy ℤ) : Ev (Route (recenter j (G+v)) (recenter j (u-v))) :=
  route_of (fine_add p.fine s.fine) (fine_sub q.fine s.fine)
    (fun _ => guest_pin p hw q s) _

lemma trio_guest [WaveAPI] (hη : TestMask η) (j : Hy ℤ) (ht : Ev (t ∈ Icc (0:ℝ) 1))
    (i : I) (a b : Slot) :
    Trio (torMet (met g) j) w η
      (layer i a b r (recenter j (G+v) + t • recenter j (u-v))) a.len b.len := by
  simpa only [←add_assoc] using! (q.slide s ht).trio hw p hη j i a b

end

/-! ## Envelope integration

Envelopes multiplied by a ticket pair have useful L¹ (or with a
single ticket, L²) bounds. The tickets need not be normalized:
the cost is the product of their payments.
-/

variable [Zoom] {g : Hy Coeff} {z u v w f : Hy Fld}
  {θ σ k l m P Q R K : Hy ℝ} {B : Budget} {η : Fld}

omit [Zoom] in
lemma lpair_mul {μ : Hy (Measure (V 4))} (h : z ≲g[B,L2 μ] P)
    (g : u ≲g[B,L2 μ] Q) : z*u ≲g[B,L1 μ] P*Q :=
  h.lcs g fun _ => by simp only [Pi.mul_apply,norm_mul]; exact .rfl

omit [Zoom] in
lemma mask_product {p : OneTwo} {A : Hy (Set (V 4))} (ha : Ev (MeasurableSet A))
    (h : z ≲g[B,Gauge.L p (volume.restrict A)] P) (c : Hy ℝ) :
    A.indicator (fun _ => c) * z ≲g[B,Gauge.L p ringVol] c*P := by
  have t : c • z ≲g[B,Gauge.L p (volume.restrict A)] c*P :=
    L_ev.smul .rfl h
  refine ((t.lindicator ha).lcongr ?_).lrestrict
  refine .of_forall (.of_forall fun x => ?_)
  by_cases e : x ∈ A
  · simp [e]
  · simp [e]

/-- Fee allows shell testing at frequency `k`. -/
structure Rate (B : Budget) (k : Hy ℝ) : Prop where
  le : subp ≤ B
  shell : poly ≤ B ∨ 1 ≺[poly] k

lemma rate : Rate poly k := ⟨subp_poly, Or.inl le_rfl⟩

namespace Ticket
variable (h : Ticket g k z P)
include h

lemma ring_l2 : z ≲g[subp,L2 ringVol] P / √k :=
  let ⟨_,t⟩ := h
  (t.size.map (h.band.mono fun b _ => tor_ring_l2 b.continuous b.per)).trans
    (by ugrow [t.m1,h.one])

variable [Early] [WaveAPI] (good : GoodTor g)
include good

lemma est : WaveEst ℝ g k z P :=
  let ⟨_,t⟩ := h; WaveAPI.est good (by norm_num) t

lemma on_shell (hb : Rate B k) {s : Hy ShellData} (hs : IsShell g s.d s.R s.A) :
    z ≲g[B,L2 (volume.restrict s.A)] P * √(s.R * min s.d k⁻¹) := by
  rcases hb.shell with a|a
  · exact ((h.est good).shell hs).mono a
  · exact ((h.est good).shell_high hs a).mono hb.le

variable (p : Ticket g l u Q)
include p

lemma mixed :
    z*u ≲g[subp,L2 ringVol] (P/√k) * (Q * √l * logFee l) := by
  have c : Ev (Continuous (z*u)) := (h.cont.and p.cont).mono fun a => a.1.mul a.2
  have t : Ev (TPer (z*u)) := (h.band.and p.band).mono fun a => a.1.per.map₂ a.2.per (·*·)
  refine (sliced_product (h.est good).slice (p.est good).str c (fun x => ?_)).map
    ((c.and t).mono fun a _ => tor_ring_l2 a.1 a.2)
  have b := p.band.mono fun h => le_sliceMax h.continuous h.per x
  simp only [Pi.mul_apply,norm_mul]
  ugrow [b]

lemma partners [Depth] [Slow] (hk : Ev (k ≤ K)) (hl : Ev (l ≤ K)) :
    z*u ≲g[subp,L2 ringVol] √(tau r K) * P * Q := by
  have logk := logFee_tau h.one (by norm_num : (0:ℝ) < 1/2)
  have logl := logFee_tau p.one (by norm_num : (0:ℝ) < 1/2)
  unfold tau at *
  by_cases c : Ev (l ≤ k)
  · exact (h.mixed good p).trans (by ugrow [r_pos,h.one,p.one,c,hl,logl])
  · have d := ev_not.mpr c
    have e : @Eq (Hy Fld) (z*u) (u*z) := by funext; exact mul_comm _ _
    rw [e]
    exact (p.mixed good h).trans (by ugrow [r_pos,h.one,p.one,d,hk,logk])

end Ticket

variable [Depth]

namespace Wrap.Valid

variable {E : Wrap} (vld : E.Valid g θ)
include vld

lemma billed {p : OneTwo} (i : ℕ) (hb : subp ≤ B)
    (h : ∀ s : Hy ShellData, Ev (s ∈ E.cells) →
      E.piece i s * z ≲g[B,Gauge.L p ringVol] E.w * P) :
    E.bill i * z ≲g[B,Gauge.L p ringVol] θ*P := by
  have t := L_ev.sumByCard (x := fun s => E.piece i s * z) h
  refine ((t.lcongr ?_)).trans (by ugrow [hb,vld.amount])
  exact .of_forall (.of_forall fun x => by
    simp only [Finset.sum_apply, Pi.mul_apply, bill, Finset.sum_mul])

variable [Early] [WaveAPI] (good : GoodTor g) (bk : Rate B k)
    (hz : Ticket g k z P) (bl : Rate B l) (hu : Ticket g l u Q)
include good bk hz

lemma weighted_one : E.bill 1 * z ≲g[B,L2 ringVol] θ * (r * P) := by
  refine vld.billed 1 bk.le (fun s hs => ?_)
  obtain ⟨sh,f⟩ := vld.slot s hs
  refine (mask_product sh.meas (hz.on_shell good bk sh) _).trans ?_
  unfold tick
  aprice [sh.sizes,bk.le,f,hz.one,r_pos]

include bl hu

lemma weighted_two : E.bill 1 * (z*u) ≲g[B,L1 ringVol] θ * (r^2 * P*Q) := by
  refine vld.billed 1 bk.le (fun s hs => ?_)
  obtain ⟨sh,f⟩ := vld.slot s hs
  refine (mask_product sh.meas
    (lpair_mul (hz.on_shell good bk sh) (hu.on_shell good bl sh)) _).trans ?_
  unfold tick
  aprice [sh.sizes,hz.one,hu.one]

lemma weighted_zero : E.bill 0 * (z*u) ≲g[B,L1 ringVol] θ * (r / √(k*l) * P*Q) := by
  refine vld.billed 0 bk.le (fun s hs => ?_)
  obtain ⟨sh,f⟩ := vld.slot s hs
  refine (mask_product sh.meas
    (lpair_mul (hz.on_shell good bk sh) (hu.on_shell good bl sh)) _).trans ?_
  unfold tick
  aprice [sh.sizes,hz.one,hu.one]

end Wrap.Valid

omit [Zoom] [Depth] in
lemma sound_of (h : f*u ≲g[B,L1 ringVol] P) : sound f u ≲[B] P :=
  h.lintegral_real

omit [Zoom] [Depth] in
lemma cheaper {c : Hy Fld} (h : ∀ x : Hy (V 4), f x ≲[B] c x)
    (t : c*u ≲g[B,L1 ringVol] P) : sound f u ≲[B] P :=
  sound_of (t.ldom fun x => by simp only [Pi.mul_apply,Real.norm_eq_abs]; ugrow [h x])

variable [Early] [WaveAPI] {d e : ℕ} {c : Hy Fld}

lemma Duo.note_bound (p : Duo g θ η c d) (bk : Rate B k) (bl : Rate B l)
    (hz : Ticket g k z P) (hu : Ticket g l u Q) (α) :
    sound (note r η c α) (z*u) ≲[B] θ * (r / √(k*l) * P*Q) ∧
    ((α.length = 0 → d = 0) → sound (note r η c α) (z*u) ≲[B] θ * (r^2 * P*Q)) := by
  obtain ⟨E,v,h⟩ := p.estimates
  exact ⟨cheaper (fun x => (h α x).1.mono bk.le) (v.weighted_zero p.good bk hz bl hu),
    fun t => cheaper (fun x => ((h α x).2 t).mono bk.le) (v.weighted_two p.good bk hz bl hu)⟩

/-! For the triple product we use L² on one ticket, a mixed-norm
argument on the other two. If a slot derivative is present, put that
ticket in L² for a negative half power of its frequency. If both
slots have order zero we rely on the discounted envelope instead. -/

omit [Zoom] [Depth] [Early] [WaveAPI] in
lemma cross (h1 : z ≲g[B,L2 ringVol] P) (h2 : u ≲g[B,L2 ringVol] Q)
    (h : ∀ x : Hy (V 4), f x * w x ≲[B] z x * u x) :
    sound f w ≲[B] P*Q :=
  sound_of ((lpair_mul h1 h2).ldom fun x => by
    simp only [Pi.mul_apply, Real.norm_eq_abs]
    ugrow [h x])

namespace Trio
variable [Slow] {wt' : Hy (ℝ → ℝ)} {α : List (Fin 4)}
    (p : Trio g wt' η c d e) (ha : Lens wt' α.length σ)
    (hz : Ticket g k z P) (hu : Ticket g l u Q) (hv : Ticket g m v R)
    (hk : Ev (k ≤ K)) (hl : Ev (l ≤ K)) (hm : Ev (m ≤ K))

include p ha hz

lemma ltwo (a : d = 0) (b : e = 0) :
    note σ η c α * z ≲g[poly,L2 ringVol] √r * P := by
  obtain ⟨E,v,h⟩ := p.estimates
  refine (L_ev.smul (Budget.Bound.refl √r)
    ((hz.ring_l2.mono subp_poly).trans (by ugrow [hz.one]))).lpair
    ((v.weighted_one p.good rate hz).trans (by tempoR [])) (fun x => ?_)
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
  ugrow [subp_poly,r_pos,(h σ α ha x).2 a b]

omit p ha hz [Slow] [WaveAPI] in
lemma slots (a : d ≤ 2) (k1 : Ev (1 ≤ k)) (hk : Ev (k ≤ K)) :
    (r*k)^d ≲ tau r K ^ 2 ∧
    (d ≠ 0 → (r*k)^d / √k * √(tau r K) ≲ √r * tau r K^2) := by
  unfold tau
  constructor
  · aprice [a,k1,hk,r_pos]
  · intro ne
    have cases : d = 1 ∨ d = 2 := by omega
    rcases cases with rfl | rfl <;> ugrow [k1,hk,r_pos]

include hu hv hk hl hm

lemma note_bound :
    (r*l)^d * (r*m)^e * sound (note σ η c α) (z*(u*v)) ≲[poly] √r * tau r K^4 * (P*Q*R) := by
  have coeff (x : Hy (V 4)) : note σ η c α x ≲[subp] 1 :=
    let ⟨_,_,h⟩ := p.estimates; (h σ α ha x).1
  obtain ⟨a₁,b₁⟩ := slots p.low.1 hu.one hl
  obtain ⟨a₂,b₂⟩ := slots p.low.2 hv.one hm
  by_cases d0 : d ≠ 0
  · have b := cross (f := note σ η c α) (w := z*(u*v))
      hu.ring_l2 (hz.partners p.good hv hk hm) (fun x => by
        simp only [Pi.mul_apply]; ugrow [coeff x])
    ugrow [subp_poly,b,b₁ d0,a₂]
  by_cases e0 : e ≠ 0
  · have b := cross (f := note σ η c α) (w := z*(u*v))
      hv.ring_l2 (hz.partners p.good hu hk hl) (fun x => by
        simp only [Pi.mul_apply]; ugrow [coeff x])
    ugrow [subp_poly,b,b₂ e0,a₁]
  have b := cross (f := note σ η c α) (w := z*(u*v))
    (p.ltwo ha hz (not_not.mp d0) (not_not.mp e0))
    ((hu.partners p.good hv hl hm).mono subp_poly)
    (fun x => by simp only [Pi.mul_apply]; ugrow [])
  simp only [not_not.mp d0,not_not.mp e0,pow_zero,one_mul]
  unfold tau at b ⊢
  ugrow [b,hz.one,hk,r_pos]

end Trio

/-! ## The resulting gain rules -/

omit [WaveAPI] [Depth] in
lemma Ticket.move (hz : Ticket g k z 1) (good : GoodTor g)
    (y : Hy (V 4)) (e : Ev (k ≤ K)) :
    Ticket g k (sh y z) (1+K*‖y‖) :=
  (hz.shift good y).trans (by ugrow [hz.one,e])

namespace Duo

variable (p : Duo g θ η c d) (bk : Rate B k) (bl : Rate B l)
  (hz : Ticket g k z 1) (hu : Ticket g l u 1)
include p bk bl hz hu

lemma base :
    pulse η c (z*u) ≲[B] θ * (r / √(k*l)) := by
  simpa only [sound_empty,mul_one] using (p.note_bound bk bl hz hu []).1

lemma gain {n : ℕ} (hit : n = 0 → d = 0) (sep : n ≠ 0 → Apart k l) :
    (r * max k l)^n * pulse η c (z*u) ≲[B] θ * r^2 := by
  have h := pulse_gain (B:=B) (σ:=r) (D:=1) (P:=θ*r^2) p.mask (p.cd n)
    (fun e => pair_edge hz hu (sep e)) 2 ?_
  · simpa using h
  intro α le y
  have a := hz.move p.good y (.of_forall (le_max_left k l))
  have b := hu.move p.good y (.of_forall (le_max_right k l))
  simp only [one_mul]
  exact ((p.note_bound bk bl a b α).2 (fun z => hit (le.symm.trans z))).trans (by ugrow [])

end Duo

lemma Trio.gain [Slow] {wt' : Hy (ℝ → ℝ)} {n : ℕ} (p : Trio g wt' η c d e)
    (hz : Ticket g k z 1) (hu : Ticket g l u 1) (hv : Ticket g m v 1)
    (lens : Lens wt' n σ) (sep : n ≠ 0 → ApartThree k l m) :
    (σ * max k (max l m))^n *
      ((r*l)^d * (r*m)^e * pulse η c (z*(u*v))) ≲[poly]
        √r * tau r (max k (max l m)) ^ 4 := by
  refine pulse_gain p.mask (p.cd n)
    (fun e => triple_edge hz hu hv (sep e)) 3 ?_
  intro α le y
  subst n
  have k' : Ev (k ≤ max k (max l m)) := .of_forall (le_max_left ..)
  have l' : Ev (l ≤ max k (max l m)) := .of_forall ((le_max_left ..).trans (le_max_right ..))
  have m' : Ev (m ≤ max k (max l m)) := .of_forall ((le_max_right ..).trans (le_max_right ..))
  exact (p.note_bound lens
    (hz.move p.good y k') (hu.move p.good y l') (hv.move p.good y m') k' l' m').trans
    (by ugrow [])

end

/-!
# Local gravity errors: pricing the selected frequencies

Finishes the estimates for `GravityAPI`. The Hessian slot estimates
`Duo` (shell) and `Trio` (trial) already include the derivative
gains obtained by translation in separated interactions; here we
turn these into weight gains and pay the tolls.

* `Duo`: two tickets and an envelope; arbitrary weight gain when
  separated. No polynomial loss if both tickets high.
* `Trio`: three tickets and the trial field in the coefficient.
  Derivative budgets governed by the trial weight; we use
  lenses (orders and derivative scales) to catch both branches.
-/

variable [Zoom] [Depth] {B : Budget} {k l m K P θ : Hy ℝ} {η : Fld}

attribute [local price_def] Apart ApartThree Leads LeadsTwo

/-! ## Shell interactions -/

lemma tau_one [Early] (hk : Ev (1 ≤ k)) : 1 ≲ tau r k := by
  unfold tau
  ugrow [r_pos,hk]

lemma tau_pay [Early] (hk : Ev (1 ≤ k)) (n : ℕ) : 1 ≲ tau r k ^ n := by
  simpa only [one_pow] using (tau_one hk).pow n

omit [Zoom] [Depth] in
lemma tau_split (r k : Hy ℝ) (n : ℕ) :
    tau r k ^ n ≲ 1 ∨ tau r k ^ n ≲ (r*k)^n := by
  rcases bound_total (r*k) 1 with h|h
  · left
    simpa only [one_pow] using (show tau r k ≲ 1 by unfold tau; ugrow [h]).pow n
  · right
    exact (show tau r k ≲ r*k by unfold tau; ugrow [h]).pow n

lemma tau_larger [Early] (hK : Ev (1 ≤ K)) (h : k ≲ K) :
    tau r k ≲ tau r K := by
  unfold tau
  ugrow [r_pos,hK,h]

namespace Duo

variable [Early] [WaveAPI] {g : Hy Coeff} {c z u : Hy Fld} {d : ℕ}
    (p : Duo g θ η c d) (bk : Rate B k) (bl : Rate B l)
    (hz : Ticket g k z 1) (hu : Ticket g l u 1)
include p bk bl hz hu

lemma separated (e : Apart k l) (n : ℕ) :
    (r*l)^d * pulse η c (z*u) ≲[B] r^2 * (θ / tau r (max k l)^n) := by
  have low := p.gain bk bl hz hu (n:=d) id (fun _ => e)
  have high := p.gain bk bl hz hu (n:=d+n) (by omega) (fun _ => e)
  simp only [pow_add] at high
  have le : Ev (l ≤ max k l) := .of_forall (le_max_right ..)
  have cost := (show r*l ≲ r * max k l by ugrow [le,hu.one]).pow d
  have pK := tau_pay (hu.one.mono fun h => h.trans (le_max_right k l)) n
  rcases tau_split r (max k l) n with h|h
  · ugrow [low,pK,cost,h]
  · ugrow [high,pK,cost,h]

lemma uniform :
    (r*l)^d * pulse η c (z*u) ≲[B] r^2 * (θ * tau r (max k l)) := by
  have hk := hz.one.mono fun x => x.trans (le_max_left k l)
  by_cases e : Apart k l
  · refine (p.separated bk bl hz hu e 0).trans ?_
    unfold tau
    ugrow [hk,r_pos]
  by_cases b : d = 0
  · subst d
    have g := p.gain bk bl hz hu (n:=0) id (by simp)
    unfold tau
    ugrow [g,hk,r_pos]
  have near : l ≐ k := by aprice [hz.one,hu.one,e]
  have low : Ev (l ≤ max k l) := .of_forall (le_max_right ..)
  have dlow := p.low
  rcases show d = 1 ∨ d = 2 from by omega with rfl | rfl <;>
    unfold tau <;> ugrow [p.base bk bl hz hu,hz.one,hu.one,r_pos,low,near]

lemma weight (n : ℕ) (A : Hy ℝ) :
    (Menu.weighted (tw r (n+2)) A).cost l * ((r*l)^d * pulse η c (z*u))
      ≲[B] r^2 * (θ*A / tw r n k) := by
  simp only [Menu.weighted, tw, show (n:ℝ)+2 = ((n+2:ℕ):ℝ) by push_cast; rfl,
    Real.rpow_natCast, pow_add]
  have hm := hz.one.mono fun x => x.trans (le_max_left k l)
  have target := tau_pay hz.one n
  have big := (tau_larger hm (k:=k) (by aprice [hz.one])).pow n
  by_cases e : Apart k l
  · ugrow [target,big,p.separated bk bl hz hu e n,tau_pay hu.one n,tau_one hu.one]
  · have h := tau_larger hu.one (k:=max k l) (by aprice [hz.one,hu.one,e])
    ugrow [target,big,p.uniform bk bl hz hu,h,h.pow n]

end Duo

lemma r_nz [Early] : Ev (r ≠ 0) := r_pos.mono (fun h => h.ne')

section

variable [Early] [Slow] [WaveAPI] {g G : Hy Tensor} (p : Backdrop g G θ)
include p

lemma shell_pair (hη : TestMask η) (j : Hy ℤ) {z u : Hy Tensor}
    (hz : Ticket (torMet (met g) j) k z 1) (hu : Ticket (torMet (met g) j) l u 1)
    (n : ℕ) (bk : Rate B k) (bl : Rate B l) :
    PairCost B k l (interaction G g j η z u)
      (θ * tau r (max k l)) (θ / tau r (max k l)^n) := by
  have route := shell_route p j
  have input := hu.input (B:=B) (p.ref.torMet_good j)
  suffices PairCost B k l (interaction (g+(G-g)) g j η z u)
      (θ * tau r (max k l)) (θ / tau r (max k l)^n) by simpa using this
  refine ⟨?_,fun e => ?_⟩
  all_goals
    refine interaction_bound r_nz hη j route hz hu (fun hv i =>
      toll_one hη hv.ring route input ?_)
    intro a b t ht l' y hl hy
    change @Eq (Hy ℝ) @l' @l at hl
    subst l'
    simp only [Menu.only, one_mul]
    have duo := duo_shell p hη j ht i a b
  · exact duo.uniform bk bl hv hy
  · exact duo.separated bk bl hv hy e n

lemma shell [CylAPI] : ShellKit g G θ where
  pair hη n j z u k l t s hz hu :=
    let h {B} := shell_pair (B:=B) p hη j ⟨_,AtomBd.ofAtom hz⟩ ⟨_,AtomBd.ofAtom hu⟩ n
    ⟨h rate rate, fun x y => h ⟨le_rfl,.inr x⟩ ⟨le_rfl,.inr y⟩⟩
  change n u fu A h := by
    have route := shell_route p
    have v := x_input p.ref (Moderate.tw (r_pos.mono fun h => h.le) _) subp_poly h fu
    suffices Fare poly (met g) (tw r n) r g (G-g) u (θ*A) by
      simpa [gap] using this.secant r_nz
    refine ⟨route,fun j => (v j).off,?_⟩
    intro j k z hz i
    refine toll_one .spot_in hz.ring (route j) (v j) ?_
    intro a b t ht l y _ hy
    exact (duo_shell p .spot_in j ht i a b).weight rate rate hz hy n A

end

/-! ## Lenses realizing weight growth

A useful algebra of weights (here just applied to two-scale weights).
Think of weights comparable to a finite max of normalized monomials;
we just require (`Captures`) a capturing monomial at any one frequency.
Such weights enable us, at the largest selected frequency, to choose
one scale and derivative order to pay for all the growth we need.
-/

variable [Early] {w v : Hy (ℝ → ℝ)}

structure Captures (v : Hy (ℝ → ℝ)) : Prop where
  unit {k : Hy ℝ} (hk : Ev (1 ≤ k)) : 1 ≲ v k
  at_freq {k : Hy ℝ} (hk : Ev (1 ≤ k)) :
    ∃ (n : ℕ) (σ : Hy ℝ), Ev (σ ∈ Icc 0 r) ∧
      v k ≲ (σ*k)^n ∧
      ∀ {l : Hy ℝ}, Ev (1 ≤ l) → (σ*l)^n ≲ v l

namespace Captures

omit [Early] in
lemma larger (h : Captures v) (hk : Ev (1 ≤ k)) (hl : Ev (1 ≤ l)) (le : k ≲ l) :
    v k ≲ v l := by
  obtain ⟨n,σ,_,left,right⟩ := h.at_freq hk
  exact left.trans (((show σ*k ≲ σ*l by ugrow [le]).pow n).trans (right hl))

omit [Zoom] [Depth] [Early] in
lemma combine (n m : ℕ) {a b c : ℝ} (ha : a ∈ Icc 0 c) (hb : b ∈ Icc 0 c) :
    ∃ σ ∈ Icc 0 c, ∀ k : ℝ, (σ*k)^(n+m) = (a*k)^n * (b*k)^m := by
  by_cases z : n+m = 0
  · exact ⟨_,ha,fun _ => by simp [(by omega : n = 0), (by omega : m = 0)]⟩
  have nn := mul_nonneg (pow_nonneg ha.1 n) (pow_nonneg hb.1 m)
  have eq := Real.rpow_inv_natCast_pow nn z
  have pc := ha.1.trans ha.2
  refine ⟨_,⟨Real.rpow_nonneg nn _,le_of_pow_le_pow_left₀ z pc (eq.le.trans ?_)⟩,?_⟩
  · rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ ha.1 ha.2 _) (pow_le_pow_left₀ hb.1 hb.2 _)
      (pow_nonneg hb.1 _) (pow_nonneg pc _)
  · intro k
    rw [mul_pow,eq,pow_add,mul_pow,mul_pow]
    exact mul_mul_mul_comm ..

omit [Early] in
lemma mul (h : Captures w) (g : Captures v) :
    Captures (fun k => w k * v k) where
  unit hk := by ugrow [h.unit hk,g.unit hk]
  at_freq {k} hk := by
    obtain ⟨n,a,ha,L,R⟩ := h.at_freq hk
    obtain ⟨m,b,hb,L',R'⟩ := g.at_freq hk
    obtain ⟨σ,hs⟩ := ev_exists.mp (filter_all _ => combine n m ¡ha ¡hb)
    refine ⟨n+m,σ,hs.left,?_,?_⟩
    · ugrow [L,L',hs.mono (fun h => h.2 k)]
    · intro l hl
      ugrow [R hl,R' hl,hs.mono (fun h => h.2 l)]

lemma one : Captures (fun _ => 1) where
  unit _ := by ugrow []
  at_freq _ := ⟨0,r, r_pos.mono (fun h => ⟨h.le,le_rfl⟩), by ugrow [], fun _ => by ugrow []⟩

lemma pow (h : Captures v) (n : ℕ) : Captures (fun k => v k ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using one
  | succ n ih => simpa only [pow_succ] using ih.mul h

omit [Early] in
lemma simple {σ : Hy ℝ} (h : Ev (σ ∈ Icc 0 r)) : Captures (tau σ) := by
  have p := h.mono (fun h => h.1)
  unfold tau
  refine ⟨fun hk => by ugrow [p,hk],fun {k} _ => ?_⟩
  rcases bound_total 1 (σ*k) with b|b
  · exact ⟨1,_,h, by ugrow [b], fun hl => by ugrow [p,hl]⟩
  · exact ⟨0,_,h, by ugrow [b], fun hl => by ugrow [p,hl]⟩

lemma base : Captures (tau r) := simple (r_pos.mono fun h => ⟨h.le,le_rfl⟩)

end Captures

/-- A pair of weights `w` (trial) and `v` (target). -/
structure Spread (w v : Hy (ℝ → ℝ)) : Prop where
  moderate : Moderate w
  captures : Captures v
  slack {k : Hy ℝ} (hk : Ev (1 ≤ k)) : v k * tau r k ^ 8 ≲ w k

namespace Spread

lemma of_wt {N : Hy ℝ} (hN : Ev (1 ≤ N))
    {J i j : ℝ} (m D L : ℕ)
    (hi : J+i = ↑(L+8+D : ℕ)) (hj : J+j = ↑L) :
    Spread (wt r N J m i) (wt r N J m j) := by
  refine ⟨Moderate.wt (r_pos.mono fun h => h.le)
    (hN.mono fun h => zero_le_one.trans h) _ _ _, ?_, ?_⟩
  · have c : Ev (r/N ∈ Icc 0 r) :=
      filter_all _ => ⟨div_nonneg (¡r_pos).le (zero_le_one.trans ¡hN),
        div_le_self (¡r_pos).le ¡hN⟩
    unfold wt tw
    simp only [hj,Real.rpow_natCast]
    exact (Captures.base.pow L).mul ((Captures.simple c).pow m)
  · intro k hk
    simp only [wt,tw,hi,hj,Real.rpow_natCast,pow_add]
    ugrow [tau_pay hk D]

variable (s : Spread w v)
include s

lemma grade : Grade w := by
  refine ⟨s.moderate,⟨.refl _,?_⟩⟩
  intro k hk m le
  have z := Nat.eq_zero_of_le_zero le
  subst m
  ugrow [tau_one hk,s.slack hk,s.captures.unit hk]

omit s [Zoom] [Depth] [Early] in
lemma all_powers {x y : Hy ℝ} (unit : 1 ≲ y) {n m : ℕ} (h : x^n ≲ y) (le : m ≤ n) :
    x^m ≲ y := by
  rcases bound_total x 1 with b|b
  · simpa only [one_pow] using (b.pow m).trans (by simpa only [one_pow] using unit)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  simp only [pow_add] at h
  have w := b.pow d
  simp only [one_pow] at w
  ugrow [h,w]

lemma sharp (hk : Ev (1 ≤ k)) :
    ∃ (n : ℕ) (σ : Hy ℝ), Lens w n σ ∧ v k * tau r k^4 ≲ (σ*k)^n := by
  have c := s.captures.mul (Captures.base.pow 4)
  obtain ⟨n,σ,h,L,R⟩ := c.at_freq hk
  refine ⟨n,σ,⟨?_,?_⟩,L⟩
  · ugrow [h.mono (fun h => h.1),h.mono (fun h => h.2)]
  intro l hl m le
  ugrow [all_powers (c.unit hl) (R hl) le,s.slack hl]

end Spread

/-! ## Trial interactions -/

/-- Ticket prices already earned; the arithmetic left is to
distribute the weights at `k` (output), `l` (step in base point),
`m` (input). -/
structure Tune (w v : Hy (ℝ → ℝ)) (k l m P : Hy ℝ) : Prop extends Spread w v where
  left : Ev (1 ≤ k)
  mid : Ev (1 ≤ l)
  right : Ev (1 ≤ m)
  uniform : P ≲[poly] √r * tau r (max k (max l m))^4
  separated : ApartThree k l m → P ≲[poly] √r / v (max k (max l m))

lemma Trio.tune [WaveAPI] [Slow] {g : Hy Coeff} {d e : ℕ} {c z x y : Hy Fld}
    (p : Trio g w η c d e) (s : Spread w v)
    (hz : Ticket g k z 1) (hx : Ticket g l x 1) (hy : Ticket g m y 1) :
    Tune w v k l m ((r*l)^d * (r*m)^e * pulse η c (z*(x*y))) := by
  refine ⟨s,hz.one,hx.one,hy.one,?_,fun apart => ?_⟩
  · simpa only [pow_zero,one_mul] using p.gain hz hx hy s.grade.start (by simp)
  · have h := hz.one.mono fun x => x.trans (le_max_left k (max l m))
    obtain ⟨n,σ,lens,gain⟩ := s.sharp h
    ugrow [p.gain hz hx hy lens (fun _ => apart),gain,s.captures.unit h,tau_one h]

namespace Tune

variable (h : Tune w v k l m P) {j : Hy ℝ}
include h

omit [Early] in
lemma top : Ev (1 ≤ max k (max l m)) :=
  h.left.mono fun x => x.trans (le_max_left ..)

lemma cheap (hj : Ev (1 ≤ j)) : tau r j / w j ≲ 1 := by
  ugrow [h.slack hj,h.captures.unit hj,tau_one hj]

lemma high (hj : Ev (1 ≤ j)) (le : max k (max l m) ≲ j) :
    (tau r j / w j)*P ≲[poly] √r / v (max k (max l m)) := by
  ugrow [h.uniform,h.slack hj,h.captures.larger h.top hj le,h.captures.unit h.top,
    tau_one hj,tau_larger hj le]

omit h [Zoom] [Depth] [Early] in
lemma trichotomy (hk : Ev (1 ≤ k)) (hl : Ev (1 ≤ l)) (hm : Ev (1 ≤ m)) :
    ApartThree k l m ∨ max k (max l m) ≲ l ∨ (max k (max l m) ≲ m ∧ ¬ Apart k m) := by
  aprice [hk,hl,hm]

/-- Either `l` pays, or `m` is high and `k,m` are resonant in
the sense of not separated. -/
lemma either :
    (tau r l / w l)*P ≲[poly] √r / v (max k (max l m)) ∨
      (max k (max l m) ≲ m ∧ ¬ Apart k m) := by
  rcases trichotomy h.left h.mid h.right with e|e|e
  · left; ugrow [h.separated e,h.cheap h.mid]
  · exact .inl (h.high h.mid e)
  · exact .inr e

lemma both (A D : Hy ℝ) :
    (Menu.weighted w A).cost l * (Menu.weighted w D).cost m * P
      ≲[poly] r^2 * ((r ^ (-1.5 : ℝ) * A * D) / v k) := by
  have drop := h.captures.larger h.left h.top (by aprice [h.left])
  simp only [Menu.weighted]
  rcases h.either with e|e
  · ugrow [e,h.cheap h.right,drop,h.captures.unit h.left,r_pos]
  · ugrow [h.high h.right e.1,h.cheap h.mid,drop,h.captures.unit h.left,r_pos]

lemma pair :
    PairCost poly k m
      ((Menu.weighted w (r ^ (1.79 : ℝ))).cost l * P)
      (r^2 * (r ^ (0.29 : ℝ) * tau r (max k m)^5))
      (r^2 * (r ^ (0.29 : ℝ) / v (max k m))) := by
  have km := h.right.mono fun x => x.trans (le_max_right k m)
  have τ := tau_one km
  simp only [Menu.weighted]
  rcases h.either with e|e
  · constructor
    · ugrow [e,h.captures.unit h.top,r_pos,τ]
    · intro _
      have drop := h.captures.larger km h.top (by aprice [km])
      ugrow [e,h.captures.unit km,drop,r_pos]
  · have le := e.1.trans (show m ≲ max k m by aprice [h.right])
    exact ⟨by ugrow [h.uniform,tau_larger km le,h.cheap h.mid,r_pos,τ],
      fun a => (e.2 a).elim⟩

end Tune

/-! ## Trial estimates -/

variable [Slow] [Deep] [CylAPI] [WaveAPI] {g G : Hy Tensor} (p : Backdrop g G θ)
include p

lemma trial_fare (s : Spread w v)
    {x y : Hy Tensor} (hx : Guest g w x) (hy : Guest g w y)
    {A : Hy ℝ} (d : x-y ≲g[poly, X (met g) w] A)
    {u : Hy Tensor} (f : Fine u) {D : Hy ℝ} (b : u ≲g[poly, X (met g) w] D) :
    Fare poly (met g) v r (G+y) (x-y) u (r ^ (-1.5 : ℝ) * A * D) := by
  have route := guest_route p s.grade hx hy
  have i := x_input p.ref s.moderate subp_poly d (fine_sub hx.fine hy.fine)
  have q := x_input p.ref s.moderate subp_poly b f
  refine ⟨route, fun j => (q j).off, ?_⟩
  intro j k z hz h
  refine toll_two .spot_in hz.ring (route j) (q j) (i j) ?_
  intro a c t ht l m X Y _ hX _ hY
  have e := trio_guest p s.grade hx hy .spot_in j ht h a c
  exact (e.tune s hz hX hY).both A D

lemma trial_pair (s : Spread w v)
    {x : Hy Tensor} (hx : Guest g w x) (hη : TestMask η) (j : Hy ℤ)
    {z u : Hy Tensor} (hz : Ticket (torMet (met g) j) k z 1)
    (hu : Ticket (torMet (met g) j) m u 1) :
    PairCost subp k m (interaction (G+x) G j η z u)
      (r ^ (0.25 : ℝ) * tau r (max k m)^5)
      (r ^ (0.25 : ℝ) / v (max k m)) := by
  suffices PairCost poly k m (interaction (G+x) G j η z u)
      (r ^ (0.29 : ℝ) * tau r (max k m)^5)
      (r ^ (0.29 : ℝ) / v (max k m)) from
    ⟨by tempo [this.any], fun e => by tempo [this.sep e]⟩
  have route := guest_route p s.grade hx Guest.zero j
  simp only [add_zero,sub_zero] at route
  have i := x_input p.ref s.moderate subp_poly hx.cost hx.fine j
  have q := hu.input (B:=poly) (p.ref.torMet_good j)
  refine ⟨?_,fun e => ?_⟩
  all_goals
    refine interaction_bound r_nz hη j route hz hu (fun hv h =>
      toll_two hη hv.ring route q i ?_)
    intro a b t ht l m' X Y _ hX hm hY
    change @Eq (Hy ℝ) @m' @m at hm
    subst m'
    simp only [Menu.only,mul_one]
    have trio := trio_guest p s.grade hx Guest.zero hη j ht h a b
    simp only [add_zero,sub_zero] at trio
    have cost := (trio.tune s hv hX hY).pair
  · exact cost.any
  · exact cost.sep e

lemma trial {N : Hy ℝ} (hN : Ev (1 ≤ N)) {J : ℕ} (hJ : 30 ≤ J) (m : ℕ) :
    TrialKit g G N J m := by
  have pick : Spread (wt r N J m 0) (wt r N J m (-10)) := by
    obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le (show 10 ≤ J by omega)
    exact Spread.of_wt hN m 2 L (by push_cast; ring) (by push_cast; ring)
  constructor
  · intro u v fu fv hu hv A hd x fx D hx
    simpa [gap,add_assoc] using
      (trial_fare p pick ⟨fu,hu⟩ ⟨fv,hv⟩ hd fx hx).secant r_nz
  · intro u v fu fv hu hv A hd
    simpa [remainder,add_assoc,sq,mul_assoc] using
      (trial_fare p pick ⟨fu,hu⟩ ⟨fv,hv⟩ hd (fine_sub fu fv) hd).quadratic r_nz
  · intro v fv hv η hη j z u k l t s hz hu
    have pick : Spread (wt r N J m 200) (wt r N J m 100) :=
      Spread.of_wt hN m 92 (J+100) (by push_cast; ring) (by push_cast; ring)
    exact trial_pair p pick ⟨fv,hv⟩ hη j ⟨_, AtomBd.ofAtom hz⟩ ⟨_, AtomBd.ofAtom hu⟩

end TensorError

theorem providesGravity [CylAPI] [WaveAPI] : GravityAPI where
  shell h := TensorError.shell h
  trial := TensorError.trial

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Spaces.providesGravity

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces
