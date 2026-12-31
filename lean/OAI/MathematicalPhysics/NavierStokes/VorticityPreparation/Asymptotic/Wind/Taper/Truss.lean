module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.CircularChartInSharpNorm
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.FoldEstimatesAndAlignment
public import OAI.Analysis.AsymptoticField.MatrixJet
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus
public import OAI.Analysis.AsymptoticField.Thicken
import OAI.Analysis.AsymptoticField.DirectionalDerivative
import OAI.Analysis.AsymptoticField.ElemJet
import OAI.Analysis.AsymptoticField.OpenImage


open OAI.Analysis.AsymptoticField PlanarIsometry
open SmoothRepresentative
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.Asymptotic.Wind.Taper

open Set Filter Function
open scoped FastCol Topology

attribute [local instance] ModelVectorSpace.ultraDist

variable [Scale]

/-! ## Winding interfaces -/

abbrev directions {X : Type*} [Norm X] (r : ℝ) : Set X := {v | ‖v‖ ≤ r}

abbrev disk : Set 𝓡 := {t | ‖t‖ < 1}

/-- A chart (straight, or circular) with smooth gate, or warmth. -/
structure Gate where
  curved : Prop
  warmth : AsymptoticVector3 → 𝓡
  reg : Regular warmth
  jet (p) : JetBound (directions 1) warmth p 1
  repeats : curved → Repeats warmth
  rim (p) : 0 < warmth p → curved → p ∈ Wind.rim
  ball (p) : 0 < warmth p → ¬curved → ‖p‖ ≤ 1

namespace Gate

/-- Residually open scope. -/
def scope (A : Gate) := thicken 1 {p | 1 / 10 < A.warmth p}

/-- Inner region where winding promises need to be kept. -/
def core (A : Gate) : Set AsymptoticVector3 := {p | 0.5 ≤ A.warmth p}

end Gate

section

variable (F : AsymptoticVector3 → AsymptoticVector3)

def lon (p) := F p 2

/-- Axial expansion. -/
def stretch := dirDerivWithin univ (asymptoticUnitVec 2) (lon F)
/-- Horizontal expansion (first coordinate; in a truss this tells
the whole story of the horizontal-to-horizontal differential). -/
def width (p) := dirDerivWithin univ (asymptoticUnitVec 0) F p 0

/-- Inverse square root of stretch. -/
def weight (p) := (Real.sqrt ‖stretch F p‖)⁻¹

/-- Covariance of a lifted expression. -/
def Deck : Prop :=
  ∀ n ∈ cInt, ∃ m ∈ cInt, ∀ p, F (shift n p) = shift m (F p)

/-- Input longitude shift realizing a given longitude shift on output. -/
def wiggle := adjust (asymptoticUnitVec 2) (lon F)

end

/-- The longitudinal expansion profile. -/
structure Rail (A : Gate) (F : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : Regular F
  deck : A.curved → Deck F
  positive : ∀ p ∈ A.scope, 0 < stretch F p
  fast : ∀ p ∈ A.scope, 1 ≤ ‖stretch F p‖
  axial : ∀ p ∈ A.scope, ∀ v, dirDerivWithin univ v F p 2 = stretch F p * v 2
  jet : ∀ p ∈ A.scope, CJetOffset (directions ‖stretch F p‖⁻¹) F p 1
  stretch_jet : ∀ p ∈ A.scope, JetBound (directions 1) (stretch F) p ‖stretch F p‖

/-- Rail with a positive horizontal homothety and constant sharp-unit Jacobian.
Both stretch and width then have relative jet bounds at sharp unit scale,
even though a unit positive-order jet for F itself may require scale as
small as the inverse stretch. -/
structure Truss (A : Gate) (F : AsymptoticVector3 → AsymptoticVector3) : Prop extends Rail A F where
  transverse : ∀ p ∈ A.scope, ∀ v : AsymptoticVector3,
    v 2 = 0 → dirDerivWithin univ v F p = width F p • v
  volume : ∃ b, ‖b‖ = 1 ∧ ∀ p ∈ A.scope,
    0 < width F p ∧ width F p ^ 2 * stretch F p = b

/-- No collisions in the output chart. -/
structure Seated (A : Gate) (F : AsymptoticVector3 → AsymptoticVector3) : Prop where
  rim : MapsTo F A.scope Wind.rim
  reflects : ∀ p ∈ A.scope, ∀ q ∈ A.scope, Same (F p) (F q) →
    p = q ∨ A.curved ∧ Same p q

/-- Ability to push a stride along F. Here L is the part of expansion
uniformly enjoyed by all points. We allow accelerated shifts on input
and output. -/
def CanPush (A : Gate) (F : AsymptoticVector3 → AsymptoticVector3) (L : ℝ) : Prop :=
  ∀ (B C : 𝓡), 1 ≤ ‖C‖ → ‖B‖ ≤ L * ‖C‖ →
  ∀ T : Leaf, (A.curved → T.Periodic) →
    ∃ S : Leaf, S.Periodic ∧ ∀ p ∈ A.core, ∀ d, ‖C * d‖ < 1 →
      S.stride C d (F p) = F (T.stride B (wiggle F p d) p)

/-! ## Extension -/

section

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]

theorem open_norm (r : ℝ) : OpenRep {x : X | ‖x‖ < r} := by
  simpa [Metric.ball] using (OpenRep.ball (0 : X) r)

theorem open_thicken {U : Set X} (h : OpenRep U) (r : ℝ) :
    OpenRep (thicken r U) :=
  OpenRep.exists_proj <| (h.preimage NearlyInternalOn.id.snd).inter <|
    (open_norm r).preimage (NearlyInternalOn.id.fst.sub NearlyInternalOn.id.snd)

end

theorem open_disk : OpenRep disk := open_norm 1

namespace Gate

variable (A : Gate) {p q : AsymptoticVector3}

theorem openRep : OpenRep A.scope :=
  open_thicken ((OpenRep.Ioi _).preimage A.reg.ni) _

theorem isOpen : IsOpen A.scope := A.openRep.isOpen

theorem of_warm (hp : 1 / 10 < A.warmth p) : p ∈ A.scope := subset_thicken one_pos hp

theorem mem (hp : p ∈ A.core) : p ∈ A.scope :=
  A.of_warm (lt_of_lt_of_le (by norm_num) hp)

theorem near (hp : p ∈ A.scope) (hq : ‖q - p‖ < 1) : q ∈ A.scope :=
  mem_thicken_of_close hp hq

theorem pos (hp : p ∈ A.scope) : 0 < A.warmth p := by
  obtain ⟨q, hq, d⟩ := hp
  change 1 / 10 < A.warmth q at hq
  have h : ‖A.warmth q - A.warmth p‖ ≤ ‖q - p‖ * 1 :=
    A.reg.lip_unit isOpen_univ (fun _ _ => trivial) (fun z _ => A.jet z)
  rw [mul_one, norm_sub_rev q] at h
  exact (sub_lt_self_iff _).mp <| (col_lt (by positivity : 0 ≤ (1 : 𝓡) / 10)
    (h.trans_lt (d.trans_eq (by simp)))).trans hq

theorem on_rim (hp : p ∈ A.scope) (hc : A.curved) : p ∈ Wind.rim :=
  A.rim _ (A.pos hp) hc

private theorem principal (hp : p ∈ A.scope) (hc : A.curved) :
    ∃ n ∈ cInt, ‖shift n p‖ ≤ 1 := by
  refine ⟨_, cInt.neg_mem (cfloor_mem (p 2)), ?_⟩
  obtain ⟨l, r⟩ := sub_cfloor_mem (p 2)
  rw [norm_asymptoticVector3, hor_shift, shift_z, ← sub_eq_add_neg]
  exact max_le (hor_bound_of_rim (A.on_rim hp hc)) ((norm_mono l r.le).trans norm_one.le)

/-- Function to pin a field to zero on the outskirts of the scope. -/
def cut (p) := cstep (4 * A.warmth p - 1)

theorem cut_one (hp : p ∈ A.core) : A.cut p = 1 :=
  cstep_one_of_one_le (by change 0.5 ≤ _ at hp; linarith)

theorem cut_zero (hp : A.warmth p ≤ 0.25) : A.cut p = 0 :=
  cstep_zero_of_nonpos (by linarith)

theorem cut_regular : Regular A.cut :=
  (((RegularOn.const _).mul A.reg).sub (.const _)).cstep

theorem cut_jet (p) : JetBound (directions 1) A.cut p 1 :=
  (cjet_cstep _).comp (((JetBound.const_of (norm_ofNat_col 4).le).mul_one_left
    (A.jet p)).sub_same (.const_of norm_one.le)).map

theorem cut_lip (p q) : ‖A.cut p - A.cut q‖ ≤ ‖p - q‖ := by
  simpa using A.cut_regular.lip_unit isOpen_univ (y := p) (x := q) (fun _ _ => trivial)
    (fun _ _ => A.cut_jet _)

end Gate

open Classical in
/-- Extend a horizontal-valued function along a placement g. -/
def spread (A : Gate) (g : AsymptoticVector3 → AsymptoticVector3)
    (f : AsymptoticVector3 → AsymptoticVector2) (y : AsymptoticVector3) : AsymptoticVector2 :=
  if y ∈ g '' A.scope then
    let p := invFunOn g A.scope y
    A.cut p • f p
  else 0

/-- Placement into physical space, one-to-one modulo periodicity. -/
structure Lens (A : Gate) (g : AsymptoticVector3 → AsymptoticVector3) : Prop where
  repeats : A.curved → Repeats g
  reflects : ∀ p ∈ A.scope, ∀ q ∈ A.scope, g p = g q → p = q ∨ A.curved ∧ Same p q
  jac : ∀ p ∈ A.scope, Bijective (fderiv 𝓡 g p)

/-- A field compatible with the periodic identifications. -/
def Echo (A : Gate) (f : AsymptoticVector3 → AsymptoticVector2) :=
  A.curved → ∀ n ∈ cInt, ∀ p ∈ A.scope, f (shift n p) = f p

/-- (Under the Lens hypotheses and regularity.) Open zero region in output space. -/
def Off (A : Gate) (g : AsymptoticVector3 → AsymptoticVector3) (y : AsymptoticVector3) :=
  ∀ p ∈ A.scope, g p = y → A.warmth p < 0.25

variable {A : Gate}
section slice

variable {g : AsymptoticVector3 → AsymptoticVector3}
  {f : AsymptoticVector3 → AsymptoticVector2} {y p : AsymptoticVector3}

theorem Off.mk (h : y ∉ g '' A.scope) : Off A g y :=
  fun p hp e => (h ⟨p, hp, e⟩).elim

theorem spread_zero (h : Off A g y) (f) : spread A g f y = 0 := by
  unfold spread
  split
  · rename_i hy
    simp [A.cut_zero (h _ (invFunOn_pos hy).1 (invFunOn_pos hy).2).le]
  rfl

theorem Lens.eq (l : Lens A g) (e : Echo A f) (hp : p ∈ A.scope) :
    spread A g f (g p) = A.cut p • f p := by
  have hy : g p ∈ g '' A.scope := ⟨p, hp, rfl⟩
  obtain ⟨hq, k⟩ := invFunOn_pos hy
  rw [spread, ite_eq_left hy]
  dsimp only
  rcases l.reflects _ hp _ hq k.symm with E | ⟨hc, n, hn, E⟩
  · rw [← E]
  rw [← E, e hc n hn p hp]
  simp [Gate.cut, A.repeats hc n hn]

-- Test via a bounded search: restrict the potential preimages to
-- a 'compact' superset of the unit ball, with open test.
private theorem off_iff (l : Lens A g) {K : Set AsymptoticVector3} (k : directions 1 ⊆ K) :
    Off A g y ↔ ∀ p ∈ K, A.warmth p < 0.25 ∨ (p ∈ A.scope ∧ g p - y ≠ 0) := by
  constructor
  · intro h p _
    rcases lt_or_ge (A.warmth p) 0.25 with w | w
    · exact .inl w
    have hp := A.of_warm ((by norm_num : (1 / 10 : 𝓡) < 0.25).trans_le w)
    exact .inr ⟨hp, fun e => w.not_gt (h p hp (sub_eq_zero.mp e))⟩
  intro h p hp e
  by_cases hc : A.curved
  · obtain ⟨n, hn, hk⟩ := A.principal hp hc
    simpa [l.repeats hc n hn, A.repeats hc n hn, e] using h _ (k hk)
  simpa [e] using h _ (k (A.ball p (A.pos hp) hc))

end slice

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
  {g : X × AsymptoticVector3 → AsymptoticVector3}
    {f : X × AsymptoticVector3 → AsymptoticVector2} {U : Set X}

private theorem open_off (o : OpenRep U) (hg : RegularOn g (U ×ˢ A.scope))
    (l : ∀ x ∈ U, Lens A (fun p => g (x, p))) :
    OpenRep {z : X × AsymptoticVector3 | z.1 ∈ U ∧ Off A (fun p => g (z.1, p)) z.2} := by
  obtain ⟨K, hk, k⟩ := exists_kSet_superset
    (B := Metric.closedBall (0 : AsymptoticVector3) 1) Metric.isBounded_closedBall
  have k' : directions 1 ⊆ K := fun _ hp => k (mem_closedBall_zero_iff.mpr hp)
  let S : Set (X × AsymptoticVector3) := {z | ∀ p ∈ K, A.warmth p < 0.25 ∨
    ((z.1, p) ∈ U ×ˢ A.scope ∧ g (z.1, p) - z.2 ≠ 0)}
  have hs : OpenRep S :=
    OpenRep.forall_compact hk <|
    ((OpenRep.Iio _).preimage (A.reg.ni.comp NearlyInternalOn.id.snd (fun _ _ => trivial))).union
      (((o.prod A.openRep).preimage
        (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd)).inter_preimage
        ((hg.ni.comp (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd)
          (fun _ => id)).sub NearlyInternalOn.id.fst.snd)
        (.compl_singleton 0))
  rw [show Set.ofPred _ = (Prod.fst ⁻¹' U) ∩ S by
    ext z
    apply and_congr_right
    intro h
    change Off _ _ _ ↔ ∀ p ∈ K, _
    rw [off_iff (l _ h) k']
    simp [h]]
  exact (o.preimage NearlyInternalOn.id.fst).inter hs

theorem Lens.off_near {h : AsymptoticVector3 → AsymptoticVector3} (l : Lens A h)
    (hr : RegularOn h A.scope) : IsOpen {y | Off A h y} := by
  have o := open_off (X := AsymptoticVector3) (g := fun z => h z.2) OpenRep.univ
    (hr.comp RegularOn.id.snd (fun _ hz => hz.2)) (fun _ _ => l)
  simpa [preimage] using (o.preimage (NearlyInternalOn.id.prod NearlyInternalOn.id)).isOpen

/-- Spreading a family remains regular: we glue a descended field
on the image with zero on the off region, both open-representable. -/
theorem reg_spread (o : OpenRep U)
    (hg : RegularOn g (U ×ˢ A.scope)) (hf : RegularOn f (U ×ˢ A.scope))
    (l : ∀ x ∈ U, Lens A (fun p => g (x, p)))
    (e : ∀ x ∈ U, Echo A (fun p => f (x, p))) :
    RegularOn (fun z => spread A (fun p => g (z.1, p)) (fun p => f (z.1, p)) z.2)
      (U ×ˢ univ) := by
  let h z := (z.1, g z)
  have oh := o.prod A.openRep
  have hh : RegularOn h (U ×ˢ A.scope) := RegularOn.id.fst.prod hg
  have d z (hz : z ∈ U ×ˢ A.scope) :=
    bijective_fderiv_fiber (p := curry g) (hg.regAt (oh.isOpen.mem_nhds hz)).diff
      ((l _ hz.1).jac _ hz.2)
  refine (RegularOn.union ?_ ?_ (OpenRep.image_of_reg oh hh d) (open_off o hg l)).mono ?_
  · refine hh.descend ?_ oh d
    exact ((A.cut_regular.comp RegularOn.id.snd (fun _ _ => trivial)).smul hf).congr
      (fun _ hz => (l _ hz.1).eq (e _ hz.1) hz.2)
  · exact (RegularOn.const 0).congr fun _ hz => spread_zero hz.2 _
  rintro ⟨x, y⟩ ⟨hx, -⟩
  by_cases hy : y ∈ (fun p => g (x, p)) '' A.scope
  · obtain ⟨p, hp, rfl⟩ := hy
    exact .inl ⟨(x, p), ⟨hx, hp⟩, rfl⟩
  · exact .inr ⟨hx, Off.mk hy⟩
end

/-! ## Geometry -/

section
variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
  {f : X → Y} {x y : X} {w : Y}

theorem along_le (hf : Regular f)
    {a : ℝ} (h : ∀ t ∈ Icc (0 : 𝓡) 1, ‖dirDerivWithin univ (y - x) f (x + t • (y - x))‖ ≤ a) :
    ‖f y - f x‖ ≤ a := by
  simpa using hf.ni.segment_le hf.diff (fun _ _ => trivial) h

theorem along (hf : Regular f)
    (h : ∀ t ∈ Icc (0 : 𝓡) 1, dirDerivWithin univ (y - x) f (x + t • (y - x)) = w) :
    f y - f x = w := by
  simpa [sub_eq_zero] using hf.approx_sub (x := x) (y := y) isOpen_univ (fun _ _ => trivial)
    (w := w) (A := 0) (fun t ht => by simp [h t ht])

end

variable {A : Gate} {F : AsymptoticVector3 → AsymptoticVector3} {p q : AsymptoticVector3} {t : 𝓡}

theorem shift_near (h : ‖t‖ < 1) (p : AsymptoticVector3) : ‖shift t p - p‖ < 1 := by simpa [shift]

theorem Deck.wiggle_shift (h : Deck F) {n} (hn : n ∈ cInt) (p t) :
    wiggle F (shift n p) t = wiggle F p t := by
  obtain ⟨m, -, e⟩ := h n hn
  unfold wiggle adjust lon
  congr 1
  apply funext
  intro d
  rw [← shift_asymptoticUnitVec, ← shift_asymptoticUnitVec,
    shift_commute d n p, e, e, shift_z, shift_z, add_sub_add_right_eq_sub]

theorem Deck.eq_ring (h : Deck F) : Repeats (ring ∘ F) := by
  intro n hn p
  obtain ⟨m, hm, e⟩ := h n hn
  simp only [Function.comp_apply, e, ring_repeats m hm]

theorem Deck.hor (h : Deck F) {n} (hn : n ∈ cInt) (p) :
    hor (F (shift n p)) = hor (F p) := by
  obtain ⟨m, -, e⟩ := h n hn
  rw [e, hor_shift]

theorem dirDerivWithin_lon (h : Regular F) (p v) :
    dirDerivWithin univ v (lon F) p = dirDerivWithin univ v F p 2 :=
  (((h.regAt univ_mem).cdat _).apply 2).eqn

theorem stretch_of_axial (h : Regular F) {a}
    (e : ∀ v : AsymptoticVector3, dirDerivWithin univ v F p 2 = a * v 2) :
    stretch F p = a := by
  rw [stretch, dirDerivWithin_lon h, e]
  exact mul_one _

theorem width_of_transverse {a : 𝓡}
    (h : ∀ v : AsymptoticVector3, v 2 = 0 → dirDerivWithin univ v F p = a • v) :
    width F p = a := by
  rw [width, h _ (by simp [asymptoticUnitVec])]
  simp [asymptoticUnitVec]

namespace Rail
variable (r : Rail A F)
include r

theorem regular_lon : Regular (lon F) := r.reg.apply 2

theorem regular_width : Regular (width F) :=
  (r.reg.cds_univ isOpen_univ [asymptoticUnitVec 0]).apply 0

theorem stretch_pos (hp : p ∈ A.scope) : 0 < ‖stretch F p‖ :=
  one_pos.trans_le (r.fast p hp)

theorem weight_pos (hp : p ∈ A.scope) : 0 < weight F p :=
  inv_pos.mpr (Real.sqrt_pos.mpr (r.stretch_pos hp))

theorem weight_le (hp : p ∈ A.scope) : weight F p ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (r.fast p hp))

theorem align : Align A.scope (asymptoticUnitVec 2) (lon F) where
  close _ hp _ := A.near hp
  unit := by simp [norm_asymptoticUnitVec]
  reg := r.regular_lon.mono (subset_univ _)
  fast := r.fast
  jet := r.stretch_jet

theorem stable (hp : p ∈ A.scope) (hq : ‖q - p‖ < 1) :
    ‖stretch F q‖ = ‖stretch F p‖ :=
  r.align.stable hp hq

theorem wstable (hp : p ∈ A.scope) (hq : ‖q - p‖ < 1) :
    weight F q = weight F p := by simp [weight, r.stable hp hq]

theorem dirDerivWithin_le (hp : p ∈ A.scope) (v) :
    ‖dirDerivWithin univ v F p‖ ≤ ‖v‖ * ‖stretch F p‖ := by
  simpa using ((r.jet p hp).dirDerivWithin_ball (inv_pos.mpr (r.stretch_pos hp)) v).norm

theorem lip (hp : p ∈ A.scope) (hq : ‖q - p‖ < 1) :
    ‖F q - F p‖ ≤ ‖q - p‖ * ‖stretch F p‖ :=
  along_le r.reg fun s hs => by
    rw [← r.stable hp (residual_segment hq hs)]
    exact r.dirDerivWithin_le (A.near hp (residual_segment hq hs)) _

theorem reg_wiggle :
    RegularOn (Function.uncurry (wiggle F)) (A.scope ×ˢ disk) :=
  r.align.reg_adjust

theorem wiggle_lip (hp : p ∈ A.scope) (ht : ‖t‖ < 1) (hq : ‖q - p‖ < 1) :
    ‖wiggle F q t - wiggle F p t‖ ≤ ‖stretch F p‖⁻¹ * ‖t‖ * ‖q - p‖ :=
  r.align.lip_adjust hp ht hq

theorem wiggle_norm (hp : p ∈ A.scope) (ht : ‖t‖ < 1) :
    ‖wiggle F p t‖ = ‖stretch F p‖⁻¹ * ‖t‖ :=
  r.align.norm_adjust hp ht

theorem wiggle_small (hp : p ∈ A.scope) (ht : ‖t‖ < 1) :
    ‖wiggle F p t‖ < 1 :=
  (r.align.works hp ht).1

theorem wiggle_shift (hp : p ∈ A.scope) {d} (hd : ‖d‖ < 1) :
    wiggle F p (F (shift d p) 2 - F p 2) = d := by
  rw [shift_asymptoticUnitVec]
  exact r.align.fix_gap hp hd

theorem shift_wiggle (hp : p ∈ A.scope) (ht : ‖t‖ < 1) :
    F (shift (wiggle F p t) p) 2 = F p 2 + t := by
  rw [add_comm, ← sub_eq_iff_eq_add, shift_asymptoticUnitVec]
  exact (r.align.works hp ht).2

theorem in_range (hp : p ∈ A.scope) (ht : ‖t‖ < 1) :
    shift (wiggle F p t) p ∈ A.scope :=
  A.near hp (shift_near (r.wiggle_small hp ht) p)

theorem wiggle_step (hp : p ∈ A.scope) (ht : ‖t‖ < 1) :
    ‖F (shift (wiggle F p t) p) - F p‖ < 1 :=
  (r.lip hp (shift_near (r.wiggle_small hp ht) p)).trans_lt (by
    have hn : ‖shift (wiggle F p t) p - p‖ = ‖wiggle F p t‖ := by simp [shift]
    rw [hn, r.wiggle_norm hp ht, mul_comm _ ‖t‖, mul_assoc,
      inv_mul_cancel₀ (r.stretch_pos hp).ne', mul_one]
    exact ht)

/-- No change of longitude across a short horizontal segment. -/
theorem local_latitude (hp : p ∈ A.scope) (hq : ‖q - p‖ < 1)
    (e : q 2 = p 2) : F q 2 = F p 2 :=
  sub_eq_zero.mp <| along r.regular_lon fun s hs => by
    rw [dirDerivWithin_lon r.reg, r.axial _ (A.near hp (residual_segment hq hs)),
      Pi.sub_apply, e, sub_self, mul_zero]

-- Stretch doesn't change across a horizontal segment: its directional
-- derivative vanishes since longitude has no derivative in that direction.
private theorem stretch_flat (hp : p ∈ A.scope) {v : AsymptoticVector3} (hv : v 2 = 0) :
    dirDerivWithin univ v (stretch F) p = 0 := by
  have e : dirDerivWithin univ v (lon F) =ᶠ[𝓝 p] fun _ => 0 :=
    (A.isOpen.eventually_mem hp).mono fun q hq => by
      rw [dirDerivWithin_lon r.reg, r.axial q hq, hv, mul_zero]
  rw [stretch, (r.regular_lon.regAt univ_mem).dirDerivWithin_comm, dirDerivWithin_univ, e.fderiv_eq]
  simp

end Rail

namespace Truss

variable (r : Truss A F)
include r

theorem width_pos (p) (hp : p ∈ A.scope) : 0 < width F p :=
  let ⟨_, _, e⟩ := r.volume; (e p hp).1

theorem width_norm (p) (hp : p ∈ A.scope) :
    ‖width F p‖ ^ 2 * ‖stretch F p‖ = 1 := by
  obtain ⟨_, u, e⟩ := r.volume
  rw [← norm_pow, ← norm_mul, (e p hp).2, u]

theorem norm_width (hp : p ∈ A.scope) :
    ‖width F p‖ = weight F p := by
  have e := congrArg Real.sqrt (r.width_norm p hp)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at e
  exact eq_inv_of_mul_eq_one_left e

/-- Thus width = √(volume / stretch) on the gate. -/
private theorem formula : ∃ b, ∀ p ∈ A.scope,
    0 < b / stretch F p ∧ width F p = csqrt (b / stretch F p) := by
  obtain ⟨b, -, e⟩ := r.volume
  refine ⟨b, fun p hp => ?_⟩
  rw [← (e p hp).2, mul_div_cancel_right₀ _ (r.positive p hp).ne', csqrt_sq_eq_abs,
    abs_of_pos (r.width_pos p hp)]
  exact ⟨pow_pos (r.width_pos p hp) 2, rfl⟩

theorem width_jet (p) (hp : p ∈ A.scope) :
    JetBound (directions 1) (width F) p ‖width F p‖ := by
  obtain ⟨b, e⟩ := r.formula
  rw [(e p hp).2]
  have j := (JetBound.const b).div (r.stretch_jet p hp) (r.positive p hp).ne' le_rfl
  exact (j.csqrt (e p hp).1 (norm_div _ _).ge).congr
    ((A.isOpen.eventually_mem hp).mono fun q hq => (e q hq).2)

/-- Exact homothety along a horizontal segment. -/
theorem horizontal
    (m : ∀ s ∈ Icc (0 : 𝓡) 1, p + s • (q - p) ∈ A.scope)
    (eq : q 2 = p 2) : F q - F p = width F p • (q - p) := by
  refine along r.reg fun s hs => ?_
  have flat : stretch F (p + s • (q - p)) = stretch F p := by
    refine sub_eq_zero.mp
      (along (r.toRail.regular_lon.cd uniqueDiffOn_univ (asymptoticUnitVec 2)) fun u hu => ?_)
    rw [add_sub_cancel_left, smul_smul]
    have h : u * s ∈ Icc (0 : 𝓡) 1 :=
      ⟨mul_nonneg hu.1 hs.1, (mul_le_of_le_one_right hu.1 hs.2).trans hu.2⟩
    exact r.toRail.stretch_flat (m _ h) (by simp [eq])
  obtain ⟨_, e⟩ := r.formula
  rw [r.transverse _ (m s hs) _ (by simp [eq]), (e _ (m s hs)).2, flat,
    (e _ (by simpa using m 0 (by simp))).2]

theorem local_horizontal (hp : p ∈ A.scope) (hq : ‖q - p‖ < 1)
    (eq : q 2 = p 2) : F q - F p = width F p • (q - p) :=
  r.horizontal (fun _ hs => A.near hp (residual_segment hq hs)) eq

end Truss

/-- Differential does not shrink more than the inverse square root of stretch. -/
def Lower (A : Gate) (F : AsymptoticVector3 → AsymptoticVector3) :=
  ∀ p ∈ A.scope, ∀ v, weight F p * ‖v‖ ≤ ‖dirDerivWithin univ v F p‖

theorem Rail.lower_of_transverse (r : Rail A F)
    (h : ∀ p ∈ A.scope, ∀ v : AsymptoticVector3, v 2 = 0 →
      weight F p * ‖v‖ ≤ ‖dirDerivWithin univ v F p‖) :
    Lower A F := by
  intro p hp v
  let z := mk3 0 (v 2)
  have nz : ‖z‖ = ‖v 2‖ := by simp [z]
  have hv : ‖z‖ * ‖stretch F p‖ ≤ ‖dirDerivWithin univ v F p‖ := by
    rw [nz, mul_comm, ← norm_mul, ← r.axial _ hp v]
    exact norm_le_pi_norm ..
  have hz : weight F p * ‖z‖ ≤ ‖dirDerivWithin univ v F p‖ := by
    rw [mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left ((r.weight_le hp).trans (r.fast _ hp))
      (norm_nonneg _)) hv
  have hx : weight F p * ‖v - z‖ ≤ ‖dirDerivWithin univ v F p‖ := by
    apply (h p hp (v - z) (by simp [z])).trans
    have e : dirDerivWithin univ (v - z) F p =
      dirDerivWithin univ v F p - dirDerivWithin univ z F p :=
      map_sub (fderivWithin 𝓡 F univ p) _ _
    rw [e]
    exact um_sub le_rfl ((r.dirDerivWithin_le hp z).trans hv)
  exact (le_div_iff₀' (r.weight_pos hp)).mp (um_pass
    ((le_div_iff₀' (r.weight_pos hp)).mpr hx) ((le_div_iff₀' (r.weight_pos hp)).mpr hz))

theorem Truss.lower (r : Truss A F) : Lower A F := by
  apply r.toRail.lower_of_transverse
  intro p hp v hv
  rw [r.transverse _ hp _ hv, norm_smul, r.norm_width hp]

namespace Seated

theorem norm_dirDerivWithin (s : Seated A F) (r : Rail A F)
    (hp : p ∈ A.scope) (v) :
    ‖dirDerivWithin univ v (ring ∘ F) p‖ = ‖dirDerivWithin univ v F p‖ := by
  rw [Function.comp_def,
    (((r.reg.regAt univ_mem).cdat v).after ring (ring_regular.regAt univ_mem)).eqn]
  exact (ring_jet _).dirDerivWithin_iso (by rw [ring_det (s.rim hp), norm_one]) _

theorem lens (s : Seated A F) (r : Rail A F) (h : Lower A F) :
    Lens A (ring ∘ F) where
  repeats c := (r.deck c).eq_ring
  reflects _ hp _ hq e :=
    s.reflects _ hp _ hq ((ring_eq (s.rim hp) (s.rim hq)).mp e)
  jac p hp := by
    let M := (fderiv 𝓡 (ring ∘ F) p).toLinearMap
    suffices i : Injective M from ⟨i, LinearMap.injective_iff_surjective.mp i⟩
    refine (injective_iff_map_eq_zero M).mpr fun v e => ?_
    by_contra nv
    have hv := h _ hp v
    rw [← s.norm_dirDerivWithin r hp, dirDerivWithin_univ,
      show fderiv 𝓡 (ring ∘ F) p v = 0 from e, norm_zero] at hv
    exact (mul_pos (r.weight_pos hp) (norm_pos_iff.mpr nv)).not_ge hv

end Seated

/-- Factorization inside gates. -/
structure Factor (A B : Gate) (F G H : AsymptoticVector3 → AsymptoticVector3) : Prop where
  first : Rail A F
  last : Rail B G
  total : Rail A H
  maps : MapsTo F A.scope B.scope
  eq : ∀ ⦃p⦄, p ∈ A.scope → H p = G (F p)

variable {B : Gate} {G H : AsymptoticVector3 → AsymptoticVector3}

/-- Adjust separately on each side of the split. -/
theorem Factor.wiggle_eq (k : Factor A B F G H)
    (hp : p ∈ A.scope) (ht : ‖t‖ < 1) :
    wiggle H p t = wiggle F p (wiggle G (F p) t) := by
  have hf := k.maps hp
  have hd := k.last.wiggle_small hf ht
  have hfg := k.last.local_latitude (k.last.in_range hf ht)
    (um_trans_lt' (k.first.wiggle_step hp hd) (shift_near hd _))
    (k.first.shift_wiggle hp hd)
  rw [k.last.shift_wiggle hf ht, ← k.eq hp, ← k.eq (k.first.in_range hp hd)] at hfg
  exact (congrArg (wiggle H p) (eq_sub_of_add_eq' hfg.symm)).trans
    (k.total.wiggle_shift hp (k.first.wiggle_small hp hd))

/-- Multiplication at a point; also useful before proving Rail for the composition. -/
theorem Rail.dirDerivWithin_axial_comp (f : Rail A F) (g : Rail B G)
    (e : EqOn H (fun p => G (F p)) A.scope)
    (hp : p ∈ A.scope) (hq : F p ∈ B.scope) (v) :
    dirDerivWithin univ v H p 2 = stretch F p * stretch G (F p) * v 2 := by
  have eg : H =ᶠ[𝓝 p] (fun x => G (F x)) :=
    (eventually_mem_set.mpr (A.isOpen.mem_nhds hp)).mono e
  rw [dirDerivWithin_univ, eg.fderiv_eq, ← dirDerivWithin_univ,
    (((f.reg.regAt univ_mem).cdat v).after G (g.reg.regAt univ_mem)).eqn,
    g.axial _ hq, f.axial _ hp, ← mul_assoc, mul_comm (stretch G _)]

theorem Factor.stretch_eq (k : Factor A B F G H)
    (hp : p ∈ A.scope) :
    stretch H p = stretch F p * stretch G (F p) :=
  stretch_of_axial k.total.reg (k.first.dirDerivWithin_axial_comp k.last k.eq hp (k.maps hp))

theorem Factor.weight_eq (k : Factor A B F G H)
    (hp : p ∈ A.scope) (h : ‖stretch F p‖ = 1) :
    weight H p = weight G (F p) := by
  simp [weight, k.stretch_eq hp, h]

end VorticityPreparation.Asymptotic.Wind.Taper

end

end OAI.MathematicalPhysics.NavierStokes
