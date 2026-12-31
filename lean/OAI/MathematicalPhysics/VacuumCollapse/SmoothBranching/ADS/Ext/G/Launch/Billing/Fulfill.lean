module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.PayContract
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Billing.Heat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTorusTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Prepayment, Ward identity for a stroke and completion

We pay the Ward debt by applying the quadratic compatibility in
a cut shell to each wave, with a rim in the gap between the
neutralization scale and the scale of the pad (wall-correction lift).
Then we integrate over the palette and get actual waves.
See `output` for the result.

See ADS.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Billing

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open ZoomCalc Wave Wave.Pr Screen Filter
open scoped FastInstances Matrix
sb_fix_matrix

open Cal WAction Unary
open Catalyst (Boll Recipe)

-- Uniform context; the intended interface is through Slices.Theory alone.

set_option linter.unusedSectionVars false

section

section
/-! ## Passing integrals through Lab bulk -/
variable [Request] [Design] [Block] [Loom]
variable [GenericTheory] [IntegrationTheory] [TorusTheory] [kArea2.Finite] [Lab.DetuneTheory]

open Wave.Lab (TField bulk skin shell)

variable {L E P F : Type} [Reps L E] [Reps P F] {μ : MeasureZ L} [μ.Finite]

structure Swap (μ : MeasureZ L) (s : Set P) (f : L → P → K) (g : P → K) : Prop where
  joint : LiftsOn (Function.uncurry f) (μ.set ×ˢ s)
  sum : ∀ p ∈ s, ∫ᶻ l, f l p ∂μ = g p

namespace Swap
variable {s : Set P} {f : L → P → K} {g : P → K}

lemma lifts (h : Swap μ s f g) : LiftsOn g s :=
  (LiftsOn.integralZ_finite (μ := μ) (f := fun p l => f l p) (h.joint.comp (LiftsOn.id.snd.pair LiftsOn.id.fst)
    (fun _ k => ⟨k.2,k.1⟩))).congr h.sum

lemma mul (h : Swap μ s f g) {u} (a : LiftsOn u s) :
    Swap μ s (fun l p => u p * f l p) (fun p => u p * g p) :=
  ⟨(a.comp LiftsOn.id.snd fun _ k => k.2).mul h.joint,
    fun p hp => by rw [integralZ_const_mul,h.sum p hp]⟩

variable {Q R : Type} [Reps Q R]

lemma comp (h : Swap μ s f g) {t} {u : Q → P}
    (a : LiftsOn u t) (m : Set.MapsTo u t s) :
    Swap μ t (fun l q => f l (u q)) (fun q => g (u q)) :=
  ⟨h.joint.comp (LiftsOn.id.fst.pair (a.comp LiftsOn.id.snd fun _ k => k.2))
    (fun _ k => ⟨k.1,m k.2⟩), fun _ k => h.sum _ (m k)⟩

lemma swap (ν : MeasureZ P) [ν.Finite] (h : Swap μ ν.set f g) :
    ∫ᶻ l, integralZ ν (f l) ∂μ = integralZ ν g :=
  (integralZ_swap_finite h.joint).trans (integralZ_congr' h.sum)

lemma step (ν : MeasureZ Q) [ν.Finite] {v : L → P × Q → K} {w : P × Q → K}
    (h : Swap μ (s ×ˢ ν.set) v w) :
    Swap μ s (fun l p => ∫ᶻ q, v l (p,q) ∂ν) (fun p => ∫ᶻ q, w (p,q) ∂ν) where
  joint := LiftsOn.integralZ_finite (h.joint.comp
    (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.pair LiftsOn.id.snd))
    (fun _ k => ⟨k.1.1,k.1.2,k.2⟩))
  sum p hp := (h.comp ((LiftsOn.const p).pair LiftsOn.id) (fun _ k => ⟨hp,k⟩)).swap ν
end Swap

variable {a b : K}

lemma polar {r} (ha : 0 ≤ a) (hab : a ≤ b) (h : r ∈ (boxZ a b).set) (t) (n : KS2) :
    ktx t (r • n.val) ∈ shell a b := by
  rw [boxZ_set_k, Set.uIcc_of_le hab] at h
  change krad (ksp _) ∈ Set.Icc a b
  rwa [ksp_ktx, krad_smul, n.krad_val, mul_one, abs_of_nonneg (ha.trans h.1)]

lemma lift_pt {s : Set P} {t r : P → K} {n : P → KS2}
    (ht : LiftsOn t s) (hr : LiftsOn r s) (hn : LiftsOn n s) :
    LiftsOn (fun p => ktx (t p) (r p • (n p).val)) s :=
  .pi (Fin.cases ht (fun i => (hr.smul hn.ksph_val).apply i))

variable {f : L → TField K} {g : TField K}

abbrev box (a b : K) : Set Joint := Set.univ ×ˢ shell a b

lemma Swap.surface (ha : 0 ≤ a) (hab : a ≤ b)
    (h : Swap μ (box a b) (fun l => Function.uncurry (f l)) (Function.uncurry g)) :
    Swap μ (boxZ a b).set (fun l r => skin r (f l)) (fun r => skin r g) :=
  let T := boxZ 0 (2*K.pi)
  let S := (((boxZ a b).set ×ˢ Phase.haar.set) ×ˢ T.set) ×ˢ kArea2.set
  let w := h.comp (t := S) (LiftsOn.id.fst.fst.snd.pair
    (lift_pt LiftsOn.id.fst.snd LiftsOn.id.fst.fst.fst LiftsOn.id.snd))
    (fun _ k => ⟨trivial,polar ha hab k.1.1.1 ..⟩)
  (((w.step kArea2).step T).step Phase.haar).mul (LiftsOn.id.pow 2)

lemma Swap.volume (ha : 0 ≤ a) (hab : a ≤ b)
    (h : Swap μ (box a b) (fun l => Function.uncurry (f l)) (Function.uncurry g)) :
    ∫ᶻ l, bulk a b (f l) ∂μ = bulk a b g :=
  (h.surface ha hab).swap _

lemma skin_lift (ha : 0 ≤ a) (hab : a ≤ b)
    (h : LiftsOn (Function.uncurry g) (box a b)) :
    LiftsOn (fun r => skin r g) (boxZ a b).set :=
  (Swap.surface ha hab (f := fun _ => g)
    ⟨h.comp LiftsOn.id.snd (fun _ k => k.2),fun _ _ => Phase.haar_const _⟩).lifts

lemma bulk_neutral {r : K} (ha : 0 ≤ a) (har : a ≤ r) (hrb : r ≤ b)
    (h : LiftsOn (Function.uncurry g) (box a b)) (h₁ : bulk a r g = 0)
    (h₂ : bulk r b g = 0) :
    bulk a b g = 0 :=
  (boxZ_add_k ((skin_lift ha (har.trans hrb) h).mono (by
    rw [boxZ_set_k, Set.uIcc_of_le har, Set.uIcc_of_le hrb,
      Set.uIcc_of_le (har.trans hrb)]
    exact Set.union_subset (Set.Icc_subset_Icc le_rfl hrb)
      (Set.Icc_subset_Icc har le_rfl)))).symm.trans
        ((congrArg₂ _ h₁ h₂).trans (zero_add _))

lemma bulk_congr {j : TField K} (ha : 0 ≤ a) (hab : a ≤ b)
    (h : ∀ θ x, x ∈ shell a b → g θ x = j θ x) :
    bulk a b g = bulk a b j :=
  integralZ_congr' (fun _ hr => congrArg (_ * ·)
    (integralZ_congr' fun _ _ => integralZ_congr' fun _ _ =>
      integralZ_congr' fun _ _ => h _ _ (polar ha hab hr ..)))

def spread (a b : K) : TField K →ₗ[K] K where
  toFun := bulk a b
  map_add' i j := by simp [Lab.bulk,Lab.skin,Lab.wholeW,mul_add,integralZ_add]
  map_smul' c j := by
    simp only [Lab.bulk,Lab.skin,Lab.wholeW,Pi.smul_apply,integralZ_smul,mul_smul_comm]
    rfl

lemma spread_zero {j k : TField K} (ha : 0 ≤ a) (hab : a ≤ b)
    (h₁ : bulk a b j = 0) (h₂ : bulk a b k = 0)
    (h : ∀ θ x, x ∈ shell a b → g θ x = j θ x + k θ x) :
    bulk a b g = 0 := by
  rw [bulk_congr (j := j+k) ha hab h]
  exact ((spread a b).map_add j k).trans ((congrArg₂ _ h₁ h₂).trans (zero_add _))

end

/-! ## Lab-frame auxiliaries -/

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]
variable [DressBasic] [Spoke] [StrandTheory]

variable [Capsule] [StrandMore] [KmanTheory] [Pulse.GlyphTheory]
variable [ArcTheory] [ElemTheory] [Cal.ZoomTheory] [WAction.Theory]
variable [Capsule.Pin] [Channel.Theory]
variable [Capsule.Theory] [Capsule.OK]
variable [GenericTheory] [IntegrationTheory] [TorusTheory] [kArea2.Finite] [Lab.DetuneTheory]
variable {σ : Bool} {ξ : Dial} {R : Recipe} {θ : Phase} {x : X}

open Wave.Lab (TField shell bulk)

def lead (θ : Phase) (x : X) := θ - x 0 • Dress.speed.ν

lemma lab_stone (θ x) : stone ξ (lead θ x) x = Dress.g ξ θ x :=
  congrFun (congrFun (Lab.unstamp_stamp _ _) θ) x

def leeward (p : Joint) := (lead p.1 p.2,p.2)

lemma lee : leeward = skew (-Dress.speed.ν) := by
  funext p; rw [leeward,lead,skew,smul_neg,sub_eq_add_neg]

lemma lee_lift : Lifts leeward := lee.symm ▸ skew_lift _

lemma lee_map (p : ℝ) (a) : Set.MapsTo leeward (disc p a) (disc p (leeward a)) := by
  rw [lee]; exact skew_map speed_price.neg p a

abbrev cabin := Set.univ (α := Phase) ×ˢ hold

lemma lab_lift {f : TField M} (hl : LiftsOn (Function.uncurry f) cabin) :
    LiftsOn (Function.uncurry (lab f)) cabin :=
  hl.comp (lee_lift.mono (Set.subset_univ cabin)) (fun _ a => ⟨trivial,a.2⟩)

lemma lab_smooth {f : TField M} {r : ℝ} (hr : s 840 ≤ r)
    (hl : LiftsOn (Function.uncurry f) cabin)
    (hh : ∀ θ x, x ∈ hold → Hol (Function.uncurry f) (disc r (θ,x))) :
    SmoothZ (Function.uncurry (lab f)) cabin := by
  refine ⟨r,(lab_lift hl).mono ?_,fun _ a =>
    (hh _ _ a.2).comp (f := leeward) (by rw [lee]; exact skew_hol ..) (lee_map ..)⟩
  rintro y ⟨x,a,b⟩
  change y ∈ disc r x at b
  exact ⟨trivial, hold_wide a.2 (disc_anti hr (high_prod_iff.mp b).2)⟩

lemma per_mono {f : TField M} {U V} (h : Lab.PerT f U) (s : V ⊆ U) :
    Lab.PerT f V :=
  ⟨fun _ a => h.phase _ (s a),fun _ _ _ a => h.time _ _ _ (s a)⟩

def taste (b : M) : M →ₗ[K] K where
  toFun a := EE.pair a b
  map_add' _ _ := by simp [EE.pair,add_mul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp [EE.pair,mul_assoc,Finset.mul_sum]

lemma taste_zero (a) : taste 0 a = 0 := by change EE.pair a 0 = 0; simp [EE.pair]

lemma taste_lift {A B : Type} [Reps A B] {f g : A → M} {s} (hf : LiftsOn f s)
    (hg : LiftsOn g s) : LiftsOn (fun x => taste (g x) (f x)) s :=
  .sum (s := Finset.univ) fun i _ => .sum (s := Finset.univ) fun j _ => ((hf.apply i).apply j).mul ((hg.apply i).apply j)

abbrev wind (ξ : Dial) (b : Phase) := Lab.dPhase b (Dress.g ξ)

variable [TransferTheory] [FilterTheory]

lemma wind_lift (hξ : Vol ξ) (b) : LiftsOn (Function.uncurry (wind ξ b)) cabin := by
  obtain ⟨p,hp⟩ := exists_price b
  have r := (Spoke.tablet hξ).regular
  let F (j : Joint) (t : K) := (j.1 + t • b,j.2)
  let g (j : Joint) (t : K) := Dress.g ξ (j.1 + t • b) j.2
  have k : ∀ j ∈ cabin, j ∈ Set.univ ×ˢ moat :=
    fun _ h => ⟨trivial,apr_moat (hold_apron h.2)⟩
  refine (LiftsOn.difZ_family (r := s 840 - p) (f := g) ?_ ?_
    (.const 0) (.const 1)).congr (fun j _ => difZ_line (f := fun φ => Dress.g ξ φ j.2))
  · exact r.lifts.comp (LiftsOn.id.fst.fst.add (LiftsOn.id.snd.smul (.const b)) |>.pair
      LiftsOn.id.fst.snd) (fun _ h => subset_kThick ⟨trivial,(k _ h.1).2⟩)
  · intro j h
    refine (r.hol _ (k j h)).comp (f := F j)
      (fun _ a _ => (phase_add (.const _) (phase_smul a (.const _))).pair (.const _)) ?_
    intro t ht
    change _ ∈ disc _ _
    refine high_prod_iff.mpr ⟨?_,mem_disc_self⟩
    rw [mem_disc,sub_zero] at ht
    change High _ (j.1 + _ - _)
    rw [add_sub_cancel_left]
    exact (ht.smul_price hp).mono (by linarith)

lemma mark_calm {ι cut m} (hξ : Vol ξ) (hx : Quiet x)
    (h : Mark σ ι cut ξ θ x m) (b φ) :
    wind ξ b φ x = 0 := by
  have e : (fun a => Dress.g ξ a x) = fun _ => stone ξ θ x :=
    funext fun a => (lab_stone a _).symm.trans (h.still hξ hx _)
  rw [wind, Lab.dPhase,e,difZ_const]

/-! ## Ward on a cut shell -/

abbrev slim := shell (edge 5) crest
lemma slim_hold : slim ⊆ hold := crest_low.trans hold_sub
lemma slim_apron : slim ⊆ apron := slim_hold.trans hold_apron
lemma slim_moat : slim ⊆ moat := slim_apron.trans apr_moat
lemma slim_lo : shell (edge 5) (edge 5) ⊆ slim := fun _ a => ⟨a.1,a.2.trans crest_edge⟩
lemma slim_hi : shell crest crest ⊆ slim := fun _ a => ⟨crest_edge.trans a.1,a.2⟩

def part (i : Bool) : N →ₗ[K] M :=
  (bif i then LinearMap.fst .. else LinearMap.snd ..).comp (Tint.axes K N).toLinearMap

namespace Desk
variable (d : Desk)
def note (σ ι i : Bool) (ξ : Dial) (R : Recipe) : TField M :=
  fun θ x => part i (d.tone σ ι none ξ R θ x)

def quadNote (σ ι i : Bool) (ξ : Dial) (R : Recipe) : TField M :=
  fun θ x =>
    let g := stone ξ θ
    let v := d.note σ ι i ξ R θ
    ((kZ x ^ 4)⁻¹ : K) • d2S kZ (EE.Spot.vol g) g v v x

variable (hξ : Vol ξ) (hR : R ∈ Boll)
include hξ hR

lemma note_smooth (σ ι i) : Lab.SmoothT (lab (d.note σ ι i ξ R)) slim :=
  ⟨per_mono ((d.tone_revolves hξ hR σ ι).map (part i)).1 (Set.subset_univ _),
    (lab_smooth (f := d.note σ ι i ξ R) (by linarith [d.Jpos])
      (((d.tone_lift hξ hR σ ι).linear (part i)).mono (fun _ h => ⟨trivial,hold_apron h.2⟩))
      (fun θ x _ => (d.tone_hol hξ hR σ ι none θ x).linear _)).mono
      (fun _ a => ⟨trivial,slim_hold a.2⟩)⟩

lemma note_leg (hx : x ∈ slim) (σ ι i θ) :
    (d.note σ ι i ξ R θ x).IsSymm ∧ dB kZ (stone ξ θ) (d.note σ ι i ξ R θ) x = 0 := by
  have l := d.ride_leg hξ hR (slim_apron hx) σ ι none θ
  cases i
  · exact ⟨(let a := of_eventually_nhdsZ l.im.symm; a),l.waveI⟩
  · exact ⟨(let a := of_eventually_nhdsZ l.re.symm; a),l.waveR⟩

lemma note_quiet (hx : Quiet x) (σ ι i b φ) :
    Lab.dPhase b (lab (d.note σ ι i ξ R)) φ x = 0 := by
  have e : (fun a => lab (d.note σ ι i ξ R) a x) = fun _ => d.note σ ι i ξ R φ x :=
    funext fun a => (congrArg (part i) (d.tone_quiet hξ hR hx σ ι none (lead a x) φ) :)
  rw [Lab.dPhase,e,difZ_const]

lemma note_rim {r} (q : ∀ x ∈ shell r r, Quiet x) (σ ι i b) :
    Lab.Rim b r (Dress.g ξ) (lab (d.note σ ι i ξ R)) := by
  intro θ x hx
  by_cases l : ∃ m, Mark σ ι none ξ (lead θ x) x m
  · obtain ⟨m,l⟩ := l
    right
    refine ⟨s 840,?_⟩
    rintro ⟨φ,y⟩ k
    change (φ,y) ∈ disc _ _ at k
    have t := lee_map (s 840) (θ,x) k
    change (lead φ y,y) ∈ disc _ (lead θ x,x) at t
    have n := (q _ hx).wide (high_prod_iff.mp t).2
    exact ⟨mark_calm hξ n (l.wide hξ t) b φ,d.note_quiet hξ hR n σ ι i b φ⟩
  · left
    refine ⟨s 840,?_⟩
    rintro ⟨φ,y⟩ k
    change (φ,y) ∈ disc _ _ at k
    have t := lee_map (s 840) (θ,x) k
    change (lead φ y,y) ∈ disc _ (lead θ x,x) at t
    exact (congrArg (part i) (d.tone_miss (Blank.wide l hξ t) R)).trans
      (map_zero _)

lemma note_ward (σ ι i b) :
    bulk (edge 5) crest
      (fun φ y => taste (wind ξ b φ y) (lab (d.quadNote σ ι i ξ R) φ y)) = 0 := by
  have w := Spoke.tablet hξ
  have g : Lab.SmoothT (Dress.g ξ) slim := ⟨per_mono w.per slim_moat,
    (show SmoothZ _ _ from ⟨_,w.regular⟩).mono (fun _ h => ⟨trivial,slim_moat h.2⟩)⟩
  refine (bulk_congr edge_pos.le crest_edge ?_).trans
    (Lab.DetuneTheory.wardShell (ν := Dress.speed.ν) edge_pos.le crest_edge crest_lt
      g (d.note_smooth hξ hR σ ι i)
      (fun _ _ h => lab_stone .. ▸ w.symm _ (slim_moat h))
      (fun _ _ h => (d.note_leg hξ hR h σ ι i _).1)
      (fun _ _ h => lab_stone .. ▸ (w.det _ (slim_moat h)).ne)
      (fun _ _ h => w.ein _ (slim_moat h)) ?_
      (fun _ => d.note_rim hξ hR (fun _ => quiet_bottom) σ ι i b)
      (d.note_rim hξ hR (fun _ a => quiet_crest ⟨a.1,a.2.trans crest_lt.le⟩) σ ι i b))
  · intro φ y _
    unfold Lab.quadS Lab.stamped₂
    rw [Lab.stamp_unstamp]
    rfl
  · intro φ y h
    unfold Lab.dB Lab.stamped₂
    rw [Lab.stamp_unstamp]
    exact (d.note_leg hξ hR h σ ι i _).2

lemma pad_slim (hx : x ∈ slim) (σ ι θ) :
    (d.pad σ).ride ι none ξ R θ =ᶠ[nhdsZ x] 0 := by
  filter_upwards [(kZ_hol x).contAtZ.tendsto.eventually (eventually_high_nhdsZ (c 175))]
    with y hy
  by_contra h
  zprice [kZ_low hx,d.pad_support hξ hR h,hy]

def cutDue (σ ι : Bool) (ξ : Dial) (R : Recipe) (θ : Phase) (x : X) :=
  residual (stone ξ θ x) x ((d.feeLeg σ).ride ι none ξ R θ x)

lemma cut_slim (hx : x ∈ slim) (σ ι θ) :
    d.cutDue σ ι ξ R θ x =
      d.quadNote σ ι true ξ R θ x + d.quadNote σ ι false ξ R θ x := by
  have l := d.ride_leg hξ hR (slim_apron hx) σ ι none θ
  have g := stone_metric hξ (slim_apron hx) θ
  have t (i) := d.note_leg hξ hR hx σ ι i θ
  have v (i) := convert_quad g.isMetric (t i).1 ((Spoke.tablet hξ).ein θ (slim_moat hx)) (t i).2
  rw [cutDue,← l.eqn, Metro.dB_congr g.nice l.hem.nice .rfl (d.pad_slim hξ hR hx σ ι θ),
    (dB_slot ..).zero, zero_add, quadNote,quadNote, ← v, ← v,
    residual, LinearMap.smul_apply, quad,map_add, smul_add]
  rfl

lemma cut_ward (σ ι b) :
    bulk (edge 5) crest
      (fun φ y => taste (wind ξ b φ y) (lab (d.cutDue σ ι ξ R) φ y)) = 0 := by
  refine spread_zero edge_pos.le crest_edge (d.note_ward hξ hR σ ι true b)
    (d.note_ward hξ hR σ ι false b) (fun φ y hy => ?_)
  unfold lab Lab.unstamp
  rw [d.cut_slim hξ hR hy,map_add]

lemma cut_calm (hx : Quiet x) (σ ι b θ) :
    taste (wind ξ b θ x) (lab (d.cutDue σ ι ξ R) θ x) = 0 := by
  by_cases h : ∃ m, Mark σ ι none ξ (lead θ x) x m
  · obtain ⟨m,h⟩ := h; rw [mark_calm hξ hx h,taste_zero]
  · change taste _ (d.cutDue σ ι ξ R (lead θ x) x) = 0
    rw [cutDue, Skein.miss _ h,map_zero,map_zero]

lemma due_lab (ι θ x) :
    lab (d.due ι ξ R) θ x =
      lab (d.cutDue true ι ξ R) θ x + lab (d.cutDue false ι ξ R) θ x :=
  map_add _ _ _

lemma due_ward (ι b) :
    bulk (edge 5) 1
      (fun φ y => taste (wind ξ b φ y) (lab (d.due ι ξ R) φ y)) = 0 := by
  have k : LiftsOn (Function.uncurry (d.due ι ξ R)) cabin :=
    (d.due_carried hξ ι).joint.comp (f := fun p : Joint => (R,p))
      ((LiftsOn.const R).pair LiftsOn.id)
      (fun _ a => ⟨hR,a⟩)
  refine bulk_neutral edge_pos.le crest_edge crest_lt.le
    ((taste_lift (lab_lift k) (wind_lift hξ b)).mono (fun _ h => ⟨trivial,hold_sub h.2⟩)) ?_ ?_
  · exact spread_zero edge_pos.le crest_edge (d.cut_ward hξ hR true ι b)
      (d.cut_ward hξ hR false ι b) (fun _ _ _ => by rw [d.due_lab hξ hR,map_add])
  · refine (bulk_congr (edge_pos.le.trans crest_edge) crest_lt.le ?_).trans
      (spread crest 1).map_zero
    intro φ y hy
    rw [d.due_lab hξ hR,map_add,d.cut_calm hξ hR (quiet_crest hy),
      d.cut_calm hξ hR (quiet_crest hy),add_zero]
    rfl

end Desk

/-! ## Mixing the strokes

We integrate *both* the straight stroke and its mirror against
the same weighted recipes. Only later do we appeal to symmetry
of Catalyst bills, to rewrite the complete forcing in terms of
the whole wave set rather than a pair of copies on a fixed subgrid. -/

structure Purse {L E : Type} [Reps L E] (μ : MeasureZ L) where
  pick : L → Recipe
  cost : L → K
  mem : ∀ l ∈ μ.set, pick l ∈ Boll
  picks : LiftsOn pick μ.set
  costs : LiftsOn cost μ.set

abbrev Both (A : Type) := Bool → Recipe → A

variable {L E : Type} [Reps L E] {μ : MeasureZ L} [μ.Finite]

namespace Purse
variable (p : Purse μ)

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

def weigh (f : Both A) (l : L) :=
  p.cost l • (f false (p.pick l) + f true (p.pick l))

def mix (f : Both A) :=
  ∫ᶻ l, p.weigh f l ∂μ

variable {f g : Both A}

lemma cong (h : ∀ ι R, R ∈ Boll → f ι R = g ι R) : p.mix f = p.mix g :=
  integralZ_congr' fun l hl => by simp only [weigh,h _ _ (p.mem l hl)]

lemma zero : p.mix (fun _ _ => (0 : A)) = 0 := by simp [mix,weigh]

lemma add (f g : Both A) :
    p.mix (fun i r => f i r + g i r) = p.mix f + p.mix g := by
  unfold mix; rw [← integralZ_add]
  exact integralZ_congr' fun _ _ => by rw [weigh,add_add_add_comm,smul_add]; rfl

lemma flip (f : Both A) : p.mix (fun i => f (!i)) = p.mix f :=
  integralZ_congr' fun _ _ => by rw [weigh, add_comm]; rfl

lemma map {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    (m : A →ₗ[K] C) (f : Both A) :
    m (p.mix f) = p.mix (fun i r => m (f i r)) := by
  rw [mix,map_integralZ]
  exact integralZ_congr' fun _ _ => by rw [weigh, map_smul,map_add]; rfl

variable {B : Type} [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B]

lemma weigh_lift (h : ∀ i, LiftsOn (f i) Boll) :
    LiftsOn (p.weigh f) μ.set :=
  p.costs.smul (((h false).comp p.picks p.mem).add ((h true).comp p.picks p.mem))

variable {U : Type} {F : U → Both A} {s : Set U}

lemma arc {F : K → Both A}
    (h : ∀ i R, R ∈ Boll → Arc (fun t => F t i R))
    (k : ∀ t ∈ delta, ∀ i, LiftsOn (F t i) Boll) :
    Arc (fun t => p.mix (F t)) :=
  arc_integralZ_finite (fun l hl => (Arc.const _).smul
    ((h false _ (p.mem l hl)).add (h true _ (p.mem l hl))))
    (fun _ ht => p.weigh_lift (k _ ht))

lemma hol [Arcs U]
    (h : ∀ i R, R ∈ Boll → Hol (fun x => F x i R) s)
    (k : ∀ x ∈ s, ∀ i, LiftsOn (F x i) Boll) :
    Hol (fun x => p.mix (F x)) s :=
  fun _ a b => p.arc (fun _ _ v => h _ _ v a b) (fun _ t => k _ (b t))

lemma dif [AddCommGroup U] [Module K U] [Prices U] [Arcs U] [Cart U]
    (h : ∀ i R, R ∈ Boll → Hol (fun y => F y i R) s)
    (k : ∀ y ∈ s, ∀ i, LiftsOn (F y i) Boll) {u} (hu : NearZ u s) (v) :
    difZ (fun y => p.mix (F y)) u v = p.mix (fun i r => difZ (fun y => F y i r) u v) := by
  have g := hasDifZ_integralZ_finite_hol (f := fun y => p.weigh (F y))
    (fun l hl => (Hol.const _).smul ((h false _ (p.mem l hl)).add (h true _ (p.mem l hl))))
    (fun _ hy => p.weigh_lift (k _ hy)) hu v
  refine g.difZ.trans (integralZ_congr' (fun l hl => ?_))
  exact ((((h false _ (p.mem l hl)).atZ hu).hasDifZ v).add
    (((h true _ (p.mem l hl)).atZ hu).hasDifZ v) |>.const_smul _).difZ

variable {V : Type} [Reps U V]

lemma weigh_joint (h : ∀ i, LiftsOn (fun a => F a.2 i a.1) (Boll ×ˢ s)) :
    LiftsOn (fun a => p.weigh (F a.2) a.1) (μ.set ×ˢ s) := by
  have m (i) : LiftsOn (fun a => F a.2 i (p.pick a.1)) (μ.set ×ˢ s) :=
    (h i).comp ((p.picks.comp LiftsOn.id.fst (fun _ k => k.1)).pair LiftsOn.id.snd)
      (fun _ k => ⟨p.mem _ k.1,k.2⟩)
  exact (p.costs.comp LiftsOn.id.fst (fun _ k => k.1)).smul ((m false).add (m true))

lemma lift (h : ∀ i, LiftsOn (fun a => F a.2 i a.1) (Boll ×ˢ s)) :
    LiftsOn (fun x => p.mix (F x)) s :=
  LiftsOn.integralZ_finite ((p.weigh_joint h).comp (LiftsOn.id.snd.pair LiftsOn.id.fst)
    (fun _ k => ⟨k.2,k.1⟩))

end

lemma bulk_mix {a b : K} (ha : 0 ≤ a) (hab : a ≤ b) {f : TField (Both K)}
    (h : ∀ i, LiftsOn (fun u => f u.2.1 u.2.2 i u.1) (Boll ×ˢ box a b)) :
    bulk a b (fun θ x => p.mix (f θ x)) =
      p.mix (fun i r => bulk a b (fun θ x => f θ x i r)) := by
  refine (Swap.volume ha hab (f := fun l θ x => p.weigh (f θ x) l)
    ⟨p.weigh_joint (F := Function.uncurry f) h,fun _ _ => rfl⟩).symm.trans
      (integralZ_congr' (fun l _ => ?_))
  let t i := (fun θ x => f θ x i (p.pick l))
  exact ((spread ..).map_smul _ (t false + t true)).trans
    (congrArg (_ • ·) ((spread ..).map_add ..))

attribute [local irreducible] mix
variable {f : Both (TField M)}

def blend (f : Both (TField M)) : TField M :=
  fun θ x => p.mix (fun i r => f i r θ x)

lemma fixed_lift (h : ∀ i, Carried (f i)) (hx : x ∈ hold) (θ i) :
    LiftsOn (fun r => f i r θ x) Boll :=
  (h i).joint.comp (LiftsOn.id.pair (.const (θ,x))) (fun _ a => ⟨a,trivial,hx⟩)

lemma smooth (h : ∀ i, Carried (f i)) :
    SmoothZ (Function.uncurry (lab (p.blend f))) (Set.univ ×ˢ shell5) := by
  refine (lab_smooth (f := p.blend f) le_rfl ?_ ?_).mono (fun _ a => ⟨trivial,hold_sub a.2⟩)
  · exact (p.lift (F := fun (a : Joint) i r => f i r a.1 a.2) (fun i => (h i).joint))
  · intro θ x hx
    exact p.hol (F := fun (a : Joint) i r => f i r a.1 a.2)
      (fun i _ a => (h i).hol a θ hx)
      (fun _ b => fixed_lift h (hold_wide hx (high_prod_iff.mp b).2) _)

open EE.Spot

lemma div_mix (h : ∀ i, Carried (f i)) (hx : x ∈ hold) (g : X → M) (θ) :
    WAction.divB kZ g (p.blend f θ) x =
      p.mix (fun i r => WAction.divB kZ g (f i r θ) x) := by
  let j i r := (f i r θ x, dm (f i r θ) x)
  rw [div_as]
  refine (congrArg _ (show _ = p.mix j from Prod.ext
    (p.map (LinearMap.fst ..) j).symm ?_)).trans (p.map _ j)
  ext t a b
  let l : M →ₗ[K] K := Matrix.entryLinearMap K K a b
  have e := p.dif (F := fun y i r => l (f i r θ y))
    (fun i _ v => (hol_curry ((h i).hol v θ hx)).linear l)
    (fun _ u i => (fixed_lift h (hold_wide hx u) θ i).linear l)
    (.disc _ x) (Pi.single t 1)
  simp only [← p.map l] at e
  exact e.trans (p.map (l.comp ((LinearMap.proj t).comp (LinearMap.snd ..))) j).symm

end Purse

/-! ## Combined fee in lab coordinates -/

attribute [local irreducible] Purse.mix

namespace Desk
variable (d : Desk)

/-- The fee and its residual in the lab frame. -/
def cash (p : Purse μ) (ξ : Dial) :=
  lab (p.blend (fun i => d.pot i ξ))

lemma cash_stamp (p : Purse μ) (ξ) :
    Lab.stamp Dress.speed.ν (d.cash p ξ) = p.blend (fun i => d.pot i ξ) :=
  Lab.stamp_unstamp ..

lemma mirror_ride (ξ R θ t v i σ) :
    flip true ((d.feeLeg σ).ride (!i) none ξ R θ (ktx t v)) =
      (d.feeLeg σ).ride i none ξ R θ (ktx t (-v)) := by
  change flip true (flip (!i) _) = flip i _
  cases i
  · rw [Bool.not_false,flip_twice, flip_false, play_reverse]
  · rw [Bool.not_true,flip_false,play_reverse,neg_neg]

lemma mirror_pot (ξ R θ t v i) :
    flip true (d.pot (!i) ξ R θ (ktx t v)) = d.pot i ξ R θ (ktx t (-v)) := by
  rw [pot,pot,map_add, mirror_ride,mirror_ride]

variable (p : Purse μ)

lemma cash_invt (ξ) (s) : Lab.InvtT (d.cash p ξ) s := by
  intro θ t v _
  let f i r := d.pot i ξ r (θ - t • Dress.speed.ν)
  change p.mix (fun i r => f i r (ktx t (-v))) =
    flip true (p.mix (fun i r => f i r (ktx t v)))
  conv_rhs =>
    rw [← p.flip (fun i r => f i r (ktx t v)),p.map]
  exact (p.cong (fun i r _ => d.mirror_pot ξ r _ t v i)).symm

lemma cash_eq (ξ θ x) :
    d.cash p ξ θ x = p.mix (fun i r => lab (d.pot i ξ r) θ x) := rfl

lemma cash_arc {z} (hz : FullLine z) (hx : x ∈ hold) (θ) :
    Arc (fun t => d.cash p (z t) θ x) :=
  p.arc (F := fun t i r => d.pot i (z t) r (lead θ x) x)
    (fun _ _ v => ((d.feeLeg true).line v hz _ _ _ _).add ((d.feeLeg false).line v hz _ _ _ _))
    (fun _ b => Purse.fixed_lift (d.pot_carried (hz.vol _ b)) hx _)

variable (hξ : Vol ξ)
include hξ

lemma cash_twist {z φ} (hz : Vol z) (k : Twist φ ξ z) (θ x) :
    d.cash p z θ x = d.cash p ξ (θ+φ) x := by
  rw [cash_eq,cash_eq]
  refine p.cong (fun i r v => ?_)
  rw [lab,Lab.unstamp, Lab.unstamp,pot,pot]
  rw [Skein.twist_dial _ v hξ hz k,Skein.twist_dial _ v hξ hz k,
    show θ - x 0 • Dress.speed.ν + φ = θ + φ - x 0 • Dress.speed.ν by abel]

lemma pot_rev (hR : R ∈ Boll) (i) : Revolves (d.pot i ξ R) :=
  (((d.feeLeg true).revolves hξ hR i).pair ((d.feeLeg false).revolves hξ hR i)).map
    (fun z => z.1 + z.2)

lemma cash_per : Lab.PerT (d.cash p ξ) shell5 where
  phase x _ θ j k := by
    dsimp only
    rw [cash_eq,cash_eq]
    exact p.cong (fun i _ v => (d.pot_rev hξ v i).1.phase x trivial θ j k)
  time θ t x _ j k := by
    rw [cash_eq,cash_eq]
    exact p.cong (fun i _ v => (d.pot_rev hξ v i).1.time θ t x trivial j k)

lemma cash_deck : Lab.DeckT (d.cash p ξ) shell5 := by
  intro θ t x _
  rw [cash_eq,cash_eq]
  exact p.cong (fun i _ v => (d.pot_rev hξ v i).2 θ t x trivial)

lemma cash_symm (hx : x ∈ shell5) (θ) : (d.cash p ξ θ x).IsSymm := by
  rw [cash_eq]
  let t : M →ₗ[K] M := (Matrix.transposeLinearEquiv _ _ _ _).toLinearMap
  refine (p.map t _).trans (p.cong (fun _ _ v => ?_))
  exact d.pot_symm hξ v (shell_apron hx) _ _

lemma cash_wall (hx : x ∈ shell 1 1) (θ) : d.cash p ξ θ x = 0 := by
  rw [cash_eq]
  have k := kZ_zero.mpr (le_antisymm hx.2 hx.1)
  exact (p.cong (fun _ _ v => (d.pot_depth hξ v k _ _).wall k)).trans p.zero

omit hξ in
lemma res_eq (θ x) :
    Pulse.toRes (Dress.g ξ) (d.cash p ξ) θ x =
      residual (Dress.g ξ θ x) x (d.cash p ξ θ x) := by
  rw [Pulse.toRes,residual,LinearMap.smul_apply,div_eq_mul_inv,mul_comm, ← smul_smul]
  rfl

omit hξ in
lemma res_blend :
    Pulse.toRes (Dress.g ξ) (d.cash p ξ) = lab (p.blend (fun i => d.due i ξ)) := by
  funext θ x
  rw [res_eq,cash_eq, ← lab_stone,p.map]
  rfl

lemma res_per : Lab.PerT (Pulse.toRes (Dress.g ξ) (d.cash p ξ)) shell5 := by
  have c := d.cash_per p hξ
  have k := per_mono (Spoke.tablet hξ).per (shell_apron.trans apr_moat)
  refine ⟨?_,?_⟩
  · intro x hx θ j l
    have a := k.phase x hx θ j l
    have b := c.phase x hx θ j l
    dsimp only at a b ⊢
    rw [res_eq,res_eq,a,b]
  · intro θ t x hx j l
    rw [res_eq,res_eq,c.time θ t x hx j l,k.time θ t x hx j l]
    unfold residual
    have e (s) : kZ (ktx s x) = kZ (ktx t x) := by rw [kZ_eq,kZ_eq]; rfl
    rw [e]

lemma res_div (hx : x ∈ shell5) (θ) :
    Lab.divB Dress.speed.ν (Dress.g ξ) (Pulse.toRes (Dress.g ξ) (d.cash p ξ)) θ x = 0 := by
  rw [Lab.divB,Lab.stamped₂,res_blend,Lab.stamp_unstamp,Lab.unstamp,
    p.div_mix (d.due_carried hξ) (hold_sub hx)]
  refine (p.cong ?_).trans p.zero
  exact fun _ _ v => d.due_div hξ v (hold_sub hx) _ _

lemma res_phase :
    Lab.phasePair (edge 5) (Dress.g ξ) (Pulse.toRes (Dress.g ξ) (d.cash p ξ)) = 0 := by
  funext b
  rw [Lab.phasePair,res_blend]
  let f θ x i r := taste (wind ξ b θ x) (lab (d.due i ξ r) θ x)
  have hab := crest_edge.trans crest_lt.le
  refine (bulk_congr edge_pos.le hab (fun _ _ _ => ?_)).trans
    ((p.bulk_mix edge_pos.le hab (f := f) ?_).trans ((p.cong ?_).trans p.zero))
  · exact p.map (taste _) _
  · intro i
    exact taste_lift
      ((d.due_carried hξ i).joint.comp (f := fun v : Recipe × Joint => (v.1,leeward v.2))
        (LiftsOn.id.fst.pair (lee_lift.comp LiftsOn.id.snd fun _ _ => trivial))
        (fun _ h => ⟨h.1,trivial,hold_sub h.2.2⟩))
      ((wind_lift hξ b).comp LiftsOn.id.snd (fun _ h => ⟨trivial,hold_sub h.2.2⟩))
  · exact fun i _ v => d.due_ward hξ v i b

omit hξ in
lemma serve {T} (cargo : ∀ ξ q, Vol ξ → DialTier q ξ →
    ∃ w, Pulse.Cargo (Shade.plan q) (Shade.Q ξ) Beacon.pilot.width T w ∧
      Pulse.Delivers Dress.speed.ν (Shade.front ξ) Beacon.pilot.width (d.cash p ξ) w) :
    Serve T (d.cash p) where
  twist hz hz' k θ x _ := d.cash_twist p hz hz' k θ x
  arc hz θ _ hx := d.cash_arc p hz (hold_sub hx) θ
  force hz hq := {
    caller := ⟨d.cash_per p hz,p.smooth (d.pot_carried hz)⟩
    deck := d.cash_deck p hz
    invt := d.cash_invt p _ _
    symm := fun _ _ hx => d.cash_symm p hz hx _
    wall := fun _ _ hx => d.cash_wall p hz hx _
    smooth := ⟨d.res_per p hz,by rw [res_blend]; exact p.smooth (d.due_carried hz)⟩
    div := fun θ _ hx => d.res_div p hz hx θ
    phase := d.res_phase p hz
    cargo := cargo _ _ hz hq
  }

end Desk

end

/-!
# Prepayment, fulfillment

Put the mixed strokes in Wagons on the leg chart. Redeem the payment
using Paymaster. Then read the individual chord bars as waves.
Combine with the catalyst's mirror and chord identities to show
that the fee is indeed for those individual waves.
-/

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]
variable [DressBasic] [Spoke] [StrandTheory]

variable [Capsule] [StrandMore] [KmanTheory] [Pulse.GlyphTheory]
variable [ArcTheory] [ElemTheory] [Cal.ZoomTheory] [WAction.Theory]
variable [Capsule.Pin] [Channel.Theory]
variable [Capsule.Theory] [Capsule.OK]
variable [GenericTheory] [IntegrationTheory] [TorusTheory] [KBridgeTheory] [Lab.DetuneTheory]
variable [TransferTheory] [FilterTheory]
variable {σ : Bool} {ξ : Dial} {R : Recipe} {θ : Phase} {x : X}

attribute [local irreducible] Purse.mix

section
/-! ## Weak pivot for wagons

At this interface we don't even assume orthogonality of the
dial pivot; the slight perturbation is enough.
-/

open Screen.Pulse Echo
variable {p : ℝ} (hξ : Vol ξ) (hp : DialTier p ξ)

abbrev axis (Q : KMat 3 3) (φ : K) (n : KS2) := (Q * turntable φ * Qᵀ) *ᵥ n.1

lemma table_price (φ) : Price 0 (turntable φ) := by
  apply price_matrix_iff.mpr
  intro i j
  fin_cases i <;> fin_cases j
  · exact Price.cos _
  · exact (Price.sin _).neg
  · exact Price.zero
  · exact Price.sin _
  · exact Price.cos _
  all_goals first | exact Price.zero | exact Price.one

lemma table_hol : Hol turntable (disc 0 0) := by
  refine hol_pi_iff.mpr fun i => hol_pi_iff.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · exact hol_cos _
  · exact (hol_sin _).neg
  · exact Hol.const _
  · exact hol_sin _
  · exact hol_cos _
  all_goals exact Hol.const _

lemma tri_cost : Price 0 Lens.tri := by zprice [Spoke.tri_price]

include hξ

lemma pivot_close (φ n) : High Beacon.pilot.width
    (axis (Shade.Q ξ) φ n - (yaw Lens.tri φ n).val) := by
  let Q := Shade.Q ξ
  let T := Lens.tri
  have h : High Beacon.pilot.width (Q - T) :=
    (Spoke.tablet hξ).pivot.high (w_range.2.trans (by price []))
  have t : Price 0 T := tri_cost
  have q : Price 0 Q := by zprice [h,w_pos,t]
  rw [axis,yaw_val Spoke.tri, ← Matrix.sub_mulVec]
  rw [show Q * turntable φ * Qᵀ - T * turntable φ * Tᵀ =
      (Q - T) * turntable φ * Qᵀ + T * turntable φ * (Q - T)ᵀ by
        rw [sub_mul,sub_mul,Matrix.transpose_sub,mul_sub]; abel]
  zprice [table_price φ,h,q,t,exactPrice_ksph_val n]

lemma pivot_size (φ n) : ExactPrice 0 (axis (Shade.Q ξ) φ n) := by
  zprice [pivot_close hξ φ n,w_pos, exactPrice_ksph_val (yaw Lens.tri φ n)]

lemma pivot_move (φ n) :
    yaw (Shade.Q ξ) φ n ∈ kBall Beacon.pilot.width (yaw Lens.tri φ n) := by
  have h := (tightZ_toSph 2).mapsTo w_pos.le _ (exactPrice_ksph_val (yaw Lens.tri φ n))
  rw [KSph.toSph_val_self] at h
  exact h (pivot_close hξ φ n)

omit hξ in
lemma yaw_arc (Q : KMat 3 3) (h : ∀ φ n, ExactPrice 0 (axis Q φ n))
    {φ : K → K} (a : Arc φ) (b : Set.MapsTo φ delta (disc 0 0))
    {n : K → KS2} (c : Arc n) :
    Arc (fun t => yaw Q (φ t) (n t)) :=
  ((((Arc.const Q).mul (table_hol a b)).mul (.const Qᵀ)).bilinear
    (show Arc (fun t => (n t).val) from c) (Matrix.mulVecBilin ..)).toSph (fun _ _ => h ..)

def align (ξ : Dial) (φ : K) (n : KS2) :=
  yaw Lens.tri (-φ) (yaw (Shade.Q ξ) φ n)

omit hξ in
lemma aligned (φ n) : yaw Lens.tri φ (align ξ φ n) = yaw (Shade.Q ξ) φ n := by
  rw [align, ← yaw_add Spoke.tri,add_neg_cancel,yaw_zero Spoke.tri]

lemma align_move (φ n) : align ξ φ n ∈ kBall Beacon.pilot.width n := by
  have h := yaw_ball Spoke.tri w_pos.le (φ := -φ) mem_kBall (pivot_move hξ φ n)
  rwa [← yaw_add Spoke.tri, neg_add_cancel,yaw_zero Spoke.tri] at h

lemma align_arc {φ : K → K} (a : Arc φ) (b : Set.MapsTo φ delta (disc 0 0))
    {n : K → KS2} (c : Arc n) : Arc (fun t => align ξ (φ t) (n t)) := by
  refine yaw_arc _ ?_ a.neg ?_ (yaw_arc _ (pivot_size hξ) a b c)
  · intro φ n; rw [axis, ← yaw_val Spoke.tri]; exact exactPrice_ksph_val _
  · simpa [Set.MapsTo,mem_disc] using b

include hp

lemma glyph_align {σ} {f : Rail M}
    (h : Glyph (Shade.plan p) Lens.tri Beacon.pilot.width σ f) :
    Glyph (Shade.plan p) (Shade.Q ξ) Beacon.pilot.width σ f := by
  refine { h with near_hol := ?_ }
  intro q hq θ χ hc n z g hz
  have k := (glyph_ok hξ hp).nonneg
  have a := align_arc hξ g.snd.fst
    (fun _ u => kBall_anti k (hz u).2.1) g.snd.snd
  exact (h.near_hol q hq θ χ hc n (g.fst.pair (g.snd.fst.pair a))
    (fun _ u => ⟨(hz u).1,(hz u).2.1,kBall_trans (align_move hξ ..) (hz u).2.2⟩)).congr
      (fun t _ => congrArg (f q θ (z t).1) (aligned ..))

end

/-! ## Wagon profile -/
open Screen.Pulse
abbrev deckSet := onboard (lane Beacon.pilot.width)

namespace Desk
variable (d : Desk)

def plain (σ : Bool) (ξ : Dial) (R : Recipe) :=
  stow σ true ξ (d.heat σ ξ R)

def car (σ : Bool) (ξ : Dial) (i : Bool) (R : Recipe) : Rail M :=
  fun q θ χ n => flip i (d.plain σ ξ R q θ χ (antipode i n))

section
variable {t : ℝ} (hξ : Vol ξ) (ht : DialTier t ξ)
include hξ ht

lemma side_glyph {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : Cell A} (h : Strung σ true f) (i) :
    Glyph (Shade.plan t) Lens.tri Beacon.pilot.width (way σ)
      (fun q θ χ n => f ξ θ (pack σ true ξ q θ χ (antipode i n))) := by
  have k := h.glyph ξ hξ t ht
  cases i
  · exact k
  · exact k.antipode (glyph_ok hξ ht)

lemma car_glyph (hR : R ∈ Boll) (σ i) :
    Glyph (Shade.plan t) Lens.tri Beacon.pilot.width (way σ) (d.car σ ξ i R) :=
  (side_glyph hξ ht ((d.heat_thread σ).strung hR) i).linear (glyph_ok hξ ht) (flip i)

lemma car_joint (σ i) :
    LiftsOn (fun u => (d.car σ ξ i u.1).eval u.2) (Boll ×ˢ deckSet) :=
  ((LiftsOn.coord_iff.mpr ((d.heat_thread σ).lifts hξ)).comp
    (LiftsOn.id.fst.pair (LiftsOn.id.snd.snd.fst.pair
      ((side_glyph hξ ht (σ := σ) Strung.event i).lifts.comp LiftsOn.id.snd
        (fun _ h => h.2))))
    (fun _ h => ⟨h.1,StrandTheory.pack_rect _ _ _ _ _ _ _ h.2.1 h.2.2⟩)).linear (flip i)

omit ht in
lemma car_due (hR : R ∈ Boll) (σ i) :
    Pulse.Due (lane Beacon.pilot.width) d.fee (d.car σ ξ i R) :=
  fun _ q _ _ x _ => flip_price _ _ ((d.heat_thread σ).cost _ hξ _ hR _ _
    (StrandTheory.pack_rect _ _ _ _ _ _ _ q x))

omit ht in
lemma car_off (hR : R ∈ Boll) (σ i) {q} (hq : Price 0 q) (h : 1 < |q|)
    {χ} (hχ : χ ∈ lane Beacon.pilot.width) (θ n) :
    d.car σ ξ i R q θ χ n = 0 := by
  rw [car, plain, stow, d.heat_off hξ hR (StrandTheory.pack_rect _ _ _ _ _ _ _ hq hχ)
    (by rwa [StrandTheory.off_pack _ _ _ _ _ _ _ hχ]),map_zero]

end

variable {L E : Type} [Reps L E] {μ : MeasureZ L} [μ.Finite]
variable (p : Purse μ)

def freight (σ : Bool) (ξ : Dial) : Rail M :=
  fun q θ χ n => p.mix (fun i r => d.car σ ξ i r q θ χ n)

def wag (ξ : Dial) : Wagon :=
  fun dir q θ χ n => (rho χ)^2 • d.freight p
    (match dir with | .plus => true | .minus => false) ξ q θ χ n

lemma wag_way (ξ σ q θ χ n) :
    d.wag p ξ (way σ) q θ χ n = (rho χ)^2 • d.freight p σ ξ q θ χ n := by cases σ <;> rfl

lemma reach_way : Function.Surjective way
  | .plus => ⟨true,rfl⟩
  | .minus => ⟨false,rfl⟩

lemma cargo {t} (hξ : Vol ξ) (ht : DialTier t ξ) {m u T}
    (hm : Price m μ.mass) (hc : ∀ l ∈ μ.set, Price u (p.cost l))
    (hT : T ≤ m + (u + d.fee)) :
    Cargo (Shade.plan t) (Shade.Q ξ) Beacon.pilot.width T (d.wag p ξ) := by
  let f σ q θ χ n i r := d.car σ ξ i r q θ χ n
  let part σ l : Rail M := fun q θ χ n => p.weigh (f σ q θ χ n) l
  have eq (σ) : d.wag p ξ (way σ) = fun q θ χ n =>
      (rho χ * rho χ) • (∫ᶻ l, part σ l q θ χ n ∂μ) := by
    funext q θ χ n; rw [wag_way,pow_two,freight,Purse.mix]
  have ok := glyph_ok hξ ht
  have j (σ) : LiftsOn (fun a => (part σ a.1).eval a.2) (μ.set ×ˢ deckSet) :=
    p.weigh_joint (F := fun a i r => (d.car σ ξ i r).eval a) (d.car_joint hξ ht σ)
  have k (σ l) (hl : l ∈ μ.set) :
      Pulse.Due (lane Beacon.pilot.width) (u + d.fee) (part σ l) :=
    fun q hq θ χ hx n =>
      let b i := d.car_due hξ (p.mem l hl) σ i q hq θ χ hx n
      (hc l hl).smul ((b false).add (b true))

  constructor
  · rintro dir
    obtain ⟨σ,rfl⟩ := reach_way dir
    rw [eq]
    refine glyph_align hξ ht (((Glyph.rho_val ok).mul (Glyph.rho_val ok) ok).smul
      (Glyph.integralZ ok ?_ (j σ) (k σ)) ok)
    intro l hl
    have b := d.car_glyph hξ ht (p.mem l hl) σ
    exact (Glyph.const ok (p.cost l)).smul ((b false).add (b true) ok) ok
  · intro dir
    obtain ⟨σ,rfl⟩ := reach_way dir
    rw [eq]
    intro q hq θ χ hx n
    have r := lane_afloat w_pos.le hx
    have z : Price 0 (rho χ * rho χ) := by zprice [r.price,val_rho r.sector]
    rw [← zero_add T]
    exact z.smul ((price_integralZ_finite hm ((j σ).comp
      (LiftsOn.id.pair (.const (q,θ,χ,n))) (fun _ v => ⟨v,hq,hx⟩))
      (fun l hl => k σ l hl q hq θ χ hx n)).mono hT)
  · refine ⟨1,.one,?_⟩
    intro dir q hq h θ χ hx n
    obtain ⟨σ,rfl⟩ := reach_way dir
    have e : d.freight p σ ξ q θ χ n = 0 :=
      (p.cong (fun i _ v => d.car_off hξ v σ i hq h hx θ n)).trans p.zero
    rw [wag_way,e,smul_zero]

def dues (σ ξ θ x) := p.mix (fun i r => (d.feeLeg σ).ride i none ξ r θ x)

lemma dues_add (ξ θ x) :
    Lab.stamp Dress.speed.ν (d.cash p ξ) θ x =
      d.dues p true ξ θ x + d.dues p false ξ θ x := by
  rw [cash_stamp]; exact p.add _ _

variable (hξ : Vol ξ)
include hξ

lemma arrives_frame {t χ m} (g : Frame σ t χ m) (θ n) :
    arrives (Shade.front ξ) (way σ) (d.wag p ξ (way σ))
      (θ + tab m) (t-m*K.pi) χ n =
    rho χ ^ 2 • d.dues p σ ξ θ (pt t χ n) := by
  let q := faceQ σ ξ θ t χ m n
  classical
  change (if Price 0 q then d.wag p ξ (way σ) q (θ + tab m) χ n else 0) = _
  by_cases h : Price 0 q
  · rw [ite_eq_left h,wag_way]
    refine congrArg (_ • ·) (p.cong (fun i r _ => ?_))
    rw [Skein.hit _ hξ ((g.sees hξ i θ n).mpr h),g.pack hξ]; rfl
  · have e : d.dues p σ ξ θ (pt t χ n) = 0 :=
      (p.cong (fun i r _ => (d.feeLeg σ).miss (g.blank hξ i h) r)).trans p.zero
    rw [ite_eq_right h,e,smul_zero]

lemma delivery : Delivers Dress.speed.ν (Shade.front ξ) Beacon.pilot.width (d.cash p ξ)
    (d.wag p ξ) where
  center θ t χ n hx ht := by
    have a σ := d.arrives_frame p hξ (center_frame σ hx ht) θ n
    rw [dues_add,smul_add]
    simpa only [zero_mul,sub_zero, tab_zero,add_zero] using!
      congrArg₂ (· + ·) (a true).symm (a false).symm
  wall θ t χ n hx ht := by
    have a σ := d.arrives_frame p hξ (wall_frame σ hx ht) θ n
    rw [dues_add,smul_add]
    simpa [delay,tab, ← add_assoc] using! congrArg₂ (· + ·) (a true).symm (a false).symm

end Desk

lemma Desk.pay [Paymaster] (d : Desk) {L E : Type} [Reps L E] {μ : MeasureZ L} [μ.Finite]
    (p : Purse μ) {m u T}
    (hm : Price m μ.mass) (hc : ∀ l ∈ μ.set, Price u (p.cost l))
    (hT : T ≤ m + (u + d.fee)) (lo : 2 * (s 930 : ℝ) ≤ T) :
    ∃ z v, PayG T (d.cash p) z v :=
  Paymaster.pay lo (d.serve p (fun _ _ h k => ⟨_,d.cargo p h k hm hc hT,d.delivery p h⟩))

/-! ## Catalyst table -/

open Slices (reverse Visits)
open Classical

abbrev tag (l : Label K) := l.slot.copyNum
abbrev day (l : Label K) := l.slot.chord

lemma tag_lifts : Lifts tag := LiftsOn.id.fst.snd.snd.snd.snd
lemma day_lifts : Lifts day := LiftsOn.id.fst.fst.snd.fst

lemma rev_zero {l} (h : tag l = 0) : reverse l = false := by
  change l.slot.copyNum = 0 at h; simp [Slices.reverse,h]
lemma rev_one {l} (h : tag l = 1) : reverse l = true := by
  change l.slot.copyNum = 1 at h; simp [Slices.reverse,h]

structure Table extends Desk where
  k : ℕ
  large : 1000 * (C + 3) ≤ k
  deep : 2 * (s 930 : ℝ) ≤ J
  sign : K
  square : sign ^ 2 = 1
  c : Catalyst K
  kit : c.Kit Dress.D J
  bal : c.Balance Dress.D J

namespace Table
open scoped KArith

variable (t : Table)

abbrev book := Slices.grid t.c
abbrev raw := t.c.recipeOf t.J
abbrev ask := Slices.recipe t.c t.J
abbrev tax := t.c.bill t.J t.k
abbrev wt := Slices.weight t.c t.J t.k t.sign

private theorem finite : t.book.Finite := IntegrationTheory.finite_gridBoxZ ..

def cut (j a : K) (l : Label K) :=
  if day l = j ∧ tag l = a then t.tax l else 0

def minimum : ℝ := 0.99 * t.k * t.J
def paid : ℝ := 1.94 * t.k * t.J

lemma stake_le (i) : t.minimum ≤ t.J * (stake t.k i + 1 - τG) := by
  rw [minimum,mul_comm t.J]
  gcongr
  · exact t.Jpos.le
  · linarith [le_stake t.k i]

lemma margins :
    2 * (s 930 : ℝ) ≤ t.paid ∧
    t.paid ≤ -(t.J / 500) + (2 * t.minimum + t.fee) ∧
    0.985 * t.k * t.J ≤ t.minimum + -t.C*t.J ∧
    1.97 * t.k * t.J ≤ 2 * t.minimum + -t.C*t.J := by
  rw [paid, minimum, Desk.fee, Desk.rate]
  have m := mul_le_mul_of_nonneg_right t.large t.Jpos.le
  have k := mul_pos t.hC t.Jpos
  refine ⟨t.deep.trans ?_,?_,?_,?_⟩ <;> linarith [t.Jpos]

variable {l : Label K}

lemma pm_weight (l) :
    t.wt l = t.c.labelWeight t.J t.k l ∨ t.wt l = -t.c.labelWeight t.J t.k l := by
  rw [wt,Slices.weight]
  cases reverse l
  · left; exact one_smul _ _
  rw [Bool.cond_true]
  rcases sq_eq_one_iff.mp t.square with h|h
  · left; rw [h,one_smul]
  · right; rw [h,neg_smul,one_smul]

lemma norm_weight (l) : (t.wt l).normSq = t.tax l := by
  rcases t.pm_weight l with h|h
  · rw [h]; rfl
  rw [h,KC.normSq_neg]; rfl

section
variable (hl : l ∈ t.book.set)
include hl

lemma copy : tag l = 0 ∨ tag l = 1 :=
  (t.kit.label hl).slotFacts.copy

lemma chord : day l ∈ chords :=
  (t.kit.label hl).slotFacts.chord

lemma day_int : IntK (day l) :=
  (mem_chords.mp (t.chord hl)).1

lemma tag_int : IntK (tag l) := by
  rcases t.copy hl with h|h <;> rw [h]
  · exact .zero
  · exact .one

lemma asks : t.ask l ∈ Boll := by
  have a := t.bal.mem l hl
  rw [ask,Slices.recipe]
  cases reverse l
  · exact a
  · exact Recipe.turn_mem a

lemma price_weight : Price t.minimum (t.wt l) := by
  have h := ((t.kit.label hl).weight t.k).mono (t.stake_le _)
  rcases t.pm_weight l with a|a <;> rw [a]
  · exact h
  · exact h.neg

lemma price_tax : Price (2*t.minimum) (t.tax l) :=
  (t.bal.bill_price t.k _ hl).mono (mul_le_mul_of_nonneg_left (t.stake_le _) (by norm_num))

lemma price_cut (j a) : Price (2*t.minimum) (t.cut j a l) := by
  rw [cut]
  split
  · exact t.price_tax hl
  · exact .zero

end

lemma change_lift {A B L E : Type} [Reps A B] [Reps L E] {s : Set L}
    {g : L → Label K} (hg : LiftsOn g s) (m : Set.MapsTo g s t.book.set)
    {f : Bool → L → A} (h : ∀ i, LiftsOn (f i) s) :
    LiftsOn (fun x => f (reverse (g x)) x) s := by
  refine lift_equal (tag_lifts.comp hg (fun _ _ => trivial)) (LiftsOn.const 0)
    (fun _ hx => (t.tag_int (m hx)).sub .zero) ?_ ?_
  · exact ((h false).mono (fun _ v => v.1)).congr (fun _ v => by rw [rev_zero v.2])
  · exact ((h true).mono (fun _ v => v.1)).congr
      (fun _ v => by rw [rev_one ((t.copy (m v.1)).resolve_left v.2)])

lemma asks_lift : LiftsOn t.ask t.book.set := by
  refine t.change_lift (f := fun i l => bif i then (t.raw l).turn else t.raw l)
    LiftsOn.id (fun _ h => h) ?_
  have h := t.bal.recipe
  rintro (_|_)
  · exact h
  · exact (h.fst.fst.pair h.fst.snd.neg).pair h.snd

lemma weight_lift : LiftsOn t.wt t.book.set :=
  t.change_lift LiftsOn.id (fun _ h => h)
    (fun i => (LiftsOn.const (bif i then t.sign else 1)).smul (t.kit.weight _))

lemma cut_lift : LiftsOn (t.cut 0 0) t.book.set := by
  refine lift_equal (day_lifts.mono (Set.subset_univ _)) (LiftsOn.const 0)
    (fun _ v => (t.day_int v).sub .zero) ?_ ?_
  · refine lift_equal (tag_lifts.mono (Set.subset_univ _)) (LiftsOn.const 0)
      (fun _ v => (t.tag_int v.1).sub .zero) ?_ ?_
    · exact ((t.bal.bill_lifts t.k).mono (fun _ v => v.1.1)).congr
        (fun _ v => (ite_eq_left (And.intro v.1.2 v.2)).symm)
    · exact (LiftsOn.const 0).congr (fun _ v => (ite_eq_right (fun h => v.2 h.2)).symm)
  · exact (LiftsOn.const 0).congr (fun _ v => (ite_eq_right (fun h => v.2 h.1)).symm)

lemma day_clips : Clips bar t.book.set :=
  .inr ⟨_,day_lifts.mono (Set.subset_univ _),fun _ v => ⟨rfl,t.day_int v⟩⟩

def purse : Purse t.book :=
  ⟨t.raw,t.cut 0 0,t.bal.mem,t.bal.recipe,t.cut_lift⟩

lemma pay [Paymaster] : ∃ ξ v, PayG t.paid (t.cash t.purse) ξ v :=
  letI := t.finite
  t.toDesk.pay _ t.kit.labels_mass (fun _ a => t.price_cut a 0 0)
    t.margins.2.1 t.margins.1

/-! ## The bar identity

Average each leg independently on the day that matters there;
then its full ride reduces to the single chord bar. -/

abbrev toll (h : Recipe → M) := t.c.toll Dress.D t.J t.k h

lemma tabulate {h : Bool → Recipe → M}
    (hl : ∀ i, LiftsOn (h i) Boll)
    (hh : ∀ i r, r ∈ Boll → Hol (h i) (disc 0 r)) {j} (hj : j ∈ chords) :
    t.purse.mix h =
      ∫ᶻ l, t.tax l • (if day l = j then h (reverse l) (t.ask l) else 0) ∂t.book := by
  have z : (0 : K) = 0 ∨ (0 : K) = 1 := .inl rfl
  calc
    _ = t.toll (h false) 0 0 + t.toll (h true) 0 0 := by
      rw [toll,toll,Catalyst.toll,Catalyst.toll, ← integralZ_add, Purse.mix]
      exact integralZ_congr' (fun _ _ => smul_add ..)
    _ = t.toll (h false) j 0 + t.toll (h true ∘ Recipe.turn) j 1 :=
      congrArg₂ _ (t.bal.switch _ (hl _) (hh _) chord_zero hj z z)
        ((t.bal.switch _ (hl _) (hh _) chord_zero hj z (.inr rfl)).trans
          (t.bal.turn _ (hl _) j 1).symm)

    _ = _ := by
      rw [toll,toll,Catalyst.toll,Catalyst.toll, ← integralZ_add]
      refine integralZ_congr' (fun l v => ?_)
      rw [ask,Slices.recipe]
      rcases t.copy v with g|g
      · rw [rev_zero g]
        unfold tag at g
        simp [day,g,smul_ite,ite_smul,tax]
      · rw [rev_one g]
        unfold tag at g
        simp [day,g,smul_ite,ite_smul,tax]

def fiber {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] {p}
    (ξ : Dial) (v : Skein A σ p) (l : Label K) : X → A :=
  v.ride (reverse l) (bar l) ξ (t.ask l) 0

def piece (σ ξ l x) := t.tax l • t.fiber ξ (t.feeLeg σ) l x

lemma bar_identity (hξ : Vol ξ) (hx : x ∈ apron) (σ) :
    t.dues t.purse σ ξ 0 x = ∫ᶻ l, t.piece σ ξ l x ∂t.book := by
  let v := t.feeLeg σ
  obtain ⟨m,a,b,c'⟩ := IntK.exists_floor (beat σ x + 1/2)
  have n : Near (beat σ x) m := ⟨a,abs_le.mpr ⟨by karith [b],by karith [c']⟩⟩
  refine (t.tabulate (h := fun i r => v.ride i none ξ r 0 x)
    (fun i => (v.joint hξ i).comp (f := fun r => (r,(0,x)))
      (LiftsOn.id.pair (.const (0,x)))
      (fun _ q => ⟨q,trivial,hx⟩))
    (fun i _ q => v.tune hξ q i none 0 x)
    (chord_mem (a.sub (delay_int σ)))).trans ?_
  unfold piece fiber bar Skein.ride
  simp only [play_bar hξ n, apply_ite, map_zero, day,v]

/-! ## Fields on the palette -/

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B]
variable {p : ℝ}

lemma field (hξ : Vol ξ) (v : Skein A σ p) : Slices.Field t.c p (t.fiber ξ v) where
  lift :=
    t.change_lift LiftsOn.id.fst (fun _ a => a.1)
      (fun i => v.lifts hξ i
        (t.day_clips.pull LiftsOn.id.fst (fun _ a => a.1))
        (t.asks_lift.comp LiftsOn.id.fst (fun _ a => a.1))
        (fun _ a => t.asks a.1)
        (.const 0) LiftsOn.id.snd (fun _ a => a.2))
  price _ h x _ := v.cost hξ (t.asks h) _ _ 0 x
  hol _ h x _ := hol_curry (v.hol hξ (t.asks h) _ _ 0 x)
  compact _ h := v.compact hξ (t.asks h) _ _ 0
  period _ h := v.long hξ (t.asks h) _ _ 0

lemma fiber_visit (hξ : Vol ξ) (v : Skein A σ p) (hl : l ∈ t.book.set)
    {j y} (h : Visits ξ l σ x j θ y) :
    t.fiber ξ v l x = v.twist (reverse l) (v.g ξ (t.ask l) θ y) :=
  congrArg _ (visits_play hξ (t.chord hl) h _)

lemma lost (v : Skein A σ p) (hl : l ∈ t.book.set)
    (h : ¬∃ j θ y, Visits ξ l σ x j θ y) : t.fiber ξ v l x = 0 :=
  v.miss (fun ⟨_,k⟩ => h (k.visits (t.chord hl))) _

end

def sheet (ξ : Dial) (u : X → M) : Slices where
  f := t.cash t.purse
  ξ := ξ
  v := u
  phase σ := t.fiber ξ (t.dial σ)
  geom σ l x := t.wt l • t.fiber ξ (t.amp σ) l x
  lift l x := t.tax l • t.fiber ξ (t.pad true) l x

variable (hξ : Vol ξ) (u : X → M)
include hξ

lemma geom_field (σ) :
    Slices.Field t.c (0.985 * t.k * t.J) ((t.sheet ξ u).geom σ) :=
  let g := t.field hξ (t.amp σ)
  ⟨(t.weight_lift.comp LiftsOn.id.fst (fun _ a => a.1)).smul g.lift,
    fun _ h _ k => ((t.price_weight h).smul (g.price _ h _ k)).mono t.margins.2.2.1,
    fun _ h _ k => (g.hol _ h _ k).linear (mult _),
    fun _ h _ k => (g.compact _ h _ k).linear (mult _),
    fun l h _ _ k _ v => congrArg (t.wt l • ·) (g.period _ h _ _ k _ v)⟩

lemma lift_field :
    Slices.Field t.c (1.97 * t.k * t.J) (t.sheet ξ u).lift :=
  let g := t.field hξ (t.pad true)
  ⟨((t.bal.bill_lifts _).comp LiftsOn.id.fst (fun _ a => a.1)).smul g.lift,
    fun _ h _ k => ((t.price_tax h).smul (g.price _ h _ k)).mono t.margins.2.2.2,
    fun _ h _ k => (Hol.const _).smul (g.hol _ h _ k),
    fun _ h _ k => (Hol.const _).smul (g.compact _ h _ k),
    fun l h _ _ k _ v => congrArg (t.tax l • ·) (g.period _ h _ _ k _ v)⟩

lemma bar_leg (hx : x ∈ apron) (hl : l ∈ t.book.set) (σ) :
    Leg kZ (central ξ)
      (bif σ then (t.sheet ξ u).lift l else 0)
      ((t.sheet ξ u).dg l σ) x (t.piece σ ξ l x) := by
  have e : (t.sheet ξ u).dg l σ =
      t.wt l • t.tone σ (reverse l) (bar l) ξ (t.ask l) 0 :=
    funext fun _ => smul_comm _ _ _
  have k := (t.ride_leg hξ (t.asks hl) hx σ (reverse l) (bar l) 0).scale (t.wt l)
  rw [t.norm_weight] at k
  rw [e]
  cases σ
  · rw [t.pad_false hξ,smul_zero] at k; exact k
  · exact k

lemma bar_charge (hx : x ∈ apron) (hl : l ∈ t.book.set) :
    t.piece true ξ l x + t.piece false ξ l x =
      dB kZ (central ξ) ((t.sheet ξ u).lift l) x +
        ∑ i, quad kZ (central ξ) ((t.sheet ξ u).dg l i) x := by
  rw [← (t.bar_leg hξ u hx hl true).eqn, ← (t.bar_leg hξ u hx hl false).eqn,
    Bool.cond_true,Bool.cond_false,(dB_slot ..).zero,zero_add,Fintype.sum_bool,add_assoc]

lemma owes (hx : x ∈ apron) :
    Lab.stamp Dress.speed.ν (t.cash t.purse ξ) 0 x = (t.sheet ξ u).owed t.c x := by
  have := t.finite
  rw [Desk.dues_add, t.bar_identity hξ hx,t.bar_identity hξ hx,
    ← integralZ_add]
  exact integralZ_congr' (fun _ h => t.bar_charge hξ u hx h)

lemma sample (hx : x ∈ apron) (hl : l ∈ t.book.set) (σ) :
    (t.sheet ξ u).Sample t.c t.w t.J t.k t.sign l σ x := by
  have h := t.bar_leg hξ u hx hl
  constructor
  · have g := of_eventually_nhdsZ (h σ).symm
    rw [Slices.dg] at g
    exact .ext fun i j => mul_left_cancel₀ (KC.wave_ne_zero _) (g.apply i j)
  · have g := of_eventually_nhdsZ (h true).hem.symm; exact g
  · exact (h σ).wave
  · intro j θ y hy ho
    refine (t.fiber_visit hξ (t.dial σ) hl hy).trans ?_
    change t.ph σ ξ (t.ask l) θ y = _
    change |off σ true ξ θ y| ≤ 2 at ho
    rw [Desk.ph,clip_one ho,one_mul]
    rfl
  · intro j θ y hy
    exact congrArg (t.wt l • ·) (t.fiber_visit hξ (t.amp σ) hl hy)
  · intro j θ y hy
    exact congrArg (t.tax l • ·) (t.fiber_visit hξ (t.pad true) hl hy)
  · contrapose!
    intro g
    exact (congrArg (t.wt l • ·) (t.lost (t.amp σ) hl
      (fun ⟨_,_,_,k⟩ => g _ _ _ k))).trans (smul_zero _)
  · contrapose!
    intro g
    exact (congrArg (t.tax l • ·) (t.lost (t.pad true) hl
      (fun ⟨_,_,_,k⟩ => g _ _ _ k))).trans (smul_zero _)

omit hξ in
lemma complete [Paymaster] :
    ∃ a : Slices, a.Good t.c t.w t.J t.k t.sign := by
  obtain ⟨ξ,u,k⟩ := t.pay
  exact ⟨t.sheet ξ u,k,
    fun _ h => t.owes k.vol u (shell_apron (shell_six h)),
    fun _ => t.field k.vol _,
    t.geom_field k.vol u,t.lift_field k.vol u,
    fun _ hl σ _ hx => t.sample k.vol u hx hl σ⟩

end Table

theorem output [Paymaster] [Catalyst.Theory] : Slices.Theory where
  pay C hC := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1000*(C+3)))]
      with k hk
    obtain ⟨z,hz⟩ := exists_price Dress.D
    filter_upwards [eventually_ge_atTop (2 * (s 930 : ℝ)),
      eventually_gt_atTop (s 840 : ℝ), eventually_ge_atTop (-z / σG)]
      with J deep large high w c sig eq good g bal
    let d : Desk := ⟨C,J,hC,large,w,good⟩
    have p := hz.mono (neg_le.mp ((div_le_iff₀ sigma_pos).mp high))
    exact Table.complete
      ⟨d,k,hk,deep,sig,eq,c,Catalyst.Theory.kit g d.Jpos p dint,bal⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Launch.Billing.output

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Billing
