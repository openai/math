module

public import OAI.Analysis.AsymptoticField.Pushforward
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Param
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.Analysis.AsymptoticField.SpacetimeDerivativeBounds
import OAI.Analysis.AsymptoticField.ChartIntegration
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.SpatialIntegral.Change


open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

-- Uniform model / dimension assumptions across each block.

open AsymptoticField Set
open scoped FastCol

variable [Scale]
variable {P : Type} {P₀ : ℕ → Type} [Model P P₀] [NormedAddCommGroup P] [NormedSpace 𝓡 P]
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

section
variable {U : Set P} {D K : Set (P × AsymptoticVector3)} {f g : P × AsymptoticVector3 → E}

namespace MovingDomain

/-- Regular family with compact support in the fibers, locally uniformly
(over compact parameter subsets). Includes presentable openness of domain and base. -/
structure Lading (U : Set P) (D : Set (P × AsymptoticVector3))
    (f : P × AsymptoticVector3 → E) : Prop where
  reg : RegularOn f D
  compact : ∃ K, Inlage U D K ∧ Inside D K f

theorem Inlage.lading (h : Inlage U D K) (hf : RegularOn f D) (hi : Inside D K f) :
    Lading U D f := ⟨hf, _, h, hi⟩

section
variable [ModelVectorSpace P P₀]

theorem collar {B : Set P} (ho : OpenRep U) (hb : KSet B) (hu : B ⊆ U) :
    ∃ Z, KSet Z ∧ B ⊆ interior Z ∧ Z ⊆ U := by
  obtain ⟨C, hc, h1, Z, hz, hcz, hzu⟩ := KSet.exists_mask hb hu ho
  refine ⟨_, hz, ?_, hzu⟩
  intro x hx
  have hc' := continuousOn_univ.mp hc.continuousOn
  exact interior_maximal hcz hc'.isOpen_support ((h1 x hx).trans_ne one_ne_zero)

theorem Inlage.relClosure (h : Inlage U D K) : Inlage U D (D ∩ closure K) where
  op_base := h.op_base
  op := h.op
  time := h.time
  sub := inter_subset_left
  inner := by
    intro B hb hu
    obtain ⟨Z, hz, hbz, hzu⟩ := collar h.op_base hb hu
    obtain ⟨C, hc, hkc, hcd⟩ := h.inner hz hzu
    refine ⟨C, hc, ?_, hcd⟩
    have ho : IsOpen (interior Z ×ˢ (univ : Set AsymptoticVector3)) :=
      isOpen_interior.prod isOpen_univ
    intro p hp
    have hc' := ho.inter_closure (show p ∈ _ ∩ closure K from
      ⟨⟨hbz hp.2.1, trivial⟩, hp.1.2⟩)
    exact closure_minimal (fun _ h => hkc ⟨h.2, interior_subset h.1.1, trivial⟩) hc.isClosed hc'

end

namespace Lading

theorem compact' [ModelVectorSpace P P₀] (h : Lading U D f) :
    ∃ K, Inlage U D K ∧ Inside D K f ∧ IsOpen (D \ K) := by
  obtain ⟨K, hk, hi⟩ := h.compact
  refine ⟨_, hk.relClosure, hi.weaken (subset_inter hk.sub subset_closure), ?_⟩
  simpa using hk.op.isOpen.sdiff (isClosed_closure (s := K))

theorem op (h : Lading U D f) : OpenRep D := by
  obtain ⟨_, hk, _⟩ := h.compact; exact hk.op

theorem op_base (h : Lading U D f) : OpenRep U := by
  obtain ⟨_, hk, _⟩ := h.compact; exact hk.op_base

theorem world (h : Lading U D f) : D ⊆ U ×ˢ univ := by
  obtain ⟨_, hk, _⟩ := h.compact; exact hk.world

variable [ModelVectorSpace P P₀] [ModelVectorSpace E E₀]

omit [ModelVectorSpace E E₀] in
theorem isOpen (h : Lading U D f) : IsOpen D := h.op.isOpen

omit [ModelVectorSpace P P₀] [ModelVectorSpace E E₀] in
theorem congr (h : Lading U D f) (he : EqOn g f D) : Lading U D g := by
  obtain ⟨_, hk, hi⟩ := h.compact
  exact hk.lading (h.reg.congr he) (hi.congr he)

section

omit [ModelVectorSpace P P₀]

theorem add (hf : Lading U D f) (hg : Lading U D g) :
    Lading U D (fun p => f p + g p) := by
  obtain ⟨_, hk, hi⟩ := hf.compact
  obtain ⟨_, hl, hj⟩ := hg.compact
  exact (hk.union hl).lading (hf.reg.add hg.reg)
    ((hi.weaken subset_union_left).add (hj.weaken subset_union_right))

theorem smul (h : Lading U D f) {a : P × AsymptoticVector3 → 𝓡} (ha : RegularOn a D) :
    Lading U D (fun p => a p • f p) := by
  obtain ⟨_, hk, hi⟩ := h.compact
  exact hk.lading (ha.smul h.reg) (hi.smul _)

theorem sub (hf : Lading U D f) (hg : Lading U D g) :
    Lading U D (fun p => f p - g p) := by
  simpa [sub_eq_add_neg] using hf.add (hg.smul (RegularOn.const (-1 : 𝓡)))

end

omit [ModelVectorSpace E E₀] in
theorem cd (h : Lading U D f) (v) : Lading U D (dirDerivWithin univ v f) := by
  obtain ⟨_, hk, hi, ho⟩ := h.compact'
  exact hk.lading (h.reg.cds_univ h.isOpen [v]) (hi.cd ho v)

omit [ModelVectorSpace E E₀] in
theorem cds (h : Lading U D f) (vs) : Lading U D (AsymptoticField.cds univ vs f) := by
  induction vs with
  | nil => exact h
  | cons _ _ ih => exact ih.cd _

theorem massDiv (h : Lading U D f)
    {L : P × AsymptoticVector3 → AsymptoticVector3} (hl : RegularOn L D) :
    Lading U D (massDiv L f) := by
  obtain ⟨_, hk, hi, ho⟩ := h.compact'
  exact hk.lading (hl.massDiv h.reg h.isOpen) (hi.massDiv ho)

theorem indicator (h : Lading U D f) : Lading U (U ×ˢ univ) (D.indicator f) := by
  obtain ⟨_, hk, hi⟩ := h.compact
  exact hk.full.lading (hk.reg_indicator h.reg hi) (hi.indicator.mono (subset_univ _))

theorem denPush (h : Lading U D f) {Y} (hy : Travel D Y) :
    Lading U (U ×ˢ univ) (denPush2 D Y f) := by
  obtain ⟨_, hk, hi⟩ := h.compact
  exact (hy.inlage_image hk).full.lading (hy.reg_denPush hk h.reg hi)
    ((hy.inside_denPush hi).mono (subset_univ _))

variable {Q : Type} {Q₀ : ℕ → Type} [Model Q Q₀] [NormedAddCommGroup Q] [NormedSpace 𝓡 Q]
    [ModelVectorSpace Q Q₀]

omit [ModelVectorSpace E E₀] in
theorem base (h : Lading U D f) {V : Set Q} {g : Q → P} (hv : OpenRep V)
    (hg : RegularOn g V) (hm : MapsTo g V U) :
    Lading V (V ×ˢ univ ∩ feed g ⁻¹' D) (fun p => f (feed g p)) := by
  obtain ⟨_, hk, hi⟩ := h.compact
  apply (hk.base hv hg.ni hm).lading
  · exact h.reg.comp (hg.feed.mono inter_subset_left) (fun _ hp => hp.2)
  · exact fun _ hp hn => ⟨hp.1, hi hp.2 hn⟩

variable {B : Set P} {t : P}

omit [ModelVectorSpace P P₀] in
theorem bound (h : Lading U D f) (hb : KSet B) (hu : B ⊆ U) :
    ∃ A, 0 < A ∧ ∀ p ∈ D, p.1 ∈ B → ‖f p‖ ≤ A := by
  obtain ⟨_, hk, hi⟩ := h.compact
  obtain ⟨C, hc, hkC, hCD⟩ := hk.inner hb hu
  obtain ⟨A, hA, g⟩ := (hc.image (h.reg.ni.mono hCD)).isBounded.exists_pos_norm_le
  refine ⟨A, hA, fun p hp ht => ?_⟩
  by_cases hn : f p = 0
  · simpa [hn] using hA.le
  exact g _ (mem_image_of_mem _ (hkC ⟨hi hp hn, ht, trivial⟩))

omit [ModelVectorSpace E E₀] in
theorem uniform (h : Lading U (U ×ˢ univ) f) (hb : KSet B) (hu : B ⊆ U) :
    UniformSupportOn f B := by
  obtain ⟨_, hk, hi⟩ := h.compact
  obtain ⟨C, hc, hkC, -⟩ := hk.inner hb hu
  obtain ⟨R, g⟩ := hc.isBounded.exists_norm_le
  refine ⟨R, fun t ht x hx => ?_⟩
  by_contra hn
  have w := g _ (hkC ⟨hi ⟨hu ht, trivial⟩ hn, ht, trivial⟩)
  exact hx.not_ge ((le_max_right ‖t‖ _).trans w)

omit [ModelVectorSpace E E₀] in
theorem bounded (h : Lading U (U ×ˢ univ) f) (ht : t ∈ U) :
    BoundedSupport (freeze f t) := by
  obtain ⟨R, g⟩ := h.uniform kSet_singleton (singleton_subset_iff.mpr ht)
  exact ⟨R, g t rfl⟩

omit [ModelVectorSpace P P₀] [ModelVectorSpace E E₀] in
theorem regFreeze (h : Lading U (U ×ˢ univ) f) (ht : t ∈ U) : Regular (freeze f t) :=
  (h.reg.freeze t).mono (fun _ _ => ⟨ht, trivial⟩)

omit [ModelVectorSpace E E₀] in
theorem cover (h : Lading U (U ×ˢ univ) f) :
    ∃ V : ℕ → Set P, U = ⋃ i, V i ∧ ∀ i, OpenRep (V i) ∧ V i ⊆ U ∧ UniformSupportOn f (V i) := by
  obtain ⟨V, C, e, k⟩ := OpenRep.cover h.op_base
  refine ⟨V, e, fun i => ?_⟩
  obtain ⟨hv, hc, s, b⟩ := k i
  obtain ⟨R, g⟩ := h.uniform hc b
  exact ⟨hv, s.trans b, R, fun t ht => g t (s ht)⟩

end Lading
end MovingDomain
open MovingDomain

variable [ModelVectorSpace P P₀] [ColFD P] [ModelVectorSpace E E₀] [ColFD E]

namespace MovingDomain

omit [ColFD E] in
theorem Lading.reg_integral (h : Lading U (U ×ˢ univ) f) :
    RegularOn (fun t => spaceIntegral (freeze f t)) U := by
  obtain ⟨V, e, g⟩ := h.cover
  rw [e]
  refine regularOn_iUnion (fun i => (g i).1) (fun i => ?_)
  obtain ⟨ho, hs, hu⟩ := g i
  exact RegOn.spaceIntegral_open (f := freeze f) (h.reg.mono (prod_mono hs .rfl)) hu ho.isOpen

omit [ColFD E] in
theorem Lading.cds_integral (h : Lading U (U ×ˢ univ) f) {t} (ht : t ∈ U) (vs : List P) :
    AsymptoticField.cds univ vs (fun t => spaceIntegral (freeze f t)) t =
      spaceIntegral (freeze (AsymptoticField.cds univ (vs.map (·, 0)) f) t) := by
  obtain ⟨V, e, g⟩ := h.cover
  obtain ⟨i, hi⟩ := mem_iUnion.mp (e ▸ ht)
  obtain ⟨ho, hs, hu⟩ := g i
  rw [RegOn.cds_spaceIntegral_open (f := freeze f) (h.reg.mono (prod_mono hs .rfl))
    hu ho.isOpen hi]
  exact congrArg spaceIntegral (funext fun _ =>
    (h.reg.regAt (h.isOpen.mem_nhds ⟨ht, trivial⟩)).cds_left vs)

end MovingDomain

/-! ## Moving operators -/

variable {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]
  [ModelVectorSpace F F₀] [ColFD F]

namespace MovingDomain

/-- Emit to physical space: push compact densities to physical space, operate. -/
def emitOp (T : (AsymptoticVector3 → E) → AsymptoticVector3 → F) (D : Set (P × AsymptoticVector3))
    (Y : P × AsymptoticVector3 → AsymptoticVector3)
      (f : P × AsymptoticVector3 → E) : P × AsymptoticVector3 → F :=
  NearlyInternal.cSpatial T (denPush2 D Y f)

/-- Evaluate emission on moving labels. -/
def pullOp (T : (AsymptoticVector3 → E) → AsymptoticVector3 → F) (D : Set (P × AsymptoticVector3))
    (Y : P × AsymptoticVector3 → AsymptoticVector3)
      (f : P × AsymptoticVector3 → E) (p : P × AsymptoticVector3) : F :=
  emitOp T D Y f (along Y p)

/-- Transport commutator for label field `L`:
`L·∂ (pullOp f) - pullOp (div (L ⊗ f))`. -/
def pullComm (T : (AsymptoticVector3 → E) → AsymptoticVector3 → F) (D : Set (P × AsymptoticVector3))
    (Y L : P × AsymptoticVector3 → AsymptoticVector3)
      (f : P × AsymptoticVector3 → E) (p : P × AsymptoticVector3) : F :=
  dirDerivWithin univ (0, L p) (pullOp T D Y f) p - pullOp T D Y (massDiv L f) p

omit [Model P P₀] [NormedAddCommGroup P] [NormedSpace 𝓡 P] [ModelVectorSpace P P₀] [ColFD P]
  [Model E E₀] [ModelVectorSpace E E₀] [ColFD E]
  [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F] [ModelVectorSpace F F₀] [ColFD F]

variable (T : (AsymptoticVector3 → E) → AsymptoticVector3 → F)
  (Y : P × AsymptoticVector3 → AsymptoticVector3) (f : P × AsymptoticVector3 → E)
    {Q : Type} {V : Set Q} (a : Q → P) {q : Q × AsymptoticVector3}

theorem emitOp_base (hq : q.1 ∈ V) :
    emitOp T (V ×ˢ univ ∩ feed a ⁻¹' D) (fun p => Y (feed a p)) (fun p => f (feed a p)) q =
      emitOp T D Y f (feed a q) :=
  congrArg (fun g => T g q.2) <| funext fun x =>
    denPush2_base Y f a (q := (q.1, x)) hq

end MovingDomain

namespace COp

variable {T : (AsymptoticVector3 → E) → AsymptoticVector3 → F}
  {Y : P × AsymptoticVector3 → AsymptoticVector3} {s : ℝ}

omit [ColFD E] [ColFD F] in
theorem reg_lading (hT : NearlyInternal.COp s T) (h : Lading U (U ×ˢ univ) f) :
    RegularOn (NearlyInternal.cSpatial T f) (U ×ˢ univ) := by
  obtain ⟨V, e, g⟩ := h.cover
  rw [e, iUnion_prod_const]
  refine regularOn_iUnion (fun i => (g i).1.prod .univ) (fun i => ?_)
  obtain ⟨ho, hs, hu⟩ := g i
  exact hT.regularOn_open ho.isOpen (h.reg.mono (prod_mono hs .rfl)) hu

omit [ColFD E] [ModelVectorSpace F F₀] [ColFD F] in
theorem cds_lading (hT : NearlyInternal.COp s T)
    (h : Lading U (U ×ˢ univ) f) {p : P × AsymptoticVector3}
    (hp : p.1 ∈ U) (vs) :
    AsymptoticField.cds univ vs (NearlyInternal.cSpatial T f) p =
      NearlyInternal.cSpatial T (AsymptoticField.cds univ vs f) p := by
  obtain ⟨V, e, g⟩ := h.cover
  obtain ⟨i, hi⟩ := mem_iUnion.mp (e ▸ hp)
  obtain ⟨ho, hs, hu⟩ := g i
  exact hT.cds_param_open ho.isOpen (h.reg.mono (prod_mono hs .rfl)) hu vs hi

omit [ColFD E] [ColFD F] in
theorem reg_emitOp (hT : NearlyInternal.COp s T) (hy : Travel D Y) (h : Lading U D f) :
    RegularOn (emitOp T D Y f) (U ×ˢ univ) :=
  COp.reg_lading hT (h.denPush hy)

omit [ColFD E] [ColFD F] in
theorem reg_pullOp (hT : NearlyInternal.COp s T) (hy : Travel D Y) (h : Lading U D f) :
    RegularOn (pullOp T D Y f) D :=
  (COp.reg_emitOp hT hy h).comp hy.reg_along (fun _ hp => ⟨(h.world hp).1, trivial⟩)

omit [ColFD E] [ModelVectorSpace F F₀] [ColFD F] in
theorem dirDerivWithin_emitOp (hT : NearlyInternal.COp s T)
    (hy : Travel D Y) (h : Lading U D f) {p : P × AsymptoticVector3}
    (hp : p.1 ∈ U) (d : P) (v : AsymptoticVector3) :
    AsymptoticField.dirDerivWithin univ (d, v) (emitOp T D Y f) p =
      emitOp T D Y (fun q => AsymptoticField.dirDerivWithin univ
        (d, 0) f q - massDiv (labelDrift Y d v) f q) p := by
  obtain ⟨_, hk, hi⟩ := h.compact
  refine (COp.cds_lading hT (h.denPush hy) hp [(d, v)]).trans ?_
  exact congrArg (fun g => T g p.2) <| funext fun x =>
    hy.dirDerivWithin_denPush (p := (p.1, x)) hk h.reg hi hp d v

variable {k : P × AsymptoticVector3 → E} {p : P × AsymptoticVector3}

omit [ColFD P] [ColFD E] [ModelVectorSpace F F₀] [ColFD F] in
theorem emit_sub (hT : NearlyInternal.COp s T) (hy : Travel D Y) (hf : Lading U D f)
    (hg : Lading U D g) (hp : p.1 ∈ U)
    (he : ∀ x, (p.1, x) ∈ D → k (p.1, x) = f (p.1, x) - g (p.1, x)) :
    emitOp T D Y k p = emitOp T D Y f p - emitOp T D Y g p := by
  have rf := hf.denPush hy
  have rg := hg.denPush hy
  refine Eq.trans ?_ <| congrFun (hT.sub (rf.regFreeze hp) (rg.regFreeze hp)
    (rf.bounded hp) (rg.bounded hp)) p.2
  refine congrArg (fun b => T b p.2) <| funext fun x => ?_
  change denPush2 D Y k (p.1, x) = denPush2 D Y f (p.1, x) - denPush2 D Y g (p.1, x)
  by_cases hx : (p.1, x) ∈ along Y '' D
  · obtain ⟨⟨t, z⟩, hw, e⟩ := hx
    have et : t = p.1 := congrArg Prod.fst e
    subst t
    rw [← e, hy.denPush_apply hw, hy.denPush_apply hw, hy.denPush_apply hw,
      he _ hw, smul_sub]
  · rw [denPush2_off hx, denPush2_off hx, denPush2_off hx, sub_self]

omit [ColFD E] [ColFD F] in
/-- Parameter variation formula. -/
theorem dirDerivWithin_pullOp (hT : NearlyInternal.COp s T) (hy : Travel D Y) (h : Lading U D f)
    (hp : p ∈ D) (d : P) :
    AsymptoticField.dirDerivWithin univ (d, 0) (pullOp T D Y f) p =
      pullOp T D Y (AsymptoticField.dirDerivWithin univ (d, 0) f) p +
        pullComm T D Y (labelDrift Y d 0) f p := by
  let L := labelDrift Y d 0
  have hae := (h.world hp).1
  have hae' : (along Y p).1 ∈ U := hae
  conv_lhs => rw [show (d, (0 : AsymptoticVector3)) =
    (d, -L p) + (0, L p) by simp, dirDerivWithin_add_dir]
  have he : AsymptoticField.dirDerivWithin univ (d, -L p) (pullOp T D Y f) p =
      pullOp T D Y (AsymptoticField.dirDerivWithin univ (d, 0) f) p -
        pullOp T D Y (massDiv L f) p := by
    have hr := (COp.reg_emitOp hT hy h).regAt ((h.op_base.isOpen.prod isOpen_univ).mem_nhds
      ⟨hae', trivial⟩)
    refine (hr.cdr.dirDerivWithin_comp
      (hy.reg_along.regAt (hy.nhds hp)).cdr (fun _ _ => trivial) _).trans ?_
    rw [hy.dirDerivWithin_labelDrift hp, COp.dirDerivWithin_emitOp hT hy h hae']
    exact COp.emit_sub hT hy (h.cd _) (h.massDiv (hy.reg_labelDrift _ _)) hae' (fun _ _ => rfl)
  rw [he, pullComm]
  exact sub_add_eq_add_sub .. |>.trans (add_sub_assoc ..)

end COp
end


namespace MovingDomain
open Filter Topology

variable {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]

/-- The physical operator with regularized integral kernel. -/
def rawOp (K : 𝓡 → AsymptoticVector3 → E → F) (d : 𝓡)
    (f : AsymptoticVector3 → E) (x : AsymptoticVector3) : F :=
  spaceIntegral fun y => K d (x - y) (f y)

/-- Regularized emission, computed on labels. -/
def emitRaw (K : 𝓡 → AsymptoticVector3 → E → F) (d : 𝓡)
    (D : Set (P × AsymptoticVector3)) (Y : P × AsymptoticVector3 → AsymptoticVector3)
    (f : P × AsymptoticVector3 → E) (p : P × AsymptoticVector3) : F :=
  spaceIntegral ((fibre D p.1).indicator fun y => K d (p.2 - Y (p.1, y)) (f (p.1, y)))

def pullRaw (K : 𝓡 → AsymptoticVector3 → E → F) (d : 𝓡)
    (D : Set (P × AsymptoticVector3)) (Y : P × AsymptoticVector3 → AsymptoticVector3)
    (f : P × AsymptoticVector3 → E) (p : P × AsymptoticVector3) : F :=
  emitRaw K d D Y f (along Y p)

/-- Uniform bound through two derivatives, in coordinate directions. -/
def ThroughTwo (f : AsymptoticVector3 → E) (A : ℝ) :=
  ∀ is : List (Fin 3), is.length ≤ 2 → ∀ y, ‖cds univ (is.map asymptoticUnitVec) f y‖ ≤ A

/-- The regularization estimates before requiring the operator's own
identities and family calculus. Useful for assembling vector operators from
scalar ones, when we don't need to verify the intermediate operators. -/
structure DoorProof.Draft (m : ℕ) (T : (AsymptoticVector3 → E) → AsymptoticVector3 → F)
    (K : 𝓡 → AsymptoticVector3 → E → F) : Prop where
  reg {d} (hd : 0 < d) : Regular (fun p : AsymptoticVector3 × E => K d p.1 p.2)
  linear {d} (hd : 0 < d) (x) : IsLinearMap 𝓡 (K d x)
  fare {d} (hd : 0 < d) {r} (hr : Keel r) {a A} (ha : Fare a A)
      {R} (hR : 0 < R) (hle : R ≤ max ‖r 0‖ ‖d‖) :
    Fare (fun t => K d (r t) (a t)) (A * R ^ m / R ^ 3)
  error {d} (hd : 0 < d) {f} (hr : Regular f) (hc : BoundedSupport f)
      {A} (hb : ThroughTwo f A) (x) :
    ‖rawOp K d f x - T f x‖ ≤ ‖d‖ ^ 2 * A

/-- Interface for regularization; `m` is the order of gain. -/
structure Door (m : ℕ) (T : (AsymptoticVector3 → E) → AsymptoticVector3 → F)
    (K : 𝓡 → AsymptoticVector3 → E → F) : Prop
    extends DoorProof.Draft m T K where
  op : NearlyInternal.COp m T

/-- Operator admitting a `Door`. -/
def CargoOp (m : ℕ) (T : (AsymptoticVector3 → E) → AsymptoticVector3 → F) : Prop :=
  ∃ K, Door m T K

variable {m : ℕ} {T : (AsymptoticVector3 → E) → AsymptoticVector3 → F}
  {K : 𝓡 → AsymptoticVector3 → E → F} {d : 𝓡}

theorem Door.cargo (h : Door m T K) : CargoOp m T := ⟨_, h⟩

theorem CargoOp.op (h : CargoOp m T) : NearlyInternal.COp m T := by
  obtain ⟨_, g⟩ := h
  exact g.op

variable [ModelVectorSpace P P₀] [ColFD P] [ModelVectorSpace E E₀] [ColFD E]
  [ModelVectorSpace F F₀] [ColFD F]
variable {U B : Set P} {D : Set (P × AsymptoticVector3)} {Y : P × AsymptoticVector3 →
  AsymptoticVector3} {f : P × AsymptoticVector3 → E} {x : P → AsymptoticVector3}

omit [ColFD P] [ColFD E] in
theorem Lading.throughTwo (h : Lading U (U ×ˢ univ) f) (hb : KSet B) (hs : B ⊆ U) :
    ∃ A, ∀ t ∈ B, ThroughTwo (freeze f t) A := by
  choose a ha hbound using fun is : List (Fin 3) =>
    (h.cds ((is.map asymptoticUnitVec).map (0, ·))).bound hb hs
  obtain ⟨A, hA⟩ := (finite_range
    (fun q : Σ n : Fin 3, List.Vector (Fin 3) n => a q.2.val)).bddAbove
  refine ⟨A, fun t ht is hi y => ?_⟩
  have hp : (t, y) ∈ U ×ˢ univ := ⟨hs ht, trivial⟩
  unfold freeze
  rw [(h.reg.regAt (h.isOpen.mem_nhds hp)).cds_right]
  exact (hbound is _ hp ht).trans (hA ⟨⟨⟨is.length, Nat.lt_succ_of_le hi⟩, is, rfl⟩, rfl⟩)

omit [ModelVectorSpace P P₀] [ColFD P] in
theorem Move.add_base (hu : OpenRep U) (hx : RegularOn x U) :
    Move (U ×ˢ univ) (fun p => x p.1 + p.2) := by
  refine Move.build (hu.prod .univ) ?_ ?_ ?_
  · have hf : RegularOn (fun p => x p.1) (U ×ˢ (univ : Set AsymptoticVector3)) :=
      hx.comp (f := Prod.fst) (by fun_prop) (fun _ hp => hp.1)
    exact hf.add (by fun_prop)
  · intro t y _ z _ he
    exact add_left_cancel (show x t + y = x t + z from he)
  · intro p _
    change (jacobianWithin univ (fun y => x p.1 + id y) p.2).det = _
    rw [jacobianWithin_const_add, jacobianWithin_id, Matrix.det_one]

omit [ModelVectorSpace E E₀] [ColFD E] [ColFD P] in
theorem Lading.translate (h : Lading U D f) (hx : RegularOn x U)
    (hp : ∀ p ∈ D, (p.1, x p.1 + p.2) ∈ D)
    (hn : ∀ p ∈ D, (p.1, -x p.1 + p.2) ∈ D) :
    Lading U D (fun p => f (p.1, x p.1 + p.2)) := by
  obtain ⟨K, hk, hi⟩ := h.compact
  have u := ((Move.add_base h.op_base hx).mono h.op h.world).toTravel
  have v := ((Move.add_base h.op_base hx.neg).mono h.op h.world).toTravel
  refine ⟨h.reg.comp u.reg_along (fun p pp => hp p pp), _,
    (v.inlage_image hk).left (image_subset_iff.mpr (fun p pp => hn p pp)) h.op hk.time, ?_⟩
  intro p pp ne
  exact ⟨_, hi (hp p pp) ne, Prod.ext rfl (neg_add_cancel_left _ _)⟩

namespace Door
variable (h : Door m T K)

include h

omit [ModelVectorSpace F F₀] [ColFD F] [ColFD P] [ColFD E] in
theorem tends_rawOp (hf : Lading U (U ×ˢ univ) f) (hb : KSet B) (hs : B ⊆ U) :
    TendstoUniformlyOn (fun d => NearlyInternal.cSpatial (rawOp K d) f) (NearlyInternal.cSpatial T f)
      (𝓝[>] 0) (B ×ˢ univ) := by
  obtain ⟨A, hA⟩ := hf.throughTwo hb hs
  refine Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => ?_)
  have hz : Tendsto (fun d : 𝓡 => ‖d‖ ^ 2 * A) (𝓝[>] 0) (𝓝 0) := by
    have i : Tendsto (fun d : 𝓡 => d) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using (i.norm.pow 2).mul_const A
  filter_upwards [self_mem_nhdsWithin, hz.eventually (gt_mem_nhds hε)] with d hd hlt p hp
  have ht := hs hp.1
  rw [dist_comm, dist_eq_norm]
  exact (h.error hd (hf.regFreeze ht) (hf.bounded ht) (hA _ hp.1) _).trans_lt hlt

omit [ColFD P] [ModelVectorSpace E E₀] [ColFD E] [ColFD F] in
theorem emitRaw_eq (hd : 0 < d) (hy : Travel D Y) (hf : Lading U D f) :
    emitRaw K d D Y f = emitOp (rawOp K d) D Y f := by
  obtain ⟨_, hk, hi⟩ := hf.compact
  funext p
  symm
  have r := ((RegularOn.const p.2).sub (hy.reg.freeze p.1)).prod (hf.reg.freeze p.1)
  have n := (RegularOn.comp (h.reg hd) r (fun _ _ => trivial)).ni
  exact (hy.slice p.1).spaceIntegral_test_denPush (f := freeze f p.1) (k := fun y => K d (p.2 - y))
    (hk.slice p.1) (fun y => (h.linear hd (p.2 - y)).map_smul) n (hi.slice p.1)

omit [ColFD F] [ColFD P] [ColFD E] in
/-- Uniform value convergence over all observers. -/
theorem tends_emitRaw (hy : Travel D Y) (hf : Lading U D f) (hb : KSet B) (hs : B ⊆ U) :
    TendstoUniformlyOn (fun d => emitRaw K d D Y f) (emitOp T D Y f)
      (𝓝[>] 0) (B ×ˢ univ) := by
  apply (h.tends_rawOp (hf.denPush hy) hb hs).congr
  filter_upwards [self_mem_nhdsWithin] with d hd
  rw [h.emitRaw_eq hd hy hf]
  exact fun _ _ => rfl

omit [ModelVectorSpace P P₀] [ColFD P] [ModelVectorSpace E E₀]
  [ColFD E] [ModelVectorSpace F F₀] [ColFD F] in
theorem kernel_lading (hd : 0 < d) (hf : Lading U D f)
    {r : P × AsymptoticVector3 → AsymptoticVector3} (hr : RegularOn r D) :
    Lading U D (fun p => K d (r p) (f p)) := by
  obtain ⟨_, hk, hi⟩ := hf.compact
  exact hk.lading (RegularOn.comp (h.reg hd) (hr.prod hf.reg) (fun _ _ => trivial))
    (hi.of_imp (fun p _ hz => by rw [hz]; exact (h.linear hd _).map_zero))

omit [ModelVectorSpace P P₀] [ColFD P] [ModelVectorSpace E E₀]
  [ColFD E] [ModelVectorSpace F F₀] [ColFD F] in
private theorem rawLading (hd : 0 < d) (hf : Lading U (U ×ˢ univ) f) (v : AsymptoticVector3) :
    Lading U (U ×ˢ univ) (fun p => K d (v - p.2) (f p)) :=
  h.kernel_lading hd hf (by fun_prop)

omit [ModelVectorSpace E E₀] [ColFD F] in
private theorem raw_cds (hd : 0 < d) (hf : Lading U (U ×ˢ univ) f)
    {t} (ht : t ∈ U) (vs) :
    cds univ vs (fun t => rawOp K d (freeze f t) 0) t =
      rawOp K d (freeze (cds univ (vs.map (·, 0)) f) t) 0 := by
  have g := h.rawLading hd hf 0
  refine (g.cds_integral ht vs).trans (congrArg spaceIntegral (funext fun y => ?_))
  have hn := hf.isOpen.mem_nhds (show (t, y) ∈ U ×ˢ univ from ⟨ht, trivial⟩)
  unfold freeze
  rw [← (g.reg.regAt hn).cds_left vs, ← (hf.reg.regAt hn).cds_left vs]
  let L := (IsLinearMap.mk' _ (h.linear hd (0 - y))).toContinuousLinearMap
  have r := (hf.reg.regAt hn).comp (f := (·, y)) (by fun_prop)
  exact r.cdr.cds_clm L vs

omit [ColFD P] [ModelVectorSpace E E₀] [ColFD E] [ColFD F] in
private theorem raw_shift (hd : 0 < d) (hf : Lading U (U ×ˢ univ) f)
    {t} (ht : t ∈ U) (v : AsymptoticVector3) :
    rawOp K d (freeze f t) v = rawOp K d (fun y => f (t, v + y)) 0 := by
  have g := h.rawLading hd hf v
  have s := Spaceable.mk (RegularOn.ni (g.regFreeze ht)) (g.bounded ht)
  refine (spaceIntegral_translate s v).symm.trans (congrArg spaceIntegral (funext fun y => ?_))
  simp [freeze]

omit [ColFD E] [ColFD F] in
theorem reg_observeRaw (hd : 0 < d) (hy : Travel D Y) (hf : Lading U D f) (hx : RegularOn x U) :
    RegularOn (fun t => emitRaw K d D Y f (t, x t)) U := by
  rw [h.emitRaw_eq hd hy hf]
  have a := hf.denPush hy
  have b := a.translate hx (fun _ hp => ⟨hp.1, trivial⟩) (fun _ hp => ⟨hp.1, trivial⟩)
  refine (h.rawLading hd b 0).reg_integral.congr ?_
  exact fun t ht => h.raw_shift hd a ht (x t)

omit [ColFD F] in
/-- Convergence with derivatives: translate the density so we always
observe at zero. The parameter derivatives then fall exclusively
on this family, still a `Lading`, and we can use value convergence.
-/
theorem tends_observeRaw (hy : Travel D Y) (hf : Lading U D f)
    (hx : RegularOn x U) (hb : KSet B) (hs : B ⊆ U) (vs) :
    TendstoUniformlyOn
      (fun d => cds univ vs (fun t => emitRaw K d D Y f (t, x t)))
      (cds univ vs (fun t => emitOp T D Y f (t, x t))) (𝓝[>] 0) B := by
  have a := hf.denPush hy
  have b := a.translate hx (fun _ hp => ⟨hp.1, trivial⟩) (fun _ hp => ⟨hp.1, trivial⟩)
  have g := ((h.tends_rawOp (b.cds (vs.map (·, 0))) hb hs).comp (·, 0)).mono
    (s' := B) (fun _ ht => ⟨ht, trivial⟩)
  refine (g.congr ?_).congr_right ?_
  · filter_upwards [self_mem_nhdsWithin] with d hd
    rw [h.emitRaw_eq hd hy hf]
    intro t ht
    refine (h.raw_cds hd b (hs ht) vs).symm.trans (cds_congr_nhds ?_ vs)
    filter_upwards [a.op_base.isOpen.mem_nhds (hs ht)] with u hu
    exact (h.raw_shift hd a hu (x u)).symm
  · intro t ht
    have l := ((COp.reg_lading h.op b).regAt (b.isOpen.mem_nhds
      (show (t, 0) ∈ U ×ˢ univ from ⟨hs ht, trivial⟩))).cds_left vs
    rw [COp.cds_lading h.op b (hs ht)] at l
    refine l.symm.trans (cds_congr_nhds ?_ vs)
    filter_upwards [a.op_base.isOpen.mem_nhds (hs ht)] with u hu
    have w := h.op.shift (a.regFreeze hu) (a.bounded hu) (x u) 0
    rw [add_zero] at w
    exact w

end Door
end MovingDomain
end AsymptoticField

end

end OAI.Analysis
