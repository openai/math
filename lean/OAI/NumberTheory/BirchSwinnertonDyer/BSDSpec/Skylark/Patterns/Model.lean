module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Patterns.Equality
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.SymUp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Graph


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD
open scoped ENNReal

namespace BSDSpec.Skylark.Patterns

open SharedCat Probe Stone Privacy

variable {S : Type} [SemilatticeInf S] {v : S → ℝ}
  {G : Type} [Group G] (A : Action v G)

structure Model where
  P : Probe.{0}
  B : P.Stone
  F : Fields (WithBot S) B
  cal : F.Calibrated (withQuiet v)
  symm : G →* B.Sym
  scale_eq (g) : ((symm g).relabel.scale : ℝ) = A.scale g
  maps (g s) : (symm g).Maps (F.alg s) (F.alg (A.withBot.iso g s))
  support (U : P.C) : ∃ d : Set S, d.Countable ∧
    ∀ f g, (∀ s ∈ d, A.iso f s ≤ A.iso g s) →
      ∃ a : (symm f).relabel.obj U ⟶ (symm g).relabel.obj U,
        ∀ (M : Type) (x : B.L U M), B.pull a ((symm g).act x) = (symm f).act x

structure Region where
  free : Set S
  ref : S
  ref_mem : ref ∈ free
  vol_ref : v ref = 1
  directed : DirectedOn (· ≤ ·) free
  inf {s t} : s ∈ free → t ∈ free → s ⊓ t ∈ free
  allowed : Subgroup G
  ordinary : Set G
  orbit {s} : s ∈ free → v s ≠ 0 → ∃ g ∈ allowed, A.iso g ref = s
  stable {g s} : g ∈ allowed → s ∈ free → A.iso g s ∈ free
  move {g} : g ∈ allowed → ref ≤ A.iso g ref →
    ∀ d : Set S, d.Countable →
      ∃ f ∈ ordinary, ∃ k ∈ ordinary, ∀ s ∈ d, s ≤ A.iso (f⁻¹*(g*k)) s

variable {A}

theorem Action.Best.finite_support {d} (hd : A.withBot.Best d)
    (U : hd.toLaw.realDim.probe.C) :
    let B := Site.stone hd.toLaw.realDim
    let p := hd.toSymLaw.symm
    ∃ D : Set S, D.Finite ∧
      ∀ f g, (∀ s ∈ D, A.iso f s ≤ A.iso g s) →
        ∃ a : (p f).relabel.obj U ⟶ (p g).relabel.obj U,
          ∀ (M : Type) (x : B.L U M), B.pull a ((p g).act x) = (p f).act x := by
  refine ⟨_, (Pattern.finite_support U).preimage WithBot.coe_injective.injOn,
    fun f g h => hd.toSymLaw.restriction f g U ?_⟩
  intro s hs
  induction s with
  | bot => exact le_rfl
  | coe s => exact WithBot.coe_le_coe.mpr (h s hs)

/-- Actual pattern model for any Pareto-extreme symmetric law. -/
@[instance_reducible]
def Action.Best.model {d} (hd : A.withBot.Best d) : Model A where
  P := hd.toLaw.realDim.probe
  B := Site.stone _
  F := Site.fields _
  cal := hd.toLaw.calibrated
  symm := hd.toSymLaw.symm
  scale_eq := hd.toSymLaw.scale_eq
  maps := hd.toSymLaw.maps_alg
  support U := let ⟨_,hh,h⟩ := hd.finite_support U; ⟨_,hh.countable,h⟩

namespace Model

variable (N : Model A)

abbrev q : N.B.Privacy := N.F.quiet

abbrev alg (s : S) := N.F.alg ↑s

theorem mono : Monotone N.alg :=
  fun _ _ h => N.F.mono (WithBot.coe_le_coe.mpr h)

theorem q_le (s) : N.q ≤ N.alg s := N.F.mono bot_le

theorem width (s) : (N.alg s).Width N.q (v s) := N.cal.width (s : WithBot S)

theorem inf (s t) : N.alg (s ⊓ t) = N.alg s ⊓ N.alg t :=
  N.cal.inf (↑s) (↑t)

theorem maps_alg (g : G) (s) : (N.symm g).Maps (N.alg s) (N.alg (A.iso g s)) :=
  N.maps g ↑s

theorem maps_q (g : G) : (N.symm g).Maps N.q N.q := N.maps g ⊥

theorem scale_coe (g : G) :
    ((N.symm g).relabel.scale : ℝ≥0∞) = ENNReal.ofReal (A.scale g) := by
  rw [← N.scale_eq,ENNReal.ofReal_coe_nnreal]

@[instance_reducible]
def symmUp : G →* N.B.up.Sym := (Sym.upScaleHom _ _).comp N.symm

theorem supportUp (U : N.P.up.C) :
    ∃ d : Set S, d.Countable ∧
    ∀ f g, (∀ s ∈ d, A.iso f s ≤ A.iso g s) →
      ∃ a : (N.symmUp f).relabel.obj U ⟶ (N.symmUp g).relabel.obj U,
        ∀ (M : Type) (x : N.B.up.L U M),
          N.B.up.pull a ((N.symmUp g).act x) = (N.symmUp f).act x := by
  choose d hd h using fun i => N.support (U i)
  refine ⟨_, Set.countable_iUnion hd, fun f g hfg => ?_⟩
  choose a ha using fun i => h i f g (fun s hs => hfg s (Set.mem_iUnion_of_mem i hs))
  refine ⟨Up.arrow a, fun M x => ?_⟩
  obtain ⟨y,hy⟩ := exists_rep x
  apply (((hy.act (N.symm g)).pull _).eq_iff (hy.act (N.symm f))).mpr
  filter_upwards [Up.run_arrow (U := (N.symmUp f).relabel.obj U)
    (V := (N.symmUp g).relabel.obj U) a] with i hi
  rw [hi,ha i]

@[instance_reducible]
def up : Model A where
  P := N.P.up
  B := N.B.up
  F := N.F.up
  cal := N.cal.up
  symm := N.symmUp
  scale_eq := N.scale_eq
  maps g s := (N.maps g s).up
  support := N.supportUp

variable (M : Type) [AddCommGroup M]

abbrev sub (g : G) : Subobject (N.q.W M) ≃o Subobject (N.q.W M) :=
  ((N.maps_q g).iso M).sub

abbrev W (s : S) : Subobject (N.q.W M) := N.F.sections M ↑s

variable {M}

@[simp] theorem sub_one (X) : N.sub M 1 X = X :=
  (Stone.Sym.action N.symm N.maps_q M).sub_one X

theorem sub_mul (f g : G) (X) : N.sub M (f*g) X = N.sub M f (N.sub M g X) :=
  (Stone.Sym.action N.symm N.maps_q M).sub_mul _ _ X

theorem esize_sub (g : G) (X) :
    esize (N.sub M g X) = ENNReal.ofReal (A.scale g) * esize X := by
  rw [sub,Relabel.Iso.esize_sub,N.scale_coe]

theorem sub_passes (g : G) (X) {U} (x : N.B.L U M) :
    Passes (N.sub M g X) ((N.symm g).act x) ↔ Passes X x :=
  Passes.act_iff (N.maps_q g)

theorem esize_eq_amount (H : Subobject (N.q.W M)) :
    esize H = N.q.amount (fun _ => Passes H) := by
  rw [esize_eq,← RAb.Part.bot_eq_zero,h_amount]
  rfl

theorem support_at (H : Subobject (N.q.W M)) {r} (hr : r < esize H) :
    ∃ d : Set S, d.Countable ∧
      ∀ g, (∀ s ∈ d, s ≤ A.iso g s) → r < esize (H ⊓ N.sub M g H) := by
  obtain ⟨U,x,hx,lt⟩ : ∃ (U : N.P.C) (x : N.B.L U M), Passes H x ∧ r < N.q.price x := by
    by_contra! h
    rw [esize_eq_amount] at hr
    exact hr.not_ge (amount_le _ h)
  obtain ⟨d,hd,h⟩ := N.support U
  refine ⟨d, hd, fun g hg => ?_⟩
  specialize h 1 g (fun s hs => by rw [A.one]; exact hg s hs)
  rw [map_one] at h
  obtain ⟨a,ha⟩ := h
  have hy := ((N.sub_passes g H x).mpr hx).pull a
  rw [ha] at hy
  rw [esize_eq_amount]
  exact lt.trans_le (price_le_amount _ (Passes.inf.mpr ⟨hx,hy⟩))

/-- Every finite-size subgroup has countable support: if the supporting
sensors enlarge, the subgroup enlarges. -/
theorem support_sub (H : Subobject (N.q.W M)) (hH : esize H ≠ ∞) :
    ∃ d : Set S, d.Countable ∧ ∀ g, (∀ s ∈ d, s ≤ A.iso g s) → H ≤ N.sub M g H := by
  choose d hd h using fun q : {q : ℚ // (Real.toNNReal q : ℝ≥0∞) < esize H} =>
    N.support_at H q.property
  refine ⟨_, Set.countable_iUnion hd, fun g hg => ?_⟩
  refine inf_eq_left.mp (eq_of_le_of_esize_le inf_le_left (le_of_not_gt fun lt => ?_)
    (ne_top_of_le_ne_top hH (esize_mono inf_le_left)))
  obtain ⟨q,-,q₁,q₂⟩ := ENNReal.lt_iff_exists_rat_btwn.mp lt
  exact q₁.not_gt (h ⟨q,q₂⟩ g (fun s hs => hg s (Set.mem_iUnion_of_mem _ hs)))

variable (M)

theorem W_mono : Monotone (N.W M) := fun _ _ h => group_mono (N.mono h)

theorem W_inf (s t) : N.W M (s ⊓ t) = N.W M s ⊓ N.W M t :=
  Fields.sections_inf N.cal M ↑s ↑t

theorem sub_W (g : G) (s) : N.sub M g (N.W M s) = N.W M (A.iso g s) :=
  (N.maps_q g).sub_group (N.maps_alg g s) _

theorem W_bot {s} (h : v s = 0) : N.W M s = ⊥ :=
  group_of_le ((N.width s).eq_zero_iff.mp h)

theorem esize_W [Finite M] (s) : esize (N.W M s) =
    ENNReal.ofReal (v s * Real.log (Nat.card M)) :=
  (N.width s).esize_group M

theorem finite_W [Finite M] (s) : esize (N.W M s) ≠ ∞ := by
  rw [esize_W]; exact ENNReal.ofReal_ne_top

include N in
theorem vol_nonneg (s) : 0 ≤ v s := (N.width s).nonneg

/-- An invariant subgroup at the reference sensor. -/
structure Seed [Finite M] (R : Region A) where
  base : Subobject (N.q.W M)
  le_base : base ≤ N.W M R.ref
  fixed {g} : g ∈ R.ordinary → N.sub M g base = base

namespace Seed

variable {N M} [Finite M] {R : Region A} (D : N.Seed M R)

theorem finite : esize D.base ≠ ∞ :=
  ne_top_of_le_ne_top (N.finite_W _ _) (esize_mono D.le_base)

/-- Key step: enlarging the reference sensor transports the subgroup
upwards. -/
theorem le_sub {g} (hg : g ∈ R.allowed) (hle : R.ref ≤ A.iso g R.ref) :
    D.base ≤ N.sub M g D.base := by
  obtain ⟨d,hd,h⟩ := N.support_sub _ D.finite
  obtain ⟨f,hf,k,hk,hfk⟩ := R.move hg hle d hd
  have e := (N.sub M f).monotone (h _ hfk)
  rwa [← N.sub_mul, mul_inv_cancel_left, N.sub_mul, D.fixed hf, D.fixed hk] at e

theorem sub_le_sub {f g} (hf : f ∈ R.allowed) (hg : g ∈ R.allowed)
    (hle : A.iso f R.ref ≤ A.iso g R.ref) :
    N.sub M f D.base ≤ N.sub M g D.base := by
  apply (N.sub M f⁻¹).le_iff_le.mp
  rw [← sub_mul,← sub_mul,inv_mul_cancel,sub_one]
  apply D.le_sub (R.allowed.mul_mem (R.allowed.inv_mem hf) hg)
  have h := (A.iso f⁻¹).monotone hle
  rwa [← A.mul,← A.mul,inv_mul_cancel,A.one] at h

def fiber (s : S) : Subobject (N.q.W M) :=
  ⨆ g ∈ R.allowed, ⨆ (_ : A.iso g R.ref ≤ s), N.sub M g D.base

theorem sub_le_fiber {g} (hg : g ∈ R.allowed) {s} (hs : A.iso g R.ref ≤ s) :
    N.sub M g D.base ≤ D.fiber s :=
  le_iSup_of_le g (le_iSup_of_le hg (le_iSup_of_le hs le_rfl))

theorem mono : Monotone D.fiber :=
  fun _ _ h => iSup_le fun _ => iSup_le fun hg => iSup_le fun hs =>
    D.sub_le_fiber hg (hs.trans h)

theorem le_W (s) : D.fiber s ≤ N.W M s :=
  iSup_le fun g => iSup_le fun _ => iSup_le fun hs =>
    ((N.sub M g).monotone D.le_base).trans ((N.sub_W ..).le.trans (N.W_mono _ hs))

theorem fiber_bot {s} (hs : v s = 0) : D.fiber s = ⊥ :=
  le_bot_iff.mp ((D.le_W s).trans (N.W_bot _ hs).le)

theorem orbit {g} (hg : g ∈ R.allowed) : D.fiber (A.iso g R.ref) = N.sub M g D.base :=
  le_antisymm (iSup_le fun _ => iSup_le fun hf => iSup_le fun hs =>
    D.sub_le_sub hf hg hs) (D.sub_le_fiber hg le_rfl)

@[simp] theorem fiber_ref : D.fiber R.ref = D.base := by
  simpa [A.one] using D.orbit R.allowed.one_mem

theorem esize_fiber {s} (hs : s ∈ R.free) :
    esize (D.fiber s) = ENNReal.ofReal (v s) * esize D.base := by
  by_cases hz : v s = 0
  · simp [D.fiber_bot hz,hz]
  obtain ⟨g,hg,rfl⟩ := R.orbit hs hz
  rw [D.orbit hg,N.esize_sub,A.vol,R.vol_ref,mul_one]

theorem sub_fiber {s g} (hg : g ∈ R.allowed) (hs : s ∈ R.free) :
    N.sub M g (D.fiber s) = D.fiber (A.iso g s) := by
  by_cases hz : v s = 0
  · rw [D.fiber_bot hz,map_bot,D.fiber_bot (by rw [A.vol,hz,mul_zero])]
  obtain ⟨f,hf,rfl⟩ := R.orbit hs hz
  rw [D.orbit hf,← sub_mul,← A.mul,D.orbit (R.allowed.mul_mem hg hf)]

/-- Ambient extension: sheaf union of fibers in the free region. -/
def hull : Subobject (N.q.W M) := ⨆ s : R.free, D.fiber s

theorem le_hull {s} (hs : s ∈ R.free) : D.fiber s ≤ D.hull :=
  le_iSup (fun t : R.free => D.fiber t) ⟨s,hs⟩

theorem directed : Directed (· ≤ ·) (fun s : R.free => D.fiber s) := by
  intro s t
  obtain ⟨u,hu,hs,ht⟩ := R.directed _ s.property _ t.property
  exact ⟨⟨u,hu⟩,D.mono hs,D.mono ht⟩

theorem sub_hull {g} (hg : g ∈ R.allowed) : N.sub M g D.hull = D.hull := by
  have aux : ∀ f ∈ R.allowed, N.sub M f D.hull ≤ D.hull := by
    intro f hf
    rw [hull,map_iSup]
    refine iSup_le fun s => ?_
    rw [D.sub_fiber hf s.property]
    exact D.le_hull (R.stable hf s.property)
  apply le_antisymm (aux g hg)
  have h := (N.sub M g).monotone (aux _ (R.allowed.inv_mem hg))
  rwa [← sub_mul,mul_inv_cancel,sub_one] at h

theorem hull_inf_le {X Y : Subobject (N.q.W M)}
    (h : ∀ s ∈ R.free, D.fiber s ⊓ X ≤ Y) : D.hull ⊓ X ≤ Y := by
  have : Nonempty ↥R.free := ⟨⟨R.ref,R.ref_mem⟩⟩
  rw [← Subobject.part_le_iff]
  apply part_le_of_cls
  intro U x hx
  obtain ⟨h₁,h₂⟩ := Passes.inf.mp hx
  apply Passes.of_loc
  apply ((Passes.iSup D.directed).mp h₁).mono
  rintro V a ⟨s,hs⟩
  exact (Passes.inf.mpr ⟨hs,h₂.pull a⟩).mono (h s s.property)

open Limits

/-- Injectivity of coefficient push is inherited from the reference fiber. -/
theorem mono_push {K : Type} [AddCommGroup K] (φ : M →+ K)
    (h : Mono (D.base.arrow ≫ N.q.push φ)) :
    Mono (D.hull.arrow ≫ N.q.push φ) := by
  rw [mono_arrow_comp_iff] at *
  refine le_bot_iff.mp (D.hull_inf_le ?_)
  intro s hs
  by_cases hz : v s = 0
  · rw [D.fiber_bot hz]; exact inf_le_left
  obtain ⟨g,hg,rfl⟩ := R.orbit hs hz
  have ker := ((N.maps_q g).iso M).sub_kernel ((N.maps_q g).iso K) (N.q.push φ)
  rw [Stone.Sym.Maps.conj_push] at ker
  rw [D.orbit hg,sub,← ker,← map_inf,h,map_bot]


def fraction : ℝ := (esize D.base).toReal / Real.log (Nat.card M)

theorem frac_laws :
    0 ≤ D.fraction ∧ D.fraction ≤ 1 ∧
      D.fraction * Real.log (Nat.card M) = (esize D.base).toReal := by
  have nn := Real.log_nonneg (Nat.one_le_cast (α := ℝ) |>.mpr
    (show 1 ≤ Nat.card M from Nat.card_pos))
  have h := esize_mono D.le_base
  rw [esize_W,R.vol_ref,one_mul] at h
  have ht : (esize D.base).toReal ≤ Real.log (Nat.card M) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal nn)
  unfold fraction
  refine ⟨div_nonneg ENNReal.toReal_nonneg nn, div_le_one_of_le₀ ht nn, ?_⟩
  rcases nn.eq_or_lt with eq|pos
  · rw [← eq,mul_zero]; exact le_antisymm ENNReal.toReal_nonneg (ht.trans eq.ge)
  · exact div_mul_cancel₀ _ pos.ne'

theorem frac_nn : 0 ≤ D.fraction := D.frac_laws.1

theorem frac_le_one : D.fraction ≤ 1 := D.frac_laws.2.1

theorem fiber_frac {s} (hs : s ∈ R.free) :
    esize (D.fiber s) = ENNReal.ofReal (D.fraction * (v s * Real.log (Nat.card M))) := by
  rw [D.esize_fiber hs,mul_left_comm,D.frac_laws.2.2,ENNReal.ofReal_mul (N.vol_nonneg s),
    ENNReal.ofReal_toReal D.finite]

/-- Exact restriction to free sensors. -/
def Tight : Prop :=
  ∀ ⦃s⦄, s ∈ R.free → D.hull ⊓ N.W M s = D.fiber s

/-- Preservation of meets after projecting. -/
def Projects : Prop :=
  ∀ ⦃s t⦄, s ∈ R.free → t ∈ R.free →
    (D.hull ⊔ N.W M s) ⊓ (D.hull ⊔ N.W M t) =
      D.hull ⊔ (N.W M s ⊓ N.W M t)

theorem tight_of
    (h : ∀ s ∈ R.free, ∀ t ∈ R.free, D.fiber t ⊓ N.W M s ≤ D.fiber s) :
    D.Tight :=
  fun s hs =>
    le_antisymm (D.hull_inf_le (h s hs)) (le_inf (D.le_hull hs) (D.le_W s))

local notation "K₀" => ZMod 2

/-- Exhibiting a split: on the low side restrict to the bits in
`hull`, on the high side adjoin them and make them quiet. -/
structure Certificate (D : N.Seed K₀ R) (L H : Fields (WithBot S) N.B) : Prop where
  splits : Fields.Splits A.withBot N.F L H D.fraction
  made_quiet : H.quiet.group N.q K₀ = D.hull
  high (s : S) : (H.alg ↑s).group N.q K₀ = D.hull ⊔ N.W K₀ s
  low_ref : (L.alg ↑R.ref).group N.q K₀ = D.base

theorem certify (D : N.Seed K₀ R)
    (free : ∀ s, s ∈ R.free) (allow : ∀ g, g ∈ R.allowed)
    (ht : D.Tight) (hp : D.Projects)
    (hc : Products D.hull D.hull D.hull)
    (hm : ∀ s, Products (N.W K₀ s) D.hull (D.hull ⊔ N.W K₀ s)) :
    ∃ L H, D.Certificate L H := by
  have hsz (s : WithBot S) : esize (D.hull ⊓ N.F.sections K₀ s) =
      ENNReal.ofReal (D.fraction * withQuiet v s * Real.log 2) := by
    induction s with
    | bot => rw [show withQuiet v ⊥ = 0 from rfl]; simp
    | coe s =>
      rw [show N.F.sections K₀ ↑s = N.W K₀ s from rfl, ht (free s),D.fiber_frac (free s),
        show withQuiet v ↑s = v s from rfl]
      simp [Nat.card_eq_fintype_card,ZMod.card,mul_assoc]
  obtain ⟨L,H,k,he,he'⟩ := Fields.splits_of_products (A := A.withBot) N.cal D.hull
    D.frac_nn D.frac_le_one hsz (by
      intro s t
      induction s with
      | bot => simp
      | coe s =>
        induction t with
        | bot => simp
        | coe t => exact hp (free s) (free t))
    (fun g => ⟨_,N.maps_q g,N.scale_eq g,N.maps g,D.sub_hull (allow g)⟩)
    hc (by
      intro s
      induction s with
      | bot =>
        rw [Fields.sections_bot, sup_bot_eq]
        exact hc.mono bot_le le_rfl le_rfl
      | coe s => exact hm s)
  refine ⟨L,H,k,he,fun s => he' ↑s,?_⟩
  rw [k.lo,group_inf k.quiet_le,he,inf_comm]
  exact (ht R.ref_mem).trans D.fiber_ref

namespace Certificate

variable {D : N.Seed K₀ R} {L H : Fields (WithBot S) N.B}

theorem width_ref (c : D.Certificate L H) :
    (L.alg ↑R.ref).Width N.q D.fraction := by
  have w := c.splits.lo_cal.width ↑R.ref
  rwa [c.splits.quiet, show withQuiet v ↑R.ref = v R.ref from rfl, R.vol_ref,mul_one] at w

end Certificate
end Seed
end Model

namespace Action.Best

open Model
local notation "K₀" => ZMod 2

variable [IsDirectedOrder S] {d} (hd : A.withBot.Best d) {R : Region A}

theorem dichotomy (D : hd.model.Seed K₀ R) {L H} (c : D.Certificate L H) :
    D.base = ⊥ ∨ D.base = hd.model.W K₀ R.ref := by
  rcases D.frac_le_one.eq_or_lt with he|hlt
  · right
    refine eq_of_le_of_esize_le D.le_base ?_ D.finite
    have eq := D.fiber_frac R.ref_mem
    rw [D.fiber_ref,he,one_mul] at eq
    rw [eq,esize_W]
  left
  have h := Site.visibility_base _ hd c.splits D.base.part
  have hzero : Probe.h D.base.part (H.quiet.group hd.model.q K₀).part = 0 := by
    rw [c.made_quiet,h_eq_zero]
    exact Subobject.part_mono (by simpa using D.le_hull R.ref_mem)
  have hp := ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
  have hz := mul_eq_zero.mp (nonpos_iff_eq_zero.mp (h.trans hzero.le))
  exact le_bot_iff.mp (Subobject.part_le_iff.mp (by
    rw [Subobject.part_bot]
    exact h_eq_zero.mp (hz.resolve_left hp.ne')))

/-- Saturated-site visibility using even just the piece within the
reference rectangle. For the main statement and equality see
`Site.visibility`, `Site.visibility_whole`. -/
theorem visible (D : hd.model.up.Seed K₀ R) {L H} (c : D.Certificate L H) :
    ∃ p : hd.model.B.up.Privacy, hd.model.q.up ≤ p ∧ p ≤ (hd.model.alg R.ref).up ∧
      p.group hd.model.q.up K₀ = D.base ∧ p.Width hd.model.q.up D.fraction ∧
      ∀ {T : Type} [AddCommGroup T] (X : (hd.model.q.W T).Part),
        ENNReal.ofReal (1 - D.fraction) * h X ⊥ ≤
          h (hd.model.q.transfer X) (p.group hd.model.q.up T).part := by
  refine ⟨L.alg ↑R.ref, c.splits.quiet.ge.trans (L.mono bot_le),
    (c.splits.lo _).le.trans inf_le_left,c.low_ref,c.width_ref,?_⟩
  intro T _ X
  have hl : L.alg ↑R.ref ≤ H.quiet := (c.splits.lo _).le.trans inf_le_right
  exact (Site.visibility _ hd c.splits X).trans
    (h_mono le_rfl (Subobject.part_mono (group_mono hl)))

end Action.Best
end BSDSpec.Skylark.Patterns

end OAI.NumberTheory.BirchSwinnertonDyer
