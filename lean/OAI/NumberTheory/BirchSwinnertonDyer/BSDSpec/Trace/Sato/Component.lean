module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Spectra
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Fleet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Sato
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Wheel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceComponent
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy.Capsule
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Separate.Algebra
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.PoleAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Glows.Scalars
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactKit.Adjoint
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.MONComponent

/-!
# Monodromy by coset descent
-/

@[expose] public section
noncomputable section

/-! ## Cosets cut over the rationals -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Trace.Sato
open BSD _root_.Matrix Matrix Filter Module Common Abelian
open scoped Kronecker Topology

variable {n : Type} [Fintype n] [DecidableEq n] {d : ℕ}

abbrev Ix (n : Type) (d : ℕ) := Fin d → n

abbrev Loom (n : Type) (d : ℕ) := Matrix (Ix n d) (Ix n d) ℂ

def sends (x : GL n ℂ) (s t : Loom n d) : Prop :=
  mpow d x.val * s = t * mpow d x.val

def chart (n : Type) [Fintype n] [DecidableEq n] :=
  Algebra.adjoin ℚ (Set.range fun ij : n × n => fun g : GL n ℂ => g.val ij.1 ij.2)

def QCut (S : Set (GL n ℂ)) : Prop :=
  ∀ x : GL n ℂ, (∀ f ∈ chart n, (∀ y ∈ S, f y = 0) → f x = 0) → x ∈ S

theorem chart_le : chart n ≤ (regGL n).restrictScalars ℚ :=
  Algebra.adjoin_le (by rintro _ ⟨_, rfl⟩; exact regGL_entry ..)

theorem QCut.zclosed {S : Set (GL n ℂ)} (h : QCut S) : ZClosed S :=
  fun x hx => h x (fun f hf => hx f (chart_le hf))

theorem QCut.join {ι : Type} [Finite ι] {S : ι → Set (GL n ℂ)}
    (h : ∀ i, QCut (S i)) : QCut (⋃ i, S i) := by
  cases nonempty_fintype ι
  intro x hx
  by_contra hx'
  have each (i) := mt (h i x) (mt (Set.subset_iUnion S i (a := x)) hx')
  push Not at each
  choose f hm hv hn using each
  have hzero := hx (∏ i, f i) ((chart n).prod_mem fun i _ => hm i) (by
    rintro y hy
    obtain ⟨i, hy⟩ := Set.mem_iUnion.mp hy
    rw [Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hv i y hy))
  rw [Finset.prod_apply] at hzero
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hn i) hzero

private theorem full_sends {s t : Loom n d} (A : Subalgebra ℚ (GL n ℂ → ℂ))
    (le : chart n ≤ A) (hs : ∀ i j, (fun _ => s i j) ∈ A) (ht : ∀ i j, (fun _ => t i j) ∈ A) :
    ∀ x : GL n ℂ, (∀ f ∈ A, (∀ y, sends y s t → f y = 0) → f x = 0) → sends x s t := by
  have m (i j : Ix n d) : (fun x => mpow d x.val i j) ∈ A := by
    simp only [mpow_apply, ← Finset.prod_fn]
    exact A.prod_mem fun k _ => le (Algebra.subset_adjoin ⟨(_, _), rfl⟩)
  intro x hx
  apply Matrix.ext
  intro i j
  refine sub_eq_zero.mp (hx (fun x => (mpow d x.val * s) i j - (t * mpow d x.val) i j) ?_
    (fun y hy => sub_eq_zero.mpr (congrArg (fun t : Loom n d => t i j) hy)))
  refine A.sub_mem ?_ ?_
  · simp only [Matrix.mul_apply, ← Finset.sum_fn]
    exact A.sum_mem fun k _ => A.mul_mem (m i k) (hs _ _)
  · simp only [Matrix.mul_apply, ← Finset.sum_fn]
    exact A.sum_mem fun k _ => A.mul_mem (ht i k) (m k j)

theorem QCut.sends {s t : Loom n d} (hs : Whole s) (ht : Whole t) :
    QCut {x | sends x s t} := by
  obtain ⟨_, rfl⟩ := hs
  obtain ⟨_, rfl⟩ := ht
  exact full_sends _ le_rfl (fun _ _ => (chart n).intCast_mem _) (fun _ _ => (chart n).intCast_mem _)

theorem zclosed_sends (s t : Loom n d) : ZClosed {x | sends x s t} :=
  fun x => full_sends _ chart_le (fun _ _ => RegFn.const _) (fun _ _ => RegFn.const _) x

theorem sends_iff {x : GL n ℂ} {s t : Loom n d} (h : sends x s t) (y : GL n ℂ) :
    sends y s t ↔ sends (x⁻¹ * y) s s := by
  obtain ⟨y, rfl⟩ := (Equiv.mulLeft x).surjective y
  rw [Equiv.coe_mulLeft, inv_mul_cancel_left]
  unfold sends at *
  rw [Units.val_mul, mpow_mul, ← mul_assoc t, ← h, mul_assoc, mul_assoc]
  exact (mpowGL d x).isUnit.mul_right_inj

open Plate in
private theorem rat_fixed (x : ℂ) (h : ∀ σ : ℂ ≃+* ℂ, σ x = x) : ∃ q : ℚ, (q : ℂ) = x := by
  have hx := alg_fixed.mpr (fun τ => h τ.toRingEquiv)
  obtain ⟨y, hy⟩ := mem_alg_iff.mp hx
  let i := qbarComplex.toRingHom
  have fix (τ : Qbar ≃ₐ[ℚ] Qbar) : τ y = y := by
    obtain ⟨σ, e⟩ := complex_conjugate_embeddings i (i.comp τ.toAlgHom.toRingHom)
      i.injective (RingHom.injective _)
    subst x
    exact i.injective ((e y).symm.trans (h σ))
  obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr fix
  exact ⟨q, by rw [← hy, ← hq, AlgHom.commutes]; rfl⟩

private theorem stretch (R : Subring (Module.End ℚ ℂ))
    (hc : ∀ c, LinearMap.mulLeft ℚ c ∈ R)
    (ha : ∀ σ : ℂ ≃+* ℂ, σ.toAddMonoidHom.toRatLinearMap ∈ R)
    (L : Module.End ℚ ℂ) (s : Finset ℂ) :
    ∃ l ∈ R, ∀ x ∈ s, L x = l x := by
  have : IsSimpleModule R ℂ := by
    refine { eq_bot_or_eq_top := fun W => ?_ }
    by_cases h : W = ⊥
    · exact Or.inl h
    obtain ⟨x, hx, hne⟩ := (Submodule.ne_bot_iff _).mp h
    exact Or.inr (top_unique fun y _ =>
      (div_mul_cancel₀ y hne) ▸ W.smul_mem (⟨_, hc (y / x)⟩ : R) hx)

  let f : End (End R ℂ) ℂ := {
    toFun := L
    map_add' := map_add L
    map_smul' := fun g x => by
      have cm (y) : g y = y * g 1 := by
        simpa only [mul_one] using (show g (y * 1) = y * g 1 from
          g.map_smul (⟨_, hc y⟩ : R) 1)
      obtain ⟨q, hq⟩ := rat_fixed (g 1) fun σ => by
        calc
          σ (g 1) = g (σ 1) := (g.map_smul (⟨_, ha σ⟩ : R) 1).symm
          _ = _ := by rw [map_one]
      change L (g x) = g (L x)
      rw [cm x, cm (L x), ← hq, mul_comm x, mul_comm (L x)]
      simpa only [Rat.smul_def] using L.map_smul q x
  }
  obtain ⟨l, hl⟩ := jacobson_density f s
  exact ⟨_, l.property, hl⟩

theorem QCut.stable {S : Set (GL n ℂ)} (h : QCut S) {x} (hx : x ∈ S) (σ : ℂ ≃+* ℂ) :
    GeneralLinearGroup.map (σ : ℂ →+* ℂ) x ∈ S := by
  refine h _ fun f hf hv => ?_
  suffices σ (f x) = f (GeneralLinearGroup.map (σ : ℂ →+* ℂ) x) by
    rw [← this, hv x hx, map_zero]
  clear hv
  induction hf using Algebra.adjoin_induction with
  | mem _ hg => obtain ⟨_, rfl⟩ := hg; rfl
  | algebraMap q => exact map_ratCast σ q
  | add _ _ _ _ a b => rw [Pi.add_apply, map_add, a, b]; rfl
  | mul _ _ _ _ a b => rw [Pi.mul_apply, map_mul, a, b]; rfl

omit [DecidableEq n] in
private theorem rational (L : Submodule ℂ (Loom n d))
    (h : ∀ x ∈ L, ∀ σ : ℂ ≃+* ℂ, x.map σ ∈ L) (x) (hx : x ∈ L)
    (f : Module.End ℚ ℂ) : x.map f ∈ L := by
  let R : Subring (Module.End ℚ ℂ) := {
    carrier := {l | ∀ x ∈ L, x.map l ∈ L}
    add_mem' hl hm x hx := L.add_mem (hl x hx) (hm x hx)
    mul_mem' hl hm x hx := hl _ (hm x hx)
    neg_mem' hl x hx := L.neg_mem (hl x hx)
    one_mem' x hx := hx
    zero_mem' _ _ := L.zero_mem
  }
  obtain ⟨l, hl, e⟩ := stretch R (fun c y hy => L.smul_mem c hy) (fun σ y hy => h y hy σ)
    f (Set.finite_range (Function.uncurry x)).toFinset
  have : x.map f = x.map l := Matrix.ext fun i j => e _ ((Set.Finite.mem_toFinset _).mpr ⟨(i,j), rfl⟩)
  rw [this]
  exact hl _ hx

theorem OverQ.span {M : Subgroup (GL n ℂ)} (h : OverQ M)
    (t : Loom n d) (ht : ∀ x ∈ M, sends x t t) :
    t ∈ Submodule.span ℂ {u | Whole u ∧ ∀ x ∈ M, sends x u u} := by
  let L := mates (tpow d M.subtype)
  have iff (u) : u ∈ L ↔ ∀ x ∈ M, sends x u u := Subtype.forall
  suffices t ∈ Submodule.span ℂ {u | Whole u ∧ u ∈ L} by simpa only [iff]
  refine spanning L (rational L ?_) ((iff _).mpr ht)
  intro u hu σ
  rw [iff] at hu ⊢
  intro x hx
  have hs := hu _ (QCut.stable h hx σ.symm)
  let φ : ℂ →+* ℂ := σ.symm
  apply σ.symm.mapMatrix.injective
  have eq : σ.symm.mapMatrix (u.map σ) = u := Matrix.ext fun _ _ => σ.symm_apply_apply _
  rw [map_mul, map_mul, eq]
  rw [show σ.symm.mapMatrix (mpow d x.val) = mpow d (x.val.map φ) from (mpow_map d x.val φ).symm]
  exact hs

end BSDSpec.Trace.Sato

/-! ## The common tensor spaces recover the connected monodromy -/

namespace BSDSpec.Trace.Sato
open BSD _root_.Matrix Matrix Filter Module Common Abelian
open scoped Kronecker Topology

variable {K : Type} [Field K] [NumberField K] [Places K]
  {n : Type} [Fintype n] [DecidableEq n]

abbrev wind (V : Stack (Galois K) n) (d : ℕ) : Stack (Galois K) (Ix n d) :=
  fun c => tpow d (V c)

def Rotates (r : Rotor n) {d} (t : Loom n d) : Prop :=
  ∀ z, mpow d (r z) * t = t * mpow d (r z)

def stars (r : Rotor n) (d : ℕ) : Set (Loom n d) :=
  {t | Whole t ∧ Rotates r t}

abbrev district (V : Stack (Galois K) n) (c : View) : Subgroup (GL n ℂ) :=
  component (zcl (V c).range)

abbrev Ship (V : Stack (Galois K) n) (r : Rotor n) : Prop :=
  ∀ d, Fleet (wind V d) (fun t => Rotates r t)

/-- Input to the coset descent, in the roles of DMOS and MT respectively:
all integral Hodge tensors have a common Galois action, and pointwise
stabilizer equal to connected monodromy, for every view. -/
structure Counsel (V : Stack (Galois K) n) (r : Rotor n) : Prop where
  absolute (g : Galois K) (d) (t) (ht : t ∈ stars r d) :
    ∃ u ∈ stars r d, ∀ c, sends (V c g) t u
  mumford (c) (x) :
    x ∈ district V c ↔ ∀ d, ∀ t ∈ stars r d, sends x t t

variable {V : Stack (Galois K) n} {ok : (standard K).V → Prop} {d : ℕ}

private theorem local_dim (h : Glows (standard K) V ok d) (c c')
    {H : Subgroup (Galois K)} (ho : IsOpen (H : Set (Galois K))) :
    finrank ℂ (mates ((V c).comp H.subtype)) = finrank ℂ (mates ((V c').comp H.subtype)) := by
  rw [mates_finrank, mates_finrank]
  have f c : (Rho.ofGL ((V c).comp H.subtype)).Iso ((Rho.ofGL (V c)).ss.pull H.subtype) :=
    ((h.ss c).iso_ss).pull H.subtype
  rw [(f c).homDim_eq (f c), (f c').homDim_eq (f c')]
  exact (h.purity c).homDim_pull_eq (h.purity c) (h.purity c') (h.purity c')
    (h.agree _ _) (h.agree _ _) H ho

private theorem local_all (h : Glows (standard K) V ok d) {nice}
    (ships : Fleet V nice) (c)
    {H : Subgroup (Galois K)} (ho : IsOpen (H : Set (Galois K))) :
    mates ((V little).comp H.subtype) = mates ((V c).comp H.subtype) := by
  refine Submodule.eq_of_le_of_finrank_eq (fun t ht => ?_) (local_dim h _ _ ho)
  have local_t : SoftCentre V t :=
    mem_of_superset (ho.mem_nhds H.one_mem) (fun g hg => ht ⟨g, hg⟩)
  exact fun g => ships.common local_t g.val (ht g) c

omit [NumberField K] [Places K] in
private theorem onIsland (t : Loom n d) (c : View) :
    (∀ᶠ g in 𝓝 1, sends (V c g) t t) ↔
    ∃ H : Subgroup (Galois K), IsOpen (H : Set (Galois K)) ∧
      t ∈ mates ((wind V d c).comp H.subtype) := by
  constructor
  · intro ht
    obtain ⟨E, _, h⟩ := (krullTopology_mem_nhds_one_iff K _ _).mp ht
    exact ⟨_, E.fixingSubgroup_isOpen, fun g => h g.prop⟩
  · rintro ⟨H, ho, ht⟩
    exact mem_of_superset (ho.mem_nhds H.one_mem) fun g hg => ht ⟨g, hg⟩

variable (h : Glows (standard K) V ok 1) {r} (f : Ship V r)
include h

theorem visits (c : View) : ∀ᶠ g in 𝓝 1, V c g ∈ district V c := by
  have ho : IsOpen ((district V c).comap (V c) : Set (Galois K)) := by
    exact (Monodromy.open_and_capsule (h.ss c) (h.weak c)).1
  exact ho.mem_nhds (Subgroup.one_mem _)

theorem fixed_district (c : View) (t : Loom n d) :
    (∀ᶠ g in 𝓝 1, sends (V c g) t t) ↔
    ∀ x ∈ district V c, sends x t t := by
  refine ⟨fun ht x hx => ?_, fun f => (visits h c).mono fun _ => f _⟩
  obtain ⟨H, ho, ht⟩ := (onIsland ..).mp ht
  have cut := Monodromy.cut_of_dense (M := zcl (V c).range) (V c)
    (by rw [coe_zcl]; exact Set.Subset.refl _) H ho
  refine zclosure_minimal ?_ (zclosed_sends t t) (mem_zcl.mp (cut.le hx))
  rintro _ ⟨g, hg, rfl⟩
  exact ht ⟨g, hg⟩

include f in
private theorem at_shore (t : Loom n d) (c : View) :
    SoftCentre (wind V d) t ↔ ∀ x ∈ district V c, sends x t t := by
  change (∀ᶠ g in 𝓝 1, sends (V little g) t t) ↔ _
  rw [← fixed_district h, onIsland, onIsland]
  refine exists_congr fun H => and_congr_right fun ho => ?_
  exact SetLike.ext_iff.mp (local_all (h.powers d) (f d) c ho) t

private theorem district_scalars (c : View) (z : ℂ) (hz : z ≠ 0) :
    ∃ x ∈ district V c, x.val = z • 1 := by
  let S : ℂˣ →* GL n ℂ := Units.map (algebraMap ℂ (Matrix n n ℂ)).toMonoidHom
  have val (z : ℂˣ) : (S z).val = z.val • 1 := Algebra.algebraMap_eq_smul_one _
  have cont : Continuous S := Units.continuous_map (continuous_algebraMap ..)
  let u := Units.mk0 z hz
  refine ⟨S u, Monodromy.zcl_connected_le zclosed_zcl (U := S.range) ?_
    (isPreconnected_range cont) (le_zcl ⟨_, rfl⟩), val _⟩
  rintro _ ⟨w, rfl⟩
  obtain ⟨x, hx⟩ := Glows.scalars h c w w.ne_zero
  exact (Units.ext (hx.trans (val w).symm)) ▸ x.prop

include f

theorem counsel : Counsel V r := by
  refine ⟨?_, fun c x => ⟨?_, fun hx => ?_⟩⟩
  · intro g d t ht
    obtain ⟨u, w, hu, a⟩ := (f d).action ht.1 ht.2 g
    exact ⟨u, ⟨w, hu⟩, a⟩
  · intro hxc d t ht
    exact (at_shore h f t c).mp (((f d).good ht.1).mpr ht.2) x hxc
  have red : IsReductive (district V c) :=
    (Monodromy.capsule_of_reductive (isReductive_zcl_range (h.ss c))).2.some.reductive
  refine zclosure_minimal (Set.range_subset_iff.mpr fun g => g.prop) red.zclosed
    (Separate.density (district V c).subtype ?_
      (fun d => (regular_tpow _ d).semisimple red) x ?_)
  · intro g z hz
    obtain ⟨a, ha, hav⟩ := district_scalars h c z hz
    exact ⟨a * g.val, subset_zclosure ⟨⟨_, (district V c).mul_mem ha g.prop⟩, rfl⟩,
      by rw [Units.val_mul, hav, smul_mul_assoc, one_mul]; rfl⟩
  · intro d t ht
    have span := (f d).span ((at_shore h f t c).mpr fun y hy => ht ⟨y, hy⟩)
    clear ht
    induction span using Submodule.span_induction with
    | mem t ht => exact hx d t ht
    | zero => simp
    | add _ _ _ _ a b => rw [mul_add, add_mul, a, b]
    | smul _ _ _ a => rw [Matrix.mul_smul, Matrix.smul_mul, a]

end BSDSpec.Trace.Sato

/-! ## Recovering the full group by finite coset descent -/

namespace BSDSpec.Trace.Sato
open BSD _root_.Matrix Matrix Filter Module Common Abelian
open scoped Kronecker Topology

variable {K : Type} [Field K] [NumberField K] [Places K]
  {n : Type} [Fintype n] [DecidableEq n]

variable {V : Stack (Galois K) n} {ok : (standard K).V → Prop}

variable (h : Glows (standard K) V ok 1) {r} (s : Counsel V r)
include s

omit [NumberField K] [Places K] in
private theorem retain :
    ∃ D : Finset ℕ, ∀ (c : View) (x : GL n ℂ),
      x ∈ district V c ↔ ∀ d ∈ D, ∀ t ∈ stars r d, sends x t t := by
  let S d := {x | ∀ t ∈ stars r d, sends x t t}
  have closed (d) : ZClosed (S d) := fun _ hx t ht =>
    zclosure_minimal (s := S d) (fun _ hx => hx t ht) (zclosed_sends t t) hx
  obtain ⟨D, hD⟩ := CompactKit.capture_closed S closed
  exact ⟨D, fun c x => (s.mumford c x).trans
    ⟨fun hx d _ => hx d, hD x⟩⟩

abbrev domain (V : Stack (Galois K) n) : Subgroup (GL n ℂ) := zcl (V little).range

include h in
theorem recover :
    OverQ (domain V) ∧
    ∀ c, domain V = zcl (V c).range ∧ OverQ (district V c) := by
  have arrows g d (t : stars r d) :
      ∃ u : stars r d, ∀ c, sends (V c g) t.val u.val :=
    let ⟨u, hu, e⟩ := s.absolute g d _ t.prop
    ⟨⟨u, hu⟩, e⟩
  choose act ha using arrows
  -- Constant on components; in particular finitely many actions.
  have same c g k (hy : (V c g)⁻¹ * V c k ∈ district V c) :
      act k = act g := by
    funext d t
    have eq := ((sends_iff (ha g d t c)) _).mpr ((s.mumford ..).mp hy d _ t.prop)
    exact Subtype.ext ((mpowGL d (V c k)).isUnit.mul_left_inj.mp
      ((ha k d t c).symm.trans eq))
  have lc : IsLocallyConstant act := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have : Tendsto (fun k => g⁻¹ * k) (𝓝 g) (𝓝 1) := by
      simpa [ContinuousAt] using (continuous_const_mul g⁻¹).continuousAt (x := g)
    filter_upwards [this.eventually (visits h little)] with k hk
    exact same little _ _ (by rwa [map_mul, map_inv] at hk)
  have small : Finite (Set.range act) := lc.range_finite
  -- Cut out components through retained degrees only.
  obtain ⟨D, hD⟩ := retain s
  let pass (g) : Set.range act := ⟨_, g, rfl⟩
  let locus (a : Set.range act) :=
    {x | ∀ d ∈ D, ∀ t : stars r d, sends x t.val (a.val d t).val}
  have rat (a) : QCut (locus a) := fun x hx d hd t =>
    QCut.sends t.prop.1 (a.val d t).prop.1 x (fun p hp hv =>
      hx p hp fun y hy => hv y (hy d hd t))
  have coset c g x : x ∈ locus (pass g) ↔ (V c g)⁻¹ * x ∈ district V c := by
    rw [hD]
    exact ⟨fun hx d hd t ht => (sends_iff (ha g d ⟨t, ht⟩ c) x).mp (hx d hd _),
      fun hx d hd t => (sends_iff (ha g d t c) x).mpr (hx d hd _ t.prop)⟩
  let all := ⋃ a, locus a
  have q : QCut all := QCut.join rat
  have eq c : (zcl (V c).range : Set (GL n ℂ)) = all := by
    rw [coe_zcl]
    apply Set.Subset.antisymm
    · refine zclosure_minimal ?_ q.zclosed
      rintro _ ⟨g, rfl⟩
      exact Set.mem_iUnion.mpr ⟨pass g, (coset c g _).mpr (by simp)⟩
    · refine Set.iUnion_subset ?_
      rintro ⟨_, g, rfl⟩ x hx
      have hz := component_le _ ((coset c g x).mp hx)
      exact mem_zcl.mp (by simpa using (zcl (V c).range).mul_mem (le_zcl ⟨g, rfl⟩) hz)
  have e0 : (domain V : Set (GL n ℂ)) = all := eq little
  refine ⟨show QCut (n := n) ↑(domain V) from e0.symm ▸ q, fun c =>
    ⟨SetLike.coe_injective (e0.trans (eq c).symm), ?_⟩⟩
  have iden : locus (pass 1) = district V c := Set.ext fun _ => by
    rw [coset c, map_one, inv_one, one_mul]; rfl
  exact show QCut (n := n) ↑(district V c) from iden ▸ rat _

end BSDSpec.Trace.Sato

end OAI.NumberTheory.BirchSwinnertonDyer
