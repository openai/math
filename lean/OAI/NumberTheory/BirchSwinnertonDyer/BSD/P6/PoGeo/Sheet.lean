module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Program
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Middle.Middle

/-!
# Coordinate sheets

Bridge between pipe hits and middle criteria. For a given pipe
from batch coordinates, choose split and rotor (unimodular)
so the middle layer identifies with a desired quotient.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
open Plate Module Filter
open scoped TensorProduct Topology

open Matrix Ad.Door Common.TruncPath POend Middle ExtQ

variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}

variable {d : Batch L t a} {X : Leaf V}

/-- Local dyadic stability of a rational subspace. -/
def Leaf.Stable (X : Leaf V) (P : Submodule ℚ V) : Prop :=
  ∀ᶠ g in 𝓝 1, ∀ x ∈ P.baseChange ℚ_[2], X.gal g x ∈ P.baseChange ℚ_[2]

lemma Leaf.stable_bot (X : Leaf V) : X.Stable ⊥ := by simp [Stable]

/-- A coordinate sheet for quotienting the pipe target by `P`. -/
structure Sheet (p : Pipe d.leaf X) (P : Submodule ℚ V)
    (b : Rotor d.I) (s : Split d.I) (f : V →ₗ[ℚ] s.V → ℚ) : Prop where
  mono : X.mono = 1
  stable : X.Stable P
  full : p.Full
  surj : Function.Surjective f
  ker : f.ker = P
  dom x : x ∈ p.dom ↔ Split.On s.L (b.read ℚ *ᵥ x)
  calc_drop : ∀ x ∈ p.dom, f (p.send x) = s.drop (b.read ℚ *ᵥ x)

namespace Sheet

variable {p : Pipe d.leaf X} {P : Submodule ℚ V}
variable {b : Rotor d.I} {s : Split d.I}

lemma factor {M N : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    {u : M →ₗ[ℚ] V} {v : M →ₗ[ℚ] N} (hu : Function.Surjective u) (h : u.ker ≤ v.ker) :
    ∃ f : V →ₗ[ℚ] N, ∀ x, f (u x) = v x := by
  refine ⟨(u.ker.liftQ v h) ∘ₗ (u.quotKerEquivOfSurjective hu).symm.toLinearMap, ?_⟩
  simp

lemma of_adapted (hm : X.mono = 1) (hp : p.Full) (hs : X.Stable P)
    (hK : ∀ x, b.write ℚ *ᵥ x ∈ p.dom ⊓ P.comap p.send ↔ Split.On s.K x)
    (hL : ∀ x, b.write ℚ *ᵥ x ∈ p.dom ↔ Split.On s.L x) :
    ∃ f, Sheet p P b s f := by
  have hd x : x ∈ p.dom ↔ Split.On s.L (b.read ℚ *ᵥ x) := by
    rw [← hL, Rotor.write_read_vec]
  let u := p.send ∘ₗ p.dom.subtype
  have hu : Function.Surjective u := by
    intro y
    obtain ⟨x,hx,e⟩ := (show y ∈ p.dom.map p.send from hp.ge trivial)
    exact ⟨⟨x,hx⟩,e⟩
  let v := s.drop ∘ₗ (b.read ℚ).mulVecLin ∘ₗ p.dom.subtype
  have hv (x) : v x = 0 ↔ u x ∈ P := by
    have h := hK (b.read ℚ *ᵥ x.val)
    rw [Rotor.write_read_vec, Submodule.mem_inf, and_iff_right x.property,
      s.on_K_iff, and_iff_right ((hd _).mp x.property)] at h
    exact h.symm
  have huv : u.ker ≤ v.ker := by
    intro x hx
    rw [LinearMap.mem_ker, hv, LinearMap.mem_ker.mp hx]
    exact P.zero_mem
  obtain ⟨f,hf⟩ := factor hu huv
  refine ⟨f,hm,hs,hp,?_,?_,hd,fun x hx ↦ hf ⟨x,hx⟩⟩
  · intro y
    refine ⟨u ⟨_, (hL _).mpr (s.on_L_embed y)⟩,?_⟩
    rw [hf]
    change s.drop (b.read ℚ *ᵥ b.write ℚ *ᵥ s.embed y) = y
    rw [Rotor.read_write_vec, s.drop_embed]
  · ext y
    obtain ⟨x,rfl⟩ := hu y
    rw [LinearMap.mem_ker, hf, hv]

lemma exists_sheet (hm : X.mono = 1) (hp : p.Full) (hs : X.Stable P) :
    ∃ b s f, Sheet p P b s f := by
  obtain ⟨s,b,hK,hL⟩ := adapted_basis (p.dom ⊓ P.comap p.send) p.dom inf_le_left
  exact ⟨b,s,of_adapted hm hp hs hK hL⟩

private lemma eventually_sub' {G : Type} [Group G] [TopologicalSpace G]
    (S : Subgroup G) (hs : IsOpen (S : Set G)) (P : G → Prop) :
    (∀ᶠ g in 𝓝 1, P g) ↔ ∀ᶠ g : S in 𝓝 1, P g.val := by
  have he := (map_nhds_subtype_val (s := (S : Set G)) (1 : S)).trans
    (hs.nhdsWithin_eq (Subgroup.one_mem _))
  change _ = 𝓝 (1:G) at he
  rw [← he]
  rfl

lemma eventually_sub (L : Latch) {P : GalAbs ℚ → Prop} :
    (∀ᶠ g in 𝓝 1, P g) ↔ ∀ᶠ g : L.G in 𝓝 1, P g.val :=
  eventually_sub' L.G L.K.fixingSubgroup_isOpen P

section

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable (K : Type) [Field K] [CharZero K]

/-- Base-change a rational column-output map. -/
def out (f : V →ₗ[ℚ] ι → ℚ) : K ⊗[ℚ] V →ₗ[K] ι → K :=
  (BC.col ℚ K ι).toLinearMap ∘ₗ f.baseChange K

lemma out_emb (f : V →ₗ[ℚ] ι → ℚ) (x) :
    out K f (emb K x) = fun i ↦ (f x i : K) := by
  ext i; simp [out,BC.col_apply]

lemma out_zero (f : V →ₗ[ℚ] ι → ℚ) (x) :
    out K f x = 0 ↔ x ∈ f.ker.baseChange K := by
  simp [out,BC.bc_ker]

lemma out_surj {f : V →ₗ[ℚ] ι → ℚ} (hf : Function.Surjective f) :
    Function.Surjective (out K f) :=
  (BC.col ℚ K ι).surjective.comp ((BC.surjective_bc K).mpr hf)

variable [DecidableEq ι] (c : Rotor ι)

/-- Coordinates after rotation. -/
def rotated : K ⊗[ℚ] (ι → ℚ) →ₗ[K] ι → K :=
  out K (c.read ℚ).mulVecLin

lemma rotated_eq (x) :
    rotated K c x = c.read K *ᵥ BC.col ℚ K ι x := by
  have : (c.read ℚ).map (algebraMap ℚ K) = c.read K := c.read_map _
  exact (BC.col_mulVec (c.read ℚ) x).trans (by rw [this])

lemma write_rotated (x) :
    c.write K *ᵥ rotated K c x = BC.col ℚ K ι x := by
  rw [rotated_eq, Rotor.write_read_vec]

lemma rotated_surj : Function.Surjective (rotated K c) :=
  out_surj K (f := (c.read ℚ).mulVecLin) fun x ↦ ⟨_, c.read_write_vec ℚ x⟩

lemma selected (i : κ → ι) (x) :
    out K (BC.select ℚ i ∘ₗ (c.read ℚ).mulVecLin) x =
      BC.select K i (rotated K c x) := by
  simp [rotated,out, LinearMap.baseChange_comp, BC.col_select]

end

variable {f : V →ₗ[ℚ] s.V → ℚ}

section
variable (K : Type) [Field K] [CharZero K] (h : Sheet p P b s f)
include h

lemma vanish (x) :
    out K f x = 0 ↔ x ∈ P.baseChange K := by
  rw [out_zero,h.ker]

lemma domain (x) :
    x ∈ p.dom.baseChange K ↔ Split.On s.L (rotated K b x) := by
  let i : {i // i ∉ s.L} → d.I := Subtype.val
  have aux (F : Type) [Field F] (y) : BC.select F i y = 0 ↔ Split.On s.L y :=
    ⟨fun e _ hi ↦ congrFun e ⟨_,hi⟩, fun h ↦ funext fun j ↦ h j.property⟩
  have e : p.dom = (BC.select ℚ i ∘ₗ (b.read ℚ).mulVecLin).ker :=
    Submodule.ext fun x ↦ (h.dom x).trans (aux ℚ _).symm
  rw [e, ← out_zero, selected, aux]

lemma drop {x} (hx : x ∈ p.dom.baseChange K) :
    out K f (p.send.baseChange K x) = s.drop (rotated K b x) := by
  have he := BC.bc_eqOn K (f ∘ₗ p.send) (BC.select ℚ (Subtype.val : s.V → d.I) ∘ₗ
    (b.read ℚ).mulVecLin) h.calc_drop hx
  rw [LinearMap.baseChange_comp, LinearMap.comp_apply] at he
  exact (congrArg (BC.col ℚ K _) he).trans (selected ..)

end

variable (h : Sheet p P b s f)
include h

lemma hit (F : VHS.Fil d.I) (i : ℤ) (z) :
    Hit b s (F i) z ↔ ∃ y ∈ p.hits (Leaf.flag F i), out ℂ f y = z := by
  constructor
  · rintro ⟨w,hw,rfl,hF⟩
    obtain ⟨x,rfl⟩ := rotated_surj ℂ b w
    rw [write_rotated] at hF
    have hx := (h.domain ℂ x).mpr hw
    exact ⟨_,(p.mem_hits).mpr ⟨x,hF,hx,rfl⟩, h.drop _ hx⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨x,hF,hx,rfl⟩ := (p.mem_hits).mp hy
    exact ⟨_,(h.domain ℂ x).mp hx, (h.drop _ hx).symm, by rw [write_rotated]; exact hF⟩

lemma loop :
    s.Stable (loopQ d b) ∧ s.mid (loopQ d b) = 1 := by
  have H (x) (hx : Split.On s.L x) :
      Split.On s.L (loopQ d b *ᵥ x) ∧ s.drop (loopQ d b *ᵥ x) = s.drop x := by
    have hy := (h.dom (b.write ℚ *ᵥ x)).mpr (by rwa [Rotor.read_write_vec])
    obtain ⟨h1,h2⟩ := p.mono _ hy
    have eq : loopQ d b *ᵥ x = b.read ℚ *ᵥ d.leaf.mono (b.write ℚ *ᵥ x) := by
      rw [loopQ, Rotor.spin_apply, ← mulVec_mulVec, ← mulVec_mulVec]
      rfl
    rw [eq, ← h.dom, ← h.calc_drop _ h1, h2,h.mono, End.one_apply,
      h.calc_drop _ hy, Rotor.read_write_vec]
    exact ⟨h1,rfl⟩
  have hs : s.Stable (loopQ d b) := by
    refine ⟨Split.pres_of_mulVec ?_, Split.pres_of_mulVec (fun x hx ↦ (H x hx).1)⟩
    intro x hx
    rw [s.on_K_iff] at hx ⊢
    exact ⟨(H x hx.1).1, (H x hx.1).2.trans hx.2⟩
  refine ⟨hs, Matrix.mulVec_injective (funext fun x ↦ ?_)⟩
  have hx := s.on_L_embed x
  simpa [hs.drop_mulVec hx] using (H _ hx).2

omit h in
lemma gal_rotate (b : Rotor d.I) (g : L.G) (x) :
    gal₂ d b g *ᵥ rotated ℚ_[2] b x = rotated ℚ_[2] b (d.leaf.gal g.val x) := by
  rw [gal₂, Rotor.spin_apply, ← mulVec_mulVec, ← mulVec_mulVec,
    write_rotated, rotated_eq, Batch.leaf, Leaf.col_gal_mat_coe]
  rfl

lemma gal :
    ∀ᶠ g : L.G in 𝓝 1, s.Stable (gal₂ d b g) ∧
      ∀ y, out ℚ_[2] f (X.gal g.val y) = Y d b s g *ᵥ out ℚ_[2] f y := by
  filter_upwards [(eventually_sub L).mp p.gal, (eventually_sub L).mp h.stable] with g hg hk
  have hs : s.Stable (gal₂ d b g) := by
    constructor
    · apply Split.pres_of_mulVec
      intro z hz
      obtain ⟨x,rfl⟩ := rotated_surj ℚ_[2] b z
      rw [s.on_K_iff, ← h.domain ℚ_[2]] at hz
      obtain ⟨hx,hz⟩ := hz
      rw [← h.drop _ hx, h.vanish ℚ_[2]] at hz
      obtain ⟨h1,h2⟩ := hg x hx
      rw [gal_rotate, s.on_K_iff, ← h.domain ℚ_[2], ← h.drop _ h1, h2, h.vanish ℚ_[2]]
      exact ⟨h1,hk _ hz⟩
    · apply Split.pres_of_mulVec
      intro z hz
      obtain ⟨x,rfl⟩ := rotated_surj ℚ_[2] b z
      rw [gal_rotate, ← h.domain ℚ_[2]]
      exact (hg x ((h.domain _ _).mpr hz)).1
  refine ⟨hs,?_⟩
  intro y
  have : y ∈ (p.dom.baseChange ℚ_[2]).map (p.send.baseChange ℚ_[2]) := by
    rw [← BC.bc_map, h.full, Submodule.baseChange_top]
    trivial
  obtain ⟨x,hx,rfl⟩ := this
  obtain ⟨h1,h2⟩ := hg x hx
  rw [← h2, h.drop _ h1, h.drop _ hx, ← gal_rotate]
  exact hs.drop_mulVec ((h.domain _ _).mp hx)

lemma steady : Steady d b s where
  loop := h.loop.1
  mid_loop := h.loop.2
  gal := h.gal.mono fun _ hg ↦ hg.1

/-- An integral row testing the same vanishing. -/
def Row (f : V →ₗ[ℚ] s.V → ℚ) (e : V →ₗ[ℚ] ℚ) (w : s.V → ℤ) : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (x : K ⊗[ℚ] V),
    (fun i ↦ (w i : K)) ⬝ᵥ out K f x = 0 ↔ BC.row e x = 0

lemma row {e} (he : P ≤ LinearMap.ker e) : ∃ w, Row f e w := by
  obtain ⟨u,hu⟩ := factor h.surj (h.ker.le.trans he)
  let B := Pi.basisFun ℚ ↥s.V
  obtain ⟨c,hc,w,hw⟩ := clear_finite (fun i ↦ u (B i))
  have eq (x : V) : (fun i ↦ (w i : ℚ)) ⬝ᵥ f x = c * e x := by
    conv_rhs => rw [← hu, ← B.sum_repr (f x), map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    dsimp only
    rw [← hw, map_smul, smul_eq_mul, show B.repr (f x) i = f x i from Pi.basisFun_repr ..]
    ring
  refine ⟨w,?_⟩
  intro K _ _ x
  suffices (fun i ↦ (w i : K)) ⬝ᵥ out K f x = (c : K) * BC.row e x by
    rw [this, mul_eq_zero, or_iff_right (by exact_mod_cast hc)]
  induction x using induction_emb with
  | emb x =>
    rw [out_emb, row_emb, ← Rat.cast_mul, ← eq]
    simp [dotProduct]
  | add x y hx hy =>
    rw [map_add, dotProduct_add, hx, hy, map_add, mul_add]
  | smul a x hx =>
    rw [map_smul, dotProduct_smul, hx, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]

lemma dead {e w} (hw : Row f e w) (x) :
    Dead d b s w (out ℚ_[2] f x) ↔
    ∀ᶠ g in 𝓝 1, BC.row e (X.gal g x) = 0 := by
  rw [eventually_sub L]
  apply eventually_congr
  filter_upwards [h.gal] with g hg
  rw [← hg.2, hw]

end Sheet
open Sheet

namespace Leaf

/-- The local orbit kernel (dyadic). -/
def shadow (X : Leaf V) (e : V →ₗ[ℚ] ℚ) : Submodule ℚ_[2] (ℚ_[2] ⊗[ℚ] V) where
  carrier := {x | ∀ᶠ g in 𝓝 1, BC.row e (X.gal g x) = 0}
  zero_mem' := by simp
  add_mem' := by
    simp only [_root_.Set.mem_ofPred_eq]
    intro x y hx hy
    filter_upwards [hx,hy] with _ hx hy using by rw [map_add,map_add,hx,hy,zero_add]
  smul_mem' := by
    simp only [_root_.Set.mem_ofPred_eq]
    intro c x hx
    filter_upwards [hx] with _ hx using by rw [map_smul,map_smul,hx,smul_zero]

variable {Z : Rzn V} {P : Submodule ℚ V} {e : V →ₗ[ℚ] ℚ}

lemma Kernel.le_ker (h : Z.leaf.Kernel e P) : P ≤ e.ker := by
  rw [← BC.bc_le_bc ℚ_[2]]
  intro x hx
  replace hx := ((h x).mp hx).self_of_nhds
  change BC.row e (Z.ρ 1 x) = 0 at hx
  rwa [Z.one, End.one_apply, BC.row_eq_zero] at hx

lemma Kernel.stable (h : Z.leaf.Kernel e P) : Z.leaf.Stable P := by
  let Q := P.baseChange ℚ_[2]
  have hs (x : Q) : ∀ᶠ g in 𝓝 1, Z.ρ g x ∈ Q := by
    have hsw : Tendsto Prod.swap (𝓝 ((1,1) : GalAbs ℚ × GalAbs ℚ)) (𝓝 (1,1)) :=
      continuous_swap.tendsto _
    have hmul : Tendsto (fun p : GalAbs ℚ × GalAbs ℚ ↦ p.2 * p.1) (𝓝 (1,1)) (𝓝 1) := by
      simpa using! (continuous_snd.mul continuous_fst).tendsto ((1,1) : GalAbs ℚ × GalAbs ℚ)
    have hm : ∀ᶠ p in 𝓝 1 ×ˢ 𝓝 1, BC.row e (Z.ρ p.2 (Z.ρ p.1 x)) = 0 := by
      rw [← nhds_prod_eq]
      filter_upwards [hsw.eventually Z.mul, hmul.eventually ((h x).mp x.property)] with p h1 h2
      simp only [Prod.fst_swap, Prod.snd_swap] at h1
      rw [← End.mul_apply,h1.symm]
      exact h2
    exact hm.curry.mono (fun _ h0 ↦ (h _).mpr h0)
  have := Z.finite
  let B := finBasis ℚ_[2] Q
  filter_upwards [eventually_all.mpr (fun i ↦ hs (B i))] with g hg
  suffices ∀ x : Q, Z.ρ g (Q.subtype x) ∈ Q from fun x hx ↦ this ⟨x,hx⟩
  intro x
  rw [← B.sum_repr x, map_sum, map_sum]
  refine Q.sum_mem fun i _ ↦ ?_
  rw [map_smul,map_smul]
  exact Q.smul_mem _ (hg i)

end Leaf

lemma Sheet.injective {p : Pipe d.leaf X} {b s f} (h : Sheet p ⊥ b s f)
    (K : Type) [Field K] [CharZero K] : Function.Injective (out K f) :=
  (BC.col ℚ K _).injective.comp ((BC.injective_bc K).mpr (LinearMap.ker_eq_bot.mp h.ker))

/-- Middle criterion A to pipe-target rationality. -/
lemma kernel_exists (H : Principle) {p : Pipe d.leaf X}
    (hm : X.mono = 1) (hp : p.Full) (e : V →ₗ[ℚ] ℚ) :
    ∃ P, X.Kernel e P := by
  obtain ⟨b,s,f,h⟩ := exists_sheet hm hp (X.stable_bot)
  obtain ⟨w,hw⟩ := h.row (e := e) bot_le
  let P := BC.rationalCore (X.shadow e)
  refine ⟨P, fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · exact BC.bc_rationalCore_gc.l_u_le (X.shadow e) hx
  · rw [← Submodule.comap_map_eq_of_injective (h.injective ℚ_[2]) (P.baseChange ℚ_[2]),
      Submodule.mem_comap]
    refine (Submodule.span_le.mpr ?_) ((H h.steady).rational _ _ ((h.dead hw x).mpr hx))
    rintro _ ⟨hz,z,rfl⟩
    obtain ⟨u,rfl⟩ := h.surj z
    rw [← out_emb] at hz ⊢
    apply Submodule.mem_map_of_mem
    exact (emb_mem ℚ_[2]).mpr (show u ∈ P from (h.dead hw _).mp hz)

/-- Middle criterion B to propagation. -/
lemma propagate (H : Principle) (Z : Rzn V) (r : Program L t a Z.leaf)
    (v : ℂ ⊗[ℚ] V)
    (hr : ∀ᶠ τ in high, r.near τ 0 = ⊤ ∧ r.near τ 1 = ℂ ∙ v)
    (e : V →ₗ[ℚ] ℚ) (P : Submodule ℚ V) (hP : Z.leaf.Kernel e P)
    (he : BC.row e v = 0) :
    v ∈ P.baseChange ℂ := by
  have hp : r.compile.Full := by
    obtain ⟨τ,hτ,_⟩ := hr.exists
    exact r.compile.full_of_hits ((r.near_compile τ 0).trans hτ)
  obtain ⟨b,s,f,h⟩ := exists_sheet (by rfl) hp hP.stable
  obtain ⟨w,hw⟩ := h.row hP.le_ker
  rw [← h.vanish ℂ]
  funext j
  by_contra hj
  have c : Middle.Calyx r.d b s w r.q j := by
    constructor
    · filter_upwards [hr] with τ hτ x
      rw [h.hit, r.near_compile,hτ.1]
      obtain ⟨y,rfl⟩ := out_surj ℂ h.surj x
      exact ⟨y,trivial,rfl⟩
    · filter_upwards [hr] with τ hτ x hx
      rw [h.hit, r.near_compile,hτ.2] at hx
      obtain ⟨y,hy,rfl⟩ := hx
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [hw,map_smul,he,smul_zero]
    · filter_upwards [hr] with τ hτ
      refine ⟨out ℂ f ((out ℂ f v j)⁻¹ • v), ?_, ?_⟩
      · rw [h.hit, r.near_compile,hτ.2]
        exact ⟨_, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), rfl⟩
      · rw [map_smul, Pi.smul_apply, smul_eq_mul]
        exact inv_mul_cancel₀ hj
  obtain ⟨x,hx,hdead⟩ := (H h.steady).calyx c
  obtain ⟨y,rfl⟩ := out_surj ℚ_[2] h.surj x
  exact hx ((h.vanish _ y).mpr ((hP y).mpr ((h.dead hw y).mp hdead)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
