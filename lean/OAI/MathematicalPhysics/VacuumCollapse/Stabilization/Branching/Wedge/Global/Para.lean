module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Global.Joint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroParaNonlinear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Global

open scoped Names

open_stabilization_methods

/-!
# Para estimates and regularity gain on the wedge

Two estimates, for the two steps:

* evaluating a nonlinearity, split the source into two terms — an improved-regularity term,
  and a paradifferential term whose regularity is driven just by the *background inputs* to
  the nonlinearity;
* evaluating an increment, use a scale-aware version, appropriate where we have high-order
  contact with a model and the model itself admits rough, scale-dependent smooth estimates.

For these estimates we work entirely within a slice, using just a roomy local patch
and its field estimates. We then run the telescopes in an abstract setting:

* `Broadcast.Score` collects the regularity and renewal information for a nonlinear
  equation; see `Pad` for how it's represented at each time.
* `Lead`: starting comparison for Step I (the cusp). `Clear`: smooth estimates in
  dips, charging the scale, obtained in Step I (`Score.first`).
* `StandIn`: model for Step II. `Score.second` shows that the difference from
  it has smooth estimates on the whole wedge.

In particular these statements work also for solutions of the variation equation,
with its background inputs estimated in part by the results for the base equation.
At the end we apply this to both equations (`Tuned.rider`).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll
open SmoothBranching SmoothBranching.Wedge
open Set Filter Branching.Stab SmoothBranching.Stab Branching.Ultra SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ

open scoped ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.Weyl.Fast

sb_fix_matrix

open Branching.Micro SmoothBranching.Micro

section
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace Jets

variable {s : Hy (Set E)} {k : ℕ} {A : Hy ℝ} {f : Hy (E → F)}

lemma prod {g : Hy (E → G)} (hf : Jets k A s f) (hg : Jets k A s g) :
    Jets k A s (fun x => (f x, g x)) :=
  fun _ hx => (hf _ hx).prodMk (hg _ hx)

lemma const {x : Hy F} (h : ‖x‖ ≲[.base] A) : Jets k A s (fun _ => x) :=
  fun _ _ => .const h

lemma smul (hf : Jets k A s f) (a : Hy ℝ) : Jets k (a*A) s (a • f) :=
  fun _ hx => (hf _ hx).const_smul .rfl

lemma post [FiniteDimensional ℝ F] {g : F → G} (hf : Jets k 1 s f) (hg : ContDiff ℝ ∞ g) :
    Jets k 1 s (fun x => g (f x)) := by
  intro x hx
  exact (hf x hx).comp_left ((SmoothGrowth.base hg).jet _ (hf _ hx).val k) (.const k)

end Jets

namespace LocalPara

open ContinuousLinearMap

abbrev Mem (f : V 3 → E) : Prop := (torGauge (sob (8 : ℕ))).mem f

lemma Mem.per {f : V 3 → E} (hf : Mem f) : TPer f :=
  let ⟨_, h⟩ := hf; TorBall.per h

lemma Mem.smul {f : V 3 → E} (hf : Mem f) (a : ℝ) : Mem (a • f) :=
  (torGauge_valid _).smul_mem a hf

lemma local_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [ParaPhysAPI]
    {c : ParaCfg 3} {D t} (h : c.stencil.Inward (replicate D t))
    {u v : V 3 → E} {p q : V 3 → E →L[ℝ] F}
    (hu : Mem u) (hv : Mem v) (hp : Mem p) (hq : Mem q)
    (he : EqOn u v (slice D t)) (hc : EqOn p q (slice D t)) :
    EqOn (c.phys p u) (c.phys q v) (slice D t) := by
  have he := rep_eqOn hu.per hv.per he
  have hc := rep_eqOn hp.per hq.per hc
  have H : c.stencil.Samples (replicate D t) (replicate D t) := h.mono subset_closure
  intro x hx
  replace hx := slice_rep _ _ hx
  apply Eq.trans (b := c.phys p v x)
  · have := c.phys_local H H.torOpen (by norm_num) (by norm_num) hp
      ((torGauge_valid _).sub_mem hu hv)
      (.inr fun x hx => sub_eq_zero.mpr (he hx)) hx
    rwa [map_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
  · have := c.phys_local H H.torOpen (by norm_num) (by norm_num)
      ((torGauge_valid _).sub_mem hp hq) hv
      (.inl fun x hx => sub_eq_zero.mpr (hc hx)) hx
    rwa [map_sub, LinearMap.sub_apply, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this

variable {H : E × F → G}

def d₁ (H : E × F → G) (x : E × F) : E →L[ℝ] G := (fderiv ℝ H x).comp (inl ℝ E F)
def d₂ (H : E × F → G) (x : E × F) : F →L[ℝ] G := (fderiv ℝ H x).comp (inr ℝ E F)

lemma cd₁ (h : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (d₁ H) :=
  (h.fderiv_right (by simp)).clm_comp contDiff_const

lemma cd₂ (h : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (d₂ H) :=
  (h.fderiv_right (by simp)).clm_comp contDiff_const

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
variable [MoldStencilAPI] [TorBoxAPI] [ParaPhysAPI] [ParaNonlinearAPI]
  {c : ParaCfg 3} {ε : ℝ} {D : Hy (Set (V 4))} {t : Hy ℝ}

/-- Levels for a local gain of regularity, with jets anchored at order `r+8`.
Take output order `j+20`. -/
structure Range (r s j : ℕ) : Prop where
  low : 8 ≤ r
  gain : NonlinearGain 3 r s (j+30)

/-- Locality patch for a slice. -/
def Patch (c : ParaCfg 3) (D : Hy (Set (V 4))) (t : Hy ℝ) : Prop :=
  (∃ ε, 0 < ε ∧ Ev (Roomy ε D)) ∧ Ev (c.stencil.Inward (replicate D t))

variable {r s j : ℕ}
local notation "Ω" => slice D t

lemma split (patch : Patch c D t) (rg : Range r s j)
    (hh : ContDiff ℝ ∞ H) {z : Hy (V 3 → E)} {v : Hy (V 3 → F)} {q : Hy (V 3 → F →L[ℝ] G)}
    (hv : Ev (Mem v)) (hq : Ev (Mem q))
    (hfit : Ev (∀ x ∈ Ω, q x = d₂ H (z x, v x)))
    (zl : Jets (r+8) 1 Ω z) (vl : Jets (r+8) 1 Ω v)
    {A : Hy ℝ} (ha : 1 ≲[.base] A) (zh : Jets (s+8) A Ω z) (vh : Jets (s+8) A Ω v)
    {n : ℕ} {B : Hy ℝ} (zm : Jets (n+40) B Ω z) :
    ∃ f g : Hy (V 3 → G),
      Ev (EqOn ((fun x => H (z x, v x)) - c.phys q v) (f+g) Ω) ∧
      Jets (j+20) A Ω f ∧ Jets (n+20) B Ω g := by
  obtain ⟨⟨ε, hε, hr⟩, iw⟩ := patch
  let y : Hy (V 3 → E) := wrap ε D t z
  let u : Hy (V 3 → F) := wrap ε D t v
  let X : Hy (V 3 → E × F) := fun x => (y x, u x)
  have xl : Jets r 1 univ X := (zl.wrap hε hr).prod (vl.wrap hε hr)
  have xh : Jets s A univ X := (zh.wrap hε hr).prod (vh.wrap hε hr)
  have xp : Ev (TPer X) := filter_all _ => fun a k =>
    Prod.ext (wrap_per hε ¡hr _ _ a k) (wrap_per hε ¡hr _ _ a k)
  have xs := xl.of_le rg.low
  have p₁ := GBound.tor_of_jetAt (filter_all _ => fun a k => congrArg (d₁ H) ((¡xp) a k))
    (xs.post (cd₁ hh)).all
  have p₂ := GBound.tor_of_jetAt (filter_all _ => fun a k => congrArg (d₂ H) ((¡xp) a k))
    (xs.post (cd₂ hh)).all
  have small := c.small_const .base
  refine ⟨c.remainder H X, c.phys (d₁ H ∘ X) y, ?_, ?_, ?_⟩
  · have um := ((vl.of_le (Nat.add_le_add_right rg.low _)).wrap_tor hε hr).mem
    filter_upwards [hr, iw, hv, hq, hfit, um, p₂.mem] with i hr iw hv hq hfit um hm
    have eqy : EqOn y z Ω := wrap_eq hε hr ..
    have equ : EqOn u v Ω := wrap_eq hε hr ..
    have ex : EqOn X (fun a => (z a, v a)) Ω := fun _ ha => Prod.ext (eqy ha) (equ ha)
    have hloc := local_eq iw um hv hm hq equ
      (fun a ha => (congrArg (d₂ H) (ex ha)).trans (hfit a ha).symm)
    have split : c.phys (fun x => fderiv ℝ H (X x)) X =
        c.phys (d₁ H ∘ X) y + c.phys (fun x => d₂ H (X x)) u := by
      refine c.phys_prod _ _ _ (fun x p => ?_) y u
      change _ = fderiv ℝ H _ (p.1, 0) + fderiv ℝ H _ (0, p.2)
      rw [← map_add]
      congr 1
      simp
    intro a ha
    rw [ParaCfg.remainder, split, Pi.add_apply, Pi.sub_apply, Pi.sub_apply, Pi.add_apply,
      hloc ha, ex ha]
    abel
  · have hr := (GBound.tor_of_jetAt xp xl.all).remainder (GBound.tor_of_jetAt xp xh.all)
      rg.gain ha small ((SmoothGrowth.base hh).germ univ) (.of_forall fun _ => trivial)
    exact fun _ _ => hr.tor_jetAt (by push_cast; linarith) _
  · have hp := p₁.phys ((zm.of_le (show n+30+8 ≤ _ by omega)).wrap_tor hε hr)
      (by norm_num) (by push_cast; linarith) small
    simp only [one_mul] at hp
    exact fun _ _ => hp.tor_jetAt (by push_cast; linarith) _

omit [MoldStencilAPI] [TorBoxAPI] [ParaPhysAPI] [ParaNonlinearAPI] in
lemma secant (hh : ContDiff ℝ ∞ H) :
    ∃ J : ((E × F) × ℝ) × F → G, ContDiff ℝ ∞ J ∧
      (∀ z w a v, a • J (((z, w), a), v) = H (z, w + a • v) - H (z, w)) ∧
      (∀ z w a v, a ≠ 0 → d₂ J (((z, w), a), v) = d₂ H (z, w + a • v)) := by
  obtain ⟨S, hS, eS, -⟩ := PDE.exists_secant_on (n := ⊤) isClosed_univ isOpen_univ
    (Subset.refl _) hh.contDiffOn
  let J : ((E × F) × ℝ) × F → G := fun (((z, w), a), v) =>
    S ((z, w + a • v), (z, w)) (0, v)
  have cd : ContDiff ℝ ∞ J := by
    unfold J
    fun_prop
  have eq (z w a v) : a • J (((z, w), a), v) = H (z, w + a • v) - H (z, w) := by
    dsimp only [J]
    rw [eS _ trivial _ trivial, ← map_smul]
    congr 1
    simp
  refine ⟨J, cd, eq, ?_⟩
  intro z w a v ha
  have e : (fun u => a • J (((z, w), a), u)) = (fun u => H (z, w + a • u) - H (z, w)) :=
    funext (eq z w a)
  have L : HasFDerivAt (fun u => a • J (((z, w), a), u)) (a • d₂ J (((z, w), a), v)) v :=
    (((cd.differentiable (by decide) _).hasFDerivAt.comp v
      ((hasFDerivAt_const ((z, w), a) v).prodMk (hasFDerivAt_id v))).const_smul a)
  have R := (((hh.differentiable (by decide) _).hasFDerivAt.comp v
    ((hasFDerivAt_const z v).prodMk (((hasFDerivAt_id v).const_smul a).const_add w))).sub_const
      (H (z, w)))
  rw [e] at L
  refine DFunLike.ext _ _ (fun u => smul_right_injective G ha ?_)
  have aux := DFunLike.congr_fun (L.unique R) u
  change a • _ = a • fderiv ℝ H _ (0, u)
  rw [← map_smul (fderiv ℝ H _), show a • ((0:E), u) = (0, a • u) by simp]
  exact aux

lemma increment (patch : Patch c D t) (rg : Range r s j)
    (hh : ContDiff ℝ ∞ H) {z : Hy (V 3 → E)} {w v : Hy (V 3 → F)} {q : Hy (V 3 → F →L[ℝ] G)}
    (hv : Ev (Mem v)) (hq : Ev (Mem q))
    (hfit : Ev (∀ x ∈ Ω, q x = d₂ H (z x, w x + v x)))
    {a : Hy ℝ} (hp : Ev (0 < a)) (ha : a ≲[.base] 1)
    (zl : Jets (r+8) 1 Ω z) (wl : Jets (r+8) 1 Ω w) (vl : Jets (r+8) a Ω v)
    (zh : Jets (j+40) a⁻¹ Ω z) (wh : Jets (j+40) a⁻¹ Ω w) (vh : Jets (s+8) 1 Ω v) :
    Jets (j+20) 1 Ω (fun x => H (z x, w x + v x) - H (z x, w x) - c.phys q v x) := by
  have hs : s ≤ j+30 := by exact_mod_cast rg.gain.output
  have io : 1 ≲[.base] a⁻¹ := Budget.bound_base.mpr
    (by simpa using (Budget.bound_base.mp ha).inv_rev (hp.mono fun h => h.ne'))
  have one : a⁻¹ * a ≲[.base] 1 := .of_ev_eq (hp.mono fun h => inv_mul_cancel₀ h.ne')
  obtain ⟨J, hJ, eJ, dJ⟩ := secant hh
  have hv' := (vl.smul a⁻¹).mono one
  have hv'' : Jets (s+8) a⁻¹ Ω (a⁻¹ • v) := by simpa only [mul_one] using vh.smul a⁻¹
  have zh' := (zh.prod wh).prod (Jets.const (x := a) (ha.abs.trans io))
  have fit : Ev (∀ x ∈ Ω, q x = d₂ J (((z x, w x), a), (a⁻¹ • v) x)) := by
    filter_upwards [hfit, hp] with i he hp x hx
    rw [he x hx, dJ _ _ _ _ hp.ne', Pi.smul_apply, smul_inv_smul₀ hp.ne']
  obtain ⟨f, g, eq, hf, hg⟩ := split patch rg hJ (hv.mono fun h => h.smul _) hq fit
    ((zl.prod wl).prod (.const ha.abs)) hv' io (zh'.of_le (by omega)) hv'' zh'
  have op : Ev (IsOpen Ω) := by
    obtain ⟨⟨_, _, hr⟩, _⟩ := patch
    exact hr.mono fun h => slice_open h.isOpen _
  refine (((hf.add hg).smul a).mono ?_).congr op ?_
  · exact .of_ev_eq (hp.mono fun h => mul_inv_cancel₀ h.ne')
  filter_upwards [eq, hp] with i eq hp
  intro x hx
  rw [Pi.smul_apply, ← eq hx, Pi.sub_apply, smul_sub, eJ, Pi.smul_apply,
    smul_inv_smul₀ hp.ne', map_smul, Pi.smul_apply, smul_inv_smul₀ hp.ne']

end LocalPara
end

/-! ## Conveniences for weights -/

section
variable {b : Budget} {d c : Hy ℝ}

lemma raise {x y : Hy ℝ} (h : x ≲[.base] y) : x ≲[b] y :=
  b.of_bound (Budget.bound_base.mp h)

lemma inv_cancel (hd : Ev (0 < d)) : d⁻¹*d ≲[b] 1 :=
  .of_ev_eq (hd.mono fun h => inv_mul_cancel₀ h.ne')

lemma cancel_inv (hd : Ev (0 < d)) : d*d⁻¹ ≲[b] 1 :=
  .of_ev_eq (hd.mono fun h => mul_inv_cancel₀ h.ne')

lemma inv_large (h : 1 ≲[b] d) (hp : Ev (0 < d)) : d⁻¹ ≲[b] 1 :=
  (show d⁻¹ ≲[b] d⁻¹*d from by simpa using
    (Budget.Bound.refl (b := b) d⁻¹).mul h).trans (inv_cancel hp)

/-- Loss from spatial scale d. -/
def fee (d : ℝ) (k : ℕ) := (d ^ k)⁻¹

@[simp]
lemma fee_zero (d : ℝ) : fee d 0 = 1 := by simp [fee]

lemma fee_mono (hp : Ev (0 < d)) (hd : d ≲[b] 1) {j k : ℕ} (h : j ≤ k) :
    fee d j ≲[b] fee d k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  have : fee d j ≲[b] d^n * fee d (j+n) := by
    refine .of_ev_eq (hp.mono fun h => ?_)
    simp [fee, pow_add, h.ne']
  exact this.trans ((by simpa using hd.pow n : d^n ≲[b] 1).mul_left .rfl)

lemma fee_free (hp : Ev (0 < d)) (hd : 1 ≲[b] d) (j : ℕ) : fee d j ≲[b] 1 := by
  simpa [fee] using (inv_large hd hp).pow j

structure Cheap (d : Hy ℝ) : Prop where
  pos : Ev (0 < d)
  low : d ≲[.base] 1

namespace Cheap

variable (h : Cheap d)
include h

lemma mono {j k : ℕ} (hj : j ≤ k) : fee d j ≲[.base] fee d k :=
  fee_mono h.pos h.low hj

lemma unit (j : ℕ) : 1 ≲[.base] fee d j := by
  simpa using h.mono (Nat.zero_le j)

lemma start (c : Hy ℝ) (j : ℕ) : c ≲[.base] c * fee d j := by
  simpa using (Budget.Bound.refl c).mul (h.unit j)

end Cheap
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Hy (Set E)}
  {f : Hy (E → F)} {k : ℕ} {a : Hy ℝ}

lemma Jets.normalize (h : Jets k (a*c) s f) (ha : Ev (0 < a)) :
    Jets k c s (a⁻¹ • f) :=
  (h.smul _).mono (.of_ev_eq (ha.mono fun h => inv_mul_cancel_left₀ h.ne' _))

lemma Jets.unit (h : Jets k a s f) (ha : Ev (0 < a)) :
    Jets k 1 s (a⁻¹ • f) :=
  (h.smul _).mono (inv_cancel ha)

lemma raiseJet {x : Hy E} {k : Hy ℕ} (h : JetAt .base k c f x) :
    JetAt b k c f x :=
  ⟨h.cd, raise h.bound⟩

lemma raiseAll {x : Hy E} (h : AllJetAt .base c f x) : AllJetAt b c f x :=
  fun _ => raiseJet (h _)

lemma air {A : Hy (ℝ → ℝ)} {D : Hy (Set (V 4))} {u : Hy (Ground E)}
    (h : WSmooth .base D A u.uncurry) (k : ℕ) : OnAir k A D u :=
  fun _ hx => h _ hx k

end

/-! ## System of para estimates -/

variable {θ : Turf}

namespace Broadcast

open LocalPara Branching.Ground SmoothBranching.Ground
open scoped Topology

variable {I : Type} [Fintype I]
  {D : Rig θ} {τ : Hy (Take θ)} {l : Hy (LCField I)} {A : Hy (ℝ → ℝ)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {t : Hy ℝ}

/-- Basic regularity parameters. All set with room for the paraproduct gains. -/
abbrev root (θ : Turf) := θ.S + 20
abbrev trunk (θ : Turf) := θ.S * 85 / 100
abbrev anchor (θ : Turf) := θ.S / 2
abbrev input (θ : Turf) (j : ℕ) := j - θ.S / 5
abbrev sleeve (θ : Turf) := θ.S * 65 / 100

lemma range (big : 100000 ≤ θ.S) (j : ℕ) (h : root θ < j) :
    Range (anchor θ) (input θ j) j := by
  unfold root at h
  unfold anchor input
  refine ⟨by omega, ⟨?_, ?_, ?_, ?_⟩⟩
  · norm_cast; omega
  · norm_cast; omega
  · norm_cast; omega
  · have : 2 * ((j:ℝ) + 40) ≤ 2 * ((j - θ.S / 5 : ℕ) : ℝ) + (θ.S / 2 : ℕ) := by
      norm_cast; omega
    linarith

variable {H : E × Jet2 (I → ℝ) → I → ℝ}
  {F : Hy (Field I → Field I)} {u : Hy (Field I)}

/-- The coefficient acting on the second (no-TT jet) variable of a nonlinearity. -/
def right (l : LCField I) (t : ℝ) := -(LC.residL I ℝ ∘ l t)

def topJet (u : Field I) (t : ℝ) (x : V 3) := (u.j2 t x).2 0 0

open SmoothBranching.Micro.WaveChoice Branching.Micro.WaveChoice in
private lemma parts {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (c : ParaCfg 3) (p : V 3 → X →L[ℝ] Y) {u v w : V 3 → X} (h : w = u + v)
    {a : ℝ} (ha : 0 < a) (x : V 3) :
    -(physMul c p u + physMul c p v) x = a • c.phys (-p) (a⁻¹ • w) x := by
  rw [map_smul, Pi.smul_apply, smul_inv_smul₀ ha.ne',
    h, map_neg, LinearMap.neg_apply, map_add]
  rfl
lemma source_scaled (l : LCField I) (u : Field I) (t : ℝ)
    (hn : ∀ x, (l t x).a 0 0 = -1) {a : ℝ} (ha : 0 < a) (x : V 3) :
    D.source l u t x = topJet u t x -
      a • D.cfg.phys (right l t) (a⁻¹ • u.j2x t) x := by
  have hj : u.j2x t = jetMain ∘ (u.j2 t) + jetPot ∘ (u.j2 t) :=
    (funext fun _ => (jetMain_add_jetPot _).symm)
  rw [Rig.source, WaveChoice.op_apply, WaveChoice.resid_apply, WaveChoice.physAccel_apply,
      hn, neg_one_smul, neg_neg]
  exact congrArg (topJet u t x - ·) (parts D.cfg (LC.residL I ℝ ∘ l t) hj ha x)

private lemma regroup {X : Type} [AddCommGroup X] [Module ℝ X] {f t h r y z : X} {a : ℝ}
    (e : f = t - a • h) (e' : h - r = y + z) :
    t - a • r = f + a • y + a • z := by
  rw [add_assoc, ← smul_add, ← e', e, smul_sub]
  abel

private lemma regroup' {X : Type} [AddCommGroup X] [Module ℝ X]
    {f g t h u i d : X} {a : ℝ}
    (e : f = t - a • h) (e' : g = u - a • i) (e'' : d = t-u) (r : X) :
    f - g + a • (h - i - r) = d - a • r := by
  rw [e, e', e'', smul_sub, smul_sub]
  abel

/-- Normal form of the nonlinear residual `F`. We write it relative to a positive
amplitude frozen at time `t` and with corresponding parameter field `z`.
The norm bounds on the parameters are only needed near this time. -/
structure Pad (D : Rig θ) (τ : Hy (Take θ)) (l : Hy (LCField I))
    (F : Hy (Field I → Field I)) (u : Hy (Field I))
    (H : E × Jet2 (I → ℝ) → I → ℝ)
    (t a : Hy ℝ) (z : Hy (Ground E)) : Prop where
  law : Ev (∀ v s x, F v s x =
    topJet v s x - a • H (z s x, a⁻¹ • v.j2x s x))
  fit : Ev (∀ x, right l t x = d₂ H (z t x, a⁻¹ • u.j2x t x))
  spatial (d : Hy ℝ) (hd : Ev (d ∈ D.band)) (n : ℕ) (s : Hy ℝ) (hs : s-t ≲ 1) :
    Jets n (fee d (n - trunk θ)) (slice (D.dip τ d) s) (z s)
  joint (d : Hy ℝ) (hd : Ev (d ∈ D.band)) (b : Budget) (cost : 1 ≲[b] d)
      (x : Hy (V 4)) (hx : Ev (x ∈ D.dip τ d)) (ht : x 0 - t ≲ 1) :
    AllJetAt b 1 z.uncurry x

/-- Basic regularity of a field and its nonlinear residual. -/
structure Cast (D : Rig θ) (τ : Hy (Take θ)) (A : Hy (ℝ → ℝ))
    (F : Hy (Field I → Field I)) (u : Hy (Field I)) : Prop where
  air : OnAir (trunk θ) A univ u
  per : Ev (u.Per univ)
  force : WSmooth .base (D.domain τ) A (F u).uncurry

structure Score (D : Rig θ) (τ : Hy (Take θ)) (l : Hy (LCField I))
    (A : Hy (ℝ → ℝ)) (F : Hy (Field I → Field I)) (u : Hy (Field I))
    (H : E × Jet2 (I → ℝ) → I → ℝ) : Prop extends Cast D τ A F u where
  rig : D.On τ l
  ready : Bridge.Ready D τ l (root θ)
  big : 100000 ≤ θ.S
  breath : Breath τ.rates.κ A
  normal : Ev (∀ t x, (l t x).a 0 0 = -1)
  mem (t : Hy ℝ) : Ev (Mem (right l t))
  smooth : ContDiff ℝ ∞ H
  pad (t : Hy ℝ) : ∃ z, Pad D τ l F u H t (A t) z

variable {d : Hy ℝ} {z : Hy (Ground E)} {a : Hy ℝ}

lemma Cast.resid (h : Cast D τ A F u) (t : Hy ℝ) (n : ℕ) :
    Jets n (A t) (slice (D.domain τ) t) (F u t) :=
  (Global.air h.force n).spatial _

lemma airJ {k : ℕ} (h : OnAir (k+2) A univ u) (t : Hy ℝ) :
    Jets k (A t) univ (u.j2x t) := by
  have g : OnAir k A univ u.j2x := fun _ _ => Joint.joint_j2x (h.all _)
  exact fun _ _ => g.spatial _ _ (.of_forall trivial)

lemma airMem [TorBoxAPI] (h : OnAir 10 A univ u) (hp : Ev (u.Per univ)) (t : Hy ℝ) :
    Ev (Mem (u.j2x t)) := by
  have hc := (h.of_le (show 2 ≤ 10 by decide)).class_all
  exact (GBound.tor_of_jetAt (filter_all _ => (¡hp).j2x ¡hc .univ t trivial) (airJ h t).all).mem

lemma Pad.slice (p : Pad D τ l F u H t a z) (hd : Ev (d ∈ D.band)) (n : ℕ) :
    Jets n (fee d (n - trunk θ)) (Global.slice (D.dip τ d) t) (z t) :=
  p.spatial d hd n t (by simp only [sub_self]; exact .const _)

variable {w : Hy (Field I)}

local macro "levels" : tactic =>
  `(tactic| (simp only [root, anchor, trunk, input, sleeve, floor] at *; omega))

namespace Score

variable (h : Score D τ l A F u H)
include h

lemma space : D.Space τ := h.rig.space

lemma cheap (hd : Ev (d ∈ D.band)) : Cheap d :=
  ⟨hd.mono fun h => h.1, Budget.bound_base.mpr (h.space.band_small hd)⟩

lemma pos : Ev (0 < A t) :=
  h.breath.pos.mono fun h => h _

lemma patch {Y : Hy (Set (V 4))} (hy : Ev (Roomy D.ε Y)) : Patch D.cfg Y t :=
  ⟨⟨_, h.space.pos, hy⟩, filter_all _ => (¡h.rig).inward_all ¡hy t⟩

lemma class2 (cw : Cast D τ A F w) : Ev (w.Class 2 univ) := by
  have := h.big
  exact (cw.air.of_le (show 2 ≤ _ from by levels)).class_all

section
variable [MoldStencilAPI] [TorBoxAPI] [ParaPhysAPI] [ParaNonlinearAPI]
  [FiniteDimensional ℝ E] {j : ℕ}

/-- Split the source given the preceding (scale-dependent) spatial estimates. -/
lemma split (lt : root θ < j) (hd : Ev (d ∈ D.band))
    (high : Jets (input θ j + 8) (A t * fee d (j-root θ)) (slice (D.dip τ d) t)
      (u.j2x t)) (n : ℕ) :
    ∃ f g : Hy (V 3 → I → ℝ),
      Ev (EqOn (D.source l u t) (f+g) (slice (D.dip τ d) t)) ∧
      Jets (j+20) (A t * fee d (j-root θ)) (slice (D.dip τ d) t) f ∧
      Jets (n+8) (A t * fee d (n+200)) (slice (D.dip τ d) t) g := by
  obtain ⟨z, p⟩ := h.pad t
  have Hs := h.big
  have cheap := h.cheap hd
  have pk : Patch D.cfg (D.dip τ d) t := h.patch (h.space.roomy_high hd)
  have low := p.slice hd (anchor θ + 8)
  simp only [Nat.sub_eq_zero_of_le (show anchor θ + 8 ≤ trunk θ by levels), fee_zero] at low
  have hm := airMem (h.air.of_le (by levels)) h.per t
  obtain ⟨f, g, eq, hf, hg⟩ := LocalPara.split pk (range Hs j lt) h.smooth
    (hm.mono fun h => h.smul _) (h.mem t) (p.fit.mono fun he x _ => he x)
    low ((airJ (h.air.of_le (by levels)) t).unit h.pos).restrict (cheap.unit (j-root θ))
    ((p.slice hd _).mono (cheap.mono (by levels))) (high.normalize h.pos)
    (n := n) (p.slice hd _)
  refine ⟨F u t + A t • f, A t • g, ?_,
    Jets.add ?_ (hf.smul _), (((hg.mono (cheap.mono ?_)).of_le ?_).smul _)⟩
  · filter_upwards [eq, p.law, h.normal, h.pos (t := t)] with i eq law hn hp
    intro x hx
    exact (source_scaled _ _ _ (hn t) hp x).trans (regroup (law ..) (eq hx))
  · refine ((h.toCast.resid t _).mono (cheap.start _ _)).subset ?_
    exact (h.space.dip_subset (d := d)).mono fun hs => preimage_mono hs
  all_goals omega

lemma increment (lt : root θ < j) (cw : Cast D τ A F w)
    {Y : Hy (Set (V 4))} (hy : D.Target τ d Y)
    (rough : Jets (j + 40) (A t * fee d (j - sleeve θ)) (slice Y t) (w.j2x t))
    (low : Jets (anchor θ + 8) (A t * d^(j - sleeve θ)) (slice Y t) ((u-w).j2x t))
    (high : Jets (input θ j + 8) (A t) (slice Y t) ((u-w).j2x t)) :
    Jets (j + 20) (A t) (slice Y t) (D.source l (u-w) t) := by
  obtain ⟨z, p⟩ := h.pad t
  have Hs := h.big
  have cheap := h.cheap hy.band
  have pk : Patch D.cfg Y t := h.patch hy.roomy
  have zp (n : ℕ) := (p.slice hy.band n).subset (hy.dip.mono fun hs => preimage_mono hs)
  have zl := zp (anchor θ + 8)
  simp only [Nat.sub_eq_zero_of_le (show anchor θ + 8 ≤ trunk θ by levels), fee_zero] at zl
  have hp : Ev (0 < d^(j-sleeve θ)) := cheap.pos.mono fun h => pow_pos h _
  have hp' : d^(j-sleeve θ) ≲[.base] 1 := by simpa using cheap.low.pow (j-sleeve θ)
  have hm := airMem ((h.air.sub cw.air).of_le (by levels))
    (filter_all _ => per_sub ¡h.per ¡cw.per) t
  have sub : Ev (∀ x,
      ((A t)⁻¹ • w.j2x t) x + ((A t)⁻¹ • (u-w).j2x t) x = (A t)⁻¹ • u.j2x t x ∧
      topJet (u-w) t x = topJet u t x - topJet w t x) := by
    filter_upwards [h.class2 h.toCast, h.class2 cw] with i hu hw x
    simp only [j2x, Function.comp_apply, Pi.smul_apply, ← smul_add, topJet,
      hu.j2_sub hw (mem_univ t), Pi.sub_apply, map_sub, add_sub_cancel]
    exact ⟨trivial, rfl⟩
  have g := LocalPara.increment pk (range Hs j lt) h.smooth (hm.mono fun h => h.smul _)
    (h.mem t)
    (by
      filter_upwards [p.fit, sub] with i he hs x _
      rw [(hs x).1, he])
    hp hp' zl ((airJ (cw.air.of_le (by levels)) t).unit h.pos).restrict
    (low.normalize h.pos)
    ((zp _).mono (cheap.mono (by levels))) (rough.normalize h.pos) (high.unit h.pos)
  have gr := g.smul (A t)
  simp only [mul_one] at gr
  refine (Jets.add (((h.toCast.resid t _).sub (cw.resid t _)).subset
    (hy.subset.mono fun hs => preimage_mono hs)) gr).congr
      (hy.roomy.mono fun y => slice_open y.isOpen _) ?_
  filter_upwards [p.law, sub, h.normal, h.pos (t := t)] with i law hs hn hp x _
  rw [Pi.add_apply, Pi.smul_apply, (hs x).1]
  exact (regroup' (law ..) (law ..) (hs x).2 _).trans
    (source_scaled _ _ _ (hn t) hp x).symm

end

/-- Joint regularity wherever dipping is affordable. -/
lemma joint [FiniteDimensional ℝ E] [RegAPI]
    (hd : Ev (d ∈ D.band)) {b : Budget} (cost : 1 ≲[b] d)
    (spatial : ∀ (t : Hy ℝ) (x : Hy (V 3)), Ev (tx t x ∈ D.dip τ d) →
      AllJetAt b (A t) (u t) x ∧ AllJetAt b (A t) (u.dt t) x) :
    WSmooth b (D.dip τ d) A u.uncurry := by
  intro y hy
  let t : Hy ℝ := y 0
  obtain ⟨z, p⟩ := h.pad t
  let a : Hy ℝ := A t
  let q : Hy (Ground (E × (I → ℝ))) := fun s x => (z s x, a⁻¹ • F u s x)
  let Y : Hy (Set (V 4)) := Joint.lane (D.dip τ d) y
  have op : Ev (Y ∈ 𝓝 y) := by
    filter_upwards [hy, h.space.roomy_high hd] with i hy hr
    refine inter_mem (hr.isOpen.mem_nhds hy) ?_
    have hc : ContinuousAt (fun v : V 4 => v 0) y := (continuous_apply 0).continuousAt
    exact hc (Metric.ball_mem_nhds _ zero_lt_one)
  have lag (v : Hy (V 4)) (hv : Ev (v ∈ Y)) : v 0 - t ≲ 1 :=
    .of_abs_le (hv.mono fun hv => by rw [abs_one]; exact hv.2.le)
  have inD (v : Hy (V 4)) (hv : Ev (v ∈ Y)) : Ev (v ∈ D.dip τ d) :=
    hv.mono fun hv => hv.1
  have hu := h.class2 h.toCast
  have pos : Ev (0 < a) := h.pos
  have budget (s : Hy ℝ) (hs : s-t ≲ 1) : a⁻¹ * A s ≲[.base] 1 :=
    ((Budget.Bound.refl a⁻¹).mul (Budget.bound_base.mpr (h.breath.ratio s t hs))).trans
      (inv_cancel pos)
  have force (v : Hy (V 4)) (hv : Ev (v ∈ Y)) :
      AllJetAt .base 1 (fun v => a⁻¹ • (F u).uncurry v) v :=
    ((h.force v (filter_all _ => (¡(h.space.dip_subset (d := d))) (¡hv).1)).const_smul .rfl).mono
      (budget _ (lag _ hv))
  suffices g : AllJetAt b 1 (a⁻¹ • u).uncurry y by
    refine ((g.const_smul (.refl a)).mono ?_).congr ?_
    · exact .of_ev_eq (.of_forall (mul_one _))
    · filter_upwards [pos] with i hp
      exact .of_forall fun _ => (smul_inv_smul₀ hp.ne' _).symm
  refine Joint.upgrade (q := q) (H := fun x => H (x.1.1, x.2) + x.1.2)
    op ((h.smooth.comp (by fun_prop)).add (by fun_prop)) ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hu, p.law, pos] with i hu he hp x _
    simp only [uncurry, q, ← (hu.smul _).hess_tt (mem_univ _), he, topJet, j2_smul,
      j2x_smul, Pi.smul_apply, smul_sub]
    rw [inv_smul_smul₀ hp.ne', add_sub_cancel]
    rfl
  · intro s x hx
    obtain ⟨gs, gt⟩ := spatial s x (inD _ hx)
    have hb := raise (b := b) (budget s (by simpa using lag _ hx))
    refine ⟨(gs.const_smul .rfl).mono hb, ((gt.const_smul .rfl).mono hb).congr ?_⟩
    filter_upwards [hu] with i hu
    exact (hu.of_le (by decide) |>.dt_smul _ (mem_univ s)).eventuallyEq
  · intro v hv
    exact (p.joint _ hd _ cost _ (inD _ hv) (lag _ hv)).prodMk (raiseAll (force _ hv))
  · intro v hv
    have hx : Ev (sp v ∈ slice (D.dip τ d) (v 0)) :=
      (inD _ hv).mono fun g => by simpa [slice] using g
    have Hs := h.big
    have hz := p.spatial d hd 0 _ (lag _ hv) _ hx
    simp only [Nat.zero_sub, fee_zero] at hz
    have hf := jet_slice (x := sp v) (t := v 0)
      (force _ (hv.mono fun g => by simpa using g) 0)
    have hj := ((airJ (k := 0) (h.air.of_le (by levels)) _ |>.restrict
      _ hx).const_smul .rfl).mono (budget _ (lag _ hv))
    simp only [uncurry, j2x_smul, q, Pi.smul_apply]
    simpa [uncurry] using Budget.bound_base.mp ((hz.prodMk hf).prodMk hj).val
  · filter_upwards [hu] with i hu x _
    simpa using hu.smul a⁻¹ (x 0) trivial (sp x)

end Score

/-! ## Step I

Increase regularity `j` of the remainder relative to the cusp, at the spatial
scale `d`, with charge d^(-(j-root)). The incoming fine cost of the split
holds by paralinearization, since we can use an earlier regularity (`input θ j`).
The low orders have no charge.
-/

/-- Incoming cusp and estimate on the remainder. -/
structure Lead (D : Rig θ) (τ : Hy (Take θ)) (A : Hy (ℝ → ℝ)) (u : Hy (Field I))
    (c : Hy (ℝ → Pair I)) : Prop where
  cp (t : Hy ℝ) : Ev ((Phase.gauge 20).mem (c t))
  seed (t : Hy ℝ) : Sheets (root θ + 21) (A t) (slice (D.domain τ) t) (u.pair t - c t)
  crude (d : Hy ℝ) (hd : Ev (d ∈ D.band)) (j : ℕ) (t : Hy ℝ) :
    Sheets j (A t * fee d (j-floor θ)) (slice (D.dip τ d) t) (c t)

/-- Outgoing crude but smooth estimates. -/
structure Clear (D : Rig θ) (τ : Hy (Take θ)) (A : Hy (ℝ → ℝ))
    (u : Hy (Field I)) : Prop where
  spatial (d : Hy ℝ) (hd : Ev (d ∈ D.band)) (j : ℕ) (t : Hy ℝ) :
    Sheets j (A t * fee d (j-floor θ)) (slice (D.dip τ d) t) (u.pair t)
  smooth (d : Hy ℝ) (hd : Ev (d ∈ D.band)) (b : Budget) (cost : 1 ≲[b] d) :
    WSmooth b (D.dip τ d) A u.uncurry

variable {c : Hy (ℝ → Pair I)}

lemma sheets_mono {j : ℕ} {a b : Hy ℝ} {s : Hy (Set (V 3))} {x : Hy (Pair I)}
    (h : Sheets j a s x) (ha : a ≲[.base] b) : Sheets j b s x :=
  h.mono (Budget.bound_base.mp ha)

namespace Score

variable (h : Score D τ l A F u H)
include h

variable [WaveWPAPI] [WaveGenAPI] [ParaAPI] [WavePhysicalAPI] [PhaseAPI]
  [MoldStencilAPI] [TorBoxAPI] [RegAPI] [ParaPhysAPI] [ParaNonlinearAPI]
variable [FiniteDimensional ℝ E]

lemma first_spatial (p : Lead D τ A u c) (j : ℕ) :
    ∀ (d : Hy ℝ), Ev (d ∈ D.band) → ∀ t : Hy ℝ,
      Sheets j (A t * fee d (j-floor θ)) (slice (D.dip τ d) t) (u.pair t) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
  intro d hd t
  have big := h.big
  have cheap := h.cheap hd
  refine (Sheets.add (x := u.pair t - c t) ?_ (p.crude d hd j t)).change
    (.of_forall (sub_add_cancel ..))
  rcases le_or_gt j (root θ) with low | lt
  · have hs := (h.space.dip_subset (d := d)).mono fun hs => preimage_mono (f := tx t) hs
    exact sheets_mono (((p.seed t).subset hs).of_le (by omega)) (cheap.start _ _)
  have att : Bridge.Attempt D τ l A u c true (root θ) j :=
    { rig := h.rig
      breath := h.breath
      lt := lt
      play := (h.air.of_le (by levels)).play h.breath.toSteady h.per
      cp := p.cp
      base := p.seed
      crude := by
        intro d hd t n _
        simp only [div_eq_mul_inv]
        exact sheets_mono (p.crude d hd _ _) (Budget.Bound.mul .rfl
          ((h.cheap hd).mono (k := n+200) (by omega)))
      split := by
        intro d hd t n _
        have seed := ih (input θ j + 8 + 3) (by levels) d hd t
        have high := seed.j2x
          ((h.space.roomy_high hd).mono fun h => slice_open h.isOpen _) (h.class2 h.toCast)
        simp only [div_eq_mul_inv]
        exact h.split lt hd (high.mono (Budget.Bound.mul .rfl ((h.cheap hd).mono (by levels)))) n }
  have ans := att.upgrade h.ready d hd t
  simp only [div_eq_mul_inv] at ans
  exact sheets_mono ans (Budget.Bound.mul .rfl (cheap.mono (j := j-root θ) (by levels)))

theorem first (p : Lead D τ A u c) : Clear D τ A u where
  spatial _ hd j t := h.first_spatial p j _ hd t
  smooth d hd b cost := h.joint hd cost fun t x hx => by
    have aux (j : ℕ) : A t * fee d (j-floor θ) ≲[b] A t := by
      simpa only [mul_one] using (Budget.Bound.refl (A t)).mul
        (fee_free (h.cheap hd).pos cost (j-floor θ))
    exact ⟨fun j => (raiseJet ((h.first_spatial p j d hd t).1 x hx)).mono (aux j),
      fun j => (raiseJet ((h.first_spatial p j d hd t).2 x hx)).mono (aux j)⟩

end Score

/-! ## Step II

No spatial-scale charge in the telescope itself. Estimate the source via
the increment estimate adapted to the `Target` patch around the point of interest.
-/

/-- A model for Step II. -/
structure StandIn (D : Rig θ) (τ : Hy (Take θ)) (A : Hy (ℝ → ℝ))
    (F : Hy (Field I → Field I)) (u w : Hy (Field I)) : Prop extends Cast D τ A F w where
  seed (t : Hy ℝ) :
    Sheets (root θ + 21) (A t) (slice (D.domain τ) t) ((u - w).pair t)
  contact : Ev (EqOn u.uncurry w.uncurry (D.catchment τ))
  crude (d : Hy ℝ) (hd : Ev (d ∈ D.band)) (j : ℕ) (x : Hy (V 4))
      (hx : Ev (x ∈ D.beneath τ d)) :
    JetAt .base j (A (x 0) * fee d (j - floor θ)) w.uncurry x

lemma loc_j2 {f g : Ground E} {x : V 4} (he : f.uncurry =ᶠ[𝓝 x] g.uncurry) :
    f.j2.uncurry x = g.j2.uncurry x := by
  rw [uncurry_j2, uncurry_j2]
  exact WJ.j2_congr he

lemma flat_j2x {f : Ground E} {S : Set (V 4)} (h : IsOpen S) (hf : EqOn f.uncurry 0 S)
    (t : ℝ) :
    EqOn (f.j2x t) 0 (slice S t) := by
  intro x hx
  have he := loc_j2 (g := 0) (hf.eventuallyEq_of_mem (h.mem_nhds (show tx t x ∈ S from hx)))
  have h0 := Ground.j2_smul 0 (0 : Ground E)
  rw [zero_smul, zero_smul] at h0
  simp only [uncurry, h0, sp_tx, tx_zero, Pi.zero_apply] at he
  rw [j2x, Function.comp_apply, he, map_zero, Pi.zero_apply]

lemma StandIn.zero (p : StandIn D τ A F u w) : Ev (EqOn (u-w).uncurry 0 (D.catchment τ)) :=
  p.contact.mono fun he _ hx => sub_eq_zero.mpr (he hx)

namespace Score

variable (h : Score D τ l A F u H) (p : StandIn D τ A F u w)
include h p

lemma rough {Y : Hy (Set (V 4))} (hy : D.Target τ d Y) (j : ℕ) :
    Jets (j+40) (A t * fee d (j - sleeve θ)) (slice Y t) (w.j2x t) := by
  intro x hx
  have hj := Joint.joint_j2x
    (p.crude d hy.band (j+40+2) _ (filter_all _ => (¡hy.low) ¡hx))
  simp only [tx_zero] at hj
  have := jet_slice hj
  simp only [uncurry, tx_zero, sp_tx] at this
  have hs := h.big
  exact this.mono (Budget.Bound.mul .rfl ((h.cheap hy.band).mono (by levels)))

lemma fresh [MoldStencilAPI] [TorBoxAPI] [ParaPhysAPI] [ParaNonlinearAPI] [RegAPI]
    [FiniteDimensional ℝ E]
    (j : ℕ) (lt : root θ < j)
    (seed : Sheets (j-1) (A t) (slice (D.domain τ) t) ((u-w).pair t)) :
    Jets (j+20) (A t) (slice (D.domain τ) t) (D.source l (u-w) t) := by
  intro x hx
  obtain ⟨d, Y, hy, hx⟩ := h.space.target (z := tx t x) hx
  have hs := h.big
  have its := (seed.of_le (show j-4+3 ≤ _ by levels)).j2x
    (h.space.roomy.mono fun h => slice_open h.isOpen _)
    (((h.air.sub p.air).of_le (show 2 ≤ trunk θ by levels)).class_all)
  refine h.increment lt p.toCast hy (h.rough p hy j)
    (hy.flat its (filter_all _ => flat_j2x ¡h.space.catch_open ¡p.zero _) _ (by levels))
    ((its.of_le (by levels)).subset (hy.subset.mono fun hs => preimage_mono hs))
    x hx

variable [WaveWPAPI] [WaveGenAPI] [ParaAPI] [WavePhysicalAPI] [PhaseAPI]
  [MoldStencilAPI] [TorBoxAPI] [RegAPI] [ParaPhysAPI] [ParaNonlinearAPI]
variable [FiniteDimensional ℝ E]

lemma second_spatial (j : ℕ) : ∀ t : Hy ℝ,
    Sheets j (A t) (slice (D.domain τ) t) ((u-w).pair t) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
  rcases le_or_gt j (root θ) with low | lt
  · exact fun t => (p.seed t).of_le (by omega)
  have hs := h.big
  have att : Bridge.Attempt D τ l A (u-w) (fun _ => 0) false (root θ) j :=
    { rig := h.rig
      breath := h.breath
      lt := lt
      play := ((h.air.sub p.air).of_le (by levels)).play h.breath.toSteady
        (filter_all _ => per_sub ¡h.per ¡p.per)
      cp := fun _ => .of_forall Phase.gauge_valid.zero_mem
      base := by simpa only [sub_zero] using p.seed
      crude := fun _ _ _ _ _ => .zero
      split := by
        intro d _ t n _
        simp only [Bridge.debt, Bool.false_eq_true, ↓reduceIte, pow_zero, div_one]
        exact ⟨D.source l (u-w) t, 0, .of_forall (fun _ => (add_zero _).symm),
          (h.fresh p j lt (ih (j-1) (by omega) t)).subset
            (h.space.dip_subset.mono fun hs => preimage_mono hs), .zero⟩ }
  intro t
  have pick (x : Hy (V 3)) (hx : Ev (x ∈ slice (D.domain τ) t)) :
      JetAt .base j (A t) ((u-w).pair t).1 x ∧ JetAt .base j (A t) ((u-w).pair t).2 x := by
    obtain ⟨d, Y, hy, hx⟩ := h.space.target (z := tx t x) hx
    have hit : Ev (x ∈ slice (D.dip τ d) t) := filter_all _ => (¡hy.dip) ¡hx
    have hboth := att.upgrade h.ready d hy.band t
    simp only [Bridge.debt, Bool.false_eq_true, ↓reduceIte, pow_zero, div_one, sub_zero] at hboth
    exact ⟨hboth.1 x hit, hboth.2 x hit⟩
  exact ⟨fun _ hx => (pick _ hx).1, fun _ hx => (pick _ hx).2⟩

/-- Smoothing of the difference from a model. -/
theorem second (g : Clear D τ A u) :
    WSmooth .base (D.domain τ) A (u-w).uncurry := by
  refine h.space.finish h.breath.toSteady p.zero ?_ (fun j t => (h.second_spatial p j t).1)
  intro d hd b cost x hx j
  refine (g.smooth d hd b cost x (filter_all _ => (¡h.space).low_high ¡hx) j).sub
    ((raiseJet (p.crude d hd j x hx)).mono ?_)
  simpa only [mul_one] using (Budget.Bound.refl (A (x 0))).mul
    (fee_free (h.cheap hd).pos cost (j-floor θ))

end Score

end Broadcast

/-!
## Applying the inductions to both equations

Here `Broadcast` covers the quasilinear equation with smooth environment
and its linearization. In the latter we use Step I already proved on the
base. One subtlety is that the coefficient/parameter vector needs spatial
power bounds; it's important to discard pure second temporal derivatives
of the base in the linearization.

Also, to use paraproducts and the telescope when comparing against a model,
we extend the model globally without changing its full jets on the wedge.
-/

open Branching.Ground SmoothBranching.Ground Broadcast
open scoped Topology

variable {D : Rig θ} {τ : Hy (Take θ)}

section
variable {I : Type} [Fintype I]

def pullRe (I : Type) [Fintype I] : LC I ℂ →ₗ[ℝ] LC I ℝ where
  toFun z := (z.1, fun i => (z.2.1 i).map Complex.re, z.2.2.map Complex.re)
  map_add' _ _ := rfl
  map_smul' _ _ := Prod.ext rfl (Prod.ext
    (funext fun _ => Matrix.ext fun _ _ => Complex.reCLM.map_smul _ _)
    (Matrix.ext fun _ _ => Complex.reCLM.map_smul _ _))

lemma Rig.On.right {l : Hy (LCField I)} (h : D.On τ l) (t : Hy ℝ) :
    Ev (LocalPara.Mem (Broadcast.right l t)) := by
  filter_upwards [h.ok] with _ g
  have h8 : (8 : ℕ) ≤ D.level := le_trans (by norm_num) g.reg.threshold
  have hr := (g.reg.weaken h8 le_rfl).tor t trivial
  exact ⟨_, hr.clm ((-LC.residL I ℝ).comp (pullRe I).toContinuousLinearMap)⟩

lemma Rig.On.normal {l : Hy (LCField I)} (h : D.On τ l) :
    Ev (∀ t x, (l t x).a 0 0 = -1) :=
  h.ok.mono fun g t => (g.reg.hyp t trivial).time

namespace Clip

open LocalPara

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {F : Form P I}

local notation "J" => Jet2 (I → ℝ)

def base (F : Form P I) := -F.resid

def linear (F : Form P I) (z : ((P × J) × P) × J) :=
  -(fderiv ℝ F.resid z.1.1 (z.1.2, z.2))

variable (h : F.Regular)
include h

lemma cd : ContDiff ℝ ∞ F.resid :=
  contDiff_iff_contDiffAt.mpr fun _ => (h.smooth _).resid

lemma cd_base : ContDiff ℝ ∞ (base F) := (cd h).neg

lemma cd_linear : ContDiff ℝ ∞ (linear F) :=
  ((((cd h).fderiv_right (by simp)).comp contDiff_fst.fst).clm_apply
    (contDiff_fst.snd.prodMk contDiff_snd)).neg

lemma law (p : P) (j : J) :
    F.resid (p,j) = j.2 0 0 - base F (p,noTT j) := by
  rw [base, Pi.neg_apply, sub_neg_eq_add, h.resid_noTT, add_sub_cancel]

lemma fit (p : P) (j : J) :
    -(LC.residL I ℝ (F.lin (p,j))) = d₂ (base F) (p,noTT j) := by
  rw [← h.lin_noTT, d₂, base, fderiv_neg]
  exact DFunLike.ext _ _ fun j => congrArg Neg.neg ((h.smooth _).lin_resid j)

lemma deriv_noTT (p : P) (j : J) (p' : P) (j' : J) :
    fderiv ℝ F.resid (p, noTT j) (p', noTT j') =
      fderiv ℝ F.resid (p,j) (p', j') - j'.2 0 0 := by
  have e (x : J) : (noTT x).1 = x.1 := rfl
  simp only [(h.smooth _).fderiv_resid, e, boxJet_noTT, h.tt, neg_one_smul, h.fderiv_a_tt,
    zero_smul, sub_zero]
  abel

lemma law_linear (p : P) (j : J) (p' : P) (j' : J) {a : ℝ} (ha : 0 < a) :
    fderiv ℝ F.resid (p,j) (p', j') = j'.2 0 0 -
      a • linear F (((p,noTT j), a⁻¹ • p'), a⁻¹ • noTT j') := by
  change _ = _ - a • - (fderiv ℝ F.resid (p,noTT j) (a⁻¹ • (p', noTT j')))
  rw [map_smul, smul_neg, smul_inv_smul₀ ha.ne', sub_neg_eq_add, deriv_noTT h,
    add_sub_cancel]

lemma fit_linear (p : P) (j : J) (p' : P) (j' : J) :
    -(LC.residL I ℝ (F.lin (p,j))) = d₂ (linear F) (((p,noTT j), p'), j') := by
  rw [fit h p j]
  set z : P × J := (p,noTT j)
  have dr := (((cd_linear h).differentiable (by decide)) ((z,p'),j')).hasFDerivAt.comp j'
    ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id j'))
  have dl := ((-(fderiv ℝ F.resid z)).hasFDerivAt).comp j'
    ((hasFDerivAt_const p' j').prodMk (hasFDerivAt_id j'))
  rw [d₂, base, fderiv_neg]
  exact dl.unique dr

end Clip
end

variable {A : Hy (ℝ → ℝ)}

/-- The remainder phase estimate to use from the preliminary or slab theory. -/
def Echo (θ : Turf) (A : Hy (ℝ → ℝ)) (u c : Hy UField) : Prop :=
  ∀ t : Hy ℝ, (u-c).pair t ≲g[.base, Phase.gauge θ.mid] A t

local macro "levels" : tactic =>
  `(tactic| (simp only [root, trunk, floor] at *; omega))

section

variable {l : Hy (LCField SymIx)} {u c b : Hy UField} {F : Hy (UField → UField)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : E × Jet2 (Ten ℝ) → Ten ℝ}

namespace Broadcast.Score

variable (h : Score D τ l A F u H)
include h

lemma domain_open : Ev (IsOpen (D.domain τ)) :=
  h.space.roomy.mono fun g => g.1

lemma class_one : Ev (u.Class 1 univ) := by
  have := h.big
  exact (h.air.of_le (show 1 ≤ _ from by levels)).class_all

lemma lead [TorBoxAPI] (he : Echo θ A u c) (hf : Feather τ D.M A c) :
    Lead D τ A u c.pair := by
  have := h.big
  have play := (h.air.of_le (show 21 ≤ _ from by levels)).play h.breath.toSteady h.per
  have hm : (root θ + 21 : ℕ) + (3 : ℝ) ≤ θ.mid := by
    simp only [root, Turf.mid, Nat.cast_add, Nat.cast_ofNat]; linarith
  have ec (t : Hy ℝ) : u.pair t - c.pair t ≲g[.base, Phase.gauge θ.mid] A t :=
    (he t).congr (filter_all _ => pair_sub ¡h.class_one ¡hf.first t)
  constructor

  · intro t
    filter_upwards [(ec t).mem, play] with _ hm hp
    have h20 : 20 ≤ θ.mid := by unfold Turf.mid; linarith [Nat.cast_nonneg (α:=ℝ) θ.S]
    simpa only [sub_sub_cancel] using Phase.gauge_valid.sub_mem (hp.mem t)
      (Phase.gauge_mem_of_le hm h20)
  · intro t
    obtain ⟨f,g⟩ := ((torGauge_evValid _).prod_iff (torGauge_evValid _)).mp (ec t)
    exact ⟨fun _ _ => f.tor_jetAt (by linarith) _, fun _ _ => g.tor_jetAt (by linarith) _⟩
  · intro d hd j t
    simp only [fee, ← div_eq_mul_inv]
    exact ⟨fun x hx => (hf.spatial j d hd t x hx).1, fun x hx => (hf.spatial j d hd t x hx).2⟩

lemma law_congr {v w : Hy UField} (he : Ev (EqOn v.uncurry w.uncurry (D.domain τ))) :
    Ev (EqOn (F v).uncurry (F w).uncurry (D.domain τ)) := by
  obtain ⟨_, hp⟩ := h.pad 0
  filter_upwards [he, h.domain_open, hp.law] with _ he ho law z hz
  have eq : v.j2.uncurry z = w.j2.uncurry z := by
    rw [uncurry_j2, uncurry_j2]
    exact WJ.j2_congr (he.eventuallyEq_of_mem (ho.mem_nhds hz))
  change v.j2 (z 0) (sp z) = w.j2 (z 0) (sp z) at eq
  change F v _ _ = F w _ _
  rw [law, law, topJet, topJet, Ground.j2x, Ground.j2x, Function.comp_apply, Function.comp_apply, eq]

lemma dress [MoldStencilAPI] (hc : Ev (c.Class 1 univ)) (p : Lead D τ A u c.pair)
    (hb : Model τ D.M A u c F b) :
    ∃ w : Hy UField, StandIn D τ A F u w ∧ Ev (EqOn w.uncurry b.uncurry (D.domain τ)) := by
  have := h.big
  have low : OnAir (floor θ) A (D.domain τ) b := by
    intro x hx
    obtain ⟨d,_,hy,hx⟩ := h.space.target hx
    simpa using hb.crude (floor θ) d hy.band x (filter_all _ => (¡hy.low) ¡hx)
  obtain ⟨w,hw,e,hper⟩ := (low.of_le (show trunk θ + 8 ≤ _ from by levels)).extension
    h.breath.toSteady h.space.pos h.space.roomy
  have rem : OnAir (θ.S+100) A (D.domain τ) (w - c) := by
    intro x hx
    refine (hb.remainder x hx).congr ?_
    filter_upwards [e, hx, h.domain_open] with _ e hx ho
    exact (e.eventuallyEq_of_mem (ho.mem_nhds hx)).sub (EventuallyEq.refl _ c.uncurry)
  have hw1 : Ev (w.Class 1 univ) := (hw.of_le (show 1 ≤ _ from by levels)).class_all
  refine ⟨w, ⟨⟨hw, hper, hb.defect.congr h.domain_open (h.law_congr e)⟩, ?_, ?_, ?_⟩, e⟩
  · intro t
    refine ((p.seed t).sub ((rem.of_le ?_).sheets t)).change ?_

    · levels
    · filter_upwards [h.class_one,hc,hw1] with _ hu hc hw
      rw [pair_sub hw hc, pair_sub hu hw, sub_sub_sub_cancel_right]
  · obtain ⟨d,hd,ha⟩ := hb.agree
    filter_upwards [ha,e,h.space] with _ ha e g _ hx
    exact (ha (g.anti_low hd.2 hx)).trans (e (g.low_full hx)).symm
  · intro d hd j x hx
    simp only [fee, ← div_eq_mul_inv]
    refine (hb.crude j d hd x hx).congr ?_
    filter_upwards [hx,e,h.domain_open,h.space] with _ hx e ho g
    exact e.eventuallyEq_of_mem (ho.mem_nhds (g.low_full hx))

variable [WaveWPAPI] [WaveGenAPI] [ParaAPI] [WavePhysicalAPI] [PhaseAPI]
  [MoldStencilAPI] [TorBoxAPI] [RegAPI] [ParaPhysAPI] [ParaNonlinearAPI]
  [FiniteDimensional ℝ E]

theorem steps (he : Echo θ A u c) (hf : Feather τ D.M A c) :
    Steps τ D.M A u c F ∧ Clear D τ A u := by
  have hp := h.lead he hf
  have clear := h.first hp
  refine ⟨⟨fun d hd => clear.smooth _ (.of_forall hd) .base ?_, ?_⟩, clear⟩
  · simpa only [one_mul, inv_mul_cancel₀ hd.1.ne'] using
      (Budget.Bound.const d⁻¹).mul (Budget.Bound.rfl (b := .base) (x := d))
  · intro b hb
    obtain ⟨w,p,e⟩ := h.dress hf.first hp hb
    exact (h.second p clear).congr h.domain_open
      (filter_all _ => fun _ hx => congrArg (u.uncurry _ - ·) ((¡e) hx).symm)

end Broadcast.Score
end

abbrev channel (τ : Take θ) (γ : ℕ) : LCField SymIx := (Ha.clip γ).lc τ.scene τ.u

/-- Inputs on the field, songs, and evolution. -/
structure Tuned [Cusp.Engine] [Tracks] (D : Rig θ) (τ : Hy (Take θ)) (γ : ℕ) : Prop where
  big : 100000 ≤ θ.S
  regular : (Ha.clip γ).form.Regular
  background : Background τ γ
  per : Ev (τ.u.Per univ)
  echo : Echo θ 1 τ.u τ.cusp
  song {A : Hy (ℝ → ℝ)} {w : Hy (Song θ)} (hw : WInput .base τ D.M.lo w A) :
    SongBackground τ γ A w ∧ Ev (w.u.Per univ) ∧ Echo θ A w.u (songCusp τ w)
  env_eq : Ev ((Ha.clip γ).env τ.scene τ.u = τ.scene.env τ.u)
  rig : D.On τ (channel τ γ)
  ready : Bridge.Ready D τ (channel τ γ) (root θ)

variable {d : Hy ℝ}

namespace Tuned

variable [Cusp.Engine] [Tracks] {γ : ℕ} (h : Tuned D τ γ)
include h

lemma space : D.Space τ := h.rig.space

lemma cheap (hd : Ev (d ∈ D.band)) : Cheap d :=
  ⟨hd.mono fun h => h.1, Budget.bound_base.mpr (h.space.band_small hd)⟩

lemma cast {u f : Hy UField} {F : Hy (UField → UField)} (hp : Ev (u.Per univ))
    (hj : OnAir (floor θ) A univ u)
    (he : Ev (∀ t, EqOn (F u t) (f t) Ha.ki))
    (hf : WSmooth .base univ A f.uncurry) :
    Cast D τ A F u where
  air := hj.of_le (by levels)
  per := hp
  force := WSmooth.congr (fun _ _ => hf _ (.of_forall trivial))
    (h.space.roomy.mono fun g => g.1) (filter_all _ => fun _ hx => (¡he) _ ((¡h.space).ki hx))

lemma env (n : ℕ) (hd : Ev (d ∈ D.band)) (s : Hy ℝ) :
    Jets n (fee d (n - trunk θ)) (slice (D.dip τ d) s) (τ.scene.env τ.u s) := by
  apply Jets.mono _ ((h.cheap hd).unit _)
  exact (air h.background.env n).restrict.spatial s

lemma base : Score D τ (channel τ γ) 1 (residual τ γ) τ.u (Clip.base (Ha.clip γ).form) where
  rig := h.rig
  ready := h.ready
  big := h.big
  breath := .one (h.space.mono fun g => g.κ.le)
  toCast := h.cast (f := 0) h.per (fun x _ => h.background.fieldJets x)
    h.background.equation (fun _ _ => .zero)
  normal := h.rig.normal
  mem := h.rig.right
  smooth := Clip.cd_base h.regular
  pad t := by
    refine ⟨τ.scene.env τ.u, ?_, ?_, fun _ hd n s _ => h.env n hd s,
      fun _ _ _ _ _ _ _ => raiseAll (h.background.env _ (.of_forall trivial))⟩
    · simp only [Pi.one_apply, inv_one, one_smul]
      exact .of_forall fun _ _ _ => Clip.law h.regular _ _
    · simp only [Pi.one_apply, inv_one, one_smul]
      filter_upwards [h.env_eq] with _ he _
      simp only [right, Pi.neg_apply, Function.comp_apply, channel, Ha.Doctrine.lc,
        Ha.Doctrine.state, he]
      exact Clip.fit h.regular _ _

lemma jet [RegAPI] (g : Clear D τ 1 τ.u) (n : ℕ) (hd : Ev (d ∈ D.band)) (s : Hy ℝ) :
    Jets n (fee d (n - trunk θ)) (slice (D.dip τ d) s) (τ.u.j2x s) := by
  have := h.big
  refine ((g.spatial _ hd (n+3) s).j2x ?_ (h.base.class2 h.base.toCast)).mono ?_
  · exact (h.space.roomy_high hd).mono fun hr => slice_open hr.1 _
  · simp only [Pi.one_apply, one_mul]
    exact (h.cheap hd).mono (by levels)

variable {w : Hy (Song θ)}
set_option synthInstance.maxSize 512

lemma linear [RegAPI] (g : Clear D τ 1 τ.u) (hw : WInput .base τ D.M.lo w A) :
    Score D τ (channel τ γ) A (dresidual τ γ w) w.u (Clip.linear (Ha.clip γ).form) where
  rig := h.rig
  ready := h.ready
  big := h.big
  breath := hw.breath
  toCast :=
    let hs := h.song hw
    h.cast hs.2.1 (fun x _ => hs.1.fieldJets x) hs.1.equation (fun x _ => hw.force x)
  normal := h.rig.normal
  mem := h.rig.right
  smooth := Clip.cd_linear h.regular
  pad t := by
    have hp : Ev (0 < A t) := hw.breath.pos.mono fun ha => ha t
    have ratio (s : Hy ℝ) (hs : s - t ≲ 1) : A s ≲[.base] A t :=
      Budget.bound_base.mpr (hw.breath.ratio s t hs)
    have denv := (h.song hw).1.denv
    refine ⟨fun s x => ((τ.scene.env τ.u s x, τ.u.j2x s x),
      (A t)⁻¹ • τ.scene.denv τ.u w.u s x), ?_, ?_, ?_, ?_⟩
    · exact hp.mono fun ht _ _ _ => Clip.law_linear h.regular _ _ _ _ ht
    · filter_upwards [h.env_eq] with _ he _
      simp only [right, Pi.neg_apply, Function.comp_apply, channel, Ha.Doctrine.lc,
        Ha.Doctrine.state, he]
      exact Clip.fit_linear h.regular _ _ _ _
    · intro d hd n s hs
      exact ((h.env n hd s).prod (h.jet g n hd s)).prod
        (((((air denv n).restrict.spatial s).mono (ratio s hs)).unit hp).mono
          ((h.cheap hd).unit _))
    · intro d hd b cost x hx ht j
      exact ((raiseJet (h.background.env x (.of_forall trivial) j)).prodMk
        (Joint.joint_j2x (g.smooth d hd b cost _ hx _))).prodMk
          (raiseJet (((((denv x (.of_forall trivial) j).mono
            (ratio _ ht)).const_smul .rfl).mono (inv_cancel hp))))

variable [WaveWPAPI] [WaveGenAPI] [ParaAPI] [WavePhysicalAPI] [PhaseAPI]
  [MoldStencilAPI] [TorBoxAPI] [RegAPI] [ParaPhysAPI] [ParaNonlinearAPI]

theorem rider : Rider τ D.M γ where
  background := h.background
  songBackground hw := (h.song hw).1
  base hf := (h.base.steps h.echo hf).1
  song hf _ _ hw hf' := ((h.linear (h.base.steps h.echo hf).2 hw).steps (h.song hw).2.2 hf').1

end Tuned

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Global
