module

public import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPScriTends
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Transport
public import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSystemLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral

/-! # Stability of the scri prescription

The trace depends continuously on all inputs in smooth and finite
order classes, with finite derivative loss from the Weyl cascade.
We prove this in local regularity form, including smooth dependence
on common parameters.
 -/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace BlackHoleFormation.Pulse.AP.Scri
open SmoothBranching SmoothBranching.Extensions

open _root_.Set
open scoped ComplexConjugate _root_.ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open _root_.Filter
open scoped Topology

open Function (curry)

/-! ### Pointwise prescription -/

section
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {z : P} {k : ℕ∞ω} {ι : Type*} {l : Filter ι}
    {e : ι → P → ℝ} {e₀ : P → ℝ}
    {L : ι → P × ℝ → Shift} {L₀ : P × ℝ → Shift}
    {S : ι → P × Sky → ℂ} {S₀ : P × Sky → ℂ} {p : Sky}
    {c : ι → P × Sky → Bill} {c₀ : P × Sky → Bill}

private lemma tends_conn
    (h : TendsCAt (k+1) l S S₀ (z,p))
    (hl : TendsCAt k l L L₀ (z,p.1)) (hu : p.2 ≠ 0) (hn : tilt (curry L₀ z) p ≠ 0)
    (he : TendsCAt k l e e₀ z) :
    TendsCAt k l
      (fun i x => (emit (e i x.1) (curry (L i) x.1) (curry (S i) x.1) x.2 (c i x)).conn)
      (fun x => (emit (e₀ x.1) (curry L₀ x.1) (curry S₀ x.1) x.2 (c₀ x)).conn) (z,p) := by
  have d := (h.scri_dot hl hu hn).ap_conj
  have ee := he.fst' (y := p)
  have ee' := ee.ap_ofReal
  have L' := ((tendsCAt_fst (p := (z,p))).prodMk tendsCAt_snd.fst).andThen hl
  have y := hl.scri_tilt hu
  have μ := tendsCAt_snd.snd.ap_dyad L'.snd hu
  have ct := ((tendsCAt_fixed (c := (0:ℂ))).ap_trip d (Reg.tends_div_const (ee'.pow 2) 2)).prodMk
    ((ee'.mul μ).ap_trip (tendsCAt_fixed (c := 0)) (h.of_le le_self_add))
  have q := ((ee.pow 2).mul (L'.fst.sub (Reg.tends_div_const y 2))).prodMk
    (ee'.mul h.scri_dz.ap_conj)
  exact (tendsCAt_fixed (c := ((0, trip 0 (-1) 0) : Triple × Triple))).prodMk (ct.prodMk q)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.scri_emit
    (h : TendsCAt (k+1+1) l S S₀ (z,p))
    (hl : TendsCAt (k+1) l L L₀ (z,p.1)) (hu : p.2 ≠ 0) (hn : tilt (curry L₀ z) p ≠ 0)
    (he : TendsCAt k l e e₀ z) (hc : TendsCAt k l c c₀ (z,p)) :
    TendsCAt k l
      (fun i x => emit (e i x.1) (curry (L i) x.1) (curry (S i) x.1) x.2 (c i x))
      (fun x => emit (e₀ x.1) (curry L₀ x.1) (curry S₀ x.1) x.2 (c₀ x)) (z,p) := by
  have hl' := hl.of_le le_self_add
  have C := tends_conn (c := c) (c₀ := c₀) (h.of_le le_self_add) hl' hu hn he
  have W := (h.scri_weyl0 hl hu hn).scri_pent (h.scri_weyl1 hl hu hn he)
    (h.scri_weyl2 hl' hu hn he hc.fst) hc.snd.fst hc.snd.snd
  exact C.state_ofConn W

variable {s : ι → P × Sky → State} {s₀ : P × Sky → State}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.scri_unemit
    (h : TendsCAt (k+1+1) l S S₀ (z,p))
    (hl : TendsCAt k l L L₀ (z,p.1)) (hu : p.2 ≠ 0) (hn : tilt (curry L₀ z) p ≠ 0)
    (he : TendsCAt k l e e₀ z) (hs : TendsCAt k l s s₀ (z,p)) :
    TendsCAt k l
      (fun i x => unemit (e i x.1) (curry (L i) x.1) (curry (S i) x.1) x.2 (s i x))
      (fun x => unemit (e₀ x.1) (curry L₀ x.1) (curry S₀ x.1) x.2 (s₀ x)) (z,p) :=
  ((hs.state_ψ 2).sub
    (h.scri_weyl2 hl hu hn he (tendsCAt_fixed (c := 0)))).ap_re.prodMk
    ((hs.state_ψ 3).prodMk (hs.state_ψ 4))

private lemma withExtra {F X Y : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ι → P × X → F} {f₀ : P × X → F} {x : X}
    (h : TendsCAt k l f f₀ (z,x)) (y : Y) :
    TendsCAt k l (fun i q => f i (q.1.1,q.2)) (fun q => f₀ (q.1.1,q.2)) ((z,y),x) := by
  exact ((tendsCAt_fst (p := ((z,y),x))).fst.prodMk tendsCAt_snd).andThen h

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.scri_emit_arg
    (h : TendsCAt (k+1+1) l S S₀ (z,p))
    (hl : TendsCAt (k+1) l L L₀ (z,p.1)) (hu : p.2 ≠ 0) (hn : tilt (curry L₀ z) p ≠ 0)
    (he : TendsCAt k l e e₀ z) (b : Bill) :
    TendsCAt k l
      (fun i x => emit (e i x.1.1) (curry (L i) x.1.1) (curry (S i) x.1.1) x.1.2 x.2)
      (fun x => emit (e₀ x.1.1) (curry L₀ x.1.1) (curry S₀ x.1.1) x.1.2 x.2) ((z,p),b) :=
  (((tendsCAt_fst (p := ((z,p),b))).fst.prodMk tendsCAt_snd).prodMk tendsCAt_fst.snd).andThen
    ((withExtra h b).scri_emit (withExtra hl b) hu hn he.fst' tendsCAt_fst.snd)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.scri_unemit_arg
    (h : TendsCAt (k+1+1) l S S₀ (z,p))
    (hl : TendsCAt k l L L₀ (z,p.1)) (hu : p.2 ≠ 0) (hn : tilt (curry L₀ z) p ≠ 0)
    (he : TendsCAt k l e e₀ z) (b : State) :
    TendsCAt k l
      (fun i x => unemit (e i x.1.1) (curry (L i) x.1.1) (curry (S i) x.1.1) x.1.2 x.2)
      (fun x => unemit (e₀ x.1.1) (curry L₀ x.1.1) (curry S₀ x.1.1) x.1.2 x.2) ((z,p),b) :=
  (((tendsCAt_fst (p := ((z,p),b))).fst.prodMk tendsCAt_snd).prodMk tendsCAt_fst.snd).andThen
    ((withExtra h b).scri_unemit (withExtra hl b) hu hn he.fst' tendsCAt_fst.snd)

lemma Extensions.ContDiffAt.scri_emit
    (h : ContDiffAt ℝ (k+1+1) S₀ (z,p))
    (hl : ContDiffAt ℝ (k+1) L₀ (z,p.1)) (hu : p.2 ≠ 0) (hn : tilt (curry L₀ z) p ≠ 0)
    (he : ContDiffAt ℝ k e₀ z) (hc : ContDiffAt ℝ k c₀ (z,p)) :
    ContDiffAt ℝ k
      (fun x => emit (e₀ x.1) (curry L₀ x.1) (curry S₀ x.1) x.2 (c₀ x)) (z,p) :=
  ((h.tendsCAt (l := pure ())).scri_emit hl.tendsCAt hu hn he.tendsCAt hc.tendsCAt).contDiffAt

lemma Extensions.ContDiffAt.scri_unemit
    (h : ContDiffAt ℝ (k+1+1) S₀ (z,p))
    (hl : ContDiffAt ℝ k L₀ (z,p.1)) (hu : p.2 ≠ 0) (hn : tilt (curry L₀ z) p ≠ 0)
    (he : ContDiffAt ℝ k e₀ z) (hs : ContDiffAt ℝ k s₀ (z,p)) :
    ContDiffAt ℝ k
      (fun x => unemit (e₀ x.1) (curry L₀ x.1) (curry S₀ x.1) x.2 (s₀ x)) (z,p) :=
  ((h.tendsCAt (l := pure ())).scri_unemit hl.tendsCAt hu hn he.tendsCAt hs.tendsCAt).contDiffAt

lemma Extensions.ContDiffAt.scri_emit_arg
    (h : ContDiffAt ℝ (k+1+1) S₀ (z,p))
    (hl : ContDiffAt ℝ (k+1) L₀ (z,p.1)) (hu : p.2 ≠ 0) (hn : tilt (curry L₀ z) p ≠ 0)
    (he : ContDiffAt ℝ k e₀ z) (b : Bill) :
    ContDiffAt ℝ k
      (fun x => emit (e₀ x.1.1) (curry L₀ x.1.1) (curry S₀ x.1.1) x.1.2 x.2) ((z,p),b) :=
  ((h.tendsCAt (l := pure ())).scri_emit_arg hl.tendsCAt hu hn he.tendsCAt b).contDiffAt

lemma Extensions.ContDiffAt.scri_unemit_arg
    (h : ContDiffAt ℝ (k+1+1) S₀ (z,p))
    (hl : ContDiffAt ℝ k L₀ (z,p.1)) (hu : p.2 ≠ 0) (hn : tilt (curry L₀ z) p ≠ 0)
    (he : ContDiffAt ℝ k e₀ z) (b : State) :
    ContDiffAt ℝ k
      (fun x => unemit (e₀ x.1.1) (curry L₀ x.1.1) (curry S₀ x.1.1) x.1.2 x.2) ((z,p),b) :=
  ((h.tendsCAt (l := pure ())).scri_unemit_arg hl.tendsCAt hu hn he.tendsCAt b).contDiffAt

end

section
open Scri.Extensions
variable {k : ℕ∞ω} {p : Sky} {S : Beam} {L : Tilt}

lemma cd_emit (e : ℝ)
    (h : ContDiffAt ℝ (k+1+1) S p)
    (hl : ContDiffAt ℝ (k+1) L p.1) (hu : p.2 ≠ 0) (hn : tilt L p ≠ 0)
    (b : Bill) :
    ContDiffAt ℝ k (Function.uncurry (emit e L S)) (p,b) := by
  have ht := (h.comp (e,p) contDiffAt_snd).scri_emit_arg
    (hl.comp (e,p.1) contDiffAt_snd) hu hn contDiffAt_id b
  exact ht.comp (f := fun q => ((e,q.1),q.2)) (p,b)
    ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)

lemma cd_unemit (e : ℝ)
    (h : ContDiffAt ℝ (k+1+1) S p)
    (hl : ContDiffAt ℝ k L p.1) (hu : p.2 ≠ 0) (hn : tilt L p ≠ 0)
    (b : State) :
    ContDiffAt ℝ k (Function.uncurry (unemit e L S)) (p,b) := by
  have ht := (h.comp (e,p) contDiffAt_snd).scri_unemit_arg
    (hl.comp (e,p.1) contDiffAt_snd) hu hn contDiffAt_id b
  exact ht.comp (f := fun q => ((e,q.1),q.2)) (p,b)
    ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)

end

/-! ### Charge integrals -/

section
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {z : P} {k : ℕ∞ω} {ι : Type*} {l : Filter ι}
    {f : ι → P × Sky → F} {f₀ : P × Sky → F}
    {b : ι → P × Q → F} {b₀ : P × Q → F} {a : ℝ}

/-- Varying integral on the generators. -/
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.scri_haul {v : ℝ} {u : Q}
    (hb : TendsCAt k l b b₀ (z,u)) (hk : k ≠ ω)
    (h : ∀ t ∈ uIcc a v, TendsCAt k l f f₀ (z,t,u)) :
    TendsCAt k l
      (fun i x => haul a (curry (b i) x.1) (curry (f i) x.1) x.2)
      (fun x => haul a (curry b₀ x.1) (curry f₀ x.1) x.2) (z,v,u) := by
  have ht (t : ℝ) (ht : t ∈ uIcc a v) :=
    ((tendsCAt_fst (p := ((z,v,u),t))).fst.prodMk
      (tendsCAt_snd.prodMk tendsCAt_fst.snd.snd)).andThen (h t ht)
  have hi := TendsCAt.integral (x := (z,v,u)) (tendsCAt_fixed (c := a)) tendsCAt_snd.fst ht hk
  exact (((tendsCAt_fst (p := (z,v,u))).prodMk tendsCAt_snd.snd).andThen hb).add hi

lemma Extensions.ContDiffAt.scri_haul {v : ℝ} {u : Q}
    (hb : ContDiffAt ℝ k b₀ (z,u)) (hk : k ≠ ω)
    (h : ∀ t ∈ uIcc a v, ContDiffAt ℝ k f₀ (z,t,u)) :
    ContDiffAt ℝ k (fun x => haul a (curry b₀ x.1) (curry f₀ x.1) x.2) (z,v,u) :=
  ((hb.tendsCAt (l := pure ())).scri_haul hk (fun t ht => (h t ht).tendsCAt)).contDiffAt

end

/-! ### The incoming hierarchy

Orders reached:
* mass and flux: k+3;
* Weyl two: k+2;
* Weyl three and its source: k+1;
* Weyl four and its source: k.

Here the proofs use successive additions of 1.
-/

namespace Ingoing
open Trace

section
variable {k : ℕ∞ω}

private lemma four : k+1+1+1+1 ≤ k+4 := by rw [add_assoc, add_assoc, add_assoc]; exact le_rfl
private lemma three : k+1+1+1 ≤ k+4 := le_self_add.trans four
private lemma twoMore : k+1+1 ≤ k+4 := le_self_add.trans three
private lemma oneMore : k+1 ≤ k+4 := le_self_add.trans twoMore
private lemma up (hk : k ≠ ω) : k+1 ≠ ω := WithTop.add_ne_top.mpr ⟨hk, by decide⟩

end

variable {k : ℕ∞ω} {ι P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {l : Filter ι} {z : P}
  {e : ι → P → ℝ} {e₀ : P → ℝ}
  {L : ι → P → Tilt} {L₀ : P → Tilt}
  {S : ι → P → Beam} {S₀ : P → Beam}
  {a : ℝ} {b : ι → P → Q → Bill} {b₀ : P → Q → Bill} {p : Sky}
  (h : Ingoing k l z e e₀ L L₀ S S₀ a b b₀ p)

include h

/- Often we let lemmas elaborate without an expected type (`: _`) since
higher-order unification under `curry` can be expensive here. -/

lemma tFlux :
    TendsCAt (k+1+1+1) l
      (fun i x => flux (L i x.1) (S i x.1) x.2)
      (fun x => flux (L₀ x.1) (S₀ x.1) x.2) (z,p) :=
  ((h.tS.of_le four).scri_flux (h.tL.of_le three) h.frame h.ne : _)

lemma tMass :
    TendsCAt (k+1+1+1) l
      (fun i x => (pay (e i x.1) (L i x.1) (S i x.1) a (b i x.1) x.2).mass)
      (fun x => (pay (e₀ x.1) (L₀ x.1) (S₀ x.1) a (b₀ x.1) x.2).mass) (z,p) :=
  (h.init.fst.of_le three).scri_haul (up (up (up h.order)))
    (fun _ ht => (h.cut ht).tFlux)

lemma tOne :
    TendsCAt (k+1+1) l
      (fun i x => weyl1 (e i x.1) (L i x.1) (S i x.1) x.2)
      (fun x => weyl1 (e₀ x.1) (L₀ x.1) (S₀ x.1) x.2) (z,p) :=
  ((h.tS.of_le four).scri_weyl1 (h.tL.of_le three) h.frame h.ne (h.scale.of_le twoMore) : _)

lemma tTwo :
    TendsCAt (k+1+1) l
      (fun i x => two (e i x.1) (L i x.1) (S i x.1)
        (pay (e i x.1) (L i x.1) (S i x.1) a (b i x.1)) x.2)
      (fun x => two (e₀ x.1) (L₀ x.1) (S₀ x.1)
        (pay (e₀ x.1) (L₀ x.1) (S₀ x.1) a (b₀ x.1)) x.2) (z,p) :=
  ((h.tS.of_le four).scri_weyl2 (h.tL.of_le twoMore) h.frame h.ne (h.scale.of_le twoMore)
    (h.tMass.of_le le_self_add) : _)

lemma tFee3 :
    TendsCAt (k+1) l
      (fun i x => fee3 (e i x.1) (L i x.1) (S i x.1)
        (pay (e i x.1) (L i x.1) (S i x.1) a (b i x.1)) x.2)
      (fun x => fee3 (e₀ x.1) (L₀ x.1) (S₀ x.1)
        (pay (e₀ x.1) (L₀ x.1) (S₀ x.1) a (b₀ x.1)) x.2) (z,p) :=
  ((h.tS.of_le oneMore).scri_source (h.tL.of_le oneMore) h.frame h.ne (h.scale.of_le oneMore)
    2 (h.tOne.of_le le_self_add) h.tTwo : _)

lemma tThird :
    TendsCAt (k+1) l
      (fun i x => (pay (e i x.1) (L i x.1) (S i x.1) a (b i x.1) x.2).third)
      (fun x => (pay (e₀ x.1) (L₀ x.1) (S₀ x.1) a (b₀ x.1) x.2).third) (z,p) :=
  (h.init.snd.fst.of_le oneMore).scri_haul (up h.order) (fun _ ht => (h.cut ht).tFee3)

lemma tFee4 :
    TendsCAt k l
      (fun i x => fee4 (e i x.1) (L i x.1) (S i x.1)
        (pay (e i x.1) (L i x.1) (S i x.1) a (b i x.1)) x.2)
      (fun x => fee4 (e₀ x.1) (L₀ x.1) (S₀ x.1)
        (pay (e₀ x.1) (L₀ x.1) (S₀ x.1) a (b₀ x.1)) x.2) (z,p) :=
  ((h.tS.of_le le_self_add).scri_source (h.tL.of_le le_self_add) h.frame h.ne
    (h.scale.of_le le_self_add) 3
    (h.tTwo.of_le (le_self_add.trans le_self_add)) h.tThird : _)

lemma tPay :
    TendsCAt k l
      (fun i x => pay (e i x.1) (L i x.1) (S i x.1) a (b i x.1) x.2)
      (fun x => pay (e₀ x.1) (L₀ x.1) (S₀ x.1) a (b₀ x.1) x.2) (z,p) := by
  have m := h.tMass.of_le (le_self_add.trans (le_self_add.trans le_self_add))
  have f := (h.init.snd.snd.of_le le_self_add).scri_haul h.order (fun _ ht => (h.cut ht).tFee4)
  exact m.prodMk ((h.tThird.of_le le_self_add).prodMk f)

lemma tBroadcast :
    TendsCAt k l
      (fun i x => broadcast (e i x.1) (L i x.1) (S i x.1) a (b i x.1) x.2)
      (fun x => broadcast (e₀ x.1) (L₀ x.1) (S₀ x.1) a (b₀ x.1) x.2) (z,p) :=
  ((h.tS.of_le twoMore).scri_emit (h.tL.of_le oneMore) h.frame h.ne
    (h.scale.of_le le_self_add) h.tPay : _)

end Ingoing

/-! ### Smoothness and charge transport -/

variable {L : Tilt} {S : Beam} {p : Sky} {a : ℝ} {b : Q → Bill}

private lemma slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × Sky → F} (h : ContDiffAt ℝ ∞ f (0,p)) :
    ContDiffAt ℝ ∞ (fun q => f (0,q)) p :=
  h.comp (f := fun q => (0,q)) p (contDiffAt_const.prodMk contDiffAt_id)

namespace Live
open AP.Extensions
open Trace

variable (h : Live L S (uIcc a p.1)) (e : ℝ) (hb : Cash b) (hu : p.2 ≠ 0)
include h hb hu

lemma cd_pay : ContDiffAt ℝ ∞ (pay e L S a b) p :=
  (slice (h.ingoing e hb hu).tPay.contDiffAt : _)

lemma cd_broadcast : ContDiffAt ℝ ∞ (broadcast e L S a b) p :=
  (slice (h.ingoing e hb hu).tBroadcast.contDiffAt : _)

lemma cd_fee3 : ContDiffAt ℝ ∞ (fee3 e L S (pay e L S a b)) p :=
  (slice (h.ingoing e hb hu).tFee3.contDiffAt : _)

lemma cd_fee4 : ContDiffAt ℝ ∞ (fee4 e L S (pay e L S a b)) p :=
  (slice (h.ingoing e hb hu).tFee4.contDiffAt : _)

omit h hb hu in
lemma cd_flux {I : Set ℝ} (hl : Live L S I) (hv : p.1 ∈ I) (hu : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (flux L S) p :=
  (hl.cd_tilt hv hu).mul
    (hl.cd_dot hv hu).ap_normSq

lemma laws : Laws e L S (pay e L S a b) p := by
  constructor
  · exact dvS_haul (fun u => (b u).mass) (fun _ hv => h.cd_flux hv hu)
  · exact dvS_haul (fun u => (b u).third)
      (fun _ hv => (h.mono (uIcc_subset_uIcc_left hv)).cd_fee3 e hb hu)
  · exact dvS_haul (fun u => (b u).fourth)
      (fun _ hv => (h.mono (uIcc_subset_uIcc_left hv)).cd_fee4 e hb hu)

end Live

namespace Trace

/-- At each cut reached, the charges continue to be smooth and admissible. -/
lemma cash_pay (e) {v} (h : Live L S (uIcc a v)) (hb : Cash b) :
    Cash (fun u => pay e L S a b (v,u)) :=
  (turns_pay e L h.spin a hb v).cash fun u hu =>
    (h.cd_pay (p := (v,u)) e hb hu).comp (f := fun y => (v,y)) u
      (contDiffAt_const.prodMk contDiffAt_id)

/-- The regularity of instantaneous charges, even on a single cut. -/
lemma cash_unemit (e) {s : Pt → State} (h : Live L S {a}) (hs : IsEquiv s)
    (hc : ∀ u : Q, u ≠ 0 → ContDiffAt ℝ ∞ (fun y => s (here (a,y))) u) :
    Cash (fun u => unemit e L S (a,u) (s (here (a,u)))) := by
  refine (turns_unemit e L h.spin hs a).cash (fun u hu => ?_)
  have hU := cd_unemit e (k := ∞) (h.cdS rfl _ hu) (h.cdL rfl) hu
    ((h.pos rfl _ hu).ne') (s (here (a,u)))
  exact hU.comp (f := fun y => ((a,y),s (here (a,y)))) u
    ((contDiffAt_const.prodMk contDiffAt_id).prodMk (hc u hu))

end Trace

end BlackHoleFormation.Pulse.AP.Scri

end
end

end OAI.MathematicalPhysics.VacuumCollapse
