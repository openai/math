module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Firewall
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.MR.Field
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Firewall

/-!
# Firewall at chamber fields

At the last optical trim, we measure the expanding chamber using
the actual fields on the arc. There is a proxy field tracking it on
the collar. We translate the firewall law to this setup, including
comparison of differentiated measurements — using a proxy variation
independently of the proxy field, **not** requiring that the proxy family
is coherently differentiable.

For the last restoration of calibrated data we also allow a knob
adjustment (think: narrowing the west-mark aperture) which is invisible
to the east meters.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab

open Filter Set SmoothBranching.Ultra Cal Branching.Stab.MR SmoothBranching.Stab.MR Ha
open scoped Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "Field" => Ground (EAlg.Ten ℝ)

@[expose] public section

def clean (s : Shell) (δ : ℝ) : Set (V 4) :=
  Cyl.revT ⁻¹' collar s δ

/-- The old dirt on the expanding side is kept through a landing: only
dirt on the shrinking side is added. -/
def Conserves (b a : Shell) : Prop :=
  ∀ z, rad (sp z) ≤ 0.211 →
    a.rev.i - a.rev.fi =ᶠ[𝓝 z] b.rev.i - b.rev.fi

def Suitable (e : Env) (b : Shell) (v : Field) : Prop :=
  Function.Periodic v b.P ∧ Clean (depth e) univ v

/-- Pair of fields, actual and slow. Used for the field itself and for
variations. -/
structure Shadow (e : Env) (b : Shell) (δ : ℝ) (u v : Field) : Prop where
  left : Suitable e b u
  right : Suitable e b v
  agree : EqOn u.uncurry v.uncurry (clean b δ)

variable [SiteCore]

/-- Landing assumptions for the firewall. -/
structure Visit (e : Env) (b : Shell) (v₀ : Field) (a : Hy Shell) (u : Hy Field) : Prop where
  depth_eq : e.design.J = e.θ.J
  header : Header e.farm (cap false) b
  cd : Cyl.IsCd (depth e) b.g
  suitable : Suitable e b v₀
  shares : EqOn b.e (met v₀) eastWindow
  actual_header : Ev (Header e.farm (cap false) a)
  actual_p : Ev (a.p = b.p)
  actual_cd : Ev (Cyl.IsCd (depth e) a.g)
  low : TendsCOn 1 uf (fun _ => a.e) b.e eastWindow
  dirt : Ev (Conserves b a)
  shares_actual : Ev (EqOn a.e (met u) eastWindow)

/-- Proxy assumptions for the firewall. -/
structure Blend (e : Env) (b : Shell) (v₀ : Field) (u v : Hy Field) (δ : Hy ℝ) : Prop where
  pos : Ev (0 < δ)
  tiny : Near (𝓝 0) δ
  fields : Ev (Shadow e b δ u v)
  pace : Approach (depth e) univ uf (fun _ => δ⁻¹ • (v - v₀)) 0

/-- Conclusions. -/
structure Buffer (e : Env) (s : Site) (d : EastDevice) (a : Hy Shell)
    (u v : Hy Field) (δ : Hy ℝ) (k : Hy (Hb.Knob → ℝ)) : Prop where
  live : Ev (d.Live (met u) k)
  differentiated : Ev (∀ x y, Shadow e s.shell δ x y → ∀ dk,
    EqOn (d.dval (met u) k (dmet u x) dk) (d.dval (met v) k (dmet v y) dk) ↑d.rows)
  retained {c ci : Hy Bichar.Corr}
      (ht : HeaderLimit e.farm (cap false) a.rev c ci s.shell.rev)
      (hz : Ev (d.Zero (met u) k)) {t : Hy Site}
      (hs : Ev (t.shell = a))
      (hr : Ev (t.record = d.update a.e k s.record)) :
    Ev (∀ k', EqOn k k' ↑d.keys → EastMount e t d k')

/-- The conclusion of applying the firewall law at chamber fields. -/
class BufferAPI : Prop where
  buffer {e : Env} {s : Site} {d : EastDevice} {a : Hy Shell} {v₀ : Field} {u v : Hy Field}
      {δ : Hy ℝ} {k₀} {k : Hy (Hb.Knob → ℝ)} :
    Visit e s.shell v₀ a u → Blend e s.shell v₀ u v δ →
    PolicyLicense e → Fireproof e →
    EastMount e s d k₀ → e.policy.Special s d k₀ →
    AtKeys ↑d.keys uf @k k₀ →
    Buffer e s d a u v δ k

namespace Visit

export BufferAPI (buffer)
end Visit

end

public lemma Conserves.dirty {b a : Shell} (h : Conserves b a) :
    a.rev.dirty = b.rev.dirty := by
  ext z
  simp only [Shell.dirty, mem_inter_iff, mem_ofPred, and_congr_right_iff]
  intro hz
  rw [← not_iff_not, notMem_tsupport_iff_eventuallyEq, notMem_tsupport_iff_eventuallyEq]
  exact ⟨(h z hz).symm.trans, (h z hz).trans⟩

variable {e : Env} {b : Shell}

public lemma clean_rev {δ : ℝ} {z : V 4} (hz : z ∈ collar b δ) :
    Cyl.revT z ∈ clean b δ := by
  rwa [clean, mem_preimage, Cyl.revT_revT]

section

variable [SiteCore] [HeaderWorld] [HeaderFace]
    {φ : Farm} {r : ℝ} (hb : Header φ r b) {δ : ℝ} (hd : δ < 0.001)

include hb hd

public lemma collar_rad {z : V 4} (hz : z ∈ collar b δ) : rad (sp z) < 0.105 := by
  change rad (sp z) - b.rev.sheet.r (z 0) (angle (sp z)) < δ at hz
  have h' := hb.rev.front.band (z 0) (angle (sp z))
  linarith [h'.2]

public lemma clean_rad {y : V 4} (hy : y ∈ clean b δ) :
    0.14 ≤ radF (sp y) := by
  have h : Cyl.revT y ∈ collar b δ := hy
  have hz := collar_rad hb hd h
  rw [Cyl.sp_revT] at hz
  rw [le_radF_iff (by norm_num) (by norm_num)]
  exact hz.le.trans (by norm_num [rflip])

public lemma clean_sub : clean b δ ⊆ eastWindow :=
  fun _ hy => le_trans (by norm_num) (clean_rad hb hd hy)

end

variable {v₀ : Field} {u v : Hy Field} {δ : Hy ℝ}

public lemma Blend.slow (h : Blend e b v₀ u v δ) (h₀ : Suitable e b v₀) :
    Approach (depth e) univ uf @v v₀ := by
  have ht := (h.pace.smul h.tiny.tendsto).add h₀.2.approach
  rw [smul_zero, zero_add] at ht
  exact ht.congr (h.pos.mono fun hp => by dsimp only; rw [smul_inv_smul₀ hp.ne', sub_add_cancel])

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Firewall
