module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Cyl.ArrivalRegular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPush

/-!
# Arrival contracts

Clients can work under `[Cyl.API]`, providing all contracts of this file. See also
`Elementary` and `Regular` for elementary consequences, e.g.:

* `Tends.const`, `SourceTends.singleton`
* `Good.air`, `Good.regular`, `Good.face_mem`, `Good.label_face`, `Cyl.x_face`
* `Tends.face`/`label`/`gw`, `Tends.slab`
* `IsRay.src_mem`/`left`/`deriv_pos`/`sub`, `Ray.Same` API
* `Winner.active`.

All fields below are exported (or aliased) for dot notation, e.g. `h.causal_ambient`
for `h : c.Good k M`.

Providers are collected (file `Proof`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Cyl

set_option autoImplicit false

open scoped Extensions.Matrix

open Set Filter Kerr
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching

/-! ### Pointwise scri cone algebra -/

class ScriConeAPI : Prop where
  wav_scri {c : Cyl} {k M : ℕ} {z : V 4} :
    c.Good k M → z ∈ c.dom → x z = 0 →
    Bichar.Wav (c.g z) (-grad x z)
  gen_causal {c : Cyl} {k M : ℕ} {z : V 4} :
    c.Good k M → z ∈ c.dom → x z = 0 →
    c.lor.causal z (c.gen z)
  gen_null {c : Cyl} {k M : ℕ} {z : V 4} :
    c.Good k M → z ∈ c.dom → x z = 0 →
    bil (c.g z) (c.gen z) (c.gen z) = 0
  dx_nonpos {c : Cyl} {k M : ℕ} {z v : V 4} :
    c.Good k M → z ∈ c.dom → x z = 0 → c.lor.causal z v →
    fderiv ℝ x z v ≤ 0
  dx_neg {c : Cyl} {k M : ℕ} {z v : V 4} :
    c.Good k M → z ∈ c.dom → x z = 0 → c.lor.time z v →
    fderiv ℝ x z v < 0
  dx_tangent {c : Cyl} {k M : ℕ} {z v : V 4} :
    c.Good k M → z ∈ c.dom → x z = 0 → c.lor.causal z v →
    fderiv ℝ x z v = 0 → v = v 0 • c.gen z

namespace Good
export ScriConeAPI (wav_scri gen_causal gen_null dx_nonpos dx_neg dx_tangent)
end Good

/-! ### Wall barriers and causal convexity -/

class BarrierAPI : Prop where
  regular_ambient (c : Cyl) :
    c.lor.Regular 1 c.ambient
  temporal_ambient (c : Cyl) :
    c.lor.TemporalOn (fun y : V 4 => y 0) c.ambient
  goodOn {c : Cyl} {k M : ℕ} :
    c.Good k M → c.lor.GoodOn c.dom
  temporal {c : Cyl} {k M : ℕ} :
    c.Good k M → c.lor.TemporalOn (fun y : V 4 => y 0) c.dom
  causal_time {c : Cyl} {k M : ℕ} {P Q : V 4} :
    c.Good k M → c.Causal P Q → P 0 ≤ Q 0
  causal_time_lt {c : Cyl} {k M : ℕ} {P Q : V 4} :
    c.Good k M → c.Causal P Q → P ≠ Q → P 0 < Q 0
  chron_time {c : Cyl} {k M : ℕ} {P Q : V 4} :
    c.Good k M → c.Chron P Q → P 0 < Q 0
  causal_convex {c : Cyl} {k M : ℕ} {P Q z : V 4} :
    c.Good k M → P ∈ c.dom → Q ∈ c.dom →
    c.lor.Causal c.ambient P z → c.lor.Causal c.ambient z Q → z ∈ c.dom
  causal_ambient {c : Cyl} {k M : ℕ} {P Q : V 4} :
    c.Good k M → P ∈ c.dom → Q ∈ c.dom →
    (c.lor.Causal c.ambient P Q ↔ c.Causal P Q)
  chron_univ {c : Cyl} {k M : ℕ} {P Q : V 4} :
    c.Good k M → P ∈ c.dom → Q ∈ c.dom →
    (c.lor.Chron univ P Q ↔ c.Chron P Q)
  chron_ambient {c : Cyl} {k M : ℕ} {P Q : V 4} :
    c.Good k M → P ∈ c.dom → Q ∈ c.dom →
    (c.lor.Chron c.ambient P Q ↔ c.Chron P Q)
  pushUp {c : Cyl} {k M : ℕ} :
    c.Good k M → c.lor.PushUp c.dom
  chron_open {c : Cyl} {k M : ℕ} {P Q : V 4} :
    c.Good k M → c.Chron P Q →
    ∀ᶠ y in 𝓝[c.dom ×ˢ c.dom] (P, Q), c.Chron y.1 y.2
  chron_positive {c : Cyl} {k M : ℕ} {P Q : V 4} :
    c.Good k M → c.Chron P Q → 0 < x P
  causal_scri {c : Cyl} {k M : ℕ} {P Q : V 4} :
    c.Good k M → c.Causal P Q → x P = 0 → x Q = 0
  causal_out {c : Cyl} {k M : ℕ} {P Q : V 4} :
    c.Good k M → c.Outflow → c.Causal P Q → P ≠ Q → x P < c.w
  causal_in {c : Cyl} {k M : ℕ} {P Q : V 4} :
    c.Good k M → c.Inflow → c.Causal P Q → P ≠ Q → x Q < c.w
  causal_positive {c : Cyl} {k M : ℕ} {P Q : V 4} :
    c.Good k M → c.Causal P Q → 0 < x Q →
    c.lor.Causal {y ∈ c.dom | 0 < x y} P Q
  chron_restrict {c : Cyl} {k M : ℕ} {P Q : V 4} :
    c.Good k M → c.Chron P Q → 0 < x Q →
    c.lor.Chron {y ∈ c.dom | 0 < x y} P Q
  causal_inner {c : Cyl} {k M : ℕ} {P Q : V 4} :
    c.Good k M → c.Causal P Q → x P ∈ Ioo 0 c.w → x Q ∈ Ioo 0 c.w →
    c.lor.Causal {y ∈ c.dom | x y ∈ Ioo 0 c.w} P Q
  chron_inner {c : Cyl} {k M : ℕ} {P Q : V 4} :
    c.Good k M → c.Chron P Q → x P ∈ Ioo 0 c.w → x Q ∈ Ioo 0 c.w →
    c.lor.Chron {y ∈ c.dom | x y ∈ Ioo 0 c.w} P Q
  causal_of_chron {c : Cyl} {k M : ℕ} {P Q : V 4} :
    c.Good k M → c.Chron P Q → c.Causal P Q

export BarrierAPI (regular_ambient temporal_ambient)

namespace Good
export BarrierAPI (goodOn temporal causal_time causal_time_lt chron_time causal_convex
  causal_ambient chron_univ chron_ambient pushUp chron_open chron_positive causal_scri causal_out
  causal_in causal_positive chron_restrict causal_inner chron_inner causal_of_chron)
end Good

/-! ### Intrinsic causality on scri -/

class GeneratorAPI : Prop where
  causal_face {c : Cyl} {k M : ℕ} {s t t' : ℝ} {n : V 3} :
    c.Good k M → s ∈ c.times → rad n = 1 → t ∈ c.times → t ≤ t' →
    c.Causal (c.face s t n) (c.face s t' n)
  causal_label {c : Cyl} {k M : ℕ} {P Q : V 4} {s : ℝ} :
    c.Good k M → c.Causal P Q → x P = 0 → s ∈ c.times →
    c.label s Q = c.label s P

namespace Good
export GeneratorAPI (causal_face causal_label)
end Good

/-! ### Chronological stability -/

class ChronStableAPI : Prop where
  chron {c : Cyl} {k M : ℕ} {P Q : V 4} {ι : Type} {l : Filter ι} {cs : ι → Cyl} {Ps Qs : ι → V 4} :
    Tends k M l cs c → c.Chron P Q → Tendsto Ps l (𝓝 P) → Tendsto Qs l (𝓝 Q) →
    (∀ᶠ i in l, Ps i ∈ (cs i).dom ∧ Qs i ∈ (cs i).dom) →
    ∀ᶠ i in l, (cs i).Chron (Ps i) (Qs i)
  chronFuture {c : Cyl} {k M : ℕ} {S : Set (V 4)} {Q : V 4} {ι : Type} {l : Filter ι}
      {cs : ι → Cyl} {Ss : ι → Set (V 4)} {Qs : ι → V 4} :
    Tends k M l cs c → SourceTends l cs c Ss S → Q ∈ c.chronFuture S →
    Tendsto Qs l (𝓝 Q) → (∀ᶠ i in l, Qs i ∈ (cs i).dom) →
    ∀ᶠ i in l, Qs i ∈ (cs i).chronFuture (Ss i)
  escape_scri {c : Cyl} {k M : ℕ} {P : V 4} {ι : Type} {l : Filter ι} {cs : ι → Cyl}
      {Ps : ι → V 4} :
    Tends k M l cs c → P ∈ c.dom → x P = 0 →
    Tendsto Ps l (𝓝 P) → (∀ᶠ i in l, Ps i ∈ (cs i).dom) →
    ∃ qs, Tendsto qs l (𝓝 P) ∧ ∀ᶠ i in l,
      x (qs i) = 0 ∧ (cs i).Causal (Ps i) (qs i) ∧
      (0 < x (Ps i) → (cs i).Chron (Ps i) (qs i))

namespace Tends
export ChronStableAPI (chron chronFuture escape_scri)
end Tends

/-! ### Causal stability -/

class CausalStableAPI : Prop where
  causal {c : Cyl} {k M : ℕ} {P Q : V 4} {ι : Type} {l : Filter ι} {cs : ι → Cyl}
      {Ps Qs : ι → V 4} [l.NeBot] :
    Tends k M l cs c → P 0 ∈ c.times →
    Tendsto Ps l (𝓝 P) → Tendsto Qs l (𝓝 Q) →
    (∀ᶠ i in l, (cs i).Causal (Ps i) (Qs i)) → c.Causal P Q
  isClosed_causal {c : Cyl} {k M : ℕ} :
    c.Good k M → IsClosed {y : V 4 × V 4 | c.Causal y.1 y.2}
  ultra {c : Cyl} {S : Set (V 4)} {ι : Type} {u : Ultrafilter ι} {cs : ι → Cyl}
      {Ss : ι → Set (V 4)} {Ps : ι → V 4} :
    SourceTends u cs c Ss S → (∀ᶠ i in u, Ps i ∈ Ss i) →
    ∃ y ∈ S, Tendsto Ps u (𝓝 y)
  future {c : Cyl} {k M : ℕ} {S : Set (V 4)} {Q : V 4} {ι : Type} {l : Filter ι} {cs : ι → Cyl}
      {Ss : ι → Set (V 4)} {Qs : ι → V 4} [l.NeBot] :
    Tends k M l cs c → SourceTends l cs c Ss S →
    Tendsto Qs l (𝓝 Q) → (∀ᶠ i in l, Qs i ∈ (cs i).future (Ss i)) →
    Q ∈ c.future S
  isClosed_future {c : Cyl} {k M : ℕ} {S : Set (V 4)} :
    c.Good k M → IsCompact S → IsClosed (c.future S)

namespace Tends
export CausalStableAPI (causal future)
end Tends

namespace Good
export CausalStableAPI (isClosed_causal isClosed_future)
end Good

namespace SourceTends
export CausalStableAPI (ultra)
end SourceTends

/-! ### Rays -/

class TravelAPI : Prop where
  causalOn {c : Cyl} {k M : ℕ} {r : Ray} :
    c.IsRay r → c.Good k M → c.lor.CausalOn r.pos (Icc r.a r.b)
  causal {c : Cyl} {k M : ℕ} {r : Ray} :
    c.IsRay r → c.Good k M → c.Causal r.src r.dst
  scale {c : Cyl} {k M : ℕ} {r : Ray} {s : ℝ} :
    c.IsRay r → c.Good k M → 0 < s → c.IsRay (r.scale s)
  endsScale {c : Cyl} {k M : ℕ} {r : Ray} {s : ℝ} :
    c.Ends r → c.Good k M → 0 < s → c.Ends (r.scale s)
  winnerScale {c : Cyl} {k M : ℕ} {r : Ray} {S : Set (V 4)} {s : ℝ} :
    c.Winner S r → c.Good k M → 0 < s → c.Winner S (r.scale s)
  wave_scale {c : Cyl} {k M : ℕ} {r : Ray} {s t : ℝ} :
    c.IsRay r → c.Good k M → 0 < s → t ∈ Icc r.a r.b →
    c.wave (r.scale s) t = s • c.wave r t
  weight_scale {c : Cyl} {k M : ℕ} {r : Ray} {s : ℝ} :
    c.IsRay r → c.Good k M → 0 < s →
    c.weight (r.scale s) = s * c.weight r
  endCov_scale {c : Cyl} {k M : ℕ} {r : Ray} {s : ℝ} :
    c.IsRay r → c.Good k M → 0 < s → c.endCov (r.scale s) = c.endCov r
  vel_causal {c : Cyl} {k M : ℕ} {r : Ray} {t : ℝ} :
    c.IsRay r → c.Good k M → t ∈ Icc r.a r.b →
    c.lor.causal (r.pos t) (c.vel r t)
  vel_null {c : Cyl} {k M : ℕ} {r : Ray} {t : ℝ} :
    c.IsRay r → c.Good k M → t ∈ Icc r.a r.b →
    bil (c.g (r.pos t)) (c.vel r t) (c.vel r t) = 0
  wav {c : Cyl} {k M : ℕ} {r : Ray} {t : ℝ} :
    c.IsRay r → c.Good k M → t ∈ Icc r.a r.b →
    Bichar.Wav (c.g (r.pos t)) (c.wave r t)
  wave_vel {c : Cyl} {k M : ℕ} {r : Ray} {t : ℝ} :
    c.IsRay r → c.Good k M → t ∈ Icc r.a r.b →
    ∃ μ : ℝ, μ < 0 ∧ c.wave r t = μ • (c.g (r.pos t) *ᵥ c.vel r t)
  common {c : Cyl} {k M : ℕ} {r r' : Ray} :
    c.IsRay r → c.Good k M → c.IsRay r' →
    (∀ h ∈ Ico r.a r.b, 0 < x (r.pos h)) →
    (∀ h ∈ Ico r'.a r'.b, 0 < x (r'.pos h)) →
    r.src = r'.src → r.mom r.a = r'.mom r'.a →
    EqOn r.f r'.f (Icc r.a (min r.b r'.b))
  unique {c : Cyl} {k M : ℕ} {r r' : Ray} :
    c.Ends r → c.Good k M → c.Ends r' →
    r.src = r'.src → r.mom r.a = r'.mom r'.a → r.Same r'
  not_wall {c : Cyl} {k M : ℕ} {r : Ray} {t : ℝ} :
    c.Ends r → c.Good k M → c.Outflow → t ∈ Icc r.a r.b → x (r.pos t) < c.w

namespace IsRay
export TravelAPI (causalOn causal scale wave_scale weight_scale endCov_scale vel_causal vel_null
  wav wave_vel common)
end IsRay

namespace Ends
export TravelAPI (unique not_wall)
end Ends

alias Ends.scale := TravelAPI.endsScale
alias Winner.scale := TravelAPI.winnerScale

/-! ### Strict push-up by endpoint variation -/

class VariationAPI : Prop where
  vary_src {c : Cyl} {k M : ℕ} {r : Ray} {v : V 4} {γ : ℝ → V 4} :
    c.IsRay r → c.Good k M → r.a < r.b →
    γ 0 = r.src → HasDerivWithinAt γ v (Ici 0) 0 → c.wave r r.a ⬝ᵥ v < 0 →
    ∀ᶠ h in 𝓝[>] 0, γ h ∈ c.dom → c.Chron (γ h) r.dst
  vary_dst {c : Cyl} {k M : ℕ} {r : Ray} {v : V 4} {γ : ℝ → V 4} :
    c.IsRay r → c.Good k M → r.a < r.b →
    γ 0 = r.dst → HasDerivWithinAt γ v (Ici 0) 0 → 0 < c.wave r r.b ⬝ᵥ v →
    ∀ᶠ h in 𝓝[>] 0, γ h ∈ c.dom → c.Chron r.src (γ h)

namespace IsRay
export VariationAPI (vary_src vary_dst)
end IsRay

/-! ### Transversality at scri -/

class TransverseAPI : Prop where
  transverse {c : Cyl} {k M : ℕ} {r : Ray} :
    c.Ends r → c.Good k M → fderiv ℝ x r.dst (c.vel r r.b) < 0
  weight_pos {c : Cyl} {k M : ℕ} {r : Ray} :
    c.Ends r → c.Good k M → 0 < c.weight r
  endCov_gen {c : Cyl} {k M : ℕ} {r : Ray} :
    c.Ends r → c.Good k M → c.endCov r ⬝ᵥ c.gen r.dst = 1
  endCov_wav {c : Cyl} {k M : ℕ} {r : Ray} :
    c.Ends r → c.Good k M → Bichar.Wav (c.g r.dst) (c.endCov r)
  endCov_vel {c : Cyl} {k M : ℕ} {r : Ray} :
    c.Ends r → c.Good k M →
    c.endCov r =
      (bil (c.g r.dst) (c.vel r r.b) (c.gen r.dst))⁻¹ • (c.g r.dst *ᵥ c.vel r r.b)
  positive {c : Cyl} {k M : ℕ} {r : Ray} {t : ℝ} :
    c.IsRay r → c.Good k M → 0 < x r.src → t ∈ Ico r.a r.b → 0 < x (r.pos t)
  ends {c : Cyl} {k M : ℕ} {r : Ray} :
    c.IsRay r → c.Good k M → 0 < x r.src → x r.dst = 0 → c.Ends r

namespace Ends
export TransverseAPI (transverse weight_pos endCov_gen endCov_wav endCov_vel)
end Ends

namespace IsRay
export TransverseAPI (positive ends)
end IsRay

/-! ### Ray compactness -/

class CompactAPI : Prop where
  ray_ultra {c : Cyl} {k M : ℕ} {a b d : ℝ} {ι : Type} {u : Ultrafilter ι} {cs : ι → Cyl}
      {rs : ι → Ray} :
    Tends k M u cs c →
    Tendsto (fun i => (rs i).a) u (𝓝 a) → Tendsto (fun i => (rs i).b) u (𝓝 b) →
    a ∈ c.times → (∀ᶠ i in u, (cs i).IsRay (rs i)) →
    0 < d → Tendsto (fun i => rad ((rs i).mom (rs i).a)) u (𝓝 d) →
    ∃ ray, c.IsRay ray ∧ ray.a = a ∧ ray.b = b ∧ Ray.Tends u rs ray
  wave {c : Cyl} {k M : ℕ} {r : Ray} {t : ℝ} {ι : Type} {l : Filter ι} {cs : ι → Cyl}
      {rs : ι → Ray} {ts : ι → ℝ} :
    Tends k M l cs c → c.IsRay r → Ray.Tends l rs r → t ∈ Icc r.a r.b →
    Tendsto ts l (𝓝 t) → (∀ᶠ i in l, (cs i).IsRay (rs i) ∧ ts i ∈ Icc (rs i).a (rs i).b) →
    Tendsto (fun i => (cs i).wave (rs i) (ts i)) l (𝓝 (c.wave r t))
  vel {c : Cyl} {k M : ℕ} {r : Ray} {t : ℝ} {ι : Type} {l : Filter ι} {cs : ι → Cyl}
      {rs : ι → Ray} {ts : ι → ℝ} :
    Tends k M l cs c → c.IsRay r → Ray.Tends l rs r → t ∈ Icc r.a r.b →
    Tendsto ts l (𝓝 t) → (∀ᶠ i in l, (cs i).IsRay (rs i) ∧ ts i ∈ Icc (rs i).a (rs i).b) →
    Tendsto (fun i => (cs i).vel (rs i) (ts i)) l (𝓝 (c.vel r t))
  weight {c : Cyl} {k M : ℕ} {r : Ray} {ι : Type} {l : Filter ι} {cs : ι → Cyl} {rs : ι → Ray} :
    Tends k M l cs c → c.Ends r → Ray.Tends l rs r → (∀ᶠ i in l, (cs i).IsRay (rs i)) →
    Tendsto (fun i => (cs i).weight (rs i)) l (𝓝 (c.weight r))
  endCov {c : Cyl} {k M : ℕ} {r : Ray} {ι : Type} {l : Filter ι} {cs : ι → Cyl} {rs : ι → Ray} :
    Tends k M l cs c → c.Ends r → Ray.Tends l rs r → (∀ᶠ i in l, (cs i).IsRay (rs i)) →
    Tendsto (fun i => (cs i).endCov (rs i)) l (𝓝 (c.endCov r))

namespace Tends
export CompactAPI (ray_ultra wave vel weight endCov)
end Tends

/-! ### Lifting nonchronological causal curves -/

class LiftAPI : Prop where
  chron_after {c : Cyl} {k M : ℕ} {r : Ray} {Q : V 4} :
    c.Ends r → c.Good k M → c.Causal r.dst Q → r.dst ≠ Q → c.Chron r.src Q
  lift {c : Cyl} {k M : ℕ} {a b : ℝ} {γ : ℝ → V 4} :
    c.Good k M → a ≤ b → c.lor.CausalOn γ (Icc a b) → MapsTo γ (Icc a b) c.dom →
    0 < x (γ a) → γ a ≠ γ b → ¬ c.Chron (γ a) (γ b) →
    ∃ ray, c.IsRay ray ∧ ray.src = γ a ∧ ray.dst = γ b ∧
      ∀ h ∈ Icc a b, γ h 0 ∈ Icc ray.a ray.b ∧ ray.pos (γ h 0) = γ h
  lift_causal {c : Cyl} {k M : ℕ} {P Q : V 4} :
    c.Good k M → c.Causal P Q → 0 < x P → P ≠ Q → ¬ c.Chron P Q →
    ∃ ray, c.IsRay ray ∧ ray.src = P ∧ ray.dst = Q
  lift_scri {c : Cyl} {k M : ℕ} {P Q : V 4} :
    c.Good k M → c.Causal P Q → 0 < x P → x Q = 0 → ¬ c.Chron P Q →
    ∃ ray, c.Ends ray ∧ ray.src = P ∧ ray.dst = Q
  after {c : Cyl} {k M : ℕ} {P Q z : V 4} :
    c.Good k M → c.Causal P Q → 0 < x P → x Q = 0 →
    c.Causal Q z → Q ≠ z → c.Chron P z

namespace Ends
export LiftAPI (chron_after)
end Ends

namespace Good
export LiftAPI (lift lift_causal lift_scri)
end Good

alias Good.chron_after := LiftAPI.after

/-! ### Winners and active covectors -/

class FrontAPI : Prop where
  winner {c : Cyl} {k M : ℕ} {S : Set (V 4)} {Q : V 4} :
    c.Front S Q → c.Good k M → c.Source S → ∃ ray, c.Winner S ray ∧ ray.dst = Q
  active {c : Cyl} {k M : ℕ} {S : Set (V 4)} {Q : V 4} :
    c.Front S Q → c.Good k M → c.Source S → ∃ p', c.Active S Q p'
  front {c : Cyl} {k M : ℕ} {r : Ray} {S : Set (V 4)} :
    c.Winner S r → c.Good k M → c.Front S r.dst
  activeFront {c : Cyl} {k M : ℕ} {S : Set (V 4)} {Q p : V 4} :
    c.Active S Q p → c.Good k M → c.Front S Q
  active_of_terminal {c : Cyl} {k M : ℕ} {S : Set (V 4)} {P Q v : V 4} {a b : ℝ} {γ : ℝ → V 4} :
    c.Good k M → P ∈ S → 0 < x P →
    x Q = 0 → Q ∉ c.chronFuture S →
    a < b → c.lor.CausalOn γ (Icc a b) → MapsTo γ (Icc a b) c.dom →
    c.Causal P (γ a) → γ b = Q →
    HasDerivWithinAt γ v (Icc a b) b → v ≠ 0 →
    c.Active S Q ((bil (c.g Q) v (c.gen Q))⁻¹ • (c.g Q *ᵥ v))
  endsActive {c : Cyl} {k M : ℕ} {r : Ray} {S : Set (V 4)} :
    c.Ends r → c.Good k M → c.Source S →
    r.src ∈ c.future S → r.dst ∉ c.chronFuture S →
    c.Active S r.dst (c.endCov r)

namespace Front
export FrontAPI (winner active)
end Front

namespace Winner
export FrontAPI (front)
end Winner

namespace Good
export FrontAPI (active_of_terminal)
end Good

alias Active.front := FrontAPI.activeFront
alias Ends.active := FrontAPI.endsActive

/-! ### Cut time -/

class CutAPI : Prop where
  full_of_reaches {c : Cyl} {k M : ℕ} {S : Set (V 4)} {s : ℝ} :
    c.Good k M → s ∈ c.times →
    (∀ n', rad n' = 1 → c.Reaches S s n') → c.Full S
  cut_mem {c : Cyl} {k M : ℕ} {S : Set (V 4)} {s : ℝ} {n : V 3} :
    c.Reaches S s n → c.Good k M → c.Source S → s ∈ c.times → rad n = 1 →
    c.cut S s n ∈ c.times
  cut_interior {c : Cyl} {k M : ℕ} {S : Set (V 4)} {s : ℝ} {n : V 3} :
    c.Reaches S s n → c.Good k M → c.Source S → s ∈ c.times → rad n = 1 →
    c.cut S s n ∈ interior c.times
  front {c : Cyl} {k M : ℕ} {S : Set (V 4)} {s : ℝ} {n : V 3} :
    c.Reaches S s n → c.Good k M → c.Source S → s ∈ c.times → rad n = 1 →
    c.Front S (c.face s (c.cut S s n) n)
  future_face {c : Cyl} {k M : ℕ} {S : Set (V 4)} {s t : ℝ} {n : V 3} :
    c.Good k M → c.Source S → s ∈ c.times → rad n = 1 →
    (c.face s t n ∈ c.future S ↔ c.Reaches S s n ∧ c.cut S s n ≤ t)
  chronFuture_face {c : Cyl} {k M : ℕ} {S : Set (V 4)} {s t : ℝ} {n : V 3} :
    c.Good k M → c.Source S → s ∈ c.times → rad n = 1 →
    (c.face s t n ∈ c.chronFuture S ↔ c.Reaches S s n ∧ c.cut S s n < t)
  front_face {c : Cyl} {k M : ℕ} {S : Set (V 4)} {s t : ℝ} {n : V 3} :
    c.Good k M → c.Source S → s ∈ c.times → rad n = 1 →
    (c.Front S (c.face s t n) ↔ c.Reaches S s n ∧ c.cut S s n = t)
  cut_label {c : Cyl} {k M : ℕ} {S : Set (V 4)} {Q : V 4} {s : ℝ} :
    c.Front S Q → c.Good k M → c.Source S → s ∈ c.times →
    c.cut S s (c.label s Q) = Q 0
  reaches {c : Cyl} {k M : ℕ} {S : Set (V 4)} {Q : V 4} {s : ℝ} :
    c.Front S Q → c.Good k M → s ∈ c.times → c.Reaches S s (c.label s Q)

namespace Good
export CutAPI (full_of_reaches future_face chronFuture_face front_face)
end Good

namespace Reaches
export CutAPI (cut_mem cut_interior front)
end Reaches

namespace Front
export CutAPI (cut_label reaches)
end Front

/-! ### Stability of cuts and winners -/

class CutStableAPI : Prop where
  reaches {c : Cyl} {k M : ℕ} {S : Set (V 4)} {s : ℝ} {n : V 3} {ι : Type} {l : Filter ι}
      {cs : ι → Cyl} {Ss : ι → Set (V 4)} {ss : ι → ℝ} {ns : ι → V 3} :
    Tends k M l cs c → SourceTends l cs c Ss S → c.Reaches S s n → s ∈ c.times → rad n = 1 →
    Tendsto ss l (𝓝 s) → Tendsto ns l (𝓝 n) →
    (∀ᶠ i in l, ss i ∈ (cs i).times ∧ rad (ns i) = 1) →
    ∀ᶠ i in l, (cs i).Reaches (Ss i) (ss i) (ns i)
  cut {c : Cyl} {k M : ℕ} {S : Set (V 4)} {s : ℝ} {n : V 3} {ι : Type} {l : Filter ι}
      {cs : ι → Cyl} {Ss : ι → Set (V 4)} {ss : ι → ℝ} {ns : ι → V 3} :
    Tends k M l cs c → SourceTends l cs c Ss S → c.Reaches S s n → s ∈ c.times → rad n = 1 →
    Tendsto ss l (𝓝 s) → Tendsto ns l (𝓝 n) →
    (∀ᶠ i in l, ss i ∈ (cs i).times ∧ rad (ns i) = 1) →
    Tendsto (fun i => (cs i).cut (Ss i) (ss i) (ns i)) l (𝓝 (c.cut S s n))
  full {c : Cyl} {k M : ℕ} {S : Set (V 4)} {s : ℝ} {ι : Type} {l : Filter ι} {cs : ι → Cyl}
      {Ss : ι → Set (V 4)} :
    Tends k M l cs c → SourceTends l cs c Ss S → s ∈ c.times → c.Full S →
    ∀ᶠ i in l, (cs i).Full (Ss i)
  cut_continuousOn {c : Cyl} {k M : ℕ} {S : Set (V 4)} {s : ℝ} :
    c.Full S → c.Good k M → c.Source S → s ∈ c.times →
    ContinuousOn (c.cut S s) {n' | rad n' = 1}
  front {c : Cyl} {k M : ℕ} {S : Set (V 4)} {Q : V 4} {ι : Type} {l : Filter ι} {cs : ι → Cyl}
      {Ss : ι → Set (V 4)} {Qs : ι → V 4} [l.NeBot] :
    Tends k M l cs c → SourceTends l cs c Ss S →
    Tendsto Qs l (𝓝 Q) → (∀ᶠ i in l, (cs i).Front (Ss i) (Qs i)) →
    c.Front S Q
  front_points {c : Cyl} {k M : ℕ} {S : Set (V 4)} {s : ℝ} {n : V 3} {ι : Type} {l : Filter ι}
      {cs : ι → Cyl} {Ss : ι → Set (V 4)} {Qs : ι → V 4} {ss : ι → ℝ} {ns : ι → V 3} :
    Tends k M l cs c → SourceTends l cs c Ss S → c.Reaches S s n → s ∈ c.times → rad n = 1 →
    Tendsto ss l (𝓝 s) → Tendsto ns l (𝓝 n) →
    (∀ᶠ i in l, ss i ∈ (cs i).times ∧ rad (ns i) = 1) →
    (∀ᶠ i in l, (cs i).Front (Ss i) (Qs i) ∧ (cs i).label (ss i) (Qs i) = ns i) →
    Tendsto Qs l (𝓝 (c.face s (c.cut S s n) n))
  winner_ultra {c : Cyl} {k M : ℕ} {S : Set (V 4)} {Q : V 4} {d : ℝ} {ι : Type}
      {u : Ultrafilter ι} {cs : ι → Cyl} {Ss : ι → Set (V 4)} {rs : ι → Ray} :
    Tends k M u cs c → SourceTends u cs c Ss S →
    Tendsto (fun i => (rs i).dst) u (𝓝 Q) → (∀ᶠ i in u, (cs i).Winner (Ss i) (rs i)) →
    0 < d → Tendsto (fun i => rad ((rs i).mom (rs i).a)) u (𝓝 d) →
    ∃ ray, c.Winner S ray ∧ ray.dst = Q ∧ Ray.Tends u rs ray
  active_ultra {c : Cyl} {k M : ℕ} {S : Set (V 4)} {Q : V 4} {ι : Type} {u : Ultrafilter ι}
      {cs : ι → Cyl} {Ss : ι → Set (V 4)} {Qs ps : ι → V 4} :
    Tends k M u cs c → SourceTends u cs c Ss S →
    Tendsto Qs u (𝓝 Q) → (∀ᶠ i in u, (cs i).Active (Ss i) (Qs i) (ps i)) →
    ∃ p', c.Active S Q p' ∧ Tendsto ps u (𝓝 p')
  active_upper {c : Cyl} {k M : ℕ} {S : Set (V 4)} {Q : V 4} {ι : Type} {l : Filter ι}
      {cs : ι → Cyl} {Ss : ι → Set (V 4)} {Qs : ι → V 4} :
    Tends k M l cs c → SourceTends l cs c Ss S → Tendsto Qs l (𝓝 Q) →
    ∀ O, IsOpen O → {p' | c.Active S Q p'} ⊆ O →
    ∀ᶠ i in l, {p' | (cs i).Active (Ss i) (Qs i) p'} ⊆ O
  compact_active {c : Cyl} {k M : ℕ} {S : Set (V 4)} {Q : V 4} :
    c.Good k M → c.Source S → IsCompact {p' | c.Active S Q p'}

namespace Tends
export CutStableAPI (reaches cut full front front_points winner_ultra active_ultra active_upper)
end Tends

namespace Full
export CutStableAPI (cut_continuousOn)
end Full

namespace Good
export CutStableAPI (compact_active)
end Good

/-! ### Cap sources -/

class EdgeAPI : Prop where
  source {c : Cyl} {k M j : ℕ} {f : V 3 → ℝ} :
    c.Edge j f → c.Good k M → c.Source (c.cap f)
  sourceTends {c : Cyl} {k M j : ℕ} {f : V 3 → ℝ} {ι : Type} {l : Filter ι} {cs : ι → Cyl}
      {fs : ι → V 3 → ℝ} :
    EdgeTends j l cs c fs f → Tends k M l cs c →
    SourceTends l cs c (fun i => (cs i).cap (fs i)) (c.cap f)
  normal {c : Cyl} {k M j : ℕ} {r : Ray} {f : V 3 → ℝ} :
    c.IsRay r → c.Good k M → c.Edge j f → 1 ≤ j →
    r.src ∈ c.cap f → r.dst ∉ c.chronFuture (c.cap f) → r.a < r.b →
    r.a = 0 ∧ r.src = edgePt f (ang r.src) ∧
    ∃ μ : ℝ, 0 < μ ∧ r.mom r.a = μ • edgeMom f (ang r.src)
  normalized {c : Cyl} {k M j : ℕ} {r : Ray} {f : V 3 → ℝ} :
    c.Winner (c.cap f) r → c.Good k M → c.Edge j f → 1 ≤ j →
    ∃ ray, c.Winner (c.cap f) ray ∧ ray.src = r.src ∧ ray.dst = r.dst ∧
      c.endCov ray = c.endCov r ∧ ray.a = 0 ∧
      ray.src = edgePt f (ang r.src) ∧ ray.mom 0 = edgeMom f (ang r.src)
  launch {c : Cyl} {k M j : ℕ} {Q : V 4} {f : V 3 → ℝ} :
    c.Edge j f → c.Good k M → 1 ≤ j →
    Q ∈ c.future (c.cap f) → Q ∉ c.chronFuture (c.cap f) → 0 < Q 0 →
    ∃ ray n', c.IsRay ray ∧ ray.dst = Q ∧ rad n' = 1 ∧ ray.a = 0 ∧
      ray.src = edgePt f n' ∧ ray.mom 0 = edgeMom f n'
  launch_from {c : Cyl} {k M j : ℕ} {Q : V 4} {f : V 3 → ℝ} {n : V 3} :
    c.Edge j f → c.Good k M → 1 ≤ j → rad n = 1 →
    c.Causal (edgePt f n) Q → Q ∉ c.chronFuture (c.cap f) → 0 < Q 0 →
    ∃ ray, c.IsRay ray ∧ ray.dst = Q ∧ ray.a = 0 ∧
      ray.src = edgePt f n ∧ ray.mom 0 = edgeMom f n

namespace Edge
export EdgeAPI (source launch launch_from)
end Edge

namespace IsRay
export EdgeAPI (normal)
end IsRay

namespace Winner
export EdgeAPI (normalized)
end Winner

alias EdgeTends.source := EdgeAPI.sourceTends

/-! ### Combined interface -/

class API : Prop where
  toScriConeAPI : ScriConeAPI
  toBarrierAPI : BarrierAPI
  toGeneratorAPI : GeneratorAPI
  toChronStableAPI : ChronStableAPI
  toCausalStableAPI : CausalStableAPI
  toTravelAPI : TravelAPI
  toVariationAPI : VariationAPI
  toTransverseAPI : TransverseAPI
  toCompactAPI : CompactAPI
  toLiftAPI : LiftAPI
  toFrontAPI : FrontAPI
  toCutAPI : CutAPI
  toCutStableAPI : CutStableAPI
  toEdgeAPI : EdgeAPI

attribute [instance] API.toScriConeAPI API.toBarrierAPI API.toGeneratorAPI API.toChronStableAPI
  API.toCausalStableAPI API.toTravelAPI API.toVariationAPI API.toTransverseAPI API.toCompactAPI
  API.toLiftAPI API.toFrontAPI API.toCutAPI API.toCutStableAPI API.toEdgeAPI

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Cyl
