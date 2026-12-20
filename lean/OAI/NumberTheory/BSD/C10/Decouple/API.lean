module
public import OAI.NumberTheory.BSD.C10.Query.W
public import OAI.NumberTheory.BSD.C10.Project.CapFinite
public import OAI.NumberTheory.BSD.C10.Stage.Basic
public import OAI.NumberTheory.BSD.C10.Stage.Supply
public import OAI.NumberTheory.BSD.C10.Sec.Ranks
public import OAI.NumberTheory.BSD.C09.Vol.Master

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Topology
open scoped OAI.NumberTheory.ShaFiniteness.Stage.Transport.External Quaternion

namespace OAI.NumberTheory.BSD.C10

/-- Pointwise degree in a single query direction. -/
def PConfig.h (p : PConfig) (X : QHerm p.A) (x : QCol p.A)
    {e : Engine} {E : e.External} (V : Formula e p.cfg E) : ℝ :=
  - capSup (p.rank X) (p.W X x) V

structure Decouple.Step (e : Engine) {I : Idx} {Ω : Sample} (r : XStage I Ω) (E : e.External)
    (κ C u η s w : ℝ) where
  t : XStage I Ω
  emb : r.p.Emb t.p
  B : t.B.submatrix emb.anc id = r.B
  X : ∀ x, (t.X x).submatrix emb.anc = r.varX ((κ * s) • 1) x
  split {R : Region I Ω} {loc} :
    r.Split R loc → ∃ loc', (∀ a, loc' (emb.anc a) = loc a) ∧ t.Split R loc'
  G : e.External
  amp : ∀ supply : Supply e, supply.Has G
  vol : G.lim.vol = 1
  J : Formula e r.cfg E → Formula e t.cfg (E ⊗ₓ G)
  mono : Monotone J
  le (V : Formula e r.cfg E) : (V.tr emb.hom).cyl G ≤ J V
  upper (V x) :
    t.p.rank (t.X x) (J V) ≤
      r.p.rank (r.X x) V + s * η * E.lim.vol
  lower (V x) :
    let f := fun v => ∑ i : I, capCost (r.p.rank (r.X x)) (r.p.W (r.X x) (r.B * QCol.e i)) V v v
    r.p.rank (r.X x) V - s * ((1 + η) * f u + C * (f w - f u)) - s * η * E.lim.vol ≤
      t.p.rank (t.varX (((1 - κ) * s) • 1) x) (J V)

/-- Interface for decoupling. -/
class Decouple : Prop where
  capFinite (p : PConfig) {X : QHerm p.A} (hX : p.OK X) (x : QCol p.A)
      {e : Engine} [e.Good] [e.N.Master] [e.Queryable] {E : e.External}
      (V : Formula e p.cfg E) :
    CapFinite (p.rank X) (p.W X x) V
  eventually_div_le (p : PConfig) {X : QHerm p.A} (hX : p.OK X) (I : Idx) (B : Matrix p.A I ℍ)
      {e : Engine} [e.Good] [e.N.Master] [e.Queryable] {E : e.External}
      (V : Formula e p.cfg E) {c : ℝ} (hc : ∑ i : I, p.h X (B * QCol.e i) V < c) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (p.rank (X + t • (1 : QHerm I).cong B) V - p.rank X V) / t ≤ c
  tendsto_div_ker (p : PConfig) {X : QHerm p.A} (hX : p.OK X) (I : Idx) (B : Matrix p.A I ℍ)
      {e : Engine} [e.Good] [e.N.Master] [e.Queryable] {E : e.External}
      (V : Formula e p.cfg E)
      (hV : ∀ᶠ t : ℝ in 𝓝[>] 0, p.rank (X + t • (1 : QHerm I).cong B) V = p.rank X V)
      {C : Cfg} {r : Pack palette} (f : Face C p.cfg r) (x : Exit r) :
    let K := V ⊓ Formula.exitPull f x ⊥
    Tendsto (fun t : ℝ => (p.rank (X + t • (1 : QHerm I).cong B) K - p.rank X K) / t)
      (𝓝[>] 0) (𝓝 (∑ i : I, p.h X (B * QCol.e i) K))
  recover (e : Engine) [e.Good] [e.N.Master] [e.Queryable] (I : Idx) {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 1) :
    ∃ C ≥ (1:ℝ), ∀ u ≥ (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ w ≥ u,
      ∀ Ω (r : XStage I Ω) E, Nonempty (Decouple.Step e r E κ C u η s w)

namespace PConfig
export Decouple (capFinite eventually_div_le tendsto_div_ker)
end PConfig

end OAI.NumberTheory.BSD.C10
