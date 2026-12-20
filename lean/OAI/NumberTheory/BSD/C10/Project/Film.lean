module
public import OAI.NumberTheory.BSD.C10.Project.Sound
public import OAI.NumberTheory.BSD.C10.Project.Sharp
public import OAI.NumberTheory.BSD.C10.Outer.Laws
public import OAI.NumberTheory.BSD.C10.Loss.Weigh
public import OAI.NumberTheory.BSD.C10.Sec.Ranks
public import OAI.NumberTheory.BSD.C09.Vol.Master
public import OAI.NumberTheory.BSD.C10.Stability.Steady
import OAI.NumberTheory.BSD.C10.Outer.Visible
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import OAI.NumberTheory.BSD.C10.Project.Rays

set_option autoImplicit false

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Transport OAI.NumberTheory.HeckeWeil.AR Filter Topology
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace OAI.NumberTheory.BSD.C10

section

variable {e : Engine} {Ω : Sample} {X : XSystem e Ω}
  {M : Stage} [M.Tensor] [M.Full] {P : Carrier e.L M}

namespace Outer

variable (O : Outer X P)

/-- A beam of query pressures which obey the pressure laws
and agree on templates with stage pressures. -/
structure Works (B : P.Beam) : Prop where
  pressure (I : Idx) [Nonempty I] (E : e.L.Obj) (x : QCol I) :
    PressureOK len (B.W I E x)
  W_embed {I : Idx} [Nonempty I] {E : e.External} (s : X.Sel) (x : QCol I) (t : ℝ)
      (p : Penalty (X.Tpl s I E)) :
    B.W I E.lim x t (p.push (O.embed s)) = (X.space s I).W 0 x t p

/-- Vertical degrees recovered from a working beam.
Within-cube properties, plus comparison with templates. -/
structure Film (π : P.Profile) : Prop extends π.Sound where
  W_embed {I : Idx} [Nonempty I] {E : e.External} (s : X.Sel) (x : QCol I) (t : ℝ)
      (p : Penalty (X.Tpl s I E)) :
    π.W I E.lim x t (p.push (O.embed s)) = (X.space s I).W 0 x t p
  W_start {I : Idx} [Nonempty I] {E : e.External}
      {s : X.Sel} {r : XStage .unit Ω} (j : r.Emb (X.stage s))
      (x : QCol I) (t : ℝ) (p : Penalty (Formula e (r.pow I).cfg E)) :
    π.W I E.lim x t (p.push (O.start j)) = (r.pow I).W 0 x t p
  vis (I : Idx) [Nonempty I] (E : e.External) (a) :
    O.Vis I E a ↔ π.Visible I E.lim a
  reg_embed (s : X.Sel) {I : Idx} [Nonempty I] {E : e.External} (V : X.Tpl s I E) :
    (π.D I E.lim).reg (O.embed s V)
  /-- Upper derivative bound by degree in positive directions. -/
  rate (s : X.Sel) {I : Idx} [Nonempty I] {E : e.External} (V : X.Tpl s I E)
      {Z} (hZ : 0 ≤ Z) {b : ℝ} (hb : ⟪(π.D I E.lim).d (O.embed s V),Z⟫ < b) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      (X.space s I).rho (t • Z) V - (X.space s I).rho 0 V < t * b
  rate_start {I : Idx} [Nonempty I] {E : e.External}
      {s : X.Sel} {r : XStage .unit Ω} (j : r.Emb (X.stage s))
      (V : Formula e (r.pow I).cfg E)
      {Z} (hZ : 0 ≤ Z) {b : ℝ} (hb : ⟪(π.D I E.lim).d (O.start j V),Z⟫ < b) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      (r.pow I).rho (t • Z) V - (r.pow I).rho 0 V < t * b
  /-- Sharp approximation: in rank, derivative matrix and degree matrix. -/
  approx (s₀ : X.Sel) (I : Idx) [Nonempty I] (E : e.External)
      {a} (ha : (π.D I E.lim).reg a) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ≥ s₀, ∃ (V : X.Tpl s I E) (d : QHerm I), (X.space s I).Sharp V d ∧
      dist (O.embed s V) a < ε ∧
      dist d ((π.D I E.lim).d a) < ε ∧
      dist ((π.D I E.lim).d (O.embed s V)) ((π.D I E.lim).d a) < ε

omit [M.Full] in
/-- Penalty with image targets can be read at one selection. -/
theorem exists_penalty [O.Good] {I : Idx} {E : e.External}
    (p : Penalty (P.base I E).Cut) (hp : ∀ a ∈ p, a ∈ O.image I E) :
    ∀ᶠ s in atTop, ∃ q : Penalty (X.Tpl s I E), q.push (O.embed s) = p := by
  filter_upwards [(eventually_all_finite p.finite_mem).mpr
    (fun a ha => O.eventually_mem_range (hp a ha))] with s hs
  obtain ⟨q,_,h⟩ := p.exists_push (fun _ => True) (O.embed s (I := I) (E := E)) fun a ha =>
    (hs a ha).imp fun _ h => ⟨trivial,h⟩
  exact ⟨q,h⟩

variable {O} {I : Idx} [Nonempty I] {E : e.External}

omit [M.Full] in
theorem Works.F_embed [O.Good] {B : P.Beam} (h : O.Works B)
    (s : X.Sel) (x : QCol I) (V : X.Tpl s I E) (t u : ℝ) :
    B.F I E.lim x (O.embed s V) t u = (X.space s I).F 0 x V t u :=
  capCost_transport _ (O.len_embed s) (h.W_embed s x) V t u

namespace Film

variable {π : P.Profile} (h : O.Film π)
include h

theorem works : O.Works π.toBeam := ⟨h.pressure,h.W_embed⟩

theorem regularUSC (I : Idx) [Nonempty I] (A : e.L.Obj) (Z : QHerm I) (hZ : 0 ≤ Z) :
    ((π.D I A).scalar Z hZ).RegularUSC :=
  h.toSound.usc I A hZ

theorem reg_start {s : X.Sel} {r : XStage .unit Ω} (j : r.Emb (X.stage s))
    (V : Formula e (r.pow I).cfg E) :
    (π.D I E.lim).reg (O.start j V) :=
  h.reg_embed s _

theorem deriv_le (s : X.Sel) (V : X.Tpl s I E) {Z} (hZ : 0 ≤ Z) {d : ℝ}
    (hd : HasDerivWithinAt (fun t : ℝ => (X.space s I).rho (t • Z) V) d (Set.Ici 0) 0) :
    d ≤ ⟪(π.D I E.lim).d (O.embed s V),Z⟫ := by
  rw [Project.hasRightDeriv_iff] at hd
  refine le_of_forall_gt_imp_ge_of_dense fun _ hb => le_of_tendsto hd ?_
  filter_upwards [h.rate s V hZ hb, self_mem_nhdsWithin] with t ht ht'
  rw [div_le_iff₀' ht', zero_smul]
  exact ht.le

theorem sharp_le (s : X.Sel) {V : X.Tpl s I E} {d}
    (hV : (X.space s I).Sharp V d) :
    d ≤ (π.D I E.lim).d (O.embed s V) :=
  QHerm.le_iff.mpr fun x => by
    have hx := QHerm.rankOne_nonneg x
    simpa using h.deriv_le s V hx (hV.deriv hx)

theorem approx_seq (s₀ : X.Sel) (I : Idx) [Nonempty I] (E : e.External)
    {a} (ha : (π.D I E.lim).reg a) :
    ∃ (s : ℕ → X.Sel) (V : ∀ n, X.Tpl (s n) I E) (d : ℕ → QHerm I),
      (∀ n, s₀ ≤ s n) ∧
      (∀ n, (X.space (s n) I).Sharp (V n) (d n)) ∧
      Tendsto (fun n => O.embed (s n) (V n)) atTop (𝓝 a) ∧
      Tendsto d atTop (𝓝 ((π.D I E.lim).d a)) ∧
      Tendsto (fun n => (π.D I E.lim).d (O.embed (s n) (V n))) atTop
        (𝓝 ((π.D I E.lim).d a)) := by
  obtain ⟨ε,_,hp,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose s hs using fun n => h.approx s₀ I E ha (hp n)
  choose V d hd hv hd' hv' using fun n => (hs n).2
  exact ⟨s,V,d,fun n => (hs n).1,hd,
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (hv n).le) ht),
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (hd' n).le) ht),
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (hv' n).le) ht)⟩

variable [O.Good]

theorem visible (I : Idx) [Nonempty I] (A : e.L.Obj) (a) :
    O.Visible I A a ↔ π.Visible I A a :=
  let E : e.External := .ofLim e.ultra A
  (O.vis_iff_visible (E := E)).symm.trans (h.vis I E a)

theorem F_embed (s : X.Sel) (x : QCol I) (V : X.Tpl s I E) (t u : ℝ) :
    π.F I E.lim x (O.embed s V) t u = (X.space s I).F 0 x V t u :=
  h.works.F_embed s x V t u

theorem F_start {s : X.Sel} {r : XStage .unit Ω} (j : r.Emb (X.stage s))
    (x : QCol I) (V : Formula e (r.pow I).cfg E) (t u : ℝ) :
    π.F I E.lim x (O.start j V) t u = (r.pow I).F 0 x V t u :=
  capCost_transport _ (O.len_start j) (h.W_start j x) V t u

theorem eval_embed (s : X.Sel) (V : X.Tpl s I E) (x : QCol I) :
    ((π.D I E.lim).d (O.embed s V)).eval x =
      -capSup ((X.space s I).rho 0) ((X.space s I).W 0 x) V := by
  rw [h.toSound.eval I E.lim x (h.reg_embed s V)]
  exact congrArg (fun f => -sSup (Set.range f)) (funext fun _ => h.F_embed s x V ..)

theorem eval_start {s : X.Sel} {r : XStage .unit Ω} (j : r.Emb (X.stage s))
    (V : Formula e (r.pow I).cfg E) (x : QCol I) :
    ((π.D I E.lim).d (O.start j V)).eval x =
      -capSup ((r.pow I).rho 0) ((r.pow I).W 0 x) V := by
  rw [h.toSound.eval I E.lim x (h.reg_start j V)]
  exact congrArg (fun f => -sSup (Set.range f)) (funext fun _ => h.F_start j x V ..)

end Film
end Outer
end

class Recovery : Prop where
  exists_film {e : Engine} [e.Good] [e.N.Master] [e.Queryable]
      {Ω : Sample} {X : XSystem e Ω}
      {M : Stage} [M.Tensor] [M.Full] [M.TensorFlat] [M.TensorVol]
      {P : Carrier e.L M} [P.Good] {O : Outer X P} [O.Good]
      {B : P.Beam} (h : O.Works B) :
    ∃ D, O.Film ⟨B, D⟩
  stable {e : Engine} [e.Good] [e.N.Master] [e.Queryable]
      {Ω : Sample} {X : XSystem e Ω}
      {M : Stage} [M.Tensor] [M.Full] [M.TensorFlat] [M.TensorVol]
      {P : Carrier e.L M} [P.Good] {O : Outer X P} [O.Good]
      {π : P.Profile} (h : O.Film π) (v : π.Vertical) :
    π.Stable X.supply

namespace Outer.Works
export Recovery (exists_film)
end Outer.Works

namespace Outer.Film
export Recovery (stable)
end Outer.Film

end OAI.NumberTheory.BSD.C10
