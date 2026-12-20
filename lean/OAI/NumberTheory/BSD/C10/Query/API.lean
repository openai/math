module
public import OAI.NumberTheory.BSD.C10.Query.W
public import OAI.NumberTheory.BSD.C10.Sec.Ranks
public import OAI.NumberTheory.BSD.C09.Vol.Master

set_option autoImplicit false
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage
open scoped NNReal Quaternion Matrix Matrix.Norms.Frobenius OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C10

/-- Properties of the formula-level pressure `PConfig.W`. -/
class QueryAPI : Prop where
  W_ok {e : Engine} [e.Good] [e.N.Master] [e.Queryable] {p : PConfig}
    {X : QHerm p.A} (hX : p.OK X) (b : QCol p.A) {E : e.P.External} :
    PressureOK (p.rank X) (p.W X b (e := e) (E := E))

  W_locallyLipschitz {e : Engine} [e.Good] [e.N.Master] [e.Queryable] {p : PConfig}
    {E : e.P.External} (P : Penalty (Formula e p.cfg E)) :
    LocallyLipschitzOn {z : QHerm p.A × QCol p.A × ℝ | p.OK z.1}
      (fun z => p.W z.1 z.2.1 z.2.2 P)

  W_antitone {e : Engine} [e.Good] [e.N.Master] [e.Queryable] {p : PConfig}
    {X Y : QHerm p.A} (hX : p.OK X) (h : X ≤ Y) (b : QCol p.A) (t : ℝ)
    {E : e.P.External} (P : Penalty (Formula e p.cfg E)) :
    p.W Y b t P ≤ p.W X b t P

  W_sub_le {e : Engine} [e.Good] [e.N.Master] [e.Queryable] {p : PConfig}
    {X Y : QHerm p.A} (hX : p.OK X) (h : X ≤ Y) (b : QCol p.A) (t : ℝ)
    {E : e.P.External} (P : Penalty (Formula e p.cfg E)) :
    p.W X b t P - p.W Y b t P ≤ P.sum fun U => p.rank X U - p.rank Y U

  W_embed {e : Engine} [e.Good] [e.N.Master] [e.Queryable] {p p' : PConfig}
    (f : p.Emb p') {Y : QHerm p'.A} (hY : p'.OK Y) (b : QCol p'.A) (t : ℝ)
    {E : e.P.External} (P : Penalty (Formula e p.cfg E)) :
    p'.W Y b t (P.push (·.tr f.hom)) =
      p.W (Y.submatrix f.anc) (b.submatrix f.anc id) t P

  W_scale {e : Engine} [e.Good] [e.N.Master] [e.Queryable] {p : PConfig}
    {X : QHerm p.A} (hX : p.OK X) {r : ℝ} (hr : 0 < r) (b : QCol p.A) (t : ℝ)
    {E : e.P.External} (P : Penalty (Formula e p.cfg E)) :
    p.W X (r • b) (r^2 * t) (P.scale (r^2)) = r^2 * p.W X b t P

  W_cyl {e : Engine} [e.Good] [e.N.Master] [e.Queryable] {p : PConfig}
    {X : QHerm p.A} (hX : p.OK X) (b : QCol p.A) (t : ℝ)
    {E : e.P.External} (F : e.P.External) (P : Penalty (Formula e p.cfg E)) :
    p.W X b t (P.push (·.cyl F)) = p.W X b t P * F.lim.vol

  W_iso {e : Engine} [e.Good] [e.N.Master] [e.Queryable] {p : PConfig}
    {X : QHerm p.A} (hX : p.OK X) (b : QCol p.A) (t : ℝ)
    {E F : e.P.External} (f : E ≅ₓ F) (P : Penalty (Formula e p.cfg E)) :
    p.W X b t (P.push (·.map f.hom)) = p.W X b t P

  W_limIso {e : Engine} [e.Good] [e.N.Master] [e.Queryable] {p : PConfig}
    {X : QHerm p.A} (hX : p.OK X) (b : QCol p.A) (t : ℝ)
    {E F : e.P.External} (f : E.lim ≅ₒ F.lim) (P : Penalty (Formula e p.cfg E)) :
    p.W X b t (P.push (·.mapLim (F := F) f.hom)) = p.W X b t P

  /-- Reading raw pressure at any realization and fresh shot by formula pressure
  at the corresponding link. -/
  rawW_realize (e : Engine) [e.Good] [e.N.Master] [e.Queryable]
    {p p' m : PConfig} (f : p.Emb p') (q : Shot.At p'.A) (fresh : f.Fresh q.emb)
    (v : p'.View m) {Y : QHerm p'.A} (hY : p'.OK Y) (hv : v.cov = Y) (t : ℝ)
    {E : e.P.External} (P : Penalty (Formula e p.cfg E)) :
    e.rawW m (q.push v.anc) t (P.push fun U => (U.eval (f.hom.trans v.hom)).lim) =
      p.W (Y.submatrix f.anc) ((Y.m * q.col).submatrix f.anc id) t P * (e.sec m.cfg).lim.vol

  /-- Reading rank after projection by two pressures. -/
  project_rank_inf {e : Engine} [e.Good] [e.N.Master] [e.Queryable]
    {p p' : PConfig} (f : p.Emb p') (q : Shot.At p'.A) (fresh : f.Fresh q.emb)
    {Y : QHerm p'.A} (hY : p'.OK Y) {d : ℝ} (hd : 0 < d)
    {E : e.P.External} (P : Penalty (Formula e p.cfg E)) (l : ℝ≥0)
    (U : Formula e p.cfg E) :
    let w := p.W (e := e) (E := E) (Y.submatrix f.anc) ((Y.m * q.col).submatrix f.anc id)
      (e.a * (d - Y.eval q.col))
    p'.rank Y (project p'.cfg q d (P.push (·.tr f.hom)) l ⊓ (U.tr f.hom).cyl _) =
      w (Penalty.one l U + P) - w (Penalty.one l ⊥ + P)

export QueryAPI (project_rank_inf)
namespace PConfig
export QueryAPI (W_ok W_locallyLipschitz W_antitone W_sub_le W_embed W_scale W_cyl W_iso W_limIso)
end PConfig
namespace Engine
export QueryAPI (rawW_realize)
end Engine

end OAI.NumberTheory.BSD.C10
