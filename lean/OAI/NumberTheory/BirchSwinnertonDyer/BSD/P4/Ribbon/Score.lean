module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Control

/-!
# Countable scores for ribbon control

At each order `n` take a geometry score (linearly bounded on geometric
families); then overall score also includes footprint count (polynomially
bounded on Ctrl families). Qualitative requirements (validity,
field levels, finite range of coefficient stencils) can be kept separately
when using diagonal selections. The useful converse thus allows a change
of argument starting with **any** controlled family.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-- Geometric bounds with spoke derivative at order `n`. -/
structure Rated (r : Ribbon) (n : ℕ) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  coeff : |r.coeff.radius| ≤ R
  scale : |r.scale| ≤ Real.exp R
  inv_scale : |r.scale⁻¹| ≤ Real.exp R
  base (x) : (r.base x).BoundedBy (Real.exp R)
  time (x g t) : 0 < r.edge x g t → |t| ≤ R
  deriv (x g t) : |iteratedDeriv n (r.edge x g) t| ≤ Real.exp R

lemma Rated.mono {r n R T} (h : Rated r n R) (e : R ≤ T) : Rated r n T :=
  have E := Real.exp_le_exp.mpr e
  ⟨h.nonneg.trans e, h.coeff.trans e, h.scale.trans E, h.inv_scale.trans E,
   fun x => (h.base x).mono E, fun x g t hp => (h.time x g t hp).trans e,
   fun x g t => (h.deriv x g t).trans E⟩

variable {I : Type} {u v : I → ℝ} {r : I → Ribbon} {C : Context}


lemma Geo.rated (g : Geo u r) (n : ℕ) :
    ∃ R : I → ℝ, Lin u R ∧ ∀ i, Rated (r i) n (R i) := by
  obtain ⟨c,hc,C⟩ := g.coeff.radius
  obtain ⟨s,_,S⟩ := g.scale.bound
  obtain ⟨t,_,T⟩ := g.inv_scale.bound
  obtain ⟨B,hb,hB⟩ := g.bases.pole_bound
  obtain ⟨b,_,B'⟩ := hb.bound
  obtain ⟨P,hp,hP⟩ := g.edges.radius
  obtain ⟨p,_,P'⟩ := hp
  obtain ⟨D,hd,hD⟩ := g.edges.deriv n
  obtain ⟨d,_,D'⟩ := hd.bound
  let m := max (max (max c s) (max t b)) (max p d)
  refine ⟨_, ((Lin.const u 1).add (Lin.refl _).abs).const_mul m, fun i =>
    ⟨mul_nonneg (hc.trans (by simp [m])) (by positivity), (C i).trans ?_,
     (S i).trans ?_, (T i).trans ?_,
     fun x => (hB (i,x)).mono ((le_abs_self _).trans ((B' (i,x)).trans ?_)),
     fun x a y he => (hP (i,x) a y he).trans ((le_abs_self _).trans ((P' (i,x)).trans ?_)),
     fun x a y => (hD (i,x) a y).trans ((le_abs_self _).trans ((D' (i,x)).trans ?_))⟩⟩
  all_goals
    try apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simp [m]


/-- Numerical geometry at order `n`. -/
def gaugeSize (n : ℕ) (r : Ribbon) : ℝ :=
  sInf {R | Rated r n R} + 1

lemma Rated.gaugeSize {r : Ribbon} {n R} (h : Rated r n R) :
    Rated r n (r.gaugeSize n) := by
  obtain ⟨x,hx,e⟩ := exists_lt_of_csInf_lt (s := {R | Rated r n R}) ⟨_,h⟩
    (show _ < r.gaugeSize n by simp [Ribbon.gaugeSize])
  exact Rated.mono hx e.le

lemma Rated.bound {r : Ribbon} {n R} (h : Rated r n R) :
    r.gaugeSize n ≤ R + 1 :=
  add_le_add_left (csInf_le ⟨0, fun _ h => Rated.nonneg h⟩ h) 1

lemma Good.gaugeSize {r : Ribbon} {d s} (h : r.Good d s) (n : ℕ) :
    Rated r n (r.gaugeSize n) := by
  obtain ⟨R,_,b⟩ := (Geo.const (fun _ : Unit => 0) h).rated n
  exact (b ()).gaugeSize


lemma Geo.gaugeSize (g : Geo u r) (n : ℕ) : Lin u (fun i => (r i).gaugeSize n) := by
  obtain ⟨R,hR,b⟩ := g.rated n
  apply (hR.add (Lin.const u 1)).of_le'
  intro i
  rw [abs_of_nonneg (b i).gaugeSize.nonneg]
  exact (b i).bound

/-- Non-numeric controls. -/
structure Stencil (r : I → Ribbon) : Prop where
  bare : (Set.range (fun i => (r i).coeff.bare)).Finite
  bases : ∃ F, ∀ i : I × ℝ, ((r i.1).base i.2).AtLevel F
  edges : ∃ F, ∀ i : I × ℝ, ((r i.1).edge i.2).AtLevel F

lemma Geo.stencil (g : Geo u r) : Stencil r :=
  ⟨g.coeff.bare,g.bases.pole_level,g.edges.level⟩

lemma Stencil.geo (g : Stencil r) (R : ℕ → I → ℝ) (hR : ∀ n, Lin u (R n))
    (b : ∀ n i, Rated (r i) n (R n i)) : Geo u r where
  bases := ⟨g.bases,_,(hR 0).exp.comp Prod.fst,fun i => (b 0 _).base i.2⟩
  edges := {
    level := g.edges
    radius := ⟨_,(hR 0).comp Prod.fst,fun i => (b 0 _).time i.2⟩
    deriv k := ⟨_,(hR k).exp.comp Prod.fst,fun i => (b k _).deriv i.2⟩ }
  coeff := ⟨g.bare, (hR 0).of_le' (fun i => (b 0 i).coeff)⟩
  scale := (hR 0).exp.of_le' (fun i => (b 0 i).scale)

  inv_scale := (hR 0).exp.of_le' (fun i => (b 0 i).inv_scale)

/-- Score at term `n` (includes footprint size). -/
def score (C : Context) (n : ℕ) (r : Ribbon) : ℝ :=
  max (r.gaugeSize n) (r.support C.R.ref).card

lemma Ctrl.score (g : Ctrl C u r) (n : ℕ) : Poly u (fun i => (r i).score C n) :=
  (g.toGeo.gaugeSize n).poly.max g.card

lemma Stencil.ctrl (g : Stencil r) (hv : ∀ i, (r i).Valid C)
    (hs : ∀ n, Lin u (fun i => (r i).score C n)) :
    Ctrl C u r := by
  refine ⟨g.geo _ hs (fun n i => ((hv i).gaugeSize n).mono (le_max_left ..)), hv,
    (hs 0).poly.of_le' (fun i => ?_)⟩
  rw [abs_of_nonneg (by positivity)]
  exact le_max_right ..

lemma Ctrl.of_score (g : Ctrl C u r) (hs : ∀ n, Lin v (fun i => (r i).score C n)) :
    Ctrl C v r :=
  g.toGeo.stencil.ctrl g.valid hs

/-! ## When rectangular, a lone score suffices -/

lemma edge_eq_zero_of_empty {r : Ribbon} (h : r.leaves = ∅) (x) : r.edge x = 0 :=
  r.edge_of_notMem (by rw [h]; exact Finset.notMem_empty x)

lemma Rated.change {r : Ribbon} (h : r.leaves = ∅) {n R}
    (e : Rated r n R) (m : ℕ) : Rated r m R :=
  ⟨e.nonneg,e.coeff,e.scale,e.inv_scale,e.base,e.time,
    fun x a t => by
      rw [edge_eq_zero_of_empty h]
      change |iteratedDeriv m (0 : ℝ → ℝ) t| ≤ _
      simpa using (Real.exp_pos R).le⟩


lemma gaugeSize_zero {r : Ribbon} (h : r.leaves = ∅) (n : ℕ) :
    r.gaugeSize n = r.gaugeSize 0 := by
  have e : {R | Rated r n R} = {R | Rated r 0 R} :=
    Set.ext (fun _ => ⟨(·.change h _), (·.change h _)⟩)
  rw [gaugeSize, e]; rfl

lemma Stencil.geo_single (g : Stencil r) (hv : ∀ i, (r i).Valid C)
    (h : ∀ i, (r i).leaves = ∅) (hs : Lin u (fun i => (r i).gaugeSize 0)) :
    Geo u r :=
  g.geo (fun _ i => (r i).gaugeSize 0) (fun _ => hs)
    (fun n i => ((hv i).gaugeSize 0).change (h i) n)

lemma Stencil.single (bare : (Set.range (fun i => (r i).coeff.bare)).Finite)
    (level : ∃ F, ∀ i x, ((r i).base x).AtLevel F)
    (h : ∀ i, (r i).leaves = ∅) :
    Stencil r :=
  ⟨bare, level.imp (fun _ e _ => e _ _),
    ⟨Classical.ofNonempty,fun i => by rw [edge_eq_zero_of_empty (h i.1)]; exact Spoke.AtLevel.const _ 0⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
