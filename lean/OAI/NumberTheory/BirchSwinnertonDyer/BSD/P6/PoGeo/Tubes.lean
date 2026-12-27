module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Plus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Bubble.Tube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen.Cone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TotalTopology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Strip
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

noncomputable section


/-!
# Topological tubes at the central sheet and auxiliary point

## Square cusp interface and metric patch geometry
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.PoGeo

open Common Plate CategoryTheory AlgebraicGeometry Ad.Door
open scoped Common.Analytic

variable {d : ℕ}

lemma open_contains {R : Type} [CommRing R] {X : Sch R}
    (a : R →+* ℂ) (D : X.OpenSub) : IsOpen {x : X.pt a | D.contains x} := by
  simp_rw [D.contains_local]
  exact D.opens.isOpen.preimage (X.continuous_support a)

namespace Specimen.Good

variable {p : Specimen d ℂ} (h : p.Good) (b : BaseLeaf d ℂ)

/-- Open metric patch for a CY. -/
def glade : TopologicalSpace.Opens (h.Y.pt (.id ℂ)) where
  carrier := {z | z.Window b}
  is_open' := by
    have e (z : p.Y.pt (.id ℂ)) : z.Window b ↔ (p.window b).basicOpen.contains z :=
      (window_spans_iff (p := p) b).symm
    change IsOpen {z : p.Y.pt (.id ℂ) | z.Window b}
    simp_rw [e]
    exact open_contains (.id ℂ) (p.window b).basicOpen

theorem glade_embed :
    ∃ (I : Type) (_ : Finite I) (f : h.Y ⟶ QP.ps ℂ I) (i : I),
      IsClosedImmersion f.hom.scheme.left ∧
      ∀ z : h.Y.pt (.id ℂ),
        z ∈ h.glade b ↔ PS.Point.InChart (f.pt _ z) i := by
  obtain ⟨I,hI,f,i,hf,H⟩ := p.window_embed b
  exact ⟨I,hI,⟨f⟩,i,hf,fun z => (H z).symm⟩

theorem glade_window (z : h.glade b) : z.1.Window b := z.2

theorem glade_chart (z : h.glade b) : z.1.InChart 0 := (h.glade_window b z).choose

theorem glade_w (z : h.glade b) : (h.glade_chart b z).W ≠ 0 :=
  (h.glade_window b z).choose_spec.1.ne_zero

/-- Local coordinate map. -/
def peek (z : h.glade b) : (U b.g).pt (.id ℂ) :=
  ⟨(h.glade_chart b z).X,(h.glade_window b z).choose_spec.2⟩

theorem glade_deck {z : h.Y.pt (.id ℂ)} (hz : z ∈ h.glade b) :
    h.deck.pt _ z ∈ h.glade b := YPoint.window_turn hz

theorem peek_deck (z : h.glade b) :
    h.peek b ⟨h.deck.pt _ z.1,h.glade_deck b z.2⟩ = h.peek b z := rfl

end Specimen.Good

def BaseLeaf.gauge (b : BaseLeaf d ℂ) (x : Fin d → ℂ) : ℝ :=
  ‖b.g.eval x‖^2 / (max 1 ‖x‖)^branchDegree d

def pale (z : ℂ) : ℂ := z ^ (1/2 : ℂ)

namespace Flower.Splits

variable {B : Latch} {F : Flower B d} {b : BaseLeaf d B.K} (h : F.Splits b)

abbrev plusBase (B : Latch) := (Sch.spec B.plus.C).pt B.σ

abbrev plusParam (B : Latch) : Param B.A (plusBase B) := Param.spec B.plus.C B.σ

def viaCenter (B : Latch) : plusBase B := ⟨B.σ.comp B.center,by ext; simp⟩

def viaMinus (z : B.U) : plusBase B :=
  ⟨(B.minus.atPoint z).comp B.delete, by ext; simp⟩

def baseZ (t : h.green.total (plusParam B)) : ℂ := (plusParam B t.1) B.plus.z

/-- The local square-root patch. Built later with a uniform polynomial bound on
the tube's radius. User projections through `τ` or through `u` on nonzero fibers. -/
structure Flask (h : F.Splits b) (R : ℝ) where
  tube : Bubble.Tube h.baseZ ((U b.g).pt B.σ)
  c : ℝ
  pos : 0 < c
  radius (x) : tube.radius x = c * (b.bc B.σ).gauge x.val
  bound (x) : tube.radius x ≤ R
  center (x) : tube.center x =
    ⟨viaCenter B, h.greenCenter.hom.pt B.σ x⟩
  u (z : B.U) : C(tube.domain z, F.Y.pt (B.minus.atPoint z))
  fiber (z : B.U) (x : tube.domain z) :
    tube.τ ⟨(x.val,z),x.property⟩ =
      ⟨viaMinus z, h.greenMinus.inv.pt (B.minus.atPoint z) (u z x)⟩
  near (z : B.U) (x : tube.domain z) :
    ‖(F.spec z).q.eval x.val.val / (b.bc B.σ).g.eval x.val.val ^ 2 - 1‖ < 1/2
  coord (z : B.U) (x : tube.domain z) :
    let g := (b.bc B.σ).g.eval x.val.val
    (u z x).Coords (Fin.cons 1 x.val.val)
      (g * pale ((F.spec z).q.eval x.val.val / g ^ 2))

end Flower.Splits

@[simp] lemma pale_sq (z : ℂ) : pale z ^ 2 = z := by
  rw [pale,←Complex.cpow_mul_nat]
  norm_num

@[simp] lemma pale_one : pale 1 = 1 := by simp [pale]

lemma pale_inv (z : ℂ) : (pale z)⁻¹ = z ^ (-1/2 : ℂ) := by rw [neg_div,Complex.cpow_neg,pale]

lemma pale_ne {z : ℂ} (h : ‖z-1‖ < 1/2) : pale z ≠ 0 := by
  intro e
  rw [← pale_sq z,e] at h
  norm_num at h

namespace Flower.Splits.Flask

variable {B : Latch} {F : Flower B d} {b : BaseLeaf d B.K} {h : F.Splits b}
variable {R : ℝ} (f : h.Flask R) (z : B.U) (x : f.tube.domain z)

theorem chart : (f.u z x).InChart 0 := ((f.coord z x).inChart 0).mpr (by simp)

theorem chart_X : (f.chart z x).X = x.val.val :=
  ((f.chart z x).eq_of_coords (by rw [Fin.insertNth_zero]; exact f.coord z x)).1

theorem chart_W :
    let g := (b.bc B.σ).g.eval x.val.val
    (f.chart z x).W = g * pale ((F.spec z).q.eval x.val.val / g ^ 2) :=
  ((f.chart z x).eq_of_coords (x := x.val.val) (by rw [Fin.insertNth_zero]; exact f.coord z x)).2

theorem mem_glade : f.u z x ∈ (F.spec_good z).glade (b.bc B.σ) := by
  refine ⟨f.chart z x,?_,?_⟩
  · change IsUnit (f.chart z x).W
    rw [f.chart_W]
    exact IsUnit.mul x.val.property (pale_ne (f.near z x)).isUnit
  · change IsUnit ((b.bc B.σ).g.eval (f.chart z x).X)
    rw [f.chart_X]; exact x.val.property

theorem peek : (F.spec_good z).peek (b.bc B.σ) ⟨_,f.mem_glade z x⟩ = x.val :=
  Subtype.ext (f.chart_X z x)

end Flower.Splits.Flask

end BSD.P6.PoGeo

/-! ## Square cusp construction -/

namespace BSD.P6.PoGeo

open Common Plate CategoryTheory AlgebraicGeometry Ad.Door _root_.Topology Topology
open scoped Common.Analytic

variable {d : ℕ}

/-!
Uniform polynomial estimates. On normalized tuples $Q(z)-Q(0)$ is $O(|z|)$
uniformly. Thus pick the radius constant.
-/

section Estimates

open MvPolynomial

theorem diffquot {R I : Type} [CommRing R] (a : R →+* ℂ)
    (p : MvPolynomial I (Polynomial R)) :
    ∃ k : ℂ → (I → ℂ) → ℂ, Continuous (Function.uncurry k) ∧ ∀ z y,
      eval₂ (Polynomial.eval₂RingHom a z) y p -
      eval₂ (Polynomial.eval₂RingHom a 0) y p = z * k z y := by
  induction p using MvPolynomial.induction_on with
  | C u =>
    let v := u.map a
    refine ⟨fun z _ => (v.divX).eval z, ?_, ?_⟩
    · exact v.divX.continuous.comp continuous_fst
    · intro z y
      rw [eval₂_C,eval₂_C,Polynomial.coe_eval₂RingHom,Polynomial.coe_eval₂RingHom,
        ← Polynomial.eval_map,← Polynomial.eval_map,sub_eq_iff_eq_add]
      simpa [v, Polynomial.coeff_zero_eq_eval_zero] using
        congrArg (Polynomial.eval z) v.X_mul_divX_add.symm
  | add p q hp hq =>
      obtain ⟨u,hu,e⟩ := hp; obtain ⟨v,hv,f⟩ := hq
      exact ⟨fun z y => u z y + v z y,hu.add hv,fun z y => by
        rw [eval₂_add,eval₂_add,add_sub_add_comm,e,f,mul_add]⟩
  | mul_X p i hp =>
      obtain ⟨u,hu,e⟩ := hp
      exact ⟨fun z y => u z y * y i,hu.mul ((continuous_apply _).comp continuous_snd),
        fun z y => by rw [eval₂_mul,eval₂_mul,eval₂_X,eval₂_X,←sub_mul,e,mul_assoc]⟩

theorem continuous_eval_var {R I X : Type} [CommRing R] [TopologicalSpace X]
    {r : X → R →+* ℂ} {y : X → I → ℂ}
    (hr : ∀ a, Continuous (fun x => r x a)) (hy : Continuous y)
    (p : MvPolynomial I R) :
    Continuous (fun x => eval₂ (r x) (y x) p) := by
  induction p using MvPolynomial.induction_on with
  | C => simp_rw [eval₂_C]; exact hr _
  | add p q hp hq => simp_rw [eval₂_add]; exact hp.add hq
  | mul_X p i hp =>
      simp_rw [eval₂_mul,eval₂_X]; exact hp.mul ((continuous_apply _).comp hy)

theorem Poly.continuous {I : Type} (p : Poly I ℂ) : Continuous p.eval :=
  continuous_eval_var (r := fun _ => .id ℂ) (fun _ => continuous_const) continuous_id _

theorem normalized (x : Fin d → ℂ) :
    ∃ y : Fin (d+1) → ℂ, ‖y‖ ≤ 1 ∧
      ((max 1 ‖x‖ : ℝ) : ℂ) • y = Fin.cons 1 x := by
  have h : 0 < max 1 ‖x‖ := by positivity
  refine ⟨((max 1 ‖x‖ : ℝ) : ℂ)⁻¹ • Fin.cons 1 x, ?_, smul_inv_smul₀ (by exact_mod_cast h.ne') _⟩
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg h.le,inv_mul_le_iff₀ h,mul_one,
    pi_norm_le_iff_of_nonneg h.le]
  intro i
  cases i using Fin.cases with
  | zero => simp
  | succ j => exact (norm_le_pi_norm x j).trans (le_max_right ..)

theorem norm_coeff (x : Fin d → ℂ) :
    ‖((max 1 ‖x‖ : ℝ) : ℂ) ^ branchDegree d‖ = (max 1 ‖x‖)^branchDegree d := by
  rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

theorem eval_normalized (x : Fin d → ℂ) {y : Fin (d+1) → ℂ}
    (e : ((max 1 ‖x‖ : ℝ) : ℂ) • y = Fin.cons 1 x) (p : Specimen d ℂ) :
    p.q.eval x = ((max 1 ‖x‖ : ℝ) : ℂ) ^ branchDegree d * eval y p.Q := by
  rw [Poly.eval,←Specimen.eval_Q_cons,←e,eval_scale p.homog]

lemma BaseLeaf.gauge_pos (b : BaseLeaf d ℂ) {x : Fin d → ℂ} (hx : b.g.eval x ≠ 0) :
    0 < b.gauge x := by unfold gauge; positivity

lemma BaseLeaf.gauge_cont (b : BaseLeaf d ℂ) : Continuous b.gauge :=
  (b.g.continuous.norm.pow 2).div ((continuous_const.max continuous_norm).pow _)
    (by intro; positivity)

lemma BaseLeaf.gauge_le (b : BaseLeaf d ℂ) : ∃ C : ℝ, ∀ x, b.gauge x ≤ C := by
  have h : Continuous (fun y => eval y b.square.Q) :=
    continuous_eval_var (r := fun _ => .id ℂ) (fun _ => continuous_const) continuous_id _
  obtain ⟨C,hC⟩ := (isCompact_closedBall 0 1).exists_bound_of_continuousOn h.continuousOn
  refine ⟨C,fun x => ?_⟩
  obtain ⟨y,hy,e⟩ := normalized x
  have e' : b.square.q.eval x = b.g.eval x ^ 2 := by simp [Poly.eval]
  rw [gauge,←norm_pow,←e',eval_normalized x e,norm_mul,norm_coeff,mul_div_cancel_left₀ _ (by positivity)]
  exact hC y (by simpa)

theorem Blueprint.spec_lip {R : Type} [CommRing R] (p : Blueprint d R) (a : R →+* ℂ) :
    ∃ C : ℝ, ∀ x z, ‖z‖ ≤ 1 →
      ‖(p.spec a z).q.eval x - (p.spec a 0).q.eval x‖ ≤
        (max 1 ‖x‖)^branchDegree d * (‖z‖ * C) := by
  obtain ⟨k,hk,e⟩ := diffquot a p.toSpecimen.Q
  obtain ⟨C,hC⟩ := ((isCompact_closedBall 0 1).prod
    (isCompact_closedBall 0 1)).exists_bound_of_continuousOn hk.continuousOn
  refine ⟨C,fun x z hz => ?_⟩
  obtain ⟨y,hy,ex⟩ := normalized x
  rw [eval_normalized x ex,eval_normalized x ex,←mul_sub,norm_mul,norm_coeff]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [spec,spec,Specimen.bc_Q,Specimen.bc_Q,eval_map,eval_map,e,norm_mul]
  exact mul_le_mul_of_nonneg_left (hC (z,y) (by simp [hz,hy])) (norm_nonneg _)

end Estimates

namespace Flower.Splits
namespace Pod

variable {B : Latch} (F : Flower B d) (b : BaseLeaf d B.K)

abbrev Domain (b : BaseLeaf d B.K) : Type := (U b.g).pt B.σ

def width (c : ℝ) (x : Domain b) : ℝ := c * (b.bc B.σ).gauge x.val

def g (x : Domain b) : ℂ := (b.bc B.σ).g.eval x.val

lemma g_ne (x : Domain b) : g b x ≠ 0 := x.property.ne_zero

def ratio (x : Domain b) (z : ℂ) : ℂ :=
  (F.plan.spec B.σ z).q.eval x.val / g b x ^ 2

structure Adequate (R c : ℝ) : Prop where
  pos : 0 < c
  width_le (x) : width b c x ≤ R
  mem (x z) : ‖z‖ < width b c x → z ∈ B.plus.U
  near (x z) : ‖z‖ < width b c x → ‖ratio F b x z - 1‖ < 1/2

variable {F b} (h : F.Splits b)

include h in
lemma value_zero (x : Domain b) :
    (F.plan.spec B.σ 0).q.eval x.val = g b x ^ 2 := by
  rw [Blueprint.spec_zero,h,BaseLeaf.bc_square,g,Poly.eval,BaseLeaf.square_q,map_pow]
  rfl

include h in
lemma ratio_zero (x : Domain b) : ratio F b x 0 = 1 := by
  rw [ratio,value_zero h,div_self]
  exact pow_ne_zero _ (g_ne b x)

lemma tiny (D E : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ c * D < r ∧ c * E < 1/2 := by
  have h (d : ℝ) {s : ℝ} (hs : 0 < s) : ∀ᶠ c in 𝓝[>] 0, c * d < s :=
    mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt (continuous_id.mul continuous_const) continuous_const).mem_nhds (by simpa))
  have p : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c := self_mem_nhdsWithin
  exact (p.and ((h D hr).and (h E (show 0 < (1:ℝ)/2 by norm_num)))).exists

include h in
lemma adequate {R : ℝ} (hR : 0 < R) : ∃ c, Adequate F b R c := by
  obtain ⟨r,hr,hu⟩ := Metric.isOpen_iff.mp B.plus.isOpen_U 0 B.zero_mem
  obtain ⟨D,hD⟩ := (b.bc B.σ).gauge_le
  obtain ⟨E,hE⟩ := F.plan.spec_lip B.σ
  obtain ⟨c,hc,d',e'⟩ := tiny D (max E 0) (r := min R (min r 1)) (by positivity)
  have w (x : Domain b) : width b c x < R ∧ width b c x < r ∧ width b c x < 1 := by
    rw [←lt_min_iff,←lt_min_iff]
    exact (mul_le_mul_of_nonneg_left (hD _) hc.le).trans_lt d'
  refine ⟨c,hc,fun x => (w x).1.le,
    fun x z hz => hu (by simpa using hz.trans (w x).2.1),?_⟩
  intro x z hz
  let t := (max 1 ‖x.val‖)^branchDegree d
  have ht : 0 < t := by unfold t; positivity
  have hg := g_ne b x
  specialize hE x.val z (hz.trans (w x).2.2).le
  rw [value_zero h x] at hE
  rw [ratio,div_sub_one (pow_ne_zero _ hg), norm_div, norm_pow, div_lt_iff₀ (by positivity)]
  refine hE.trans_lt ?_
  calc t * (‖z‖ * E)
    _ ≤ t * (width b c x * max E 0) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg hz.le (le_max_left _ _) (norm_nonneg _) (le_max_right ..)) ht.le
    _ = (c * max E 0) * ‖g b x‖^2 := by
      change t * (c * (_ / t) * _) = _
      unfold g
      field_simp
    _ < _ := mul_lt_mul_of_pos_right e' (by positivity)

end Pod
end Flower.Splits

lemma Specimen.patch_map_embed {R P : Type} [CommRing R] [TopologicalSpace P]
    (p : Specimen d R) (i : Fin (d+1)) (s : Param R P) :
    IsEmbedding (fun t : (p.patch i).obj.total s =>
      ((t.1,Fin.cons t.2.2.W t.2.2.X) : P × (Fin (d+1) → ℂ))) := by
  have := p.data_closed i
  exact (Sch.AffineSpace.totalHomeo _ s).isEmbedding.comp ((p.dataMap i).isEmbedding_total s)

lemma leaf_emb {R I : Type} [CommRing R] [Finite I] (g : Poly I R) (a : R →+* ℂ) :
    IsOpenEmbedding (fun x : (U g).pt a => x.val) :=
  (Sch.AffineSpace.homeo I a).isOpenEmbedding.comp ((U.ι g).hom.isOpenEmbedding_app a)

namespace Flower.Splits.Pod

lemma open_of_inj {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {g : Y → Z} (hf : Continuous f) (hg : Continuous g)
    (ho : IsOpenEmbedding (g ∘ f))
    (hl : ∀ x, ∃ V ∈ 𝓝 (f x), Set.InjOn g V) : IsOpenEmbedding f := by
  refine .of_continuous_injective_isOpenMap hf (.of_comp ho.injective) ?_
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨V,hV,hi⟩ := hl x
  have hx' := ho.isOpenMap.image_mem_nhds (Filter.inter_mem (hU.mem_nhds hx)
    (hf.continuousAt.preimage_mem_nhds hV))
  filter_upwards [hV,hg.continuousAt.preimage_mem_nhds hx']
  rintro y hy ⟨z,⟨hz,hz'⟩,e⟩
  exact ⟨z,hz,hi hz' hy e⟩

variable {B : Latch}

def arg (a : plusBase B) : ℂ := a.val B.plus.z

lemma continuous_arg : Continuous (arg (B := B)) := Sch.continuous_spec _

lemma arg_inj : Function.Injective (arg (B := B)) :=
  fun a c e => Subtype.ext (B.plus.ext
    (DFunLike.congr_fun (a.property.trans c.property.symm)) e)

def through (B : Latch) (z : B.plus.U) : plusBase B :=
  ⟨B.plus.atPoint z,RingHom.ext (B.plus.atPoint_C z)⟩

lemma continuous_through : Continuous (through B) :=
  Sch.continuous_spec_iff.mpr B.plus.continuous_atPoint_apply

@[simp] lemma arg_center : arg (viaCenter B) = 0 := by
  change B.σ (B.center _) = _
  simp

@[simp] lemma arg_minus (z : B.U) : arg (viaMinus z) = z := by
  change B.minus.atPoint z (B.delete _) = _
  rw [Latch.delete_z, Strip.atPoint_z]

variable (F : Flower B d) (b : BaseLeaf d B.K)

theorem whole_arg (a : plusBase B) : F.whole.bc a.val = F.plan.spec B.σ (arg a) := by
  rw [F.whole_eq,Blueprint.bc_spec,a.property,arg]

def root (a : plusBase B) (x : Domain b) : ℂ :=
  g b x * pale (ratio F b x (arg a))

lemma root_sq (a : plusBase B) (x : Domain b) :
    root F b a x ^ 2 = MvPolynomial.eval x.val ((F.whole.bc a.val).chart 0) := by
  rw [root,mul_pow,pale_sq,ratio,whole_arg,Specimen.chart_zero]
  exact mul_div_cancel₀ _ (pow_ne_zero _ (g_ne b x))

def place (a : plusBase B) (x : Domain b) : (F.whole.patch 0).obj.pt a.val :=
  ⟨_,(F.whole.bc a.val).inChart_place _ _ _ (root_sq F b a x)⟩

lemma px (a : plusBase B) (x : Domain b) : (place F b a x).2.X = x.val :=
  Specimen.place_X _ _ _ _ (root_sq F b a x)

lemma pw (a : plusBase B) (x : Domain b) : (place F b a x).2.W = root F b a x :=
  Specimen.place_W _ _ _ _ (root_sq F b a x)

variable {F b} (h : F.Splits b)
include h

lemma wc (x : Domain b) : (place F b (viaCenter B) x).2.W = g b x := by
  rw [pw,root,arg_center,ratio_zero h,pale_one,mul_one]

lemma wind (a : plusBase B) (x : Domain b) :
    (F.plusOpen b).contains (place F b a x).1 := by
  by_cases ha : arg a = 0
  · have : a = viaCenter B := arg_inj (ha.trans arg_center.symm)
    subst a
    refine (h.plus_center (a := B.σ)).mpr ⟨(place F b _ _).2, ?_, ?_⟩
    · erw [wc h,px]; rfl
    · erw [wc h]; exact x.property
  · exact F.plus_unit b (Ne.isUnit ha)

def stem (a : plusBase B) (x : Domain b) : h.green.pt a.val :=
  ⟨_,wind h a x⟩

lemma stem_center (x : Domain b) :
    stem h (viaCenter B) x = h.greenCenter.hom.pt B.σ x := by
  have e : h.land.hom.app B.σ (stem h (viaCenter B) x) = x :=
    Subtype.ext (px ..)
  exact congr($(h.greenCenter.inv_hom_id).hom.app B.σ (stem h (viaCenter B) x)).symm.trans
    (congrArg (h.greenCenter.hom.hom.app B.σ) e)

omit h

abbrev disk (b : BaseLeaf d B.K) (c : ℝ) :=
  {w : Domain b × ℂ // ‖w.2‖ < width b c w.1}

abbrev wall (F : Flower B d) := (F.whole.patch 0).obj.total (plusParam B)

def surface (y : wall F) : (Fin d → ℂ) × ℂ := (y.2.2.X,arg y.1)

def level (y : wall F) : ℂ := y.2.2.W

lemma level_cont : Continuous (level (F := F)) := by
  have c := (F.whole.patch_map_embed 0 (plusParam B)).continuous
  unfold level
  simpa [Function.comp_def] using (continuous_apply 0).comp c.snd

lemma surface_cont : Continuous (surface (F := F)) := by
  have c := (F.whole.patch_map_embed 0 (plusParam B)).continuous
  refine Continuous.prodMk (continuous_pi fun j => ?_) (continuous_arg.comp c.fst)
  simpa [Function.comp_def] using (continuous_apply j.succ).comp c.snd

lemma surface_inj {y y' : wall F} (he : surface y = surface y') (hw : level y + level y' ≠ 0) :
    y = y' := by
  obtain ⟨a,t⟩ := y; obtain ⟨a',t'⟩ := y'
  have : a = a' := arg_inj (congrArg Prod.snd he)
  subst a'
  have e : t.2.X = t'.2.X := congrArg Prod.fst he
  refine congrArg (Sigma.mk a) (Subtype.ext (t.2.ext t'.2 e ?_))
  rw [← sub_eq_zero]
  exact (mul_eq_zero.mp (show (t.2.W + t'.2.W) * _ = 0 by
    rw [←sq_sub_sq,t.2.sq,t'.2.sq,e,sub_self])).resolve_left hw

lemma sheet_loc {Y Z : Type} [TopologicalSpace Y] {level : Y → ℂ} {surface : Y → Z}
    (level_cont : Continuous level)
    (surface_inj : ∀ {x y}, surface x = surface y → level x + level y ≠ 0 → x = y)
    (y) (hy : level y ≠ 0) :
    ∃ V ∈ 𝓝 y, Set.InjOn surface V := by
  have s : {t : Y × Y | level t.1 + level t.2 ≠ 0} ∈ 𝓝 (y,y) :=
    (isOpen_ne_fun ((level_cont.comp continuous_fst).add (level_cont.comp continuous_snd))
      continuous_const).mem_nhds
      (show level y + level y ≠ 0 by rw [←two_mul]; exact mul_ne_zero two_ne_zero hy)
  obtain ⟨u,hu,v,hv,h⟩ := mem_nhds_prod_iff.mp s
  exact ⟨_,Filter.inter_mem hu hv,fun _ hx _ hz he =>
    surface_inj he (h (Set.mk_mem_prod hx.1 hz.2))⟩

variable {R c : ℝ}

lemma width_cont : Continuous (width b c) :=
  continuous_const.mul ((BaseLeaf.gauge_cont _).comp (leaf_emb b.g B.σ).continuous)

namespace Adequate
variable (e : Adequate F b R c)

def frame (e : Adequate F b R c) (w : disk b c) : plusBase B :=
  through B ⟨w.1.2,e.mem _ _ w.2⟩

lemma arg_frame (w : disk b c) : arg (e.frame w) = w.1.2 := B.plus.atPoint_z _

def mark (w : disk b c) : wall F := ⟨e.frame w,place F b (e.frame w) w.1.1⟩

lemma frame_cont : Continuous e.frame :=
  continuous_through.comp (continuous_subtype_val.snd.subtype_mk _)

lemma x_cont : Continuous (fun w : disk b c => w.1.1.val) :=
  (leaf_emb b.g B.σ).continuous.comp continuous_subtype_val.fst

lemma ratio_cont : Continuous (fun w : disk b c => ratio F b w.1.1 (arg (e.frame w))) := by
  simp only [ratio,← whole_arg,Specimen.bc_q,Poly.eval_bc]
  apply Continuous.div
  · exact continuous_eval_var (fun a => (Sch.continuous_spec a).comp e.frame_cont) x_cont _
  · exact (((b.bc B.σ).g.continuous).comp x_cont).pow _
  · exact fun w => pow_ne_zero _ (g_ne b _)

lemma ratio_near (w : disk b c) : ‖ratio F b w.1.1 (arg (e.frame w)) - 1‖ < 1/2 := by
  rw [arg_frame]; exact e.near _ _ w.2

lemma slit {z : ℂ} (h : ‖z - 1‖ < 1/2) : z ∈ Complex.slitPlane := by
  have := Complex.abs_re_le_norm (z-1)
  rw [Complex.sub_re,Complex.one_re,abs_le] at this
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))

lemma root_cont : Continuous (fun w : disk b c => root F b (e.frame w) w.1.1) :=
  (((b.bc B.σ).g.continuous).comp x_cont).mul
    (e.ratio_cont.cpow continuous_const (fun w => slit (e.ratio_near w)))

lemma mark_cont : Continuous e.mark := by
  rw [(F.whole.patch_map_embed 0 (plusParam B)).continuous_iff]
  simp only [Function.comp_def,mark,px,pw]
  refine e.frame_cont.prodMk (continuous_pi fun i => ?_)
  cases i using Fin.cases with
  | zero => simp; exact e.root_cont
  | succ j => simp; exact (continuous_apply j).comp x_cont

lemma mark_open : IsOpenEmbedding e.mark := by
  refine open_of_inj e.mark_cont surface_cont ?_
    (fun w => sheet_loc level_cont surface_inj _ ?_)
  · have o : IsOpen {w : Domain b × ℂ | ‖w.2‖ < width b c w.1} :=
      isOpen_lt continuous_snd.norm (width_cont.comp continuous_fst)
    simp only [Function.comp_def,surface,mark,px,arg_frame]
    exact ((leaf_emb b.g B.σ).prodMap IsOpenEmbedding.id).comp o.isOpenEmbedding_subtypeVal
  · rw [mark,level,pw,root]
    exact mul_ne_zero (g_ne b _) (pale_ne (e.ratio_near w))

def path (h : F.Splits b) (w : disk b c) : h.green.total (plusParam B) :=
  ⟨e.frame w,stem h (e.frame w) w.1.1⟩

include h
lemma path_open : IsOpenEmbedding (e.path h) :=
  .of_comp _ ((F.plusOpen b).ι.isOpenEmbedding_total (plusParam B))
    (((F.whole.patch 0).ι.isOpenEmbedding_total (plusParam B)).comp e.mark_open)

def tube (e : Adequate F b R c) : Bubble.Tube h.baseZ ((U b.g).pt B.σ) where
  radius := width b c
  continuous_radius := width_cont
  radius_pos x := mul_pos e.pos (BaseLeaf.gauge_pos _ x.property.ne_zero)
  τ := e.path h
  isOpenEmbedding := e.path_open h
  over := e.arg_frame

lemma path_at (w : disk b c) (a : plusBase B) (ha : arg a = w.1.2) :
    e.path h w = ⟨a,stem h a w.1.1⟩ := by
  have : a = e.frame w := arg_inj (ha.trans (e.arg_frame w).symm)
  subst a
  rfl

lemma fiber_cont (a : plusBase B) (z : ℂ) (ha : arg a = z) :
    Continuous (fun x : (e.tube h).domain z => stem h a x.val) := by
  rw [(h.green.space.isEmbedding_incl (plusParam B) a).continuous_iff]
  have co := (e.path_open h).continuous.comp
    (show Continuous (fun x : (e.tube h).domain z => (⟨(x.val,z),x.property⟩ : disk b c)) from
      (continuous_subtype_val.prodMk continuous_const).subtype_mk _)
  exact co.congr (fun x => e.path_at h _ a ha)

def unitMap (z : B.U) : C((e.tube h).domain z, F.Y.pt (B.minus.atPoint z)) where
  toFun x := (stem h (viaMinus z) x.val).val
  continuous_toFun := (h.greenMinus.hom.hom.continuous_app (B.minus.atPoint z)).comp
    (e.fiber_cont h (viaMinus z) z (arg_minus z))

lemma unit_coords (z : B.U) (x : (e.tube h).domain z) :
    (e.unitMap h z x).Coords (Fin.cons 1 x.val.val)
      (g b x.val * pale ((F.spec z).q.eval x.val.val / g b x.val ^ 2)) := by
  have eq : root F b (viaMinus z) x.val =
      g b x.val * pale ((F.spec z).q.eval x.val.val / g b x.val ^ 2) := by
    rw [root,ratio,arg_minus,←F.spec_plan z]
  rw [← eq]
  have m := (F.whole.bc (viaMinus z).val).coords_place _ _ _ (root_sq F b (viaMinus z) x.val)
  rw [Fin.insertNth_zero] at m
  exact m

def flask : h.Flask R where
  tube := e.tube h
  c := c
  pos := e.pos
  radius _ := rfl
  bound := e.width_le
  center x :=
    (e.path_at h _ (viaCenter B) arg_center).trans (congrArg (Sigma.mk _) (stem_center h x))
  u := e.unitMap h
  fiber z x := e.path_at h _ (viaMinus z) (arg_minus z)
  near z x := by
    rw [F.spec_plan]
    exact e.near x.val z x.property
  coord := e.unit_coords h

end Adequate

end Flower.Splits.Pod

/-- Smooth-model tube at prescribed scale. -/
theorem Flower.Splits.flask {B : Latch} {F : Flower B d} {b : BaseLeaf d B.K}
    (h : F.Splits b) {R : ℝ} (hR : 0 < R) : Nonempty (h.Flask R) := by
  obtain ⟨c,e⟩ := Flower.Splits.Pod.adequate h hR
  exact ⟨e.flask h⟩

end BSD.P6.PoGeo

/-! ## Cone launch map (smooth auxiliary fibers) -/

namespace BSD.P6.PoGeo.Specimen

open Common Plate CategoryTheory AlgebraicGeometry MvPolynomial _root_.Topology Topology
open scoped Common.Analytic

variable {d : ℕ}

/-- The auxiliary expansion map. We totalize, as the formula works regardless of branch;
regularity is asserted where the base Q-value is close enough to 1. -/
def launch (p q : Specimen d ℂ) (x : q.T.pt (.id ℂ)) : p.Y.pt (.id ℂ) :=
  YPoint.ofCoords p x.val (pale (eval x.val p.Q)) (LevelSet.span q x) (pale_sq _)

lemma coords_launch (p q : Specimen d ℂ) (x : q.T.pt (.id ℂ)) :
    (p.launch q x).Coords x.val (pale (eval x.val p.Q)) :=
  YPoint.coords_of p _ _ (LevelSet.span q x) (pale_sq _)

lemma value_one (p : Specimen d ℂ) (x : p.T.pt (.id ℂ)) :
    eval x.val p.Q = 1 := x.property

lemma Good.launch_self {p : Specimen d ℂ} (h : p.Good) (x : p.T.pt (.id ℂ)) :
    p.launch p x = h.cover.pt _ x :=
  (p.coords_launch p x).unique (by rw [value_one,pale_one]; exact h.coords_cover x)

lemma rays_embed (p : Specimen d ℂ) :
    IsEmbedding (fun x : p.T.pt (.id ℂ) => x.val) := by
  have := p.rays_closed
  exact (Sch.AffineSpace.homeo _ _).isEmbedding.comp (p.rays.hom.isEmbedding_app (.id ℂ))

namespace YPoint.InChart

variable {p : Specimen d ℂ} {z : p.YPoint} {i : Fin (d+1)}
  (h : z.InChart i) {x : Fin (d+1) → ℂ} {w : ℂ}

lemma X_ratio (hc : z.Coords x w) (j : Fin d) :
    h.X j = x (i.succAbove j) / x i := by
  rw [eq_div_iff ((hc.inChart i).mp h).ne_zero,mul_comm]
  simpa using congrFun (h.normalized hc).1 (i.succAbove j)

lemma W_ratio (hc : z.Coords x w) :
    h.W = w / x i^(d+1) := by
  rw [eq_div_iff (pow_ne_zero _ ((hc.inChart i).mp h).ne_zero),mul_comm]
  exact (h.normalized hc).2

end YPoint.InChart

variable {R P X : Type} [CommRing R] [TopologicalSpace P] [TopologicalSpace X]
  {p : Specimen d R} {s : Param R P}

lemma continuous_total_coords {f : X → p.Y.total s}
    {y : X → Fin (d+1) → ℂ} {w : X → ℂ}
    (hc : ∀ x, (f x).2.Coords (y x) (w x))
    (hb : Continuous (fun x => (f x).1)) (hy : Continuous y) (hw : Continuous w) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨i,hi⟩ := (f x).2.exists_chart
  let D := {x | y x i ≠ 0}
  have hD : D ∈ 𝓝 x :=
    (isOpen_ne_fun ((continuous_apply i).comp hy) continuous_const).mem_nhds
      ((((hc x).inChart i).mp hi).ne_zero)
  have H (t : D) : (f t).2.InChart i := ((hc t).inChart i).mpr (Ne.isUnit t.property)
  have m : Continuous (Y := (p.patch i).obj.total s)
      (fun t : D => (⟨(f t).1,(f t).2,H t⟩ : (p.patch i).obj.total s)) := by
    rw [(p.patch_map_embed i s).continuous_iff]
    have K (j) : Continuous (fun t : D => y t j) :=
      ((continuous_apply j).comp hy).comp continuous_subtype_val
    refine (hb.comp continuous_subtype_val).prodMk (continuous_pi fun j => ?_)
    cases j using Fin.cases with
    | zero =>
      simp_rw [Fin.cons_zero,(H _).W_ratio (hc _)]
      exact (hw.comp continuous_subtype_val).div ((K i).pow _) (fun t => pow_ne_zero _ t.property)
    | succ j =>
      simp_rw [Fin.cons_succ,(H _).X_ratio (hc _)]
      exact (K _).div (K i) (fun t => t.property)
  refine ContinuousOn.continuousAt (_root_.continuousOn_iff_continuous_domRestrict.mpr ?_) hD
  exact ((p.patch i).ι.continuous_total s).comp m

lemma continuous_Q_total (p : Specimen d R) (s : Param R P) {b : X → P} (hb : Continuous b)
    {y : X → Fin (d+1) → ℂ} (hy : Continuous y) :
    Continuous (fun t => eval (y t) (p.bc (s (b t))).Q) := by
  simp_rw [bc_Q,eval_map]
  exact continuous_eval_var (fun a => (s.continuous a).comp hb) hy _

lemma continuous_launch (p : Specimen d R) (s : Param R P) (q : Specimen d ℂ)
    {b : X → P} {x : X → q.T.pt (.id ℂ)} (hb : Continuous b) (hx : Continuous x)
    (hn : ∀ t, ‖eval (x t).val (p.bc (s (b t))).Q - 1‖ < 1/2) :
    Continuous (Y := p.Y.total s)
      (fun t => ⟨b t, (p.bc (s (b t))).launch q (x t)⟩) := by
  have hy : Continuous (fun t => (x t).val) := q.rays_embed.continuous.comp hx
  refine continuous_total_coords (fun t => coords_launch (p.bc (s (b t))) q (x t)) hb hy ?_
  exact (continuous_Q_total p s hb hy).cpow continuous_const
    (fun t => Flower.Splits.Pod.Adequate.slit (hn t))

end BSD.P6.PoGeo.Specimen

end OAI.NumberTheory.BirchSwinnertonDyer
