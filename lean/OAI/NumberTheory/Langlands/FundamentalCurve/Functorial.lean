module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.GraphRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Marks.Follows
public import OAI.NumberTheory.Langlands.FundamentalCurve.Compare

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Relax
import OAI.NumberTheory.Langlands.FundamentalCurve.Marks.Units

/-!
# Fractional ideal comparisons

Functoriality and restriction; also open inclusion for gates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites Context Ground TimeGroup TopologicalSpace _root_.MeasureTheory
open scoped CompactlySupported ENNReal

variable {G : Ground}

section
variable [G.Places] [G.IntersectionRules]
variable {f : C_c(G.Z, ℝ)} {s : Compacts G.Z} {x y : G.Z}

private theorem integral_posD (off : x / y ∉ s)
    (hf : tsupport f ⊆ (s : Set G.Z)) (q : G.Pt) :
    let a := Pattern.bulge s f
    Integrable (fun d => a (x * d / y)) (G.contact q) ∧
      scale x * ∫ d, a (x * d / y) ∂G.contact q = (G.D a x y q).toReal := by
  intro a
  have ha := Pattern.profile_bulge hf
  have t : Continuous (fun d => a (x * d / y)) :=
    ha.continuous.comp (by fun_prop)
  refine ⟨⟨t.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => a.nonneg _)).mpr ?_⟩,?_⟩
  · exact ENNReal.lt_top_of_mul_ne_top_right
      (IntersectionRules.finite (b := a) (show x/y ∉ a.carrier from ha.carrier.symm ▸ off) q)
      (ENNReal.ofReal_pos.mpr (scale_pos _)).ne'
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => a.nonneg _) t.aestronglyMeasurable,
      D, ENNReal.toReal_mul, ENNReal.toReal_ofReal (scale_pos _).le]

private theorem integral_signed (off : x / y ∉ s)
    (hf : tsupport f ⊆ (s : Set G.Z)) (q : G.Pt) :
    Integrable (fun d => f (x * d / y)) (G.contact q) ∧
      scale x * ∫ d, f (x * d / y) ∂G.contact q =
        (G.D (.bulge s f) x y q).toReal - (G.D (.bulge s (-f)) x y q).toReal := by
  obtain ⟨i,u⟩ := integral_posD off hf q
  obtain ⟨j,v⟩ := integral_posD off (f := -f) (by change tsupport (-⇑f) ⊆ _; simpa) q
  rw [show (fun d => f (x * d / y)) = fun d =>
    Pattern.bulge s f (x * d / y) - Pattern.bulge s (-f) (x * d / y) from
      funext fun d => (posPart_sub_negPart _).symm]
  exact ⟨i.sub j, by rw [integral_sub i j,mul_sub,u,v]⟩
end

namespace Sites.Frame.PatternLaws

variable [ContinuousConstSMul G.Z G.Pt]
variable {k : Type} [CommRing k] {F : Frame k G.Z} {sep : Bool}
  {M : Marks G.Pt (F.oneStage sep)} {N : Marks G.Z (F.twoStage sep)}
variable (h : F.PatternLaws sep M N)

variable [F.Vertical]
include h
variable {s : Compacts G.Z} {f : C_c(G.Z, ℝ)}

theorem translate_frac (u v : G.Z) (hf : tsupport f ⊆ (s : Set G.Z)) :
    ∃ t g, N.Follows N (F.sub sep (pairShift u v)) s t f g ∧
      (t : Set G.Z) = {z | u * z / v ∈ s} ∧ tsupport g ⊆ (t : Set G.Z) ∧
      ∀ z, g z = scale u * f (u * z / v) :=
  h.binary.follows_twist h.binary hf (Pattern.shiftTwist u v) (fun _ => h.shift ..)

theorem flip_frac (hf : tsupport f ⊆ (s : Set G.Z)) :
    ∃ t g, N.Follows N (F.sub sep (pairSwap _)) s t f g ∧
      (t : Set G.Z) = {z | z⁻¹ ∈ s} ∧ tsupport g ⊆ (t : Set G.Z) ∧
      ∀ z, g z = scale z⁻¹ * f z⁻¹ :=
  h.binary.follows_twist h.binary hf Pattern.flipTwist h.flip

variable [G.Places] [G.IntersectionRules] [T2Space G.Pt]

/-- Diagonal restrictions, with the exact incidence designation
(in particular the patch equality) or any larger compact designation. -/
theorem transverse_frac {x y : G.Z} (off : x / y ∉ s)
    (hf : tsupport f ⊆ (s : Set G.Z)) :
    ∃ t g, N.Follows M (F.restrictDiag sep x y) s t f g ∧
      (t : Set G.Pt) = G.incidence x y s ∧ tsupport g ⊆ (t : Set G.Pt) ∧
      (∀ q, Integrable (fun d => f (x*d/y)) (G.contact q) ∧
        g q = scale x * ∫ d, f (x*d/y) ∂G.contact q) ∧
      ∀ T : Compacts G.Pt, t ≤ T →
        ∃ e : M.patch T ≤ (N.patch s).restrict (F.restrictDiag sep x y),
          M.m0 T * (((N.frac s f).restrict (F.restrictDiag sep x y)).image e) = M.frac T g := by
  obtain ⟨t,g,p,inc,w,k⟩ := h.binary.follows_transverse h.unary hf off
    (F := F.restrictDiag sep x y) (fun _ _ => h.transverse)
  refine ⟨t,g,p,inc,w,fun q => ?_,fun T i => ?_⟩
  · rw [k]
    obtain ⟨a,b⟩ := integral_signed off hf q
    exact ⟨a,b.symm⟩
  obtain ⟨e,u⟩ := p
  refine ⟨(h.unary.patch_anti i).trans e.le,?_⟩
  rw [h.unary.frac_monoSet w i, ←u,Frac.image_image, mul_comm]

end Sites.Frame.PatternLaws

namespace Game.CurveRules

open CategoryTheory PrimeSpectrum

variable {k : Type} [Field k] {g : Game G k} {A : Arena G} {s : Scores A g.R}
  [ContinuousConstSMul G.Z G.Pt]
variable (h : g.CurveRules s) (res sep : Bool)
include h

local notation "M" => g.plane res sep
local notation "T" => g.board res sep (free _ 2)

theorem gate_open [g.GraphRules] {a F U : Pattern G.Z} {d : g.Chart (free _ 2)}
    (e : a.Envelope F) (hd : g.Gate F U d)
    {K} (k : U.foot ≤ K) {X : Aff _} (f : X ⟶ (T).base) :
    preimage f (((M).patch K).on T) ≤ basicOpen (coeff f d) ∧
      basicOpen (coeff f d) ≤ preimage f (((M).patch a.foot).on T) := by
  have l := (h.laws res sep).binary.toLaw
  have i : d ∈ ((M).ord a).on T := by rw [h.plane_board]; exact g.mem_graphIdeal (hd.tests.soft e)
  have j : ∀ z ∈ ((M).ord U).on T, d ∣ z := by rw [h.plane_board]; exact fun _ => hd.dvd
  obtain ⟨b,c⟩ := l.socket i j
  rw [← preimage_basicOpen]
  exact ⟨fun _ hx => b (l.patch_anti k T hx),fun _ hx => c hx⟩

end Game.CurveRules

section
variable {k : Type} [CommRing k] {D E : Display k}
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {M : Marks X D} {N : Marks Y E} {F : DisplayMap E D}
  {s : Compacts X} {t : Compacts Y} {f : C_c(X, ℝ)} {g : C_c(Y, ℝ)}

/-- `Follows` gives equality after identifying patches. -/
theorem Marks.Follows.equal (h : M.Follows N F s t f g) :
    ∃ e : (M.patch s).restrict F = N.patch t,
      e ▸ (M.frac s f).restrict F = N.frac t g := by
  have aux {U V : E.Patch} {a : Frac U} {b : Frac V} (e : V = U) (h : a.image e.le = b) :
      e.symm ▸ a = b := by
    subst U
    simpa using h
  obtain ⟨e,p⟩ := h
  exact ⟨e.symm,aux e p⟩

open CategoryTheory

/-- Thus `Frac.restrict_on` applies literally on these presentation sites. -/
theorem Sites.Frame.stage_sites {Z : Type} [Group Z] (F : Frame k Z) [F.Vertical] :
    (∀ sep c, IsSite (F.stage sep c)) ∧
    (∀ c, IsSiteMap (F.quot c)) ∧
    (∀ sep {c d} (u : c ⟶ d), IsSiteMap (F.sub sep u)) :=
  ⟨fun _ _ => by infer_instance, fun _ => by infer_instance, fun _ _ => by infer_instance⟩
end

section
variable {k : Type} [CommRing k] {D E : Display k} {X : Type} [TopologicalSpace X]

/-- Preservation of both ordinary and fractional orders. -/
structure Marks.Keeps (M : Marks X D) (N : Marks X E) (F : DisplayMap E D) : Prop where
  ordinary (a) : (M.ord a).restrict F = N.ord a
  fractional (s : Compacts X) {f : C_c(X, ℝ)} :
    tsupport f ⊆ (s : Set X) → M.Follows N F s s f f

theorem Marks.Fracs.keeps [IsSite D] [IsSite E] {M : Marks X D} {N : Marks X E}
    (m : M.Fracs) (n : N.Fracs) {F : DisplayMap E D} (r : ∀ a, (M.ord a).restrict F = N.ord a) :
    M.Keeps N F := ⟨r,fun _ _ i => m.follows_same n i r⟩
end

namespace Game

variable {k : Type} [Field k] {g : Game G k} {A : Arena G} {s : Scores A g.R}
  [ContinuousConstSMul G.Z G.Pt]

theorem SingleRules.stack_translate [T2Space G.Pt] (h : g.SingleRules s) (z : G.Z)
    (S : Compacts G.Pt) {f : C_c(G.Pt, ℝ)} (hf : tsupport f ⊆ (S : Set G.Pt)) :
    ∃ T e, (g.single s).Follows (g.single s) (g.diagram.map (Context.shift _ z)) S T f e ∧
      (T : Set G.Pt) = {x | z • x ∈ S} ∧ tsupport e ⊆ (T : Set G.Pt) ∧
      ∀ x, e x = scale z * f (z • x) :=
  h.single.follows_twist h.single hf (G.ptTwist z) (fun a => h.single_turn a z)

namespace CurveRules

variable (h : g.CurveRules s)
include h

/-- From separated to unseparated. -/
theorem keeps_quot (res : Bool) :
    (g.line res s true).Keeps (g.line res s false) ((g.curve res).quot _) ∧
      (g.plane res true).Keeps (g.plane res false) ((g.curve res).quot _) :=
  ⟨(h.laws _ _).unary.keeps (h.laws _ _).unary
      (fun a => congrArg (fun m => m.ord a) (h.line_quot res)),
    (h.laws _ _).binary.keeps (h.laws _ _).binary
      (fun a => congrArg (fun m => m.ord a) (h.plane_quot res))⟩

/-- `fc:topos:restriction`(1). -/
theorem keeps_relax (sep : Bool) :
    (g.line false s sep).Keeps (g.line true s sep) (g.relaxStage sep _) ∧
      (g.plane false sep).Keeps (g.plane true sep) (g.relaxStage sep _) := by
  refine ⟨(h.laws _ _).unary.keeps (h.laws _ _).unary (fun a => ?_),
    (h.laws _ _).binary.keeps (h.laws _ _).binary (fun a => ?_)⟩
  · apply Display.Eqn.ext
    intro X
    change ((g.line _ _ _).ord _).on _ = _
    rw [h.line_on,h.line_on]
    rfl
  · apply Display.Eqn.ext
    intro X
    change ((g.plane _ _).ord _).on _ = _
    rw [h.plane_on,h.plane_on]
    rfl

end CurveRules

omit [ContinuousConstSMul G.Z G.Pt] in
/-- Site hypotheses for the pullbacks above. -/
theorem functorial_sites (g : Game G k) :
    (∀ res, (g.curve res).Vertical) ∧
    (∀ sep c, IsSiteMap (g.relaxStage sep c)) ∧
    (∀ c, IsSite (g.stack c)) ∧
    (∀ c z, IsSiteMap (g.diagram.map (Context.shift c z))) :=
  ⟨fun _ => by infer_instance, fun _ _ => by infer_instance,
    fun _ => by infer_instance, fun _ _ => by infer_instance⟩

end Game
end OAI.NumberTheory.Langlands.FundamentalCurve
