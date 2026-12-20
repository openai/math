module

public import OAI.NumberTheory.BSD.C03.Slope.Conv
public import OAI.NumberTheory.BSD.C03.Strong.Scalable
public import OAI.NumberTheory.BSD.C03.Transport.Defs
public import OAI.NumberTheory.BSD.C06.LexCut.Width
public import OAI.NumberTheory.BSD.C06.PLim.Basic
public import OAI.NumberTheory.BSD.C06.Pair.Budget
public import OAI.NumberTheory.BSD.C06.Pair.Corner
public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
public import OAI.NumberTheory.BSD.C06.Lex.WidthGrid
public import OAI.NumberTheory.BSD.C06.Lex.WidthAffine
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Currency
public import OAI.NumberTheory.BSD.C12.BLex.Defs
public import OAI.NumberTheory.BSD.C14.Dual.Basic
public import OAI.NumberTheory.BSD.Cat.Neutral.Linear
public import OAI.NumberTheory.BSD.Cat.Ultra.Linear
import OAI.NumberTheory.BSD.C03.Interval
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.C03.Transport.Link
import OAI.NumberTheory.BSD.C04.D.Finish.Neutral
import OAI.NumberTheory.BSD.C06.Lex.WidthLinear
import OAI.NumberTheory.BSD.C06.Lex.WidthPush
import OAI.NumberTheory.BSD.C06.LexCut.Good
import OAI.NumberTheory.BSD.C06.PLim.Change
import OAI.NumberTheory.BSD.C06.PLim.XP
import OAI.NumberTheory.BSD.C06.Poly.EulerMore
import OAI.NumberTheory.BSD.C06.Poly.EulerChange
import OAI.NumberTheory.BSD.Cat.Mat.Link

/-!
# Fleet criterion

For an individual span, consider a coupled source that gives data
for **all** trials. Here we abstract the inputs regarding costs and
diagonal lengths on the full-conjunction cut. Given such a fleet,
take two sequence limits: the paired trials chosen by low-cost
selection on the grid. The two neutral modules then have volumes
controlled by the two polynomials respectively.

Still to combine: tests (using more of the cuts along these same
sequences) and endpoints.
-/

public section
noncomputable section

/-!
## Descending a width module along a faithful left exact functor

Given `f` and a grid on which its values and marker actions descend, one can
lift to a module `F` into the source with a link to `f`.
-/

namespace OAI.NumberTheory.BSD.LexMod

open AG ShaFiniteness ShaFiniteness.Stage
open RankCircuits.EC (Geo)

variable {C D : Stage} {P : AddFun C D} [P.LExact] [P.Faithful]
variable {S : LexChart}

theorem Link.reflect_isLinear {K : Type} [CommRing K] [Over K S.X]
    {s : C.Scalars K} {t : D.Scalars K} {F : LexMod S C} {f : LexMod S D}
    (l : Link P F f) (hp : P.Linear s t) (hf : f.IsLinear t) : F.IsLinear s := by
  constructor
  intro U V a b
  exact ((l.rel_mapObj U V _).eq_iff
    ((hp.rel_scalar (l.link V) a).comp (l.rel_mapObj U V b))).mp (hf.map_smul U V a b)

variable [LexSiteAPI] [LexCogenAPI]

theorem descend_of_site (f : LexMod S D)
    {ι J : Type} {L : ι → Line S.X} {s : Line.Setup S.X J}
    (hs : s.IsSite L) (U : ι → S.Obj) (e : ∀ i, (L i).vb ≃ᵥ (U i).vb)
    {X : ι → C.Obj} (l : ∀ i, P.Link (X i) (f.obj (U i)))
    (desc : ∀ i j (a : (U i).vb ⟶ᵥ (U j).vb),
      ∃ b, (l i).relHom (l j) b (f.map (U i) (U j) a)) :
    ∃ (F : LexMod S C) (k : Link P F f), ∀ i, ∃ p : F.obj (U i) ≅ₒ X i,
      k.app (U i) = (P.mapIso p).trans (l i).iso := by
  choose b hb using desc
  let T : SecData (fun i => (U i).vb) C :=
    { obj := X
      map := b
      map_id i := ((hb i i _).eq_iff (l i).rel_id).mp (f.map_id _)
      map_add i j _ _ := ((hb i j _).eq_iff ((hb ..).add (hb ..))).mp (f.map_add ..)
      map_comp i _ k _ _ := ((hb i k _).eq_iff ((hb ..).comp (hb ..))).mp (f.map_comp ..) }
  have gen : Cogen U := cogen_of_site U hs e
  have pencil : T.PencilLex s := by
    intro i p
    obtain ⟨j,k,c,r,h⟩ := f.pencilLex U hs.toStable e i p
    refine ⟨j,k,c,r,?_⟩
    have hc : (l i).relHom ((l j).prod (l j))
        (T.pencilCol (s.pen p) i j c) ((f.restrict U).pencilCol (s.pen p) i j c) :=
      (hb ..).prod (hb ..)
    have hr : ((l j).prod (l j)).relHom (l k)
        (T.pencilRow (s.pen p) j k r) ((f.restrict U).pencilRow (s.pen p) j k r) :=
      (hb ..).neg.desc (hb ..)
    exact ⟨hc.reflect_injective h.1, hc.reflect_exact hr h.2⟩
  obtain ⟨F,⟨p⟩⟩ := exists_of_pencilLex U hs e pencil
  let e' : ((F.push P).restrict U).Iso (f.restrict U) :=
    { app := fun i => (P.mapIso (p.app i)).trans (l i).iso
      naturality := fun i j a => by
        change ((l j).iso.hom ∘ₒ P.map (p.app j).hom) ∘ₒ P.map ((F.restrict U).map i j a) =
          f.map (U i) (U j) a ∘ₒ (l i).iso.hom ∘ₒ P.map (p.app i).hom
        rw [Obj.Hom.assoc, ← P.map_comp, p.naturality, P.map_comp,
          ← Obj.Hom.assoc, ← Obj.Hom.assoc (f.map ..), ← (hb i j a).comm] }
  exact ⟨F, extendIso U gen e', fun i => ⟨p.app i, extendIso_app U gen e' i⟩⟩

theorem descend_of_grid [EncodeAPI] [stage.GradeAPI] [stage.SetupAPI]
    {E : Geo} {J : Scope} (f : LexMod (widthChart E J) D)
    {G : Set Width} (hg : IsGrid J G) {X : G → C.Obj}
    (l : ∀ i, P.Link (X i) (f.eval i))
    (desc : ∀ i j : G, ∀ a ∈ marks E (j.1 - i.1), ∃ b,
      (l i).relHom (l j) b (f.act i j a)) :
    ∃ (F : LexMod (widthChart E J) C) (k : Link P F f), ∀ i : G, ∃ p : F.eval i ≅ₒ X i,
      k.eval i = (P.mapIso p).trans (l i).iso := by
  apply f.descend_of_site (hg.site_tagLine E) (tagProbes E J G) (fun _ => .refl _) l
  intro i j a
  have h := desc i j _ (encodeHom_tag_mem (hg.valid i.2) (hg.valid j.2) a)
  rwa [act_encodeHom] at h

end OAI.NumberTheory.BSD.LexMod

/-!
## Bundle proxies

Around the grid points of a width module, we exhibit forms on the
values there, with integrality of action. We want this only eventually,
per grid point or pair of points, so we work with "proxies", generic
map from a bundle; thus the same math but a total operation financed
by occasional failures of bijectivity.
-/

@[expose] section
namespace OAI.NumberTheory.BSD.C06.Pair
open AC ShaFiniteness ShaFiniteness.Stage

structure Proxy {A : AC} (X : A.G.Obj) where
  bundle : A.Bundle
  arrow : bundle.fiber ⟶ₒ X

namespace Proxy
variable {A : AC} {X Y : A.G.Obj}

/-- Integral lift of a map. -/
def Allows (x : Proxy X) (y : Proxy Y) (f : X ⟶ₒ Y) : Prop :=
  ∃ b : x.bundle ⟶ᵦ y.bundle, y.arrow ∘ₒ b.fiber = f ∘ₒ x.arrow

/-- Successful with mass m and nonnegative slopes. -/
structure Fits (x : Proxy X) (m : ℝ) : Prop where
  bij : Function.Bijective x.arrow
  slopes : x.bundle.SlopesGE 0
  mass : x.bundle.mass = m

variable [A.Tensor]

def scale (x : Proxy X) (R : A.Bundle) : Proxy (R.fiber ⊗ₒ X) where
  bundle := R ⊗ᵦ x.bundle
  arrow := R.fiber.tensLeft.map x.arrow

theorem Allows.scale (R : A.Bundle)
    {x : Proxy X} {y : Proxy Y} {f : X ⟶ₒ Y} (h : x.Allows y f) :
    (x.scale R).Allows (y.scale R) (R.fiber.tensLeft.map f) := by
  obtain ⟨b,hb⟩ := h
  exact ⟨R.id ⊗ₕᵦ b,
    (R.fiber.tensLeft.map_comp _ _).symm.trans
      ((congrArg R.fiber.tensLeft.map hb).trans (R.fiber.tensLeft.map_comp _ _))⟩

theorem Fits.scale [A.Conv] {x : Proxy X} {m : ℝ} (h : x.Fits m)
    {R : A.Bundle} (r : R.Neutral) :
    (x.scale R).Fits (R.rank * m) where
  bij := (R.fiber.tensLeft.mapIso ⟨x.arrow, h.bij⟩).bijective
  slopes := by simpa [Proxy.scale] using r.slopesGE.tens h.slopes
  mass := by simp [Proxy.scale, r.mass_zero, h.mass]

end Proxy
end OAI.NumberTheory.BSD.C06.Pair
end

/-!
## Passing to the neutral stage in the limit

We use the grid realization of width modules and a criterion for
neutrality in the limit. In particular the inputs don't need to e.g.
justify bundle-integrality at general widths: only the generic module
and the arithmetic grid proxies are needed.
-/

namespace OAI.NumberTheory.BSD.C06.Pair
open AC AG ShaFiniteness ShaFiniteness.Stage Filter
open scoped Topology
open RankCircuits.EC (Geo)

variable {ι : Type} {A : ι → AC} {E : Geo} {J : Scope}

@[expose] def Calm (u : Ultrafilter ι) {X : ∀ i, (A i).G.Obj}
    (x : ∀ i, Proxy (X i)) : Prop :=
  ∃ m, Tendsto m u (𝓝 (0 : ℝ)) ∧ ∀ᶠ i in (u : Filter ι), (x i).Fits (m i)

/-- Criterion at a grid: bounded lengths, calm proxies, and
integrality of the arrows. -/
@[expose] def Safe (u : Ultrafilter ι)
    (F : ∀ i, LexMod (widthChart E J) (A i).G) : Prop :=
  ∃ (G : Set Width) (_ : IsGrid J G) (x : ∀ (w : G) (i), Proxy ((F i).eval w)),
    (∀ w ∈ G, ∃ r, ∀ᶠ i in (u : Filter ι), ((F i).eval w).vol ≤ r) ∧
    (∀ w, Calm u (x w)) ∧
    ∀ v w : G, ∀ a ∈ marks E (w.1 - v.1), ∀ᶠ i in (u : Filter ι),
      (x v i).Allows (x w i) ((F i).act v w a)

variable {u : Ultrafilter ι}
variable {B : AC} [∀ i, (A i).Tensor] [B.Tensor]
variable {P : AC.Transport u A B}

private theorem reaches {X : ∀ i, (A i).G.Obj}
    {x : ∀ i, Proxy (X i)} (h : Calm u x) {Z : B.G.Obj} (l : P.G.Link X Z) :
    ∃ (Y : B.N.Obj) (k : B.nG.Link Y Z)
      (s : P.Link (fun i => (x i).bundle) (B.nb Y)),
      s.fiber.relHom l (fun i => (x i).arrow) k.iso.hom := by
  obtain ⟨m,m0,fit⟩ := h
  have slopes := fit.mono fun i hi => hi.slopes
  have mass := m0.congr' (fit.mono fun i hi => hi.mass.symm)
  have r := P.limit.tendsto_vol l
  simp only [Pi.one_apply, one_mul] at r
  have rk : Tendsto (fun i => (x i).bundle.rank) u (𝓝 Z.vol) :=
    r.congr' (fit.mono fun i hi => (Obj.Iso.vol_eq ⟨(x i).arrow, hi.bij⟩).symm)
  obtain ⟨y,⟨s⟩⟩ := P.has (ui_of_slopesGE_zero slopes rk mass)
  have neu := s.neutral_of_slopesGE_zero slopes mass
  have rel := s.fiber.rel_map l (fun i => (x i).arrow)
  exact ⟨y.nobj neu, ⟨⟨_,P.limit.bijective rel (fit.mono fun _ hi => hi.bij)⟩⟩, s, rel⟩

variable [LexSiteAPI] [LexCogenAPI] [EncodeAPI] [stage.GradeAPI] [stage.SetupAPI]

/-- The width-module limit exists and admits a neutral lift. -/
theorem Safe.lands {F : ∀ i, LexMod (widthChart E J) (A i).G}
    (h : Safe u F) (P : AC.Transport u A B) :
    ∃ N : LexMod (widthChart E J) B.N, Nonempty (P.G.LLink F (N.push B.nG)) := by
  obtain ⟨G,hg,x,bdd,calm,act⟩ := h
  obtain ⟨f,⟨l⟩⟩ := P.G.has_llink (F := F) (.of_grid hg (fun w hw => P.admG (bdd w hw)))
  choose Y k s rel using (fun w => reaches (calm w) (l.eval w))
  have step (v w : G) (a) (ha : a ∈ marks E (w.1 - v.1)) :
      ∃ b, (k v).relHom (k w) b (f.act v w a) := by
    classical
    let b (i) : (x v i).bundle ⟶ᵦ (x w i).bundle :=
      if h : (x v i).Allows (x w i) ((F i).act v w a) then h.choose else 0
    refine ⟨B.ofNbMap _ _ ((s v).map (s w) b), ?_⟩
    rw [AddFun.Link.relHom_iff, B.nG_map_ofNbMap]
    apply P.limit.hom_eq ((rel w).comp ((s v).rel_map (s w) b).fiber)
      ((l.rel_act v w a).comp (rel v))
    filter_upwards [act v w a ha] with i hi
    dsimp only [b]
    rw [dite_eq_left hi]
    exact hi.choose_spec
  obtain ⟨N,e,_⟩ := f.descend_of_grid hg k step
  exact ⟨N,⟨l.relink e.symm⟩⟩

end OAI.NumberTheory.BSD.C06.Pair

/-!
## The quotient proxy and its cost
-/

namespace OAI.NumberTheory.BSD.C06.Pair
open AG AC ShaFiniteness ShaFiniteness.Stage OrderDual
open scoped ENNReal

variable {A : AC} {S : LexChart}

/-- Tab at a grid point (or any object): arithmetic cost of the dual cut. -/
@[expose] def tab (F : BLex S A) (X : F.gen.Cut) (U : S.Obj) : ℝ≥0∞ :=
  ((F.obj U).cost (toDual (X.obj U))).toENNReal

structure Claim (F : BLex S A) (X : F.gen.Cut) (U : S.Obj) : Prop where
  slopes : (F.obj U).SlopesGE 0
  acyclic : X.Acyclic U.vb
  quot : X.HasQuot
  cost : tab F X U < ∞

variable {F : BLex S A} {X : F.gen.Cut} {U V : S.Obj}

theorem Claim.dgood (h : Claim F X U) : (F.obj U).DGood (toDual (X.obj U)) :=
  ((F.obj U).cost_ne_top _).mp (WithTop.toENNReal_lt_top.mp h.cost).ne

theorem Claim.good (h : Claim F X U) : (F.obj U).Good (X.obj U) := h.dgood.good

private def Claim.model (h : Claim F X U) : Proxy (X.quot.obj U) where
  bundle := (F.obj U).quot (X.obj U) h.good
  arrow := (h.quot.quotObj U h.acyclic).hom

open Classical in
def receipt (F : BLex S A) (X : F.gen.Cut) (U : S.Obj) : Proxy (X.quot.obj U) :=
  if h : Claim F X U then h.model else ⟨F.obj U, 0⟩

private theorem Claim.eqn (h : Claim F X U) : receipt F X U = h.model :=
  dite_eq_left h

theorem Claim.fits (h : Claim F X U) : (receipt F X U).Fits (tab F X U).toReal := by
  rw [h.eqn]
  have sl : h.model.bundle.SlopesGE 0 :=
    ((F.obj U).proj _ h.good).integral.slopesGE (X.obj U).proj_surjective h.slopes
  refine ⟨(h.quot.quotObj U h.acyclic).bijective, sl, ?_⟩
  have e : (F.obj U).fee (toDual (X.obj U)) = h.model.bundle.mass :=
    ((F.obj U).mass_quot _ h.good).symm
  rw [tab, h.dgood.cost_eq, WithTop.toENNReal_coe, e, ENNReal.toReal_ofReal]
  simpa using sl.le_mass

theorem Claim.allows (h : Claim F X U) (k : Claim F X V)
    (a : U.vb ⟶ᵥ V.vb) :
    (receipt F X U).Allows (receipt F X V) (X.quot.map U V a) := by
  rw [h.eqn, k.eqn]
  exact ⟨(F.map U V a).quotMap h.good k.good (X.map_le U V a),
    h.quot.quotObj_nat U V a h.acyclic k.acyclic⟩

end OAI.NumberTheory.BSD.C06.Pair

/-!
## Normalized quotient circle

We take two trials. On each separately we take the generic quotient
by the active cut, change width variables by the designated
normalizer, and scale to normalize Euler lengths. The resulting
circle for one trial thus carries half the weight. It too is on
the generic stage. For arithmetic control we attach proxies, with
their own cost accounting, likewise normalized.
-/

namespace OAI.NumberTheory.BSD.C06.Pair.Single
open AC AG ShaFiniteness ShaFiniteness.Stage
open scoped ENNReal
open RankCircuits.EC (Geo)

variable {δ s : ℚ} {c : Color} {ι : Type} (x : Single δ s) (S : Span c ι)

@[expose] def spin : WidthAffine S.scope S.scope :=
  .linear ((normalizer_good S x).roundSubst S.allDiv (normalizer_in S x).1)
    (normalizer_in S x)

theorem spin_diag (a b) :
    (x.spin S).wt (S.diag a b) = S.diag (s • a) ((x.r * s) • b) :=
  pullW_diag S x a b

private theorem diag_spin (W : Width) (h : DiagonalWidthIn S.scope W) :
    DiagonalWidthIn S.scope (pullW (x.spin S).A W) := by
  refine h.pull (normalizer_good S x) (normalizer_in S x).2 ?_
  intro i _ j k hj hk
  exact (show i = j from by_contra fun ne => hj (S.diag_off _ _ ne)).symm.trans
    (by_contra fun ne => hk (S.diag_off _ _ ne))

@[expose] def share (n : ℕ) : ℝ := (2 : ℝ)⁻¹ * (x.unit n)⁻¹

theorem share_pos (n) : 0 < x.share n := mul_pos (by norm_num) (inv_pos.mpr (x.unit_pos _))

def multiplier (n : ℕ) (A : AC) [A.Tensor] [A.Scalable] : A.Bundle :=
  (A.scaler _ (x.share_pos n)).U

variable {A : AC} [A.Tensor] [A.Scalable] {E : Geo}

theorem rank_multiplier (n) : (x.multiplier n A).rank = x.share n :=
  (A.scaler _ (x.share_pos n)).rank_U

private theorem neutral_multiplier (n) : (x.multiplier n A).Neutral :=
  (A.scaler _ (x.share_pos n)).neutral_U

variable (F : BLex (widthChart E S.scope) A) (X : F.gen.Cut)

@[expose] def spot (W : Width) : (widthChart E S.scope).Obj :=
  .ofTag ((x.spin S).wt W)

/-- Good conditions for width W. -/
structure Lit (W : Width) : Prop where
  valid : GoodWidthIn S.scope W
  ambient : F.gen.Good ((x.spin S).wt W)
  cut : X.Good ((x.spin S).wt W)

variable [stage.GradeAPI] [Fintype ι]

def circle : LexMod (widthChart E S.scope) A.G :=
  (X.quot.change (x.spin S)).push (x.multiplier (Fintype.card ι) A).fiber.tensLeft

def model (W : Width) : Proxy ((x.circle S F X).eval W) :=
  (receipt F X (x.spot S W)).scale (x.multiplier (Fintype.card ι) A)

variable {x S F X} {W V : Width}

theorem model_fits [A.Conv] (h : Claim F X (x.spot S W)) :
    (x.model S F X W).Fits
      (x.share (Fintype.card ι) * (tab F X (x.spot S W)).toReal) := by
  rw [← x.rank_multiplier (A := A)]
  exact h.fits.scale (x.neutral_multiplier _)

theorem model_act (h : Claim F X (x.spot S W)) (k : Claim F X (x.spot S V)) (a) :
    (x.model S F X W).Allows (x.model S F X V) ((x.circle S F X).act W V a) :=
  (h.allows k _).scale _

namespace Lit

variable [LexCogenAPI] [LexSiteAPI] [stage.SetupAPI]

section
omit [A.Tensor] [A.Scalable] [Fintype ι]

theorem claim (h : x.Lit S F X W)
    (sl : (F.obj (x.spot S W)).SlopesGE 0) (cost : tab F X (x.spot S W) < ∞) :
    Claim F X (x.spot S W) :=
  ⟨sl, h.cut.isAcyclic, h.cut.hasQuot, cost⟩

private theorem qgood (h : x.Lit S F X W) : X.quot.ChangeGood (x.spin S) W :=
  (LexMod.Cut.quot_good h.cut h.ambient).changeGood_diag _ h.valid (x.diag_spin S)

private theorem volEuler_quot [EP.EulerAPI] (h : x.Lit S F X W) :
    X.quot.volEuler = F.gen.volEuler - X.sub.volEuler := by
  symm
  apply sub_eq_of_eq_add'
  apply LexMod.volEuler_short (f := X.incl) (g := X.proj)
    h.cut.hasGood h.qgood.good.hasGood
  exact h.cut.hasGood.eventually_good.mono fun _ hw => h.cut.hasQuot.short.eval hw

end

theorem linear (h : x.Lit S F X W) {k : A.G.KLin Kalg}
    (lin : F.gen.IsLinear k.toScalars) : (x.circle S F X).IsLinear k.toScalars :=
  ((lin.quot h.cut.hasQuot).change _).push (k.tensLeft_linear _)

theorem good (h : x.Lit S F X W) : (x.circle S F X).Good W :=
  h.qgood.change_good.push _

theorem euler [stage.PDDAPI] [EP.EulerAPI] (h : x.Lit S F X W) :
    (x.circle S F X).volEuler = (2 : ℝ)⁻¹ • normalize S x
      (F.gen.volEuler - X.sub.volEuler) := by
  let R := x.multiplier (Fintype.card ι) A
  calc
    _ = R.rank • (X.quot.change (x.spin S)).volEuler :=
      ((X.quot.change _).rootLink _).volEuler_push_eq_smul h.qgood.change_good.hasGood
        (TensorVol.vol_tens R.fiber)
    _ = _ := by
      rw [x.rank_multiplier, h.qgood.volEuler_linear rfl, h.volEuler_quot, share,
        mul_smul, normalize_eq]
      rfl

end Lit

end OAI.NumberTheory.BSD.C06.Pair.Single

/-!
## Fleet
-/


namespace OAI.NumberTheory.BSD.C06.Pair
open AC AG ShaFiniteness EP Filter
open RankCircuits.EC (Geo)
open scoped ENNReal Topology ComplexOrder

variable {c : Color} {ι : Type}

structure Fleet (E : Geo) (S : Span c ι) (A : AC) where
  ambient : ∀ {δ s}, Single δ s → BLex (widthChart E S.scope) A
  cut : ∀ {δ s} (x : Single δ s), (ambient x).gen.Cut

namespace Span
variable (S : Span c ι)

theorem dock_grid : IsGrid S.scope S.dock where
  nonempty := S.dock_nonempty
  valid _ h := by obtain ⟨d,rfl⟩ := h; exact d.good S
  step _ _ h hi :=
    let t := DiagonalWidthIn.step hi
    S.dock_add h t.1 t.2

theorem diag_decomp_pd {W} (h : DiagonalWidthIn S.scope W) (hp : W.PD S.scope) :
    ∃ a b, (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧ W = S.diag a b := by
  obtain ⟨a,b,-,-,rfl⟩ := S.diag_decomp h.1 h.2
  refine ⟨a,b,fun i => ?_,fun i => ?_,rfl⟩
  · have h := hp.diag_pos (S.y_mem i)
    rw [S.diag_y] at h; simpa using h.1
  · have h := hp.diag_pos (S.z_mem i)
    rw [S.diag_z] at h; simpa using h.1

end Span

namespace Fleet

variable [Fintype ι] {E : Geo} {S : Span c ι} {A : AC}
variable (f : Fleet E S A)

@[expose] def bill (δ : ℚ) (d : Dock ι) : Fee δ :=
  fun _ x => tab (f.ambient x) (f.cut x) (x.spot S (d.width S))

@[expose] def poly {δ s} (x : Single δ s) : Poly :=
  normalize S x ((f.ambient x).gen.volEuler - (f.cut x).sub.volEuler)

/-- Trials with vanishing normalized costs at the dock. -/
@[expose] def Light (u : Ultrafilter ℕ) {δ s : ℕ → ℚ} (x : ∀ n, Single (δ n) (s n)) : Prop :=
  ∀ d, Tendsto (fun n => scaled (Fintype.card ι) (f.bill (δ n) d) _ (x n)) u (𝓝 0)

variable [DecidableEq ι] [A.Tensor]

structure Sound (k : A.G.KLin Kalg) : Prop where
  linear {δ s} (x : Single δ s) :
    (f.ambient x).gen.IsLinear k.toScalars
  lit {δ s} (x : Single δ s) {a b} : Ready δ Finset.univ a b →
    x.Lit S (f.ambient x) (f.cut x) (S.diag a b)
  law {δ s} (x : Single δ s) : DiagLaw S δ Finset.univ (f.poly x)
  slopes {δ s} (x : Single δ s) (d : Dock ι) :
    ((f.ambient x).obj (x.spot S (d.width S))).SlopesGE 0
  cheap {δ} (g : Forecast δ) (d) : Cheap g (scaled (Fintype.card ι) (f.bill δ d))

variable {f} {k : A.G.KLin Kalg}

theorem Sound.select (h : f.Sound k) (p : Nat.Primes) (u : Ultrafilter ℕ)
    (hu : (u : Filter ℕ) ≤ atTop) :
    ∃ x : ℕ → Double p, Fine u (fun n => (x n).δ) ∧
      f.Light u (fun n => (x n).lo) ∧ f.Light u (fun n => (x n).hi) := by
  obtain ⟨x,xδ,xc⟩ := double_select p _ (fun _ => h.cheap)
  exact ⟨x,⟨fun _ => Double.small _, xδ.mono_left hu⟩,
    fun d => (xc d).1.mono_left hu, fun d => (xc d).2.mono_left hu⟩

variable [stage.GradeAPI] [stage.SetupAPI] [LexCogenAPI] [LexSiteAPI]
variable [A.Scalable]

def circle (f : Fleet E S A) {δ s} (x : Single δ s) :=
  x.circle S (f.ambient x) (f.cut x)

namespace Sound

variable (h : f.Sound k)
include h

section
variable {δ s} (x : Single δ s)

theorem circle_linear : (f.circle x).IsLinear k.toScalars :=
  (h.lit x (.half x.small)).linear (h.linear x)

theorem dock_good (d : Dock ι) : (f.circle x).Good (d.width S) :=
  (h.lit x (d.ready x.small _)).good

theorem circle_euler [stage.PDDAPI] [EP.EulerAPI] :
    (f.circle x).volEuler = (2 : ℝ)⁻¹ • f.poly x :=
  (h.lit x (.half x.small)).euler

end

variable {δ s : ℕ → ℚ} {u : Ultrafilter ℕ}
variable (x : ∀ n, Single (δ n) (s n)) (fi : Fine u δ) (li : f.Light u x)

section
include li

omit [A.Scalable] in
private theorem claim {W} (hw : W ∈ S.dock) :
    ∀ᶠ n in (u : Filter ℕ), Claim (f.ambient (x n)) (f.cut (x n)) ((x n).spot S W) := by
  obtain ⟨d,rfl⟩ := hw
  filter_upwards [(cost_negligible (li d)).1] with n hn
  exact (h.lit _ (d.ready (x n).small _)).claim (h.slopes _ d) hn

private theorem calm [A.Conv] {W} (hw : W ∈ S.dock) :
    Calm u (fun n => (x n).model S (f.ambient (x n)) (f.cut (x n)) W) := by
  obtain ⟨d,rfl⟩ := hw
  have hlim : Tendsto (fun n => (x n).share (Fintype.card ι) * (f.bill _ d _ (x n)).toReal)
      u (𝓝 0) := by
    simpa only [Single.share, mul_assoc, mul_zero] using
      (cost_negligible (li d)).2.const_mul (2 : ℝ)⁻¹
  exact ⟨_, hlim, (h.claim x li ⟨d,rfl⟩).mono fun _ => Single.model_fits⟩

end

include fi

theorem eventually_good {W : Width} (hw : DiagonalWidthIn S.scope W) (hp : W.PD S.scope) :
    ∀ᶠ n in (u : Filter ℕ), (f.circle (x n)).Good W := by
  obtain ⟨a,b,ha,hb,rfl⟩ := S.diag_decomp_pd hw hp
  exact (fi.ready ha hb _).mono fun _ hn => (h.lit _ hn).good

variable [stage.PDDAPI] [EP.EulerAPI]

private theorem tendsto_dock (d : Dock ι) :
    Tendsto (fun n => ((f.circle (x n)).eval (d.width S)).vol) u
      (𝓝 ((2 : ℝ)⁻¹ * busy Finset.univ d.a d.b)) := by
  have ht := fi.tendsto_diag (fun n => h.law (x n)) d.a_pos d.b_pos
  refine (ht.const_mul _).congr (fun n => ?_)
  rw [← LexMod.volEuler_eval _ (h.dock_good (x n) d), h.circle_euler]
  rw [Poly.smul_apply, Dock.width]

variable [A.Conv]
include li

theorem safe : Safe u (fun n => f.circle (x n)) := by
  refine ⟨S.dock, S.dock_grid,
    fun w n => (x n).model S (f.ambient (x n)) (f.cut (x n)) w, ?_,
    fun w => h.calm x li w.2, ?_⟩
  · rintro _ ⟨d,rfl⟩
    exact ⟨_, (h.tendsto_dock x fi d).eventually_le_const (lt_add_one _)⟩
  · intro v w a _
    filter_upwards [h.claim x li v.2, h.claim x li w.2] with _ hv hw
    exact Single.model_act hv hw a

variable {B : AC} [B.Tensor] [B.Ntensor]
variable [EncodeAPI]

theorem limit (P : AC.Transport u (fun _ => A) B)
    {k' : B.KLin Kalg} (pl : P.G.Linear (fun _ => k.toScalars) k'.G.toScalars) :
    ∃ N : LexMod (widthChart E S.scope) B.N,
      N.IsLinear k'.N.toScalars ∧ N.GoodPD ∧
      Nonempty (P.G.LLink (fun n => f.circle (x n)) (N.push B.nG)) := by
  obtain ⟨N,⟨l⟩⟩ := (h.safe x fi li).lands P
  refine ⟨N, ?_, ?_, ⟨l⟩⟩
  · exact (N.rootLink _).reflect_isLinear k'.nG_linear
      (l.isLinear pl (fun n => h.circle_linear (x n)))
  · exact N.goodPD_of_diagonal fun _ hw hp =>
      ((N.rootLink _).reflect_good (l.good_of_eventually P.limit
        (h.eventually_good x fi hw hp))).isAcyclic

end Sound

end Fleet
end OAI.NumberTheory.BSD.C06.Pair
