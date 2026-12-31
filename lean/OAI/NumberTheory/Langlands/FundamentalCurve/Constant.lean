module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Glue
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.IdealBC

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveRules

public import OAI.NumberTheory.Langlands.FundamentalCurve.Marks.Classification
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.StageSheaf
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Rigid
import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Covariance
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CoverInduction

/-!
# Label rigidity
A map between the stages of the curve (including its powers) is exactly
a substitution of labels.

Evaluate on the board. Locally it chooses literal labels; this choice is
unique on every nonempty-domain flat slice of the board by regularity of
the contact ideals. Glue its indicator functions, noting that they must be
row-invariant, hence constant.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.VCover

open CategoryTheory

variable {k : Type} [Field k] {D : Display k} [IsSite D]
variable {X : D.Test} (c : VCover X)

abbrev scalar {X Y : D.Test} (f : Y ⟶ X) := coeff (baseMap f)

omit [IsSite D] in
theorem scalar_comp {Y Z : D.Test} (f : Z ⟶ Y) (g : Y ⟶ X) (t) :
    scalar (f ≫ g) t = scalar f (scalar g t) := by
  rw [scalar, baseMap_comp]; rfl

theorem ext_coeff {a b} (h : ∀ i, scalar (c.f i) a = scalar (c.f i) b) : a = b :=
  c.covering.joint.eq_of_coeff (fun i => (c.vflat i).flat) h

include c in
theorem exists_nonempty [Nontrivial X.base.unop] :
    ∃ i, Nontrivial (c.Y i).base.unop := by
  by_contra! h
  exact zero_ne_one (c.ext_coeff fun i => (h i).allEq ..)

variable {F : D.Testᵒᵖ ⥤ Type 1} {L : Type}

/-- Gluing the characteristic function of a choice of section. -/
theorem choice
    (x : SAt F X) (y : L → SAt F X)
    (hit : ∀ i, ∃ l, rsec F (c.f i) x = rsec F (c.f i) (y l))
    (sep : ∀ {Z} (f : Z ⟶ X), VFlat f → Nontrivial Z.base.unop →
      Function.Injective (fun l => rsec F f (y l)))
    (ρ : L → k) :
    ∃ t, ∀ {Z} (f : Z ⟶ X)
      (_ : ∀ {W} (p : W ⟶ Z), VFlat p → Nontrivial W.base.unop →
        Function.Injective (fun l => rsec F (p ≫ f) (y l))) (l),
      rsec F f x = rsec F f (y l) → scalar f t = algebraMap k _ (ρ l) := by
  choose u eq using hit
  obtain ⟨t,w,_⟩ := c.covering.joint.glue_coeff (fun i => (c.vflat i).flat)
    (fun i => algebraMap k _ (ρ (u i))) (fun i j => by
      obtain ⟨P,p,q,_,s,S⟩ := (c.vflat j).exists_square (c.f i)
      refine ⟨_,_,_,S,?_⟩
      cases subsingleton_or_nontrivial P.base.unop with
      | inl => exact Subsingleton.elim ..
      | inr h =>
        have k : u i = u j := by
          apply sep (p ≫ c.f i) (((c.vflat j).baseChange s).comp (c.vflat i)) h
          change rsec F _ _ = rsec F _ _
          rw [rsec_comp, ← eq, ← rsec_comp, s.w, rsec_comp, rsec_comp, eq j]
        rw [AlgHom.commutes, AlgHom.commutes, k])
  refine ⟨t, fun {Z} f i l e => (c.pull f).ext_coeff (fun j => ?_)⟩
  rw [← scalar_comp, (c.square f j).w, scalar_comp]
  have e' : scalar (c.f j) t = algebraMap k _ (ρ (u j)) := w j
  rw [e', AlgHom.commutes, AlgHom.commutes]
  cases subsingleton_or_nontrivial ((c.pull f).Y j).base.unop with
  | inl => exact Subsingleton.elim ..
  | inr h =>
    have k : l = u j := by
      apply i _ ((c.pull f).vflat j) h
      change rsec F _ _ = rsec F _ _
      rw [rsec_comp, ← e, ← rsec_comp, (c.square f j).w, rsec_comp, rsec_comp, eq j]
    rw [k]

theorem resolves
    [Nontrivial X.base.unop] (sh : Presheaf.IsSheaf D.J F)
    (x : SAt F X) (y : L → SAt F X)
    (rigid : ∀ t, (∀ r : X ⟶ X, rsec F r x = x → (∀ l, rsec F r (y l) = y l) →
      scalar r t = t) → ∃ v, t = algebraMap k _ v)
    (sep : ∀ {Z} (f : Z ⟶ X), VFlat f → Nontrivial Z.base.unop →
      Function.Injective (fun l => rsec F f (y l)))
    (hit : ∀ i, ∃ l, rsec F (c.f i) x = rsec F (c.f i) (y l)) :
    ∃ l, x = y l := by
  classical
  obtain ⟨j,h⟩ := c.exists_nonempty
  obtain ⟨l,e⟩ := hit j
  let ρ (l' : L) : k := if l = l' then 1 else 0
  obtain ⟨t,w⟩ := c.choice x y hit sep ρ
  have read (i l) (m : rsec F (c.f i) x = rsec F (c.f i) (y l)) :
      scalar (c.f i) t = algebraMap k _ (ρ l) :=
    w _ (fun _ v => sep _ (v.comp (c.vflat i))) l m
  obtain ⟨v,k₁⟩ := rigid t (by
    intro r rx ry
    apply c.ext_coeff
    intro i
    obtain ⟨l,m⟩ := hit i
    rw [read i l m, ← scalar_comp]
    refine w _ ?_ l (by rw [rsec_comp, rsec_comp, rx, ry, m])
    intro _ p vp hp a b eq
    apply sep (p ≫ c.f i) (vp.comp (c.vflat i)) hp
    simpa only [← Category.assoc, rsec_comp, ry] using eq)
  have one : v = 1 := by
    have h := read j l e
    rw [k₁, AlgHom.commutes] at h
    have : v = ρ l := (algebraMap k _).injective h
    simpa [ρ] using this
  refine ⟨l,c.covering.ext sh fun i => ?_⟩
  cases subsingleton_or_nontrivial (c.Y i).base.unop with
  | inl => exact (subsingleton_at_empty sh _).allEq ..
  | inr =>
    obtain ⟨l',m⟩ := hit i
    by_cases n : l = l'
    · rwa [n]
    · have h := read i l' m
      rw [k₁, one] at h
      simp [ρ,n] at h

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.VCover

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveRules

open Sites Context CategoryTheory

variable {k : Type} [Field k] {G : Ground} {g : Game G k} {A : Arena G} {s : Scores A g.R}
variable [ContinuousConstSMul G.Z G.Pt] [G.Places] [G.IntersectionRules]
  {c : Context G.Z}
  (h : g.CurveRules s) (res : Bool)

include h

theorem grid_regular {i j : Label c} (z : i ≠ j) :
    ∃ d ∈ (g.curve res).contactIdeal (g.grid res c) i j, IsRegular d := by
  by_cases e : i.leg = j.leg
  swap
  · exact h.double_regular (pair i j) e (.single 1 0)
  let l := coord c i.leg
  have k : pair i j = l.toOne ≫ pairDiag i.z j.z := by
    rw [pairDiag, comp_pair]
    congr 1
    · exact Label.ext rfl (mul_one _).symm
    · exact Label.ext e.symm (mul_one _).symm
  let X := (g.curve res).point false (g.grid res c) l.toOne
  let b : Pattern G.Z := .single 1 0
  have m : i.z / j.z ∉ b.carrier := fun m => z
    (Label.ext e (div_eq_one.mp m))
  obtain ⟨a,r⟩ := Ground.IntersectionRules.restrict m
  let law := h.laws res false
  rw [law.tube, k]
  change ∃ d ∈ (((g.plane res false).ord b).restrict
    ((g.curve res).sub false (pairDiag i.z j.z))).on X, IsRegular d
  rw [law.transverse m r, h.line_on]
  exact h.single_regular l.toOne a

local notation "F" => g.curve res

theorem grid_inj {X : (F).site.Test} (f : X ⟶ g.grid res c)
    (ff : IsFlatMap (baseMap f)) (nz : Nontrivial X.base.unop) {i j}
    (eq : (F).Rel X (((F).subst f).pull i) (((F).subst f).pull j)) :
    i = j := by
  by_contra z
  obtain ⟨d,m,q⟩ := h.grid_regular res z
  have := h.tubeLaw res
  rw [(F).rel_iff, Frame.Contact, Frame.contactIdeal_pull] at eq
  have zero : coeff (baseMap f) d = 0 :=
    show _ ∈ (⊥ : Ideal X.base.unop) from eq ▸ Ideal.mem_map_of_mem (coeff (baseMap f)) m
  have q' := regular_coeff_flat ff q
  apply zero_ne_one (α := X.base.unop)
  rw [zero] at q'
  exact q'.left ((zero_mul _).trans (zero_mul _).symm)

end OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveRules

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.PatternLaws

open Context CategoryTheory TopologicalSpace

variable {k : Type} [CommRing k] {G : Ground}
variable [ContinuousConstSMul G.Z G.Pt] {F : Frame k G.Z} [F.TubeLaw]
  {sep} {M N} (h : F.PatternLaws sep M N)

include h

/-- Locus of graph in the curve square (or its preimage in Y square).
Test labels, which suffice since locally surjective. -/
theorem graph (X : F.site.Test) (i j) (z : G.Z) :
    F.Rel X i (z • j) ↔ (N.m {z}).on (F.point sep X (pair i j)) = ⊥ := by
  have e : pair i j ≫ pairShift 1 z = pair i (z • j) := by
    rw [pairShift, comp_pair]
    change pair ((1 : G.Z) • i) (z • j) = _
    rw [one_smul]
  have p : (Pattern.single (1 : G.Z) 0).shift 1 z = .baseOn {z} := by
    rw [Pattern.single_zero]
    refine Pattern.ext' (Set.ext fun x => ?_) (fun x => ?_)
    · simp [Pattern.baseOn, div_eq_one]
    · rw [Pattern.shift_apply]; exact mul_zero _
  rw [F.rel_iff, Contact, h.tube, ← e, Marks.m, ← p, ← h.shift]


variable [G.Places] [G.IntersectionRules]

/-- Fixed equation, using diagonal restriction. -/
theorem fixed {z : G.Z} (hz : z ≠ 1) :
    ∃ K : Compacts G.Pt,
      (∀ p, p ∈ K ↔ z • p = p) ∧
      ∀ (X : F.site.Test) i,
        F.Rel X i (z • i) ↔ (M.m K).on (F.point sep X i.toOne) = ⊥ := by
  let b : Pattern G.Z := .baseOn {z}
  have av : 1 / 1 ∉ b.carrier := by rw [div_one]; exact hz.symm
  obtain ⟨a,r⟩ := Ground.IntersectionRules.restrict av
  refine ⟨a.foot,fun p => ?_, fun X i => ?_⟩
  · change _ ∈ a.carrier ↔ _
    rw [r.carrier]
    simp [Ground.incidence, b, Pattern.baseOn]
  have ht (p) : G.D b 1 1 p = 0 := by
    have e : (0 : NNReal) • b = b := Pattern.zero_smul _
    conv_lhs => rw [← e]
    rw [Ground.D_smul]
    simp
  have up : a = Pattern.baseOn a.foot :=
    Pattern.ext' rfl fun p =>
      le_antisymm (ENNReal.ofReal_eq_zero.mp ((r.height p).trans (ht p))) (a.nonneg p)
  have d : i.toOne ≫ pairDiag (1 : G.Z) 1 = pair i i := by
    rw [pairDiag, comp_pair]
    change pair ((1 : G.Z) • i) ((1 : G.Z) • i) = _
    rw [one_smul]
  rw [h.graph, Marks.m, Marks.m, ← d, ← up, ← h.transverse av r]


theorem fixed_nonempty [T2Space G.Pt] (q : M.Detects) {z : G.Z} (hz : z ≠ 1) :
    (∃ X i, F.Rel X i (z • i) ∧ Nontrivial X.base.unop) ↔
      ∃ p : G.Pt, z • p = p := by
  obtain ⟨K,m,r⟩ := h.fixed hz
  constructor
  · rintro ⟨X,i,e,n⟩
    rw [r] at e
    by_contra! a
    have emp : K = ⊥ := bot_unique fun p hp => (a p ((m _).mp hp)).elim
    rw [emp, q.m_bot] at e
    exact top_ne_bot (α := Ideal X.base.unop) e
  · rintro ⟨p,hp⟩
    by_contra! a
    have l : Pattern.baseOn K ≤ 0 := by
      apply q.locus_subset.mp
      intro T t
      have e : ((F.label T).label 0).toOne = F.label T := by
        apply Context.hom_ext
        intro i; have : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        subst i; rfl
      have n := a (F.under T) _ ((r _ ((F.label T).label 0)).mpr (by rw [e]; exact t))
      have : Subsingleton T.base.unop := n
      exact Subsingleton.elim ..
    exact l.1 ((m _).mpr hp)

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.PatternLaws

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame

open Context CategoryTheory

variable {k Z : Type} [CommRing k] [Group Z] (F : Frame k Z)

/-- A covering map doesn't change the list of labels. -/
theorem isIso_subst_vflat [F.Vertical] {X Y : F.site.Test} {f : X ⟶ Y} (hf : VFlat f) :
    IsIso (F.subst f) := by
  let b := baseMap f
  obtain ⟨x,p,hp,e⟩ := IsPrest.hasLift (F.fiber Y) b
  have h := Vertical.stable (F := F) p (e.symm ▸ hf.flat) (F.ok Y)
  let g : F.test _ h ⟶ Y := F.fiberMap (hb := F.ok Y) p
  have hg : Cartesian g :=
    F.cartesian_of_total ((Pseudo.cartesian_incl_map_iff p).mpr hp)
  have eqn : baseMap g = baseMap f := (F.baseMap_fiberMap _ _ p).trans e
  let i := hf.cartesian.iso hg (.refl _) (by simp [eqn])
  have s : F.subst i.hom = F.subst f := by
    have t : i.hom ≫ g = f := Cartesian.iso_fac ..
    conv_rhs => rw [← t, subst_comp]
    exact (Category.comp_id _).symm
  rw [← s]
  exact ⟨_, (F.subst_comp i.hom i.inv).symm.trans (by simp),
    (F.subst_comp i.inv i.hom).symm.trans (by simp)⟩

theorem eq_pt_true_of_eq {sep} {X : F.site.Test} {d : Context Z}
    {i j : F.idx X ⟶ d} (h : F.objectPt sep X i = F.objectPt sep X j) :
    F.objectPt true X i = F.objectPt true X j := by
  cases sep
  · rw [← objectQuot_pt,h,objectQuot_pt]
  · exact h

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Sites Context CategoryTheory

variable {k : Type} [Field k] {G : Ground} (g : Game G k) (res sep : Bool)
variable {c d : Context G.Z}

local notation "F" => g.curve res
local notation "X" => g.grid res c

/-- To test maps from an object, it suffices to test on the chart. -/
theorem object_ext_grid {Y : (F).site.Sh} {a b : (F).object sep c ⟶ Y}
    (h : asec a.hom X ((F).objectPt sep X (𝟙 c)) =
      asec b.hom X ((F).objectPt sep X (𝟙 c))) :
    a = b := by
  refine (F).object_ext fun Z t => ?_
  let f : Z ⟶ X := (F).forget (g.hit ((F).point sep Z t))
  have e : rsec _ f ((F).objectPt sep X (𝟙 c)) = (F).objectPt sep Z t := by
    rw [Frame.objectPt_res, Category.comp_id]; rfl
  rw [← e, ← rsec_asec, ← rsec_asec, h]

namespace CurveRules

variable {A : Arena G} {s : Scores A g.R} {g}
variable [ContinuousConstSMul G.Z G.Pt] [G.Places] [G.IntersectionRules]
variable (h : g.CurveRules s) (rg : (g.stage c).Rigid)
include h

theorem grid_pt_sep {Z : (F).site.Test} (f : Z ⟶ X)
    (ff : IsFlatMap (baseMap f)) (nz : Nontrivial Z.base.unop) :
    Function.Injective (fun t : c ⟶ d => rsec _ f ((F).objectPt sep X t)) := by
  have := h.tubeLaw res
  intro t u e
  dsimp only at e
  rw [Frame.objectPt_res, Frame.objectPt_res] at e
  exact Context.hom_ext fun i => h.grid_inj res f ff nz
    (((F).objectPt_eq.mp ((F).eq_pt_true_of_eq e)) i)

include rg

theorem grid_pt_injective :
    Function.Injective ((F).objectPt sep X (c := d)) := by
  intro i j e
  exact h.grid_pt_sep res sep (𝟙 X) (VFlat.id X).flat rg.nontrivial (congrArg _ e)

/-- Every row-invariant section of stage d at chart c is a literal substitution. -/
theorem row_pt (x : SAt ((F).object sep d).obj X)
    (rx : ∀ r, rsec _ (g.gridRow r) x = x) :
    ∃ t : c ⟶ d, x = (F).objectPt sep X t := by
  have : Nontrivial (X).base.unop := rg.nontrivial
  obtain ⟨w,hit⟩ := ((F).locally_pt x).vcover
  refine w.resolves ((F).object sep d).property x _ ?_
    (fun _ ff nz => h.grid_pt_sep res sep _ ff.flat nz) ?_
  · intro t ht
    refine rg.scalar t fun r => ?_
    have e := ht (g.gridRow r) (rx r) (fun u => by
      rw [Frame.objectPt_res, g.subst_gridRow, Category.id_comp])
    rw [VCover.scalar, g.coeff_gridRow] at e
    exact e
  · intro i
    obtain ⟨t,ht⟩ := hit i
    have := (F).isIso_subst_vflat (w.vflat i)
    exact ⟨inv ((F).subst (w.f i)) ≫ t,
      by rw [← ht, Frame.objectPt_res, IsIso.hom_inv_id_assoc]⟩

/-- The functor on stages (including all powers) is fully faithful. -/
theorem objectSub_bijective :
    Function.Bijective ((F).objectSub sep (c := c) (d := d)) := by
  constructor
  · intro t u e
    have eu := congrArg (fun a => asec a.hom X ((F).objectPt sep X (𝟙 c))) e
    rw [Frame.objectSub_pt, Frame.objectSub_pt, Category.id_comp, Category.id_comp] at eu
    exact h.grid_pt_injective res sep rg eu
  intro f
  let x := asec f.hom X ((F).objectPt sep X (𝟙 c))
  obtain ⟨t,e⟩ := h.row_pt res sep rg x (by
    intro r
    unfold x
    rw [rsec_asec,Frame.objectPt_res,g.subst_gridRow,Category.id_comp])
  refine ⟨t, g.object_ext_grid res sep ?_⟩
  rw [Frame.objectSub_pt, Category.id_comp]
  exact e.symm

omit rg in
/-- All endomorphisms of Y (or of the curve) are given by the group action,
uniquely. -/
theorem objectAction_bijective (rigid : (g.stage (free G.Z 1)).Rigid) :
    Function.Bijective ((F).objectAction sep) := by
  have b : Function.Bijective (Context.shift (free G.Z 1)) := by
    constructor
    · intro x y e
      exact congrArg (fun a => (a.label 0).z) e
    · intro t
      refine ⟨(t.label 0).z, Context.hom_ext fun i => ?_⟩
      have : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      subst i
      exact Label.ext (Subsingleton.elim (α := Fin 1) _ _) rfl
  exact (h.objectSub_bijective res sep rigid).comp b

end CurveRules
end OAI.NumberTheory.Langlands.FundamentalCurve.Game
