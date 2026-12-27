module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient.Lie
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient.Sound

/-!
# Restriction of local realizations to arithmetic kernel
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient

open _root_.CategoryTheory CategoryTheory P4 Pool Log Module

variable {K : Type} [Field K] [NumberField K]
  {G H : GS K} (a : Ambient ℚ G) (b : Ambient ℚ H)
  {C : Context} (P : Pool C) (j : K →ₐ[ℚ] AlgebraicClosure ℚ)


variable {L : Type} [Field L] [Algebra ℚ L]

section
variable (t : K →+* L) {d : ℚ →+* L} (e : t.comp (algebraMap ℚ K) = d)

def uConj (e : t.comp (algebraMap ℚ K) = d) : G.bc t ⟶ a.Y.bc d :=
  e ▸ (a.u.bc t : G.bc t ⟶ a.Y.bc (t.comp (algebraMap ℚ K)))

omit [Algebra ℚ L] in
lemma uConj_lie (x : G.Lie) :
    (a.uConj t e).lie (G.lieBaseChange t x) = a.Y.lieMap t e (a.u.lie x) := by
  subst d
  exact a.u.lie_baseChange _ x

omit [Algebra ℚ L] in
lemma uConj_kernel : IsKernel (a.uConj t e) (a.q.bcMap t e) := by
  subst d
  exact fun r => ⟨a.injective (r.comp t), a.exact (r.comp t)⟩

omit [Algebra ℚ L] in
lemma uConj_square {f : G ⟶ H} {g : a.Y.HomOver b.Y K}
    (h : a.u ≫ g = f ≫ b.u) :
    a.uConj t e ≫ g.bcMap t e = f.bc t ≫ b.uConj t e := by
  subst d; exact congrArg (fun u => u.bc t) h
end


variable (σ : K →ₐ[ℚ] L)

abbrev enter := a.uConj σ.toRingHom σ.comp_algebraMap

variable {D : Type*} [Category* D] [Preadditive D]
    (S : Sound L) (F : Raw C.R.W.AQ ⥤ D)


structure Playback where
  tone (σ : K →ₐ[ℚ] L) : Timbre L (F.obj (Raw.unit C.R.A).rational)
  scale (σ : K →ₐ[ℚ] L) (x : L) (k : K) :
    (tone σ).scalar x ≫ F.map ((color P j).scalar k) = (tone σ).scalar (x * σ k)
  input (V : GS ℚ) [V.IsSplitSemiAV] (σ : K →ₐ[ℚ] L) :
    Inlet (tone σ) (S.space (V.bc (algebraMap ℚ L))) (F.obj (P.D V.primary).rational)
  free (V : GS ℚ) [V.IsSplitSemiAV] : Inlet.Free (input V)
  geo {V W : GS ℚ} [V.IsSplitSemiAV] [W.IsSplitSemiAV]
    (g : V.HomOver W K) (σ : K →ₐ[ℚ] L) (x) :
    (input V σ).col x ≫ F.map (geoD P j g).rational =
      (input W σ).col (S.map (g.mapOver σ) x)
  read (V : GS ℚ) [V.IsSplitSemiAV] (σ : K →ₐ[ℚ] L) (x u) :
    (input V σ).col x ≫ F.map (P.projJ V.primary).rational ≫
       F.map ((P.lie V.emptyMotive).row u) =
    (tone σ).scalar (V.lieDualOver L u (S.period _ x))

namespace Playback

variable {P j S F} [F.Additive] [G.IsSplitSemiAV] [H.IsSplitSemiAV] (r : Playback P j S F)


variable (P j F) in
abbrev kernelObj := (a.dKer P j).map (Raw.baseChange C.R.W.aAQ ⋙ F)


def bell (τ : K →ₐ[ℚ] L) :
    Inlet (r.tone τ) (S.space (G.bc τ.toRingHom))
      (F.obj (a.homology P j).rational) :=
  (kernelObj a P j F).inlet (r.input a.Y τ) (S.map (a.enter τ))

variable (S) in
lemma kernel_pair :
    Function.Injective (S.map (a.enter σ)) ∧
    Function.Exact (S.map (a.enter σ)) (S.map (a.q.mapOver σ)) :=
  S.kernel (a.uConj_kernel _ σ.comp_algebraMap)

@[reassoc]
lemma bell_i (x) :
    (r.bell a σ).col x ≫ F.map (a.dKer P j).i.rational =
      (r.input a.Y σ).col (S.map (a.enter σ) x) :=
  (kernelObj a P j F).inlet_i (r.geo a.q σ)
    (kernel_pair a σ S).2.apply_apply_eq_zero x

lemma bell_free : Inlet.Free (r.bell a) :=
  (r.free a.Y).restrict _ _ (fun _ => r.bell_i a _) (fun _ => (kernel_pair a _ S).1)


def Complete : Prop := ∀ (V : GS ℚ) [V.IsSplitSemiAV], Inlet.Spans (r.input V)

theorem bell_spans (hc : r.Complete) : Inlet.Spans (r.bell a) :=
  ((kernelObj a P j F).coordinates (r.free a.Y) (hc _) (r.free _)
    _ _ (fun _ => r.bell_i a _) (fun _ => r.geo a.q _)
    (fun _ => (kernel_pair a _ S).1) (fun _ => (kernel_pair a _ S).2)).2

section
variable (f : G ⟶ H) (g : a.Y.HomOver b.Y K)
  (h : a.u ≫ g = f ≫ b.u)
include h

omit [F.Additive] in
@[reassoc]
lemma to_ambient (x) :
    (r.input a.Y σ).col (S.map (a.enter σ) x) ≫ F.map (geoD P j g).rational =
      (r.input b.Y σ).col (S.map (b.enter σ) (S.map (f.bc _) x)) := by
  rw [geo, ← S.comp, show a.enter σ ≫ g.mapOver σ = f.bc _ ≫ b.enter σ from
      a.uConj_square b _ σ.comp_algebraMap h, S.comp]

@[reassoc]
theorem natural (x) :
    (r.bell a σ).col x ≫ F.map (a.resD b P j g).rational =
      (r.bell b σ).col (S.map (f.bc _) x) := by
  rw [resD, SplitK.restrict,rat_comp,rat_comp,F.map_comp,F.map_comp,
      bell_i_assoc, r.to_ambient_assoc a b σ f g h]
  rfl


include r in
theorem factors (hc : r.Complete) :
    F.map (a.resD b P j g ≫ (b.dKer P j).i).rational =
      F.map ((a.dKer P j).i ≫ geoD P j g).rational := by
  apply r.bell_spans a hc
  intro τ x
  rw [rat_comp, rat_comp, F.map_comp, F.map_comp, r.natural_assoc a b τ f g h,
    bell_i, bell_i_assoc, r.to_ambient a b τ f g h]

end

private lemma eval {ι : Type} [Fintype ι] (c : Basis ι ℚ a.Y.Lie)
    {u : Dual K G.Lie} {v : Dual K (a.Y.LieOver K)}
    (hv : ∀ x, v (a.u.lie x) = u x)
    (y : (G.bc σ.toRingHom).Lie) :
    ∑ i, a.Y.lieDualOver L (c.coord i) ((a.enter σ).lie y) *
      σ (v (a.Y.lieExtend K (c i))) = G.lieDualBC σ.toRingHom u y := by
  induction y using lie_bc_induction with
  | add x y hx hy => simp only [map_add,add_mul,Finset.sum_add_distrib,hx,hy]
  | smul z y hy => simp only [map_smul,smul_eq_mul,mul_assoc, ← Finset.mul_sum,hy]
  | bc x =>
    rw [lieDualBC_baseChange,← hv]
    have e : (a.enter σ).lie (G.lieBaseChange σ.toRingHom x) =
      a.Y.lieMapOver σ (a.u.lie x) := a.uConj_lie _ σ.comp_algebraMap x
    simp only [e,lieDualOver_lieMapOver,← map_mul,← map_sum]

    refine congrArg σ ?_
    have h := congrArg v ((a.Y.lieBasisOver K c).sum_repr (a.u.lie x))
    simp only [map_sum,map_smul,smul_eq_mul,a.Y.lieBasisOver_apply] at h
    simp only [lieDualOver,← lieBasisBC_coord]
    exact h


/-- Reading a Lie coordinate gives the classical period coordinate. -/
theorem lie (x u) :
    (r.bell a σ).col x ≫ F.map (a.proj P j).rational ≫ F.map (a.pane P j u) =
      (r.tone σ).scalar (G.lieDualBC σ.toRingHom u (S.period _ x)) := by
  let c := Module.finBasis ℚ a.Y.Lie
  obtain ⟨v,hv⟩ := a.extend_row u
  rw [a.pane_eq P j hv, F.map_comp,← Category.assoc (F.map _),
    ← F.map_comp,← rat_comp,proj_i,rat_comp,F.map_comp,Category.assoc (F.map _),
    bell_i_assoc, skyRow_formula P j a.Y c, F.map_sum,← eval a σ c hv]
  simp only [Preadditive.comp_sum,F.map_comp,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Category.assoc (F.map _),← Category.assoc,r.read,S.natural,r.scale]

end Playback
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient
