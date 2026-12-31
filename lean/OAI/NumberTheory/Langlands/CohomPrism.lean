module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lumen
public import OAI.NumberTheory.Langlands.Palette.Ray
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Horizontal
public import OAI.NumberTheory.Langlands.Aug

/-!
# Ray to local complex on powers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory HeckeLFunctions

namespace Harmonic

open FundamentalCurve.Context Arena

variable {K : Type} [Group K] [TopologicalSpace K]
  (H : Harmonic K) (N : Cutoff) {n m : ℕ}

/-- Extract the grade one component of the base. -/
def legB (n) : H.B N n →L[ℂ] Legs n H :=
  (H.sigmaTarget n).mid.comp (H.readB N n).L

lemma leg_forms (x) : H.legB N n (H.formsB N n x) = x := by
  change (H.sigmaTarget n).mid (H.readB N n _) = _
  rw [H.readB_forms]
  rfl

lemma forms_leg {x} (hx : (H.B N n).gr.Homog 1 x) :
    H.formsB N n (H.legB N n x) = x := by
  refine (H.formsB_generates N n).of_homog hx (fun x => H.formsB N n (H.legB N n x) = x)
    (isClosed_eq (by fun_prop) continuous_id')
    (by simp) ?_ (fun _ _ hx => by rw [map_smul,map_smul,hx])
    (fun _ _ hx hy => by rw [map_add,map_add,hx,hy])
  intro l hl
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (show l.length = 1 by omega)
  simp [word,leg_forms]

variable {N} {M : Cutoff} (h : M ≤ N) (s : free (TimeGroup K) m ⟶ free (TimeGroup K) n)

lemma pullB_forms (x) :
    H.pullB h s (H.formsB N n x) = H.formsB M m (H.pullLegs s x) := by
  rw [← Legs.sum_single ℂ x]
  simp [formsB_single,pullB_form]

lemma leg_pull {x} (hx : (H.B N n).gr.Homog 1 x) :
    H.legB M m (H.pullB h s x) = H.pullLegs s (H.legB N n x) := by
  conv_lhs => rw [← H.forms_leg N hx,H.pullB_forms,leg_forms]

lemma sigma_leg {x y} (hx : (H.B N n).gr.Homog 1 x) (hy : (H.B N n).gr.Homog 1 y) :
    H.sigmaB N n (x*y) =
      (legQuat H.quat n).sigma (H.legB N n x) (H.legB N n y) := by
  conv_lhs => rw [← H.forms_leg N hx, ← H.forms_leg N hy,H.sigmaB_pair]

end Harmonic

namespace HeckeLFunctions.Album

open Analysis.Langlands LinearAlgebra.Langlands

open Harmonic CategoryTheory FundamentalCurve Sites Forms Lift Hyper

variable {k : Type} [Field k] [Points k]
variable {G : Ground} {H : Harmonic G.K} {A : Album k G H}
  {P Q R : Permission G.Z}
  {X : (A.D P).Test} {Y : (A.D Q).Test} {Z : (A.D R).Test}


lemma tint_form (i : A.Hop X Y) (x) :
    i.tint.omap ((A.leaf Q).formsAt Y x) = (A.leaf P).formsAt X (H.pullLegs i.f.sub x) := by
  obtain ⟨u,e⟩ := i.factor
  conv_lhs => rw [e]
  exact (((A.U Q).family.hom u).omap_comp ((A.move i.f).mapping X) _).trans
    ((congrArg _ (((A.leaf Q).forms x).natural u)).trans
      (congrArg (fun v => v.app X) ((A.transport i.f).forms x)))

section

variable (A) (X : (A.D P).Test)
local notation "F" => Setup.lumen (A.U P) X
local notation "q" => legQuat H.quat P.n

def wick : Legs P.n H →ₗ[ℝ] (F).V where
  toFun x := ((A.leaf P).formsAt X x, (A.leaf P).formsAt X ((q).J x))
  map_add' x y := Prod.ext (map_add ..) (by simp)
  map_smul' c x := Prod.ext (map_smul ..) (by
    simp
    rw [← Complex.coe_smul c x,LinearIsometryEquiv.map_smulₛₗ]
    simp)

def wax : Tens P.n H →ₗ[ℝ] (F).W :=
  (Γₘ.eval X).comp (A.leaf P).tensor

lemma wax_pair (x y) :
    A.wax X (PSquare.mul ℝ x y) =
      inkSquare _ (Square.mul ℝ ((A.leaf P).formsAt X x) ((A.leaf P).formsAt X y)) := by
  have e : PSquare.mul ℝ x y = PSquare.algebraic (Square.mul ℝ x y) := by
    rw [PSquare.algebraic,Square.mapP_mul]
    rfl
  rw [e]
  have h := (A.ready P).patterns.algebraic (Square.mul ℝ x y) X
  simp only [Square.map_mul] at h
  exact h

lemma wick_pair (x y) :
    (F).μ (A.wick X x) (A.wick X y) =
      (2 : ℝ)⁻¹ • A.wax X (PSquare.mul ℝ ((q).J x) y - PSquare.mul ℝ x ((q).J y)) := by
  rw [map_sub,wax_pair,PSquare.mul_comm ℝ x,wax_pair,← map_sub]
  exact inkPair_eq _ (A.wick X x) (A.wick X y)

variable (N : Cutoff)

def wickC : H.B N P.n →ₗ[ℂ] (F).complex.V :=
  Flash.positive (A.wick X) ∘ₗ (H.legB N P.n).toLinearMap

def waxC : H.B N P.n →ₗ[ℂ] (F).complex.W :=
  Complexif.map (A.wax X) ∘ₗ (H.sigmaB N P.n).toLinearMap

lemma light_pair {x y} (hx : (H.B N P.n).gr.Homog 1 x) (hy : (H.B N P.n).gr.Homog 1 y) :
    (F).complex.μ (A.wickC X N x) (A.wickC X N y) = A.waxC X N (x*y) := by
  change _ = Complexif.map (A.wax X) (H.sigmaB N P.n _)
  rw [H.sigma_leg hx hy]
  exact Flash.positive_prod _ _ _ (A.wick_pair X) _ _

end

section

variable [HaveOmega k] (i : A.Hop X Y)

lemma beam_wick (x) :
    i.beam.v (A.wick Y x) = A.wick X (H.pullLegs i.f.sub x) := by
  refine Prod.ext (tint_form i x) ?_
  exact (tint_form i _).trans (congrArg _ (H.pullLegs_J _ _))

lemma beam_wax (x) :
    i.beam.w (A.wax Y x) = A.wax X (H.pullTens i.f.sub x) :=
  (ts_map i _).trans ((A.ready Q).patterns.natural (A.ready P).patterns
    ((H.pullLegs i.f.sub).restrictScalars ℝ) i.tint (tint_form i) x)

variable {M N : Cutoff} (h : M ≤ N)

lemma beam_wickC {x} (hx : (H.B N Q.n).gr.Homog 1 x) :
    i.beam.complex.v (A.wickC Y N x) = A.wickC X M (H.pullB h i.f.sub x) := by
  change _ = Flash.positive (A.wick X) (H.legB M P.n (H.pullB h i.f.sub x))
  rw [H.leg_pull h _ hx]
  exact Flash.positive_natural _ _ _ (H.pullLegs i.f.sub).toLinearMap (beam_wick i) _

lemma beam_waxC {x} (hx : (H.B N Q.n).gr.Homog 2 x) :
    i.beam.complex.w (A.waxC Y N x) = A.waxC X M (H.pullB h i.f.sub x) := by
  change _ = Complexif.map (A.wax X) (H.sigmaB M P.n (H.pullB h i.f.sub x))
  rw [H.sigmaB_pull h _ _ (H.pullLegs_single _) (H.pullLegs_J _) hx]
  exact Complexif.ext (beam_wax i _) (beam_wax i _)

end

section

variable (A) (X : (A.D P).Test)
local notation "F" => Setup.lumen (A.U P) X
local notation "D" => VAt (Setup.ds (A.U P)) X

def seed : (A.trial P).M.obj X →ₗ[ℝ] D where
  toFun z := z.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def smoke : (F).M →ₗ[ℝ] D where
  toFun z := z.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def seedC : (A.trial P).complex.M.obj X →ₗ[ℂ] Complexif D :=
  Complexif.map (A.seed X)

def smokeC : (F).complex.M →ₗ[ℂ] Complexif D :=
  Complexif.map (A.smoke X)

lemma smoke_ext {x y : (F).complex.M}
    (h : (F).complex.p x = (F).complex.p y) (e : A.smokeC X x = A.smokeC X y) : x = y :=
  Complexif.ext
    (Subtype.ext (Prod.ext (congrArg Complexif.re h) (congrArg Complexif.re e)))
    (Subtype.ext (Prod.ext (congrArg Complexif.im h) (congrArg Complexif.im e)))

lemma ignite (t) (z : (A.trial P).M.obj X)
    (hz : (A.trial P).p X z = (t,0)) :
    ∃ y, (F).p y = A.wax X t ∧ A.smoke X y = A.seed X z := by
  have h := ((A.U P).red.mem_lsub _).mp z.prop
  change z.val.1 = _ at hz
  rw [hz] at h
  exact ⟨⟨(_, _),h.of_reduce⟩,rfl,rfl⟩

variable (N : Cutoff)
local notation "T" => Palette.tie (H.palette G.Pt P N) (Trial.complex (A.trial P)) X

lemma igniteC (z : T) :
    ∃ y, (F).complex.p y = A.waxC X N z.val.1.val ∧
      A.smokeC X y = A.seedC X z.val.2 := by
  obtain ⟨x,hx,ex⟩ := A.ignite X (H.sigmaB N P.n z.val.1.val).re z.val.2.re
    (congrArg Complexif.re z.prop)
  obtain ⟨y,hy,ey⟩ := A.ignite X (H.sigmaB N P.n z.val.1.val).im z.val.2.im
    (congrArg Complexif.im z.prop)
  exact ⟨⟨x,y⟩,Complexif.ext hx hy,Complexif.ext ex ey⟩

lemma exists_flame :
    ∃ m : T →ₗ[ℂ] (F).complex.M, ∀ z,
      (F).complex.p (m z) = A.waxC X N z.val.1.val ∧
        A.smokeC X (m z) = A.seedC X z.val.2 := by
  choose f p s using A.igniteC X N
  refine ⟨⟨⟨f,?_⟩,?_⟩, fun z => ⟨p z,s z⟩⟩
  · intro x y
    refine A.smoke_ext X ?_ ?_
    · rw [map_add,p,p,p,← map_add]; rfl
    · rw [map_add,s,s,s,← map_add]; rfl
  · intro c x
    change f _ = c • f x
    refine A.smoke_ext X ?_ ?_
    · rw [map_smul,p,p,← map_smul]; rfl
    · rw [map_smul,s,s,← map_smul]; rfl

/-- Comparison data: on a degree-one generator over a relation of degree
two we use its lift after forgetting the reduction. -/
def prism :
    (H.palette G.Pt P N).Ray (A.trial P).complex X (F).complex where
  aug := H.augB N P.n
  v := (A.wickC X N).comp (Submodule.subtype _)
  w := (A.waxC X N).comp (Submodule.subtype _)
  m := (A.exists_flame X N).choose
  prod x y := A.light_pair X N x.prop y.prop
  comm z := ((A.exists_flame X N).choose_spec z).1

lemma smoke_flame (z) : A.smokeC X ((A.prism X N).m z) = A.seedC X z.val.2 :=
  ((A.exists_flame X N).choose_spec z).2

end

variable [G.DivPull] [HaveOmega k]

lemma seed_midC (i : A.Hop X Y) (x) :
    A.seedC X (A.midC.map i x) = Complexif.map (A.ds.map i) (A.seedC Y x) := rfl

omit [G.DivPull] in
lemma smoke_beam (i : A.Hop X Y) (x) :
    A.smokeC X (i.beam.complex.m x) = Complexif.map (A.ds.map i) (A.smokeC Y x) := rfl

/-- Naturality; allows dropping the cutoff at the same time. -/
lemma prism_natural {M N} (h : M ≤ N) (i : A.Hop X Y) {g}
    (b : (H.palette G.Pt Q N).Bridge (A.trial Q).complex
      (H.palette G.Pt P M) (A.trial P).complex (H.pullB h i.f.sub) g)
    (hg : ∀ x, g x = A.midC.map i x) (x) :
    i.beam.complex.map ((A.prism Y N).map x) =
      (A.prism X M).map (b.map x) := by
  refine (A.prism Y N).natural _ b _ (fun v => beam_wickC i h v.prop)
    (fun w => beam_waxC i h w.prop) ?_ x
  intro z z' h₁ h₂
  apply A.smoke_ext X
  · rw [i.beam.complex.comm,Palette.Ray.comm,Palette.Ray.comm,← h₁]
    exact beam_waxC i h z.val.1.prop
  · rw [smoke_beam,smoke_flame,smoke_flame,← h₂,hg,seed_midC]

end HeckeLFunctions.Album
end OAI.NumberTheory.Langlands
