module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.RAdic
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AdicProper
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ProperConstructible.Arch
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BAPI
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Residue.Right
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Leray
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Probe
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.Finite

/-! # Proper Künneth over an algebraically closed field -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function NumberTheory.Langlands.AG Space

variable {K : Type} [Field K] [IsAlgClosed K]
  {X Y Z : Spc} {x : X ⟶ spec K} {y : Y ⟶ spec K}
  {f : Z ⟶ X} {g : Z ⟶ Y} {ℓ : ℕ} [Fact ℓ.Prime]

lemma Tower.zero_Q (T : Tower ℓ) (h : ∀ n, Subsingleton (T.obj n)) : Subsingleton T.Q := by
  suffices ∀ x : T.Q, x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  obtain ⟨a,x,rfl⟩ := Tower.smul_integral x
  have t : x = 0 := Tower.lim.ext' fun n => (h n).allEq _ _
  rw [t,map_zero,smul_zero]

def originK (K : Type) [Field K] [IsAlgClosed K] : etale.Pt (spec K) :=
  ⟨GeoFld.of K,𝟙 _⟩

lemma originK_split : (originK K).Split :=
  fun N => ⟨N.t,rfl,N.w⟩

namespace RAdic

lemma finite [ProperAdic] (inv : InvertibleOn (spec K) ℓ) (hx : Proper x) (i) :
    Module.Finite ℚ_[ℓ] (alg etale ℓ X i) :=
  ((Adic.good_unit ℓ etale X).fg_H hx inv i).Q

lemma bounded [ProperConstructible] (inv : InvertibleOn (spec K) ℓ) (hx : Proper x) :
    ∃ d : ℕ, ∀ i, d < i → Subsingleton (alg etale ℓ X i) := by
  have : NoetherianScheme (spec K) := by infer_instance
  obtain ⟨d,h⟩ := ProperConstructible.bounds hx inv
  let A := Adic.unit ℓ etale X
  refine ⟨d,fun i hi => Tower.zero_Q (A.H i) (fun n => ?_)⟩
  have t := h (A.killed n) ((Adic.good_unit _ _ _).constructible n) i hi (originK K)
  exact ⟨fun _ _ => (A.edgeAt_split x _ originK_split i n).1 (t.allEq _ _)⟩

variable [ProperBC]

omit [IsAlgClosed K] in
private lemma intRight_bijective
    (inv : InvertibleOn (spec K) ℓ) (hx : Proper x) (hy : Proper y)
    (sq : IsPullback f g x y)
    (p : etale.Pt X) (hp : (p.map x).Split) (k) :
    ((intEdge ℓ f p k).comp (intPull etale ℓ g k)).Bijective := by
  have := hx.finiteType.noetherian
  exact fun n => Residue.right_bijective (ℓ^(n+1)) f g p x y sq.w.symm hp k
    (ProperBC.base hy ((U etale ℓ Y).killed n) sq.flip (inv.pull x) k)

open GAlg

omit [IsAlgClosed K] in
private lemma product_frame
    (hs : ∀ p : etale.Pt (spec K), p.Split)
    (inv : InvertibleOn (spec K) ℓ) (hx : Proper x) (hy : Proper y)
    (sq : IsPullback f g x y)
    {ι : Type 1} {d : ι → ℕ} {v}
    (h : Frame (alg etale ℓ Y) d v) :
    LocalFrame f d (fun i => pull etale ℓ g _ (v i)) := by
  intro p k _
  let L := (edge ℓ f p k).comp (pull etale ℓ g k)
  have l : Bijective L := by
    have t := (intRight_bijective inv hx hy sq p (hs _) k).Q
    rw [Tower.Hom.comp_Q] at t
    exact t
  obtain ⟨b,e⟩ := h k
  have bij : Bijective (fun x : Fiber d k → ℚ_[ℓ] => ∑ i, x i • b i) :=
    ⟨fun x y e => funext (Fintype.linearIndependent_iffₛ.mp b.linearIndependent x y e),
      fun z => ⟨_,b.sum_repr z⟩⟩
  refine (congrArg Bijective ?_).mp (l.comp bij)
  funext c
  rw [Function.comp_apply,map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul,e]
  rcases i with ⟨i,rfl⟩
  rfl

variable [ProperConstructible] [ProperAdic]

theorem product [Concrete]
    (inv : InvertibleOn (spec K) ℓ) (hx : Proper x) (hy : Proper y)
    (sq : IsPullback f g x y) :
    GMod.Kunneth (cross (pull etale ℓ f) (pull etale ℓ g)) := by
  obtain ⟨ι,d,v,h⟩ := exists_frame (alg etale ℓ Y)
  obtain ⟨m,b⟩ := bounded inv hy
  have : Finite ι := h.finite (finite inv hy) m b
  have := hx.finiteType.noetherian
  have hf : Proper f := hy.base sq.flip
  exact h.kunneth _ _
    (leray (product_frame (Site.split_probe (S := etale) (GeoFld.of K)) inv hx hy sq h)
      (ProperAdic.push hf (inv.pull x)) (ProperAdic.push hx inv) _ originK_split)

end RAdic

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
