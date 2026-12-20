module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Family
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Casts

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Deformation

open BFlag Plane

variable {S X : Scheme.{0}} {d : ℕ}

namespace Ink

variable {R A : Type} [CommRing R] [CommRing A]

abbrev Pairs (d : ℕ) := Side × {ij : Fin d × Fin d // ij.1 ≠ ij.2}

variable (a : Side → Fin d → R)

def delta : R := ∏ p : Pairs d, (a p.1 p.2.1.1 - a p.1 p.2.1.2)

def color (u : R) (b : Side) (i : ℕ) : R :=
  ∏ p : Pairs d, ((if p.1 = b ∧ p.2.1.1.val = i then u else a p.1 p.2.1.1) - a p.1 p.2.1.2)

lemma color_at (b : Side) (i j : Fin d) :
    color a (a b i) b j = if i = j then delta a else 0 := by
  split
  · subst j
    refine Finset.prod_congr rfl (fun p _ => ?_)
    split
    · next h => rw [h.1, Fin.ext h.2]
    · rfl
  · next ne =>
    apply Finset.prod_eq_zero (Finset.mem_univ (⟨b, ⟨⟨j,i⟩,Ne.symm ne⟩⟩ : Pairs d))
    simp

lemma map_color (u) (b i) (f : R →+* A) :
    f (color a u b i) = color (fun c j => f (a c j)) (f u) b i := by
  simp [color, map_prod, apply_ite f]

lemma delta_unit {k : Type} [Field k] (o : Sp k ⟶ S) (U : Sheet k d)
    {a : Side → Fin d → S.Raw} (e : ∀ b j, o.rawMap (a b j) = Sp.raw (U.a b j)) :
    IsUnit (o.rawMap (delta a)) := by
  rw [delta, map_prod, IsUnit.prod_iff]
  intro p _
  rw [map_sub, e,e, ← map_sub]
  exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ((U.inj _).ne p.2.2))).map Sp.raw

end Ink

open Ink

variable {N : S.Line} {a : Side → Fin d → S.Raw}

lemma reg_mark_color (p : X ⟶ Plane S) (ha : ∀ b j, N.Reg (a b j))
    {u} (hu : (p.lineMap (stageLine N)).Reg u)
    (x) (hz : IsUnit ((flag p).z x)) (b i) :
    ((p ≫ π S).lineMap (∏ _ : Pairs d, N)).RegAt x
      (color (fun c j => (p ≫ π S).rawMap (a c j)) u b i) := by
  have h1 : (flag p).H.RegAt x 1 :=
    ((flag p).reg_z x).congr <|
      (((flag p).reg_z x).eventually_isUnit hz).mono (fun y hy => (flag p).normalize_z y hy)
  rw [map_prod]
  refine LineBundle.regAt_prod (fun p _ => LineBundle.RegAt.sub ?_ ((ha _ _).pull _ _))
  split
  · refine LineBundle.RegAt.of_mul ?_ h1 isUnit_one
    rw [one_mul, line_comp]
    rw [stageLine, map_mul] at hu
    exact hu x
  · exact (ha _ _).pull _ _

theorem paint_family [Spectral] (two : 2 ≤ d)
    {P : Polynomial (Plane S).Raw} (hp : Book d (stageLine N) P)
    (ha : ∀ b j, N.Reg (a b j))
    (roots : ∀ b j, P.eval₂ (corner S b).rawMap (a b j) = 0) :
    ∃ M : Family S d, ∀ {k : Type} [Field k] (o : Sp k ⟶ S) (U : Sheet k d),
      Casts ((map o).lineMap (stageLine N)) (P.map (map o).rawMap) U.p U.u →
      (∀ b j, o.rawMap (a b j) = Sp.raw (U.a b j)) → M.Contains o U := by
  have hδ : (∏ _ : Pairs d, N).Reg (delta a) :=
    LineBundle.reg_prod fun _ _ => (ha _ _).sub (ha _ _)
  obtain ⟨g,v,gL,gt,_⟩ := Gauge.of_reg hδ
  obtain ⟨X,p,u,h,hc⟩ := Spectral.realize hp
  let s := p ≫ π S
  let mark b j := s.rawMap v.val * color (fun c i => s.rawMap (a c i)) u b j
  have reg (b j x) (hz : IsUnit ((flag p).z x)) :
      (s.lineMap g.L).RegAt x (mark b j) := by
    rw [gL,map_mul]
    exact ((LineBundle.reg_principal S.𝒪 v).pull s x).mul (reg_mark_color p ha h.reg x hz b j)

  have ex (b i) :
      ∃ σ, σ ≫ p = corner S b ∧ σ.rawMap u = a b i ∧
        ∀ j : Fin d, σ.rawMap (mark b j) = if i = j then g.t else 0 := by
    obtain ⟨σ,w,r⟩ := h.lift (corner S b) (by
      rw [stageLine,map_mul,corner_H,one_mul,← line_comp,corner_π,Scheme.Hom.id_lineMap]
      exact ha b i) (roots b i)
    have raw (z) : σ.rawMap (s.rawMap z) = z := by
      rw [← raw_comp, show σ ≫ s = 𝟙 _ by rw [← Category.assoc, w, corner_π],
        Scheme.Hom.id_rawMap]
      rfl
    refine ⟨σ,w,r,fun j => ?_⟩
    simp only [mark,map_mul,map_color,raw,r,color_at,gt]
    split
    · rfl
    · rw [mul_zero]
  refine ⟨⟨X,p,two,N,P,u,hp,h,hc,a,g,mark,reg,ex⟩,?_⟩
  intro k _ o U cast e
  obtain ⟨i,pb,r⟩ := h.exists_pullback cast
  refine ⟨i, ⟨pb.w,r,e,?_⟩, pb.paste_vert (sq o)⟩
  change g.pull o = 1
  rw [Gauge.eq_one]
  simp only [Gauge.mem_good,Gauge.pull_t,gt,map_mul]
  exact Pi.isUnit_iff.mp ((v.isUnit.map _).mul (delta_unit o U e))

end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
