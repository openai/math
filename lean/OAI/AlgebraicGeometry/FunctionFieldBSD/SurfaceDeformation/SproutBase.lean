module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Sprout

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace Deformation.Sprout

variable {X S T Y D X' S' T' Y' : Scheme.{0}} {L : X.Line} {x : X.Raw}
    {s : X ⟶ S} {r : T ⟶ S} {δ : Gauge T}
    {f : Y ⟶ X} {b : Y ⟶ T} {y : Y.Raw}
    (sp : Sprout L x s r δ f b y)

include sp

lemma xbc {j : Y' ⟶ Y} {a : X' ⟶ X} {g : Y' ⟶ X'}
    (sq : IsPullback j g f a) :
    Sprout (a.lineMap L) (a.rawMap x) (a ≫ s) r δ g (j ≫ b) (j.rawMap y) := by
  constructor
  · rw [← Category.assoc,← sq.w,Category.assoc,sp.w,Category.assoc]
  · rw [← raw_comp, ← sq.w, raw_comp, sp.eq,map_mul,raw_comp]
  · rw [← line_comp, ← sq.w,line_comp,line_comp, ← map_div]
    exact sp.reg.pull j
  · intro Z u v e w d
    refine sq.hom_ext (sp.ext ?_ ?_ ?_) e
    · rw [Category.assoc,Category.assoc,sq.w,← Category.assoc,e,Category.assoc]
    · rwa [Category.assoc,Category.assoc]
    · rwa [raw_comp,raw_comp]
  · intro Z u v z w e h
    obtain ⟨l,h1,h2,h3⟩ := sp.lift (u ≫ a) v z ((Category.assoc ..).trans w)
      (by rwa [raw_comp]) (by rwa [line_comp])
    obtain ⟨k,hw,he⟩ := sq.exists_lift _ _ h1
    exact ⟨k,he, by rw [← Category.assoc,hw,h2], by rw [← raw_comp,hw,h3]⟩

lemma tbc {j : Y' ⟶ Y} {c : T' ⟶ T} {g : Y' ⟶ T'}
    (sq : IsPullback j g b c) :
    Sprout L x s (c ≫ r) (δ.pull c) (j ≫ f) g (j.rawMap y) := by
  constructor
  · rw [Category.assoc, sp.w, ← Category.assoc, sq.w, Category.assoc]
  · rw [raw_comp,sp.eq,map_mul, Gauge.pull_t,← raw_comp,sq.w,raw_comp]
  · rw [Gauge.pull_L, ← line_comp, ← sq.w,line_comp,line_comp, ← map_div]
    exact sp.reg.pull j
  · intro Z u v e w d
    refine sq.hom_ext (sp.ext ?_ ?_ ?_) w
    · rwa [Category.assoc,Category.assoc]
    · rw [Category.assoc,Category.assoc,sq.w,← Category.assoc,w,Category.assoc]
    · rwa [raw_comp,raw_comp]
  · intro Z u v z w e h
    obtain ⟨l,h1,h2,h3⟩ := sp.lift u (v ≫ c) z (w.trans (Category.assoc ..).symm)
      (by rw [raw_comp]; exact e) (by rw [line_comp]; exact h)
    obtain ⟨k,hw,he⟩ := sq.exists_lift _ _ h2
    exact ⟨k, by rw [← Category.assoc,hw,h1], he, by rw [← raw_comp,hw,h3]⟩

lemma rebase {c : S' ⟶ S} {a : X' ⟶ X} {s' : X' ⟶ S'} {r' : T ⟶ S'}
    (sq : IsPullback a s' s c) (e : r' ≫ c = r) :
    ∃ g : Y ⟶ X', g ≫ a = f ∧
      Sprout (a.lineMap L) (a.rawMap x) s' r' δ g b y := by
  obtain ⟨g,h,w⟩ := sq.exists_lift f (b ≫ r') (by rw [Category.assoc,e,sp.w])
  refine ⟨g,h,w,by rw [← raw_comp,h,sp.eq],by rw [← line_comp,h]; exact sp.reg, ?_, ?_⟩
  · intro Z i j u
    exact sp.ext (by rw [← h,← Category.assoc,u,Category.assoc])
  · intro Z u v z w' e' reg
    obtain ⟨l,h1,h2,h3⟩ := sp.lift (u ≫ a) v z
      (by rw [Category.assoc,sq.w,← Category.assoc,w',Category.assoc,e])
      (by rwa [raw_comp]) (by rwa [line_comp])
    exact ⟨l,sq.hom_ext (by rw [Category.assoc,h,h1])
      (by rw [Category.assoc,w,← Category.assoc,h2,w']), h2,h3⟩

lemma fiber (hx : L.Reg x) (h : δ = 1) : IsPullback f b s r := by
  subst δ
  have e : f.rawMap x = y := by simpa using sp.eq
  refine .mk' sp.w ?_ ?_
  · intro Z u v a d
    exact sp.ext a d (by rw [← e, ← raw_comp,a,raw_comp])
  · intro Z u v w
    obtain ⟨l,h1,h2,_⟩ := sp.lift u v (u.rawMap x) w (by simp)
      (by simpa using hx.pull u)
    exact ⟨l,h1,h2⟩

lemma boundary {i : D ⟶ X} {j : Y' ⟶ Y}
    (hi : i.IsHypersurface x) (hj : j.IsHypersurface y) :
    ∃ a : Y' ⟶ D, a ≫ i = j ≫ f ∧ IsPullback a (j ≫ b) (i ≫ s) r := by
  have := hi.closed
  have := hj.closed
  obtain ⟨a,e⟩ := hi.lift (j ≫ f) (by rw [raw_comp,sp.eq,map_mul,hj.eq_zero,mul_zero])
  refine ⟨a,e,.mk' (by rw [← Category.assoc,e,Category.assoc,Category.assoc,sp.w]) ?_ ?_⟩
  · intro Z u v h w
    refine (cancel_mono j).mp (sp.ext ?_ ?_ ?_)
    · rw [Category.assoc,Category.assoc, ← e, ← Category.assoc,h,Category.assoc]
    · rwa [Category.assoc,Category.assoc]
    · rw [raw_comp,raw_comp,hj.eq_zero,map_zero,map_zero]
  · intro Z u v w
    obtain ⟨l,h1,h2,h3⟩ := sp.lift (u ≫ i) v 0 (by rwa [Category.assoc])
      (by rw [raw_comp,hi.eq_zero,map_zero,mul_zero]) (LineBundle.reg_zero _)
    obtain ⟨k,h⟩ := hj.lift _ h3
    exact ⟨k, (cancel_mono i).mp (by rw [Category.assoc,e, ← Category.assoc,h,h1]),
      by rw [← Category.assoc,h,h2]⟩

end Deformation.Sprout
end OAI.AlgebraicGeometry.FunctionFieldBSD
