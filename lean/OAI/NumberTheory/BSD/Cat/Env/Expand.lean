module

public import OAI.NumberTheory.BSD.Cat.Env.Lift
public import OAI.NumberTheory.BSD.Cat.Env.IntervalMore
import OAI.NumberTheory.BSD.Cat.LinkPre
import OAI.NumberTheory.BSD.Cat.Form.PoleDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Trail

open ShaFiniteness Stage Obj Function HeckeWeil.AR

variable {A A' : AC} {F : AddFun A.G A'.G}

def HasProd (R : Trail A A' F) : Prop :=
  ∀ ⦃B B' l⦄, R.holds B B' l → ∀ ⦃D D' m⦄, R.holds D D' m →
    R.holds (B ×ᵦ D) (B' ×ᵦ D') (l.prod m)

structure HasTensor [A.Tensor] [A'.Tensor] [F.Monoidal] (R : Trail A A' F) : Prop where
  unit : R.holds A.unit A'.unit F.unitLink
  tens : ∀ ⦃B B' l⦄, R.holds B B' l → ∀ ⦃D D' m⦄, R.holds D D' m →
    R.holds (B ⊗ᵦ D) (B' ⊗ᵦ D') (l.tens m)

variable {R : Trail A A' F}
    {B D : A.Bundle} {B' D' : A'.Bundle}
    {l : F.Link B.fiber B'.fiber} {m : F.Link D.fiber D'.fiber}
    {c t : ℝ}

/-- Enlarge to intervals: a pair of numerators with corresponding
strict inclusions into an original pair, and corresponding epis. -/
def expand (R : Trail A A' F) : Trail A A' F where
  holds B B' l :=
    ∃ D D' m, R.holds D D' m ∧
    ∃ (N : A.Bundle) (N' : A'.Bundle) (n : F.Link N.fiber N'.fiber)
      (i : N ⟶ᵦ D) (i' : N' ⟶ᵦ D') (p : N ⟶ᵦ B) (p' : N' ⟶ᵦ B'),
      i.IsSatMono ∧ i'.IsSatMono ∧ n.relHom m i.fiber i'.fiber ∧
      Surjective p.obj ∧ Surjective p'.obj ∧ n.relHom l p.fiber p'.fiber

private theorem into_expand (h : R.UpToIso D D' m)
    {N : A.Bundle} {N' : A'.Bundle} {n : F.Link N.fiber N'.fiber}
    (i : N ⟶ᵦ D) (i' : N' ⟶ᵦ D') (p : N ⟶ᵦ B) (p' : N' ⟶ᵦ B')
    (hi : i.IsSatMono) (hi' : i'.IsSatMono) (ri : n.relHom m i.fiber i'.fiber)
    (hp : Surjective p.obj) (hp' : Surjective p'.obj) (rp : n.relHom l p.fiber p'.fiber) :
    R.expand.holds B B' l := by
  obtain ⟨_, _, _, hD, e, e', re⟩ := h
  exact ⟨_, _, _, hD, _, _, n, e.symm.hom ∘ᵦ i, e'.symm.hom ∘ᵦ i', p, p',
    e.symm.isSatMono.comp hi, e'.symm.isSatMono.comp hi', re.symm.hom.comp ri,
    hp, hp', rp⟩

theorem UpToIso.expand (h : R.UpToIso B B' l) : R.expand.holds B B' l :=
  into_expand h B.id B'.id B.id B'.id B.isSatMono_id B'.isSatMono_id l.rel_id
    surjective_id surjective_id l.rel_id

theorem holds_expand (h : R.holds B B' l) : R.expand.holds B B' l :=
  (upToIso h).expand

theorem Prod.expand (h : R.Prod) : R.expand.HasProd := by
  rintro _ _ _ ⟨_, _, _, hb, _, _, _, i, i', p, p', hi, hi', ri, hp, hp', rp⟩
    _ _ _ ⟨_, _, _, hd, _, _, _, j, j', q, q', hj, hj', rj, hq, hq', rq⟩
  exact into_expand (h hb hd) (i.prodMap j) (i'.prodMap j') (p.prodMap q) (p'.prodMap q')
    (hi.prodMap hj) (hi'.prodMap hj') (ri.prodMap rj)
    (hp.prodMap hq) (hp'.prodMap hq') (rp.prodMap rq)

theorem Tensor.expand [A.Tensor] [A'.Tensor] [F.Monoidal] (h : R.Tensor) :
    R.expand.HasTensor where
  unit := h.unit.expand
  tens := by
    rintro _ _ _ ⟨_, _, _, hb, _, _, _, i, i', p, p', hi, hi', ri, hp, hp', rp⟩
      _ _ _ ⟨_, _, _, hd, _, _, _, j, j', q, q', hj, hj', rj, hq, hq', rq⟩
    exact into_expand (h.tens hb hd) (i ⊗ₕᵦ j) (i' ⊗ₕᵦ j') (p ⊗ₕᵦ q) (p' ⊗ₕᵦ q')
      (hi.tens hj) (hi'.tens hj') (ri.tens rj)
      (Hom.tens_surjective hp hq) (Hom.tens_surjective hp' hq') (rp.tens rq)

theorem Test.relCut (h : Test c t B B' l) {U : B.Cut} {U' : B'.Cut}
    (hu : B.Good U) (r : l.relCut U U') :
    B'.Good U' ∧ B'.price U' = c * B.price U + t * len U :=
  (show l.cut U = U' from r) ▸ h U hu

section
variable [F.Exact]

namespace Test

omit [F.Exact] in
theorem mass (h : Test c t B B' l) :
    B'.mass = c * B.mass + t * B.rank := by
  simpa [Bundle.rank] using (h.relCut B.good_top l.rel_top).2

theorem mono (h : Test c t D D' m)
    (i : B ⟶ᵦ D) (i' : B' ⟶ᵦ D')
    (hi : i.IsSatMono) (hi' : i'.IsSatMono) (ri : l.relHom m i.fiber i'.fiber) :
    Test c t B B' l := by
  intro U hu
  obtain ⟨g, e⟩ := h.relCut (hu.map i) (ri.map (l.rel_cut U))
  rw [i.price_map hi.isStrict hi.injective, i'.price_map hi'.isStrict hi'.injective,
    Hom.len_map_of_injective hi.injective_fiber] at e
  exact ⟨(i'.good_map_iff hi'.injective_fiber).mp g, e⟩

theorem epi (h : Test c t B B' l)
    (p : B ⟶ᵦ D) (p' : B' ⟶ᵦ D')
    (hp : Surjective p.obj) (hp' : Surjective p'.obj) (rp : l.relHom m p.fiber p'.fiber) :
    Test c t D D' m := by
  intro U hu
  obtain ⟨g, e⟩ := h.relCut (hu.comap p) (rp.comap (m.rel_cut U))
  have hu' := (p'.good_comap_iff (p'.surjective_fiber hp')).mp g
  have r := p.fiber.rank (p.fiber.comap U)
  rw [Hom.map_comap_of_surjective (p.surjective_fiber hp),
    inf_eq_right.mpr (p.fiber.ker_le_comap U), add_comm] at r
  rw [p.price_comap hp hu, p'.price_comap hp' hu', (h.relCut p.good_ker rp.ker).2, ← r,
    mul_add, mul_add, add_add_add_comm (c * _) (c * _)] at e
  exact ⟨hu', add_left_cancel e⟩

/-! Transport of arrows by the affine price law -/

omit [F.Exact] in
theorem integral (h : Test c t B B' l)
    (hs : Test c t (B ×ᵦ D) (B' ×ᵦ D') (l.prod m))
    {f : B.fiber ⟶ₒ D.fiber} {f' : B'.fiber ⟶ₒ D'.fiber}
    (rf : l.relHom m f f') (hf : B.Integral D f) :
    B'.Integral D' f' := by
  have g := hf.rational.good_graph
  have p := (B.integral_iff_graph D f).mp hf
  rw [g.deg_eq, WithBot.coe_eq_coe] at p
  have r : len f.graph = B.rank := by
    simpa [Hom.graphOn, Bundle.rank] using f.len_graphOn ⊤
  obtain ⟨g', e⟩ := hs.relCut g rf.graph
  rw [Bundle.integral_iff_graph, g'.deg_eq, e, h.mass, p, r]

theorem isStrict (h : Test c t B B' l) (k : Test c t D D' m)
    {f : B ⟶ᵦ D} {f' : B' ⟶ᵦ D'}
    (rf : l.relHom m f.fiber f'.fiber) (hf : f.IsStrict) :
    f'.IsStrict := by
  have r : B.rank = len f.fiber.ker + len f.fiber.range := by
    rw [add_comm]
    simpa [Bundle.rank] using (f.fiber.rank ⊤).symm
  rw [f'.isStrict_iff, h.mass, f.isStrict_iff.mp hf, r,
    (h.relCut f.good_ker rf.ker).2, (k.relCut f.good_range rf.range).2, mul_add, mul_add,
    add_add_add_comm]

end Test

theorem Affine.expand (h : R.Affine c t) : R.expand.Affine c t := by
  rintro _ _ _ ⟨_, _, _, hd, _, _, _, i, i', p, p', hi, hi', ri, hp, hp', rp⟩
  exact ((h hd).mono i i' hi hi' ri).epi p p' hp hp' rp

theorem Generates.total_expand (gen : R.Generates) (aff : R.Affine c t) : R.expand.Total := by
  intro B
  obtain ⟨D, D', m, hd, hb⟩ := gen B
  obtain ⟨X, Y, hx, hy, -, ⟨e⟩⟩ := hb.exists_iso
  have hx' := (aff hd X hx).1
  have hy' := (aff hd Y hy).1
  let k := m.interval (m.rel_cut X) (m.rel_cut Y)
  let N := D.sub Y hy
  let N' := D'.sub _ hy'
  let n := m.sub (m.rel_cut Y)
  refine ⟨D'.interval _ _ hx' hy', k.pre e.fiber, D, D', m, hd, N, N', n,
    D.incl Y hy, D'.incl _ hy', e.symm.hom ∘ᵦ D.cls X Y hx hy, D'.cls _ _ hx' hy',
    D.isSatMono_incl _ _, D'.isSatMono_incl _ _, m.rel_incl _,
    e.symm.obj.surjective.comp (D.cls_surjective _ _ _ _), D'.cls_surjective _ _ _ _, ?_⟩
  have re := (k.rel_pre e.fiber).symm
  rw [Iso.symm_refl] at re
  exact re.hom.comp (m.rel_cls _ _)

end

/-! ## The model on bundle images -/

structure Image (R : Trail A A' F) (B : A.Bundle) where
  bundle : A'.Bundle
  link : F.Link B.fiber bundle.fiber
  holds : R.holds B bundle link

structure Recipe (R : Trail A A' F) (c t : ℝ) : Prop where
  prod : R.HasProd
  aff : R.Affine c t

@[implicit_reducible] def Total.image (tot : R.Total) (B : A.Bundle) : R.Image B :=
  Classical.choice ((tot B).elim fun _ h => h.elim fun _ k => ⟨⟨_, _, k⟩⟩)

namespace HasTensor

variable [A.Tensor] [A'.Tensor] [F.Monoidal]

@[implicit_reducible] def imageUnit (h : R.HasTensor) : R.Image A.unit :=
  ⟨_, _, h.unit⟩

@[implicit_reducible] def imageTens (h : R.HasTensor) (i : R.Image B) (j : R.Image D) :
    R.Image (B ⊗ᵦ D) :=
  ⟨_, _, h.tens i.holds j.holds⟩

end HasTensor

namespace Recipe

variable (h : R.Recipe c t) {K : A.Bundle}
  (i : R.Image B) (j : R.Image D) (k : R.Image K)

include h

theorem test : Test c t B i.bundle i.link :=
  h.aff i.holds

theorem integral {f f'} (r : i.link.relHom j.link f f') (hf : B.Integral D f) :
    i.bundle.Integral j.bundle f' :=
  (h.test i).integral (h.aff (h.prod i.holds j.holds)) r hf

def map (f : B ⟶ᵦ D) : i.bundle ⟶ᵦ j.bundle :=
  (h.integral i j (i.link.rel_map j.link _) f.integral).lift

theorem rel_map (f : B ⟶ᵦ D) :
    i.link.relHom j.link f.fiber (h.map i j f).fiber := rfl

theorem map_id : h.map i i B.id = i.bundle.id :=
  Bundle.Hom.ext_fiber i.link.map_id

theorem map_add (f g : B ⟶ᵦ D) : h.map i j (f + g) = h.map i j f + h.map i j g :=
  Bundle.Hom.ext_fiber (i.link.map_add j.link _ _)

theorem map_comp (g : D ⟶ᵦ K) (f : B ⟶ᵦ D) :
    h.map i k (g ∘ᵦ f) = h.map j k g ∘ᵦ h.map i j f :=
  Bundle.Hom.ext_fiber (i.link.map_comp j.link k.link _ _)

def change (i' : R.Image B) : i.bundle ≅ᵦ i'.bundle :=
  i.bundle.ofIntegralIso _ (i.link.change i'.link)
    (h.integral i i' (i.link.rel_change _).hom (Bundle.Integral.id _))
    (h.integral i' i (i.link.rel_change _).symm.hom (by
      simpa using Bundle.Integral.id B))

theorem rel_change (i' : R.Image B) :
    i.link.relIso i'.link (.refl _) (h.change i i').fiber :=
  i.link.rel_change _

variable [F.Exact]

theorem isStrict {f : B ⟶ᵦ D} (hf : f.IsStrict) : (h.map i j f).IsStrict :=
  (h.test i).isStrict (h.test j) (h.rel_map i j f) hf

theorem surjective {f : B ⟶ᵦ D} (hf : Surjective f.obj) :
    Surjective (h.map i j f).obj := by
  rw [f.surjective_iff] at hf
  exact (h.map i j f).surjective_iff.mpr
    ⟨h.isStrict i j hf.1, (h.rel_map i j f).surjective hf.2⟩

theorem exact {f : B ⟶ᵦ D} {g : D ⟶ᵦ K} (hf : f.obj.Exact g.obj) :
    (h.map i j f).obj.Exact (h.map j k g).obj := by
  rw [f.exact_iff g] at hf
  exact ((h.map i j f).exact_iff _).mpr
    ⟨h.isStrict i j hf.1, (h.rel_map i j f).exact (h.rel_map j k g) hf.2⟩

end Recipe
end OAI.NumberTheory.BSD.AC.Trail
