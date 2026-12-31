module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AffineKill
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Descent

/-! # Comparison over affine limits, via fibers -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff

open CategoryTheory NumberTheory.Langlands.AG Function

variable {S : Site}

namespace FiberArrow

variable {X Y Z V W P : Spc}
  {A A' : Coeff X} {B B' : Coeff Y} {C C' : Coeff Z}
  {f : A.Hom A'} {g : B.Hom B'} {k : C.Hom C'}
  {p : Y ⟶ X} {t : (A.pull p).Hom B} {t' : (A'.pull p).Hom B'}
  (h : g.comp t = t'.comp (f.pull p))

def link (h : g.comp t = t'.comp (f.pull p)) :
    (f.fiber.pull p).Hom g.fiber := (f.pull p).mapFiber g t t' h

abbrev step (h : g.comp t = t'.comp (f.pull p)) : f.fiber.Step g.fiber :=
  ⟨_, link h⟩

lemma refl {p : X ⟶ X} {t : (A.pull p).Hom A} {t' : (A'.pull p).Hom A'}
    (h : f.comp t = t'.comp (f.pull p))
    (e : Step.mk _ t = Step.unit A) (e' : Step.mk _ t' = Step.unit A') :
    step h = Step.unit f.fiber := by
  have : p = 𝟙 _ := congrArg Step.f e
  subst p
  obtain rfl : t = A.id := Step.inj e
  obtain rfl : t' = A'.id := Step.inj e'
  apply congrArg (Step.mk _)
  ext U u n x
  cases n <;> rfl

lemma comp {q : Z ⟶ Y} {r : Z ⟶ X}
    {s : (B.pull q).Hom C} {s' : (B'.pull q).Hom C'}
    {u : (A.pull r).Hom C} {u' : (A'.pull r).Hom C'}
    (h' : k.comp s = s'.comp (g.pull q)) (h'' : k.comp u = u'.comp (f.pull r))
    (e : (Step.mk (A := A) _ t).next ⟨_, s⟩ = ⟨_, u⟩)
    (e' : (Step.mk (A := A') _ t').next ⟨_, s'⟩ = ⟨_, u'⟩) :
    (step h).next (step h') = step h'' := by
  have : q ≫ p = r := congrArg Step.f e
  subst r
  have hu : u = s.comp (t.pull q) := Step.inj e.symm
  have hu' : u' = s'.comp (t'.pull q) := Step.inj e'.symm
  subst u u'
  apply congrArg (Step.mk _)
  ext U u n x
  cases n <;> rfl

variable {v : V ⟶ X} {w : W ⟶ Y} (b : W ⟶ V) (e : b ≫ v = w ≫ p)

lemma out (n x) :
    (g.app w).outFiber.H n (((step h).cross b e).H n x) =
      ((Step.mk (A := A) _ t).cross b e).H n ((f.app v).outFiber.H n x) := by
  apply Cx.comm_H
  intro i y
  unfold Step.cross
  rw [Hom.fiber_res]
  rfl

lemma loop (n x) :
    ((step h).cross b e).H (n+1) ((f.app v).loop n x) =
      (g.app w).loop n (((Step.mk (A := A') _ t').cross b e).H n x) := by
  simp only [Step.cross, Cx.Hom.comp_H, AddMonoidHom.comp_apply, Hom.fiber_res]
  rw [Cx.Hom.map_loop]
  exact (f.app (w ≫ p)).map_loop _ (t.app w) (t'.app w)
    (fun i x => congrArg (fun j => (j.app w).f i x) h) n _

variable (S) {u : P ⟶ X} {r : P ⟶ Y} (e : r ≫ p = u)

open Space

lemma germ_out (n x) :
    (g.outFiber.H n).stalk S r ((step h).germMap S e n x) =
      (Step.mk (A := A) _ t).germMap S e n ((f.outFiber.H n).stalk S u x) := by
  obtain ⟨M, x, rfl⟩ := (f.fiber.H n).exists_germ x
  let N := M.pull p r e
  let b : N.U ⟶ M.U := pb.snd ..
  have d : b ≫ M.u = N.u ≫ p := (pb.condition ..).symm
  rw [Step.germMap_germ _ _ _ M N b d rfl, Psh.Hom.stalk_germ,
    Psh.Hom.stalk_germ, Step.germMap_germ _ _ _ M N b d rfl]
  exact congrArg _ (out h b d n x)

lemma germ_loop (n x) :
    (step h).germMap S e (n+1) ((f.loop n).stalk S u x) =
      (g.loop n).stalk S r ((Step.mk (A := A') _ t').germMap S e n x) := by
  obtain ⟨M, x, rfl⟩ := (A'.H n).exists_germ x
  let N := M.pull p r e
  let b : N.U ⟶ M.U := pb.snd ..
  have d : b ≫ M.u = N.u ≫ p := (pb.condition ..).symm
  rw [Psh.Hom.stalk_germ, Step.germMap_germ _ _ _ M N b d rfl,
    Step.germMap_germ _ _ _ M N b d rfl, Psh.Hom.stalk_germ]
  exact congrArg _ (loop h b d n x)

end FiberArrow

namespace Stage.Hom

variable {ι : Type} [Preorder ι] {s : InvSystem ℤ ι}
  {d d' : Stage s} {L : Spc} {π : ∀ i, L ⟶ s.obj i} {D : Coeff L}
  (h : s.IsLimit π) (p : S.Pt L) {i j : ι} (t : d.Hom d')

@[instance_reducible]
def fiber : Stage s where
  A i := (t.f i).fiber
  τ a := FiberArrow.link (t.sq a)
  refl i := FiberArrow.refl _ (d.refl i) (d'.refl i)
  comp a b := FiberArrow.comp _ _ _ (d.comp a b) (d'.comp a b)

def gem (π : ∀ i, L ⟶ s.obj i) (p : S.Pt L) (n : ℕ) (i : ι) :
    d.germs π p n i →+ d'.germs π p n i :=
  ((t.f i).H n).stalk S _

lemma gem_jump (a : i ≤ j) (n x) :
    t.gem π p n j (d.jump h p n a x) = d'.jump h p n a (t.gem π p n i x) := by
  unfold gem jump
  rw [← Step.ofHom_germMap, ← Step.ofHom_germMap, Step.germMap_germMap,
    Step.germMap_germMap, Step.germMap_congr _ (t.sq_step a)]

variable {c : d.CoCone π D} {c' : d'.CoCone π D}
  (w : ∀ i, (Step.ofHom (t.f i)).next (c'.endStep i) = c.endStep i)
include w

lemma endJump_gem (n i x) :
    c'.endJump p n i (t.gem π p n i x) = c.endJump p n i x := by
  unfold gem CoCone.endJump
  rw [← Step.ofHom_germMap, Step.germMap_germMap, Step.germMap_congr _ (w i)]

variable [IsDirectedOrder ι]

lemma loop_lift (n : ℕ) (hr : c.reaches p n) (hd : c'.detects h p n)
    (z : d'.germs π p n i) :
    ∃ j, ∃ a : i ≤ j, d'.jump h p n a z ∈ Set.range (t.gem π p n j) := by
  obtain ⟨j, y, hy⟩ := hr (c'.endJump p n i z)
  obtain ⟨k, a, b⟩ := exists_ge_ge i j
  obtain ⟨l, e, hl⟩ := hd k (d'.jump h p n b (t.gem π p n j y) - d'.jump h p n a z) (by
    rw [map_sub, c'.endJump_jump, c'.endJump_jump, t.endJump_gem p w, hy, sub_self])
  rw [map_sub, jump_jump, jump_jump, sub_eq_zero, ← t.gem_jump] at hl
  exact ⟨_, _, _, hl⟩

lemma kills
    (hd : ∀ n, c.detects h p n) (hr : ∀ n, c.reaches p n) (hd' : ∀ n, c'.detects h p n)
    (n : ℕ) (i : ι) (x : t.fiber.germs π p n i) :
    ∃ j, ∃ a : i ≤ j, t.fiber.jump h p n a x = 0 := by
  let y := ((t.f i).outFiber.H n).stalk S (p.x ≫ π i) x
  have hy : t.gem π p n i y = 0 :=
    (Psh.stalk_exact S ((t.f i).outFiber.H n) ((t.f i).H n) (p.x ≫ π i)
      (fun M => ((t.f i).app M.u).exact_out n)).apply_apply_eq_zero x
  obtain ⟨j, a, hj⟩ := hd n i y (by rw [← t.endJump_gem p w, hy, map_zero])
  have hx : ((t.f j).outFiber.H n).stalk S (p.x ≫ π j) (t.fiber.jump h p n a x) = 0 :=
    (FiberArrow.germ_out S (t.sq a) (congrArg (p.x ≫ ·) (h.comm a)) n x).trans hj
  cases n with
  | zero =>
    exact ⟨j, a, ((t.f j).outFiber.H 0).stalk_injective S (p.x ≫ π j)
      (fun M => ((t.f j).app M.u).out_injective) (hx.trans (map_zero _).symm)⟩
  | succ m =>
    obtain ⟨z, hz⟩ := (Psh.stalk_exact S ((t.f j).loop m) ((t.f j).outFiber.H (m+1)) (p.x ≫ π j)
      (fun M => ((t.f j).app M.u).exact_fiber m) _).mp hx
    obtain ⟨k, b, hk⟩ := t.loop_lift h p w m (hr m) (hd' m) z
    refine ⟨k, a.trans b, ?_⟩
    rw [← jump_jump _ _ _ _ a b, ← hz]
    exact (FiberArrow.germ_loop S (t.sq b) (congrArg (p.x ≫ ·) (h.comm b)) m z).trans
      ((Psh.stalk_exact S ((t.f k).H m) ((t.f k).loop m) (p.x ≫ π k)
        (fun M => ((t.f k).app M.u).exact_loop m) _).mpr hk)

public theorem compare [S.Spatial] [AffineLimitLaw] [Nonempty ι]
    (ha : s.IsAffineLimit π)
    (desc : ∀ i, (d.A i).Descent S)
    (desc' : ∀ i, (d'.A i).Descent S)
    (hd : ∀ (q : S.Pt L) n, c.detects ha.toIsLimit q n)
    (hr : ∀ (q : S.Pt L) n, c.reaches q n)
    (hd' : ∀ (q : S.Pt L) n, c'.detects ha.toIsLimit q n)
    (iso : ∀ i, (c'.endStep i).run.QI) (n : ℕ) :
    c.global n := by
  have hk := t.fiber.kill ha (fun q => t.kills _ q w (hd q) (hr q) (hd' q))
    (fun i => descent_fiber _ (desc i) (desc' i))
  have endRun (i) :
      (c.endStep i).run = (c'.endStep i).run.comp (t.f i).atX := by
    rw [← Step.ofHom_run, Step.run_next, w]
  constructor
  · constructor
    · intro i x
      rw [show d.step (le_refl i) = _ from d.refl i, Step.unit_run, Cx.Hom.id_H]
      rfl
    · intro i j k a b x
      have eq : (d.step (leOfHom a)).next (d.step (leOfHom b)) =
          d.step (leOfHom (a ≫ b)) := d.comp _ _
      rw [← eq, ← Step.run_next, Cx.Hom.comp_H]
      rfl
  · intro i j a x
    have eq : (d.step (leOfHom a)).next (c.endStep j) = c.endStep i := c.comm _
    rw [← eq, ← Step.run_next, Cx.Hom.comp_H]
    rfl
  · intro z
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨y, rfl⟩ := (iso i n).2 z
    obtain ⟨j, a, hj⟩ := hk (n+1) i ((t.f i).atX.loop n y)
    obtain ⟨x, hx⟩ := ((t.f j).atX.exact_loop n ((d'.step a).run.H n y)).mp
      ((FiberArrow.loop (t.sq a) (v := 𝟙 _) (w := 𝟙 _) (s.map a) rfl n y).symm.trans hj)
    refine ⟨j, x, ?_⟩
    have eq : (d'.step a).next (c'.endStep j) = c'.endStep i := c'.comm a
    rw [endRun, Cx.Hom.comp_H, AddMonoidHom.comp_apply, hx, ← eq, ← Step.run_next,
      Cx.Hom.comp_H, AddMonoidHom.comp_apply]
  · intro i x hx
    rw [endRun, Cx.Hom.comp_H, AddMonoidHom.comp_apply] at hx
    obtain ⟨y, rfl⟩ := ((t.f i).atX.exact_out n x).mp ((iso i n).1 (by rw [hx, map_zero]))
    obtain ⟨j, a, hj⟩ := hk n i y
    exact ⟨j, homOfLE a, (FiberArrow.out (t.sq a) (v := 𝟙 _) (w := 𝟙 _) (s.map a) rfl n y).symm.trans
      ((congrArg ((t.f j).atX.outFiber.H n) hj).trans (map_zero _))⟩

end Stage.Hom
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff
