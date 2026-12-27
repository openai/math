module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Pre
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Glue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.RawOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Sky

/-!
# Descent of sections and injective rectification

In a fixed degree, families of stalk elements form sections of a
product of skyscrapers. For an injective complex the map to that
product splits additively. `Inj.rectifier` uses the splitting to
retract these families to sections, naturally in the étale probe.
-/

/-!
## Restriction and descent of sections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Moon

namespace Box
open CategoryTheory Land Plate

variable {X Y Z W : Land} (A : Box X) {f : Y ⟶ X} {g : Z ⟶ X} {r : W ⟶ X}

lemma restrict_res (a : Z ⟶ Y) (ha : a ≫ f = g) (s) :
    A.restrict a ha (A.res f s) = A.res g s := by cases ha; rfl

/-- Loose families (not assumed gluing). -/
abbrev Loose (f : Y ⟶ X) := ∀ y, A.stalk (f y)

/-- Restriction of loose families. -/
def slide (a : Z ⟶ Y) (ha : a ≫ f = g) :
    A.Loose f →+ A.Loose g :=
  ha ▸ (⟨⟨fun t z => t (a z), rfl⟩, fun _ _ => rfl⟩ : A.Loose f →+ A.Loose (a ≫ f))

lemma slide_apply (a : Z ⟶ Y) (s : A.Loose f) (z : Z.Pt) :
    A.slide a rfl s z = s (a z) := rfl

lemma slide_sec (a : Z ⟶ Y) (ha : a ≫ f = g) (s : (pull f A).sec) :
    A.slide a ha s = A.restrict a ha s := by cases ha; rfl

lemma slide_slide (a : Z ⟶ Y) (ha : a ≫ f = g) (b : W ⟶ Z) (hb : b ≫ g = r) (s) :
    A.slide b hb (A.slide a ha s) = A.slide (b ≫ a) (by rw [Category.assoc, ha, hb]) s := by
  cases ha; cases hb; rfl

lemma lifts_point (hs : Function.Surjective f) (x : X.Pt) :
    ∃ b, b ≫ f = x.asArrow := by
  obtain ⟨y,rfl⟩ := hs x; exact ⟨y.asArrow,rfl⟩

lemma slide_base (a : Z ⟶ Y) (ha : a ≫ f = g) (s : ∀ x, A.stalk x) :
    A.slide a ha (fun y => s (f y)) = fun z => s (g z) := by cases ha; rfl

lemma gl_descent (he : Et f) (hs : Function.Surjective f)
    (t : ∀ x, A.stalk x) (h : A.Gl f (fun y => t (f y))) :
    A.Gl (𝟙 X) t := by
  refine A.descent _ ⟨fun _ g R k z => ?_⟩
  obtain ⟨y, hy⟩ := hs (g z)
  obtain ⟨_, p, q, w, hq, hw, -, rfl⟩ := he.common g hy
  apply k q hq
  change A.Gl (q ≫ g) (fun u => t ((q ≫ g) u))
  rw [← hw]; exact h.res p

theorem injective_res_of_surjective (hs : Function.Surjective f) :
    Function.Injective (A.res f) := by
  intro t u e
  ext x
  obtain ⟨y,rfl⟩ := hs x
  exact DFunLike.congr_fun e y

theorem sec_descent (he : Et f) (hs : Function.Surjective f)
    (s : (pull f A).sec)
    (h : ∀ {Z} (g : Z ⟶ X) (a b : Z ⟶ Y) (ha : a ≫ f = g) (hb : b ≫ f = g),
      A.restrict a ha s = A.restrict b hb s) :
    ∃ t, A.res f t = s := by
  choose b hb using lifts_point hs
  let t : ∀ x, A.stalk x := fun x => A.restrict _ (hb x) s (center x.color)
  have k (y : Y.Pt) : t (f y) = s y :=
    DFunLike.congr_fun (h _ _ y.asArrow (hb (f y)) rfl) (center y.color)
  exact ⟨⟨t,A.gl_descent he hs _ (s.glPull.congr fun y => (k y).symm)⟩, sec.ext k⟩

/-- Natural rectification of loose families in degree i. -/
structure Rectifier (i : ℤ) where
  run {Y : Land} (f : Y ⟶ X) (h : Et f) : A.Loose f →+ (pull f A).sec
  deg {Y : Land} (f : Y ⟶ X) (h : Et f) (s) : (pull f A).sec.Deg i (run f h s)
  apply_sec {Y : Land} (f : Y ⟶ X) (h : Et f) (s : (pull f A).sec) :
    run f h s = (pull f A).sec.part i s
  restrict {Y : Land} (f : Y ⟶ X) (h : Et f) (s) {Z : Land} (a : Z ⟶ Y) (ha : Et (a ≫ f)) :
    (pull f A).res a (run f h s) = run (a ≫ f) ha (fun z => s (a z))

lemma Rectifier.restrict_run {A : Box X} {i} (r : A.Rectifier i) (hf : Et f) (s)
    (hg : Et g) (a : Z ⟶ Y) (ha : a ≫ f = g) :
    A.restrict a ha (r.run f hf s) = r.run g hg (A.slide a ha s) := by
  cases ha; exact r.restrict f hf s a hg

end Box
end BSD.Moon

/-!
## Low-degree cycles and primitives in resolutions
-/

namespace BSD.Moon

namespace Box
open CategoryTheory Land Plate

variable {X Y : Land} {A B : Box X} {i j : ℤ}

/-- If all the germs of a section are in the image of a monic,
lift to an actual section. -/
theorem exists_sec_of_monic {u : A.raw B} (m : u.Monic) (s : B.sec)
    (h : ∀ x, ∃ a, u x a = s x) :
    ∃ t : A.sec, ∀ x, u x (t x) = s x := by
  obtain ⟨t,e⟩ := (m.sec_mem_range s).mpr h
  exact ⟨t,DFunLike.congr_fun e⟩

namespace RawSingle

theorem deg_embed (h : A.RawSingle i) (x a) :
    (A.resolve.stalk x).Deg i (A.embed x a) :=
  (A.closed_embed.hom x).deg₀ (h x a)

theorem cycle_embed (h : A.RawSingle i) (x a) :
    (A.resolve.stalk x).Cycle (A.embed x a) :=
  (A.closed_embed.hom x).cycle ((h x).d a)

theorem exists_embed (h : A.RawSingle i) {x} {b : A.resolve.stalk x}
    (d : (A.resolve.stalk x).Deg i b) (c : (A.resolve.stalk x).Cycle b) :
    ∃ a, A.embed x a = b := by
  obtain ⟨a, -, e⟩ := ((DG.Hom.H_surjective_iff _).mp (A.qi_embed.bij x).surjective _ c)
  refine ⟨a, Eq.symm (sub_eq_zero.mp ?_)⟩
  obtain ⟨t, dt, et⟩ := e.lift_deg (d.sub (h.deg_embed _ _))
  change _ = b - A.embed x a at et
  rw [← et, h.ge.resolve x (by omega) dt, map_zero]

/-- The original sheaf identifies with bottom-degree cycles in the resolution,
over arbitrary test objects. -/
theorem exists_embed_sec (h : A.RawSingle i) (f : Y ⟶ X)
    {s : (pull f A.resolve).sec}
    (d : (pull f A.resolve).sec.Deg i s)
    (c : (pull f A.resolve).sec.Cycle s) :
    ∃ t : (pull f A).sec, ∀ y, A.embed (f y) (t y) = s y :=
  exists_sec_of_monic (A.monic_embed.rp f) s fun y =>
    h.exists_embed (sec.deg_iff.mp d y) (sec.cycle_iff.mp c y)

theorem boundary (h : A.RawSingle i) {x} {b : A.resolve.stalk x} (ne : j ≠ i)
    (d : (A.resolve.stalk x).Deg j b)
    (c : (A.resolve.stalk x).Cycle b) :
    (A.resolve.stalk x).Boundary b := by
  obtain ⟨a, -, e⟩ := ((DG.Hom.H_surjective_iff _).mp (A.qi_embed.bij x).surjective _ c)
  simpa only [map_sub, RawMap.Closed.hom_apply, (h.deg_embed x a).eq_zero ne,
    d.eq, sub_zero] using e.part j

end RawSingle

/-- Lift an everywhere-boundary section to a primitive after an étale cover. -/
theorem patch_primitive {s : A.sec} (h : ∀ x, (A.stalk x).Boundary (s x)) :
    ∃ (Y : Land) (f : Y ⟶ X), Et f ∧ Function.Surjective f ∧
      (pull f A).sec.Boundary (A.res f s) := by
  suffices ∃ (Y : Land) (f : Y ⟶ X), Et f ∧ Function.Surjective f ∧
      ∃ t : (pull f A).sec, ∀ y, (A.stalk (f y)).d (t y) = s (f y) by
    obtain ⟨Y,f,e,g,t,w⟩ := this
    exact ⟨Y,f,e,g,t,sec.ext w⟩
  apply A.patch_section (fun x a => (A.stalk x).d a = s x)
  intro P k
  suffices ∀ x a, (A.stalk x).d a = s x → P x from fun x => (h x).elim (this x)
  refine A.realizeSec _ ?_
  intro Y f hf t y e
  refine t.glPull.d.sep_eq (s.gl.res f) (fun y => P (f y)) ?_ y e
  intro Z p hp ep
  exact k (p ≫ f) (hp.comp hf) ((pull f A).res p t) ep

theorem RawSingle.patch (h : A.RawSingle i) {s : A.resolve.sec}
    (ne : j ≠ i) (d : A.resolve.sec.Deg j s)
    (c : A.resolve.sec.Cycle s) :
    ∃ (Y : Land) (f : Y ⟶ X), Et f ∧ Function.Surjective f ∧
      (pull f A.resolve).sec.Boundary (A.resolve.res f s) :=
  patch_primitive (fun x => h.boundary ne (sec.deg_iff.mp d x) (sec.cycle_iff.mp c x))

end Box
end BSD.Moon

/-!
## Rectification for injectives
-/

namespace BSD.Moon

namespace Box

open Plate CategoryTheory
/-- Loose stalk families can be rectified to sections over étale probes. -/
theorem Inj.rectifier {X : Land} {I : Box X} (h : I.Inj) (i : ℤ) :
    Nonempty (I.Rectifier i) := by
  obtain ⟨u,e⟩ := h.extend I.closed_skyUnit.deg I.monic_skyUnit (rid I)
  let lift {Y} (f : Y ⟶ X) : I.Loose f →+ DG.prodAll (fun y => I.stalk (f y)) :=
    { toFun := fun t => ⟨_,DG.joint_part i t⟩
      map_zero' := DG.prodAll.ext fun y => map_zero ((I.stalk (f y)).part i)
      map_add' := fun _ _ => DG.prodAll.ext fun y => map_add ((I.stalk (f y)).part i) _ _ }
  refine ⟨⟨fun f hf =>
    ((pull f I).sec.part i).comp (AddMonoidHom.mk' (fun t =>
      rs (rp f u) (skyRead I.stalk I.bdd hf (lift f t))) (fun _ _ => by
        rw [map_add,map_add,map_add])),
    fun _ _ _ => DG.deg_part ..,?_,?_⟩⟩
  · intro Y f hf s
    let t := (pull f I).sec.part i s
    have z : skyRead I.stalk I.bdd hf (lift f s) = rs (rp f I.skyUnit) t := by
      apply skySample_injective _ _ hf
      rw [skySample_skyRead]
      exact DG.prodAll.ext (fun y => (skyEval_unit (f y) (t y)).symm)
    change (pull f I).sec.part i (rs _ (skyRead _ _ hf _)) = t
    rw [z]
    change DG.part _ i (rs (rp f (u.comp I.skyUnit)) t) = t
    rw [e]; exact (DG.deg_part ..).eq
  · intro Y f hf s Z a ha
    change (pull f I).res _ (DG.part _ _ (rs _ (skyRead _ _ _ _))) =
      DG.part _ _ (rs _ (skyRead _ _ _ _))
    rw [← DG.Hom.part_apply₀, ← rs_res,
      ← skyRead_natural _ _ hf a (Et.of_comp ha hf)]
    rfl

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
