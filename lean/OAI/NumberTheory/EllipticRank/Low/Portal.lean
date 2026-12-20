module
public import OAI.NumberTheory.EllipticRank.Low.Tune
public import OAI.NumberTheory.RankCircuits.HX.PiMap

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

variable {G L : Scale} {kx : Sig G} {ky : Sig L} {C : HX G kx} {D : HX L ky}
variable {X Y Z : C.Obj} {x y z : D.Obj}
variable {t : Tune G L}

namespace Tune
variable (t)

abbrev film (X : C.Obj) : C.Obj := Πₕ _ : t.idx, X
def cell (U : X.Sub) : (t.film X).Sub := HX.Obj.Sub.pi fun _ => U
def shot (F : X ⟶ₕ Y) : t.film X ⟶ₕ t.film Y := Hom.block fun _ => F

end Tune

@[ext] structure Portal (t : Tune G L) (X : C.Obj) (x : D.Obj) where
  view : ((t.film X).El t.obs) ≃+ x.El ⊤
  mass (U : X.Sub) (u : x.Sub) :
    (∀ p, p ∈ₕ t.cell U ↔ view p ∈ₕ u) → t.Span U.dim u.dim

namespace Portal

def Matches (a : Portal t X x) (U : X.Sub) (u : x.Sub) : Prop :=
  ∀ p, p ∈ₕ t.cell U ↔ a.view p ∈ₕ u

def Maps (a : Portal t X x) (b : Portal t Y y) (F : X ⟶ₕ Y) (f : x ⟶ₕ y) : Prop :=
  ∀ p, b.view (t.shot F p) = f (a.view p)

variable {a : Portal t X x} {b : Portal t Y y} {c : Portal t Z z}
variable {F : X ⟶ₕ Y} {f : x ⟶ₕ y} {U U' : X.Sub} {u u' : x.Sub}
variable {V : Y.Sub} {v : y.Sub}

theorem Matches.dim (h : a.Matches U u) : t.Span U.dim u.dim :=
  a.mass U u h

theorem Matches.le (h : a.Matches U u) (h' : a.Matches U' u') (H : U ≤ U') :
    u ≤ u' := by
  have l : t.cell U ≤ t.cell U' := by
    rw [HX.Obj.Sub.le_iff]
    simp (disch := licit) only [Tune.cell, HX.Obj.Sub.mem_pi]
    exact fun _ hp i => H (hp i)
  rw [HX.Obj.Sub.le_iff]
  intro p; obtain ⟨p,rfl⟩ := a.view.surjective p
  rw [← h, ← h']; exact fun hp => l hp

theorem Matches.eq (h : a.Matches U u) (h' : a.Matches U' u') (H : U = U') :
    u = u' := le_antisymm (h.le h' H.le) (h'.le h H.ge)

theorem top (a : Portal t X x) : a.Matches ⊤ ⊤ := by
  intro p; simp (disch := licit) [Tune.cell]

theorem bot (a : Portal t X x) : a.Matches ⊥ ⊥ := by
  intro p; simp (disch := licit) [Tune.cell]

theorem Maps.eq {F' f'} (h : a.Maps b F f) (h' : a.Maps b F' f') (e : F = F') :
    f = f' := by
  ext p; obtain ⟨p,rfl⟩ := a.view.surjective p
  rw [← h, ← h', e]

end Portal

namespace Tune
variable (t)

@[simp] theorem eval_shot (F : X ⟶ₕ Y) {s p} {i : t.idx} :
    (t.shot F (p : (t.film X).El s)).eval i = F (p.eval i) :=
  Hom.eval_block ..

theorem shot_comp (F : X ⟶ₕ Y) (H : Y ⟶ₕ Z) :
    t.shot (H.comp F) = (t.shot H).comp (t.shot F) := by ext; simp

@[simp] theorem shot_id (X : C.Obj) : t.shot (Hom.id X) = Hom.id _ := by ext; simp
@[simp] theorem shot_zero : t.shot (0 : X ⟶ₕ Y) = 0 := by ext; simp

theorem shot_add (F H : X ⟶ₕ Y) :
    t.shot (F + H) = t.shot F + t.shot H := by ext; simp

theorem shot_image (F : X ⟶ₕ Y) (U : X.Sub) :
    (t.shot F).image (t.cell U) = t.cell (F.image U) :=
  Hom.image_block_pi

theorem shot_preimage (F : X ⟶ₕ Y) (V : Y.Sub) :
    (t.shot F).preimage (t.cell V) = t.cell (F.preimage V) :=
  Hom.preimage_block_pi

theorem shot_ker (F : X ⟶ₕ Y) :
    (t.shot F).ker = t.cell F.ker :=
  Hom.ker_block

theorem shot_range (F : X ⟶ₕ Y) :
    (t.shot F).range = t.cell F.range :=
  Hom.range_block

end Tune

namespace Portal

variable {a : Portal t X x} {b : Portal t Y y} {c : Portal t Z z}
variable {F : X ⟶ₕ Y} {f : x ⟶ₕ y} {U U' : X.Sub} {u u' : x.Sub}
variable {V : Y.Sub} {v : y.Sub}

theorem Maps.comp {H g} (k : b.Maps c H g) (h : a.Maps b F f) :
    a.Maps c (H.comp F) (g.comp f) := by
  intro p; rw [Tune.shot_comp, Hom.comp_apply, k, h]; simp

theorem id (a : Portal t X x) : a.Maps a (Hom.id _) (Hom.id _) := by intro; simp
theorem zero (a : Portal t X x) (b : Portal t Y y) : a.Maps b 0 0 := by intro; simp

theorem Maps.add {H g} (h : a.Maps b F f) (k : a.Maps b H g) :
    a.Maps b (F+H) (f+g) := by
  intro p; rw [Tune.shot_add, Hom.add_apply, map_add, h, k]; simp

theorem Maps.neg (h : a.Maps b F f) : a.Maps b (-F) (-f) := by
  have e : t.shot (-F) = -t.shot F := by ext; simp
  intro p; rw [e, Hom.neg_apply, map_neg, h]; simp

theorem Maps.sub {H g} (h : a.Maps b F f) (k : a.Maps b H g) :
    a.Maps b (F-H) (f-g) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]; exact h.add k.neg

theorem Maps.preimage (h : a.Maps b F f) (k : b.Matches V v) :
    a.Matches (F.preimage V) (f.preimage v) := by
  intro p; rw [← Tune.shot_preimage, Hom.mem_preimage, Hom.mem_preimage, k, h]

theorem Maps.image (h : a.Maps b F f) (k : a.Matches U u) :
    b.Matches (F.image U) (f.image u) := by
  intro p
  rw [← Tune.shot_image, Hom.mem_image, Hom.mem_image]
  rw [a.view.surjective.exists]
  simp only [k _, ← h _, b.view.injective.eq_iff]

theorem Maps.ker (h : a.Maps b F f) : a.Matches F.ker f.ker := h.preimage b.bot
theorem Maps.range (h : a.Maps b F f) : b.Matches F.range f.range := h.image a.top

theorem Matches.inf (h : a.Matches U u) (k : a.Matches U' u') :
    a.Matches (U ⊓ U') (u ⊓ u') := by
  have e : t.cell (U ⊓ U') = t.cell U ⊓ t.cell U' := by
    ext; simp (disch := licit) [Tune.cell, forall_and]
  intro p; rw [e, HX.Obj.Sub.mem_inf, HX.Obj.Sub.mem_inf, k, h]

theorem dim (a : Portal t X x) : t.Span X.dim x.dim := by simpa using a.top.dim

end Portal
