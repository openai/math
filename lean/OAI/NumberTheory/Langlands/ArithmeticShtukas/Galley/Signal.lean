module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.CrowsNest
public import OAI.NumberTheory.Langlands.DG.Brand.BrandWhisk

/-!
# Signal detection out of a dock

When landing in probes, a useful variation on `CrowsNest`: two
isomorphism words are equal if they read the same signal at each cell
and at high ticks. Only the common source has to be costed and lit.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine
open DG.Brand

section

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
    {x : Brine K S U} {z : Bow x} {F : Face} {L : Layout S} {A : Dock z F L}

omit [Serre.Available] in
theorem vertex_hom {D : DGCat.{0}} {K : Shape}
    {x y : Diag K D} (i : K.Obj) (e : x ≅ y) :
    (vertexIso i e).hom = atV e.hom i := rfl

section

variable {σ : Type} [Fintype σ] {d : σ → ℕ} {M : Metal}

def Positive (X : (M.probe d).Obj) :=
  ∀ᶠ t in atTop, M.ok (X.ob (corner d t))

omit [Serre.Available] in
theorem Positive.automorphism [PrismLaw] {X : (M.probe d).Obj} (h : Positive X)
    (g : M.Good) (e : X ≅ X)
    (t : ∀ᶠ r in atTop, vertex (corner d r) (sig e) = 1) :
    e.hom = 𝟙 _ := by
  refine (PrismLaw.clean d g).faithful h h _ _ (t.mono fun r k => ?_)
  have eq : vertexIso (corner d r) e = Iso.refl _ := by
    apply injective
    rw [sig_vertex, k, sig_refl]
  change atV e.hom (corner d r) = atV (𝟙 X) (corner d r)
  rw [← vertex_hom, eq, atV_id]
  rfl

variable [Db.Law] [InkLaw] [U.CI] [S.Pulls] [PricingAPI] [SealLaw] [PrismLaw]

theorem Dock.Open.signal (o : A.Open)
    {f f' : Enh A.D (M.probe d)} (m : M.Good)
    {p r} (c : ∀ ⦃z⦄, z ∈ (Lab.orthant F).tube → A.mode.Complete (p z))
    (h : A.Runs p r (DMap.mk f))
    (l : ∀ v X, Positive (f.ob (A.cell v X)))
    {u w} (a : Fits u f f') (b : Fits w f f')
    (t : ∀ v X, ∀ᶠ i in atTop,
      vertex (corner d i) (vertex (A.cell v X) u) =
        vertex (corner d i) (vertex (A.cell v X) w)) :
    u = w := by
  obtain ⟨e, k⟩ := a.trans b.symm
  have eq : e = Iso.refl f := by
    refine Iso.ext (o.ext c h h (fun v X => ?_))
    rw [← vertex_hom, Iso.refl_hom, atV_id]
    refine (l v X).automorphism m _ ((t v X).mono fun i g => ?_)
    rw [sig_vertex, k, map_mul, map_inv, map_mul, map_inv, g, mul_inv_cancel]
  rw [eq, sig_refl] at k
  exact mul_inv_eq_one.mp k.symm

end

end

section
variable {K : Shape} {D E R : DGCat.{0}}

/-- Corner reading on transformation words. -/
def pulse (t : K.Obj) (Y : D.Obj) :
    Brand (Enh D (K ⤇ E)) →* Brand E.Obj :=
  (vertex t).comp (vertex Y)

/-- Reading object isomorphisms. -/
def listen (t : K.Obj) (j : Enh D (K ⤇ E)) :
    Brand D.Obj →* Brand E.Obj :=
  (vertex t).comp (push j)

variable (t : K.Obj)

theorem pulse_pre (Y : D.Obj) (g : Enh D R) (u : Brand (Enh R (K ⤇ E))) :
    pulse t Y (pre g u) = pulse t (g.ob Y) u := by
  simp only [pulse, MonoidHom.comp_apply, vertex_pre]

theorem pulse_after (Y : D.Obj) (h : Enh E R) (u : Brand (Enh D (K ⤇ E))) :
    pulse t Y (post (h.post K) u) = push h (pulse t Y u) := by
  simp only [pulse, MonoidHom.comp_apply, vertex_post, push_post]

theorem pulse_post (Y : D.Obj) (g : Enh R (K ⤇ E)) (u : Brand (Enh D R)) :
    pulse t Y (post g u) = listen t g (vertex Y u) := by
  simp only [pulse, listen, MonoidHom.comp_apply, vertex_post]

theorem pulse_cross {u} {f g : Enh D (K ⤇ E)} (h : Fits u f g)
    {v} {X Y : D.Obj} (k : Fits v X Y) :
    listen t f v * pulse t Y u = pulse t X u * listen t g v := by
  rw [pulse, listen, pulse, listen]
  simp only [MonoidHom.comp_apply]
  rw [← map_mul, Brand.naturality h k, map_mul]

theorem listen_comp (f : Enh D E) (g : Enh E (K ⤇ R)) (u : Brand D.Obj) :
    listen t (g.comp f) u = listen t g (push f u) := by
  simp only [listen, MonoidHom.comp_apply, push_comp]

theorem listen_after (f : Enh D (K ⤇ E)) (g : Enh E R) (u : Brand D.Obj) :
    listen t ((g.post K).comp f) u = push g (listen t f u) := by
  simp only [listen, MonoidHom.comp_apply, push_comp, push_post, vertex_post]
end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open _root_.CategoryTheory DG DG.Brand

variable {C : Type} [SmallCategory C] {X Y Z : C}

/-- A word spells the indicated arrow. -/
def Spells (u : Brand C) (f : X ⟶ Y) : Prop :=
  ∃ i : X ≅ Y, sig i = u ∧ i.hom = f

/-- Signature of an isomorphism (irrelevant if noninvertible). -/
def trail (f : X ⟶ Y) : Brand C :=
  Classical.epsilon (Spells · f)

namespace Spells

theorem sig (i : X ≅ Y) : Spells (sig i) i.hom := ⟨i, rfl, rfl⟩

variable {u v : Brand C} {f : X ⟶ Y}

theorem trail (h : IsIso f) : Spells (trail f) f :=
  Classical.epsilon_spec (p := (Spells · f)) ⟨_, sig (asIso f)⟩

theorem fits (h : Spells u f) : Fits u X Y := ⟨_, h.choose_spec.1⟩

theorem mul (h : Spells u f) {g : Y ⟶ Z} (k : Spells v g) :
    Spells (u*v) (f ≫ g) := by
  obtain ⟨i, rfl, rfl⟩ := h
  obtain ⟨j, rfl, rfl⟩ := k
  exact ⟨_, sig_trans i j, rfl⟩

theorem eq (h : Spells u f) {g : X ⟶ Y} (k : Spells v g) (e : f = g) : u = v := by
  obtain ⟨i, rfl, rfl⟩ := h
  obtain ⟨j, rfl, rfl⟩ := k
  rw [Iso.ext e]

theorem of_fit (h : Fits u X Y) : Spells u h.iso.hom := ⟨_, h.sig_iso, rfl⟩

variable {K : Shape} {D E : DGCat.{0}}

theorem vertex {u} {x y : Diag K D} {f : x ⟶ y} (h : Spells u f) (t : K.Obj) :
    Spells (vertex t u) (atV f t) := by
  obtain ⟨i, rfl, rfl⟩ := h
  exact ⟨_, sig_vertex t i, rfl⟩

theorem push {u} {x y : D.Obj} {f : x ⟶ y} (h : Spells u f) (G : Enh D E) :
    Spells (push G u) (G.h.map f) := by
  obtain ⟨i, rfl, rfl⟩ := h
  exact ⟨_, sig_map G.h i, rfl⟩

theorem listen {u} {x y : D.Obj} {f : x ⟶ y} (h : Spells u f)
    (t : K.Obj) (G : Enh D (K ⤇ E)) :
    Spells (listen t G u) (atV (G.h.map f) t) := by
  rw [Galley.listen, MonoidHom.comp_apply]
  exact (h.push G).vertex t

theorem pulse {u} {x y : Enh D (K ⤇ E)} {f : x ⟶ y} (h : Spells u f)
    (t : K.Obj) (i : D.Obj) :
    Spells (pulse t i u) (atV (atV f i) t) := by
  rw [Galley.pulse, MonoidHom.comp_apply]
  exact (h.vertex i).vertex t

end Spells
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
