module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Above.Integral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Projection
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap

/-!
# Models for the embedded abelian variety
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2 Filter



open CategoryTheory AlgebraicGeometry

namespace Surface

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

structure Model (X : Surface) (f : R →+* X.K) where
  G : GS R
  emb : G.space ⟶ PS R X.I
  closed : IsClosedImmersion emb.scheme.left
  e : G.bc f ≅ X.A.toGS
  comm : e.hom.space ≫ X.emb = emb.bc f
  ab : G.AbDim X.g

attribute [instance] Model.closed

lemma eventually_model {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (X : Surface) (D : RingNet I X.K) :
    ∀ᶠ i in atTop, Nonempty (X.Model (D.ι i)) := by
  have : IsClosedImmersion X.emb.scheme.left := X.closed
  refine (D.eventually_projective X.A.toGS X.emb).mono ?_
  rintro i ⟨G,e,emb,h,c,hc⟩
  exact ⟨⟨G,emb,c,e,hc,h⟩⟩

lemma exists_model (X : Surface) :
    ∃ (R : Type) (_ : CommRing R) (f : R →+* X.K),
      Algebra.FiniteType ℤ R ∧ Nonempty (X.Model f) := by
  obtain ⟨i,h⟩ := (X.eventually_model (RingNet.finStageNet ℤ X.K)).exists
  exact ⟨_,_,_,i.subalg.fg_iff_finiteType.mp i.fg,h⟩

namespace Model

variable {X : Surface} {f : R →+* X.K} (M : X.Model f)


@[instance_reducible]
def bc (i : R →+* S) {g : S →+* X.K} (h : g.comp i = f) : X.Model g where
  G := M.G.bc i
  emb := M.emb.bc i
  closed := Sch.prop_bc _ M.emb M.closed _
  e := by subst f; exact M.e
  comm := by subst f; exact M.comm
  ab := M.ab.bc _

instance : IsProper M.G.scheme.hom := M.ab.proper
instance : M.G.IsSmooth := M.ab.isSmooth

abbrev Q (f : R →+* X.K) := (algebraMap X.K Qbar).comp f

def generic : M.G.pt (Q f) ≃+ X.Pt :=
  .ofBijective (M.e.hom.app _) ((GS.isIso_iff_app _).mp (by infer_instance) _)

lemma generic_image (x : M.G.pt (Q f)) :
    X.image (M.generic x) = M.emb.app _ x :=
  congr($(M.comm).app (algebraMap X.K Qbar) x)

abbrev Coords {a : R →+* S} (x : M.G.pt a) (z : X.I → S) :=
  PS.Point.Coords (M.emb.app _ x) z

lemma map_coords {a : R →+* S} {b : R →+* T} {x : M.G.pt a} {z}
    (hx : M.Coords x z) (i : S →+* T) (hi : i.comp a = b) :
    M.Coords (M.G.map i hi x) (i ∘ z) := by
  change PS.Point.Coords (M.emb.app _ (M.G.space.map i hi x)) _
  rw [M.emb.naturality]
  exact hx.map i


lemma coords_unit [IsLocalRing S] {a : R →+* S} {x : M.G.pt a} {z} (hz : M.Coords x z) :
    ∃ i, IsUnit (z i) :=
  let ⟨i,h⟩ := PS.Point.exists_inChart (M.emb.app _ x)
  ⟨i, (hz.inChart_iff _).mp h⟩

lemma of_coords {a : R →+* S} {x y : M.G.pt a} {z}
    (hx : M.Coords x z) (hy : M.Coords y z) : x = y :=
  M.emb.app_injective_of_mono _ (hx.unique hy)

variable {q : Nat.Primes}

structure Pod (M : X.Model f) (u : Above q) where
  a : R →+* u.VR
  w : u.inc.comp a = Q f

lemma eventually_pod [Algebra.FiniteType ℤ R] :
    ∀ᶠ q in cofinite, ∀ u : Above q, Nonempty (M.Pod u) :=
  (Above.eventually_lands (Q f)).mono fun _ h u =>
    let ⟨a,w⟩ := h u
    ⟨⟨a,w⟩⟩

namespace Pod

variable {M} {u : Above q} (D : M.Pod u)

def equiv : M.G.pt D.a ≃+ X.Pt :=
  (AddEquiv.ofBijective _ (M.G.map_bijective_valuation D.w)).trans M.generic

lemma normal {x : M.G.pt D.a} {z} (hz : M.Coords x z) :
    X.Normal u (D.equiv x) (u.inc ∘ z) where
  coords := by
    change (X.image (M.generic (M.G.map _ D.w x))).Coords _
    rw [M.generic_image]
    exact M.map_coords hz _ D.w
  small _ := u.inc_abs _
  some :=
    let ⟨i,h⟩ := M.coords_unit hz
    ⟨i,(u.unit_VR _).mp h⟩


lemma exists_coords (x : X.Pt) {z} (hz : X.Normal u x z) :
    ∃ y w, D.equiv y = x ∧ M.Coords y w ∧ u.inc ∘ w = z := by
  obtain ⟨y,rfl⟩ := D.equiv.surjective x
  obtain ⟨_,p⟩ := PS.Point.exists_inChart (M.emb.app _ y)
  obtain ⟨a,ha,rfl⟩ := (D.normal p.coords).exists_smul hz
  obtain ⟨b,rfl⟩ : ∃ b : u.VR, u.inc b = a := ⟨⟨a,ha.le⟩,rfl⟩
  obtain ⟨b,rfl⟩ := (u.unit_VR b).mpr ha
  obtain ⟨e,he⟩ := p.coords
  refine ⟨y, (b : u.VR) • p.normed, rfl,
    ⟨e.trans (LinearEquiv.smulOfUnit b),fun i => congrArg (b • ·) (he i)⟩, ?_⟩
  exact funext fun _ => map_mul ..

abbrev reduce (p : u.VR →+* S) : M.G.pt D.a →+ M.G.pt (p.comp D.a) :=
  M.G.map p rfl


lemma close_iff {r : ℝ} (hr : r < 1)
    (p : u.VR →+* S)
    (hp : ∀ x y, p x = p y ↔ u.abs (u.inc x - u.inc y) ≤ r)
    {x y : M.G.pt D.a} :
    X.Close u r (D.equiv x) (D.equiv y) ↔ D.reduce p x = D.reduce p y := by
  constructor
  · intro c
    obtain ⟨z,i,hz,hi⟩ := X.exists_unit u (D.equiv x)
    obtain ⟨w,hw,hj⟩ := c.normalize hr hz hi
    obtain ⟨x',a,hx,ha,rfl⟩ := D.exists_coords _ hz
    obtain ⟨y',b,hy,hb,rfl⟩ := D.exists_coords _ hw
    obtain rfl := D.equiv.injective hx
    obtain rfl := D.equiv.injective hy
    have h : p ∘ a = p ∘ b :=
      funext fun _ => (hp ..).mpr (c.sub_le hz hw hi hj _)
    exact M.of_coords (M.map_coords ha p rfl) (h.symm ▸ M.map_coords hb p rfl)
  · intro e
    obtain ⟨_,h⟩ := PS.Point.exists_inChart (M.emb.app _ x)
    obtain ⟨_,g⟩ := PS.Point.exists_inChart (M.emb.app _ y)
    apply Close.mk (D.normal h.coords) (D.normal g.coords)
    have ha : M.Coords (D.reduce p x) (p ∘ h.normed) := M.map_coords h.coords _ _
    rw [e] at ha
    intro i j
    rw [Function.comp_apply,Function.comp_apply, Function.comp_apply,Function.comp_apply,
      ← map_mul, ← map_mul, ← hp,map_mul,map_mul]
    exact ha.cross (M.map_coords g.coords _ rfl) i j


end Pod
end Model
end Surface
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
