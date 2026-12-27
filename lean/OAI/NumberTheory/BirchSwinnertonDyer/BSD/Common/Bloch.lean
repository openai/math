module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualDual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BlochRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Affine

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory
open FrameGrid

variable {R : Type} [CommRing R] {G H : GS R} {ι : Type} [Finite ι]

namespace Biext
variable (P : Biext G H) (q : ι → H.pts R)

/-- The Bloch extension of G classified by q via P.
Concretely its points consist of a point on G with frames over each qᵢ. -/
@[instance_reducible]
def bloch : GS R where
  pt := P.BlochPt q
  map := P.blochMap q
  representable := P.blochRepresentable q

@[instance_reducible]
def blochProj : P.bloch q ⟶ G where
  app f := FrameGrid.BlochPt.proj (P.obj f) _
  naturality _ _ _ := rfl

@[simp] theorem blochProj_app {S : Type} [CommRing S] (f : R →+* S) (x) :
    (P.blochProj q).app f x = x.base := rfl

@[simp] theorem bloch_map_base {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T} (i : S →+* T) (h : i.comp f = g) (x) :
    ((P.bloch q).map i h x).base = G.map i h x.base := rfl

@[simp] theorem bloch_map_frame {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T} (i : S →+* T) (h : i.comp f = g) (x j) :
    ((P.bloch q).map i h x).frame j = P.map i h (x.frame j) := rfl

@[instance_reducible]
def blochIncl : (GS.pi (fun _ : ι => GS.Gm R)) ⟶ P.bloch q where
  app f := FrameGrid.BlochPt.torus (P.obj f) _
  naturality {S T} _ _ {f g} i h t := by
    refine BlochPt.ext ?_ (funext fun j => ?_)
    · exact (map_zero (G.map i h)).symm
    · have e := congr(($(map_zero ((P.bloch q).map i h))).frame j)
      rw [bloch_map_frame] at e
      let u : Sˣ := (t j).toMul
      change (Units.map i.toMonoidHom u) • (0 : (P.bloch q).pt g).frame j =
        P.map i h (u • (0 : (P.bloch q).pt f).frame j)
      rw [P.map_smul, e]

variable {S : Type} [CommRing S]

@[simp] theorem blochIncl_base (f : R →+* S) (t) : ((P.blochIncl q).app f t).base = 0 := rfl

@[simp] theorem blochIncl_frame (f : R →+* S) (t j) :
    ((P.blochIncl q).app f t).frame j =
      (Additive.toMul (t j) : Sˣ) • (P.obj f).h.zero (H.map f rfl (q j)) := rfl

-- Copies of pointwise simp lemmas, for matching on (P.bloch q).pt f.
variable {f : R →+* S}

@[simp] theorem bloch_base_zero : (0 : (P.bloch q).pt f).base = 0 := rfl
@[simp] theorem bloch_frame_zero (i) :
    (0 : (P.bloch q).pt f).frame i = (P.obj f).h.zero (H.map f rfl (q i)) := rfl

@[simp] theorem bloch_base_add (x y : (P.bloch q).pt f) :
    (x+y).base = x.base + y.base := rfl
@[simp] theorem bloch_frame_add (x y : (P.bloch q).pt f) (i) :
    (x+y).frame i = (P.obj f).h.add (x.frame i) (y.frame i) := rfl

@[simp] theorem bloch_base_neg (x : (P.bloch q).pt f) : (-x).base = -x.base := rfl
@[simp] theorem bloch_frame_neg (x : (P.bloch q).pt f) (i) :
    (-x).frame i = (P.obj f).h.neg (x.frame i) := rfl

@[simp] theorem bloch_base_zsmul (n : ℤ) (x : (P.bloch q).pt f) :
    (n • x).base = n • x.base := BlochPt.zsmul_base n x
@[simp] theorem bloch_frame_zsmul (n : ℤ) (x : (P.bloch q).pt f) (i) :
    (n • x).frame i = (P.obj f).h.mul n (x.frame i) := BlochPt.zsmul_frame n x i

@[simp] theorem bloch_base_nsmul (n : ℕ) (x : (P.bloch q).pt f) :
    (n • x).base = n • x.base := BlochPt.nsmul_base n x
@[simp] theorem bloch_frame_nsmul (n : ℕ) (x : (P.bloch q).pt f) (i) :
    (n • x).frame i = (P.obj f).h.mul n (x.frame i) := BlochPt.nsmul_frame n x i

@[simp] theorem bloch_base_sum {J : Type*} (s : Finset J) (x : J → (P.bloch q).pt f) :
    (∑ j ∈ s, x j).base = ∑ j ∈ s, (x j).base := FrameGrid.BlochPt.sum_base s x
@[simp] theorem bloch_frame_sum {J : Type} [Fintype J] (x : J → (P.bloch q).pt f) (i) :
    (∑ j, x j).frame i = (P.obj f).h.sum (H.map f rfl (q i)) (fun j => (x j).frame i) :=
  FrameGrid.BlochPt.sum_frame x i

@[ext] theorem bloch_ext {x y : (P.bloch q).pt f}
    (b : x.base = y.base) (e : ∀ i, x.frame i = y.frame i) : x = y := BlochPt.ext b (funext e)

@[simp] theorem blochIncl_proj : P.blochIncl q ≫ P.blochProj q = 0 := rfl

theorem blochIncl_injective (f : R →+* S) :
    Function.Injective ((P.blochIncl q).app f) := BlochPt.torus_injective ..

theorem bloch_exists_incl (x : (P.bloch q).pt f) (h : x.base = 0) :
    ∃ t, (P.blochIncl q).app f t = x := BlochPt.exists_torus h

theorem bloch_exists_incl_add (x y : (P.bloch q).pt f) (h : x.base = y.base) :
    ∃ t, (P.blochIncl q).app f t + x = y := BlochPt.exists_torus_add h

theorem blochProj_surjective [IsLocalRing S] (f : R →+* S) :
    Function.Surjective ((P.blochProj q).app f) :=
  fun x => ⟨⟨x, fun i => P.pick x (H.map f rfl (q i)), by simp, by simp⟩, rfl⟩

/-- Bloch extension commutes with scalar extension. The isomorphism
acts as identity on base and frames. -/
@[instance_reducible]
def blochBC (f : R →+* S) :
    (P.bloch q).bc f ≅ (P.bc f).bloch (fun i => H.map f rfl (q i)) where
  hom :=
    { app := fun g => AddMonoidHom.mk'
        (fun x => ⟨x.base, x.frame, x.fst,
          fun i => (x.snd i).trans ((H.map_map (g:=f) f rfl g rfl (q i)).symm)⟩)
        (fun _ _ => rfl)
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun g => AddMonoidHom.mk'
        (fun x => ⟨x.base, x.frame, x.fst,
          fun i => (x.snd i).trans (H.map_map (g:=f) f rfl g rfl (q i))⟩)
        (fun _ _ => rfl)
      naturality := fun _ _ _ => rfl }
  hom_inv_id := GS.hom_ext (fun _ _ => rfl)
  inv_hom_id := GS.hom_ext (fun _ _ => rfl)

theorem blochBC_proj (f : R →+* S) :
    (P.blochBC q f).hom ≫ (P.bc f).blochProj _ = (P.blochProj q).bc f := rfl

theorem blochBC_incl (f : R →+* S) :
    (P.blochIncl q).bc f ≫ (P.blochBC q f).hom = (P.bc f).blochIncl _ := by
  refine GS.hom_ext (fun {T} _ g t => BlochPt.ext rfl (funext (fun i => ?_)))
  let u := (Additive.toMul (t i) : Tˣ)
  let z := (P.obj (g.comp f)).h.zero
  exact congrArg (fun a => u • z a) (H.map_map (g:=f) f rfl g rfl (q i)).symm

end Biext

namespace AV

variable {K : Type} [Field K] (A : AV K) (q : ι → A.dual.pts K)

/-- The Bloch semiabelian variety associated to an abelian variety
and points on its dual. -/
abbrev bloch : GS K := A.poincare.bloch q

abbrev blochProj : A.bloch q ⟶ A.toGS := A.poincare.blochProj q

abbrev blochIncl : (GS.pi (fun _ : ι => GS.Gm K)) ⟶ A.bloch q := A.poincare.blochIncl q

end AV

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
