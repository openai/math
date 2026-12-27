module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilTrace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent

/-!
# Tuple coordinates for the quintic trace kernel

`coords` full coordinates
`kcoords` kernel coordinates
`kcoord` morphism for an individual coordinate
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber

open Common CategoryTheory

variable (F : EC ℚ)

abbrev FH := F.bc (algebraMap ℚ H)
abbrev X := (FH F).res ℚ
abbrev A := F.traceKernel H

variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
variable (i : H →ₐ[ℚ] K) (j : H →ₐ[ℚ] L) (g : K →ₐ[ℚ] L)

local notation "η" => algebraMap ℚ K
local notation "F_K" => F.toGS.bc η

def emb (r : Five) := i.comp (rot r).toAlgHom

lemma pushout : RingPushout (algebraMap ℚ H) η
    (.pi fun r => (emb i r).toRingHom) (.pi fun _ => .id K) :=
  RingPushout.of_embeddings (emb i)
    (fun _ _ h => rot.injective <| AlgEquiv.ext fun x => i.injective (DFunLike.congr_fun h x))
    (by rw [Nat.card_eq_fintype_card, finrank_H]; exact ZMod.card _)

def coord (r : Five) : (X F).toGS.bc η ⟶ F_K :=
  F.resBCoord η _ ((pushout i).pi_comm r)

def coords : (X F).pts K ≃+ Tuple F K :=
  GS.isoPt (F.resBSplit (pushout i)) (.id K)

lemma coord_eq (r : Five) (x : (X F).pts K) :
    (coord F i r).onPts K x = coords F i x r := rfl

lemma sum_coords (x : (X F).pts K) :
    ∑ r, coords F i x r = (F.resTrace H).onPts K x := by
  change _ = ((F.toGS.resTrace H).bc η).app (.id K) x
  rw [GS.resTrace_split _ (pushout i), GS.sum_app]
  rfl

lemma natural (a : Five) (h : ∀ z, g (i z) = j (rot a z)) (x) (r) :
    coords F j ((X F).mapPts g x) r = F.mapPts g (coords F i x (r-a)) := by
  refine (F.map_resBCoord g.toRingHom g.comp_algebraMap
    (h := (pushout i).pi_comm (r-a)) (h' := (pushout j).pi_comm r) ?_ x).symm
  ext z
  change g (i (rot (r-a) z)) = j (rot r z)
  rw [h, ← AlgEquiv.mul_apply, ← rot_add, add_sub_cancel]

def kcoord (r : Five) : (A F).toGS.bc η ⟶ F_K :=
  (F.traceKernelι H).bc η ≫ coord F i r

def kcoords : (A F).pts K →+ Tuple F K :=
  (coords F i).toAddMonoidHom.comp ((F.traceKernelι H).onPts K)

lemma kcoord_eq (r : Five) (x : (A F).pts K) :
    (kcoord F i r).onPts K x = kcoords F i x r := rfl

lemma kcoords_injective : Function.Injective (kcoords F i) := fun _ _ h =>
  Subtype.ext ((coords F i).injective h)

lemma kcoords_image (x) :
    (∃ y, kcoords F i y = x) ↔ ∑ r, x r = 0 := by
  obtain ⟨x,rfl⟩ := (coords F i).surjective x
  rw [sum_coords]
  refine ⟨?_,fun h => ⟨⟨x,h⟩,rfl⟩⟩
  rintro ⟨y,h⟩
  have : (F.traceKernelι H).onPts K y = x := (coords F i).injective h
  rw [← this]
  exact y.property

lemma sum_kcoords (x) : ∑ r, kcoords F i x r = 0 :=
  (kcoords_image F i _).mp ⟨_,rfl⟩

lemma kcoords_natural (a : Five) (h : ∀ z, g (i z) = j (rot a z)) (x) (r) :
    kcoords F j ((A F).mapPts g x) r = F.mapPts g (kcoords F i x (r-a)) :=
  natural F i j g a h ((F.traceKernelι H).onPts K x) r

lemma kcoords_act (c : Chart K) (d : Chart L) (x) :
    kcoords F d.emb ((A F).mapPts g x) = c.act d g (kcoords F c.emb x) :=
  funext (kcoords_natural F _ _ _ _ (fun _ => (c.emb_idx d g _).symm) x)

lemma coords_act (c : Chart K) (d : Chart L) (x) :
    coords F d.emb ((X F).mapPts g x) = c.act d g (coords F c.emb x) :=
  funext (natural F _ _ _ _ (fun _ => (c.emb_idx d g _).symm) x)

/-! ## Diagonals -/

lemma coords_diag (p : F.pts K) (r) :
    coords F i ((F.resUnit H).onPts K p) r = p :=
  congrArg (fun f : F_K ⟶ F_K => f.app (.id K) p)
    (F.resUnit_resBCoord ((pushout i).pi_comm r))

lemma surjective_diag (hs : Function.Surjective (F.extend ℚ H)) :
    Function.Surjective ((F.resUnit H).onPts ℚ) := by
  intro x
  obtain ⟨p,hp⟩ := hs ((FH F).resPts ℚ x)
  exact ⟨p, ((FH F).resPts ℚ).injective ((GS.resPts_resUnit (L := H) p).trans hp)⟩

lemma invariant_tuple (hs : Function.Surjective (F.extend ℚ H))
    (c : Chart (Ω ℚ)) (x : Tuple F (Ω ℚ))
    (hx : ∀ g : GalAbs ℚ, c.act c (onQ g) x = x) :
    ∃ p : F.pts ℚ, x = fun _ => F.extend ℚ _ p := by
  obtain ⟨y,rfl⟩ := (coords F c.emb).surjective x
  have hy (g : GalAbs ℚ) : g • y = y :=
    (coords F c.emb).injective ((coords_act F (onQ g) c c y).trans (hx g))
  obtain ⟨x,rfl⟩ := (X F).gal_descend y hy
  obtain ⟨p,rfl⟩ := surjective_diag F hs x
  refine ⟨p, ?_⟩
  have h : (X F).extend ℚ (Ω ℚ) ((F.resUnit H).onPts ℚ p) =
      (F.resUnit H).onPts (Ω ℚ) (F.extend ℚ _ p) :=
    ((F.resUnit H).naturality _ rfl p).symm
  rw [h]
  exact funext (coords_diag F _ _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
