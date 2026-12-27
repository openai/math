module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Tone.Beacon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Vector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Packaging

/-!
# K-lifting in a wrapper

From fabrics to K-classes, via resolution.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open CategoryTheory Common Sch Plate Filter Topology

namespace Coupon
open AlgebraicGeometry Fabric

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
  {A : Aces C} {B : Aces D} {X U Y : QP ℚ}
  {F : C ⥤ Fabric X}
  {e : U ⟶ X} {p : X ⟶ Y} {c : Y.space.AffChart} {n : ℕ}
/-! Resolution in K -/

variable {d : ℤ}

namespace Plump

theorem ok (h : Plump A F) :
    A.OK (VB.aces X) (VB.packaging F h.pack) :=
  fun _ _ _ _ _ s => (VB.short_mapPack (h.pack _) (h.pack _) (h.pack _) _ _).mpr (h.short s)

theorem ok_pre (h : Plump A F) {G} (hok : B.OK A G) (z : B.K d) :
    h.ok.map (hok.map z) = (h.pre hok).ok.map z :=
  hok.map_map h.ok z

theorem ses {G H} (g : Plump A G) (h : Plump A H) (w : Plump A F)
    (u : G ⟶ H) (v : H ⟶ F) (s : ∀ x, Short (u.app x) (v.app x)) (z : A.K d) :
    h.ok.map z = g.ok.map z + w.ok.map z :=
  Aces.additivity (VB.null X) g.ok h.ok w.ok
    (VB.mapPackaging _ _ u) (VB.mapPackaging _ _ v)
    (fun x => (VB.short_mapPack (g.pack _) (h.pack _) (w.pack _) _ _).mpr (s x)) z

end Plump

variable [IsOpenImmersion e.hom.scheme.left]

namespace Floss

def wrap (h : Floss A e F) : A.K d →ₗ[ℚ] VB.K U d :=
  h.pull.ok.map

theorem wrap_pre (h : Floss A e F) {G} (hok : B.OK A G) (z : B.K d) :
    h.wrap (hok.map z) = (h.pre hok).wrap z :=
  h.pull.ok_pre hok z

end Floss

theorem Plump.wrap (h : Plump A F) (z : A.K d) :
    VB.K.pull e (h.ok.map z) = (h.floss e).wrap z := by
  rw [VB.K.pull, Aces.OK.map_map,
    Aces.OK.iso _ (h.floss e).pull.ok (VB.packagingPull _ e)]
  rfl

theorem Floss.lift_wrap_few (h : Floss A e F)
    (amp : Ample p) (base : Base p c) (few : A.Few)
    (k : ∀ x, Adequate p c n (F.obj x)) (z : A.K d) :
    h.wrap z ∈ (VB.K.pull e).range := by
  refine Floss.resolve (fun _ w => w.wrap z ∈ (VB.K.pull e).range)
    (fun _ w => ⟨_,w.wrap z⟩) ?_ amp base few h k
  intro G H F g j w mg mj u v s
  have t : j.wrap z = g.wrap z + w.wrap z :=
    g.pull.ses j.pull w.pull (Functor.whiskerRight u _) (Functor.whiskerRight v _)
      (fun x => (s x).pull e) z
  rw [t] at mj
  exact (Submodule.add_mem_iff_right _ mg).mp mj

theorem Floss.lift_wrap (h : Floss A e F)
    (amp : Ample p) (base : Base p c) (k : ∀ x, Adequate p c n (F.obj x)) (z : A.K d) :
    h.wrap z ∈ (VB.K.pull e).range := by
  obtain ⟨_,_,_,few,G,hok,y,rfl⟩ := Aces.density z
  rw [h.wrap_pre hok]
  exact (h.pre hok).lift_wrap_few amp base few (fun x => k (G.obj x)) y

end Coupon

/-! Invariance of loop under conjugation. -/

namespace Paint
variable {C : Type 1} [Category.{0} C] {X Y : C}

inductive Orb (_ : C) : Type 1 | here

instance : Category (Orb X) where
  Hom _ _ := X ⟶ X
  id _ := 𝟙 X
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

theorem spin_conjugate (e : X ≅ Y) (u : X ≅ X) (v : Y ≅ Y)
    (h : u.hom ≫ e.hom = e.hom ≫ v.hom) :
    spin u = spin v := by
  let F : Orb X ⥤ C := { obj := fun _ => X, map := fun f => f }
  let G : Orb X ⥤ C := {
    obj := fun _ => Y
    map := fun f => e.inv ≫ F.map f ≫ e.hom
    map_id := by intro; rw [F.map_id]; exact (congrArg (e.inv ≫ ·) (Category.id_comp e.hom)).trans e.inv_hom_id
    map_comp := by intros; simp
  }
  have iso : F ≅ G :=
    NatIso.ofComponents (fun _ => e) (by
      intro _ _ f; exact (e.hom_inv_id_assoc _).symm)
  let w : (Orb.here : Orb X) ≅ .here :=
    ⟨u.hom,u.inv,u.hom_inv_id,u.inv_hom_id⟩
  have t : G.mapIso w = v := Iso.ext (by
    change e.inv ≫ u.hom ≫ e.hom = _
    rw [h,e.inv_hom_id_assoc])
  change spin (F.mapIso w) = _
  rw [←run_spin,run_iso iso, run_spin, t]

end Paint

theorem Aces.loop_of_conjugate {C : Type 1} [Category.{0} C] (A : Aces C) {X Y : C}
    (e : X ≅ Y) (u : X ≅ X) (v : Y ≅ Y)
    (h : u.hom ≫ e.hom = e.hom ≫ v.hom) :
    A.loop u = A.loop v :=
  congrArg A.red (Subtype.ext (Paint.spin_conjugate e u v h))

namespace Tone
variable {U : QP ℚ} {d k m : ℤ}

theorem playOK (U : QP ℚ) : (aces U).OK (VB.aces U) play :=
  fun _ _ _ _ _ => short_play

def toK : (aces U).K d →ₗ[ℚ] VB.K U d := (playOK U).map

theorem toK_tex (h : d+k=m) (x y) :
    toK ((ok_tensor U).tex h x y) = VB.K.mul h (toK x) (toK y) :=
  Aces.OK.square (ok_tensor U) (VB.tensorOK U) (playOK U)
    (playOK U) (playOK U) playTensor.symm h x y

theorem toK_loop (f : top U ≅ top U) (g : VB.one U ≅ VB.one U)
    (h : g.hom.value = f.hom.val) :
    toK ((aces U).loop f) = VB.K.loop g := by
  rw [toK, Aces.OK.map_loop]
  exact (VB.aces U).loop_of_conjugate playTop _ g (intertwine _ _ h)

end Tone

namespace Bolt
open Coupon AlgebraicGeometry Fabric
variable {X U Y : QP ℚ} {d : ℤ}
  {e : U ⟶ X} [IsOpenImmersion e.hom.scheme.left]

theorem toK_rest {P : Fabric X → Prop} (z : (aces e P).K d) :
    Tone.toK ((ok_rest e P).map z) = (floss e P).wrap z := by
  rw [Tone.toK,Aces.OK.map_map]
  exact LinearMap.congr_fun
    (Aces.OK.iso _ (floss e P).pull.ok
      (VB.fromPackagingIso _ Tone.played.embed Tone.played.clean)) z

/-- Resolution criterion on bolts. -/
theorem resolve {p : X ⟶ Y} {c : Y.space.AffChart} {n : ℕ}
    (amp : Ample p) (base : Base p c)
    (z : (aces e (Adequate p c n)).K d) :
    Tone.toK ((ok_rest _ _).map z) ∈ (VB.K.pull e).range := by
  rw [toK_rest]
  exact (floss e _).lift_wrap (n := n) amp base (fun a => a.good) z

end Bolt


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
