module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Core

/-!
# Ward arithmetic

Plain lifts (`Paid`), split mono/epi lifts (`PSM`/`PSE`), and two-way lifts
(`PIso`) along ordinary arrows. `Match` works with a specific lift, useful
for construction via explicit data, and extraction through `Shows` when
the sharper representatives are represented. For pure price transport
there is no need to choose sharp lifts.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P5.Windfall
open P2 SharedCat
namespace Ward

variable {W V : Store} {a b c : Obj W.O}
variable (x : Ward W a) (y : Ward W b) (z : Ward W c)

lemma match_iff (f : a ⟶ b) (g : x.rep ⟶ y.rep) :
    x.Match y f g ↔ (Obj.change W.relax).map g ≫ y.iso.hom = x.iso.hom ≫ (Obj.change W.rinse).map f :=
  x.rig.ap_eq_iff ..

lemma match_id : x.Match x (𝟙 a) (𝟙 _) := by rw [Match, (Obj.change W.rinse).map_id]; exact x.rig.ap_id
lemma match_zero : x.Match y 0 0 := by simp [Match]

variable {x y z} {f : a ⟶ b} {g : b ⟶ c}
variable {f' : x.rep ⟶ y.rep} {g' : y.rep ⟶ z.rep}

lemma Match.comp (hf : x.Match y f f') (hg : y.Match z g g') :
    x.Match z (f ≫ g) (f' ≫ g') := by rw [Match, P4.Rig.ap_comp _ y.rig, hf, hg, Functor.map_comp]

lemma Match.paid (h : x.Match y f f') : x.Paid y f := ⟨_, h⟩

lemma paid_lift : x.Paid y f ↔ x.rig.Lift y.rig ((Obj.change W.rinse).map f) := Iff.rfl

lemma Paid.comp (hf : x.Paid y f) (hg : y.Paid z g) : x.Paid z (f ≫ g) := by
  rw [paid_lift, Functor.map_comp]
  exact P4.Rig.Lift.comp (paid_lift.mp hf) (paid_lift.mp hg)

lemma pIso_iff {i : a ≅ b} : x.PIso y i ↔ x.rig.LIso y.rig ((Obj.change W.rinse).mapIso i) :=
  ⟨fun h => ⟨h.hom, h.inv⟩, fun h => ⟨h.hom, h.inv⟩⟩

lemma Match.pIso {f : a ≅ b} {g : x.rep ≅ y.rep} (h : x.Match y f.hom g.hom) : x.PIso y f :=
  pIso_iff.mpr <| P4.Rig.LIso.of_iso g h

lemma hike_iso (x : Ward W a) (p : Aisle W V) :
    (x.hike p).iso = (x.rig.push p.sqS).iso ≪≫ (p.sqO.app a).symm := by
  change p.carry _ = (_ ≪≫ _) ≪≫ _
  rw [p.carry_eq, Iso.trans_assoc]
  rfl

lemma Match.hike (h : x.Match y f f') (p : Aisle W V) :
    (x.hike p).Match (y.hike p) ((Obj.change p.O).map f) ((Obj.change p.S).map f') := by
  have hp := P4.Rig.ap_push p.sqS (u := x.rig) (v := y.rig) f'
  rw [h] at hp
  let x' := x.rig.push p.sqS
  let y' := y.rig.push p.sqS
  have hp := (x'.ap_eq_iff y' _ _).1 hp
  rw [match_iff, hike_iso, hike_iso]
  change _ ≫ (y'.iso.hom ≫ p.sqO.inv.app b) = (x'.iso.hom ≫ p.sqO.inv.app a) ≫ _
  erw [← Category.assoc, hp, Category.assoc, Category.assoc x'.iso.hom (p.sqO.inv.app a)]
  exact congrArg (x'.iso.hom ≫ ·) (p.sqO.inv.naturality f)

abbrev Shows (x : Ward W a) : Prop := (reps W.S).essImage x.rep

lemma Shows.hike (h : x.Shows) (p : Aisle W V) : (x.hike p).Shows := by
  obtain ⟨X, ⟨e⟩⟩ := h
  exact ⟨p.S.obj X, ⟨(Obj.change p.S).mapIso e⟩⟩

lemma Shows.inj (hx : x.Shows) (hy : y.Shows) :
    Function.Injective (x.rig.ap y.rig) := by
  obtain ⟨X, ⟨e⟩⟩ := hx
  obtain ⟨Y, ⟨i⟩⟩ := hy
  apply P4.Rig.ap_injective_of
  intro f g h
  rw [← cancel_epi e.hom, ← cancel_mono i.inv]
  obtain ⟨F, hF⟩ := (reps _).map_surjective (e.hom ≫ f ≫ i.inv)
  obtain ⟨G, hG⟩ := (reps _).map_surjective (e.hom ≫ g ≫ i.inv)
  have : F = G := by
    apply W.relax.map_injective
    apply (reps _).map_injective
    change (Obj.change W.relax).map ((reps _).map F) = (Obj.change W.relax).map ((reps _).map G)
    rw [hF, hG]
    simp only [Functor.map_comp, h]
  rw [Category.assoc, Category.assoc, ← hF, ← hG, this]

lemma Match.unique (h : x.Match y f f') {g} (h' : x.Match y f g)
    (hx : x.Shows) (hy : y.Shows) : f' = g := hx.inj hy (h.trans h'.symm)

lemma PIso.exists_match {f : a ≅ b} (h : x.PIso y f) (hx : x.Shows) (hy : y.Shows) :
    ∃ i : x.rep ≅ y.rep, x.Match y f.hom i.hom := by
  rw [pIso_iff] at h
  obtain ⟨g, hg⟩ := h.hom
  have := h.iso_lift (hx.inj hx) (hy.inj hy) hg
  exact ⟨asIso g, hg⟩

lemma match_iff' (f : a ⟶ b) (g : x.rep ⟶ y.rep) :
    x.Match y f g ↔ (Obj.change W.relax).map g = x.iso.hom ≫ (Obj.change W.rinse).map f ≫ y.iso.inv := by
  rw [match_iff, ← cancel_mono y.iso.hom]
  simp

lemma Match.testing (hg : y.Match z g g')
    (h : x.Match z (f ≫ g) (f' ≫ g')) :
    (Obj.change W.relax).map f' ≫ (Obj.change W.relax).map g' =
      (x.iso.hom ≫ (Obj.change W.rinse).map f ≫ y.iso.inv) ≫ (Obj.change W.relax).map g' := by
  rw [match_iff'] at hg h
  rw [← (Obj.change W.relax).map_comp, h, hg]
  simp

lemma Match.of_pre (hf : x.Match y f f') (he : Epi ((Obj.change W.relax).map f'))
    (h : x.Match z (f ≫ g) (f' ≫ g')) : y.Match z g g' := by
  rw [match_iff', ← cancel_epi ((Obj.change W.relax).map f')]
  rw [match_iff'] at hf h
  rw [← (Obj.change W.relax).map_comp, h, hf]
  simp

open P4.Rig

lemma paid_id (x : Ward W a) : x.Paid x (𝟙 a) := x.match_id.paid
lemma paid_zero (x : Ward W a) (y : Ward W b) : x.Paid y 0 := (x.match_zero y).paid

lemma paid_iff : x.Paid y f ↔ ∃ g, x.Match y f g := Iff.rfl
lemma Paid.exists_match (h : x.Paid y f) : ∃ g, x.Match y f g := paid_iff.mp h

lemma Paid.add {g} (hf : x.Paid y f) (hg : x.Paid y g) : x.Paid y (f + g) := by
  rw [paid_lift, Functor.map_add]
  exact Lift.add hf hg

lemma Paid.sub {g} (hf : x.Paid y f) (hg : x.Paid y g) : x.Paid y (f - g) := by
  rw [paid_lift, Functor.map_sub]
  exact Lift.sub hf hg

lemma paid_sum {ι : Type*} (s : Finset ι) (F : ι → (a ⟶ b))
    (h : ∀ i ∈ s, x.Paid y (F i)) : x.Paid y (∑ i ∈ s, F i) := by
  exact Finset.sum_induction F (x.Paid y) (fun _ _ => Paid.add) (x.paid_zero y) h

lemma Paid.congr (hf : x.Paid y f) {f'} (e : f = f') : x.Paid y f' := e ▸ hf

variable {i : a ≅ b}

lemma PIso.symm (h : x.PIso y i) : y.PIso x i.symm := ⟨h.inv, h.hom⟩

lemma PIso.trans {j} (h : x.PIso y i) (k : y.PIso z j) : x.PIso z (i ≪≫ j) :=
  ⟨h.hom.comp k.hom, k.inv.comp h.inv⟩

lemma same_refl (x : Ward W a) : x.Same x := ⟨x.paid_id, x.paid_id⟩

lemma Same.symm {v : Ward W a} (h : x.Same v) : v.Same x := PIso.symm h

lemma Same.trans {v w : Ward W a} (h : x.Same v) (k : v.Same w) : x.Same w := by
  simpa using PIso.trans h k

lemma PSM.paid (h : x.PSM y f) : x.Paid y f := h.1

lemma PSM.comp (h : x.PSM y f) (k : y.PSM z g) : x.PSM z (f ≫ g) := by
  rw [PSM, Functor.map_comp]
  exact LSM.comp h k

lemma PSM.congr (hf : x.PSM y f) {f'} (e : f = f') : x.PSM y f' := e ▸ hf

lemma PSM.paid_of_comp (hf : y.PSM z g) (h : x.Paid z (f ≫ g)) : x.Paid y f := by
  rw [paid_lift, Functor.map_comp] at h
  exact LSM.lift_of_comp hf h

lemma PSM.of_comp (h : x.PSM z (f ≫ g)) (hf : x.Paid y f) (hg : y.Paid z g) :
    x.PSM y f := by
  rw [PSM, Functor.map_comp] at h
  exact h.of_comp hf hg

lemma PSM.of_comp' (h : x.PSM z (f ≫ g)) (hf : y.PSM z g) :
    x.PSM y f := by
  rw [PSM, Functor.map_comp] at h
  exact h.of_comp' hf

lemma PIso.psm (h : x.PIso y i) : x.PSM y i.hom :=
  (pIso_iff.mp h).lsm

lemma PSM.pIso (h : x.PSM y i.hom) : x.PIso y i :=
  ⟨h.paid, h.paid_of_comp (by simpa using y.paid_id)⟩

lemma Match.psm (h : x.Match y f f') (s : IsSplitMono f') : x.PSM y f := by
  rw [PSM, ← h]
  apply lsm_ap

lemma PSM.split (h : x.PSM y f) (m : x.Match y f f') (hx : x.Shows) :
    IsSplitMono f' :=
  LSM.split_lift h (hx.inj hx) m

lemma PSE.paid (h : x.PSE y f) : x.Paid y f := h.1

lemma PSE.comp (h : x.PSE y f) (k : y.PSE z g) : x.PSE z (f ≫ g) := by
  rw [PSE, Functor.map_comp]
  exact LSE.comp h k

lemma PSE.congr (hf : x.PSE y f) {f'} (e : f = f') : x.PSE y f' := e ▸ hf

lemma PSE.paid_of_comp (hf : x.PSE y f) (h : x.Paid z (f ≫ g)) : y.Paid z g := by
  rw [paid_lift, Functor.map_comp] at h
  exact LSE.lift_of_comp hf h

lemma PSE.of_comp (h : x.PSE z (f ≫ g)) (hf : x.Paid y f) (hg : y.Paid z g) :
    y.PSE z g := by
  rw [PSE, Functor.map_comp] at h
  exact h.of_comp hf hg

lemma PSE.of_comp' (h : x.PSE z (f ≫ g)) (hf : x.PSE y f) :
    y.PSE z g := by
  rw [PSE, Functor.map_comp] at h
  exact h.of_comp' hf

lemma PIso.pse (h : x.PIso y i) : x.PSE y i.hom :=
  (pIso_iff.mp h).lse

lemma PSE.pIso (h : x.PSE y i.hom) : x.PIso y i :=
  ⟨h.paid, h.paid_of_comp (by simpa using x.paid_id)⟩

lemma Match.pse (h : x.Match y f f') (s : IsSplitEpi f') : x.PSE y f := by
  rw [PSE, ← h]
  apply lse_ap

lemma PSE.split (h : x.PSE y f) (m : x.Match y f f') (hx : y.Shows) :
    IsSplitEpi f' :=
  LSE.split_lift h (hx.inj hx) m

variable {u : Ward W a} {v : Ward W b}

lemma Paid.replace (hf : x.Paid y f) (hx : x.Same u) (hy : y.Same v) : u.Paid v f := by
  simpa using hx.symm.hom.comp (hf.comp hy.hom)

lemma PSM.replace (hf : x.PSM y f) (hx : x.Same u) (hy : y.Same v) : u.PSM v f := by
  simpa using hx.symm.psm.comp (hf.comp hy.psm)

lemma PSE.replace (hf : x.PSE y f) (hx : x.Same u) (hy : y.Same v) : u.PSE v f := by
  simpa using hx.symm.pse.comp (hf.comp hy.pse)

lemma PIso.replace (h : x.PIso y i) (hx : x.Same u) (hy : y.Same v) : u.PIso v i :=
  ⟨h.hom.replace hx hy, h.inv.replace hy hx⟩

@[expose, instance_reducible] def trans (x : Ward W a) (i : a ≅ b) : Ward W b where
  rep := x.rep
  iso := x.iso ≪≫ (Obj.change W.rinse).mapIso i

lemma match_trans (x : Ward W a) (i : a ≅ b) :
    x.Match (x.trans i) i.hom (𝟙 _) := by
  rw [match_iff]
  simp [trans]

lemma pIso_trans (x : Ward W a) (i : a ≅ b) : x.PIso (x.trans i) i :=
  (x.match_trans i).pIso (g := .refl _)

variable (p : Aisle W V)

lemma Paid.hike (h : x.Paid y f) :
    (x.hike p).Paid (y.hike p) ((Obj.change p.O).map f) := by
  obtain ⟨k, hk⟩ := h.exists_match
  exact (hk.hike p).paid

lemma PIso.hike (h : x.PIso y i) :
    (x.hike p).PIso (y.hike p) ((Obj.change p.O).mapIso i) :=
  ⟨h.hom.hike p, h.inv.hike p⟩

private lemma liso_hike :
    (x.rig.push p.sqS).LIso (x.hike p).rig (p.sqO.app a).symm :=
  by
    have e : (x.hike p).rig = (x.rig.push p.sqS).trans (p.sqO.app a).symm :=
      congrArg (P4.Rig.mk _) (x.hike_iso p)
    rw [e]
    exact (x.rig.push p.sqS).lIso_trans _

private lemma hike_naturality (f : a ⟶ b) :
    (p.sqO.app a).hom ≫ (Obj.change p.T).map ((Obj.change W.rinse).map f) ≫ (p.sqO.app b).inv =
    (Obj.change V.rinse).map ((Obj.change p.O).map f) := by
  exact p.sqO.hom.naturality_assoc f (p.sqO.inv.app b) |>.symm.trans (by simp)

lemma PSM.hike (h : x.PSM y f) :
    (x.hike p).PSM (y.hike p) ((Obj.change p.O).map f) := by
  rw [PSM, ← hike_naturality]
  exact (liso_hike p).symm.lsm.comp ((LSM.push p.sqS h).comp (liso_hike p).lsm)

lemma PSE.hike (h : x.PSE y f) :
    (x.hike p).PSE (y.hike p) ((Obj.change p.O).map f) := by
  rw [PSE, ← hike_naturality]
  exact (liso_hike p).symm.lse.comp ((LSE.push p.sqS h).comp (liso_hike p).lse)

lemma Same.hike (h : x.Same u) : (x.hike p).Same (u.hike p) := by
  simpa using PIso.hike p h

end Ward
end BSD.P5.Windfall

end OAI.NumberTheory.BirchSwinnertonDyer
