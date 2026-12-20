module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.BundleH
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.OCoh

/-! # Detecting bundle cohomology via O-cohomology. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

namespace Bundle

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
  {I : Type} [Finite I]

def toO (X : Scheme.{0}) [IsLocallyNoetherian X] (i : ℤ) :
    (unit X).H i →+ X.OH i :=
  (unitHom X).H i

lemma bij_toO (X : Scheme.{0}) [IsLocallyNoetherian X] (i : ℤ) :
    Bijective (toO X i) :=
  (unitHom X).bijective_H (fun _ => bijective_id) i

lemma toO_pull (f : Y ⟶ X) {i : ℤ} (x : (unit X).H i) :
    f.pullO i (toO X i x) = toO Y i ((unit X).pullH f i x) := by
  have e : f.map𝒪.toMod.precomp (unitHom X) = ((unit X).pullSheaf f).postcomp (unitHom Y) :=
    ModSh.Map.ext rfl
  apply_fun fun m => m.H i at e
  rw [ModSh.Map.precomp_H] at e
  exact DFunLike.congr_fun (e.trans (ModSh.Map.postcomp_H ((unit X).pullSheaf f) (unitHom Y) i)) x

variable {F G W : Bundle X} [Framed F] [Framed G] [Framed W]

lemma detect {u : F.Hom (free X I)} (hu : u.IsIso) {i : ℤ} (x : F.H i)
    (h : ∀ j, toO X i (((proj j).comp u).H i x) = 0) : x = 0 := by
  let v : F.sheaf.Hom (ModSh.pi (fun _ : I => (unit X).sheaf)) :=
    ModSh.Hom.pi (fun j => ((proj j).comp u).sheaf)
  apply (v.bijective_H (fun y => hu (X.ptOs y)) i).1
  apply (ModSh.piH _ _).injective
  funext j
  rw [map_zero,map_zero,ModSh.piH_apply, ← AddMonoidHom.comp_apply, ← ModSh.Hom.comp_H]
  have e := h j
  exact (bij_toO X i).1 (e.trans (map_zero _).symm)

def Axial (a b : Y ⟶ X) (F : Bundle X) [Framed F] : Prop :=
  ∀ x : F.H 1, F.pullH a 1 x = 0 → F.pullH b 1 x = 0 → x = 0

lemma axial {a b : Y ⟶ X}
    (h : ∀ x : X.OH 1, a.pullO 1 x = 0 → b.pullO 1 x = 0 → x = 0)
    {u : F.Hom (free X I)} (hu : u.IsIso) : Axial a b F := by
  intro x hx hy
  refine detect hu x (fun j => h _ ?_ ?_)
  · rw [toO_pull, ← Hom.H_pull, hx, map_zero]
    exact map_zero (toO Y 1)
  · rw [toO_pull, ← Hom.H_pull, hy, map_zero]
    exact map_zero (toO Y 1)

variable {f : F.Hom G} {g : G.Hom W}

private lemma ses_zero (s : SES f g) (r : G.Hom F) (e : r.comp f = F.id)
    (x : G.H 1) (hr : r.H 1 x = 0) (hg : g.H 1 x = 0) : x = 0 := by
  obtain ⟨y,rfl⟩ := (s.les.mid _ _).mp hg
  rw [← Hom.comp_H, e, Hom.id_H] at hr
  rw [hr,map_zero]

lemma SES.axial {a b : Y ⟶ X} (s : SES f g) (r : G.Hom F) (e : r.comp f = F.id)
    (h : Axial a b G) : Axial a b W := by
  intro x hx hy
  have p : (1 : ℤ) + 1 = 2 := rfl
  obtain ⟨y,he⟩ := (s.les.right p x).mp (by
    have ee := (s.les.left p _).mpr ⟨x,rfl⟩
    rw [← Hom.id_H (s.conn p x), ← e, Hom.comp_H, ee,map_zero])
  let z := y - f.H 1 (r.H 1 y)
  have rz : r.H 1 z = 0 := by
    rw [map_sub, ← Hom.comp_H, e, Hom.id_H, sub_self]
  have gz : g.H 1 z = x := by
    rw [map_sub, he, (s.les.mid 1 _).mpr ⟨_,rfl⟩, sub_zero]
  have c (d : Y ⟶ X) (hd : W.pullH d 1 x = 0) : G.pullH d 1 z = 0 :=
    ses_zero (s.pull d) (r.pull d) (congrArg (Hom.pull · d) e) _
      (by rw [Hom.H_pull,rz,map_zero]) (by rw [Hom.H_pull,gz,hd])
  rw [← gz,h z (c a hx) (c b hy),map_zero]

end Bundle
end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
