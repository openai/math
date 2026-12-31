module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Portrait
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Snapshot
public import OAI.NumberTheory.Langlands.SbFactor

/-!
# Turning era pointwise squares into receipt statements

Checks per probe at the portrait (era sightline). Applies to mask
axes and to sensor axes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open _root_.CategoryTheory DG
open LatticeModifications Emission PIT Supply Probe Galley
open Galley.Cup.Good
open scoped Ac
set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] {S : Store} {I : Type} {U : UFrame I}
    [Serre.Available.{0}] {x : Brine K S U} [Db.Law]
    {T : Theme I} {p : Port x T} {m : T.Records} {F : Face} {L : Layout S}
    {σ : Type} [Fintype σ] {s : Lab.Stencil σ F} {d : σ → ℕ} {a : Cup p m F s d}

local notation "dates" => p.years L
local notation "b" => p.dock m F L Seal.Mode.direct
local notation "z" => p.bow m

open Laureate Cuisine Brine

variable [RoofLaw]
variable {G : Sweep.Grid} (snp : Snapshot G (p.dock m F L .direct) a.aperture)
    {g : a.Good L} {l : Bearing p m F L .direct} (f : g.Focus l)
    (u : Pixel G) (live : a.aperture.Sees snp.y (snp.pixel u))

local notation "t" => snp.pixel u
local notation "y" => snp.y

omit [RoofLaw] in
private theorem after {M : Type} {X : x.Spool} {N : x.C.Obj} {Q : x.Ws.C}
    (r : M → (wearing X ⟶ N)) (c : M → Mor (x.Ws.F X) Q)
    (j : N ≅ x.mint.up.obj Q)
    (e : ∀ i, r i ≫ j.hom = x.mint.up.map (c i))
    {Z : x.Spool} (ζ : IsoA (x.Ws.F Z) Q) :
    ∃ k : wearing Z ≅ N, ∀ i, dye (c i ≫ₐ ζ.inv) ≫ k.hom = r i := by
  let w := x.mint.up.mapIso (show x.Ws.F Z ≅ Q from
    ⟨ζ.hom,ζ.inv,ζ.hom_inv,ζ.inv_hom⟩)
  refine ⟨w ≪≫ j.symm, fun i => ?_⟩
  erw [Iso.trans_hom,Iso.symm_hom,← Category.assoc]
  change ((x.mint.up.map (c i ≫ₐ ζ.inv) ≫ x.mint.up.map ζ.hom) ≫ j.inv) = _
  erw [← x.mint.up.map_comp]
  change x.mint.up.map ((c i ≫ₐ ζ.inv) ≫ₐ ζ.hom) ≫ _ = _
  erw [Mor.seq_assoc,ζ.inv_hom,Mor.seq_aid,← e,Category.assoc,j.hom_inv_id,Category.comp_id]

omit [Serre.Available] [Db.Law] [RoofLaw] in
private theorem reassoc6 {C : Type} [SmallCategory C] {A B D E F G H : C}
    (a : A ⟶ B) (r : B ⟶ D) (s : D ⟶ E) (u : E ⟶ F) (v : F ⟶ G) (w : G ⟶ H) :
    a ≫ r ≫ s ≫ u ≫ v ≫ w = (a ≫ r ≫ s ≫ u ≫ v) ≫ w := by
  simp only [Category.assoc]

omit [Serre.Available] [Db.Law] [RoofLaw] in
private theorem reassoc5 {C : Type} [SmallCategory C] {A B D E F G : C}
    (a : A ⟶ B) (r : B ⟶ D) (s : D ⟶ E) (u : E ⟶ F) (v : F ⟶ G) :
    a ≫ r ≫ s ≫ u ≫ v = (a ≫ r ≫ s ≫ u) ≫ v := by
  simp only [Category.assoc]

include f

theorem shot_cash [S.Pulls] [Rollout.Tools] {M : Type}
    (valid : L.Valid) (inked : a.aperture.Inked (b) 1)
    {A : Batch (z).M.N} (short : x.Short ((z).M.value A)) (mult)
    {dst : (b).D.Obj}
    (raw : M → (snp.source (tUnit _ ⊗ₒ pack short) ⟶ dst))
    {Q : x.Ws.C}
    (c : M → Mor (meal U (z).v.lamp (A.mul (a.aperture.box y (tUnit _) t))) Q)
    (j : (shot g t).obj dst ≅ x.mint.up.obj Q)
    (e : ∀ i, (shot g t).map (raw i) ≫ j.hom =
        (click t ⟨y,tUnit _ ⊗ₒ pack short⟩ live l g).hom ≫
          x.mint.up.map (mealMap U (z).v.lamp (cube a.aperture y t A)) ≫
            x.mint.up.map (c i))
    {Z : x.Spool} (ζ : IsoA (x.Ws.F Z) Q) :
    (feeTint x).Shows (snp.load u (pack short))
      (fun i => ((packInk short).mul (pageInk inked.opens y t live) mult).iso.hom ≫ₐ
        c i ≫ₐ ζ.inv)
      (fun i => (snp.fee u).map
        ((b).parcel y (x.Ws.F.map (tLUnit (pack short)).inv) ≫ raw i)) := by
  simp only [← Mor.seq_assoc]
  apply after _ _ (((portrait f t).app dst) ≪≫ j)
  intro i
  let φ := (b).parcel y (x.Ws.F.map (tLUnit (pack short)).inv)
  let θ := (packInk short).mul (pageInk inked.opens y t live) mult
  change (a.aperture.ink (b) 1 y _ t ≫
    (a.aperture.snapshot (b) 1 t).map (φ ≫ raw i)) ≫
    ((portrait f t).hom.app dst ≫ j.hom) = x.mint.up.map (θ.iso.hom.cat ≫ (c i).cat)
  erw [Category.assoc,(portrait f t).hom.naturality_assoc, (shot g t).map_comp,
    Category.assoc _ _ j.hom,e,x.mint.up.map_comp]
  change _ = θ.rain ≫ _
  rw [show θ.rain = _ from
    (payload_click f t y live inked valid short mult).symm]
  exact reassoc6 (C := x.C.Obj) _ _ _ _ _ _

theorem shot_reads
    (op : a.aperture.Opens (b))
    {dst : (b).D.Obj}
    (right : snp.meter ⟶ dst)
    {Q : x.Ws.C}
    (c : Mor (meal U (z).v.lamp (a.aperture.box y (tUnit _) t)) Q)
    (epic : c.Epic)
    (j : (shot g t).obj dst ≅ x.mint.up.obj Q)
    (e : (shot g t).map right ≫ j.hom =
        (click t ⟨y,tUnit _⟩ live l g).hom ≫ x.mint.up.map c)
    {Z : x.Spool} (ζ : IsoA (x.Ws.F Z) ((pageInk op y t live).cut c.ker).quot) :
    (feeTint x).Reads (snp.lettering u)
      (((pageInk op y t live).cut c.ker).proj ≫ₐ ζ.inv)
      ((snp.fee u).map right) := by
  let θ := pageInk op y t live
  let q := θ.iso.hom ≫ₐ c
  let k := θ.cut c.ker
  have eq : k.proj.ker = q.ker := by rw [Sb.ker_proj,Mor.ker_seq]; rfl
  let i := k.proj_epic.iso (θ.iso.hom_epic.seq epic) eq
  have zq : k.proj ≫ₐ ζ.inv = q ≫ₐ (ζ.trans i).inv := by
    rw [IsoA.trans_inv,← Mor.seq_assoc]
    erw [Mor.Epic.iso_inv]
  let r := (snp.lettering u).hom ≫ (snp.fee u).map right
  let h := ((portrait f t).app dst) ≪≫ j
  have e' : r ≫ h.hom = x.mint.up.map q := by
    change (_ ≫ (a.aperture.snapshot (b) 1 t).map right) ≫
      ((portrait f t).hom.app dst ≫ j.hom) = x.mint.up.map (θ.iso.hom.cat ≫ c.cat)
    erw [Category.assoc,(portrait f t).hom.naturality_assoc,e,x.mint.up.map_comp]
    change (_ ≫ a.aperture.ink _ _ _ _ _) ≫ _ = θ.rain ≫ _
    erw [Category.assoc, ← lettering_click f t y live op]
    exact reassoc5 (C := x.C.Obj) _ _ _ _ _
  obtain ⟨w,hw⟩ := after (fun _ : Unit => r) (fun _ => q) h (fun _ => e') (ζ.trans i)
  rw [zq]
  exact ⟨w, hw ()⟩
