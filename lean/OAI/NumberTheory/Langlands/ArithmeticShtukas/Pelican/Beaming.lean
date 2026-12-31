module

public import OAI.NumberTheory.Langlands.Probe.Beam
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Beacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Scanner
public import OAI.NumberTheory.Langlands.LatticeModifications.Narrow
import OAI.NumberTheory.Langlands.Price.ProfileMap
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic

/-!
# The dashboard

The probe light reads strong sequences, and (via scanner properties)
can clear a positive claim.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open _root_.CategoryTheory Filter DG LatticeModifications Cache Brand Probe

set_option backward.isDefEq.lazyProjDelta false

section Scanner

variable {M : Type} [GeneralizedBooleanAlgebra M]
    {Ω : M} {Y : DGCat.{0}} {s : Scanner Y}
    {r l : Row M Y.Obj}


lemma rich_ok {L : Metal} {r : Row M L.C.Obj} (h : Rich Ω L r) : r.Both L.ok := by
  simp only [Rich, ← and_assoc] at h
  obtain ⟨H,k,_,q,_,e⟩ := h
  have g (x : H.C) y (i : (k x).1 ≅ y) : L.ok y :=
    ⟨L.price.high_iso (k x).property.1 i,L.price.low_iso (k x).property.2 i⟩
  exact ⟨g q.src _ (Row.srcIso e.some),g q.tgt _ (Row.tgtIso e.some)⟩

lemma fat_warm (good : s.Good) (h : s.Fat Ω r) : r.Both s.Warm :=
  ⟨Eventually.mono h (fun _ g => Metal.ok_zero good.metal (rich_ok g).1),
    Eventually.mono h (fun _ g => Metal.ok_zero good.metal (rich_ok g).2)⟩

lemma sole_scan (good : s.Good) (a : s.Fat Ω r) (b : s.Fat Ω l) :
    Sole r l :=
  fun f _ eq => (good.extend f.src a (fat_warm good b).2 (Eventually.of_forall fun _ =>
    ⟨Row.mapHom f _,rfl⟩)).unique rfl eq.symm

lemma crisp_scan (good : s.Good) {X : DGCat.{0}} {B : Type} {l : Nick M X Y} {b : B → X.Obj}
    (fat : ∀ i, s.Fat Ω (l.eval (b i))) : Crisp l b where
  sole i j := sole_scan good (fat i) (fat j)
  neg i j :=
    let ⟨u,v⟩ := fat_warm good (fat i)
    let ⟨x,y⟩ := fat_warm good (fat j)
    ⟨⟨good.noNeg u x,good.noNeg u y⟩,⟨good.noNeg v x,good.noNeg v y⟩⟩

lemma pay_scan (good : s.Good) (fat : s.Fat Ω l)
    {u} (fits : Fits u r.src l.src)
    (h : ∀ᶠ t in s.high, PaySrc (r.map (s.read t)) (l.map (s.read t)) (Brand.map (s.read t) u)) :
    PaySrc r l u := by
  obtain ⟨e,rfl⟩ := fits
  have fr : s.Fat Ω r := by
    filter_upwards [fat,h]
    rintro t hx ⟨j,_⟩
    simp only [Rich, ← and_assoc] at hx ⊢
    obtain ⟨H,k,u,q,a,⟨x⟩⟩ := hx
    exact ⟨H,k,u,q,a,⟨x ≪≫ j.symm⟩⟩
  obtain ⟨f,hf,_⟩ := good.extend e.hom fr (fat_warm good fat).2 (h.mono (by
    rintro t ⟨j,x⟩
    exact ⟨j.hom, congrArg Iso.hom (Brand.injective (x.trans (sig_map _ e).symm))⟩))
  obtain ⟨g,hg,_⟩ := good.extend e.inv fat (fat_warm good fr).2 (h.mono (by
    rintro t ⟨j,x⟩
    exact ⟨j.inv, congrArg Iso.inv (Brand.injective (x.trans (sig_map _ e).symm))⟩))
  refine ⟨⟨f,g,sole_scan good fr fr _ _ ?_,sole_scan good fat fat _ _ ?_⟩,
    congrArg sig (Iso.ext hf)⟩
  · change f.src ≫ g.src = 𝟙 _
    rw [hf,hg,e.hom_inv_id]
  · change g.src ≫ f.src = 𝟙 _
    rw [hg,hf,e.inv_hom_id]

end Scanner

section Light

variable {σ : Type} {d : σ → ℕ} {L : Metal} {Y : DGCat.{0}}
    (j : Light Y L d)

abbrev tickVertex (d : σ → ℕ) (L : Metal) (t : σ → ℚ) :=
  (vert L.C (corner d t)).enh

abbrev meter (t : σ → ℚ) : Enh Y L.C :=
  (tickVertex d L t).comp j.rep

abbrev battery (S : Set (σ → ℚ)) (t : S) : Enh Y L.C :=
  meter j t.val

lemma meter_h (t) : (meter j t).h = j.eval t := by
  rw [meter,DGCat.Obj.comp_h,tickVertex,Strict.enh_h]
  rfl

variable [Stable Y] [Fintype σ] {j} {P : Price Y.triCat}

/-- A light usable for receipts in this price. -/
structure Dash (P : Price Y.triCat) (j : Light Y L d) : Prop where
  here : ∃ z ∈ upper, Light.Glows j P z 1
  scan : (Scanner.scan L j).Good

variable {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M} {S : Set (σ → ℚ)}

lemma Dash.clear (dash : Dash P j) (hs : S ∈ atTop)
    {l : Row M Y.Obj} (fat : (Scanner.scan L j).Fat Ω l) :
    Clears (battery j S) l :=
  fun fits h => pay_scan dash.scan fat fits (mem_of_superset hs fun t ht => by
    have p := h ⟨t, ht⟩
    unfold push battery at p
    rw [meter_h] at p
    exact p)

variable [PricingAPI]

lemma Dash.display (dash : Dash P j) :
    ∃ z ∈ upper, P.Display (L.tariff dash.scan.metal d z) j.rep.h := by
  obtain ⟨z,hz,g⟩ := dash.here
  have h := (g.shows dash.scan.metal).display
  rw [Price.scale_one] at h
  exact ⟨_,hz,h⟩

lemma Dash.bounded (dash : Dash P j) (t) : P.MapBounded L.price (meter j t).h := by
  obtain ⟨z,hz,h⟩ := dash.display
  have v := (model d ⟨_, dash.scan.metal.complete⟩).toView
  obtain ⟨_,_,m⟩ := v.eval_mass hz t
  rw [meter_h]
  apply h.mapBounded.trans (G := tests ℚ d L.C t)
  refine ⟨⟨max (right d z (real t)) (left d z (real t)),
    fun _ _ x => (v.eval_ge hz t x).weaken (sub_le_sub_left (le_max_left ..) _),
    fun _ _ x => L.price.low_mono (v.eval_low hz t x) (by gcongr; exact le_max_right ..)⟩,⟨_,m⟩⟩

variable [Price.RelationAPI] [Price.Brody] [ForecastAPI] [BoxedAPI]

lemma Dash.beacon (dash : Dash P j) (hs : S ∈ atTop) : Beacon P L.price (battery j S) := by
  obtain ⟨z,hz,h⟩ := dash.display
  obtain ⟨L₀,u⟩ := mem_atTop_sets.mp hs
  have pc := dash.scan.metal.complete
  obtain ⟨s,sub,fin,w⟩ := (model d ⟨_,pc⟩).toView.lamps pc hz L₀

  have eq : tests ℚ d L.C = fun t => (tickVertex d L t).h :=
    funext fun _ => (Strict.enh_h _).symm
  rw [eq] at w
  refine ⟨fun _ => dash.bounded _, fun X b => h.strongSeq_comp.mp (w.detects fin ?_),
    fun X b => ?_⟩
  · intro i m
    rw [← DGCat.Obj.comp_assoc]
    exact b ⟨i,u _ (sub m)⟩
  · rw [← P.mass_eq_zero_iff,← h.mass,Price.mass_eq_zero_iff]
    exact w.zero fun i m => b ⟨i,u _ (sub m)⟩

end Light
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
