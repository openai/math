module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Rescue

/-!
# Betti return on the pier
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}

open MixedCat
variable {q r t : ℝ} {a b : Caps}

open Docks

section
variable (X : Shore R) (q : ℝ) (a : Caps)

abbrev skyY := (cirrus R).obj (X.pierY q a)
abbrev skyΓ := (cirrus R).obj (X.Γ q a)
abbrev barHeight := (X.home (Raw.pack _) q a).H

lemma skyY_nonneg : (X.skyY q a).seq.toShape.Nonneg :=
  (X.home (Raw.pack _) q a).Y_nonneg

def rays : SumFrame (X.skyΓ q a) (X.skyY q a) X.skyB :=
  (X.portFrame q a).image (veil R)

lemma rays_inl : (X.rays q a).inl = (cirrus R).map (X.β q a) := rfl


def compactRays : SumFrame (X.Γ q a) (X.pierY q a) (X.LA q arch) where
  inl := (X.sea q).incl sky a arch_mem ≫ (X.skyIso q).hom
  inr := (X.sea q).sec sky a arch_mem ≫ (X.skyIso q).hom
  fst := (X.skyIso q).inv ≫ (X.sea q).ret sky a arch_mem
  snd := (X.skyIso q).inv ≫ (X.sea q).proj sky a arch_mem
  inl_fst := by simp
  inl_snd := by simp
  inr_fst := by simp
  inr_snd := by simp
  total := by
    simp only [Category.assoc,← Preadditive.comp_add]
    rw [← Category.assoc _ _ (X.skyIso q).hom,
        ← Category.assoc _ _ (X.skyIso q).hom,← Preadditive.add_comp]
    rw [Atlantic.total,Category.id_comp,Iso.inv_hom_id]

def prism : SumFrame (X.skyΓ q a) (X.skyY q a) (X.skyL q) :=
  (X.compactRays q a).image (cirrus R)


@[reassoc]
lemma prism_left : (X.prism q a).inl ≫ X.skyBeta q = (X.rays q a).inl := by
  rw [rays_inl,β,← Category.assoc]
  exact ((cirrus R).map_comp _ _).symm

private lemma secPass :
    let Q := X.home (Raw.pack _) q a
    (Q.sec ≫ ((X.X q).peel arch).hom) ≫ X.betaLA q ≫ (X.pass q).ret Q.toContent = 0 := by
  intro Q
  rw [Category.assoc,← Category.assoc _ (X.betaLA q)]
  change Q.sec ≫ (X.pass q).β.hom ≫ (X.pass q).β.inv ≫ Q.ret = 0
  simp

lemma prism_right_zero : (X.prism q a).inr ≫ X.skyBeta q ≫ (X.rays q a).fst = 0 := by
  have e : (raiseH R).map (X.compactRays q a).inr ≫ (raiseH R).map (X.beta q) ≫
      (X.pierBasis q a).fst = 0 := byLiteral (X.secPass q a)
  have k := congrArg ((haze R).map) e
  rw [Functor.map_comp,Functor.map_comp,Functor.map_zero] at k
  exact k

def spectrum : X.skyY q a ⟶ X.skyY q a :=
  (X.prism q a).inr ≫ X.skyBeta q ≫ (X.rays q a).snd


@[reassoc] lemma spectrum_sec : X.spectrum q a ≫ (X.rays q a).inr =
    (X.prism q a).inr ≫ X.skyBeta q := by
  let e := (X.prism q a).inr ≫ X.skyBeta q
  have h : e ≫ ((X.rays q a).fst ≫ (X.rays q a).inl +
    (X.rays q a).snd ≫ (X.rays q a).inr) = e := by rw [SumFrame.total,Category.comp_id]
  have z : e ≫ (X.rays q a).fst = 0 := by
    dsimp only [e]
    rw [Category.assoc, X.prism_right_zero]
  rw [Preadditive.comp_add,← Category.assoc,z,Limits.zero_comp,zero_add] at h
  simpa only [e,spectrum,Category.assoc] using h

@[reassoc] lemma proj_spectrum : (X.prism q a).snd ≫ X.spectrum q a =
    X.skyBeta q ≫ (X.rays q a).snd := by
  rw [spectrum,← Category.assoc,eq_sub_of_add_eq' (X.prism q a).total]
  simp [prism_left_assoc]

lemma rays_forward {m} (h : X.barHeight q a ≤ m) :
    Forward m m (X.rays q a).snd := by
  let Q := X.home (Raw.pack _) q a
  have e : ((X.pass q).proj Q.toContent).Allows m m :=
    ((X.pass q).bi.allows (by simp)).comp
      ((Q.proj_allows h).comp ((X.pass q).eta_allows _ h))
  change Forward m m ((haze R).map (X.pierBasis q a).snd)
  apply cirrus_forward
  dsimp only [pierBasis,Docks.Pass.Docked.frame,IsRMap.toHom]
  exact e

lemma prism_forward {m} (h : X.barHeight q a ≤ m) :
    Forward m m (X.prism q a).snd := by
  exact cirrus_forward _ (f:=(X.compactRays q a).snd)
    (((DSeq.σι_drop _ _).allows (by simp)).comp
      ((X.home (Raw.pack _) q a).proj_allows h))


end

namespace Fleet
variable {I : Type} {u : I → ℝ} {X : I → Shore R} {a : I → Caps}
variable (g : Fleet u X) (q : ℝ) (ma : TightPole u a)
include g ma

lemma barHeight : Poly u fun i => ((X i).barHeight q (a i) : ℝ) :=
  g.tight.home_H q (Raw.pack _) ma

lemma rays_snd : Bill u 1 fun i => ((X i).rays q (a i)).snd :=
  veil_bill (f:=fun i => ((X i).portFrame q (a i)).snd)
    (g.port_snd q ma).of_integral

lemma rays_inr : Bill u 1 fun i => ((X i).rays q (a i)).inr :=
  veil_bill (f:=fun i => ((X i).portFrame q (a i)).inr)
    (g.port_inr q ma).of_integral

lemma prism_inr : Bill u 1 fun i => ((X i).prism q (a i)).inr := by
  have h := g.docked (Raw.pack _) q ma
  have l := g.tame.betaLA_rwt (.const _ q)
  have m : ZeroLag _ .L u (fun i => (((X i).X q).peel arch).hom) :=
    .of_drop (.level h.s.target l.source (fun _ => DSeq.σπ_level _ _))
      (.const ..) (fun _ => DSeq.σπ_drop ..)
  change Bill u 1 (fun i => (cirrus R).map ((X i).compactRays q (a i)).inr)
  apply cirrus_bill
  dsimp only [compactRays,skyIso]
  simp only [MatSystem.mat_comp]
  have price := h.s.comp m
  simp only [ZeroLag,DSeq.mat_comp] at price
  exact price


lemma prism_snd : Bill u 1 fun i => ((X i).prism q (a i)).snd := by
  have h := g.docked (Raw.pack _) q ma
  have l := g.tame.betaLA_rwt (.const _ q)
  have m : ZeroLag _ .L u (fun i => (((X i).X q).peel arch).inv) :=
    .of_drop (.level l.source h.s.target (fun _ => DSeq.σι_level _ _))
      (.const ..) (fun _ => DSeq.σι_drop ..)
  change Bill u 1 (fun i => (cirrus R).map ((X i).compactRays q (a i)).snd)
  apply cirrus_bill
  dsimp only [compactRays,skyIso]
  simp only [MatSystem.mat_comp]
  have price := m.comp h.p
  simp only [ZeroLag,DSeq.mat_comp] at price
  exact price

lemma spectrum : Bill u 1 fun i => (X i).spectrum q (a i) :=
  (g.prism_inr q ma).comp ((Tame.skyBeta g.tame (.const _ q)).comp (g.rays_snd q ma))

end Fleet

namespace Chart

variable {X : Shore R}

/-- Return on compact streams. -/
structure See (A : X.Chart) (h : q ≤ r) (a : Caps) (m : ℤ)
    (g : X.skyY q a ⟶ X.skyY q a) : Prop where
  left : Through m (X.spectrum q a ≫ g) (𝟙 _)
  right {Z : Cloud R} (s : Z ⟶ X.skyY q a) :
    s ≫ (X.rays q a).inr ≫ A.row h = 0 →
    Through m (s ≫ g ≫ X.spectrum q a) s


variable {A : X.Chart} {h : q ≤ r} {m n : ℤ}

lemma See.mono {g} (w : See A h a m g) (l : n ≤ m) :
    See A h a n g := ⟨w.left.mono l,fun s e => (w.right s e).mono l⟩

lemma Rescue.see {f} (u : Rescue A h m f) (d : A.Azure)
    (l : X.barHeight q a ≤ m) :
    See A h a m ((X.rays q a).inr ≫ f ≫ (X.prism q a).snd) where
  left := by
    rw [spectrum_sec_assoc]
    have e := ((u.left d).post (X.prism_forward q a l)).pre (X.prism q a).inr
    rwa [Category.assoc (X.skyBeta q),Category.id_comp,SumFrame.inr_snd] at e
  right s p := by
    rw [Category.assoc _ _ (X.spectrum q a),Category.assoc f,proj_spectrum]
    have e := (u (s ≫ (X.rays q a).inr) (by rw [Category.assoc,p])).post (X.rays_forward q a l)
    simpa using e

end Chart

lemma Clear.see {I : Type} {u : I → ℝ} {X : I → Shore R} {p : ∀ i, (X i).QPilot}
    (d : Clear u p) {s} (ms : Poly u s) (h : ∀ i, q ≤ s i)
    {m} (mm : Short u s m) {a} (ma : TightPole u a) :
    ∃ (c : ℝ) (g : ∀ i, (X i).skyY q (a i) ⟶ (X i).skyY q (a i)),
      1 ≤ c ∧ Bill u (fun i => fee c (s i)) g ∧
      ∀ i, (p i).chart.See (h i) (a i) (m i) (g i) := by
  let n := fun i => max ((X i).barHeight q (a i)) (m i)
  have inv : Poly u fun i => (Real.exp (s i))⁻¹ :=
    (Poly.const _ (Real.exp q)⁻¹).of_le' fun i => by
      rw [abs_of_pos (by positivity)]
      simpa using one_div_le_one_div_of_le (Real.exp_pos _) (Real.exp_le_exp.mpr (h i))
  have dn : Short u s n := by
    refine ⟨fun i => (mm.nonneg i).trans (le_max_right ..),?_⟩
    refine (((d.fair.fleet.barHeight q ma).mul inv).max mm.poly).congr fun i => ?_
    rw [← div_eq_mul_inv,max_div_div_right (Real.exp_pos _).le,← Int.cast_max]
  obtain ⟨c,f,hc,mf,w⟩ := d.rescue ms h dn
  have k := moderate_fee ms c
  exact ⟨c,_,hc,
    ((d.fair.fleet.rays_inr q ma).up k).comp
      (mf.comp ((d.fair.fleet.prism_snd q ma).up k)),
    fun i => ((w i).see (d.point i).azure (le_max_left ..)).mono (le_max_right ..)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore
