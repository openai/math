module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.Full
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.PaneSteady


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category _root_.HomologicalComplex HomologicalComplex
open SharedCat P3.Stars Opposite

attribute [local instance_reducible] Tunnel.id
  IP.const PIP.const PIP.ofPro

attribute [local instance] Abelian.hasFiniteBiproducts

universe v

variable {p : Cfg} {C : Type*} [Category.{v} C] [Abelian C]
  {I J : Finset ℝ}

lemma mono_test_inner {A B : PIP C} (f : A ⟶ B) (a : Pro.const.essImage A)
    (b : Pro.const.essImage B)
    (h : ∀ (W : Pro C) (u : PIP.ofPro.obj W ⟶ A), u ≫ f = 0 → u = 0) :
    Mono f := by
  obtain ⟨X,⟨e⟩⟩ := a
  obtain ⟨Y,⟨d⟩⟩ := b
  obtain ⟨g, hg⟩ := Pro.const.map_surjective (e.hom ≫ f ≫ d.inv)
  have eq : Pro.const.map g ≫ d.hom = e.hom ≫ f := by simp [hg]
  have : Mono g := by
    apply Preadditive.mono_of_cancel_zero
    intro T u w
    refine T.presentationIsColimit.hom_ext fun i ↦ ?_
    let t : Ind.yoneda.obj _ ⟶ T := T.presentationι i
    change t ≫ u = t ≫ 0
    apply Pro.const.map_injective
    rw [comp_zero, Pro.const.map_zero, ← cancel_mono e.hom, zero_comp]
    refine h _ _ ?_
    erw [assoc, ← eq, ← Pro.const.map_comp_assoc, assoc t, w,
      comp_zero, Pro.const.map_zero, zero_comp]
  rw [show f = e.inv ≫ Pro.const.map g ≫ d.hom by simp [eq]]
  infer_instance

open Filter

lemma Panel.residueπ_zero (P : Panel C) {W : Pro C} {a : ℝ}
    (f : PIP.ofPro.obj W ⟶ PIP.ofPro.obj (P.hat.obj a))
    (h : f ≫ Pro.const.map (P.residueπ a) = 0) :
    ∀ᶠ b in atTop, f ≫ PIP.ofPro.map (P.hat.jump a b) = 0 := by
  obtain ⟨g, e⟩ := Pro.const.map_surjective
    (show Pro.const.obj (Ind.yoneda.obj W) ⟶ Pro.const.obj (Ind.yoneda.obj (P.hat.obj a)) from f)
  have hg : g ≫ P.residueπ a = 0 := by
    apply Pro.const.map_injective
    rw [Functor.map_comp, e, Functor.map_zero]
    exact h
  obtain ⟨c,u,w⟩ := (Ind.stage_zero_iff P.residueColimit (i := a) g).mp hg
  have w' : f ≫ PIP.ofPro.map (P.hat.jump a c) = 0 := by
    erw [← e, ← Pro.const.map_comp, w, Pro.const.map_zero]
  filter_upwards [eventually_ge_atTop c] with b hb
  rw [← P.hat.jump_toss a hb, PIP.ofPro.map_comp, ← assoc, w', zero_comp]

namespace Valid
variable [fl : Flooring p] {X Y : Raw p C} (x : Valid X) {r : Rate p}

lemma F_steady (s : StableOn X r ↑J) (l : I ⊆ J) (m : 3 ≤ I.card)
    {n : ℤ} (hn : n+2 ≤ I.card) :
    Steady l n x.F :=
  have := x.FA_iso s n (by have := Finset.card_le_card l; omega)
  have := x.FA_iso (s.mono (Finset.coe_subset.mpr l)) n hn
  Holds.from' (x.A_steady s l m (by omega)) _ _ ((resH l n).naturality x.FA).symm

lemma R_steady (s : StableOn X r ↑J) (l : I ⊆ J) (m : 3 ≤ I.card)
    {n : ℤ} (hn : n+2 ≤ I.card) :
    Steady l n x.R :=
  steady_left x.R_F_Z n
    (x.F_steady s l m (by omega))
    (star_steady x.Z x.z_tests s l _ (by omega))
    (x.F_steady s l m hn)
    (star_steady x.Z x.z_tests s l _ hn)

/-! ## Full projection to a product tail -/

section

-- Any face, any clear probe.
variable {i : Finset ℝ}

lemma F_app_isPushout (i) :
    IsPushout (x.KR.app i) (x.KΓ.app i) (x.RF.app i) (x.ΓF.app i) :=
  x.F_square.map ((evaluation _ _).obj i)

variable (s : p.Plays) (hs : i ⊆ s.val.face) (a : ℝ) (ha : Clear p.level s a)

def fullProbe : x.F.obj i ⟶ PIP.ofPro.obj ((x.panel s).hat.obj a) :=
  (x.F_app_isPushout i).desc
    (x.probe s hs a ha ≫ Pro.const.map ((x.panel s).toHat a))
    (x.Γ.proj s hs ≫ (x.panel s).hatInc a)
    (by
      rw [x.KR_probe_assoc, KΓ, FaceLimit.map_app_proj_assoc]
      exact x.K.proj s hs ≫= ((x.panel s).germToHat_inc a).symm)

@[reassoc]
lemma RF_fullProbe : x.RF.app i ≫ x.fullProbe s hs a ha =
    x.probe s hs a ha ≫ Pro.const.map ((x.panel s).toHat a) :=
  IsPushout.inl_desc ..

@[reassoc]
lemma ΓF_fullProbe : x.ΓF.app i ≫ x.fullProbe s hs a ha =
    x.Γ.proj s hs ≫ (x.panel s).hatInc a :=
  IsPushout.inr_desc ..

@[reassoc]
lemma FZ_proj : x.FZ.app i ≫ x.Z.proj s hs =
    x.fullProbe s hs a ha ≫ Pro.const.map ((x.panel s).residueπ a) := by
  apply (x.F_app_isPushout i).hom_ext
  · rw [← assoc, (x.R_F_Z.app i).zero, zero_comp, RF_fullProbe_assoc,
      ← Pro.const.map_comp, ((x.panel s).residue_ses a).zero, Functor.map_zero, comp_zero]
  · rw [← assoc, ← NatTrans.comp_app, x.ΓF_FZ, ΓZ, FaceLimit.map_app_proj, ΓF_fullProbe_assoc]
    exact x.Γ.proj s hs ≫= (x.panel s).hatToResidue_eq a

@[reassoc]
lemma fullProbe_get {B} (g : Gen s B)
    (le : a ≤ (B.slab s.val.root).lo) hi :
    x.fullProbe s hs a ha ≫ PIP.ofPro.map ((x.panel s).hat.get le) =
      x.FA.app i ≫ x.cell B hi (hs.trans g.face.le) ≫ PIP.const.map (X.sight.skim g) := by
  apply (x.F_app_isPushout i).hom_ext
  · rw [RF_fullProbe_assoc, ← assoc (x.RF.app i), ← NatTrans.comp_app, x.RF_FA,
      ← x.ra_eq, ← x.probe_get g ha le hi hs]
    erw [← Pro.const.map_comp, (x.panel s).toHat_get]
  · rw [ΓF_fullProbe_assoc, (x.panel s).hatInc_get, comp_zero, ← assoc,
      (x.Γ_F_A.app i).zero, zero_comp]

end

/-! ## First cohomology of F detected in Z

Test a cycle by its singleton components, projecting into
product tails starting arbitrarily late. Each fixed sufficiently late start
detects, via projecting further to a long pane.
-/

abbrev solo (j : J) : Faces J :=
  ⟨{j.1}, Finset.singleton_subset_iff.mpr j.2, Finset.singleton_nonempty _⟩

def high (j : J) (b : ℝ) :
    ((co J).obj x.F).cycles 1 ⟶ PIP.ofPro.obj ((x.panel (p.single j)).hat.obj b) :=
  ((co J).obj x.F).iCycles 1 ≫ faceCochain.π 0 J x.F 1 (solo j) ≫
    x.fullProbe (p.single j) le_rfl _ (p.clear j) ≫
    PIP.ofPro.map ((x.panel (p.single j)).hat.jump _ b)

lemma high_residue (j : J) (b : ℝ) :
    x.high j b ≫ Pro.const.map ((x.panel (p.single j)).residueπ b) =
      cyclesMap ((co J).map x.FZ) 1 ≫
      ((co J).obj x.Z.diagram).iCycles 1 ≫ faceCochain.π 0 J x.Z.diagram 1 (solo j) ≫
        x.Z.proj (p.single j) le_rfl := by
  rw [high, assoc, assoc, assoc, cyclesMap_i_assoc]
  refine ((co J).obj x.F).iCycles 1 ≫= Eq.symm ?_
  refine (faceCochain.map_π_assoc 0 J x.FZ 1 (solo j) _).trans ?_
  refine faceCochain.π 0 J x.F 1 (solo j) ≫= ?_
  refine (x.FZ_proj _ _ _ (p.clear j)).trans ?_
  refine x.fullProbe (p.single j) _ _ (p.clear j) ≫= Eq.symm ?_
  exact (Pro.const.map_comp _ _).symm.trans
    (congrArg _ ((x.panel (p.single j)).jump_residueπ ..))

lemma high_next (j : J) {a b : ℝ} (ab : a ≤ b) :
    x.high j a ≫ PIP.ofPro.map ((x.panel (p.single j)).hat.jump a b) = x.high j b := by
  unfold high
  rw [assoc, assoc, assoc, ← PIP.ofPro.map_comp, (x.panel (p.single j)).hat.jump_toss _ ab]

variable {U : Slabs}

def highPane (J) (a : p.level ≤ U.lo) :
    (co J).obj x.F ⟶ x.pnCo J U :=
  (co J).map x.FA ≫ x.pnπ J a

lemma high_band (j : J) (a : p.level ≤ U.lo) {b : ℝ} (l : b ≤ (U j).lo) :
    x.high j b ≫ PIP.ofPro.map ((x.panel (p.single j)).hat.get (I := U j) l) =
      cyclesMap (x.highPane J a) 1 ≫ (x.pnCo J U).iCycles 1 ≫
        (simplex J).π (x.paneD J U) 1 (solo j) ≫
        PIP.const.map (X.sight.skim (p.gen j rfl)) := by
  unfold high highPane pnπ
  rw [assoc, assoc, assoc, ← PIP.ofPro.map_comp, Panel.Roll.jump_get _ _ (a j),
    cyclesMap_i_assoc, comp_f_assoc]

  refine ((co J).obj x.F).iCycles 1 ≫= Eq.symm ?_
  refine ((((co J).map x.FA).f 1) ≫= Cell.cochainMap_π_assoc ..).trans ?_
  refine (faceCochain.map_π_assoc _ _ _ _ _ _).trans ?_
  exact faceCochain.π 0 J x.F 1 (solo j) ≫=
    (x.fullProbe_get _ _ _ _ (p.gen j (B := U.plate _ (solo j).2.2) rfl) (a j) (fun i _ ↦ a i)).symm

attribute [local instance_reducible] paneD SightLaw.pane

/-- Cycles detected in each late tail product. -/
lemma high_detects (s : StableOn X r ↑J) (m : 3 ≤ J.card)
    {S : PIP C} (u : S ⟶ ((co J).obj x.F).cycles 1) {b : ℝ}
    (hb : p.cap ≤ b)
    (h : ∀ j : J, u ≫ x.high j b = 0) :
    u = 0 := by
  obtain ⟨v,vlong,he⟩ := p.exists_long b
  let U := v.flat
  have hu : p.Broad U := fun _ ↦ vlong
  have a : p.level ≤ U.lo := fun i ↦ (p.level_le i).trans (hb.trans he.ge)
  have : IsIso (homologyMap (x.highPane J a) 1) := by
    have := x.pn_quasi s m (n := 1) (by omega) hu a
    have : IsIso (homologyMap ((co J).map x.FA) 1) := x.FA_iso s _ (by omega)
    rw [highPane, homologyMap_comp]
    infer_instance
  have z : u ≫ cyclesMap (x.highPane J a) 1 = 0 := by
    rw [← cancel_mono ((x.pnCo J U).iCycles 1), zero_comp]
    refine (simplex J).π_ext (x.paneD J U) fun f hf => ?_
    have n : f.1.card = 1 := by exact_mod_cast show (f.1.card : ℤ) = 1 from hf
    obtain ⟨j,rfl⟩ : ∃ j, f = solo j :=
      let ⟨i,e⟩ := Finset.card_eq_one.mp n
      ⟨⟨i,f.2.1 (e.symm ▸ Finset.mem_singleton_self _)⟩, Subtype.ext e⟩

    have g := p.gen j (B := U.plate _ (solo j).2.2) rfl
    have := x.sight.skim_single g rfl
    rw [zero_comp]
    refine (cancel_mono (PIP.const.map (X.sight.skim g))).mp ?_
    rw [zero_comp, assoc, assoc, assoc]
    have k := u ≫= (x.high_band j a he.ge)
    rw [← assoc, h, zero_comp] at k
    exact k.symm
  have := co_iso_π x.F J
  rw [← cancel_mono (((co J).obj x.F).homologyπ 1), zero_comp,
    ← cancel_mono (homologyMap (x.highPane J a) 1), zero_comp, assoc,
    homologyπ_naturality, ← assoc, z, zero_comp]

lemma H1FZ_mono (s : StableOn X r ↑J) (m : 3 ≤ J.card) :
    Mono ((coH J 1).map x.FZ) := by
  refine mono_test_inner _ (x.F_steady s le_rfl m (by omega)).const
    (star_steady x.Z x.z_tests s le_rfl 1 (by omega)).const ?_
  have := co_iso_π x.F J
  have := co_iso_π x.Z.diagram J
  intro W f h
  change PIP.ofPro.obj W ⟶ ((co J).obj x.F).homology 1 at f
  obtain ⟨u,rfl⟩ : ∃ u, u ≫ ((co J).obj x.F).homologyπ 1 = f :=
    ⟨f ≫ inv (((co J).obj x.F).homologyπ 1), by simp⟩
  have z : u ≫ cyclesMap ((co J).map x.FZ) 1 = 0 := by
    rw [← cancel_mono (((co J).obj x.Z.diagram).homologyπ 1), assoc, zero_comp,
      ← homologyπ_naturality, ← assoc]
    exact h

  have v : ∀ᶠ b in atTop, ∀ j : J, u ≫ x.high j b = 0 := by
    refine eventually_all.mpr fun j => ?_
    have e := Panel.residueπ_zero _ (u ≫ x.high j 0)
      (by rw [assoc, x.high_residue, ← assoc, z, zero_comp])
    filter_upwards [e, eventually_ge_atTop 0] with b k hb
    rw [← x.high_next j hb, ← assoc]
    exact k
  obtain ⟨b,k,l⟩ := ((eventually_ge_atTop p.cap).and v).exists
  rw [x.high_detects s m u k l]
  exact zero_comp

/-! ## Boundary -/

def δR (J : Finset ℝ) (n : ℤ) :
    (coH J n).obj x.Z.diagram ⟶ (coH J (n+1)).obj x.R :=
  (co_ses x.R_F_Z J).δ n

lemma δR_res (l : I ⊆ J) (n : ℤ) :
    x.δR J n ≫ (resH l (n+1)).app x.R = (resH l n).app x.Z.diagram ≫ x.δR I n :=
  resH_δ x.R_F_Z l n

variable (y : Valid Y) (f : X ⟶ Y)

def Γhom := x.Γ.map y.Γ (x.γhom y f)

omit fl in
@[reassoc]
lemma KΓ_Γhom : x.KΓ ≫ x.Γhom y f = x.Khom y f ≫ y.KΓ := by
  rw [KΓ, KΓ, Γhom, Khom_eq, ← FaceLimit.map_comp, ← FaceLimit.map_comp, x.khom_kγ]

omit fl in
lemma Γhom_ΓZ : x.Γhom y f ≫ y.ΓZ = x.ΓZ ≫ x.Zhom y f := by
  rw [ΓZ, ΓZ, Γhom, Zhom_eq, ← FaceLimit.map_comp, ← FaceLimit.map_comp, x.γhom_γz]

def Fhom : x.F ⟶ y.F :=
  x.F_square.desc (x.Rhom y f ≫ y.RF) (x.Γhom y f ≫ y.ΓF) (by
    rw [x.KΓ_Γhom_assoc, ← assoc, ← Khom_KR, assoc, y.F_square.w])

@[reassoc]
lemma RF_Fhom : x.RF ≫ x.Fhom y f = x.Rhom y f ≫ y.RF := IsPushout.inl_desc ..

@[reassoc]
lemma ΓF_Fhom : x.ΓF ≫ x.Fhom y f = x.Γhom y f ≫ y.ΓF := IsPushout.inr_desc ..

lemma Fhom_FZ : x.Fhom y f ≫ y.FZ = x.FZ ≫ x.Zhom y f := by
  apply x.F_square.hom_ext
  · rw [x.RF_Fhom_assoc, y.R_F_Z.zero, comp_zero, ← assoc, x.R_F_Z.zero, zero_comp]
  · rw [x.ΓF_Fhom_assoc, y.ΓF_FZ, x.ΓF_FZ_assoc, x.Γhom_ΓZ]

lemma δR_natural (J) (n : ℤ) :
    x.δR J n ≫ (coH J (n+1)).map (x.Rhom y f) =
      (coH J n).map (x.Zhom y f) ≫ y.δR J n :=
  ((co_ses x.R_F_Z J).δ_natural (co_ses y.R_F_Z J)
    _ ((co J).map (x.Fhom y f)) _
    (by rw [← Functor.map_comp, ← Functor.map_comp, x.RF_Fhom])
    (by rw [← Functor.map_comp, ← Functor.map_comp, x.Fhom_FZ]) n).symm

lemma δR_epi (s : StableOn X r ↑J) (n : ℤ) (hn : max 1 n + 2 ≤ J.card) :
    Epi (x.δR J n) := by
  let e := co_ses x.R_F_Z J
  refine (e.exact₁ n).epi_iff.mpr <| (e.exact₂ _).mono_iff.mp ?_
  have m : 3 ≤ J.card := by omega
  obtain h|h := eq_or_ne (n+1) 1
  · rw [h]
    exact x.H1FZ_mono s m
  · have := x.FA_mono s (n+1) (by omega)
    have z := (x.A_exact s m h (by omega)).isZero_homology
    exact (IsZero.of_mono ((coH J (n+1)).map x.FA) z).mono _

end Valid

/-! ## Also: local isomorphism behavior of Z -/

namespace Between

variable {D : Type*} [Category.{v} D] [Abelian D]
  {X : Raw p C} {Y : Raw p D} {x : Valid X} {y : Valid Y} (f : Between x y)

lemma hatMap_iso (s) (h : f.IsoOn s.val.face) (a) : IsIso (f.hatMap s a) :=
  iso_via_lim (isLimitOfPreserves f.t.pro ((x.panel s).hatLim a)) ((y.panel s).hatLim a)
    { app b := f.herePro (markStep s ⟨a,b.unop⟩)
      naturality {b c} i := f.t.basePro.up_square
        (f.hereTurn (Pass.self s
          (show (⟨a,b.unop⟩ : Slab) ≤ ⟨a,c.unop⟩ from ⟨le_rfl,i.unop.le⟩))) }
    (fun _ ↦ h.herePro _ rfl) (fun _ ↦ f.hatMap_get s le_rfl)

lemma zMap_iso (s) (h : f.IsoOn s.val.face) : IsIso (f.zMap.app s) := by
  refine iso_via_colim (isColimitOfPreserves f.t.ip (x.panel s).residueColimit)
    (y.panel s).residueColimit (f.upMap s) ?_ (f.residueπ_zMap s)
  intro a
  have := f.hatMap_iso s h a
  change IsIso (f.t.proIP.up (f.hatMap s a))
  infer_instance

lemma ZMap_iso (i) (h : f.IsoOn i) : IsIso (f.ZMap.app i) :=
  faceOverIP_iso x.Z y.Z f.t f.zMap i (fun s e ↦ f.zMap_iso s (e.symm ▸ h))

end Between

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
