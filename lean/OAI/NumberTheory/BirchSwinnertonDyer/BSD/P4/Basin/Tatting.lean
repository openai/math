module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Plying


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat P3.Stars Shore Rect

variable (B : Basin)
variable {C : Type*} [Category* C] [Abelian C] (J : Air B.R ⥤ C) [J.Additive]
variable {p : Site} {Y Z : Primary} (y : p.Admits Y) (z : p.Admits Z)
variable (s : B.Rim) {k l i j : ℝ}

open Spindle Category

/-! ### Archimedean completion -/

abbrev archLoop (k l : ℝ) :
    (rat B.R).obj ((B.yarn y s).port.B.B k l) ≅
      (B.back.perform y).band (B.play p s) p.arch k l :=
  (rat B.R).mapIso (asIso ((B.yarn y s).port.betaBand 0 k l)).symm ≪≫
    B.yarnDoor y s 0 p.arch k l

lemma loop_beta (c k l) :
    (rat B.R).map ((B.yarn y s).port.betaBand c k l) ≫ (B.archLoop y s k l).hom =
      (B.yarnDoor y s c p.arch k l).hom :=
  B.rat_beta_door y s c k l


lemma loop_tr (a : i ≤ k) (b : j ≤ l) :
    (B.archLoop y s k l).hom ≫ (B.back.perform y).scroll le_rfl p.arch k l i j =
      (rat B.R).map ((B.yarn y s).port.B.tr a b) ≫ (B.archLoop y s i j).hom := by
  have h : (B.yarn y s).port.betaBand 0 k l ≫ (B.yarn y s).port.B.tr a b =
      (B.yarnBand y s 0 p.arch).tr a b ≫ (B.yarn y s).port.betaBand 0 i j := by
    unfold Tide.Port.betaBand
    rw [Wide.Band.Hom.app_tr,Wide.Band.Hom.tr_app]
  rw [← cancel_epi ((rat B.R).map ((B.yarn y s).port.betaBand 0 k l)),
      ← assoc, loop_beta, door_scroll, ← Functor.map_comp_assoc _ _ ((B.yarn y s).port.B.tr a b),
      h, Functor.map_comp_assoc,loop_beta]

abbrev archTurn (k l : ℝ) :
    (shaft J).obj ((heart B.R).obj ((B.yarn y s).port.B.B k l)) ≅
      (B.portBand J y s p.arch).B k l :=
  (B.ash J).mapIso (B.archLoop y s k l)

def archSpool : Spool (B.yarn y s) J (B.portBand J y s p.arch) where
  go k l := B.archTurn J y s k l
  square {_ _ _ _} hi hj := by
    have h := congrArg (B.ash J).map (B.loop_tr y s hi hj)
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h

lemma beta_loop_ip (c k l : ℝ) :
    (B.yarnA J).map ((B.yarn y s).port.betaBand c k l) ≫
      IP.const.map (B.archTurn J y s k l).hom =
    (B.doorAt J y s c p.arch k l).hom := by
  have h := congrArg (B.yarnAQ J).map (B.loop_beta y s c k l)
  rw [Functor.map_comp] at h
  have e := B.yarnAQ_payQ J ((B.yarn y s).port.betaBand c k l)
  exact ((e.symm =≫ _).trans h)


@[instance_reducible]
def archTwist :
    (weft B J Y).obj s ⟶ (B.portBand J y s p.arch).laur :=
  (B.archSpool J y s).thread.pool

lemma arch_ses : IsSES ((hush B J Y).app s) (B.archTwist J y s) := by
  exact (B.archSpool J y s).thread.ses

section
variable {U : Log.Raw B.R.A} (b : (heart B.R).obj U ⟶ (B.yarn y s).B)

lemma arch_lands (c : ℝ) (k : ℤ)
    (e : b ≫ shade (B.yarn y s) k = b)
    (m : ∀ l : ℤ, U ⟶ (B.yarnBand y s c p.arch).B k l)
    (w : ∀ l : ℤ, b ≫ window (B.yarn y s) k l =
      (heart B.R).map (m l ≫ (B.yarn y s).port.betaBand c k l))
    (x : (B.yarnA J).obj U ⟶ (weft B J Y).obj s)
    (xb : x ≫ (B.tassel J y).app s = (B.strandJ J).map b)
    (t : (B.yarnA J).obj U ⟶ (B.portBand J y s p.arch).tail k)
    (tw : ∀ l : ℤ, t ≫ (B.portBand J y s p.arch).tailπ k l =
      (B.yarnA J).map (m l) ≫ (B.doorAt J y s c p.arch k l).hom) :
    x ≫ B.archTwist J y s = t ≫ (B.portBand J y s p.arch).tailι k := by
  obtain ⟨u,a,h⟩ := (B.archSpool J y s).lands b e t (fun l => by
    rw [w]
    change _ = (B.yarnA J).map (m l ≫ (B.yarn y s).port.betaBand c k l) ≫
      IP.const.map (B.archTurn J y s k l).hom
    rw [Functor.map_comp_assoc, beta_loop_ip]
    exact tw l)
  have eq : x = u := (cancel_mono ((B.tassel J y).app s)).mp (xb.trans a.symm)
  rw [eq]
  exact h

lemma arch_mark_int (a : (B.baseArch y s).Local U) (h : B.Anchors y s b a)
    (k : ℤ) (ha : a.Depth k) :
    ∃ x : (B.yarnA J).obj U ⟶ (weft B J Y).obj s,
      x ≫ (B.tassel J y).app s = (B.strandJ J).map b ∧
      ∀ t : (B.yarnA J).obj U ⟶ (B.portBand J y s p.arch).tail k,
        (∀ l : ℝ, t ≫ (B.portBand J y s p.arch).tailπ k l =
          (B.yarnA J).map (a.app ha l) ≫ B.porchArch J y s k l) →
        x ≫ B.archTwist J y s = t ≫ (B.portBand J y s p.arch).tailι k := by
  let d := (((B.yarn y s).frame 0).band arch).coords
  have hz := d.col_allows.mpr ha
  have e : b.mat = (d.col a ≫ (B.yarn y s).betaLA 0).mat :=
    h.trans (congrArg Depth.DSeq.Hom.mat
      (Wide.Band.Hom.col_laurent _ d _ a)).symm
  have sh := Spool.shade_of_allows b 0 _ _ hz e
  have shr := ((B.strandJ J).map_comp ..).symm.trans (congrArg _ sh)
  obtain ⟨x,xb⟩ := see_exists (B.yarn y s) J _ shr
  exact ⟨x, xb, fun t tw => B.arch_lands J y s b 0 k sh (fun l => a.app ha l)
    (fun l => Spool.window_of_allows b 0 _ _ hz e l _ (d.col_proj ha l))
    x xb t (fun _ => tw _)⟩

lemma arch_mark (a : (B.baseArch y s).Local U) (h : B.Anchors y s b a) (ha : a.Depth 0) :
    ∃ x : (B.yarnA J).obj U ⟶ (weft B J Y).obj s,
      x ≫ (B.tassel J y).app s = (B.strandJ J).map b ∧
      ∀ n z, B.Strung J y s a ha n z →
        x ≫ B.archTwist J y s = z ≫ B.portProj J y s p.arch := by
  have m := B.arch_mark_int J y s b a h 0
  rw [Int.cast_zero] at m
  obtain ⟨x,e,w⟩ := m ha
  refine ⟨x,e,fun n z f => ?_⟩
  obtain ⟨t,r,g⟩ := f.arch
  exact (w t g).trans r

end


lemma arch_GL :
    (B.fringeLift J y).app s ≫ B.archTwist J y s = B.yarnGL J y s p.arch := by
  refine B.rimEnter_ext J y fun {c a} h => ?_
  rw [← assoc]
  have hk := Int.floor_le (-a p.arch)
  have hk' := yarnDepth hk
  rw [← tail_yarnGL _ _ _ p.arch _ hk]
  refine B.arch_lands J y s (B.yarnColumn y h) c _ (B.column_shade y h hk') _
    (B.column_window y h hk') _ ?_ _ (fun _ => B.tail_door J y p.arch h hk _)
  rw [assoc,fringeLift_enter]


instance mono_fringeLift : Mono ((B.fringeLift J y).app s) := by
  have : Mono (B.yarnGL J y s p.arch) :=
    inferInstanceAs (Mono (((B.raw J y).glv p.arch).app _))
  exact mono_of_mono_fac (B.arch_GL J y s)

instance mono_ply : Mono ((B.ply J y).app s) := by
  have e : (B.ply J y).app s ≫ (B.rimI J y).app s =
      (B.fringeLift J y).app s ≫ (B.tassel J y).app s := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app,fringeLift_tassel]
  exact mono_of_mono_fac e


/-! ### Finite place -/

open Wide

variable (q : p.S)

abbrev bankTurn (k l) :
    (B.bankBand J y s q).B k l ≅ (B.portBand J y s (pierPlace p q)).B k l :=
  (B.ash J).mapIso (B.yarnDoor y s 0 (pierPlace p q) k l)

lemma bankTurn_tr (a : i ≤ k) (b : j ≤ l) :
    (B.bankBand J y s q).tr a b ≫ (B.bankTurn J y s q i j).hom =
      (B.bankTurn J y s q k l).hom ≫ (B.portBand J y s (pierPlace p q)).tr a b := by
  have h := congrArg (B.ash J).map (B.door_scroll y s 0 (pierPlace p q) a b)
  rw [Functor.map_comp,Functor.map_comp] at h
  exact h.symm

def bankLoop : B.bankBand J y s q ⟶ B.portBand J y s (pierPlace p q) :=
  (Band.Rep.strict _ (B.bankTurn_tr J y s q)).hom

lemma bankLoop_fits : (B.bankLoop J y s q).Fits 1 :=
  Band.Rep.strict_fits _ _

lemma bankLoop_app (k l) :
    (B.bankLoop J y s q).app ((B.bankLoop_fits J y s q).refl k)
      ((B.bankLoop_fits J y s q).refl l) =
      (B.bankTurn J y s q k l).hom :=
  Band.Rep.strict_app ..

instance : IsIso (B.bankLoop J y s q) :=
  Band.Hom.StrictIso.isIso ⟨B.bankLoop_fits J y s q,
    fun k l => by rw [bankLoop_app]; infer_instance⟩

@[instance_reducible]
def bankTwist :
    (B.bankBand J y s q).laur ≅ (B.portBand J y s (pierPlace p q)).laur :=
  (Band.laurFunctor C).mapIso (asIso (B.bankLoop J y s q))

lemma bank_lands {U} (t : U ⟶ (B.bankBand J y s q).tail k)
    (v : U ⟶ (B.portBand J y s (pierPlace p q)).tail k)
    (tw : ∀ l, v ≫ (B.portBand J y s (pierPlace p q)).tailπ k l =
      (t ≫ (B.bankBand J y s q).tailπ k l) ≫ IP.const.map (B.bankTurn J y s q k l).hom) :
    (t ≫ (B.bankBand J y s q).tailι k) ≫ (B.bankTwist J y s q).hom =
      v ≫ (B.portBand J y s (pierPlace p q)).tailι k := by
  have a := (B.bankLoop_fits J y s q).refl
  have h : t ≫ (B.bankLoop J y s q).tailMap (a k) = v := by
    refine Band.tail_ext _ fun l => ?_
    rw [assoc,Band.Hom.tailMap_π _ _ (a l),bankLoop_app,tw,assoc]
  change (_ ≫ _) ≫ (B.bankLoop J y s q).laurMap = _
  rw [assoc,Band.Hom.tailι_map _ (a k), ← assoc,h]

lemma bank_mark {U} (a : (B.baseArch y s).Local U) (ha : a.Depth 0)
    {n z} (h : B.Strung J y s a ha n z) :
    n ≫ B.bankProj J y s q ≫ (B.bankTwist J y s q).hom =
      z ≫ B.portProj J y s (pierPlace p q) := by
  obtain ⟨read,⟨t,te,tr⟩,v,ve,vr⟩ := h.finite q
  rw [← ve, ← assoc, ← te]
  refine B.bank_lands J y s q _ _ fun l => ?_
  rw [vr,tr]
  rfl

lemma bend_turn (c k l) :
    (mist (Air.lee J)).map ((B.yarn y s).bendBand c q.1 k l) ≫
      IP.const.map (B.bankTurn J y s q k l).hom =
    (B.doorAt J y s c (pierPlace p q) k l).hom := by
  have h := congrArg (B.yarnAQ J).map (B.drift_door y s q c k l)
  rw [Functor.map_comp] at h
  rw [bendBand]
  unfold passage
  erw [id_comp]
  exact h

section
variable {s} {c : ℝ} {a : PVec p.cfg} (h : B.paid p s c a)

abbrev yarnEmbed : (heart _).obj (B.yarnE y s c a) ⟶ (B.yarn y s).Γ c (prolong a) :=
  (B.yarn y s).embed c _ (B.yarn_high y h) (.refl _)

variable (hk : k ≤ -prolong a (.finite q))

lemma embed_piece (l) :
    (B.strandJ J).map (B.yarnEmbed y h) ≫ (B.yarn y s).piece (Air.lee J) c (prolong a) q l hk =
      (B.yarnA J).map (((B.yarn y s).X c).read (.finite q) l (B.yarn_high y h) hk) ≫
      (mist (Air.lee J)).map ((B.yarn y s).bendBand c q k l) := by
  unfold piece Shore.lip
  rw [Functor.map_comp]
  erw [← (B.strandJ J).map_comp_assoc (B.yarnEmbed y h)
    ((B.yarn y s).residue c _ q l hk), yarnEmbed, embed_residue]
  rfl

abbrev bankTail :
    (B.yarnA J).obj (B.yarnE y s c a) ⟶ (B.bankBand J y s q).tail k :=
  (B.strandJ J).map (B.yarnEmbed y h) ≫
    (B.yarn y s).strand (Air.lee J) c (prolong a) q hk

lemma bankTail_mer :
    B.rimEmbed J y h ≫ (B.rimJ J y).app s ≫ B.bankProj J y s q =
    B.bankTail J y q h hk ≫ (B.bankBand J y s q).tailι k := by
  have r : (B.rimJ J y).app s ≫ B.bankProj J y s q =
      (B.yarn y s).merLocal (Air.lee J) p.S q := by
    exact Restrict.toBank_π (Air.lee J) p.S ((B.coast y).obj s) q
  rw [r,rimEmbed,bankTail]
  erw [assoc,ι_merLocal (Air.lee J) (B.yarn y s) c _ hk,assoc]

lemma bankTail_door (kh : k ≤ -a (pierPlace p q)) (l) :
    (B.bankTail J y q h (yarnDepth kh) ≫ (B.bankBand J y s q).tailπ k l) ≫
      IP.const.map (B.bankTurn J y s q k l).hom =
    B.yarnTail J y (pierPlace p q) h kh ≫ (B.portBand J y s (pierPlace p q)).tailπ k l := by
  rw [tail_door,bankTail]
  rw [assoc _ (strand ..)]
  rw [strand_π]
  refine (B.embed_piece J y q h (yarnDepth kh) l =≫ IP.const.map (B.bankTurn J y s q k l).hom).trans ?_
  erw [assoc]
  exact _ ≫= B.bend_turn J y s q c k l

end

lemma bank_GL :
    ((B.ply J y).app s ≫ (B.rimJ J y).app s ≫ B.bankProj J y s q) ≫
      (B.bankTwist J y s q).hom =
    B.yarnGL J y s (pierPlace p q) := by
  refine B.rimEnter_ext J y fun {c a} h => ?_
  have hk := le_refl (-a (pierPlace p q))
  rw [← assoc, ← assoc, enter_ply, bankTail_mer _ _ _ _ _ (yarnDepth hk),
      ← tail_yarnGL _ _ _ _ _ hk]
  exact B.bank_lands J y s q _ _ (fun l => (B.bankTail_door J y q h hk l).symm)


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
