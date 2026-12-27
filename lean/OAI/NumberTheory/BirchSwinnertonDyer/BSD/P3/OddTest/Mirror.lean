module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Plain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial.Rigging
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Enter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Disc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Vertical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ESESBand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Frame

/-!
# Kummer, Tate and comparison of depth

At each root cutoff the comparison slot on Laurent variables. Leaf inflation treated separately.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Raw Recovery P4 _root_.CategoryTheory CategoryTheory

variable {C : Context}

open Wide

namespace At

open SharedCat Subobject Limits

variable {X Y : Band (Actual C)} (f : X ⟶ Y) (h : f.Fits 1)

lemma reflect (strict : ∀ d k, Mono (f.app (h.refl d) (h.refl k))) (k : ℝ) :
    pull f.mapL (Y.depth k) ≤ X.depth k := by
  rw [← inf_top_eq (pull ..)]
  have tot : (⨆ d, (X.depth ∘ OrderDual.ofDual) d) = ⊤ := X.iSup_depth
  rw [← tot, inf_iSup_of_monotone X.depth_anti.dual_left]
  apply iSup_le
  intro d
  let d' := OrderDual.ofDual d
  change _ ⊓ X.depth d' ≤ _
  rw [inf_comm,X.depth_eq_image,← push_pull,push_le_iff_le_pull,← pull_comp,
    f.jetι_mapL (h.refl d'),pull_comp,Y.pull_depth,X.pull_depth,← kernel_comp,
    f.mapJ_π (h.refl d') (h.refl k),kernel_comp,kernel_eq_bot_iff.mpr (strict ..),pull_bot]

lemma strict_mono (r : ∀ k, pull f.mapL (Y.depth k) ≤ X.depth k) :
    Mono f.mapL := by
  rw [←kernel_eq_bot_iff]
  apply le_bot_iff.mp
  rw [← X.iInf_depth]
  exact le_iInf fun k => (by rw [← pull_bot]; exact pull_mono _ bot_le : kernelSubobject f.mapL ≤
      pull f.mapL (Y.depth k)).trans (r k)

end At

namespace Trial

abbrev System (C : Context) := Wide (Place ℚ) (Actual C)

variable {X Y Z : System C}

abbrev onL (v : Place ℚ) (f : X ⟶ Y) := (f.localMap v).mapL

@[reassoc] lemma onL_comp (v) (f : X ⟶ Y) (g : Y ⟶ Z) :
    onL v f ≫ onL v g = onL v (f ≫ g) := by
  rw [onL,onL,← Band.Hom.mapL_comp,← Hom.localMap_comp]

lemma onL_id (v) : onL v (𝟙 X) = 𝟙 _ := by
  rw [onL,Hom.localMap_id,Band.Hom.mapL_id]

variable {U : Actual C} {k : ℝ}

/-- A lossless comparison in the forward direction; the reverse fee
supported on S-finite only. -/
structure Portal (T : Trial C) (X Y : System C) where
  api : X ≅ Y
  forward : api.hom.Fits 1
  fee : Pole (Place ℚ)
  supported : Supported T.region fee
  arch_zero : fee arch = 0
  back : api.inv.Fits (Fee.shift fee)

namespace Portal

variable {T : Trial C} (P : T.Portal X Y)

abbrev comp (Q : T.Portal Y Z) : T.Portal X Z where
  api := P.api ≪≫ Q.api
  forward := by
    have h := P.forward.comp Q.forward
    rw [one_mul] at h
    exact h
  fee := P.fee + Q.fee
  supported v hv := by rw [Finsupp.add_apply,P.supported v hv,Q.supported v hv,add_zero]
  arch_zero := by rw [Finsupp.add_apply,P.arch_zero,Q.arch_zero,add_zero]
  back := by
    rw [Fee.shift_add]
    exact Q.back.comp P.back

abbrev far (v) := onL v P.api.hom

lemma far_comp (Q : T.Portal Y Z) (v) : (P.comp Q).far v = P.far v ≫ Q.far v :=
  (onL_comp ..).symm

lemma far_iso (v) : IsIso (P.far v) := by
  unfold far
  refine ⟨onL v P.api.inv,?_,?_⟩ <;> rw [onL_comp] <;> simp only [Iso.hom_inv_id,Iso.inv_hom_id,onL_id]

lemma pass {v x} (h : At (X.band v) k (U := U) x) :
    At (Y.band v) k (x ≫ P.far v) :=
  h.map ((P.forward v).refl _)

lemma return_fee {v} {x : U ⟶ (X.band v).L} (h : At (Y.band v) k (x ≫ P.far v)) :
    At (X.band v) (k - P.fee v) x := by
  have a : (P.api.inv.localMap v).Allows k (k - P.fee v) :=
    (P.back v).allows (by change _ ≤ -(-k + P.fee v); linarith)
  have hh := h.map a
  rwa [far, Category.assoc,onL_comp,Iso.hom_inv_id,onL_id,Category.comp_id] at hh

lemma far_arch (x : U ⟶ (X.band arch).L) :
    At (Y.band arch) k (x ≫ P.far arch) ↔ At (X.band arch) k x :=
  ⟨fun h => by simpa only [P.arch_zero,sub_zero] using P.return_fee h, P.pass⟩

/-- Meromorphic comparison. -/
def across : X.M T.region ≅ Y.M T.region where
  hom := P.api.hom.mapM (P.api.hom.integral_of_fits _ P.forward (by simp))
  inv := P.api.inv.mapM (P.api.inv.integral_of_fits _ P.back (fun v hv => by
    change 0 + P.fee v ≤ _
    rw [P.supported v hv,add_zero]))
  hom_inv_id := by rw [Hom.mapM_mapM,Hom.congr_mapM P.api.hom_inv_id,Hom.mapM_id]
  inv_hom_id := by rw [Hom.mapM_mapM,Hom.congr_mapM P.api.inv_hom_id,Hom.mapM_id]

@[reassoc] lemma locate (v) :
    P.across.hom ≫ Y.loc T.region v = X.loc T.region v ≫ P.far v :=
  Hom.mapM_loc ..

lemma supported_single {w} (hw : w ∈ T.region) (d) :
    Supported T.region (Finsupp.single w d) :=
  fun _ hv => Finsupp.single_eq_of_ne (by rintro rfl; exact hv hw)

end Portal

namespace Measure

variable {T : Trial C} (m : T.Measure) (a : T.Arc) (A : Primary) (c : ℝ) (v : Place ℚ)

abbrev flat := T.D.wide a.val (A.obj.floe m.p m.n)
abbrev slab := T.D.deck a.val A c m.p m.n

abbrev expense : ℝ := Real.exp c * A.reserve m.p m.n

abbrev bend : m.flat a A ⟶ m.slab a A c :=
  T.D.portal a.val A c m.p m.n

lemma bend_fits : (m.bend a A c).Fits 1 :=
  T.D.portal_fits a.valid A c m.p m.n

abbrev glass := m.slab a T.P.A c
abbrev lamp := m.slab a T.P.K c

abbrev fix : T.raw m.M a ≅ m.flat a T.P.A where
  hom := T.D.coeff a.val m.stamp.zoom.hom
  inv := T.D.coeff a.val m.stamp.zoom.inv
  hom_inv_id := by rw [← Sheet.coeff_comp,Iso.hom_inv_id,Sheet.coeff_id]
  inv_hom_id := by rw [← Sheet.coeff_comp,Iso.inv_hom_id,Sheet.coeff_id]

abbrev mirror : T.Portal (T.raw m.M a) (m.glass a c) :=
  have : IsIso (m.bend a T.P.A c) := T.D.isIso_portal a.valid _ _ _ _
  { api := m.fix a ≪≫ asIso (m.bend a T.P.A c)
    forward := by
      have h := (T.D.coeff_fits a.val m.stamp.zoom.hom).comp (m.bend_fits a T.P.A c)
      rw [one_mul] at h
      exact h
    fee := Finsupp.single (.finite (ratPlace m.p)) (m.expense T.P.A c)
    supported := Portal.supported_single m.stamp.mem _
    arch_zero := by simp [arch]
    back := by
      have h := (T.D.portal_inv_fits a.valid T.P.A c m.p m.n).comp
        (T.D.coeff_fits a.val m.stamp.zoom.inv)
      rw [one_mul] at h
      exact h }

abbrev ferry : T.L m.B a v ⟶ ((m.lamp a c).band v).L :=
  onL v (m.bend a T.P.K c)

lemma mirror_far :
    (m.mirror a c).far v = (T.pipe a v).map m.stamp.zoom.hom ≫ onL v (m.bend a T.P.A c) :=
  (onL_comp v (m.fix a).hom (m.bend a T.P.A c)).symm

abbrev mark : m.glass a c ⟶ m.lamp a c :=
  T.D.deckMap a.val (A := T.P.A) (B := T.P.K) T.P.α c m.p m.n

@[reassoc] lemma mirror_mark :
    (m.mirror a c).far v ≫ onL v (m.mark a c) =
    T.mapL a v m.i ≫ m.ferry a c v := by
  have h : onL v (m.bend a T.P.A c) ≫ onL v (m.mark a c) =
      (T.pipe a v).map (T.P.α.floe m.p m.n) ≫ m.ferry a c v :=
    T.D.enter_map (T.chart a v) (A := T.P.A) (B := T.P.K) T.P.α c m.p m.n
      (fun _ _ h => h.elim)
  rw [mirror_far,Category.assoc,h,← Category.assoc,← Functor.map_comp,m.stamp.align]

lemma mark_strict (d : ℝ) :
    (((m.lamp a c).band v).depth d).pull (onL v (m.mark a c)) ≤ ((m.glass a c).band v).depth d := by
  let seq := Ribbon.primary_eses (T.D.valid a.valid) T.P.exact c
  apply At.reflect ((m.mark a c).localMap v) (seq.first.push _ _ _ v) _ d
  intro k l
  let s := seq.band (Ribbon.frame _ _) (Ribbon.frame _ _) (Ribbon.frame _ _) v k l
  let F := Pin.eval C m.p m.n
  refine mono_of_mono_fac (f := F.map s.r) (h := 𝟙 _) ?_
  let ea := Band.Hom.push_app F
    (((T.D.insert a.val T.P.A c).canFreeze C m.p m.n).band v)
    (((T.D.insert a.val T.P.K c).canFreeze C m.p m.n).band v)
    _ ((seq.first v).refl k) ((seq.first v).refl l)
  apply (congrArg (· ≫ F.map s.r) ea).trans
  rw [← Functor.map_comp,s.i_r]
  exact F.map_id _

lemma mark_mono : Mono (onL v (m.mark a c)) :=
  At.strict_mono _ (m.mark_strict a c v)

variable {a c} {b : T.Arc} {d : ℝ} (h : a ≤ b)
  (s : a.val.CanSwitch b.val c d)

include h in
private lemma turn :
    (Route.refl (T.atlas.L m.B v)).turn b.val.face a.val.root b.val.root =
      fun x => (T.P.K.obj.ice m.p m.n).spin (x b.val.root * (x a.val.root)⁻¹) := by
  funext x
  exact rational.laur_turn m.B v (h.1 a.val.root_mem) b.val.root_mem x

abbrev swing (_h : a ≤ b) (_s : a.val.CanSwitch b.val c d) :
    m.slab a A c ⟶ m.slab b A d :=
  T.D.deckRes T.D a.val b.val A c d m.p m.n

lemma swing_fits :
    (m.swing A h s).Fits (a.val.primaryFee b.val A) :=
  (Ribbon.primary_fits (T.D.valid a.valid) (T.D.valid b.valid) h le_rfl s A).push _ _ _

@[reassoc] lemma swing_K :
    m.ferry a c v ≫ onL v (m.swing T.P.K h s) =
    T.moveL m.B v h ≫ m.ferry b d v := by
  have q := (T.atlas.L m.B v).system_map rfl T.D
    (T.chart a v) (T.chart b v) (homOfLE (show T.chart a v ≤ T.chart b v from h))
  rw [m.turn v h] at q
  refine (Sheet.enter_switch_laur (a := T.chart a v) (b := T.chart b v)
    (le_refl T.D) h s T.P.K m.p m.n).trans ((Category.assoc ..).symm.trans ?_)
  exact congrArg (· ≫ m.ferry b d v) q.symm

lemma freeze_comp {D E F : Ribbon} (u : D.wide C ⟶ E.wide C) (w : E.wide C ⟶ F.wide C) :
    Ribbon.freezeMap m.p m.n (u ≫ w) =
    Ribbon.freezeMap m.p m.n u ≫ Ribbon.freezeMap m.p m.n w :=
  Hom.push_comp ..

lemma swing_mark :
    m.swing T.P.A h s ≫ m.mark b d = m.mark a c ≫ m.swing T.P.K h s := by
  unfold swing mark Sheet.deckRes Sheet.deckMap
  rw [← freeze_comp,← freeze_comp]
  exact congrArg (Ribbon.freezeMap m.p m.n)
    (Ribbon.Link.naturality
      (Ribbon.primary_link (T.D.valid a.valid) (T.D.valid b.valid) h le_rfl s T.P.A)
      (Ribbon.primary_link (T.D.valid a.valid) (T.D.valid b.valid) h le_rfl s T.P.K)
      (Ribbon.primary_has (T.D.valid a.valid) T.P.α c)
      (Ribbon.primary_has (T.D.valid b.valid) T.P.α d) HEq.rfl)

@[reassoc] lemma swing_A :
    (m.mirror a c).far v ≫ onL v (m.swing T.P.A h s) =
    T.moveL m.M v h ≫ (m.mirror b d).far v := by
  have := m.mark_mono b d v
  rw [← cancel_mono (onL v (m.mark b d)), Category.assoc, onL_comp, swing_mark,
    ← onL_comp, ← Category.assoc, mirror_mark, Category.assoc, swing_K,
    Category.assoc (T.moveL _ _ _), mirror_mark, T.move_mapL_assoc]

lemma strict {x : U ⟶ T.L m.M a v}
    (hx : At ((m.lamp a c).band v) k
      ((x ≫ T.mapL a v m.i) ≫ m.ferry a c v)) :
    At ((m.glass a c).band v) k (x ≫ (m.mirror a c).far v) := by
  rw [Category.assoc,← mirror_mark,← Category.assoc,At.iff_image,
    Subobject.image_comp,Subobject.push_le_iff_le_pull] at hx
  exact At.iff_image.mpr (hx.trans (m.mark_strict ..))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial.Measure
