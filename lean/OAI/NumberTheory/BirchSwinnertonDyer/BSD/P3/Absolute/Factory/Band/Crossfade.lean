module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Factory.Band.Recording
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Fog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ScalarStamp

/-!
# Calibrating the recordings at both boundaries

For regular jets, `concert` pushes the tide filtration cofinally
onto the depth filtration (`concert_mist`). This is stable when
reading widened regular jets back in a Laurent slot. Thus on
passing to all delays, the deep boundary and the bounded part
both match the formal slot.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute.Factory

open P2 Raw SharedCat Filter
open scoped Cut Classical FastTower

variable {C : P4.Context} {b : Cabin C} {p : Nat.Primes} {D E : Sheet C} {M : FAb}

open scoped FastRoll

variable {m : Mode} {a a' : Wheel C (m.node p)}

open Formal Subobject

namespace Band
variable (S : Band b p M)
section
variable {z : Spokes} (h : b.Covers D z)

lemma mute_π (l) :
    (S.mute (floor b p z) D z).push (S.B.π _ _ l) =
      S.soft ((floor b p z).stage l) D z := by
  simp only [mute,push_iSup]
  refine iSup_congr fun e => iSup_congr fun he => ?_
  have := S.sound.epi_π (P := floor b p z) ((tick_good b p D _).lower (internal he)) l
  rw [Ledger.ideal,← Subobject.image_comp,S.B.tr_π,image_comp_epi]
  rfl

lemma fog_push_lower (l : ℕ) :
    kernelSubobject ((tune p D z M).jetπ 0 l) ≤
      (S.B.fog _ _ l).push (S.concert h) := by
  have := S.concert_epi h
  have v := S.listen_prefix h le_rfl (over_top _) l (V := kernelSubobject (S.concert h ≫
    (tune p D z M).jetπ 0 l)) (by
      rw [← Category.assoc,kernel_comp (S.concert h ≫ _)]
      exact kernel_le_pull ..)
  rw [Ledger.res,Ledger.tr_id,push_id,← S.mute_π] at v
  rw [push_le_iff_le_pull,pull_push,← S.concert_kernel,kernel_comp] at v
  rw [← pull_le_pull_iff (S.concert h),pull_push,sup_comm,
    S.sound.fog_π (tick_good ..)]
  exact v
lemma feeds_mk {R A U : IP C} (f : A ⟶ R) [Mono f] (g : U ⟶ R) :
    Feeds f g ↔ imageSubobject g ≤ Subobject.mk f := by
  rw [image_le_iff,mk_factors_iff]
  rfl

lemma feeds_arrow {R A : IP C} (f : A ⟶ R) [Mono f] (V : Subobject R) :
    Feeds f V.arrow ↔ V ≤ Subobject.mk f := by
  rw [feeds_mk,image_arrow]

abbrev tags (D : Sheet C) (z : Spokes) (M : FAb) :=
  (desk C).per (D.wide z M)

/-- Tide tails complete exactly to depth tails. -/
lemma concert_laur :
    ((S.B.mist _ _).push
      ((incl C).map (S.concert h ≫ (tune p D z M).jetι 0))) =
    ((tags D z M).tag (.laur (v p))).ks := by
  apply eq_of_forall_le_iff
  intro V
  rw [(S.B.mist_cast _).iff,FTag.ks,← feeds_arrow,(tags D z M).laur_k]
  simp only [push_comp]
  conv_rhs => intro d; rw [feeds_arrow, ← imageSubobject_mono, ← fmap_image]
  let X := tune p D z M
  change _ ↔ ∀ d, V ≤ (X.depth d).fmap (incl C)
  constructor
  · intro w d
    obtain ⟨n,k⟩ := (S.eventually_cue h ⊤ d).exists
    refine (w n).trans (fmap_mono _ ?_)
    rw [push_le_iff_le_pull,X.pull_depth,push_le_iff_le_pull,← kernel_comp,
      S.sound.fog_π (tick_good ..), S.concert_π h k, kernel_comp]
    exact kernel_le_pull ..
  · intro w n
    refine (w n).trans (fmap_mono _ ?_)
    rw [← push_pull_of_le (f := X.jetι 0) (X.depth_anti (Nat.cast_nonneg n)),X.pull_depth]
    exact push_mono _ (S.fog_push_lower h n)
end

lemma concert_mist (h : b.Covers D a.val) :
    (S.B.mist _ _).push ((incl C).map (S.concert h ≫ grab D a M)) = (D.tag a M).ks := by
  cases m
  · rw [grab, Category.comp_id]
    apply eq_of_forall_le_iff
    intro V
    let X := tune p D a.val M
    let i := (incl C).map (X.jetι 0)
    rw [FTag.ks, ← feeds_arrow]
    change _ ↔ Feeds ((tags ..).tag (.jet (v p) 0)).ka _
    rw [(tags ..).jet_k,feeds_mk]
    change _ ↔ V.push i ≤ ((tags D a.val M).tag (.laur (v p))).ks
    rw [← S.concert_laur h, (incl C).map_comp,push_comp,push_le_push_iff]
  · exact S.concert_laur h

open P4

lemma grown_maps (D : Sheet C) (a : Wheel C (m.node p)) (n) (M : FAb) :
    ∃ g, ride (le_grown D a n) (le_refl a) M ≫ g = 𝟙 _ ∧
      ((grown D a n).tag a M).Maps (D.tag a M) ((incl C).map g) := by
  cases m
  · generalize (le_grown D a n) = d
    revert d; rw [grown_disc]; intro d
    refine ⟨𝟙 _, by rw [ride_id, Category.id_comp], ?_⟩
    rw [(incl C).map_id]
    exact .id _
  · have := (grown_inflate D a n).isIso a.valid M
    set f := D.shift (grown D a n) a.val a.val M
    refine ⟨((inv f).localMap (here p)).mapL, ?_,
      (desk C).panel_maps (f := inv f) (p := .laur (v p)) (fun _ _ h => h.elim)⟩
    rw [ride,move_app]
    change (f.localMap (here p)).mapL ≫ ((inv f).localMap _).mapL = _
    rw [← Wide.Band.Hom.mapL_comp, ← Wide.Hom.localMap_comp]
    simp

lemma strict_of_inv {A B : Curr C} (f : A ⟶ B) [Epi f] (g : B ⟶ A)
    (e : f ≫ g = 𝟙 _) {x : FTag ((incl C).obj A)} {y : FTag ((incl C).obj B)}
    (k : x.Maps y ((incl C).map f)) (h : y.Maps x ((incl C).map g)) :
    x.Strict y ((incl C).map f) := by
  have r : g ≫ f = 𝟙 _ := by rw [← cancel_epi f, ← Category.assoc,e]; simp
  have test {U V} (p : push ((incl C).map f) U ≤ V) (q : V.push ((incl C).map g) ≤ U) :
      U.push ((incl C).map f) = V := by
    apply le_antisymm p
    have l := push_mono ((incl C).map f) q
    rwa [← push_comp,← Functor.map_comp,r,(incl C).map_id,push_id] at l
  exact ⟨test k.ks h.ks, test k.bs h.bs⟩

lemma grown_strict (D : Sheet C) (a : Wheel C (m.node p)) (n) (M : FAb) :
    (D.tag a M).Strict ((grown D a n).tag a M)
      ((incl C).map (ride (le_grown D a n) (le_refl a) M)) := by
  obtain ⟨g,e,h⟩ := grown_maps D a n M
  have := grown_iso D a n M
  exact strict_of_inv _ g e (move_maps ..) h

variable (h : b.Covers D a.val)

lemma sing_mist {δ} (w : Rise b D a δ)
    (st : (D.tag a M).Strict (w.E.tag a M) ((incl C).map (w.go M))) :
    (S.B.mist _ _).push ((incl C).map (S.sing w)) = (D.tag a M).ks := by
  apply push_injective ((incl C).map (w.go M))
  rw [st.k,← push_comp,← Functor.map_comp,S.sing_go]
  obtain ⟨F,d,i,k,rfl⟩ := w
  rw [Ledger.up,Ledger.tr_id,Category.id_comp]
  exact S.concert_mist k

private lemma tag_le (v : Place ℚ) {a : Wheel C (.laur v)} {M : FAb} {V} :
    imageSubobject (D.tag a M).ba ≤ V ↔ ∀ d, (D.depth a M d).fmap (incl C) ≤ V := by
  let X := D.wide a.val M
  let j d := (incl C).map ((X.band v).jetι d)
  let i := (D.tag a M).ba
  have criterion {P} (g : Ind.yoneda.obj P ⟶ (incl C).obj (X.band v).L) :
      Feeds i g ↔ ∃ d, Feeds (j d) g := ((desk C).per X).laur_b v g

  have step d : imageSubobject (j d) = (D.depth a M d).fmap (incl C) :=
    (Subobject.fmap_image ..).symm
  simp only [← step]
  rw [← V.kernel_proj,Subobject.image_le_kernel_iff]
  simp only [Subobject.image_le_kernel_iff]
  constructor
  · intro h d
    obtain ⟨t,e⟩ := (criterion (j d)).mpr ⟨d, _, Category.id_comp _⟩
    erw [← e,Category.assoc,h,comp_zero]
  · intro h
    have van {P} (g : Ind.yoneda.obj P ⟶ (D.tag a M).b) : g ≫ i ≫ V.proj = 0 := by
      obtain ⟨d,t,e⟩ := (criterion (g ≫ i)).mp ⟨_,rfl⟩
      rw [← Category.assoc, ← e,Category.assoc,h,comp_zero]
    exact (D.tag a M).b.presentationIsColimit.hom_ext fun _ => (van _).trans (comp_zero ..).symm


lemma tag_join (D : Sheet C) (a : Wheel C (Mode.laur.node p)) (M : FAb) :
    Join (D.tag a M).bs (fun d => (D.depth a M d).fmap (incl C)) := by
  rw [FTag.bs, ← imageSubobject_mono]
  exact ⟨(tag_le _).mp le_rfl,(tag_le _).mpr⟩

lemma laur_b {a : Wheel C (Mode.laur.node p)} (ha : b.Covers D a.val) (n) :
    (imageSubobject (S.sing (encore ha n))).fmap (incl C) ≤ (D.tag a M).bs := by
  rw [← push_le_push_iff ((incl C).map ((encore ha n).go M)),← fmap_push,S.sing_image]
  have st := grown_strict D a n M
  erw [st.b]
  exact (tag_join _ a M).le 0

theorem strict :
    (S.B.flag _ _ _).Strict (D.tag a M) ((incl C).map (S.record h)) := by
  constructor
  · apply eq_of_forall_ge_iff
    intro V
    rw [(S.B.ks_cast _).iff]
    have e n : (S.B.mist _ _).push ((incl C).map (S.sing (encore h n))) = (D.tag a M).ks :=
      S.sing_mist _ (grown_strict D a n M)
    simp only [ι_record,e,forall_const]
  · cases m
    · have := S.record_epi h
      rw [S.B.bs_iso (Or.inl (fun e => e)),push_top,image_eq_top_iff.mpr inferInstance]
      exact ((D.tag a M).isIso_ba_iff.mp ((tags ..).jet_b _ _)).symm
    · have l := S.B.bs_cast (S.record h)
      simp only [← fmap_image] at l
      refine le_antisymm (l.out fun n => ?_) ((tag_join ..).rel l fun d => ?_)
      · rw [S.ι_record h]; exact S.laur_b h n
      · obtain ⟨n,e⟩ := S.includes h d
        refine ⟨n,fmap_mono _ ?_⟩
        rwa [S.ι_record h]

end Band
end BSD.P3.Absolute.Factory

end OAI.NumberTheory.BirchSwinnertonDyer
