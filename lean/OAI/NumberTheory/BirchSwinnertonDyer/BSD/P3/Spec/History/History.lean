module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.History.Chronicle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Up.UpSat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.RealFill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Approx
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Grade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Optics
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Kettle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.ComparatorSACSections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Bounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Subdivision

/-!
# Chronicle satisfies the requirements
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.History

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits
open BSDSpec Laurent Raw

variable {S : Finset Nat.Primes} {C : P4.Context} {I : Finset ℝ}
variable (live : (I : Set ℝ) ⊆ C.model.axes)

/-! ## Completion from depth fill -/
section
open Common P4 Wide

lemma deep_complete (X : Band (Curr C)) : Chronicle.Complete X.depth where
  anti := X.depth_anti
  exhaust _ h := top_unique (X.iSup_depth ▸ iSup_le h)
  unique_lift f h := by
    have q := X.fill_depth Nat.mono_cast (fun x => (exists_nat_ge x))
    let z {i j : ℕ} (le : i ≤ j) := h i j le _ (Subobject.proj_quotStep (q.anti le))
    refine ⟨q.lift f z,q.lift_proj f z,fun _ hy => q.hom_ext fun n => ?_⟩
    exact (hy n).trans (q.lift_proj f z n).symm

variable (hS : ⟨2,Nat.prime_two⟩ ∈ S)
include hS

lemma two : ∃ v u : (world S).V, v ≠ u :=
  ⟨SPlace.arch S,SPlace.rat _ hS,fun h => by cases congrArg Subtype.val h⟩

lemma deep_dense (X : Wide (Place ℚ) (Curr C)) (v : SPlace ℚ S) (k : ℝ) :
    Epi (X.loc (Splaces ℚ S) v.val ≫ ((X.band v.val).depth k).proj) := by
  have : Nontrivial (SPlace ℚ S) := ⟨two hS⟩
  obtain ⟨u,ne⟩ := exists_ne v
  have s : {v.val} ⊂ Splaces ℚ S :=
    ⟨Set.singleton_subset_iff.mpr v.property,fun h => ne (Subtype.ext (h u.property))⟩
  have := X.epi_cutParts_of_ssubset s (fun _ => k)
  exact X.cutParts_π (Splaces ℚ S) {v.val} (fun _ => k) ⟨v.val,rfl⟩ ▸ by infer_instance

lemma completion : (chronicle S live).Completion where
  complete v d a B := deep_complete ((source live d a B).band v.val)
  dense v d a B k := by
    rw [expand_loc]
    exact deep_dense hS (source live d a B) v k
  mono v d a B := by
    rw [expand_loc]
    exact inferInstanceAs (Mono ((source live d a B).loc (Splaces ℚ S) v.val))
  continuous_move v {d e a b} h u B l := by
    let f := ((sheet C live d).shift (sheet C live e) (spokes a) (spokes b) (ab B)).localMap v.val
    obtain ⟨k,hk⟩ := f.high l
    refine ⟨k,?_⟩
    rw [move_panel]
    exact f.mapL_depth hk
  continuous_map v d a B _ f k :=
    Band.Hom.mapL_depth _
      (((sheet C live d).coeff_fits (spokes a) (arr B _ f) v.val).refl k)

end

/-! ## Formal characterization from tags -/
section
open Common P4 Wide Formal

variable {X Y : (plaza C).IP}

abbrev span (t : FTag X) : Chronicle.Span X t.f where
  part := t.b
  inc := t.ba
  proj := t.bf
  mono := inferInstance
  epi := inferInstance

lemma induces {t : FTag X} {u : FTag Y} {g : X ⟶ Y} (h : t.Maps u g) :
    (span t).induces (span u) g h.f :=
  ⟨h.b,h.ba.symm,h.bf⟩

lemma bf_zero (t : FTag X) {Z} (x : Z ⟶ t.b) :
    x ≫ t.bf = 0 ↔ Feeds t.ka (x ≫ t.ba) := by
  have e := t.zero_cert (Feeds.refl t.ba) x
  have h : t.bound (Feeds.refl t.ba) = 𝟙 _ := by
    rw [← cancel_mono t.ba, t.bound_ba,Category.id_comp]
  rwa [FTag.cert,h,Category.id_comp] at e

lemma bf_iso (t : FTag X) (h : IsZero t.k) : IsIso t.bf := by
  have : Mono t.bf := by
    apply Preadditive.mono_of_cancel_zero
    intro Z x hx
    obtain ⟨g,hg⟩ := (bf_zero t x).mp hx
    rw [← cancel_mono t.ba,← hg,h.eq_of_tgt g 0,zero_comp,zero_comp]
  exact isIso_of_mono_of_epi _

lemma feeds_comp {Z} (g : X ⟶ Y) [IsIso g] (f : Y ⟶ Z) {T} (x : T ⟶ Z) :
    Feeds (g ≫ f) x ↔ Feeds f x := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i ≫ g,Category.assoc ..⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i ≫ inv g,by simp⟩

lemma feeds_depth (Z : Band (Curr C)) {T : IP C} (x : T ⟶ (incl C).obj Z.L) (k : ℝ) :
    Feeds ((incl C).map (Z.jetι k)) x ↔ Feeds ((incl C).map (Z.depth k).arrow) x := by
  rw [← Z.toDepth_arrow,Functor.map_comp]
  exact feeds_comp (C := C) ..

abbrev spanAt (S) (m : Laurent.Mode (world S)) (d : Page I)
    (a : Windmill m I) (B : FiniteAb) :
    Chronicle.Span
      ((plaza C).inside.obj ((chronicle S live).V m d a.val B))
      ((spell S (sheet C live d) live).V m a B) :=
  span ((sheet C live d).tag (wheel C live a) (ab B))

lemma laurent (v : (world S).V) (d a B) :
    (chronicle S live).FormalLaurent _ _ _ _
      (spanAt live S (.laur v) d a B) := by
  let Z := source live d a.val B
  constructor
  · intro T x
    exact (((desk C).per Z).laur_b v.val x).trans
      (exists_congr (feeds_depth (Z.band v.val) x))
  · intro T x
    exact (bf_zero (((desk C).per Z).tag (.laur v.val)) x).trans
      ((((desk C).per Z).laur_k v.val _).trans
        (forall_congr' (feeds_depth (Z.band v.val) _)))

lemma meromorphic (d a B) :
    (chronicle S live).FormalMeromorphic _ _ _
      (spanAt live S .glob d a B) := by
  let Z := source live d a.val B
  constructor
  · exact bf_iso (((desk C).per Z).tag (.mero S)) (((desk C).per Z).mero_k S)
  · intro T x
    refine (((desk C).per Z).mero_b S x).trans (forall_congr' (fun v => ?_))
    rw [expand_loc]
    exact (((desk C).per Z).laur_b v.val _).trans
      (exists_congr (feeds_depth (Z.band v.val) _))

variable (S)
def represents (d) :
    (chronicle S live).Represents d (spell S (sheet C live d) live) where
  span m := spanAt live S m d
  laurent v := laurent live v d
  meromorphic := meromorphic live d
  move _ _ i u B :=
    induces (move_maps (le_refl (sheet C live d)) (node_le i) (wheel_le live u) (ab B))
  act _ a _ _ _ hf := by
    rw [spell_act live _ _ hf]
    exact induces ((sheet C live d).act_maps (wheel C live a) (wheel_label live hf))
  tap _ a B :=
    let t := (sheet C live d).tag (wheel C live a) (ab B)
    have h : Feeds t.ba ((incl C).map ((sheet C live d).tap (wheel C live a) (ab B))) :=
      (sheet C live d).tap_factors ..
    ⟨t.bound h,t.bound_ba h,rfl⟩

end

/-! ## Label detection and pin rises from optics -/
section
variable {i : ℝ} {d e : Page I}

lemma shift_iff (hi : i ∈ I) (δ : SAC.Pole) : Chronicle.Shift d e i δ ↔
    sheet C live e i = sheet C live d i + SAC.poles δ ∧
    ∀ j : ℝ, j ≠ i → sheet C live e j = sheet C live d j := by
  lift i to ↥I using hi
  rw [sheet_hit,sheet_hit,← map_add,SAC.poles_injective.eq_iff]
  constructor
  · intro h
    refine ⟨(h i).1 rfl,fun j ne => ?_⟩
    by_cases hj : j ∈ I
    · lift j to ↥I using hj
      rw [sheet_hit,sheet_hit,(h j).2 ne]
    · rw [sheet_miss C live d hj,sheet_miss C live e hj]
  · rintro ⟨r,s⟩ j
    refine ⟨fun he => by rw [Subtype.ext he,r],fun ne => ?_⟩
    apply SAC.poles_injective
    simpa only [sheet_hit] using s j.val ne

variable {v : (world S).V} {U : Zone ((world S).ref v)} {t : ℝ}

lemma beam (hi : i ∈ I) (ht : 0 ≤ t)
    (h : Chronicle.Shift d e i (t • (world S).pin v U)) :
    Beam (sheet C live d) (sheet C live e) i (zone U) t := by
  rw [shift_iff live hi, map_smul,pin_eq] at h
  exact ⟨ht,h.1,h.2⟩

lemma inversion : (chronicle S live).Inversion := by
  intro a i hi v t ht d e hs h B
  have hi' : i ∈ (spokes a).face := hi
  have ha := valid live a
  have p := beam live (a.sub hi) ht hs
  rw [zone_top] at p

  refine ⟨fun m => ?_, fun u ne k => ?_, fun k => ?_, ?_, ?_⟩
  · rw [Chronicle.rise, move_panel]
    apply p.iso_panel hi' ha
    cases m
    · exact fun _ h => h.1 v.property
    · exact fun _ => id
  · rw [Chronicle.rise, move_panel]
    exact p.depth_other hi' ha (ab B) (fun he => ne (Subtype.ext he)) k
  · rw [Chronicle.rise, move_panel]
    exact P4.Wide.Band.Hom.mapL_depth _ (((p.pass ha).strict rfl (ab B) v.val).refl k)
  · intro k
    rw [Chronicle.rise, move_panel]
    exact p.depth_upper hi' ha (ab B) k
  · intro eqn k
    subst i
    rw [Chronicle.rise, move_panel]
    exact p.depth_here ha (ab B) k

lemma spot_eq_eye (a : Laurent.Shape I) (B : FiniteAb) :
    (chronicle S live).spot v d a B U =
      ((sheet C live d).eye (spokes a) (ab B) v.val (zone U)).mapL := by
  let r : Windmill (.laur v) I := ⟨a,trivial⟩
  refine Eq.trans ?_ ((sheet C live d).act_spot (ab B) v.val (zone U) (wheel C live r))
  classical
  apply congrArg ((sheet C live d).act (wheel C live r))
  funext x
  rw [Raw.spot]
  dsimp only
  split
  · rename_i h
    rw [ite_eq_left]
    · rfl
    · exact (mem_zone U _).mpr h
  · rename_i h
    rw [ite_eq_right]
    · rfl
    · exact mt (mem_zone U _).mp h

lemma darkness (v d a B k U) :
    (chronicle S live).Darkness v d a B k U where
  preserves := by
    rw [spot_eq_eye]
    exact P4.Wide.Band.Hom.mapL_depth _
      (((sheet C live d).eye_fits (spokes a) (ab B) v.val (zone U)).refl k)
  dark _ _ _ ht hs := by
    rw [spot_eq_eye,Chronicle.rise, move_panel]
    exact (beam live (a.sub a.root_mem) ht hs).dark (valid live a) (ab B) k
  joint _ _ _ _ _ ht hs hs' := by
    rw [Chronicle.rise,Chronicle.rise,move_panel,move_panel]
    have q := beam live (a.sub a.root_mem) ht hs'
    rw [zone_compl] at q
    exact (beam live (a.sub a.root_mem) ht hs).joint q (valid live a) (ab B) k _

lemma exists_wheel {m : Laurent.Mode (world S)} (b : Wheel C (node m)) (sub : b.val.face ⊆ I) :
    ∃ a : Windmill m I, wheel C live a = b := by
  obtain ⟨a,e⟩ := exists_spokes (m := m) b.property sub
  exact ⟨⟨a,(ok_iff live).mpr (e ▸ b.property)⟩,Subtype.ext e⟩

lemma splitting : (chronicle S live).Splitting := by
  intro a i hi p hp v d B
  let z : Windmill (.laur v) I := ⟨a,trivial⟩
  obtain ⟨b,c,l,r,⟨eb,ec⟩,hl,hr,iso⟩ :=
    cut_laur (wheel C live z) hi hp (sheet C live d) (ab B)
  obtain ⟨b,rfl⟩ := exists_wheel live (m := .laur v) b (eb.subset.trans a.sub)
  obtain ⟨c,rfl⟩ := exists_wheel live (m := .laur v) c (ec.subset.trans a.sub)
  exact ⟨b.val,c.val,spokes_le.mp l,spokes_le.mp r,
    fun x hx => hl x (good_iff.mp hx),fun x hx => hr x (good_iff.mp hx),iso⟩

lemma pin_width (v : (world S).V) :
    SAC.weights.width ((world S).pin v ⊤) = 1 := by
  change (SAC.poles _).width = 1
  rw [pin_top_eq,P2.Pole.width_atBase]

lemma pin_nonnegative (v : (world S).V) (U) :
    0 ≤ SAC.weights.width ((world S).pin v U) := by
  change 0 ≤ (SAC.poles _).width
  rw [pin_eq]
  exact P2.Pole.width_nonneg (P2.Pole.sector_nonneg _ _)

end

/-! ## Rectangle presentation -/
section
open SAC

variable {i : ℝ} {d e : Page I}

lemma le_of_sheet_le (h : sheet C live d ≤ sheet C live e) : d ≤ e := by
  intro i
  exact (poles_le ..).mp (by simpa only [sheet_hit] using h i.val)

lemma sheet_surj {E : Sheet C} (h : ∀ i : ℝ, i ∉ I → E i = C.R.ref) :
    ∃ e : Page I, sheet C live e = E := by
  choose δ hδ using fun i : I => poles_surjective (E i.val)
  let e : Page I := ⟨δ,fun i => by
    change 0 < (poles _).width
    rw [hδ]; exact E.width_pos _⟩
  refine ⟨e,Sheet.ext fun i => ?_⟩
  by_cases hi : i ∈ I
  · lift i to ↥I using hi
    exact (sheet_hit C live e i).trans (hδ i)
  · rw [sheet_miss C live e hi,h i hi]

lemma drop_surj (hi : i ∈ I) {x : P2.Tick} {E : Sheet C}
    (h : (sheet C live d).Drop i x E) :
    ∃ e : Page I, sheet C live e = E :=
  sheet_surj live fun j hj => by
    rw [h,P2.Box.update_apply,ite_eq_right (show j ≠ i from by rintro rfl; exact hj hi)]
    exact sheet_miss C live d hj

lemma drop_iff (hi : i ∈ I) (x : Test) :
    Chronicle.Shift e d i x.drop.pole ↔
      (sheet C live d).Drop i (ticks x) (sheet C live e) := by
  rw [shift_iff live hi, ticks_pole]
  constructor
  · rintro ⟨h,k⟩
    refine P2.Box.ext fun j => ?_
    rw [P2.Box.update_apply]
    split
    · subst j; rw [h,add_sub_cancel_right]
    · exact (k _ ‹_›).symm
  · intro h
    rw [h,P2.Box.update_self,sub_add_cancel]
    exact ⟨rfl,fun j ne => by rw [P2.Box.update_apply,ite_eq_right ne]⟩

lemma margin_iff (a : Laurent.Shape I) (i : ℝ) (x y : Test) :
    margin (a.seam i) x y ↔ ((spokes a).spoke i).profile.Qual (ticks x) (ticks y) := by
  rw [margin_ticks,spoke_seam]
  exact (P2.Profile.qual_raw_iff ((spokes a).spoke i).seam.continuous).symm

variable (d) (a : Laurent.Shape I) (B : FiniteAb)

lemma van_iff (hi : i ∈ I) (V) :
    Chronicle.Van (rig C live) d B a i V ↔
    V ≤ (sheet C live d).van (ab B) ((spokes a).spoke i) i a.root := by
  have hr := a.sub a.root_mem
  simp only [Sheet.van,le_iInf_iff]
  constructor
  · intro h x y q E F p r
    obtain ⟨x,rfl⟩ := ticks.surjective x
    obtain ⟨y,rfl⟩ := ticks.surjective y
    obtain ⟨e,rfl⟩ := drop_surj live hi p
    obtain ⟨g,rfl⟩ := drop_surj live hr r
    exact h x y ((margin_iff ..).mpr q) e g ((drop_iff live hi x).mpr p)
      ((drop_iff live hr y).mpr r) (le_of_sheet_le live p.le) (le_of_sheet_le live r.le)
  · intro h x y q e g p r _ _
    exact h _ _ ((margin_iff ..).mp q) _ _
      ((drop_iff live hi x).mp p) ((drop_iff live hr y).mp r)

lemma trims_iff (U) :
    (sheet C live d).trims (ab B) (spokes a) ≤ U ↔
    ∀ i, a.Leaf i → ∀ V, Chronicle.Van (rig C live) d B a i V → V ≤ U := by
  simp only [Sheet.trims, iSup_le_iff, leaves, Finset.mem_erase]
  constructor
  · intro h i hi V p
    exact ((van_iff live d a B (a.sub hi.1) V).mp p).trans (h i (And.symm hi))
  · intro h i hi
    exact h i hi.symm _ ((van_iff live d a B (a.sub hi.2) _).mpr le_rfl)

variable (S)
open P4 Wide Common SharedCat Subobject

lemma tap_trigger :
    (chronicle S live).tap .glob d a B ≫
      ((source live d a B).mero (Splaces ℚ S)).arrow =
    (sheet C live d).trigger (spokes a) (ab B) := by
  let e := (Node.glob S).glob_empty_le
  change ((_ : _ ⟶ (source live d a B).M _) ≫ Node.jump (source live d a B) e) ≫ _ = _
  rw [Node.jump_glob,Category.assoc,enlarge_arrow]
  rfl

lemma presents (h : (sheet C live d).Presented (ab B) (spokes a)) :
    (chronicle S live).Presents d a B where
  kernel U := by
    rw [← trims_iff,← h.2,← congrArg (fun f => kernelSubobject f) (tap_trigger S live d a B),
      kernel_comp,(kernel_eq_bot_iff (f := arrow _)).mpr inferInstance,pull_bot]
  image U := by
    let X := source live d a B
    let T := Splaces ℚ S
    have k : imageSubobject ((chronicle S live).tap .glob d a B) =
        X.window T T (depths T 0) := by
      rw [window_full_cap _ (fun _ _ => rfl)]
      have e : X.cap 0 = _ := h.1.symm
      rw [e,← congrArg (fun f => imageSubobject f) (tap_trigger S live d a B),
        image_comp,pull_push_of_mono]
    rw [k,window,le_iInf_iff]
    refine forall_congr' fun v => ?_
    rw [expand_loc, show depths T 0 v = 0 from neg_zero]
    rfl

lemma presentation : (chronicle S live).Presentation := by
  intro a
  obtain ⟨r,hr⟩ := Sheet.broadly (valid live a)
  refine ⟨r,fun d e B => presents S live d a B (hr _ ?_ _)⟩
  intro i hi
  lift i to ↥I using a.sub hi
  rw [sheet_width]
  exact e i hi

end

/-! ## Total-depth criterion -/
section
open Common P4 Wide SharedCat Subobject

lemma degree {V : Type} {T : Set V} {p : Wide.Pole V} (h : Supported T p) :
    (∑ᶠ v, depths T p v) = -deg p := by
  unfold deg depths
  rw [finsum_neg_distrib,finsum_set_coe_eq_finsum_mem,neg_inj,Finsupp.sum]
  apply finsum_mem_eq_sum_of_subset
  · intro v hv; exact Finsupp.mem_support_iff.mpr hv.2
  · intro v hv; exact by_contradiction fun hn => Finsupp.mem_support_iff.mp hv (h v hn)

lemma read_eq (d a B) (k : (world S).V → ℝ) :
    (chronicle S live).read d a B k =
      (source live d a B).cutParts (Splaces ℚ S) (Splaces ℚ S) k := by
  simp only [Chronicle.read,expand_loc]
  apply Pi.hom_ext
  intro v
  rw [Pi.lift_comp_π,cutParts_π]

lemma criterion : (chronicle S live).Window := by
  intro d a
  let f := (sheet C live d).ribbon (spokes a)
  refine ⟨max (f.ceil C) (-f.floor C),fun B k => ?_⟩
  rw [read_eq]
  let X := source live d a B
  obtain ⟨p,h,rfl⟩ := exists_supported_depth (T := Splaces ℚ S) k
  rw [degree h,neg_le_neg_iff]
  constructor
  · intro q
    have hp : X.High p := (Sheet.wide_high ..).mpr ((le_max_left ..).trans q)
    exact X.epi_cutParts rfl.subset ⟨p,hp,h⟩
  · intro q
    have hp : X.Low p := (Sheet.wide_low ..).mpr (neg_le_neg_iff.mp ((le_max_right ..).trans q))
    exact kernel_eq_bot_iff.mp ((X.kernel_cutParts ..).trans (X.window_low hp h))

end

lemma rules (hS : ⟨2,Nat.prime_two⟩ ∈ S) : (chronicle S live).Rules where
  two := two hS
  pin_width := pin_width
  pin_nonnegative := pin_nonnegative
  functorial := functorial S live
  completion := completion live hS
  window := criterion live
  inversion := inversion live
  presentation := presentation S live
  actions := actions S live
  splitting := splitting live
  darkness := darkness live

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.History
