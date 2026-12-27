module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Dolphin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Soundings.Distaff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Reel
public import OAI.NumberTheory.BirchSwinnertonDyer.FiberKernel

/-!
# The integral depth quotient

Realize a finite principal band locally: at any cutoff it's
canonically the quotient of local unit stages at the two depths,
by excision from compact sections (only single-place patches
are needed). Its rational band at p stays fixed through cutoff
changes. Consequently we can 'wing' an element of a local stage
into this common ambient space, naturally for maps paying the
depths.

-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category

namespace BSD.P4.Landing
open P2 Shore Shore.Mobile Log SharedCat Local FM Soundings Subobject

section

variable {C : Type*} [Category* C] [Abelian C]

private lemma descend {V W X Y Z T : C} {i : W ⟶ X} {u : X ⟶ Z}
    {v : V ⟶ Y} {p : Y ⟶ T} {g : X ⟶ Y}
    (a : IsSES i u) (b : IsSES v p) (c : IsSES i (g ≫ p)) :
    ∃ t, IsSES v t ∧ g ≫ t = u := by
  let r := c.desc u a.zero
  have rc := c.g_desc u a.zero
  let s := a.desc _ c.zero
  have sa := a.g_desc _ c.zero
  have := a.epi
  have := c.epi
  let e : T ≅ Z := ⟨r,s,(cancel_epi (g ≫ p)).mp (by rw [← assoc,rc,sa,comp_id]),
    (cancel_epi u).mp (by rw [← assoc,sa,rc,comp_id])⟩
  exact ⟨p ≫ r, b.of_iso (.refl _) (.refl _) e (by simp) (by rw [Iso.refl_hom,id_comp]),
    ((assoc ..).symm.trans rc)⟩

variable [HasLimitsOfShape ℕᵒᵖ C] {p : Nat.Primes} {G H Z : C}
    {A B : Slot p H} {g : G ⟶ H} (a : Patch A g) (b : Patch B g)

private lemma excise (r) (le : A.U r 0 ≤ B.U r 0) {i : a.X r ⟶ b.X r}
    (f : i ≫ b.emb r = a.emb r) {u : b.X r ⟶ Z} (e : IsSES i u) :
    ∃ t, IsSES (ofLE _ _ le) t ∧ b.loc r ≫ t = u := by
  let V := A.U r 0; let U := B.U r 0
  have pulls (x : El (U : C)) :
      ap (cokernel.π (ofLE _ _ le)) x = 0 ↔ ap U.arrow x ∈ V := by
    rw [cokernel_iff,mem_iff]
    exact exists_congr fun y => by rw [← (injective_ap U.arrow).eq_iff, ap_ofLE]
  refine descend e (.cokernel _) ?_
  have z : i ≫ b.loc r ≫ cokernel.π (ofLE _ _ le) = 0 := by
    have k : i ≫ b.loc r = a.loc r ≫ ofLE _ _ le := by
      rw [← cancel_mono U.arrow]
      simp [U, ←f]
    rw [← assoc,k,assoc,cokernel.condition,comp_zero]
  refine ⟨⟨z,(exact_mk_iff ..).mpr ?_⟩,e.mono,(FM.epi_iff_surjective _).mpr ?_⟩
  · intro x h
    rw [ap_comp,pulls,← ap_comp,b.loc_arrow,ap_comp,← mem_pull,← a.range,mem_imageSubobject] at h
    obtain ⟨y,hy⟩ := h
    exact ⟨y,injective_ap (b.emb r) (by rw [← ap_comp,f,hy])⟩
  intro y
  obtain ⟨x,rfl⟩ := surjective_ap (cokernel.π _) y
  have := a.epi r 0
  obtain ⟨z,hz⟩ := surjective_ap (g ≫ V.proj) (ap V.proj (ap U.arrow x))
  rw [ap_comp, ← sub_eq_zero, ← map_sub, ap_proj_eq_zero] at hz
  have m : ap g z ∈ U := by
    simpa using Subobject.add_mem U (mem_of_le le hz) (arrow_mem U x)
  rw [← mem_pull, ← b.range r, mem_imageSubobject] at m
  obtain ⟨t,rfl⟩ := m
  exact ⟨t,by rw [ap_comp,← sub_eq_zero, ← map_sub,pulls,map_sub, ← ap_comp,b.loc_arrow, ap_comp]; exact hz⟩

end

open Wide

variable {R : Realization} {p : Nat.Primes} (X : Shore R)

abbrev clove (p : Nat.Primes) (r c d : ℝ) := ((X.floorBand r p).B c d)
abbrev rind (p : Nat.Primes) (r c d : ℝ) :=
  (surfaced R p).obj ((heart R).obj (clove X p r c d))

variable {a b : Caps} {c d : ℝ}

abbrev pulp (r c d : ℝ) (h : a (.finite p) ≤ -c) :
    X.floe p r a ⟶ rind X p r c d :=
  (surfaced R p).map (X.residue r a p d (le_neg.mpr h))

private lemma pulp_ses (r : ℝ) (hd : c ≤ d) (a : Caps) (p : Nat.Primes) :
    IsSES ((surfaced R p).map (X.raise (le_refl r) (Shore.slot.anti hd)))
      (pulp X r c d (a:=Shore.slot a p c) Shore.slot.same.le) := by
  let s := (X.slot_splits r a p hd).some.map (surfaced R p)
  exact .of_split s.r s.s s.zero s.i_r s.s_p s.total

private lemma lone_slot (p : Nat.Primes) (d : ℝ) :
    Lone p d (Shore.slot 0 p d) := by
  refine ⟨?_, slot.same⟩
  intro v h
  apply Wide.anchor.away
  rintro rfl
  exact h ((Common.finite_mem_Splaces _).mpr (Finset.mem_singleton_self p))

lemma pulp_epi (r) (hd : c ≤ d) (h : a (.finite p) = -c) : Epi (pulp X r c d h.le) := by
  have e : Shore.slot a p c = a := by
    ext v
    by_cases hv : v = .finite p
    · subst v; rw [Shore.slot.same,h]
    exact anchor.away hv
  have t (b : Caps) (eb : Shore.slot a p c = b) (hb : b (.finite p) ≤ -c) :
      Epi (pulp X r c d hb) := by
    subst b
    exact (pulp_ses X r hd a p).epi
  exact t a e _

variable {X} (m : X.Mobile p)

abbrev coastU (r d : ℝ) := (m.slot d).U r 0

lemma land_pulp (r) (hd : c ≤ d) :
    ∃ t, IsSES (ofLE _ _ (m.anti hd r 0)) t ∧ (∃ f, f ≫ t = 𝟙 _) ∧
      ∀ (a : Caps) (h : a (.finite p) ≤ -c), a ≤ 0 →
        m.chord r h ≫ t = pulp X r c d h := by
  obtain ⟨t,s,e⟩ := excise (m.islet (lone_slot p d)) (m.islet (lone_slot p c)) r
    (m.anti hd r 0) (by
      simpa only [Functor.map_comp] using! congrArg lim.map
        (X.raise_dive p {p} (lone_slot p _).supported (le_refl r)
          (Shore.slot.anti hd) (lone_slot p _).supported)) (pulp_ses X r hd 0 p)
  refine ⟨t,s,?_,fun a h ha => ?_⟩
  · let w := (X.slot_splits r 0 p hd).some.map (surfaced R p)
    exact ⟨w.s ≫ (m.islet (lone_slot p c)).loc r, by rw [assoc, e]; exact w.s_p⟩
  erw [m.islet_chord] at e
  have below := Shore.slot.le (.of_le ha) (le_neg.mpr h)
  have y := m.chord_raise (le_refl r) below le_rfl h (lone_slot p c).eq.le
  rw [ofLE_refl,comp_id] at y
  erw [y,assoc,e,pulp,← Functor.map_comp,X.raise_residue]

def land (r) (hd : c ≤ d) : (coastU m r c : R.sat.RAb) ⟶ rind X p r c d :=
  (land_pulp m r hd).choose

lemma land_ses (r) (hd : c ≤ d) :
    IsSES (ofLE _ _ (m.anti hd r 0)) (land m r hd) :=
  (land_pulp m r hd).choose_spec.1

open Preadditive in
private lemma splits {C : Type*} [Category* C] [Abelian C] {A B Z : C}
    {i : A ⟶ B} {π : B ⟶ Z} (h : IsSES i π) (k : ∃ f, f ≫ π = 𝟙 _) :
    IsSplitMono i ∧ Nonempty (cokernel i ≅ Z) := by
  obtain ⟨f,e⟩ := k
  have z : (𝟙 _ - π ≫ f) ≫ π = 0 := by rw [sub_comp, id_comp, assoc, e, comp_id, sub_self]
  have := h.mono
  refine ⟨⟨⟨⟨h.lift _ z, ?_⟩⟩⟩, ⟨(cokernelIsCokernel i).coconePointUniqueUpToIso h.isCokernel⟩⟩
  rw [← cancel_mono i, assoc, h.lift_f, comp_sub, ← assoc, h.zero, zero_comp,
    sub_zero, comp_id, id_comp]

private lemma transfer {C : Type*} [Category* C] [Abelian C] {X Z : C}
    {a a' b b' : Subobject X} (ea : a = a') (eb : b = b') {h : a ≤ b} {k : a' ≤ b'}
    (w : IsSplitMono (ofLE _ _ k) ∧ Nonempty (cokernel (ofLE _ _ k) ≅ Z)) :
    IsSplitMono (ofLE _ _ h) ∧ Nonempty (cokernel (ofLE _ _ h) ≅ Z) := by
  subst ea eb; exact w

lemma stage_splits (d r : ℝ) {u v} (h : u ≤ v) :
    IsSplitMono (ofLE _ _ ((m.slot d).anti r h)) ∧
    Nonempty (cokernel (ofLE _ _ ((m.slot d).anti r h)) ≅
      rind X p r (Splice.depth p d u) (Splice.depth p d v)) := by
  have e t : (m.slot d).U r t = (m.slot (Splice.depth p d t)).U r 0 := by
    rw [m.slot_base, m.slot_U]
  have le := Splice.depth_mono p d h
  exact transfer (e v) (e u) (splits (land_ses m r le) ((land_pulp m r le).choose_spec.2.1))

lemma stage_split (d r : ℝ) {u v} (h : u ≤ v) :
    IsSplitMono (ofLE _ _ ((m.slot d).anti r h)) :=
  (stage_splits m d r h).1

lemma chord_land (r) (hd : c ≤ d) (h : a (.finite p) ≤ -c) (ha : a ≤ 0) :
    m.chord r h ≫ land m r hd = pulp X r c d h :=
  (land_pulp m r hd).choose_spec.2.2 _ h ha

open Sound P3.Vol
variable (p)

def fall (A : Raw R.A) : (surfaced R p).obj ((heart R).obj A) ⟶
    (toAdic R p).obj ((rat R).obj A) :=
  (starSolo R p A).inv ≫ (R.evalLat.obj A).unitι p

instance (A : Raw R.A) : Mono (fall p A) :=
  inferInstanceAs (Mono ((starSolo R p A).inv ≫ (R.evalLat.obj A).unitι p))

lemma fall_vat (A : Raw R.A) :
    imageSubobject (fall p A) = vat R p ((rat R).obj A) := by
  change imageSubobject ((starSolo R p A).inv ≫ (R.evalLat.obj A).unitι p) =
    Subobject.mk ((R.evalLat.obj A).unitι p)
  rw [image_comp, image_eq_top_iff.mpr (by infer_instance),push_top,imageSubobject_mono]

open Depth
attribute [local instance] ferry_core_subsingleton

private lemma star {A B : Raw R.A} (f : A ⟶ B) :
    Adic.Hat.map p ((R.evalLat.map f).disc (R.W.integral_evalA f)) ≫ (starSolo R p B).hom =
      (starSolo R p A).hom ≫ (surfaced R p).map ((heart R).map f) :=
  seaSolo_natural p ((ferry R).map ((RCat.core _ _).map f)) () ()

lemma fall_map {A B : Raw R.A} (f : A ⟶ B) :
    fall p A ≫ (toAdic R p).map ((rat R).map f) =
      (surfaced R p).map ((heart R).map f) ≫ fall p B := by
  erw [fall,fall,← cancel_epi (starSolo R p A).hom,assoc,Iso.hom_inv_id_assoc,←assoc,
    ← star,assoc,Iso.hom_inv_id_assoc]
  exact Lat.unitι_adic p (R.evalLat.map f) (R.W.integral_evalA f)

variable (X)

abbrev spoolEnd (d : ℝ) := (toAdic R p).obj ((X.band p).B 0 d)

def plummet (r d : ℝ) : rind X p r 0 d ⟶ spoolEnd p X d :=
  fall p _ ≫ (toAdic R p).map (X.drift r p 0 d)

instance (r d : ℝ) : Mono (plummet p X r d) := by unfold plummet; infer_instance

variable {X p}

def wing (r) (hd : 0 ≤ d) : (coastU m r 0 : R.sat.RAb) ⟶ spoolEnd p X d :=
  land m r hd ≫ plummet p X r d

lemma wing_exact (r) (hd : 0 ≤ d) :
    ExactPair (ofLE _ _ (m.anti hd r 0)) (wing m r hd) :=
  (exactPair_comp_mono_iff _).mpr (land_ses m r hd).toExactPair

lemma wing_vat (hd : 0 ≤ d) :
    imageSubobject (wing m 0 hd) = vat R p ((X.band p).B 0 d) := by
  erw [wing,image_comp,image_eq_top_iff.mpr (land_ses m 0 hd).epi,push_top,
    plummet,drift_zero,(toAdic R p).map_id,comp_id]
  exact fall_vat ..

private lemma sufficient {C : Type*} [Category* C] [Abelian C]
    {A B D X Y : C} {i : A ⟶ B} {g : B ⟶ D} {f : B ⟶ X} {k : D ⟶ X}
    (e : IsSES i g) (z : i ≫ f = 0)
    {h : Y ⟶ B} (ep : Epi (h ≫ g)) (test : h ≫ f = h ≫ g ≫ k) :
    g ≫ k = f := by
  rw [← e.g_desc f z] at test ⊢
  congr 1
  rw [← cancel_epi (h ≫ g),assoc,assoc,test]

variable {Y : Shore R} (n : Y.Mobile p) {f : X ⟶ Y} {r s e : ℝ}

private lemma braid {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : D ⥤ C) (G : E ⥤ C) {X Y M N : D} {U V A B : E}
    {f : X ⟶ Y} {x : X ⟶ M} {y : Y ⟶ N} {i : M ⟶ N}
    {g : A ⟶ B} {u : U ⟶ A} {v : V ⟶ B} {j : U ⟶ V}
    {k : F.obj M ⟶ G.obj U} {l : F.obj N ⟶ G.obj V}
    (a : f ≫ y = x ≫ i) (b : u ≫ g = j ≫ v)
    (c : k ≫ G.map j = F.map i ≫ l) :
    F.map x ≫ (k ≫ G.map u) ≫ G.map g =
      F.map f ≫ F.map y ≫ (l ≫ G.map v) := by
  rw [assoc,← G.map_comp,b,G.map_comp,← assoc k,c,assoc,← assoc,← F.map_comp,← a,F.map_comp,assoc]

private lemma pulp_drift (h : f.Pays r a s b) (lo : f.Allows p 0 0) (hi : f.Allows p d e)
    (a₀ : a (.finite p) ≤ -0) (b₀ : b (.finite p) ≤ -0) :
    pulp X r 0 d a₀ ≫ plummet p X r d ≫ (toAdic R p).map ((f.band p).app lo hi) =
      (surfaced R p).map h.sectionMap ≫ pulp Y s 0 e b₀ ≫ plummet p Y s e := by
  exact braid (surfaced R p) (toAdic R p)
    (h.sectionMap_residue h.reaches.spec (le_neg.mpr a₀) (le_neg.mpr b₀) lo hi)
    (h.reaches.spec.drift_band lo hi) (fall_map p _)

private lemma nested {C : Type*} [Category* C] [Abelian C]
    {X Y : C} {x x' : Subobject X} {y y' : Subobject Y} {f : X ⟶ Y}
    (g : MapsTo f x y) (g' : MapsTo f x' y') (l : x ≤ x') (r : y ≤ y') :
    ofLE _ _ l ≫ g'.restrict = g.restrict ≫ ofLE _ _ r := by
  rw [← cancel_mono y'.arrow,assoc,assoc,ofLE_arrow,g.restrict_arrow,
    g'.restrict_arrow,ofLE_arrow_assoc]

private lemma dart {C : Type*} [Category* C] [Abelian C]
    {A A' B B' D D' X X' Y Y' : C}
    {i : A ⟶ B} {g : B ⟶ D} {i' : A' ⟶ B'} {g' : B' ⟶ D'}
    {a : A ⟶ A'} {b : B ⟶ B'}
    {j : D ⟶ X} {j' : D' ⟶ X'} {c : X ⟶ X'}
    {m : Y ⟶ B} {n : Y ⟶ D} {m' : Y' ⟶ B'} {n' : Y' ⟶ D'} {d : Y ⟶ Y'}
    (e : IsSES i g) (e' : IsSES i' g') (k : i ≫ b = a ≫ i')
    (s : m ≫ b = d ≫ m') (r : m ≫ g = n) (r' : m' ≫ g' = n')
    (ep : Epi n) (t : n ≫ j ≫ c = d ≫ n' ≫ j') :
    (g ≫ j) ≫ c = b ≫ g' ≫ j' := by
  rw [assoc]
  refine sufficient e ?_ (h:=m) (by rwa [r]) ?_
  · rw [← assoc,k,assoc,← assoc i',e'.zero,zero_comp,comp_zero]
  · rw [← assoc,s,assoc,← assoc m, r,t,← assoc m',r']

lemma wing_map (h : f.Pays r a s b) (lo : f.Allows p 0 0) (hi : f.Allows p d e)
    (ha : a ≤ 0) (hb : b ≤ 0) (a₀ : a (.finite p) = -0) (b₀ : b (.finite p) ≤ -0)
    (hd : 0 ≤ d) (he : 0 ≤ e) :
    wing m r hd ≫ (toAdic R p).map ((f.band p).app lo hi) =
      (m.move n h.reaches lo).restrict ≫ wing n s he := by
  exact dart (land_ses m r hd) (land_ses n s he)
    (nested (m.move n h.reaches hi) (m.move n h.reaches lo) _ _)
    (m.chord_map n h (m.move n h.reaches lo) a₀.le b₀)
    (chord_land m r hd a₀.le ha) (chord_land n s he b₀ hb)
    (pulp_epi X _ hd a₀) (pulp_drift h lo hi a₀.le b₀)

private lemma bow {C : Type*} [Category* C] [Abelian C]
    {X : C} {x y : Subobject X} (h : x ≤ y)
    {g : X ⟶ X} (hg : g = 𝟙 _) (k : MapsTo g x y) :
    k.restrict = ofLE _ _ h := by
  cases hg
  rw [← cancel_mono y.arrow,k.restrict_arrow,ofLE_arrow,comp_id]

private lemma knot {D : Type*} [Category* D] [Preadditive D]
    {A : Band D} {f : A ⟶ A} (ef : f = 𝟙 _) (lo : f.Allows 0 0) (hi : f.Allows d e) (k : e ≤ d) :
    f.app lo hi = A.tr (le_refl 0) k :=
  (Band.Hom.congr_app ef lo hi).trans (Band.Hom.app_id _ le_rfl k)

lemma wing_tr (h : r ≤ s) (k : e ≤ d) (hd : 0 ≤ d) (he : 0 ≤ e) :
    wing m r hd ≫ (toAdic R p).map ((X.band p).tr (le_refl 0) k) =
      ofLE _ _ ((m.slot 0).mono h 0) ≫ wing m s he := by
  have z : (0 : Caps) (.finite p) = -0 := by simp
  have w := wing_map m m (Hom.Pays.id X h (Below.refl 0)) (.id le_rfl) (.id k)
    le_rfl le_rfl z z.le hd he
  erw [knot (id_band p X) _ _ k,
    bow ((m.slot 0).mono h 0) ((reefswell R p p).map_id X)] at w
  exact w

lemma wing_up (h : r ≤ s) (hd : 0 ≤ d) :
    ofLE _ _ ((m.slot 0).mono h 0) ≫ wing m s hd = wing m r hd := by
  rw [← wing_tr m h le_rfl hd hd, BandData.tr_refl, (toAdic R p).map_id, comp_id]

end BSD.P4.Landing

end OAI.NumberTheory.BirchSwinnertonDyer
