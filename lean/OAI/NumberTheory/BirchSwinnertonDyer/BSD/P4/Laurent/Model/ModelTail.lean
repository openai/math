module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.ModelTame

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq
namespace BSD.P4.Laurent
open Wide

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]


variable {V : Type}



namespace Model
section

variable {X : Wide V C} {c : X.Coords} {s : Finset V} {a b : Pole V}
  {U : C} {D : DSeq C} (M : Model c s a)

/-! ## Γ tails are genuine sections -/

def descCols (f : ∀ i, core (M.Γ.obj i) ⟶ D) : M.Γ ⟶ D :=
  fromCols f fun _ => ⟨1,fun i e => ((M.Γ_nonpos i).not_gt (zero_lt_one.trans_le e)).elim⟩

@[reassoc (attr := simp)] lemma desc_cols (f : ∀ i, core (M.Γ.obj i) ⟶ D) (i) :
    M.Γ.ιCore i ≫ M.descCols f = f i :=
  ιCore_fromCols ..

section
variable {d : ℤ} (hd : M.H ≤ d)
include hd

lemma high_int : X.High (fill s a d) :=
  M.high_of_le (Int.cast_le.mpr hd)

abbrev full : core (X.E (fill s a d)) ⟶ M.Γ :=
  M.embed (M.high_int hd) (covers_fill ..)

lemma full_allows : (M.full hd).Allows 0 (-d) :=
  M.embed_allows _ _ (neg_nonpos.mpr (M.pos.le.trans hd)) (fun v hv => by simp [hv])

lemma gen_le {i} (h : -d ≤ M.Γ.d i) : M.genPole i ≤ fill s a d :=
  fill_mono _ _ (Int.cast_le.mpr (by rw [M.width_eq]; exact max_le hd (neg_le.mpr h)))

def fullInv : M.Γ.tail (-d) ⟶ core (X.E (fill s a d)) :=
  fromCols (fun i => coreMap (M.gen i.1) ≫ coreMap (X.inc (M.genHigh i.1) (M.gen_le hd i.2)))
    fun _ => ⟨1,fun i e => ((M.Γ_nonpos i.1).not_gt (zero_lt_one.trans_le e)).elim⟩

@[reassoc] lemma fullInv_full :
    M.fullInv hd ≫ M.full hd = M.Γ.incl _ :=
  ιCore_ext fun i => by
    rw [fullInv,full,ιCore_fromCols_assoc,Category.assoc,M.inc_embed,M.gen_embed,ιCore_incl]

def tailIso : core (X.E (fill s a d)) ≅ M.Γ.tail (-d) where
  hom := M.full hd ≫ M.Γ.proj _
  inv := M.fullInv hd
  hom_inv_id := by
    rw [← cancel_mono (M.full hd),Category.assoc,M.fullInv_full,
        Category.assoc,proj_incl,(col_allows_iff _).mp (M.full_allows hd),Category.id_comp]
  inv_hom_id := by rw [M.fullInv_full_assoc,incl_proj]

@[reassoc] lemma tailIso_incl : (M.tailIso hd).hom ≫ M.Γ.incl _ = M.full hd :=
  by simp [tailIso,(col_allows_iff _).mp (M.full_allows hd)]

lemma fullInv_drop : (M.fullInv hd).Drop 0 :=
  fun _ x _ => by simpa using M.Γ_nonpos x.1

end

lemma exists_embed (ξ : core U ⟶ M.Γ) :
    ∃ (b : Pole V) (hb : X.High b) (h : Covers s a b) (f : U ⟶ X.E b),
      ξ = coreMap f ≫ M.embed hb h := by
  obtain ⟨k,hk⟩ := ξ.literal.fwd 0
  let d := max M.H (-k)
  have hd : M.H ≤ d := le_max_left ..
  refine ⟨_,M.high_int hd,covers_fill ..,(ξ ≫ M.Γ.proj _ ≫ M.fullInv hd) () (),?_⟩
  rw [coreMap_of_hom,Category.assoc,Category.assoc,
      show M.embed .. = M.full hd from rfl,
      M.fullInv_full,proj_incl,
      (col_allows_iff _).mp (hk.mono le_rfl (neg_le.mpr (le_max_right ..)))]

/-! ## Extending a cocone -/

abbrev CoCone (X : Wide V C) (s : Finset V) (a : Pole V) (D : DSeq C) :=
  ∀ {b}, X.High b → Covers s a b → (core (X.E b) ⟶ D)

section
variable (f : CoCone X s a D)

def Natural : Prop :=
  ∀ ⦃b b'⦄ (hb : X.High b) (ab : b ≤ b') (h' : Covers s a b'),
    coreMap (X.inc hb ab) ≫ f (hb.mono ab) h' = f hb (h'.trans (.of_le ab))

def desc : M.Γ ⟶ D :=
  M.descCols fun i => coreMap (M.gen i) ≫ f (M.genHigh i) (M.genCovers i)

@[reassoc] lemma incl_desc {d : ℤ} (hd : M.H ≤ d) (hf : Natural f) :
    M.Γ.incl _ ≫ M.desc f =
    M.fullInv hd ≫ f (M.high_int hd) (covers_fill ..) :=
  ιCore_ext fun i => by
    rw [ιCore_incl_assoc,desc,M.desc_cols,fullInv,ιCore_fromCols_assoc,Category.assoc,hf]

@[reassoc] lemma full_desc {d : ℤ} (hd : M.H ≤ d) (hf : Natural f) :
    M.full hd ≫ M.desc f = f (M.high_int hd) (covers_fill ..) :=
  (cancel_epi (M.tailIso hd).inv).mp
    (show M.fullInv hd ≫ _ = _ from by rw [M.fullInv_full_assoc,M.incl_desc f hd hf]; rfl)

@[reassoc] lemma embed_desc (hf : Natural f) (hb : X.High b) (h : Covers s a b) :
    M.embed hb h ≫ M.desc f = f hb h := by
  obtain ⟨d,hd,g⟩ := h.exists_fill M.H
  rw [← M.inc_embed hb g (covers_fill ..),Category.assoc,
      show M.embed .. = M.full hd from rfl,
      M.full_desc f hd hf,hf]
end

end

/-! ## Tame tail isomorphism -/

namespace Tame

variable {T : TameSys C} [T.Law] {I J : Type} {u u' : I → ℝ} {w : J → ℝ}
  {k l : I → ℤ}
  {h : V → ℝ} {s : I → Finset V} {a b : I → Pole V} {X : I → Wide V C}
  {c : ∀ i, (X i).Coords} {M : ∀ i, Model (c i) (s i) (a i)}

lemma fullInv (hM : Tame T h u M) {d : I → ℤ} (md : Moderate u fun i => (d i:ℤ))
    (hd : ∀ i, (M i).H ≤ d i) :
    DSeq.Tame T u (fun i => (M i).fullInv (hd i)) := by
  refine .of_test (hM.Γ.restr _)
    (.core (hM.obj.here.E (hM.fill md) (fun i => (M i).high_int (hd i))))
    (.of_drop (.const _ 0) (fun i => (M i).fullInv_drop ..)) ?_
  intro J w r e y x _ mx
  have p := hM.test r e
  simp only [Model.fullInv,fromCols_apply,coreMap_comp,coreMap_apply]
  exact (p.gen _ mx).comp (p.obj.here.inc (p.genPole _ mx)
    (p.fill ((md.comp r).mono e)) ..)

/-- Criterion for tameness testing only individual moderately sized section columns. -/
lemma of_embed (hM : Tame T h u M) {D : I → DSeq C} {f : ∀ i, (M i).Γ ⟶ D i}
    (hD : RTame T u D)
    (test : ∀ (J : Type) (w : J → ℝ) (r : J → I), Poly w (fun j => u (r j)) →
      ∀ b, SmallPole h w b → ∀ (hb : ∀ j, (X (r j)).High (b j))
      (g : ∀ j, Covers (s (r j)) (a (r j)) (b j)), DSeq.Tame T w
      (fun j => (M (r j)).embed (b:=b j) (hb j) (g j) ≫ f (r j))) :
    DSeq.Tame T u f := by
  refine .of_test hM.Γ hD ?_ ?_
  · intro J w r e k mk
    apply Proper.combine
    · let d j := max (M (r j)).H (-k j)
      have hd : ∀ j, (M (r j)).H ≤ d j := fun j => le_max_left ..
      have p := hM.test r e
      have md : Moderate w (fun j => d j) := p.mH.int_max mk.int_neg
      have q := (p.fullInv md hd).comp (test _ _ r e _ (p.fill md)
        (fun j => (M (r j)).high_int (hd j)) (fun _ => covers_fill ..))
      have a : DSeq.Tame T w
          (fun j => (M (r j)).Γ.incl ((M (r j)).Γ.ge (-d j)) ≫ f (r j)) :=
        q.congr fun j => (M (r j)).fullInv_full_assoc (hd j) _
      obtain ⟨l,ml,b⟩ := a.proper.fwd mk
      refine ⟨l,ml,fun j y x g i => ?_⟩
      have z : -d j ≤ k j := neg_le.mpr (le_max_right ..)
      exact b j (x:=⟨x,z.trans i⟩) (by simpa using g) i
    · exact ⟨fun _ => 1,.const _ _,fun j _ x _ e =>
        (((M _).Γ_nonpos x).not_gt (zero_lt_one.trans_le e)).elim⟩
  intro J w r e y x my mx
  have p := hM.test r e
  have q := (p.coreMap_gen x mx).comp (test _ _ r e _ (p.genPole x mx)
    (fun j => (M (r j)).genHigh _) (fun j => (M (r j)).genCovers _))
  exact (q.get y (fun _ => ()) my (.const _ (0:ℤ))).congr fun j =>
    by rw [gen_embed_assoc,ιCore_comp_apply]

end Tame

/-! ## Extended expansions and closed reads -/

section

variable {X : Wide V C} {c : X.Coords} {s : Finset V} {a b : Pole V}
  {U : C} {D : DSeq C} (M : Model c s a)

def exp (v : V) : M.Γ ⟶ (X.band v).LA :=
  M.desc (fun hb _ => c.expand v hb)

@[reassoc (attr := simp)] lemma embed_exp (hb : X.High b) (h : Covers s a b) (v : V) :
    M.embed hb h ≫ M.exp v = c.expand v hb :=
  M.embed_desc (fun hb _ => c.expand v hb) (fun _ _ _ _ _ => c.inc_expand ..) hb h

@[reassoc (attr := simp)] lemma incl_σπ (v : s) :
    M.incl ≫ σπ _ v = M.exp v :=
  M.embed_ext (by simp)

instance (v : V) : Mono (M.exp v) := by
  suffices key : ∀ {U : C} (f : core U ⟶ M.Γ), f ≫ M.exp v = 0 → f = 0 by
    constructor
    intro D f g e
    apply ιCore_ext
    intro x; rw [← sub_eq_zero]
    apply key
    simp [Preadditive.sub_comp,e]
  intro U f
  obtain ⟨_,hb,h,g,rfl⟩ := M.exists_embed f
  rw [Category.assoc,embed_exp]
  intro e
  have : coreMap g = 0 := (cancel_mono (c.expand v hb)).mp (by simpa using e)
  rw [this,Limits.zero_comp]

variable {v : V}

lemma exp_allows {k : ℤ} (hv : v ∉ s) (hk : (k:ℝ) ≤ -a v) (j : ℤ) :
    (M.exp v).Allows j k := by
  rw [allows_iff]
  intro i _
  rw [← M.gen_embed i,Category.assoc,embed_exp]
  exact ((coreMap_drop _).allows (by simp)).comp
    (c.expand_allows _ _ (hk.trans (neg_le_neg (M.genCovers i hv))))

lemma exp_drop_mem (hv : v ∈ s) : (M.exp v).Drop M.H := by
  change (M.exp (⟨v,hv⟩ : s)).Drop _
  rw [← M.incl_σπ]
  simpa using M.incl_drop.comp (σπ_drop (X.areas s) ⟨v,hv⟩)

lemma exp_drop_notMem (hv : v ∉ s) : (M.exp v).Drop (a v + 1) := by
  intro y x e
  have p : (⌊-a v⌋:ℝ) ≤ _ := Int.cast_le.mpr (M.exp_allows hv (Int.floor_le _) _ e le_rfl)
  have q : (M.Γ.d x:ℝ) ≤ 0 := by exact_mod_cast M.Γ_nonpos x
  linarith [Int.lt_floor_add_one (-a v)]

section
variable (hv : v ∉ s) {k : ℝ} (l : ℝ) (hk : k ≤ -a v)

/-- Read at a closed place. -/
def read : M.Γ ⟶ core ((X.band v).B k l) :=
  M.desc (fun hb h => coreMap (X.read v l hb (hk.trans (neg_le_neg (h hv)))))

@[reassoc (attr := simp)] lemma embed_read (hb : X.High b) (h : Covers s a b) :
    M.embed hb h ≫ M.read hv l hk = coreMap (X.read v l hb (hk.trans (neg_le_neg (h hv)))) :=
  M.embed_desc (fun hb h => coreMap (X.read v l hb (hk.trans (neg_le_neg (h hv)))))
    (by intro; simp) hb h

@[reassoc] lemma read_tr {k' l'} (e : k' ≤ k) (g : l' ≤ l) :
    M.read hv l hk ≫ coreMap (X.localData v |>.tr e g) = M.read hv l' (e.trans hk) :=
  M.embed_ext (by simp)

lemma read_drop : (M.read hv l hk).Drop 0 :=
  fun _ x _ => by simpa using M.Γ_nonpos x
end

@[reassoc] lemma exp_proj (hv : v ∉ s) {k : ℤ} (l : ℤ) (hk : (k:ℝ) ≤ -a v) :
    M.exp v ≫ (c.band v).proj k l = M.read hv l hk :=
  M.embed_ext fun hb h => by
    rw [embed_exp_assoc,embed_read,c.expand_proj _ _ (hk.trans (neg_le_neg (h hv)))]

end

namespace Tame

variable {T : TameSys C} [T.Law] {I J : Type} {u u' : I → ℝ} {w : J → ℝ}
  {k l : I → ℤ}
  {h : V → ℝ} {s : I → Finset V} {a b : I → Pole V} {X : I → Wide V C}
  {c : ∀ i, (X i).Coords} {M : ∀ i, Model (c i) (s i) (a i)}

variable {v : I → V}

lemma exp (hM : Tame T h u M) (mv : Moderate u fun i => h (v i)) :
    DSeq.Tame T u (fun i => (M i).exp (v i)) := by
  apply hM.of_embed (hM.coords.band mv).LA
  intro J w r e b mb hb g
  simp only [embed_exp]
  exact (hM.test r e).coords.expand ((mv.comp r).mono e) mb hb

lemma read (hM : Tame T h u M) (mv : Moderate u fun i => h (v i))
    {k l : I → ℝ} (mk : Moderate u k) (ml : Moderate u l)
    (hv : ∀ i, v i ∉ s i) (hk : ∀ i, k i ≤ -a i (v i)) :
    DSeq.Tame T u (fun i => (M i).read (hv i) (l i) (hk i)) := by
  have p := (hM.obj.band mv).here.B mk ml
  apply hM.of_embed (.core p)
  intro J w r e b mb hb g
  have q := hM.obj r e
  simp only [embed_read]
  exact .coreMap (q.E mb hb) ((p.reindex r).mono e)
    (q.read ((mv.comp r).mono e) mb ((mk.comp r).mono e) ((ml.comp r).mono e) hb _)

end Tame
end Model
end BSD.P4.Laurent

end OAI.NumberTheory.BirchSwinnertonDyer
