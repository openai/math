module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Restrict

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq
namespace BSD.P4.Wide.Band

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]

lemma Local.int_depth [∀ a b : C, TopologicalSpace (a ⟶ b)]
    [IsTopCat C] {X : Band C} {U : C} (x : X.Local U) :
    ∃ k : ℤ, x.Depth k :=
  let ⟨_,hx⟩ := x.exists_depth
  ⟨_,hx.mono (Int.floor_le _)⟩

variable [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]


variable {X Y Z : Band C} {U U' : C} {i j k l m n : ℤ}



/-! # Coherent splittings into Laurent coordinates -/

def ballEmbedding (n : ℕ) :
    {i : ℤ // i.natAbs ≤ n} ↪ Fin (n+n+1) where
  toFun i := ⟨(i.1 + (n:ℤ)).toNat, by omega⟩
  inj' i j h := by
    simp only [Fin.mk.injEq] at h
    exact Subtype.ext (by omega)

abbrev intShape : Shape where
  ι := ℤ
  d i := i
  finite n := Finite.of_injective _ (ballEmbedding n).injective
  moderate := by
    have m : Moderate (fun n : ℕ => ell n) (fun n => n) := Poly.refl _
    apply ((m.add m).add (Moderate.const _ 1)).of_le'
    intro n
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have h := Nat.card_le_card_of_injective _ (ballEmbedding n).injective
    rw [Nat.card_fin] at h
    exact_mod_cast h

abbrev LA (X : Band C) : DSeq C :=
  ⟨intShape, fun i : ℤ => X.B i (↑(i+1 : ℤ) : ℝ)⟩

structure Coords (X : Band C) where
  incl (k l : ℤ) : core (X.B k l) ⟶ X.LA
  proj (k l : ℤ) : X.LA ⟶ core (X.B k l)
  proj_incl (k l : ℤ) : proj k l ≫ incl k l = X.LA.mask (X.LA.mid k l)
  incl_proj_tr {i j k l : ℤ} (a : (k:ℝ) ≤ i) (b : (l:ℝ) ≤ j) :
    incl i j ≫ proj k l = coreMap (X.tr a b)
  incl_unit (i : ℤ) : incl i (i+1) = X.LA.ιCore i

attribute [reassoc (attr := simp)] Coords.proj_incl
attribute [reassoc] Coords.incl_proj_tr Coords.incl_unit

namespace Coords

variable (c : X.Coords)

@[reassoc (attr := simp)]
lemma incl_proj (k l : ℤ) : c.incl k l ≫ c.proj k l = 𝟙 _ := by
  rw [c.incl_proj_tr le_rfl le_rfl, X.tr_refl, coreMap_id]

instance : Mono (c.incl k l) :=
  ⟨fun _ _ e => by simpa using congrArg (· ≫ c.proj k l) e⟩

instance : Epi (c.proj k l) :=
  ⟨fun _ _ e => by simpa using congrArg (c.incl k l ≫ ·) e⟩

@[reassoc (attr := simp)]
lemma incl_mask (k l : ℤ) : c.incl k l ≫ X.LA.mask (X.LA.mid k l) = c.incl k l := by
  rw [← c.proj_incl, c.incl_proj_assoc]

@[reassoc (attr := simp)]
lemma mask_proj (k l : ℤ) : X.LA.mask (X.LA.mid k l) ≫ c.proj k l = c.proj k l := by
  rw [← c.proj_incl, Category.assoc, c.incl_proj, Category.comp_id]

lemma incl_mid {u} (h : c.incl k l i u ≠ 0) : k ≤ i ∧ i < l :=
  (comp_mask_eq_self_iff ..).mp (c.incl_mask k l) h

lemma proj_mid {u} (h : c.proj k l u i ≠ 0) : k ≤ i ∧ i < l :=
  (mask_comp_eq_self_iff ..).mp (c.mask_proj k l) h

lemma incl_drop (k l : ℤ) : (c.incl k l).Drop (-(k:ℝ)) := by
  intro i u h
  simpa using (c.incl_mid h).1

lemma proj_drop (k l : ℤ) : (c.proj k l).Drop (l:ℝ) := by
  intro u i h
  simpa using (c.proj_mid h).2.le

lemma incl_allows (k l : ℤ) : (c.incl k l).Allows 0 k :=
  fun _ _ h _ => (c.incl_mid h).1

@[reassoc] lemma proj_unit (i : ℤ) : c.proj i (i+1) = X.LA.πCore i := by
  rw [← Category.comp_id (c.proj ..), ← ιCore_πCore (X:=X.LA) i,
      ← c.incl_unit, c.proj_incl_assoc, mask_πCore]
  exact ⟨le_rfl, lt_add_one i⟩

@[reassoc]
lemma incl_mask_of_le (p : ℤ → Prop) (h : ∀ i, k ≤ i → i < l → p i) :
    c.incl k l ≫ X.LA.mask p = c.incl k l :=
  (comp_mask_eq_self_iff ..).mpr fun _ _ g => h _ (c.incl_mid g).1 (c.incl_mid g).2

@[reassoc]
lemma mask_proj_of_le (p : ℤ → Prop) (h : ∀ i, k ≤ i → i < l → p i) :
    X.LA.mask p ≫ c.proj k l = c.proj k l :=
  (mask_comp_eq_self_iff ..).mpr fun _ _ g => h _ (c.proj_mid g).1 (c.proj_mid g).2

@[reassoc (attr := simp)]
lemma tr_incl (h : (i:ℝ) ≤ k) (l : ℤ) :
    coreMap (X.tr h le_rfl) ≫ c.incl i l = c.incl k l := by
  rw [← c.incl_proj_tr, Category.assoc, c.proj_incl, incl_mask_of_le]
  exact fun _ a b => ⟨(Int.cast_le.mp h).trans a,b⟩

@[reassoc (attr := simp)]
lemma proj_tr (k : ℤ) (h : (j:ℝ) ≤ l) :
    c.proj k l ≫ coreMap (X.tr le_rfl h) = c.proj k j := by
  rw [← c.incl_proj_tr, c.proj_incl_assoc, mask_proj_of_le]
  exact fun _ a b => ⟨a,b.trans_le (Int.cast_le.mp h)⟩

/-- Projection transition for a deep column. -/
@[reassoc]
lemma proj_tr_col {f : core U ⟶ X.LA} (hf : f.Allows 0 k)
    (a : (i:ℝ) ≤ k) (b : (j:ℝ) ≤ l) :
    f ≫ c.proj k l ≫ coreMap (X.tr a b) = f ≫ c.proj i j := by
  rw [← c.incl_proj_tr, c.proj_incl_assoc]
  nth_rw 1 [← c.mask_proj i j]
  rw [mask_comp_assoc]
  nth_rw 2 [← (col_allows_iff _).mp hf]
  nth_rw 2 [← c.mask_proj i j]
  rw [Category.assoc, mask_comp_assoc]
  have : (fun x => X.LA.mid k l x ∧ X.LA.mid i j x) =
      (fun x => X.LA.ge k x ∧ X.LA.mid i j x) :=
    funext fun _ => propext
      ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.2.trans_le (Int.cast_le.mp b)⟩,h.2⟩⟩
  rw [this]

/-- Band-middle identification. -/
def iso (k l : ℤ) : core (X.B k l) ≅ X.LA.middle k l where
  hom := c.incl k l ≫ X.LA.proj _
  inv := X.LA.incl _ ≫ c.proj k l
  hom_inv_id := by simp
  inv_hom_id := by simp

@[reassoc (attr := simp)] lemma iso_hom_incl (k l : ℤ) :
    (c.iso k l).hom ≫ X.LA.incl _ = c.incl k l := by simp [iso]

@[reassoc (attr := simp)] lemma proj_iso_inv (k l : ℤ) :
    X.LA.proj _ ≫ (c.iso k l).inv = c.proj k l := by simp [iso]

@[reassoc (attr := simp)] lemma proj_iso_hom (k l : ℤ) :
    c.proj k l ≫ (c.iso k l).hom = X.LA.proj _ := by simp [iso]

@[reassoc (attr := simp)] lemma iso_inv_incl (k l : ℤ) :
    (c.iso k l).inv ≫ c.incl k l = X.LA.incl _ := by simp [iso]

variable {f g : core U ⟶ X.LA}

lemma proj_zero (hf : f.Allows 0 k) :
    f ≫ c.proj k l = 0 ↔ f.Allows 0 l := by
  rw [← cancel_mono (c.incl k l),Category.assoc,c.proj_incl,Limits.zero_comp]
  constructor
  · intro h i u e _
    by_contra! a
    have := ent_congr h i u
    rw [comp_mask_apply _ _ _ _ ⟨hf e le_rfl,a⟩] at this
    exact e this
  intro n
  apply col_ext
  intro i
  by_cases h : X.LA.mid k l i
  · rw [comp_mask_apply _ _ _ _ h]
    exact n.eq_zero le_rfl h.2
  · rw [comp_mask_apply_zero _ _ _ _ h]; rfl

lemma proj_ext (hf : f.Allows 0 k) (hg : g.Allows 0 k)
    (h : ∀ l, f ≫ c.proj k l = g ≫ c.proj k l) : f = g := by
  apply col_ext
  intro i
  let n := X.LA.d i + 1
  have a := (c.proj_zero (l:=n) (hf.sub hg)).mp (by rw [Preadditive.sub_comp,h,sub_self])
  exact sub_eq_zero.mp (a.eq_zero (x:=()) le_rfl (lt_add_one _))

/-- Tail as limit of longer and longer bands. -/
lemma proj_exists (u : ∀ l : ℤ, core U ⟶ core (X.B k l))
    (h : ∀ {l j : ℤ} (a : (j:ℝ) ≤ l), u l ≫ coreMap (X.tr le_rfl a) = u j) :
    ∃ f : core U ⟶ X.LA, f.Allows 0 k ∧ ∀ l, f ≫ c.proj k l = u l := by
  let v (l : ℤ) := u l ≫ c.incl k l
  have sup (l) : v l ≫ X.LA.mask (X.LA.mid k l) = v l := by simp [v]
  have ent (l) : ∀ ⦃i u'⦄, (v l) i u' ≠ 0 → X.LA.mid k l i :=
    (comp_mask_eq_self_iff ..).mp (sup l)
  let f : core U ⟶ X.LA :=
    X.LA.col (fun i : ℤ => (v (i+1)) i ()) ⟨k,fun _ e => (ent _ e).1⟩
  refine ⟨f, ?_, fun l => ?_⟩
  · rintro i ⟨⟩ e _; exact (ent _ e).1
  rw [← cancel_mono (c.incl k l), Category.assoc, proj_incl]
  apply col_ext
  intro i
  change _ = (v l) i ()
  by_cases a : X.LA.mid k l i
  · rw [comp_mask_apply _ _ _ _ a]
    let j := X.LA.d i + 1
    have b : (j:ℝ) ≤ l := Int.cast_le.mpr (Int.add_one_le_iff.mpr a.2)
    have e : v j = v l ≫ X.LA.mask (X.LA.mid k j) := by
      dsimp only [v]
      rw [← h b, ← c.proj_incl, Category.assoc,
          ← c.incl_proj_tr, Category.assoc, Category.assoc]
    change (v j) i () = _
    rw [e, comp_mask_apply _ _ _ _ ⟨a.1,lt_add_one _⟩]
  · rw [comp_mask_apply_zero _ _ _ _ a]
    exact (by_contra fun e => a (ent _ e)).symm


/-! ## Elements and columns -/

variable {x y : X.Local U}

structure CorrespondsAt (k : ℤ) (x : X.Local U) (f : core U ⟶ X.LA) : Prop where
  depth : x.Depth k
  allows : f.Allows 0 k
  eq (l : ℤ) : f ≫ c.proj k l = coreMap (x.app depth l)

attribute [reassoc] CorrespondsAt.eq

def Corresponds (x : X.Local U) (f : core U ⟶ X.LA) : Prop :=
  ∃ k, c.CorrespondsAt k x f

variable {c}

lemma Corresponds.iff (h : c.Corresponds x f) (l : ℤ) : f.Allows 0 l ↔ x.Depth l := by
  obtain ⟨k,e⟩ := h
  rw [← c.proj_zero e.allows, e.eq, ← Local.app_eq_zero e.depth,
      ← coreMap_zero, coreMap_injective.eq_iff]

@[reassoc]
lemma Corresponds.eq (h : c.Corresponds x f) (hx : x.Depth k) (l : ℤ) :
    f ≫ c.proj k l = coreMap (x.app hx l) := by
  have hf := (h.iff _).mpr hx
  obtain ⟨i,e⟩ := h
  rcases le_total (k:ℝ) i with a|a
  · rw [← c.proj_tr_col (l:=l) e.allows a le_rfl, ← Category.assoc, e.eq,
        coreMap_comp, Local.app_tr]
  · rw [← cancel_mono (c.incl k l), ← c.tr_incl a, Category.assoc,
        c.proj_tr_col_assoc hf, e.eq_assoc,
        coreMap_comp_assoc, Local.app_tr]

lemma Corresponds.unique (h : c.Corresponds x f) (h' : c.Corresponds x g) : f = g :=
  let ⟨_,e⟩ := h
  c.proj_ext e.allows ((h'.iff _).mpr e.depth) fun l => by rw [e.eq,h'.eq e.depth]

lemma Corresponds.inj (h : c.Corresponds x f) (h' : c.Corresponds y f) : x = y := by
  obtain ⟨k,e⟩ := h
  have hy := (h'.iff _).mp e.allows
  refine Local.ext_at e.depth hy fun l => ?_
  have : x.app e.depth ⌈l⌉ = y.app hy ⌈l⌉ :=
    coreMap_injective (by rw [← e.eq, h'.eq hy])
  rw [← x.app_tr e.depth le_rfl (Int.le_ceil l),this,y.app_tr]

variable (c)

lemma exists_col (x : X.Local U) : ∃ f, c.Corresponds x f :=
  let ⟨k,hx⟩ := x.int_depth
  let ⟨f,hf,e⟩ := c.proj_exists (fun l => coreMap (x.app hx l)) (by simp)
  ⟨f,k,hx,hf,e⟩

lemma exists_element (f : core U ⟶ X.LA) : ∃ x, c.Corresponds x f := by
  obtain ⟨k,hf⟩ := f.literal.fwd 0
  let u (l : ℤ) := (f ≫ c.proj k l) () ()
  have eq (l) : coreMap (u l) = f ≫ c.proj k l := coreMap_of_hom _
  have tr {j l : ℤ} (a : (j:ℝ) ≤ l) : u l ≫ X.tr le_rfl a = u j :=
    coreMap_injective (by rw [← coreMap_comp,eq,eq,Category.assoc,proj_tr])
  let v (l : ℝ) := u ⌈l⌉ ≫ X.tr le_rfl (Int.le_ceil l)
  have hv : Local.Coherent v := by
    intro l j a; dsimp only [v]
    rw [← tr (Int.cast_le.mpr (Int.ceil_mono a))]
    simp
  refine ⟨Local.of v hv,k,Local.of_depth v hv,hf,fun l => ?_⟩
  rw [Local.of_app]
  dsimp only [v]
  rw [tr, eq]

lemma Corresponds.add {c : X.Coords} (h : c.Corresponds x f) (h' : c.Corresponds y g) :
    c.Corresponds (x+y) (f+g) := by
  obtain ⟨i,a,b⟩ := x.both y
  have hx := a.mono (Int.floor_le i)
  have hy := b.mono (Int.floor_le i)
  refine ⟨_,hx.add hy,((h.iff _).mpr hx).add ((h'.iff _).mpr hy),fun l => ?_⟩
  rw [Preadditive.add_comp,h.eq hx,h'.eq hy,Local.add_app hx hy,coreMap_add]

/-- Elements are precisely columns. -/
def col : X.Local U ≃+ (core U ⟶ X.LA) where
  toFun x := (c.exists_col x).choose
  invFun f := (c.exists_element f).choose
  left_inv x := (c.exists_element _).choose_spec.inj (c.exists_col x).choose_spec
  right_inv f := (c.exists_col _).choose_spec.unique (c.exists_element f).choose_spec
  map_add' x y := (c.exists_col _).choose_spec.unique
    ((c.exists_col x).choose_spec.add (c.exists_col y).choose_spec)

lemma corresponds_col (x : X.Local U) : c.Corresponds x (c.col x) :=
  (c.exists_col x).choose_spec

lemma col_eq (hx : x.Depth k) (hf : f.Allows 0 k)
    (e : ∀ l : ℤ, f ≫ c.proj k l = coreMap (x.app hx l)) : c.col x = f :=
  (c.corresponds_col x).unique ⟨_,hx,hf,e⟩

lemma col_allows : (c.col x).Allows 0 k ↔ x.Depth k :=
  (c.corresponds_col x).iff k

@[reassoc] lemma col_proj (hx : x.Depth k) (l : ℤ) :
    c.col x ≫ c.proj k l = coreMap (x.app hx l) :=
  (c.corresponds_col x).eq hx l

@[reassoc] lemma col_pre (x : X.Local U) (a : U' ⟶ U) :
    c.col (x.pre a) = coreMap a ≫ c.col x := by
  obtain ⟨k,hx⟩ := x.int_depth
  apply c.col_eq (hx.pre a)
  · exact ((coreMap_drop a).allows (by simp)).comp (c.col_allows.mpr hx)
  · intro; rw [Category.assoc,c.col_proj hx,coreMap_comp,Local.pre_app hx]

lemma col_symm_depth : (c.col.symm f).Depth k ↔ f.Allows 0 k := by
  rw [← c.col_allows,AddEquiv.apply_symm_apply]

@[reassoc] lemma col_symm_app (hf : f.Allows 0 k) (l : ℤ) :
    coreMap ((c.col.symm f).app (c.col_symm_depth.mpr hf) l) = f ≫ c.proj k l := by
  rw [← c.col_proj,AddEquiv.apply_symm_apply]

lemma col_symm_comp (f : core U ⟶ X.LA) (a : U' ⟶ U) :
    c.col.symm (coreMap a ≫ f) = (c.col.symm f).pre a :=
  c.col.injective (by simp [col_pre])

end Coords
end BSD.P4.Wide.Band

end OAI.NumberTheory.BirchSwinnertonDyer
