module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.Model.ModelTail

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq
namespace BSD.P4

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]

namespace Wide.Hom

variable {V : Type} {X Y : Wide V C} in
def AllowsOff (f : X ⟶ Y) (s : Finset V) (a b : Pole V) : Prop :=
  ∀ ⦃v⦄, v ∉ s → (f.localMap v).Allows (-a v) (-b v)

lemma Allows.off [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {V : Type} {X Y : Wide V C} {a b : Pole V} {f : X ⟶ Y}
    (h : f.Allows a b) (s : Finset V) : f.AllowsOff s a b :=
  fun v _ => h v

namespace AllowsOff

lemma id [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {V : Type} {s : Finset V} {a b : Pole V}
    (X : Wide V C) (h : Covers s b a) : AllowsOff (𝟙 X) s a b :=
  fun _ e => .id _ (neg_le_neg (h e))

lemma comp [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {V : Type} {X Y Z : Wide V C} {s : Finset V} {a b z : Pole V} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : f.AllowsOff s a b) (h' : g.AllowsOff s b z) :
    AllowsOff (f ≫ g) s a z :=
  fun _ e => (h e).comp (h' e)

lemma mono [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {V : Type} {X Y : Wide V C} {s : Finset V} {a b : Pole V} {f : X ⟶ Y}
    (h : f.AllowsOff s a b) {a' b'} (p : Covers s a a') (q : Covers s b' b) :
    f.AllowsOff s a' b' :=
  fun _ e => (h e).mono (neg_le_neg (p e)) (neg_le_neg (q e))

lemma subset [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {V : Type} {X Y : Wide V C} {s t : Finset V} {a b : Pole V} {f : X ⟶ Y}
    (h : f.AllowsOff s a b) (e : s ⊆ t) : f.AllowsOff t a b :=
  fun _ g => h (fun x => g (e x))

open Laurent

lemma extend [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {V : Type} {X Y : Wide V C} {s : Finset V} {a b z : Pole V} {f : X ⟶ Y}
    (h : f.AllowsOff s a b) (hs : s.Nonempty) (p : Covers s a z) :
    ∃ w, Y.High w ∧ Covers s b w ∧ f.Allows z w := by
  choose k hk using fun v => (f.localMap v).low (-z v)
  obtain ⟨n,hn⟩ := (s.finite_toSet.image (fun v => -k v)).bddAbove
  let d := max (radius Y s b : ℝ) n
  refine ⟨fill s b d,(radius_high Y b hs).mono (fill_mono _ _ (le_max_left ..)),covers_fill ..,fun v => ?_⟩
  by_cases e : v ∈ s
  · rw [fill_mem _ _ _ e]
    exact (hk v).mono le_rfl (neg_le.mpr ((hn ⟨v,e,rfl⟩).trans (le_max_right ..)))
  · rw [fill_notMem _ _ _ e]
    exact (h e).mono (neg_le_neg (p e)) le_rfl

lemma zero [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {V : Type} [Nonempty V]
    (X Y : Wide V C) (s : Finset V) (a b : Pole V) :
    AllowsOff (0 : X ⟶ Y) s a b :=
  fun _ _ => .zero ..

lemma add [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {V : Type} {X Y : Wide V C} {s : Finset V} {a b : Pole V} {f f' : X ⟶ Y} [Nonempty V]
    (h : f.AllowsOff s a b) (h' : f'.AllowsOff s a b) :
    AllowsOff (f+f') s a b :=
  fun _ e => (h e).add (h' e)

lemma neg [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {V : Type} {X Y : Wide V C} {s : Finset V} {a b : Pole V} {f : X ⟶ Y} [Nonempty V]
    (h : f.AllowsOff s a b) : AllowsOff (-f) s a b :=
  fun _ e => (h e).neg

lemma sub [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {V : Type} {X Y : Wide V C} {s : Finset V} {a b : Pole V} {f f' : X ⟶ Y} [Nonempty V]
    (h : f.AllowsOff s a b) (h' : f'.AllowsOff s a b) :
    AllowsOff (f-f') s a b := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

end AllowsOff
end Hom
end Wide

variable [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
variable {V : Type}

namespace Laurent.Model
open Wide

section
variable {X X' X'' : Wide V C} {c : X.Coords} {c' : X'.Coords} {c'' : X''.Coords}
  {s : Finset V} {a a' a'' b b' : Pole V}
  (M : Model c s a) (N : Model c' s a') (N' : Model c'' s a'')
  {f : X ⟶ X'} {g : X' ⟶ X''}

/-- Formula on Γ. Functorial with allowance at closed places. -/
def actΓ (f : X ⟶ X') : M.Γ ⟶ N.Γ :=
  M.incl ≫ f.LA c c' s ≫ N.ret

/-- Formula on Y. Functorial with allowance at closed places. -/
def actY (f : X ⟶ X') : M.Y ⟶ N.Y :=
  M.sec ≫ f.LA c c' s ≫ N.proj

@[reassoc] lemma embed_actΓ (hb : X.High b) (p : Covers s a b)
    (hb' : X'.High b') (p' : Covers s a' b') (e : f.Allows b b') :
    M.embed hb p ≫ M.actΓ N f = coreMap (f.onE hb hb' e) ≫ N.embed hb' p' := by
  rw [actΓ,M.embed_incl_assoc,c.expandAll_LA_assoc s c' f hb hb' e]
  rfl

@[reassoc] lemma preserves (h : f.AllowsOff s a a') :
    M.incl ≫ f.LA c c' s ≫ N.proj = 0 :=
  M.embed_ext fun hb p => by
    obtain ⟨_,hb',p',e⟩ := h.extend M.nonempty p
    rw [M.embed_incl_assoc,c.expandAll_LA_assoc s c' f hb hb' e,N.expand_proj hb' p']
    simp

@[reassoc] lemma actΓ_incl (h : f.AllowsOff s a a') :
    M.actΓ N f ≫ N.incl = M.incl ≫ f.LA c c' s := by
  rw [actΓ, ← Category.assoc, Category.assoc]
  exact N.factor_incl _ (by rw [Category.assoc,M.preserves N h])

@[reassoc] lemma proj_actY (h : f.AllowsOff s a a') :
    M.proj ≫ M.actY N f = f.LA c c' s ≫ N.proj :=
  M.factor_proj _ (M.preserves N h)

@[reassoc] lemma actΓ_exp (h : f.AllowsOff s a a') (v : V) :
    M.actΓ N f ≫ N.exp v =
    M.exp v ≫ (f.localMap v).laurent (c.band v) (c'.band v) :=
  M.embed_ext fun hb p => by
    obtain ⟨_,hb',p',e⟩ := h.extend M.nonempty p
    rw [M.embed_actΓ_assoc N hb p hb' p' e,N.embed_exp,M.embed_exp_assoc,
        c.expand_laurent v c' f hb hb' e]

@[reassoc] lemma actΓ_read (h : f.AllowsOff s a a') {v : V} (hv : v ∉ s)
    {k k' l l' : ℝ} (hk : k ≤ -a v) (hk' : k' ≤ -a' v)
    (u : (f.localMap v).Allows k k') (w : (f.localMap v).Allows l l') :
    M.actΓ N f ≫ N.read hv l' hk' =
    M.read hv l hk ≫ coreMap ((f.localMap v).app u w) :=
  M.embed_ext fun hb p => by
    obtain ⟨_,hb',p',e⟩ := h.extend M.nonempty p
    rw [M.embed_actΓ_assoc N hb p hb' p' e,N.embed_read,M.embed_read_assoc,
      coreMap_comp,coreMap_comp,f.read_app']

@[simp] lemma actΓ_id : M.actΓ M (𝟙 _) = 𝟙 _ := by simp [actΓ]
@[simp] lemma actY_id : M.actY M (𝟙 _) = 𝟙 _ := by simp [actY]

@[reassoc] lemma actΓ_comp (hf : f.AllowsOff s a a') (g : X' ⟶ X'') :
    M.actΓ N f ≫ N.actΓ N' g = M.actΓ N' (f ≫ g) := by
  nth_rw 2 [actΓ]
  rw [actΓ_incl_assoc M N hf,Wide.Hom.LA_comp_assoc]; rfl

@[reassoc] lemma actY_comp (f : X ⟶ X') (hg : g.AllowsOff s a' a'') :
    M.actY N f ≫ N.actY N' g = M.actY N' (f ≫ g) := by
  rw [actY,Category.assoc,Category.assoc,proj_actY N N' hg,Wide.Hom.LA_comp_assoc]; rfl

lemma actΓ_drop (d : ℝ)
    (h : ∀ v ∈ s, ((f.localMap v).laurent (c.band v) (c'.band v)).Drop d) :
    (M.actΓ N f).Drop (M.H + (d + N.H)) :=
  M.incl_drop.comp ((DSeq.Hom.Drop.sigmaMap (fun v : s => h v v.2)).comp N.ret_drop)

lemma actY_drop (d : ℝ)
    (h : ∀ v ∈ s, ((f.localMap v).laurent (c.band v) (c'.band v)).Drop d) :
    (M.actY N f).Drop (M.H + (d + N.H)) :=
  M.sec_drop.comp ((DSeq.Hom.Drop.sigmaMap (fun v : s => h v v.2)).comp N.proj_drop)

lemma actΓ_allows {k l : ℤ} (hk : k ≤ -M.H) (hl : l ≤ 0)
    (h : ∀ v ∈ s, (f.localMap v).Allows k l) :
    (M.actΓ N f).Allows k l :=
  (M.incl_allows hk).comp
    ((show (f.LA c c' s).Allows k l from
      .sigmaMap (fun v => (h v v.2).laurent ..)).comp (N.ret_allows hl))

lemma actY_allows {k l : ℤ} (hk : 0 < k) (hl : N.H ≤ l)
    (h : ∀ v ∈ s, (f.localMap v).Allows k l) :
    (M.actY N f).Allows k l :=
  (M.sec_allows hk).comp
    ((show (f.LA c c' s).Allows k l from
      .sigmaMap (fun v => (h v v.2).laurent ..)).comp (N.proj_allows hl))

variable [Nonempty V]

@[simp] lemma actΓ_zero : M.actΓ N 0 = 0 := by simp [actΓ]

lemma actΓ_add (f g : X ⟶ X') :
    M.actΓ N (f+g) = M.actΓ N f + M.actΓ N g := by
  simp only [actΓ, Wide.Hom.LA_add,Preadditive.add_comp,Preadditive.comp_add]

def actΓAddHom : (X ⟶ X') →+ (M.Γ ⟶ N.Γ) where
  toFun := M.actΓ N
  map_zero' := M.actΓ_zero N
  map_add' := M.actΓ_add N

lemma actΓ_neg (f : X ⟶ X') : M.actΓ N (-f) = -(M.actΓ N f) :=
  (M.actΓAddHom N).map_neg _

lemma actΓ_sub (f g : X ⟶ X') :
    M.actΓ N (f-g) = M.actΓ N f - M.actΓ N g :=
  (M.actΓAddHom N).map_sub _ _

lemma actΓ_sum {I : Type*} (t : Finset I) (f : I → (X ⟶ X')) :
    M.actΓ N (∑ i ∈ t, f i) = ∑ i ∈ t, M.actΓ N (f i) :=
  map_sum (M.actΓAddHom N) _ _

@[simp] lemma actY_zero : M.actY N 0 = 0 := by simp [actY]

lemma actY_add (f g : X ⟶ X') :
    M.actY N (f+g) = M.actY N f + M.actY N g := by
  simp only [actY, Wide.Hom.LA_add,Preadditive.add_comp,Preadditive.comp_add]

def actYAddHom : (X ⟶ X') →+ (M.Y ⟶ N.Y) where
  toFun := M.actY N
  map_zero' := M.actY_zero N
  map_add' := M.actY_add N

lemma actY_neg (f : X ⟶ X') : M.actY N (-f) = -(M.actY N f) :=
  (M.actYAddHom N).map_neg _

lemma actY_sub (f g : X ⟶ X') :
    M.actY N (f-g) = M.actY N f - M.actY N g :=
  (M.actYAddHom N).map_sub _ _

lemma actY_sum {I : Type*} (t : Finset I) (f : I → (X ⟶ X')) :
    M.actY N (∑ i ∈ t, f i) = ∑ i ∈ t, M.actY N (f i) :=
  map_sum (M.actYAddHom N) _ _

end

section
variable {X X' : Wide V C} {c : X.Coords} {c' : X'.Coords} {s : Finset V} {a a' : Pole V}
  (M : Model c s a) (N : Model c' s a')

abbrev isoΓ (f : X ≅ X')
    (h : f.hom.AllowsOff s a a') (h' : f.inv.AllowsOff s a' a) :
    M.Γ ≅ N.Γ where
  hom := M.actΓ N f.hom
  inv := N.actΓ M f.inv
  hom_inv_id := by rw [actΓ_comp M N M h, f.hom_inv_id,actΓ_id]
  inv_hom_id := by rw [actΓ_comp N M N h', f.inv_hom_id,actΓ_id]

abbrev isoY (f : X ≅ X')
    (h : f.hom.AllowsOff s a a') (h' : f.inv.AllowsOff s a' a) :
    M.Y ≅ N.Y where
  hom := M.actY N f.hom
  inv := N.actY M f.inv
  hom_inv_id := by rw [actY_comp M N M f.hom h', f.hom_inv_id,actY_id]
  inv_hom_id := by rw [actY_comp N M N f.inv h, f.inv_hom_id,actY_id]

abbrev changeΓ {d : X.Coords} (P : Model d s a) : M.Γ ≅ P.Γ :=
  M.isoΓ P (Iso.refl X) (.id _ (.refl ..)) (.id _ (.refl ..))

abbrev changeY {d : X.Coords} (P : Model d s a) : M.Y ≅ P.Y :=
  M.isoY P (Iso.refl X) (.id _ (.refl ..)) (.id _ (.refl ..))
end

namespace Tame

variable {T : TameSys C} [T.Law] {I J : Type} {u u' : I → ℝ} {w : J → ℝ}
  {k l : I → ℤ}
  {h : V → ℝ} {s : I → Finset V} {a b : I → Pole V} {X : I → Wide V C}
  {c : ∀ i, (X i).Coords} {M : ∀ i, Model (c i) (s i) (a i)}
  {X' : I → Wide V C} {c' : ∀ i, (X' i).Coords} {N : ∀ i, Model (c' i) (s i) (b i)}
  {f : ∀ i, X i ⟶ X' i}

lemma actΓ_LA (hM : Tame T h u M) (hN : Tame T h u N)
    (hf : DSeq.Tame T u (fun i => (f i).LA (c i) (c' i) (s i))) :
    DSeq.Tame T u (fun i => (M i).actΓ (N i) (f i)) :=
  hM.incl.comp (hf.comp hN.ret)

lemma actΓ (hM : Tame T h u M) (hN : Tame T h u N)
    (hf : MapTame T h u f) {t : I → Fee V} (ht : Fee.Tame h u t)
    (e : ∀ i, (f i).Fits (t i)) :
    DSeq.Tame T u (fun i => (M i).actΓ (N i) (f i)) :=
  hM.actΓ_LA hN (hf.LA hM.coords hN.coords hM.ms ht e)

lemma actY_LA (hM : Tame T h u M) (hN : Tame T h u N)
    (hf : DSeq.Tame T u (fun i => (f i).LA (c i) (c' i) (s i))) :
    DSeq.Tame T u (fun i => (M i).actY (N i) (f i)) :=
  hM.sec.comp (hf.comp hN.proj)

lemma actY (hM : Tame T h u M) (hN : Tame T h u N)
    (hf : MapTame T h u f) {t : I → Fee V} (ht : Fee.Tame h u t)
    (e : ∀ i, (f i).Fits (t i)) :
    DSeq.Tame T u (fun i => (M i).actY (N i) (f i)) :=
  hM.actY_LA hN (hf.LA hM.coords hN.coords hM.ms ht e)

end Tame
end Laurent.Model
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
