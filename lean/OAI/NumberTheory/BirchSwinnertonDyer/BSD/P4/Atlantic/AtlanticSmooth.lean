module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.Hom.AtlanticMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LaurentSector

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth
open Filter
namespace BSD.P4.Atlantic

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C] [RankCat C] {V : Type}


open Wide Laurent

variable {o : V} {h : V → ℝ} {T : TameSys C} [T.Law] [T.RankComplete]
    {P : Pack C} [T.Packs P]
    {A B D : Atlantic o h T P} {s : Finset V} {a b c : Pole V}


/-! ## Literal arrows as Atlantic arrows -/

variable (A B)

/-- Criterion to pass from a literal (wide) arrow to a
rank-theoretic (Atlantic) arrow. -/
def Lifts (f : A.wide ⟶ B.wide) : Prop :=
  ∀ v, IsRMap T .L ((f.localMap v).laurent (A.coords.band v) (B.coords.band v)).mat

namespace Lifts
variable {A B} {f f' : A.wide ⟶ B.wide} {g : B.wide ⟶ D.wide}

lemma of_sector (hf : Wide.MapTame T h (fun _ : Unit => 0) (fun _ => f))
    (e : ∀ v, ∃ l d, (f.localMap v).Sector l d) :
    Lifts A B f := by
  intro v
  obtain ⟨l,d,hd⟩ := e v
  exact ⟨l,(hf.localMap (.const ..)).sector_bound (A.tame_coords.band (.const ..))
    (B.tame_coords.band (.const ..)) hd⟩

lemma of_fee (hf : Wide.MapTame T h (fun _ : Unit => 0) (fun _ => f))
    {t} (g : f.Fits t)
    (e : ∀ v, ∃ a b d : ℝ, a ≤ b ∧ ∀ x, t v x ≤ max (Real.exp a * x) (Real.exp b * x) + d) :
    Lifts A B f := of_sector hf (fun v =>
  let ⟨a,b,d,ab,k⟩ := e v
  ⟨⟨a,b,1,ab,one_pos⟩,d,(g v).sector k⟩)

lemma of_one (hf : Wide.MapTame T h (fun _ : Unit => 0) (fun _ => f))
    (g : f.Fits 1) :
    Lifts A B f :=
  of_sector hf fun v => ⟨_,_,(g v).sector_one⟩

lemma id : Lifts A A (𝟙 _) := by
  intro v
  change IsRMap _ _ (Band.Hom.laurent (𝟙 _) _ _).mat
  rw [Band.Hom.laurent_id]
  exact (𝟙 (A.LA v) : A.LA v ⟶ A.LA v).good

lemma comp {P : Pack C} [T.Packs P] {A B D : Atlantic o h T P}
    {f : A.wide ⟶ B.wide} {g : B.wide ⟶ D.wide}
    (hf : Lifts A B f) (hg : Lifts B D g) :
    Lifts A D (f ≫ g) := by
  intro v
  change IsRMap _ _ (Band.Hom.laurent (_ ≫ _) _ _).mat
  rw [← Band.Hom.laurent_comp _ _ (B.coords.band v)]
  exact ((hf v).toHom ≫ (hg v).toHom).good

lemma add {P : Pack C} [T.Packs P] {A B : Atlantic o h T P}
    {f f' : A.wide ⟶ B.wide} [Nonempty V]
    (hf : Lifts A B f) (hf' : Lifts A B f') : Lifts A B (f+f') := by
  intro v
  change IsRMap _ _ (Band.Hom.laurent (_ + _) _ _).mat
  rw [Band.Hom.laurent_add]
  exact ((hf v).toHom + (hf' v).toHom).good

lemma neg {P : Pack C} [T.Packs P] {A B : Atlantic o h T P}
    {f : A.wide ⟶ B.wide} [Nonempty V]
    (hf : Lifts A B f) : Lifts A B (-f) := by
  intro v
  change IsRMap _ _ (Band.Hom.laurent (-_) _ _).mat
  rw [Band.Hom.laurent_neg]
  exact (-(hf v).toHom).good

variable [Nonempty V]

lemma zero : Lifts A B 0 := by
  intro v
  change IsRMap _ _ (Band.Hom.laurent 0 _ _).mat
  rw [Band.Hom.laurent_zero]
  exact (0 : A.LA v ⟶ B.LA v).good

lemma sub (hf : Lifts A B f) (hf' : Lifts A B f') : Lifts A B (f-f') := by
  rw [sub_eq_add_neg]
  exact hf.add hf'.neg

end Lifts

def ofSmooth (f : A.wide ⟶ B.wide) (hf : Lifts A B f) : A ⟶ B where
  localMap v := (hf v).toHom
  finiteMap v _ := f.localMap v
  match_local _ _ := rfl
  almost := by
    obtain ⟨t,e⟩ := f.fits
    filter_upwards [(t.pay 0).support.finite_toSet.compl_mem_cofinite] with v p _
    simpa [Finsupp.notMem_support_iff.mp p] using e.pay 0 v
  large := by
    obtain ⟨t,e⟩ := f.fits
    filter_upwards [eventually_ge_atTop (t.pay 0).support] with s p hs
    have g : f.AllowsOff s 0 0 := by
      intro v hv
      simpa [Finsupp.notMem_support_iff.mp (fun m => hv (p m))] using e.pay 0 v
    exact byLiteral ((A.model s 0 hs).preserves (B.model s 0 hs) g)

variable (f : A.wide ⟶ B.wide) (hf : Lifts A B f)

lemma ofSmooth_local (v) :
    ((ofSmooth A B f hf).localMap v).mat =
      ((f.localMap v).laurent (A.coords.band v) (B.coords.band v)).mat := rfl

@[simp] lemma ofSmooth_finite (v hv) :
    (ofSmooth A B f hf).finiteMap v hv = f.localMap v := rfl

lemma ofSmooth_locals (s) :
    ((ofSmooth A B f hf).locals s).mat =
      (f.LA A.coords B.coords s).mat := rfl

lemma ofSmooth_actΓ (s a b hs) :
    ((ofSmooth A B f hf).actΓ s a b hs).mat =
      ((A.model s a hs).actΓ (B.model s b hs) f).mat := rfl

lemma ofSmooth_actY (s a b hs) :
    ((ofSmooth A B f hf).actY s a b hs).mat =
      ((A.model s a hs).actY (B.model s b hs) f).mat := rfl

lemma ofSmooth_allows (e : f.AllowsOff s a b) :
    (ofSmooth A B f hf).AllowsOff s a b :=
  fun _ hv _ => e hv

lemma ofSmooth_allows_iff (hs : o ∈ s) :
    (ofSmooth A B f hf).AllowsOff s a b ↔ f.AllowsOff s a b :=
  ⟨fun e _ hv => e.get hs hv, ofSmooth_allows A B f hf⟩

section
variable [T.AllObj] [T.AllMap]

@[reassoc] lemma embed_ofSmooth (hs : o ∈ s) {d d'}
    (hd : A.wide.High d) (hd' : B.wide.High d') (e : f.Allows d d')
    (k : Covers s a d) (k' : Covers s b d') :
    A.embed s a hs hd k ≫ (ofSmooth A B f hf).actΓ s a b hs =
      (RCat.core T .L).map (f.onE hd hd' e) ≫ B.embed s b hs hd' k' :=
  byLiteral ((A.model s a hs).embed_actΓ (B.model s b hs) hd k hd' k' e)

@[reassoc] lemma expand_ofSmooth (v) (ha : A.wide.High a) (hb : B.wide.High b)
    (e : f.Allows a b) :
    A.expand v ha ≫ (ofSmooth A B f hf).localMap v =
    (RCat.core T .L).map (f.onE ha hb e) ≫ B.expand v hb :=
  byLiteral (A.coords.expand_laurent v B.coords f ha hb e)
end

@[simp] lemma ofSmooth_id :
    ofSmooth A A (𝟙 _) .id = 𝟙 _ :=
  hom_ext fun v => byLiteral (Band.Hom.laurent_id (A.coords.band v))

variable {A B f}

@[reassoc] lemma ofSmooth_comp {g : B.wide ⟶ D.wide}
    (hg : Lifts B D g) :
    ofSmooth A B f hf ≫ ofSmooth B D g hg =
    ofSmooth A D (f ≫ g) (hf.comp hg) :=
  hom_ext fun v => byLiteral ((f.localMap v).laurent_comp _ (B.coords.band v) (g.localMap v) _)

lemma ofSmooth_injective {g : A.wide ⟶ B.wide} {hf : Lifts A B f} {hg : Lifts A B g}
    (e : ofSmooth A B f hf = ofSmooth A B g hg) : f = g :=
  Wide.Hom.ext _ _ fun v =>
    Band.Hom.laurent_injective (A.coords.band v) (B.coords.band v)
      (DSeq.hom_ext (congrArg (fun x => (x.localMap v).mat) e))

variable [Nonempty V]

@[simp] lemma ofSmooth_zero :
    ofSmooth A B 0 .zero = 0 :=
  hom_ext fun v => byLiteral (Band.Hom.laurent_zero (A.coords.band v) (B.coords.band v))

lemma ofSmooth_add {g : A.wide ⟶ B.wide} (hg : Lifts A B g) :
    ofSmooth A B _ (hf.add hg) =
    ofSmooth A B f hf + ofSmooth A B g hg :=
  hom_ext fun v => byLiteral (Band.Hom.laurent_add (A.coords.band v) (B.coords.band v)
    (f.localMap v) (g.localMap v))

lemma ofSmooth_neg :
    ofSmooth A B _ hf.neg = -ofSmooth A B f hf :=
  hom_ext fun v => byLiteral ((f.localMap v).laurent_neg (A.coords.band v) (B.coords.band v))

lemma ofSmooth_sub {g : A.wide ⟶ B.wide} (hg : Lifts A B g) :
    ofSmooth A B _ (hf.sub hg) =
    ofSmooth A B f hf - ofSmooth A B g hg := by
  simp only [sub_eq_add_neg]
  rw [ofSmooth_add hf hg.neg,ofSmooth_neg]

end BSD.P4.Atlantic

end OAI.NumberTheory.BirchSwinnertonDyer
