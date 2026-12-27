module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Hang.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Language

/-!
# Suspending projective bundles
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

/-!
# Relative tower geometry
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.PathMark.Thom.Hang

open CategoryTheory Plate Common

structure View (B : QP ℚ) where
  E : VB B
  P : E.Proj

abbrev bar (s : ℕ) := QP.ps ℚ (Fin s)

variable {B : QP ℚ} (V W : View B) {R : Type} [CommRing R]
  (a : ℚ →+* R) (ha : a.Smooth) (s : ℕ)

abbrev total (X : QP ℚ) := (X.bc a).restrict a ha

namespace View

abbrev bundle := V.E.pull (B.restrictCounit a ha)
abbrev proj : (V.bundle a ha).Proj := V.P.over a ha
abbrev top : (bank s V.P.hyper).Proj := VB.proj _

@[instance_reducible]
def tower : Tower (V.bundle a ha) s :=
  ⟨V.proj a ha, (V.top s).over a ha⟩

abbrev room := V.P.space.bc a
abbrev hall := (V.top s).space.bc a
abbrev hallπ := (V.top s).π.bc a
abbrev yard := ((bar s).bc a).prod (V.room a)

variable {s} {t : ℕ}

def Acts (p : W.bundle a ha ⟶ V.bundle a ha)
    (d : trivialRank (total a ha B) t ⟶ trivialRank (total a ha B) s)
    (g : V.hall a s ⟶ W.hall a t) : Prop :=
  (V.tower a ha s).Raises (W.tower a ha t) p d (g.restrict a ha)

lemma acts_id : V.Acts V a ha (𝟙 _) (𝟙 _) (𝟙 (V.hall a s)) :=
  fun _ _ _ _ _ _ _ h => h

variable {p : W.bundle a ha ⟶ V.bundle a ha}
  {d : trivialRank (total a ha B) t ⟶ trivialRank (total a ha B) s}

lemma exists_acts (hp : VB.Surj p) (hd : VB.Surj d) :
    ∃ g, V.Acts W a ha p d g := by
  obtain ⟨f,h⟩ := (V.tower a ha s).raises (W.tower a ha t) hp hd
  obtain ⟨g,rfl⟩ := QP.lift_restrict_to_bc a ha f
    (congrArg (· ≫ (B.bc a).projRestrict a ha) (h (V.tower a ha s).id).base)
  exact ⟨g,h⟩

def rise (hp : VB.Surj p) (hd : VB.Surj d) : V.hall a s ⟶ W.hall a t :=
  (V.exists_acts W a ha hp hd).choose

lemma acts (hp : VB.Surj p) (hd : VB.Surj d) :
    V.Acts W a ha p d (V.rise W a ha hp hd) :=
  (V.exists_acts W a ha hp hd).choose_spec

namespace Acts

variable {V W a ha} {g : V.hall a s ⟶ W.hall a t}

lemma unique (h : V.Acts W a ha p d g) {g'} (h' : V.Acts W a ha p d g') : g = g' :=
  QP.restrict_injective_to_bc a ha
    ((h (V.tower a ha s).id).unique (h' (V.tower a ha s).id))

lemma comp {Z : View B} {n : ℕ} {p' d'} {g' : W.hall a t ⟶ Z.hall a n}
    (h : V.Acts W a ha p d g) (h' : W.Acts Z a ha p' d' g') :
    V.Acts Z a ha (p' ≫ p) (d' ≫ d) (g ≫ g') :=
  fun _ _ _ _ _ _ _ b => h' (h b)

lemma π (h : V.Acts W a ha p d g) {f}
    (hf : V.P.Above W.P a ha p f) :
    g ≫ W.hallπ a t = V.hallπ a s ≫ f :=
  QP.restrict_injective_to_bc a ha
    ((h (V.tower a ha s).id).first.unique (W.proj a ha).universal
      (hf.along (V.tower a ha s).id.first))

def iso (h : V.Acts W a ha p d g) :
    (V.tower a ha s).G.hyper ≅ (W.tower a ha t).G.hyper.pull (g.restrict a ha) :=
  (h (V.tower a ha s).id).pair.choose_spec.choose_spec.choose

end Acts

/-! ## Blowdown -/

def Drops (q : W.bundle a ha ⟶ bank s (V.bundle a ha))
    (g : V.hall a s ⟶ W.room a) : Prop :=
  (V.tower a ha s).Drops (W.proj a ha) q (g.restrict a ha)

variable {q : W.bundle a ha ⟶ bank s (V.bundle a ha)}

lemma exists_drops (hq : VB.Surj q) :
    ∃ g, V.Drops W a ha q g := by
  obtain ⟨f,h⟩ := (V.tower a ha s).drops (W.proj a ha) hq
  obtain ⟨g,rfl⟩ := QP.lift_restrict_to_bc a ha f
    (congrArg (· ≫ (B.bc a).projRestrict a ha) (h (V.tower a ha s).id).base)
  exact ⟨g,h⟩

def fall (hq : VB.Surj q) : V.hall a s ⟶ W.room a :=
  (V.exists_drops W a ha hq).choose

lemma drops (hq : VB.Surj q) :
    V.Drops W a ha q (V.fall W a ha hq) :=
  (V.exists_drops W a ha hq).choose_spec

variable {V W a ha}

def Drops.iso {g} (h : V.Drops W a ha q g) :
    (V.tower a ha s).G.hyper ≅ (W.proj a ha).hyper.pull (g.restrict a ha) :=
  (h (V.tower a ha s).id).iso

lemma Acts.fall {V' W' : View B} {g q₁ q₂ f₁ f₂ p' f}
    (h : V.Acts W a ha p d g)
    (h₁ : V.Drops V' a ha (s := s) q₁ f₁)
    (h₂ : W.Drops W' a ha (s := t) q₂ f₂)
    (hf : V'.P.Above W'.P a ha p' f)
    (c : p' ≫ q₁ = q₂ ≫ d.prod p) :
    g ≫ f₂ = f₁ ≫ f := by
  let T := V.tower a ha s
  have z : (W'.proj a ha).Displays T.π
      ((p' ≫ q₁).pull T.π ≫ layer s T.tail ≫ T.G.quotient) ((f₁ ≫ f).restrict a ha) :=
    hf.along (h₁ T.id)
  rw [c] at z
  exact QP.restrict_injective_to_bc a ha
    ((h₂ (h T.id)).unique (W'.proj a ha).universal z)

/-! ## Exceptional yard -/

variable (V a ha s)

abbrev gate := (V.yard a s).restrict a ha
abbrev look : V.gate a ha s ⟶ bar s :=
  (QP.prodFst _ _).restrict a ha ≫ (bar s).restrictCounit a ha
abbrev across : V.gate a ha s ⟶ total a ha V.P.space :=
  (QP.prodSnd _ _).restrict a ha
abbrev gateπ := V.across a ha s ≫ (V.proj a ha).π
abbrev run := (VB.psQuot _).pull (V.look a ha s)
abbrev walk := (V.proj a ha).quotient.pull (V.across a ha s)

lemma ps_run : VB.PsShows (V.run a ha s) (V.look a ha s) :=
  ⟨.refl _,rfl⟩

lemma displays_walk :
    (V.proj a ha).Displays (V.gateπ a ha s) (V.walk a ha s) (V.across a ha s) :=
  ⟨rfl,.refl _,rfl⟩

lemma exists_exception :
    ∃ g : V.yard a s ⟶ V.hall a s,
      (V.tower a ha s).Flags (V.gateπ a ha s) (V.walk a ha s)
        (VB.fst _ _ ≫ V.run a ha s) (g.restrict a ha) := by
  obtain ⟨f,h⟩ := (V.tower a ha s).lift (V.gateπ a ha s) (V.walk a ha s)
    (VB.fst _ _ ≫ V.run a ha s)
    ((V.proj a ha).line.pull _) ((V.proj a ha).surj.pull _)
    ((VB.ps_rank _).pull _) (VB.Surj.comp (fun _ x => ⟨(x,0), rfl⟩) ((VB.ps_surj _).pull _))
  obtain ⟨g,rfl⟩ := QP.lift_restrict_to_bc a ha f
    (congrArg (· ≫ (B.bc a).projRestrict a ha) h.base)
  exact ⟨g,h⟩

def exc : V.yard a s ⟶ V.hall a s := (V.exists_exception a ha s).choose

lemma flags_exc :
    (V.tower a ha s).Flags (V.gateπ a ha s) (V.walk a ha s)
      (VB.fst _ _ ≫ V.run a ha s) ((V.exc a ha s).restrict a ha) :=
  (V.exists_exception a ha s).choose_spec

lemma exc_hallπ : V.exc a ha s ≫ V.hallπ a s = QP.prodSnd _ _ :=
  QP.restrict_injective_to_bc a ha
    ((V.flags_exc a ha s).first.unique (V.proj a ha).universal (V.displays_walk a ha s))

def isoExc :
    (VB.psHyper _).pull (V.look a ha s) ≅
      (V.tower a ha s).G.hyper.pull ((V.exc a ha s).restrict a ha) :=
  (V.flags_exc a ha s).pair.choose_spec.choose_spec.choose

lemma flags_into {Y : QP ℚ} (v : Y ⟶ V.gate a ha s)
    {u : Y ⟶ total a ha B} {L K : VB Y}
    {l : (V.bundle a ha).pull u ⟶ L} {k : trivialRank Y s ⟶ K}
    (hl : (V.proj a ha).Displays u l (v ≫ V.across a ha s))
    (hk : VB.PsShows k (v ≫ V.look a ha s)) :
    (V.tower a ha s).Flags u l (VB.fst _ _ ≫ k) (v ≫ (V.exc a ha s).restrict a ha) := by
  obtain ⟨rfl,e,h⟩ := hl
  obtain ⟨f,j⟩ := hk
  apply ((V.flags_exc a ha s).pull v).ofIso e f h
  rw [Category.assoc,j]
  rfl

variable {V a ha s}

lemma Acts.exc {g f} (h : V.Acts W a ha p d g) (hf : V.P.Above W.P a ha p f)
    (i : bar s ⟶ bar t)
    (hi : VB.PsShows (d.pull (V.gateπ a ha s) ≫ V.run a ha s) (V.look a ha s ≫ i)) :
    V.exc a ha s ≫ g = (i.bc a).prod f ≫ W.exc a ha t := by
  apply QP.restrict_injective_to_bc a ha
  have k := W.flags_into a ha t (((i.bc a).prod f).restrict a ha)
    (k := d.pull (V.gateπ a ha s) ≫ V.run a ha s) (hf.along (V.displays_walk a ha s))
  refine (h (V.flags_exc a ha s)).unique (k ?_)
  have e : (((i.bc a).prod f).restrict a ha) ≫ W.look a ha t = V.look a ha s ≫ i :=
    congrArg ((QP.prodFst _ (V.room a)).restrict a ha ≫ ·) (QP.restrictCounit_nat a ha i)
  rw [e]
  exact hi

end View
end BSD.P6.PathMark.Thom.Hang

/-!
# Towers over both components of the Thom pair
-/

namespace BSD.P6.PathMark.Thom.Hang

open CategoryTheory Plate Common

/-- Both rows H,Q and the VI arrows. -/
structure Door (R : Type) where
  rank : VI R
  big : Bool

variable (k : ℕ) {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth)

@[ext] structure Door.Hom (x y : Door R) where
  arrow : x.rank ⟶ y.rank
  weak : x.big ≤ y.big

instance : Category (Door R) where
  Hom := Door.Hom
  id _ := ⟨𝟙 _, le_rfl⟩
  comp g h := ⟨g.arrow ≫ h.arrow, g.weak.trans h.weak⟩
  id_comp f := Door.Hom.ext (Category.id_comp f.arrow)
  comp_id f := Door.Hom.ext (Category.comp_id f.arrow)
  assoc f g h := Door.Hom.ext (Category.assoc f.arrow g.arrow h.arrow)

@[instance_reducible]
def row (b : Bool) : VI R ⥤ Door R where
  obj r := ⟨r,b⟩
  map g := ⟨g,le_rfl⟩

@[instance_reducible]
def through : row (R := R) false ⟶ row true where
  app _ := ⟨𝟙 _,by exact Bool.false_le _⟩
  naturality _ _ g := Door.Hom.ext ((Category.comp_id g).trans (Category.id_comp g).symm)

@[instance_reducible]
def drift (F : VI R ⥤ VI R) : Door R ⥤ Door R where
  obj x := ⟨F.obj x.rank,x.big⟩
  map g := ⟨F.map g.arrow,g.weak⟩
  map_id _ := Door.Hom.ext (F.map_id _)
  map_comp _ _ := Door.Hom.ext (F.map_comp _ _)

open scoped Matrix

variable {x y z : Door R}

@[instance_reducible] def view : Door R → View (B0 k)
  | ⟨r,false⟩ => ⟨_,projH k r.rank⟩
  | ⟨r,true⟩ => ⟨_,projQ k r.rank⟩

lemma no {i j : VI R} (g : (⟨i,true⟩ : Door R) ⟶ ⟨j,false⟩) : False :=
  (show ¬ true ≤ false by decide) g.weak

@[instance_reducible] def pred :
    ∀ {i j : Door R} (_ : i ⟶ j), (view k j).bundle a ha ⟶ (view k i).bundle a ha
  | ⟨_,false⟩, ⟨_,false⟩, g => act k a ha g.arrow.matᵀ
  | ⟨_,false⟩, ⟨j,true⟩, g => VB.fst (V' k a ha j.rank) (L' k a ha) ≫ act k a ha g.arrow.matᵀ
  | ⟨_,true⟩, ⟨_,false⟩, g => (no g).elim
  | ⟨_,true⟩, ⟨_,true⟩, g => actE k a ha g.arrow.matᵀ

lemma surj_pred (g : x ⟶ y) : VB.Surj (pred k a ha g) := by
  rcases x with ⟨_,_ | _⟩ <;> rcases y with ⟨_,_ | _⟩
  · exact (actionV k a ha).surj g.arrow
  · exact VB.Surj.comp (fun _ v => ⟨(v,0),rfl⟩) ((actionV k a ha).surj g.arrow)
  · exact (no g).elim
  · exact (actionE k a ha).surj g.arrow

lemma pred_id (x : Door R) : pred k a ha (𝟙 x) = 𝟙 _ := by
  rcases x with ⟨r,_ | _⟩
  · change act k a ha 1ᵀ = _
    rw [Matrix.transpose_one,act_one]; rfl
  · change actE k a ha 1ᵀ = _
    rw [Matrix.transpose_one,actE_one]; rfl

lemma Door.comp_arrow (g : x ⟶ y) (h : y ⟶ z) : (g ≫ h).arrow = g.arrow ≫ h.arrow := rfl

lemma pred_comp (g : x ⟶ y) (h : y ⟶ z) :
    pred k a ha (g ≫ h) = pred k a ha h ≫ pred k a ha g := by
  rcases x with ⟨_,_ | _⟩ <;> rcases y with ⟨_,_ | _⟩ <;> rcases z with ⟨_,_ | _⟩
  all_goals try exact (no g).elim
  all_goals try exact (no h).elim
  all_goals
    conv_lhs => rw [pred]
    rw [Door.comp_arrow,VI.comp_mat,Matrix.transpose_mul]
    first | rw [act_mul] | rw [actE_mul]
    rfl

@[instance_reducible] def push :
    ∀ {i j : Door R} (_ : i ⟶ j), (view k i).room a ⟶ (view k j).room a
  | ⟨_,false⟩, ⟨_,false⟩, g => (H k a ha).map g.arrow
  | ⟨_,false⟩, ⟨_,true⟩, g => (H k a ha).map g.arrow ≫ (hyp k a ha).app _
  | ⟨_,true⟩, ⟨_,false⟩, g => (no g).elim
  | ⟨_,true⟩, ⟨_,true⟩, g => (Q k a ha).map g.arrow

lemma above (g : x ⟶ y) :
    (view k x).P.Above (view k y).P a ha (pred k a ha g) (push k a ha g) := by
  rcases x with ⟨_,_ | _⟩ <;> rcases y with ⟨_,_ | _⟩
  · exact aboveH k a ha _
  · exact (aboveH k a ha g.arrow).comp ((along_hyp0 k _).above a ha)
  · exact (no g).elim
  · exact aboveQ k a ha _

@[instance_reducible]
def rooms : Door R ⥤ QP R where
  obj x := (view k x).room a
  map := push k a ha
  map_id _ := by
    apply (above k a ha _).unique
    rw [pred_id]
    exact VB.Proj.above_id ..
  map_comp g h := by
    apply (above k a ha _).unique
    rw [pred_comp]
    exact (above k a ha g).comp (above k a ha h)

lemma rooms_through (F : VI R ⥤ VI R) (i : VI R) :
    (drift F ⋙ rooms k a ha).map (through.app i) = (hyp k a ha).app (F.obj i) := by
  change (H k a ha).map (F.map (𝟙 i)) ≫ _ = _
  rw [F.map_id,CategoryTheory.Functor.map_id,Category.id_comp]
  rfl

variable (s : ℕ)

def sail (g : x ⟶ y) : (view k x).hall a s ⟶ (view k y).hall a s :=
  (view k x).rise (view k y) a ha (surj_pred k a ha g) (VB.surj (𝟙 _))

lemma acts (g : x ⟶ y) :
    (view k x).Acts (view k y) a ha (pred k a ha g) (𝟙 _) (sail k a ha s g) :=
  (view k x).acts (view k y) a ha _ _

@[instance_reducible]
def halls : Door R ⥤ QP R where
  obj x := (view k x).hall a s
  map := sail k a ha s
  map_id x := by
    apply (acts k a ha s _).unique
    rw [pred_id]
    exact (view k x).acts_id a ha
  map_comp g h := by
    apply (acts k a ha s _).unique
    rw [pred_comp]
    have e := (acts k a ha s g).comp (acts k a ha s h)
    rw [Category.id_comp] at e
    exact e

@[instance_reducible]
def yards : Door R ⥤ QP R where
  obj x := (view k x).yard a s
  map g := QP.Hom.prod (𝟙 _) ((rooms k a ha).map g)
  map_id _ := by rw [CategoryTheory.Functor.map_id]; rfl
  map_comp _ _ := by rw [Functor.map_comp]; rfl

@[instance_reducible]
def hallπ : halls k a ha s ⟶ rooms k a ha where
  app x := (view k x).hallπ a s
  naturality _ _ g := (acts k a ha s g).π (above k a ha g)

@[instance_reducible]
def exc : yards k a ha s ⟶ halls k a ha s where
  app x := (view k x).exc a ha s
  naturality x _ g :=
    ((acts k a ha s g).exc (above k a ha g) (𝟙 _) ((view k x).ps_run a ha s)).symm

end BSD.P6.PathMark.Thom.Hang

/-!
# Natural maps of the towers
-/

namespace BSD.P6.PathMark.Thom.Hang

open CategoryTheory Plate Common

variable (k : ℕ) {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth)
variable {s t : ℕ}

def chooseCoord (X : QP ℚ) (i : Fin s → Fin t) :
    trivialRank X t ⟶ trivialRank X s :=
  ⟨fun _ => ⟨⟨(· ∘ i),fun _ _ => rfl⟩,fun _ _ => rfl⟩, fun h _ => h _⟩

def first (X : QP ℚ) (h : s ≤ t) := chooseCoord X (Fin.castLE h)

lemma surj_first (X : QP ℚ) (h : s ≤ t) : VB.Surj (first X h) :=
  fun _ v => ⟨Function.extend (Fin.castLE h) v 0, funext fun _ =>
    (Fin.castLE_injective h).extend_apply _ _ _⟩

lemma exists_include (h : s ≤ t) :
    ∃ f : bar s ⟶ bar t, VB.PsShows (first _ h ≫ VB.psQuot _) f :=
  VB.ps_lift (VB.ps_rank _) ((surj_first _ h).comp (VB.ps_surj _))

def includeBar (h : s ≤ t) := (exists_include h).choose

lemma ps_include (h : s ≤ t) : VB.PsShows (first _ h ≫ VB.psQuot _) (includeBar h) :=
  (exists_include h).choose_spec

variable (h : s ≤ t)

abbrev step0 (x : Door R) :=
  (view k x).rise (view k x) a ha (VB.surj (𝟙 _)) (surj_first _ h)

lemma acts_step (x : Door R) :
    (view k x).Acts (view k x) a ha (𝟙 _) (first _ h) (step0 k a ha h x) :=
  (view k x).acts (view k x) a ha _ _

@[instance_reducible]
def step : halls k a ha s ⟶ halls k a ha t where
  app := step0 k a ha h
  naturality x y g := by
    have i := (acts k a ha s g).comp (acts_step k a ha h y)
    have j := (acts_step k a ha h x).comp (acts k a ha t g)
    rw [Category.id_comp,Category.comp_id] at i j
    exact i.unique j

@[instance_reducible]
def stepBar (h : s ≤ t) : yards k a ha s ⟶ yards k a ha t where
  app _ := ((includeBar h).bc a).prod (𝟙 _)
  naturality := fun _ _ _ => rfl

lemma exc_step : exc k a ha s ≫ step k a ha h = stepBar k a ha h ≫ exc k a ha t :=
  NatTrans.ext (funext fun x => (acts_step k a ha h x).exc ((view k x).P.above_id a ha)
    (includeBar h) ((ps_include h).pull ((view k x).look a ha s)))

lemma step_π : step k a ha h ≫ hallπ k a ha t = hallπ k a ha s :=
  NatTrans.ext (funext fun x =>
    (acts_step k a ha h x).π ((view k x).P.above_id a ha))

lemma step_step {u : ℕ} (i : t ≤ u) :
    step k a ha h ≫ step k a ha i = step k a ha (h.trans i) := by
  refine NatTrans.ext (funext fun x => ?_)
  have d := (acts_step k a ha h x).comp (acts_step k a ha i x)
  rw [Category.id_comp] at d
  have e : first (total a ha (B0 k)) i ≫ first _ h = first _ (h.trans i) := rfl
  rw [e] at d
  exact d.unique (acts_step k a ha (h.trans i) x)

/-! ## Suspended block -/

open scoped Matrix

variable (s)

abbrev up := drift (R := R) (VI.plus s)

def split (r : ℕ) : V' k a ha (s+r) ⟶ bank s (V' k a ha r) :=
  VB.prodLift (chooseCoord _ (Fin.castAdd r)) (chooseCoord _ (Fin.natAdd s))

lemma surj_split (r : ℕ) : VB.Surj (split k a ha s r) := by
  rintro _ ⟨v,w⟩
  exact ⟨Fin.append v w, Prod.ext (funext (Fin.append_left v w))
    (funext (Fin.append_right v w))⟩

private lemma splitMatrix {r n : ℕ} (M : Matrix (Fin n) (Fin r) R)
    (p : R →+* ℂ) (v : Fin (s+n) → ℂ) :
    let w := ((((Matrix.fromBlocks 1 0 0 M).reindex finSumFinEquiv finSumFinEquiv)ᵀ).map p)
      *ᵥ v
    (w ∘ Fin.castAdd r, w ∘ Fin.natAdd s) =
      (v ∘ Fin.castAdd n, Mᵀ.map p *ᵥ (v ∘ Fin.natAdd s)) := by
  dsimp only
  apply Prod.ext
  · funext i
    simp [Function.comp,Matrix.mulVec,dotProduct,Matrix.reindex_apply,Fin.sum_univ_add,
      Matrix.one_apply]
  · funext i
    simp [Function.comp,Matrix.mulVec,dotProduct,Matrix.reindex_apply,Fin.sum_univ_add]

lemma act_split {x y : VI R} (g : x ⟶ y) :
    act k a ha ((VI.plus s).map g).matᵀ ≫ split k a ha s _ =
      split k a ha s _ ≫ layer s (act k a ha g.matᵀ) := by
  apply VB.hom_ext
  intro z v
  let u := ((B k a).projRestrict a ha).hom.allApp z
  let w (p : Fin (s+x.rank) → ℂ) := (p ∘ Fin.castAdd x.rank, p ∘ Fin.natAdd s)
  change w ((VB.matrix a ha ((VI.plus s).map g).matᵀ).atPt u v) =
    (v ∘ Fin.castAdd _, (VB.matrix a ha g.matᵀ).atPt u (v ∘ Fin.natAdd s))
  rw [VB.matrix_atPt,VB.matrix_atPt]
  exact splitMatrix ..

def nest {X : QP ℚ} (V L : VB X) : (bank s V).prod L ⟶ bank s (V.prod L) :=
  VB.prodLift (VB.fst _ _ ≫ VB.fst _ _) (VB.prodLift (VB.fst _ _ ≫ VB.snd _ _) (VB.snd _ _))

def peel : ∀ x : Door R,
    (view k ((up s).obj x)).bundle a ha ⟶ bank s ((view k x).bundle a ha)
  | ⟨i,false⟩ => split k a ha s i.rank
  | ⟨i,true⟩ => (split k a ha s i.rank).prod (𝟙 (L' k a ha)) ≫ nest s _ _

lemma surj_peel (x : Door R) : VB.Surj (peel k a ha s x) := by
  rcases x with ⟨_,_ | _⟩
  · exact surj_split k a ha s _
  · exact (surj_prod (surj_split k a ha s _) (VB.surj _)).comp (fun _ y => ⟨((y.1,y.2.1),y.2.2),rfl⟩)

lemma pred_peel {x y : Door R} (g : x ⟶ y) :
    pred k a ha ((up s).map g) ≫ peel k a ha s x =
      peel k a ha s y ≫ layer s (pred k a ha g) := by
  rcases x with ⟨i,_ | _⟩ <;> rcases y with ⟨j,_ | _⟩
  · exact act_split k a ha s g.arrow
  · exact congrArg (fun f => VB.fst _ (L' k a ha) ≫ f) (act_split k a ha s g.arrow)
  · exact (no g).elim
  · exact congrArg (fun f => VB.Hom.prod f (𝟙 (L' k a ha)) ≫ nest s _ _)
      (act_split k a ha s g.arrow)

abbrev fall0 (x : Door R) :=
  (view k x).fall (view k ((up s).obj x)) a ha (surj_peel k a ha s x)

lemma drops (x : Door R) :
    (view k x).Drops (view k ((up s).obj x)) a ha (peel k a ha s x) (fall0 k a ha s x) :=
  (view k x).drops _ a ha _

@[instance_reducible]
def fall : halls k a ha s ⟶ up s ⋙ rooms k a ha where
  app := fall0 k a ha s
  naturality x y g := (acts k a ha s g).fall (drops k a ha s x) (drops k a ha s y)
    (above k a ha ((up s).map g)) (pred_peel k a ha s g)

end BSD.P6.PathMark.Thom.Hang

end OAI.NumberTheory.BirchSwinnertonDyer
