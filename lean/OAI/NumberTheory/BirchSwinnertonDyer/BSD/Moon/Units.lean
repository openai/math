module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Glue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Land.InkCode
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Send
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Land.Ink
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Assoc

/-!
# Unit sheaf

On each étale probe, `gmUnit_bij` identifies sections of `Gm`
with units of the ring of global functions. Étale descent makes
this identification independent of the local presentation.
For an étale map the natural pullback map on unit sheaves is an
isomorphism (`gmMap_bij`).
-/

/-!
## Descent for units
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section
noncomputable section

namespace BSD.Moon

namespace Land
open CategoryTheory Polynomial
variable {X Y Z W : Land}
namespace sum

lemma subsingleton_sec (h : IsEmpty X.Pt) : Subsingleton X.Sec := by
  have : IsEmpty X.scm := X.top_surjective.isEmpty
  infer_instance

local instance : Countable (Polynomial ℤ) := countable_of_finiteType (algebraMap ℤ _)
  (RingHom.finiteType_algebraMap.mpr inferInstance)
private def plot (a : X.Sec) : X ⟶ spec (Polynomial ℤ) :=
  toSpec (eval₂RingHom (Int.castRingHom _) a)

private lemma plot_eval (a : X.Sec) : (plot a).resSpec Polynomial.X = a := by
  simp [plot]

private lemma plot_res (f : Y ⟶ X) (a : X.Sec) :
    f ≫ plot a = plot (f.res a) := by
  apply ext_resSpec
  ext <;> simp [plot_eval]

def secPair : (X.sum Y).Sec →+* X.Sec × Y.Sec :=
  inl.res.prod inr.res

lemma secPair_bij : Function.Bijective (secPair (X := X) (Y := Y)) := by
  constructor
  · intro a b h
    have e : plot a = plot b := by
      apply sum.ext <;> rw [plot_res,plot_res]
      · exact congrArg plot (congrArg Prod.fst h)
      · exact congrArg plot (congrArg Prod.snd h)
    rw [← plot_eval a, ← plot_eval b,e]
  · rintro ⟨a,b⟩
    refine ⟨(desc (plot a) (plot b)).resSpec Polynomial.X, Prod.ext ?_ ?_⟩
    · change inl.res _ = a
      rw [← comp_resSpec, inl_desc, plot_eval]
    · change inr.res _ = b
      rw [← comp_resSpec, inr_desc, plot_eval]

lemma unit_pair_bij :
    Function.Bijective (fun u : (X.sum Y).Secˣ => (inl.resUnit u, inr.resUnit u)) :=
  ((Units.mapEquiv (MulEquiv.ofBijective secPair secPair_bij)).trans
    MulEquiv.prodUnits).bijective

end sum

open sum

lemma unit_loc_eq {u v : X.Secˣ}
    (h : ∀ R : X.Pt → Prop,
      (∀ ⦃Y⦄ (f : Y ⟶ X), Et f → f.resUnit u = f.resUnit v → ∀ y, R (f y)) →
      ∀ x, R x) : u = v := by
  suffices ∃ (Y : Land) (f : Y ⟶ X), Et f ∧ Function.Surjective f ∧ f.resUnit u = f.resUnit v by
    obtain ⟨Y,f,e,s,r⟩ := this
    exact EtCov.resUnit_injective ⟨e,s⟩ r
  apply et_cover_one (fun _ f => f.resUnit u = f.resUnit v)
  · intro b
    have := subsingleton_sec b
    exact Units.ext (Subsingleton.elim ..)
  · intro _ _ _ _ p q
    rw [comp_resUnit,comp_resUnit] at p q
    exact unit_pair_bij.1 (Prod.ext p q)
  · exact h _ fun _ f e b y => ⟨_, f,e,b,y,rfl⟩

/-- Unique local criterion for producing a unit. -/
lemma glue_unit (P : ∀ ⦃Y⦄, (Y ⟶ X) → Y.Secˣ → Prop)
    (res : ∀ ⦃Y⦄ (f : Y ⟶ X) (u), P f u → ∀ ⦃Z⦄ (g : Z ⟶ Y),
      P (g ≫ f) (g.resUnit u))
    (sat : ∀ ⦃Y⦄ (f : Y ⟶ X) (u),
      (∀ R : Y.Pt → Prop,
        (∀ ⦃Z⦄ (g : Z ⟶ Y), Et g → P (g ≫ f) (g.resUnit u) → ∀ z, R (g z)) →
        ∀ y, R y) → P f u)
    (uniq : ∀ ⦃Y⦄ (f : Y ⟶ X) (u v), P f u → P f v → u = v)
    (h : ∀ R : X.Pt → Prop,
      (∀ ⦃Y⦄ (f : Y ⟶ X), Et f → ∀ u, P f u → ∀ y, R (f y)) →
      ∀ x, R x) :
    ∃ u, P (𝟙 X) u := by
  have k : ∃ (Y : Land) (f : Y ⟶ X), Et f ∧ Function.Surjective f ∧ ∃ u, P f u := by
    apply et_cover_one (fun _ f => ∃ u, P f u)
    · exact fun e => ⟨1,sat _ _ fun _ _ x => isEmptyElim x⟩
    · rintro U V f _ ⟨a,ha⟩ ⟨b,hb⟩
      obtain ⟨u,e⟩ := unit_pair_bij.2 (a,b)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      refine ⟨u,sat _ _ (fun _ l z => ?_)⟩
      rcases either z with ⟨x,rfl⟩|⟨x,rfl⟩
      · exact l _ (op_inl _ _).et ha x
      · exact l _ (op_inr _ _).et hb x
    · exact h _ (fun _ f e u p y => ⟨_,f,e,⟨u,p⟩,y,rfl⟩)
  obtain ⟨Y,f,e,s,u,p⟩ := k
  have gl : Ink.δ f u = 0 := by
    apply Ink.ext
    intro _ a b w
    change a.resUnit u / b.resUnit u = 1
    exact div_eq_one.mpr (uniq _ _ _ (res f u p a) (by rw [w]; exact res f u p b))
  obtain ⟨v,rfl⟩ := EtCov.desc_unit ⟨e,s⟩ u gl
  exact ⟨v,sat _ _ (fun _ l => s.forall.mpr (l f e p))⟩

end Land
end BSD.Moon
end
end

/-!
## The multiplicative group
-/

noncomputable section

namespace BSD.Moon

namespace Box
open CategoryTheory Land Plate

@[expose] public section
/-- A system of boxes presenting the sheaf of units. -/
structure UnitsData where
  obj : ∀ X, Box X
  single (X) : (obj X).RawSingle 0
  read {X Y} (f : Y ⟶ X) : (pull f (obj X)).sec →+ Additive (Y.Secˣ)
  res {X Y} (f : Y ⟶ X) (s) {Z} (g : Z ⟶ Y) :
    (read (g ≫ f) ((pull f (obj X)).res g s)).toMul = g.resUnit ((read f s).toMul)
  bij {X Y} (f : Y ⟶ X) : Et f → Function.Bijective (read f)
  map {X Y} (f : Y ⟶ X) : (pull f (obj X)).raw (obj Y)
  closed {X Y} (f : Y ⟶ X) : (map f).Closed 0
  commute {X Y} (f : Y ⟶ X) {Z} (g : Z ⟶ Y) (s) :
    read g ((map f).send g s) = read (g ≫ f) s

end

/-! Construction. We sheafify the presheaf, then construct the
reading map globally for all probes (not necessarily étale).
Étale locally on the probe a section comes by restriction from a
unit on an étale test over the base (`Basic`). Its restriction as
a unit is well-defined, and the resulting reading glues. -/

namespace UnitBuild

variable {X Y Z W : Land} {f : Y ⟶ X}

def pre (X) : Pre X where
  obj Y _ _ := DG.single (Additive Y.Secˣ)
  res _ _ _ _ g _ := DG.singleMap 0 g.resUnit.toAdditive
  res_id _ _ _ s := Additive.toMul.injective (id_resUnit s)
  res_comp _ _ _ _ g _ _ k _ s := Additive.toMul.injective (comp_resUnit k g s).symm
  bdd := ⟨0, fun _ _ _ => (DG.single_single _ 0).ge⟩

def box (X) := (pre X).assoc
def d (X) : Display (pre X) (box X) := (pre X).display

lemma single (X) : (box X).RawSingle 0 :=
  (d X).single _ (fun _ _ _ => DG.single_single _ _)

def send (h : Et f) : Additive Y.Secˣ →+ (pull f (box X)).sec :=
  ((d X).read f h).toAddMonoidHom

lemma restrict_send {g : Z ⟶ X} (h : Et f) (u) (a : Z ⟶ Y)
    (e : a ≫ f = g) (k : Et g) :
    (box X).restrict a e (send h (.ofMul u)) = send k (.ofMul (a.resUnit u)) := by
  cases e; exact ((d X).natural f h a (.of_comp k h) (.ofMul u)).symm

def Basic (s : (pull f (box X)).sec) (u : Y.Secˣ) : Prop :=
  ∃ (P : Land) (p : P ⟶ X) (hp : Et p) (v : P.Secˣ)
    (a : Y ⟶ P) (e : a ≫ p = f),
    (box X).restrict a e (send hp (.ofMul v)) = s ∧ a.resUnit v = u

variable {s t : (pull f (box X)).sec} {u v : Y.Secˣ}

lemma Basic.res (h : Basic s u) (g : Z ⟶ Y) :
    Basic (f := g ≫ f) ((pull f (box X)).res g s) (g.resUnit u) := by
  obtain ⟨_,_,hp,w,a,e,rfl,rfl⟩ := h
  exact ⟨_,_,hp,w,g ≫ a,_,(restrict_comp a g e rfl _).symm,comp_resUnit ..⟩

lemma Basic.sub (h : Basic s u) (k : Basic t v) :
    Basic (s - t) (u / v) := by
  obtain ⟨P,p,hp,u,a,e,rfl,rfl⟩ := h
  obtain ⟨Q,q,hq,v,b,d,rfl,rfl⟩ := k
  obtain ⟨R,i,j,w⟩ := hp.ft.pb q
  obtain ⟨r,rfl,rfl⟩ := w.exists_lift a b (e.trans d.symm)
  have hr : Et (j ≫ q) := (hp.bc w).comp hq
  refine ⟨_,_,hr,i.resUnit u / j.resUnit v,r,d,?_,by simp⟩
  rw [ofMul_div,map_sub,map_sub,
    ← restrict_send hp u i w.w hr,
    ← restrict_send hq v j rfl hr,
    restrict_comp, restrict_comp]

lemma Basic.kernel (h : Basic (f := f) 0 u) : u = 1 := by
  obtain ⟨P,p,hp,w,a,rfl,e,rfl⟩ := h
  apply unit_loc_eq
  intro R k y
  have g : (d X).read p hp (Additive.ofMul w) (a y) = 0 :=
    DFunLike.congr_fun e y
  let F (x : P.Pt) := ∀ z, x = a z → R z
  refine (d X).sep p hp _ F ?_ _ g y rfl
  intro Z b hb ez z y wpt
  obtain ⟨W,i,j,t,hj,r,-,rfl⟩ := hb.common a wpt
  have b0 : b.resUnit w = 1 := ez
  exact k j hj (by rw [← comp_resUnit, ← r,comp_resUnit,b0,map_one,map_one]) t

lemma Basic.et (h : Basic s u) (hf : Et f) : s = send hf (.ofMul u) := by
  obtain ⟨_,_,hp,_,_,_,rfl,rfl⟩ := h
  exact restrict_send ..

def Good (s : (pull f (box X)).sec) (u : Y.Secˣ) : Prop :=
  Loc Y (fun _ g => Basic (f := g ≫ f) ((pull f (box X)).res g s) (g.resUnit u))

lemma Good.res (h : Good s u) (g : Z ⟶ Y) :
    Good (f := g ≫ f) ((pull f (box X)).res g s) (g.resUnit u) :=
  (Loc.res h g).mono (fun _ _ b => by rw [←comp_resUnit]; exact b)

lemma Basic.good (h : Basic s u) : Good s u :=
  .pure fun _ g => h.res g

lemma good_of (h : ∀ R : Y.Pt → Prop,
    (∀ ⦃Z⦄ (g : Z ⟶ Y), Et g →
      Basic (f := g ≫ f) ((pull f (box X)).res g s) (g.resUnit u) → ∀ z, R (g z)) →
    ∀ y, R y) : Good s u :=
  Loc.of_here (fun _ _ b _ k => by rw [comp_resUnit]; exact b.res k) h

lemma Good.kernel (h : Good (f := f) 0 u) : u = 1 :=
  unit_loc_eq fun _ k => Loc.here h _ fun _ g hg b =>
    k g hg (by rw [map_one]; rw [map_zero] at b; exact b.kernel)

lemma Good.sub (h : Good s u) (k : Good t v) : Good (s-t) (u/v) := by
  apply good_of
  intro R l
  apply Loc.here h
  intro Z g hg b
  apply Loc.ind k g
  intro W a ha c
  apply l (a ≫ g) (ha.comp hg)
  rw [map_sub,map_div]
  exact Basic.sub (by rw [comp_resUnit]; exact b.res a) c

lemma Good.uniq (h : Good s u) (k : Good s v) : u = v := by
  have b := h.sub k
  rw [sub_self] at b
  exact div_eq_one.mp b.kernel

lemma Good.et (h : Good s u) (hf : Et f) : s = send hf (.ofMul u) := by
  apply sec.ext
  refine Loc.here h _ ?_
  intro Z g hg b z
  have e := b.et (hg.comp hf)
  rw [← restrict_send hf u g rfl (hg.comp hf)] at e
  exact DFunLike.congr_fun e z

lemma good_send (h : Et f) (u) : Good (send h u) u.toMul :=
  Basic.good ⟨_,_,h,u.toMul,𝟙 _,rfl,rfl,id_resUnit _⟩

lemma exists_good (s : (pull f (box X)).sec) : ∃ u, Good s u := by
  refine glue_unit (fun _ g => Good (f := g ≫ f) ((pull f (box X)).res g s))
    (fun _ _ _ h _ a => h.res a)
    ?_ (fun _ _ _ _ => Good.uniq) ?_
  · intro Z g u h
    refine good_of (fun R k => h R ?_)
    intro W i hi b
    apply Loc.here b
    intro _ j hj c
    apply k (j ≫ i) (hj.comp hi)
    rw [comp_resUnit]; exact c
  · intro R k
    refine Loc.here (s.glPull.loc (fun _ p t =>
      ∃ h : (box X).Gl p t, ∃ u, Good (f := p) ⟨t,h⟩ u) ?_ ?_) R ?_
    · rintro _ _ _ ⟨h,u,b⟩ _ a
      exact ⟨h.res a, _, b.res a⟩
    · intro Q l
      exact (d X).germ_ind Q (fun _ p hp v =>
        l p hp _ ((d X).read p hp v).glPull ⟨_, _, good_send hp v⟩)
    · rintro _ g hg ⟨_h,u,b⟩
      exact k g hg u b

def read (f : Y ⟶ X) : (pull f (box X)).sec →+ Additive Y.Secˣ :=
  .ofMapSub (fun s => .ofMul (exists_good s).choose)
    (fun s t => Additive.toMul.injective ((exists_good _).choose_spec.uniq
      ((exists_good s).choose_spec.sub (exists_good t).choose_spec)))

lemma good_read (s : (pull f (box X)).sec) : Good s (read f s).toMul :=
  (exists_good s).choose_spec

lemma read_res (f : Y ⟶ X) (s) (g : Z ⟶ Y) :
    (read (g ≫ f) ((pull f (box X)).res g s)).toMul = g.resUnit (read f s).toMul :=
  (good_read _).uniq ((good_read _).res g)

lemma read_send (hf : Et f) (u) : read f (send hf u) = u :=
  Additive.toMul.injective ((good_read _).uniq (good_send hf u))

lemma read_bij (hf : Et f) : Function.Bijective (read f) :=
  ⟨Function.LeftInverse.injective (g := send hf) (fun s => ((good_read s).et hf).symm),
   fun u => ⟨_,read_send hf u⟩⟩

def hom {A B : DG} (a : A.Single 0) (b : B.Single 0) (u : A →+ B) : A.Hom B :=
  .mkZero u (by
    intro j x d
    by_cases e : j = 0
    · rw [e]; exact b _
    · rw [a.vanishes e d,map_zero]; exact DG.deg_zero ..)
    (fun _ => by rw [a.d,b.d,map_zero])

lemma exists_map (f : Y ⟶ X) :
    ∃ u : (pull f (box X)).raw (box Y), u.Closed 0 ∧
      ∀ ⦃Z⦄ (g : Z ⟶ Y) s, read g (u.send g s) = read (g ≫ f) s := by
  let A := pull f (box X)
  refine (A.display.exists_closed (B := box Y) 0
    (fun _ g hg => hom
      (RawSingle.sec (A := pull g A) (fun z => single X (f (g z))))
      (RawSingle.sec (fun z => single Y (g z)))
      ((send hg).comp (read (g ≫ f)))) ?_).elim ?_
  swap
  · rintro u ⟨du,e⟩
    refine ⟨u,du,?_⟩
    have key {Z} (g : Z ⟶ Y) (hg : Et g) (s) :
        read g (u.send g s) = read (g ≫ f) s := by
      rw [show u.send g s = send hg _ from e g hg s, read_send]
      rfl
    have k {Z} (g : Z ⟶ Y) (hg : Et g) (s) {W} (a : W ⟶ Z)
        {r : W ⟶ Y} (w : a ≫ g = r) :
        read r (u.send r (A.restrict a w s)) = read (r ≫ f) (A.restrict a w s) := by
      cases w
      apply Additive.toMul.injective
      exact (read_res g _ a).trans ((congrArg (fun v => a.resUnit v.toMul) (key g hg s)).trans
        (read_res _ _ _).symm)
    intro Z g s
    apply Additive.toMul.injective
    apply unit_loc_eq
    intro R l
    apply s.glPull.loc_et.here
    rintro W b hb ⟨P,p,t,a,w,hp,ht,r⟩
    apply l b hb
    have r' : A.restrict a w ⟨t,ht⟩ = (pull g A).res b s :=
      sec.ext (fun z => (restrict_apply _ _ _ z).trans (r z))
    have m := k p hp ⟨t,ht⟩ a w
    rw [r'] at m
    rw [← read_res, ← read_res]
    exact congrArg Additive.toMul m
  · intro Z g hg W a ha s
    apply (read_bij (ha.comp hg)).1
    change read _ (send (ha.comp hg) (read ((a ≫ g) ≫ f) ((pull g A).res a s))) =
      read (a ≫ g) ((pull g (box Y)).res a (send hg (read (g ≫ f) s)))
    rw [read_send]
    apply Additive.toMul.injective
    rw [read_res,read_send]
    exact read_res (g ≫ f) s a

end UnitBuild

@[expose] public section

open UnitBuild in
lemma exists_unitsData : Nonempty UnitsData := by
  choose u d e using @exists_map
  exact ⟨⟨box,single,@read,(fun f s _ g => read_res f s g),@read_bij,@u,@d,@e⟩⟩

opaque unitsData : UnitsData := Classical.choice exists_unitsData

variable {X Y Z : Land}

/-- Sheaf of units. -/
def Gm : (X : Land) → Box X := unitsData.obj

lemma single_Gm (X) : (Gm X).RawSingle 0 := unitsData.single _

/-- Read a section as an invertible function on the probe. -/
def gmRead (f : Y ⟶ X) : (pull f (Gm X)).sec →+ Additive (Y.Secˣ) :=
  unitsData.read f

lemma gmRead_bij {f : Y ⟶ X} (h : Et f) : Function.Bijective (gmRead f) :=
  unitsData.bij f h

def gmUnit (f : Y ⟶ X) (s : (pull f (Gm X)).sec) : Y.Secˣ :=
  (gmRead f s).toMul

lemma gmUnit_bij {f : Y ⟶ X} (h : Et f) : Function.Bijective (gmUnit f) :=
  gmRead_bij h

@[simp] lemma gmUnit_zero (f : Y ⟶ X) : gmUnit f 0 = 1 := by simp [gmUnit]

@[simp] lemma gmUnit_add (f : Y ⟶ X) (s t) :
    gmUnit f (s+t) = gmUnit f s * gmUnit f t := by simp [gmUnit]

@[simp] lemma gmUnit_sub (f : Y ⟶ X) (s t) :
    gmUnit f (s-t) = gmUnit f s / gmUnit f t := by simp [gmUnit]

@[simp] lemma gmUnit_nsmul (f : Y ⟶ X) (n : ℕ) (s) :
    gmUnit f (n • s) = (gmUnit f s)^n := by simp [gmUnit]

lemma gmUnit_res (f : Y ⟶ X) (s) (g : Z ⟶ Y) :
    gmUnit (g ≫ f) ((pull f (Gm X)).res g s) = g.resUnit (gmUnit f s) :=
  unitsData.res f s g

lemma gmUnit_restrict {f : Y ⟶ X} {k : Z ⟶ X} (s) (g : Z ⟶ Y) (w : g ≫ f = k) :
    gmUnit k ((Gm X).restrict g w s) = g.resUnit (gmUnit f s) := by
  cases w; exact gmUnit_res _ _ _

/-- Base change of units. -/
def gmMap (f : Y ⟶ X) : (pull f (Gm X)).raw (Gm Y) := unitsData.map f

lemma closed_gmMap (f : Y ⟶ X) : (gmMap f).Closed 0 := unitsData.closed f

lemma gmUnit_map (f : Y ⟶ X) (g : Z ⟶ Y) (s) :
    gmUnit g ((gmMap f).send g s) = gmUnit (g ≫ f) s :=
  unitsData.commute f g s

lemma gm_ext {A : Box X} {u v : A.raw (Gm X)}
    (h : ∀ {Y} (f : Y ⟶ X), Et f → ∀ s,
      gmUnit f (u.send f s) = gmUnit f (v.send f s)) : u = v :=
  raw.ext' (A.realizeSec _ fun _ f hf s y =>
    DFunLike.congr_fun ((gmUnit_bij hf).1 (h f hf s)) y)

lemma gmMap_id : gmMap (𝟙 X) = rid (Gm X) :=
  gm_ext fun f _ s => gmUnit_map (𝟙 X) f s

lemma gmMap_comp (f : Y ⟶ X) (g : Z ⟶ Y) :
    (gmMap g).comp (rp g (gmMap f)) = gmMap (g ≫ f) := by
  refine gm_ext fun k _ s => ?_
  change gmUnit k ((gmMap g).send k ((gmMap f).send (k ≫ g) s)) = _
  simp only [gmUnit_map]
  exact (gmUnit_map (g ≫ f) k s).symm

lemma RawMap.bij_of_et {A B : Box X} {u : A.raw B}
    (h : ∀ {Y} (f : Y ⟶ X), Et f → Function.Bijective (u.send f)) : u.Bij := by
  have m : ∀ x a, u x a = 0 → a = 0 := by
    refine A.realizeSec _ ?_
    intro T g hg s
    apply (u.send g s).glPull.sep
    intro W k hk e
    have ez : (pull g A).res k s = 0 :=
      (h (k ≫ g) (hk.comp hg)).1 (by rw [map_zero]; exact sec.ext e)
    exact fun w => DFunLike.congr_fun ez w
  refine RawMap.Monic.bij (fun x => (injective_iff_map_eq_zero _).2 (m x)) ?_
  change ∀ x b, ∃ a, u x a = b
  refine B.realizeSec _ (fun _ g hg s y => ?_)
  obtain ⟨r,rfl⟩ := (h g hg).2 s
  exact ⟨r y,rfl⟩

lemma gmMap_bij {f : Y ⟶ X} (h : Et f) : (gmMap f).Bij := by
  refine RawMap.bij_of_et fun g hg => ?_
  have e : gmUnit g ∘ ((gmMap f).send g) = gmUnit (g ≫ f) :=
    funext (gmUnit_map _ _)
  exact (Function.Bijective.of_comp_iff' (gmUnit_bij hg) _).mp (e.symm ▸ gmUnit_bij (hg.comp h))

end
end Box
end BSD.Moon

end
end OAI.NumberTheory.BirchSwinnertonDyer
