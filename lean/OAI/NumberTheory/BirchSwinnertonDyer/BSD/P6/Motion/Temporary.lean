module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.IsForm.SliceDensity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.EvalDisc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ExactRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FormProd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Web.Cuts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Space.RankLattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bimod.Subquotient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Fiber

/-! ## Floor -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P6.Motion.Drum
open _root_.CategoryTheory CategoryTheory Limits Log P2 P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Probe

variable {R : Realization} {D I K : Type} {u : I → ℝ} {v : K → ℝ}

open P3.Vol Ban
open scoped ENNReal

abbrev bottom (R : Realization) := R.eval.obj (P3.CoeffMod.cyc 0)
abbrev air (R : Realization) := Ban.evalRaw (Lat.archAct R.W.actA)

def embed (X : Raw R.A) : (bottom R).obj X ⟶ ((air R).obj X).obj :=
  (R.discIso X).inv ≫ (R.evalLat.obj X).incl

variable {X Y Z : Raw R.A}

lemma form (X : Raw R.A) : IsForm (embed X) :=
  (R.evalLat.obj X).isLatticeMap.isForm.iso_comp _

@[reassoc] lemma commute (f : X ⟶ Y) :
    embed X ≫ ((air R).map f).hom = (bottom R).map f ≫ embed Y := by
  erw [embed,embed,Category.assoc,← cancel_epi (R.discIso X).hom]
  erw [Iso.hom_inv_id_assoc, ← R.discIso_natural_assoc, Iso.hom_inv_id_assoc]
  exact (Lat.Hom.disc_incl (R.integral_evalLat f)).symm

lemma air_rank (f : X ⟶ Y) :
    rk ((air R).map f) = ENNReal.ofReal (R.rankA.raw f) := by
  rw [R.rankA_raw,Lat.Hom.rank]
  erw [← Ban.rk_toReal_eq_dim_image (R.evalLat.obj X).finite,
    ENNReal.ofReal_toReal (Ban.rk_ne_top (R.evalLat.obj X).finite _)]
  rfl

abbrev lip (U : R.sat.C) (X : Raw R.A) : (R.gauge U 0).obj X ⟶ ((air R).obj X).obj.over U :=
  (R.sat.over U).map (embed X)

@[reassoc]
lemma lip_map (U : R.sat.C) (f : X ⟶ Y) :
    lip U X ≫ (((air R).map f).over U).hom =
      (R.gauge U 0).map f ≫ lip U Y := by
  erw [lip,Ban.over_hom,← Functor.map_comp,commute,Functor.map_comp]
  rfl

variable {U : R.sat.C}

def Carries (a : (R.gauge U 0).obj X ⟶ (R.gauge U 0).obj Y)
    (b : ((air R).obj X).over U ⟶ ((air R).obj Y).over U) : Prop :=
  lip U X ≫ b.hom = a ≫ lip U Y

namespace Carries

variable {a a' : (R.gauge U 0).obj X ⟶ (R.gauge U 0).obj Y}
variable {b b' : ((air R).obj X).over U ⟶ ((air R).obj Y).over U}

lemma zero : Carries (X := X) (Y := Y) (U := U) 0 0 := by simp [Carries]

lemma add (h : Carries a b) (h' : Carries a' b') : Carries (a+a') (b+b') := by
  simp_all [Carries]

lemma neg (h : Carries a b) : Carries (-a) (-b) := by simp_all [Carries]

lemma sum {ι : Type} (s : Finset ι)
    (a : ι → ((R.gauge U 0).obj X ⟶ (R.gauge U 0).obj Y))
    (b : ι → (((air R).obj X).over U ⟶ ((air R).obj Y).over U))
    (h : ∀ i, Carries (a i) (b i)) :
    Carries (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih => simpa [hi] using (h i).add ih

lemma pre (h : Carries a b) (f : Z ⟶ X) :
    Carries ((R.gauge U 0).map f ≫ a) ((((air R).map f).over U) ≫ b) := by
  rw [Carries,BanSlice.comp_hom, lip_map_assoc,h, Category.assoc]
  rfl

lemma post (h : Carries a b) (f : Y ⟶ Z) :
    Carries (a ≫ (R.gauge U 0).map f) (b ≫ (((air R).map f).over U)) := by
  rw [Carries,BanSlice.comp_hom, ← Category.assoc,h,Category.assoc,lip_map,Category.assoc]

end Carries

/-- Image (in arch realization) falls into the target cut. -/
def Lapsed (a : (R.gauge U 0).obj X ⟶ (R.gauge U 0).obj Y)
    (S : ((air R).obj Y).Space) : Prop :=
  a ≫ lip U Y ≫ (S.π.over U).hom = 0

variable {S : ((air R).obj Y).Space}
variable {a a' : (R.gauge U 0).obj X ⟶ (R.gauge U 0).obj Y}

namespace Lapsed
lemma zero : Lapsed (U := U) (X := X) 0 S := by simp [Lapsed]

lemma pre (h : Lapsed a S) (g : Z ⟶ X) :
    Lapsed ((R.gauge U 0).map g ≫ a) S := by
  rw [Lapsed, Category.assoc, h, comp_zero]

lemma post (h : Lapsed a S) (g : Y ⟶ Z) {T}
    (l : S.push ((air R).map g) ≤ T) :
    Lapsed (a ≫ (R.gauge U 0).map g) T := by
  erw [Lapsed, Category.assoc, ← lip_map_assoc, ← BanSlice.comp_hom, ← comp_over,
    ← Space.π_quotMap _ l, comp_over, BanSlice.comp_hom, ← Category.assoc (lip U Y),
    ← Category.assoc a, h, zero_comp]

lemma mono (h : Lapsed a S) {T} (l : S ≤ T) : Lapsed a T := by
  rw [← Category.comp_id a, ← (R.gauge U 0).map_id]
  exact h.post _ (by simpa)

lemma neg (h : Lapsed a S) : Lapsed (-a) S := by simp_all [Lapsed]

lemma add (h : Lapsed a S) (h' : Lapsed a' S) : Lapsed (a+a') S := by simp_all [Lapsed]

lemma range (g : Y ⟶ Z) :
    Lapsed (a ≫ (R.gauge U 0).map g) (Ban.range ((air R).map g)) := by
  erw [Lapsed, Category.assoc, ← lip_map_assoc, ← BanSlice.comp_hom, ← comp_over, range_comp_π]
  simp

lemma density (h : Lapsed a S) {b} (ha : Carries a b) : b ≫ S.π.over U = 0 := by
  apply (form X).slice_zero
  erw [BanSlice.comp_hom, ← Category.assoc, ha, Category.assoc]
  exact h

end Lapsed

end BSD.P6.Motion.Drum
end

/-! ## Drum -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

open BSD BSD.P2 BSD.P6.Motion
structure BSD.P6.Motion.Drum (R : Realization) (D : Type) where
  g : Web R.sat D
  start : ℕ

namespace BSD.P6.Motion.Drum
open _root_.CategoryTheory CategoryTheory Limits Log P2 P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Probe

variable {R : Realization} {D I K : Type} {u : I → ℝ} {v : K → ℝ}
variable (d : Drum R D)

abbrev Fine := {n // d.start ≤ n}
abbrev Ed (j : d.Fine) := {e // d.g.J e = j.val}

def δ {d : Drum R D} (j : d.Fine) := Real.exp (-j.val)

abbrev φ {j} (e : d.Ed j) := R.gauge (d.g.U e.val) 0
abbrev Tape (j : d.Fine) (X Y : D → Raw R.A) :=
  ∀ e : d.Ed j,
    (d.φ e).obj (X (d.g.p e.val)) ⟶ (d.φ e).obj (Y (d.g.q e.val))

variable {d} {j : d.Fine} {X Y Z : D → Raw R.A}

abbrev pre (f : ∀ p, X p ⟶ Y p) (a : d.Tape j Y Z) : d.Tape j X Z :=
  fun e => (d.φ e).map (f _) ≫ a e

abbrev post (a : d.Tape j X Y) (f : ∀ p, Y p ⟶ Z p) : d.Tape j X Z :=
  fun e => a e ≫ (d.φ e).map (f _)

open Ban

/-- Common exceptional target cuts of small rank. -/
def Thin (c : ℝ) (a : d.Tape j X Y) : Prop :=
  ∃ T : ∀ p, ((air R).obj (Y p)).Space,
    (∀ p, 0 ≤ c ∧ (T p).rank ≤ ENNReal.ofReal c) ∧
    (∀ e : d.Ed j, Lapsed (a e) (T (d.g.q e.val)))

namespace Thin
variable {c c' : ℝ} {a b : d.Tape j X Y}

lemma zero : Thin 0 (0 : d.Tape j X Y) :=
  ⟨fun _ => ⊥,by simp,fun _ => .zero⟩

lemma neg (h : Thin c a) : Thin c (-a) := by
  obtain ⟨T,h,k⟩ := h
  exact ⟨_,h,fun e => (k e).neg⟩

lemma pre (h : Thin c a) (u : ∀ p, Z p ⟶ X p) : Thin c (pre u a) := by
  obtain ⟨T,h,k⟩ := h
  exact ⟨_,h,fun e => (k e).pre (u _)⟩

lemma post (h : Thin c a) (u : ∀ p, Y p ⟶ Z p) : Thin c (post a u) := by
  obtain ⟨T,h,k⟩ := h
  exact ⟨fun p => (T p).push ((air R).map (u p)),fun p => ⟨(h p).1,(Space.rank_push_le ..).trans (h p).2⟩,
    fun e => (k e).post _ le_rfl⟩

lemma add (h : Thin c a) (k : Thin c' b) : Thin (c+c') (a+b) := by
  obtain ⟨T,h,l⟩ := h
  obtain ⟨S,k,r⟩ := k
  refine ⟨fun p => T p ⊔ S p,?_,
    fun e => ((l e).mono le_sup_left).add ((r e).mono le_sup_right)⟩
  intro p
  rw [ENNReal.ofReal_add (h p).1 (k p).1]
  exact ⟨add_nonneg (h p).1 (k p).1,(Space.rank_sup_le ..).trans (add_le_add (h p).2 (k p).2)⟩

lemma sum {ι : Type} (s : Finset ι) (a : ι → d.Tape j X Y) (r : ι → ℝ)
    (h : ∀ i, Thin (r i) (a i)) : Thin (∑ i ∈ s, r i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i _ hi ih => simpa [hi] using (h i).add ih

lemma of_right (g : ∀ p, Y p ⟶ Z p) (hg : ∀ p, R.rankA.raw (g p) ≤ c) :
    Thin c (Drum.post a g) :=
  ⟨fun p => range ((air R).map (g p)), fun p =>
    ⟨(Rank.raw_nonneg ..).trans (hg p),(air_rank _).le.trans (ENNReal.ofReal_le_ofReal (hg p))⟩,
    fun _ => .range _⟩

end Thin

end BSD.P6.Motion.Drum
end

/-! ## Temporary -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P6.Motion.Drum
open _root_.CategoryTheory CategoryTheory Limits Log P2 P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Probe

variable {R : Realization} {D I K : Type} {u : I → ℝ} {v : K → ℝ}

variable (d : Drum R D)

structure Field (I : Type) where
  v : I → d.Fine → D → Raw R.A

abbrev VH (X Y : d.Field I) := ∀ i j p, X.v i j p ⟶ Y.v i j p

instance : Category (d.Field I) where
  Hom := VH d
  id _ _ _ _ := 𝟙 _
  comp f g i j p := f i j p ≫ g i j p
  id_comp _ := by funext; exact Category.id_comp _
  comp_id _ := by funext; exact Category.comp_id _
  assoc _ _ _ := by funext; exact Category.assoc ..

instance : Preadditive (d.Field I) where
  homGroup X Y := inferInstanceAs (AddCommGroup (d.VH X Y))
  add_comp _ _ _ f g h := by funext i j p; exact Preadditive.add_comp _ _ _ (f i j p) (g i j p) (h i j p)
  comp_add _ _ _ f g h := by funext i j p; exact Preadditive.comp_add _ _ _ (f i j p) (g i j p) (h i j p)

abbrev Strip (X Y : d.Field I) := ∀ i j, d.Tape j (X.v i j) (Y.v i j)

section
variable {A B : Type*} [Category A] [Category B] [Preadditive A] [Preadditive B]

abbrev many (m : I → Bimod A) : Bimod A where
  Hom X Y := ∀ i, (m i).Hom X Y
  pre f a i := (m i).pre f (a i)
  post a f i := (m i).post (a i) f
  id_pre := by intros; funext i; exact (m i).id_pre ..
  post_id := by intros; funext i; exact (m i).post_id ..
  comp_pre := by intros; funext i; exact (m i).comp_pre ..
  pre_post := by intros; funext i; exact (m i).pre_post ..
  post_post := by intros; funext i; exact (m i).post_post ..
  add_pre := by intros; funext i; exact (m i).add_pre ..
  add_post := by intros; funext i; exact (m i).add_post ..
  pre_add := by intros; funext i; exact (m i).pre_add ..
  post_add := by intros; funext i; exact (m i).post_add ..

abbrev bridge (F G : A ⥤ B) [F.Additive] [G.Additive] : Bimod A where
  Hom X Y := F.obj X ⟶ G.obj Y
  pre f a := F.map f ≫ a
  post a f := a ≫ G.map f
  id_pre := by simp
  post_id := by simp
  comp_pre := by simp
  pre_post := by simp
  post_post := by simp
  add_pre := by simp
  pre_add := by simp
  add_post := by simp
  post_add := by simp

end

abbrev ev (i : I) (j : d.Fine) (p : D) : d.Field I ⥤ Raw R.A where
  obj X := X.v i j p
  map f := f i j p
  map_id _ := rfl
  map_comp _ _ := rfl

instance (i : I) (j : d.Fine) (p : D) : (d.ev i j p).Additive where
  map_add := rfl

@[instance_reducible] def full (I : Type) : Bimod (d.Field I) :=
  { many (fun i => many (fun j => many (fun e =>
      bridge (d.ev i j (d.g.p e.val) ⋙ d.φ e) (d.ev i j (d.g.q e.val) ⋙ d.φ e)))) with
    Hom := d.Strip }

variable {X Y Z : d.Field I}

def Hush (u : I → ℝ) (a : d.Strip X Y) : Prop :=
  ∃ m, ExpLin u m ∧ ∀ i j, Thin (m i * δ j) (a i j)

@[instance_reducible]
def noise (u : I → ℝ) : (d.full I).Sub where
  group X Y := {
    carrier := {a | d.Hush u a}
    zero_mem' := ⟨_,.const _ 0,fun _ _ => by rw [zero_mul]; exact .zero⟩
    neg_mem' := by
      rintro a ⟨m,h,k⟩
      exact ⟨_,h,fun i j => (k i j).neg⟩
    add_mem' := by
      rintro a b ⟨m,h,k⟩ ⟨m',h',k'⟩
      exact ⟨_,h.add h',fun i j => by rw [add_mul]; exact (k i j).add (k' i j)⟩
  }
  pre := by
    rintro _ _ _ _ ⟨m,h,k⟩ f
    exact ⟨_,h,fun i j => (k i j).pre (f i j)⟩
  post := by
    rintro _ _ _ _ ⟨m,h,k⟩ f
    exact ⟨_,h,fun i j => (k i j).post (f i j)⟩

abbrev before (f : X ⟶ Y) (a : d.Strip Y Z) : d.Strip X Z :=
  fun i j => pre (f i j) (a i j)

abbrev after (a : d.Strip X Y) (f : Y ⟶ Z) : d.Strip X Z :=
  fun i j => post (a i j) (f i j)

structure Speed (u : I → ℝ) where
  m : Bimod.{0} (d.Field I)
  tap {X Y : d.Field I} : d.Strip X Y →+ m.Hom X Y
  surj {X Y : d.Field I} : Function.Surjective (tap (X := X) (Y := Y))
  ker {X Y : d.Field I} (a : d.Strip X Y) : tap a = 0 ↔ d.Hush u a
  pre {X Y Z : d.Field I} (f : X ⟶ Y) (a : d.Strip Y Z) : m.pre f (tap a) = tap (d.before f a)
  post {X Y Z : d.Field I} (a : d.Strip X Y) (f : Y ⟶ Z) : m.post (tap a) f = tap (d.after a f)

opaque speed (u : I → ℝ) : d.Speed u := {
  m := (d.noise u).quotient
  tap := (d.noise u).π
  surj := (d.noise u).π_surj
  ker := (d.noise u).π_eq_zero
  pre _ _ := rfl
  post _ _ := rfl
}

abbrev tempo (u : I → ℝ) := (d.speed u).m

abbrev mark (u : I → ℝ) : d.Strip X Y →+ (d.tempo u).Hom X Y := (d.speed u).tap
variable (u)
lemma mark_surj : Function.Surjective (d.mark u (X := X) (Y := Y)) :=
  (d.speed u).surj

lemma mark_zero (a : d.Strip X Y) : d.mark u a = 0 ↔ d.Hush u a :=
  (d.speed u).ker _

lemma mark_eq (a b : d.Strip X Y) : d.mark u a = d.mark u b ↔ d.Hush u (a-b) :=
  by rw [← sub_eq_zero, ← map_sub, mark_zero]

lemma pre_mark (f : X ⟶ Y) (a : d.Strip Y Z) :
    (d.tempo u).pre f (d.mark u a) = d.mark u (d.before f a) := (d.speed u).pre f a

lemma post_mark (a : d.Strip X Y) (f : Y ⟶ Z) :
    (d.tempo u).post (d.mark u a) f = d.mark u (d.after a f) := (d.speed u).post a f

def Narrow (f : X ⟶ Y) : Prop :=
  ∃ m, ExpLin u m ∧ ∀ i j p, R.rankA.raw (f i j p) ≤ m i * δ j

variable {d u}

lemma Narrow.post {f : Y ⟶ Z} (hf : d.Narrow u f) (a : (d.tempo u).Hom X Y) :
    (d.tempo u).post a f = 0 := by
  obtain ⟨b,rfl⟩ := d.mark_surj u a
  obtain ⟨m,h,k⟩ := hf
  rw [post_mark,mark_zero]
  exact ⟨_,h,fun i j => Thin.of_right (f i j) (k i j)⟩

variable (d)

abbrev rows (r : K → I) : d.Field I ⥤ d.Field K where
  obj X := ⟨fun k => X.v (r k)⟩
  map f k := f (r k)
  map_id _ := rfl
  map_comp _ _ := rfl

instance (r : K → I) : (d.rows r).Additive where map_add := rfl

abbrev reindex (r : K → I) : d.Strip X Y →+
    d.Strip ((d.rows r).obj X) ((d.rows r).obj Y) where
  toFun a k := a (r k)
  map_zero' := rfl
  map_add' _ _ := rfl

variable {X' Y' : d.Field K}

def piggy (f : d.Strip X Y →+ d.Strip X' Y')
    (h : ∀ a, d.Hush u a → d.Hush v (f a)) :
    (d.tempo u).Hom X Y →+ (d.tempo v).Hom X' Y' :=
  (d.mark u).liftOfSurjective (d.mark_surj u)
    ⟨(d.mark v).comp f,fun _ e => (d.mark_zero ..).mpr (h _ ((d.mark_zero ..).mp e))⟩

lemma piggy_mark (f : d.Strip X Y →+ d.Strip X' Y')
    (h : ∀ a, d.Hush u a → d.Hush v (f a)) (a) :
    d.piggy f h (d.mark u a) = d.mark v (f a) := by
  simp [piggy]
def zip (r : K → I) (hr : Lin v (u ∘ r)) :
    (d.tempo u).Hom X Y →+ (d.tempo v).Hom ((d.rows r).obj X) ((d.rows r).obj Y) :=
  d.piggy (d.reindex r) (by
    rintro a ⟨m,h,k⟩
    exact ⟨_,(h.comp r).mono hr,fun l j => k (r l) j⟩)

lemma zip_mark (r : K → I) (hr : Lin v (u ∘ r)) (a : d.Strip X Y) :
    d.zip r hr (d.mark u a) = d.mark v (d.reindex r a) := by rw [zip,piggy_mark]

lemma zip_pre (r : K → I) (hr : Lin v (u ∘ r)) (f : X ⟶ Y) (a) :
    d.zip r hr ((d.tempo u).pre (Z := Z) f a) =
      (d.tempo v).pre ((d.rows r).map f) (d.zip r hr a) := by
  obtain ⟨a,rfl⟩ := d.mark_surj u a
  rw [pre_mark,zip_mark,zip_mark,pre_mark]
  rfl

lemma zip_post (r : K → I) (hr : Lin v (u ∘ r)) (a) (f : Y ⟶ Z) :
    d.zip r hr ((d.tempo u).post (X := X) a f) =
      (d.tempo v).post (d.zip r hr a) ((d.rows r).map f) := by
  obtain ⟨a,rfl⟩ := d.mark_surj u a
  rw [post_mark,zip_mark,zip_mark,post_mark]
  rfl

variable (β : I → Type) [∀ i, Fintype (β i)]

abbrev sig (X : d.Field I) := (d.rows (Sigma.fst (β := β))).obj X

def batch : d.Strip (d.sig β X) (d.sig β Y) →+ d.Strip X Y where
  toFun a i j := ∑ k : β i, a ⟨i,k⟩ j
  map_zero' := by funext i j; exact Finset.sum_const_zero
  map_add' _ _ := by funext i j; exact Finset.sum_add_distrib

-- Following the fiber-sum calculation of OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Fiber.
lemma exp_fiber {m : Sigma β → ℝ}
    (h : ExpLin (u ∘ Sigma.fst) m) (c : ExpLin u (fun i => Fintype.card (β i))) :
    ExpLin u (fun i => ∑ j : β i, m ⟨i,j⟩) := by
  obtain ⟨K,_,k⟩ := h.bound
  refine (c.mul ((((Lin.const u 1).add (Lin.refl u).abs).const_mul K).exp)).of_le' fun i => ?_
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simpa using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => k ⟨i,j⟩)

def roll (hβ : ExpLin u (fun i => Fintype.card (β i))) :
    (d.tempo (u ∘ Sigma.fst)).Hom (d.sig β X) (d.sig β Y) →+ (d.tempo u).Hom X Y :=
  d.piggy (d.batch β) (by
    rintro a ⟨m,h,k⟩
    refine ⟨fun i => ∑ z : β i, m ⟨i,z⟩,exp_fiber β h hβ,fun i j => ?_⟩
    rw [Finset.sum_mul]
    exact Thin.sum _ _ _ (fun z => k ⟨i,z⟩ j))

lemma roll_mark (hβ : ExpLin u (fun i => Fintype.card (β i)))
    (a : d.Strip (d.sig β X) (d.sig β Y)) :
    d.roll β hβ (d.mark _ a) = d.mark u (d.batch β a) := by rw [roll,piggy_mark]

lemma batch_apply (a : d.Strip (d.sig β X) (d.sig β Y)) (i j e) :
    d.batch β a i j e = ∑ z : β i, a ⟨i,z⟩ j e :=
  Finset.sum_apply ..

lemma roll_pre (hβ : ExpLin u (fun i => Fintype.card (β i)))
    (a : (d.tempo u).Hom Y Z) (f : d.sig β X ⟶ d.sig β Y)
    (g : X ⟶ Y) (eq : ∀ i j p, g i j p = ∑ z : β i, f ⟨i,z⟩ j p) :
    d.roll β hβ ((d.tempo _).pre f (d.zip Sigma.fst (.refl _) a)) =
      (d.tempo u).pre g a := by
  obtain ⟨a,rfl⟩ := d.mark_surj u a
  rw [zip_mark,pre_mark,roll_mark,pre_mark]
  apply congrArg
  funext i j e
  rw [batch_apply,before,pre,eq]
  erw [Functor.map_sum,Preadditive.sum_comp]
  rfl

end BSD.P6.Motion.Drum
end

end OAI.NumberTheory.BirchSwinnertonDyer
