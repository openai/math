module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Maps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts

/-!
# The Laurent systems of a valid frame

Each puncture has a diagram of bands. Its Laurent object is obtained
by the standard band construction. Also their pointwise direct sum.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars

open Wide SharedCat Filter
universe v
variable {p : Cfg} {C : Type*} [Category.{v} C] [Abelian C]
    {X : Raw p C} {r : Rate p}
namespace Valid
variable (x : Valid X) {s t u : p.Plays}




open Band.Hom

variable {x} {v : p.V}

structure Reads (st : s ≤ t)
    (m : x.band s v ⟶ x.band t v) (w : Toll) : Prop where
  fits : m.Fits w
  app {k l k' l'} (a : k' ≤ w.edge k) (b : l' ≤ w.edge l) :
    m.app (fits.allows a) (fits.allows b) = X.scroll st v k l k' l'



lemma Reads.unique {st : s ≤ t} {m n : x.band s v ⟶ x.band t v} {w z}
    (hm : Reads st m w) (hn : Reads st n z) : m = n :=
  ext_fits (hm.fits.mono le_sup_left) (hn.fits.mono le_sup_right)
    fun _ _ ↦ (hm.app (Toll.edge_le_edge le_sup_left le_rfl)
      (Toll.edge_le_edge le_sup_left le_rfl)).trans
        (hn.app (Toll.edge_le_edge le_sup_right le_rfl)
          (Toll.edge_le_edge le_sup_right le_rfl)).symm

variable (x v)

lemma exists_reads (h : Strong X r) (st : s ≤ t) :
    ∃ m : x.band s v ⟶ x.band t v, Reads st m (r.fee s t v) := by
  let w := r.fee s t v
  let M : Band.Rep (x.band s v) (x.band t v) :=
    .ofToll w (fun _ _ ↦ X.scroll st v ..)
      (fun a b i j ↦ h.scroll_scroll (.self a b) ⟨st,i,j⟩
        ⟨st,i.trans (w.edge_mono a),j.trans (w.edge_mono b)⟩)
      (fun i j a b ↦ h.scroll_scroll ⟨st,i,j⟩ (.self a b) ⟨st,a.trans i,b.trans j⟩)
  exact ⟨M.hom, fun _ ↦ M.allows (show _ ≤ _ from le_rfl),
    fun i j ↦ M.hom_app i j⟩


lemma Reads_comp (h : Strong X r) {st : s ≤ t} {tu : t ≤ u}
    {m : x.band s v ⟶ x.band t v} {n : x.band t v ⟶ x.band u v}
    (fm : Reads st m (r.fee s t v)) (fn : Reads tu n (r.fee t u v)) :
    Reads (st.trans tu) (m ≫ n) (r.fee t u v * r.fee s t v ⊔ r.fee s u v) where
  fits := (fm.fits.comp fn.fits).mono le_sup_left
  app {k l k' l'} a b := by
    simp only [Toll.sup_edge,Toll.mul_edge,le_inf_iff] at a b
    rw [← app_app (fm.fits k) (fm.fits l) (fn.fits.allows a.1) (fn.fits.allows b.1),
      fm.app le_rfl le_rfl, fn.app a.1 b.1]
    exact h.scroll_scroll ⟨st,le_rfl,le_rfl⟩ ⟨tu,a.1,b.1⟩ ⟨st.trans tu,a.2,b.2⟩

lemma Reads_id (s) : Reads (le_refl s) (𝟙 (x.band s v)) 1 where
  fits := Fits.id _
  app a b := by
    simp only [Toll.one_edge] at a b
    exact app_id _ a b

/-- Band diagram. -/
@[instance_reducible]
def bl : p.Plays ⥤ Band C where
  obj s := x.band s v
  map f := (exists_reads x v x.spec f.le).choose
  map_id s := (exists_reads x v x.spec _).choose_spec.unique (Reads_id x v s)
  map_comp f g := (exists_reads x v x.spec _).choose_spec.unique
    (Reads_comp x v x.spec (exists_reads x v x.spec f.le).choose_spec
      (exists_reads x v x.spec g.le).choose_spec)



lemma bl_reads (h : Strong X r) (f : s ⟶ t) :
    Reads (x:=x) f.le ((x.bl v).map f) (r.fee s t v) := by
  obtain ⟨m,hm⟩ := exists_reads x v h f.le
  rwa [show (x.bl v).map f = m from (exists_reads x v x.spec _).choose_spec.unique hm]

lemma bl_fits (h : Strong X r) (f : s ⟶ t) :
    ((x.bl v).map f).Fits (r.fee s t v) :=
  (x.bl_reads v h f).fits

lemma bl_app (h : Strong X r) (f : s ⟶ t) {k l k' l'}
    (a : k' ≤ (r.fee s t v).edge k) (b : l' ≤ (r.fee s t v).edge l) :
    ((x.bl v).map f).app ((x.bl_fits v h f).allows a) ((x.bl_fits v h f).allows b) =
      X.scroll f.le v k l k' l' :=
  (x.bl_reads v h f).app a b

lemma reads_elem (f : s ⟶ t) (e : s.val.root = t.val.root) :
    Reads (x:=x) f.le ((x.bl v).map f) 1 := by
  have := x.bl_reads v x.spec f
  rwa [x.rate.free s t ⟨f.le,e⟩] at this

lemma elem_fits (f : s ⟶ t) (e : s.val.root = t.val.root) :
    ((x.bl v).map f).Fits 1 :=
  (x.reads_elem v f e).fits

lemma elem_app (f : s ⟶ t) (e : s.val.root = t.val.root) (k l) :
    ((x.bl v).map f).app ((x.elem_fits v f e).refl k) ((x.elem_fits v f e).refl l) =
      X.scroll f.le v k l k l :=
  (x.reads_elem v f e).app (by simp) (by simp)



/-- The Laurent star diagram at one puncture. -/
@[instance_reducible]
def lv : p.Plays ⥤ IP C where
  obj s := ((x.bl v).obj s).laur
  map f := ((x.bl v).map f).laurMap
  map_id s := (x.bl v ⋙ Band.laurFunctor C).map_id s
  map_comp f g := (x.bl v ⋙ Band.laurFunctor C).map_comp f g

theorem lv_def : x.lv v = x.bl v ⋙ Band.laurFunctor C := rfl

-- Direct sum an arbitrary finite family; expose only Parts.
def partsObj {D I : Type*} [Category* D] [Abelian D] [Finite I] (Y : I → D) :
    Σ A : D, Parts Y A := by
  classical
  exact ⟨_,Parts.coproduct Parts.Sparse.finite⟩

/-- The finite direct sum. -/
def l : p.Plays ⥤ IP C := (partsObj x.lv).1

def lParts : Parts x.lv x.l := (partsObj x.lv).2

def lparts (s : p.Plays) : Parts (fun v ↦ (x.lv v).obj s) (x.l.obj s) :=
  x.lParts.map ((evaluation _ _).obj s)

@[reassoc] lemma lparts_map_π (f : s ⟶ t) :
    x.l.map f ≫ (x.lparts t).π v = (x.lparts s).π v ≫ (x.lv v).map f :=
  (x.lParts.π v).naturality _

@[reassoc] lemma lparts_ι_map (f : s ⟶ t) :
    (x.lparts s).ι v ≫ x.l.map f = (x.lv v).map f ≫ (x.lparts t).ι v :=
  ((x.lParts.ι v).naturality _).symm


variable (s) (c : ℝ)

/-- Expansion in an inner Laurent tail. -/
def highTail (a : PVec p) {k} (ka : k ≤ -a v) :
    IP.const.obj (X.high s c a) ⟶ ((x.bl v).obj s).tail k :=
  ((x.bl v).obj s).tailLift
    (fun l ↦ IP.const.map (X.expand s c a v k l ka)) (fun _ _ h ↦ by
      rw [← IP.const.map_comp]
      exact congrArg IP.const.map (x.expand_scroll s c a v ka le_rfl h))

@[reassoc]
lemma highTail_π (a : PVec p) {k} (ka : k ≤ -a v) (l) :
    x.highTail s v c a ka ≫ ((x.bl v).obj s).tailπ k l =
      IP.const.map (X.expand s c a v k l ka) :=
  ((x.bl v).obj s).tailLift_π ..

def highLv (a : PVec p) :
    IP.const.obj (X.high s c a) ⟶ (x.lv v).obj s :=
  x.highTail s v c a le_rfl ≫ ((x.bl v).obj s).tailι _

def highL (a : PVec p) :
    IP.const.obj (X.high s c a) ⟶ x.l.obj s :=
  (x.lparts s).lift fun v ↦ x.highLv s v c a

@[reassoc]
lemma highL_π (a : PVec p) :
    x.highL s c a ≫ (x.lparts s).π v = x.highLv s v c a :=
  (x.lparts s).lift_π ..


@[reassoc]
lemma highTail_tr (a : PVec p) {k k'} (ka : k ≤ -a v) (h : k' ≤ k) :
    x.highTail s v c a ka ≫ ((x.bl v).obj s).tailTr h =
      x.highTail s v c a (h.trans ka) := by
  refine Band.tail_ext _ fun _ ↦ ?_
  rw [Category.assoc,Band.tailTr_π,x.highTail_π,x.highTail_π_assoc,← IP.const.map_comp]
  exact congrArg IP.const.map (x.expand_scroll s c a v ka h le_rfl)

@[reassoc]
lemma highTail_ι (a : PVec p) {k} (ka : k ≤ -a v) :
    x.highTail s v c a ka ≫ ((x.bl v).obj s).tailι k = x.highLv s v c a := by
  rw [← x.highTail_tr s v c a le_rfl ka, Category.assoc, Band.tailTr_ι]
  rfl



variable {s c} {a b : PVec p} {d : ℝ}

@[reassoc]
lemma highTail_map (h : Strong X r) (j : r.Trip s t c a d b)
    {k k'} (ka : k ≤ -a v) (kb : k' ≤ -b v) (w : k' ≤ (r.fee s t v).edge k) :
    x.highTail s v c a ka ≫
      ((x.bl v).map (homOfLE j.le)).tailMap ((x.bl_fits v h _).allows w) =
    IP.const.map (X.carry j.le c a d b) ≫ x.highTail t v d b kb := by
  apply Band.tail_ext
  intro l'
  obtain ⟨l,hl⟩ := (r.fee s t v).edge_high l'
  rw [Category.assoc, Band.Hom.tailMap_π _ _ ((x.bl_fits v h _).allows hl), Category.assoc,
    x.highTail_π, x.highTail_π_assoc, x.bl_app v h _ w hl,
    ← IP.const.map_comp, ← IP.const.map_comp, h.expand_scroll j ⟨j.le,w,hl⟩ ka kb]

lemma highLv_map (h : Strong X r) (j : r.Trip s t c a d b) :
    x.highLv s v c a ≫ (x.lv v).map (homOfLE j.le) =
      IP.const.map (X.carry j.le c a d b) ≫ x.highLv t v d b := by
  have w : -b v ≤ (r.fee s t v).edge (-a v) := by
    simpa using neg_le_neg (j.pay v)
  unfold highLv lv
  rw [Category.assoc]
  erw [Band.Hom.tailι_map _ ((x.bl_fits v h _).allows w),
    x.highTail_map_assoc v h j le_rfl le_rfl w]


@[reassoc]
lemma highL_map (h : Strong X r) (j : r.Trip s t c a d b) :
    x.highL s c a ≫ x.l.map (homOfLE j.le) =
      IP.const.map (X.carry j.le c a d b) ≫ x.highL t d b := by
  refine (x.lparts t).π_ext fun v ↦ ?_
  rw [Category.assoc, Category.assoc, lparts_map_π, highL_π, highL_π_assoc,
    x.highLv_map v h j]

@[reassoc]
lemma highL_same (h : Strong X r) (j : r.Trip s s c a d b) :
    IP.const.map (X.carry j.le c a d b) ≫ x.highL s d b = x.highL s c a := by
  rw [← x.highL_map h j, show homOfLE j.le = 𝟙 s from rfl, x.l.map_id, Category.comp_id]

variable (s c)

@[reassoc]
lemma highL_inc (ab : a ≤ b) :
    IP.const.map (X.carry (le_refl s) c a c b) ≫ x.highL s c b = x.highL s c a := by
  by_cases ha : x.rate.High s c a
  · exact x.highL_same x.spec (ha.inc ab)
  · exact (IP.const.map_isZero (x.spec.high_out ha)).eq_of_src ..


instance highLv_mono (a : PVec p) : Mono (x.highLv s v c a) := by
  let floor := x.rate.floor s c
  let k := a v - max 0 (deg a - floor)
  let b := a.update v k
  have low : x.rate.Low s c b := by
    change deg (a.update _ _) ≤ floor
    rw [deg_update]
    dsimp [k]
    linarith [le_max_right 0 (deg a - floor)]
  have bump : Bump v b a :=
    ⟨update_le le_rfl (sub_le_self _ (le_max_left ..)),
      fun h ↦ update_of_ne _ _ h⟩
  have := x.spec.expand_detect low bump
  have : Mono (x.highTail s v c a le_rfl) :=
    mono_of_mono_fac (x.highTail_π s v c a le_rfl (-b v))
  change Mono (x.highTail s v c a le_rfl ≫ ((x.bl v).obj s).tailι _)
  infer_instance

instance highL_mono (a : PVec p) : Mono (x.highL s c a) :=
  mono_of_mono_fac (x.highL_π s Classical.ofNonempty c a)

instance highTail_mono (a : PVec p) {k} (ka : k ≤ -a v) :
    Mono (x.highTail s v c a ka) :=
  @mono_of_mono_fac _ _ _ _ _ _ _ _ (x.highLv_mono s v c a) (x.highTail_ι s v c a ka)

/-- Any realization proof gives strict detection at a puncture. -/
lemma highLv_detect (a) {Z : IP C} (f g : Z ⟶ IP.const.obj (X.high s c a)) :
    f = g ↔ f ≫ x.highLv s v c a = g ≫ x.highLv s v c a := (cancel_mono _).symm

end Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
