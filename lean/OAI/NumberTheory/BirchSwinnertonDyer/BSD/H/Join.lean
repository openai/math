module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Cap

/-!
# Static price recession and extraneous records

A `Config.Join X Y Z` expresses synchronized observations with looks
the same and center and size in Z obtained by adding those in X and Y
(in a common apartment for each observation). Then the local (or global)
price of Z is bounded by that of X plus the *global* price of Y.
Also the price changes by a bounded amount if we hold Y fixed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I : Type}

/-! ## Dilation -/

namespace Pose
variable (p : Pose)

lemma dil_zero : p.dilate 0 = ⟨0,0⟩ := by
  obtain ⟨P,⟨x,h⟩,-⟩ := Pages.two p.center p.center
  simp [dilate, ← h, P.dilate_place (le_refl (0 : ℝ))]

@[simp] lemma dil_one : p.dilate 1 = p := by
  obtain ⟨P,⟨x,h⟩,-⟩ := Pages.two p.center p.center
  unfold dilate
  rw [← h, P.dilate_place (NNReal.coe_nonneg _)]
  simp [h]

@[simp] lemma dil_dil (a b) : (p.dilate b).dilate a = p.dilate (a*b) := by
  obtain ⟨P,⟨x,h⟩,-⟩ := Pages.two p.center p.center
  simp only [dilate, ← h, P.dilate_place (NNReal.coe_nonneg _)]
  simp [mul_smul, mul_assoc]

lemma dil_shift (a v) : (p.shift v).dilate a = (p.dilate a).shift (a • v) :=
  Pose.ext (Space.ext (smul_add ..) rfl) rfl

end Pose

namespace Obs
variable (o : Obs F Λ)

@[simp] lemma dil_one : o.dilate 1 = o := by simp [dilate]

@[simp] lemma dil_dil (a b) : (o.dilate b).dilate a = o.dilate (a*b) := by simp [dilate]

lemma dil_shift (a v) : (o.shift v).dilate a = (o.dilate a).shift (a • v) :=
  Prod.ext rfl (o.2.dil_shift a v)

lemma dil_record (a x) (f : Λ → A) :
    dilate a (.record x f) = (Obs.record (Space.dilate a x) f : Obs F Λ) := by
  simp [dilate, record, Pose.dilate]

lemma dil_record_base (a) (x : Base) (f : Λ → A) :
    dilate a (.record x.place f) = (Obs.record (Base.place (a • x)) f : Obs F Λ) := by
  rw [dil_record,Base.place,Space.dilate_ofBase]
  rfl

lemma shift_record_base (v) (x : Base) (f : Λ → A) :
    shift v (.record x.place f) = (Obs.record (Base.place (x+v)) f : Obs F Λ) := rfl

end Obs

namespace Config
variable (W V : Config F Λ)

@[simp] lemma dil_empty (a) : dilate a (0 : Config F Λ) = 0 := rfl

@[simp] lemma dil_cons (a o) :
    dilate a (o ::ₘ W) = o.dilate a ::ₘ W.dilate a :=
  Multiset.map_cons ..

@[simp] lemma dil_singleton (a) (o : Obs F Λ) : dilate a {o} = {o.dilate a} := rfl

@[simp] lemma dil_add (a) : dilate a (W+V) = W.dilate a + V.dilate a :=
  Multiset.map_add ..

lemma dil_sum {ι : Type*} (s : Finset ι) (w : ι → Config F Λ) (a) :
    dilate a (∑ i ∈ s, w i) = ∑ i ∈ s, (w i).dilate a := by
  classical
  induction s using Finset.induction_on <;> simp [*]

@[simp] lemma dil_one : W.dilate 1 = W := by
  induction W using Multiset.induction_on <;> simp [*]

@[simp] lemma dil_dil (a b) : (W.dilate b).dilate a = W.dilate (a*b) := by
  induction W using Multiset.induction_on <;> simp [*]

lemma dil_shift (a v) : (W.shift v).dilate a = (W.dilate a).shift (a • v) := by
  induction W using Multiset.induction_on <;> simp [*,Obs.dil_shift]

lemma dil_pull (a) (p : Λ' → Λ) :
    (W.pull p).dilate a = (W.dilate a).pull p := by
  simp only [dilate,pull_def,Multiset.map_map]; rfl

end Config

/-! ## Join -/

namespace Pose

def Join (p q r : Pose) : Prop :=
  (∃ (P : Page) (x y : Plane), p.center = P.place x ∧ q.center = P.place y ∧
    r.center = P.place (x+y)) ∧ r.size = p.size + q.size

namespace Join
variable {p q r : Pose}

lemma swap (h : Join p q r) : Join q p r := by
  obtain ⟨⟨P,x,y,a,b,c⟩,d⟩ := h
  exact ⟨⟨P,y,x,b,a,by rw [c,add_comm]⟩,by rw [d,add_comm]⟩

lemma shift (h : Join p q r) (u v) : Join (p.shift u) (q.shift v) (r.shift (u+v)) := by
  obtain ⟨⟨P,x,y,a,b,c⟩,d⟩ := h
  refine ⟨⟨P,x + Base.plane u,y + Base.plane v,?_,?_,?_⟩,d⟩
  · simp [Pose.shift,a,Base.plane,P.place_add_ofBase]
  · simp [Pose.shift,b,Base.plane,P.place_add_ofBase]
  · rw [add_add_add_comm x, ← map_add]
    simp only [Pose.shift,c,Base.plane,P.place_add_ofBase]

lemma ray (p : Pose) (a b) : Join (p.dilate a) (p.dilate b) (p.dilate (a+b)) := by
  obtain ⟨P,⟨x,h⟩,-⟩ := Pages.two p.center p.center
  simp only [Join,dilate,← h,P.dilate_place (NNReal.coe_nonneg _)]
  exact ⟨⟨P,_,_,rfl,rfl,by rw [NNReal.coe_add,add_smul]⟩,add_mul ..⟩

lemma dist_eq (h : Join p q r) :
    dist r.center p.center = dist q.center 0 := by
  obtain ⟨⟨P,x,y,a,b,c⟩,-⟩ := h
  rw [a,b,c,← P.place_zero,P.dist_place,P.dist_place]
  simp [dist_eq_norm]

lemma interp (h : Join p q r) {t : ℝ} (a b : ℝ≥0)
    (ha : (1-t) * a = (1:ℝ)) (hb : t * b = (1:ℝ)) :
    Interp t (p.dilate a) (q.dilate b) r := by
  obtain ⟨⟨P,x,y,hx,hy,hz⟩,e⟩ := h
  refine ⟨?_,?_⟩

  · simp only [dilate, hx, hy, hz, P.dilate_place (NNReal.coe_nonneg _)]
    exact ⟨P,_,_,rfl,rfl,by rw [smul_smul,smul_smul,ha,hb,one_smul,one_smul]⟩
  · simp [dilate, e, ← mul_assoc, ha,hb]

end Join
end Pose

lemma DynPose.join (p : DynPose) (s t) : Pose.Join (p.eval s) (p.eval t) (p.eval (s+t)) := by
  simp only [eval,Coeff.eval_plus]
  exact ⟨⟨p.page,_,_,rfl,rfl,rfl⟩,rfl⟩

namespace Obs

def lip (o : Obs F Λ) : ℝ :=
  dist o.2.center 0 * Real.log (Nat.card (Set.range o.1.sym)) +
    o.2.size * o.1.kind.rate

lemma lip_dil (o : Obs F Λ) (a) : (o.dilate a).lip = a * o.lip := by
  have d : dist (Space.dilate a o.2.center) 0 = a * dist o.2.center 0 := by
    obtain ⟨P,⟨x,h⟩,-⟩ := Pages.two o.2.center o.2.center
    rw [← h, P.dilate_place (NNReal.coe_nonneg _), ← P.place_zero,
      P.dist_place, P.dist_place, dist_zero_right, dist_zero_right,
      norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
  simp [lip,dilate,Pose.dilate,d,mul_add,mul_assoc]

def Join (x y z : Obs F Λ) : Prop :=
  x.1 = z.1 ∧ y.1 = z.1 ∧ Pose.Join x.2 y.2 z.2

end Obs

namespace Config

def lip (X : Config F Λ) : ℝ := (X.map Obs.lip).sum

lemma lip_dil (X : Config F Λ) (a) : (X.dilate a).lip = a * X.lip := by
  unfold lip
  induction X using Multiset.induction_on <;> simp [*, Obs.lip_dil,mul_add]

inductive Join : Config F Λ → Config F Λ → Config F Λ → Prop
  | nil : Join 0 0 0
  | cons {X Y Z x y z} : Join X Y Z → Obs.Join x y z → Join (x ::ₘ X) (y ::ₘ Y) (z ::ₘ Z)

namespace Join
variable {X Y Z : Config F Λ}

lemma swap (h : Join X Y Z) : Join Y X Z := by
  induction h with
  | nil => exact .nil
  | cons _ h ih => exact ih.cons ⟨h.2.1,h.1,h.2.2.swap⟩

lemma singleton {x y z : Obs F Λ} (h : Obs.Join x y z) : Join {x} {y} {z} :=
  .cons .nil h

lemma add {U V W} (h : Join X Y Z) (g : Join U V W) :
    Join (X+U) (Y+V) (Z+W) := by
  induction h with
  | nil => simpa
  | cons _ h ih => simpa using ih.cons h

lemma sum {ι : Type*} (s : Finset ι) {x y z : ι → Config F Λ}
    (h : ∀ i ∈ s, Join (x i) (y i) (z i)) :
    Join (∑ i ∈ s, x i) (∑ i ∈ s, y i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (nil (F := F) (Λ := Λ))
  | insert _ _ hi ih =>
    simp only [Finset.forall_mem_insert] at h
    obtain ⟨h,g⟩ := h
    simpa [hi] using h.add (ih g)

lemma pull (h : Join X Y Z) (p : Λ' → Λ) : Join (X.pull p) (Y.pull p) (Z.pull p) := by
  induction h with
  | nil => exact .nil
  | cons _ h ih =>
    rw [pull_cons,pull_cons,pull_cons]
    exact ih.cons ⟨congrArg (Look.pull p) h.1,congrArg (Look.pull p) h.2.1,h.2.2⟩

lemma shift (h : Join X Y Z) (u v : Base) :
    Join (X.shift u) (Y.shift v) (Z.shift (u+v)) := by
  induction h with
  | nil => exact .nil
  | cons _ h ih =>
    rw [shift_cons,shift_cons,shift_cons]
    exact ih.cons ⟨h.1,h.2.1,h.2.2.shift ..⟩

lemma ray (X : Config F Λ) (a b) :
    Join (X.dilate a) (X.dilate b) (X.dilate (a+b)) := by
  induction X using Multiset.induction_on with
  | empty => exact .nil
  | cons _ _ ih =>
    rw [dil_cons, dil_cons, dil_cons]
    exact ih.cons ⟨rfl,rfl,.ray ..⟩

lemma self (X : Config F Λ) : Join X (X.dilate 0) X := by simpa using ray X 1 0

lemma record (f : Λ → A) (x y : Base) :
    Obs.Join (F := F) (.record x.place f) (.record y.place f) (.record (Base.place (x+y)) f) :=
  ⟨rfl, rfl, ⟨default, Base.plane x, Base.plane y,
    (Pages.place_ofBase ..).symm,(Pages.place_ofBase ..).symm, by
      rw [← map_add]
      exact (Pages.place_ofBase ..).symm⟩,
    (zero_add (0 : ℝ≥0)).symm⟩

structure Atom (F : Type) [Field F] [NumberField F] [Places F] (Λ : Type) where
  x : Obs F Λ
  y : Obs F Λ
  z : Obs F Λ
  join : Obs.Join x y z

lemma repr (h : Join X Y Z) : ∃ m : Multiset (Atom F Λ),
    X = m.map Atom.x ∧ Y = m.map Atom.y ∧ Z = m.map Atom.z := by
  induction h with
  | nil => exact ⟨0,rfl,rfl,rfl⟩
  | cons _ h ih =>
    obtain ⟨m,rfl,rfl,rfl⟩ := ih
    exact ⟨⟨_,_,_,h⟩ ::ₘ m, by simp⟩

variable [Finite Λ] [Nonempty Λ]

lemma move (h : Join X Y Z) (c : Channel F) :
    |price c Z - price c X| ≤ Y.lip := by
  obtain ⟨m,rfl,rfl,rfl⟩ := h.repr
  refine (price_moves c m (fun i _ => i.join.1.symm)).trans ?_
  apply le_of_eq
  rw [lip,Multiset.map_map]

  refine congrArg Multiset.sum (Multiset.map_congr rfl ?_)
  intro i _
  dsimp [Function.comp,Obs.lip,Look.moveFee]
  rw [← i.join.2.1, i.join.2.2.dist_eq, i.join.2.2.2, NNReal.coe_add,
    add_sub_cancel_left, abs_of_nonneg (NNReal.coe_nonneg _)]

private lemma pre (h : Join X Y Z) (c : Channel F) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    price c Z ≤ price c X + price none Y + t * (X.lip - price c X) := by
  have hpos : 0 < 1-t := sub_pos.mpr ht.2
  let a : ℝ≥0 := ⟨t / (1-t), div_nonneg ht.1.le hpos.le⟩
  let b : ℝ≥0 := ⟨t⁻¹, inv_nonneg.mpr ht.1.le⟩
  have ha : (1-t)*a = t := mul_div_cancel₀ _ hpos.ne'
  have hb : t*b = 1 := mul_inv_cancel₀ ht.1.ne'
  calc
    _ ≤ (1-t) * price c (X.dilate (1+a)) + t * price c (Y.dilate b) := by
      obtain ⟨m,rfl,rfl,rfl⟩ := h.repr
      simp only [dilate, Multiset.map_map]
      apply price_interp c ⟨ht.1.le,ht.2.le⟩
      intro i _
      refine ⟨i.join.1,i.join.2.1,i.join.2.2.interp _ _ ?_ hb⟩
      rw [NNReal.coe_add,NNReal.coe_one,mul_add,ha]
      ring

    _ ≤ (1-t) * (a * X.lip + price c X) + t * price none (Y.dilate b) := by
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ hpos.le)
        (mul_le_mul_of_nonneg_left (price_le_global ..) ht.1.le)
      rw [← sub_le_iff_le_add]
      simpa [lip_dil] using (abs_le.mp ((ray X 1 a).move c)).2
    _ = _ := by
      rw [mul_add, ← mul_assoc, ha, price_dilate, ← mul_assoc t, hb]
      ring

lemma recession (h : Join X Y Z) (c : Channel F) :
    price c Z ≤ price c X + price none Y := by
  have lim : Tendsto (fun t => price c X + price none Y + t * (X.lip - price c X))
      (𝓝[>] (0 : ℝ)) (𝓝 (price c X + price none Y)) := by
    simpa using (tendsto_const_nhds (x := price c X + price none Y)).add
      ((show Tendsto (fun t => t) (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds).mul_const (X.lip-price c X))
  exact ge_of_tendsto lim ((eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one))).mono fun _ ht => h.pre c ht)

end Join
end Config

lemma PState.join (S : PState F Λ) (s t) :
    Config.Join (S.eval s) (S.eval t) (S.eval (s+t)) := by
  induction S using Multiset.induction_on with
  | empty => exact .nil
  | cons _ _ ih =>
    rw [PState.eval_cons,PState.eval_cons,PState.eval_cons]
    exact ih.cons ⟨rfl,rfl,DynPose.join ..⟩

/-! ## Zero-size extras -/

namespace Config
variable {B : Type} {W R T : Config F Λ} {x : Point} {f : Λ → A}

lemma plus_singleton (W : Config F Λ) (o : Obs F Λ) : W + {o} = o ::ₘ W := by
  rw [add_comm,Multiset.singleton_add]

lemma Holds.det {g : Λ → B} (h : W.Holds x f)
    (d : ∀ l l', f l = f l' → g l = g l') :
    W.Holds x g :=
  fun l l' k => d l l' (h l l' k)

lemma Holds.post (h : W.Holds x f) (g : A → B) :
    W.Holds x (g ∘ f) :=
  h.det fun _ _ => congrArg g

lemma holds_tuple {ι : Type} {D : ι → Type} {f : ∀ i, Λ → D i}
    (h : ∀ i, W.Holds x (f i)) :
    W.Holds x (fun l i => f i l) :=
  fun _ _ k => funext fun i => h i _ _ k

lemma holds_rec (W : Config F Λ) (x : Point) (f : Λ → A) :
    Holds (Obs.record x f ::ₘ W) x f :=
  holds_record (by simp)

lemma Holds.up_left (h : W.Holds x f) (R : Config F Λ) :
    Holds (W+R) x f :=
  h.mono (Multiset.le_add_right ..)

lemma Holds.up_right (h : W.Holds x f) (R : Config F Λ) :
    Holds (R+W) x f :=
  h.mono (Multiset.le_add_left ..)

def Tiny (W : Config F Λ) : Prop := ∀ o ∈ W, o.2.size = 0

def Spare (W R : Config F Λ) : Prop :=
  ∀ o ∈ R, o.2.size = 0 ∧ W.Holds o.2.center o.1.sym

lemma Spare.tiny (h : W.Spare R) : R.Tiny := fun _ ho => (h _ ho).1

lemma Spare.mono (h : W.Spare R) (g : W ≤ T) : T.Spare R :=
  fun _ ho => ⟨(h _ ho).1, (h _ ho).2.mono g⟩

@[simp] lemma tiny_rec (x : Point) (f : Λ → A) :
    Tiny (F := F) {Obs.record x f} :=
  fun _ ho => by rw [Multiset.mem_singleton.mp ho]; rfl

@[simp] lemma tiny_add : Tiny (W+R) ↔ W.Tiny ∧ R.Tiny := by
  simp [Tiny, or_imp, forall_and]

@[simp] lemma tiny_sum {ι : Type*} (s : Finset ι) (r : ι → Config F Λ) :
    Tiny (∑ i ∈ s, r i) ↔ ∀ i ∈ s, (r i).Tiny := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Tiny]
  | insert _ _ hi ih => simp [*]

@[simp] lemma spare_rec : Spare W {Obs.record x f} ↔ W.Holds x f := by
  simp [Spare,Obs.record,Look.record,-Prod.forall]

@[simp] lemma spare_add : Spare W (R+T) ↔ W.Spare R ∧ W.Spare T := by
  simp only [Spare, Multiset.mem_add, or_imp]
  exact forall_and

@[simp] lemma spare_sum {ι : Type*} (s : Finset ι) (r : ι → Config F Λ) :
    Spare W (∑ i ∈ s, r i) ↔ ∀ i ∈ s, W.Spare (r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Spare]
  | insert _ _ hi ih => simp [*]

lemma spare_dil_zero (h : ∀ o ∈ R, W.Holds 0 o.1.sym) :
    W.Spare (R.dilate 0) := by
  intro _ ho
  obtain ⟨o,hm,rfl⟩ := Multiset.mem_map.mp ho
  rw [Obs.dilate,Pose.dil_zero]
  exact ⟨rfl,h o hm⟩

lemma Holds.spare_pull (h : W.Holds 0 f) (R : Config F A) :
    W.Spare (Config.pull f (R.dilate 0)) := by
  rw [← dil_pull]
  apply spare_dil_zero
  intro _ ho
  obtain ⟨o,_,rfl⟩ := Multiset.mem_map.mp ho
  exact h.post o.1.sym

variable [Finite Λ] [Nonempty Λ]

lemma Tiny.price_le (h : R.Tiny) (c : Channel F) (W : Config F Λ) :
    price c W ≤ price c (W + R) := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons o R ih =>
    rw [Multiset.add_cons, price_collapse _ _ o (h _ (by simp))]
    exact (ih (fun _ ho => h _ (by simp [ho]))).trans (price_le_record ..)

lemma Spare.price_eq (h : W.Spare R) (c : Channel F) :
    price c (W + R) = price c W := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons o R ih =>
    obtain ⟨s,g⟩ := h o (by simp)
    rw [Multiset.add_cons, price_collapse _ _ o s, (g.up_left _).price_record]
    exact ih (fun _ ho => h _ (by simp [ho]))

lemma price_weaken (h : Spare (W+T) R) (g : Tiny T) (c : Channel F) :
    price c (W+R) ≤ price c (W+T) :=
  (g.price_le c (W+R)).trans_eq (by rw [add_right_comm,h.price_eq])

lemma price_exchange (h : Spare (W+T) R) (g : Spare (W+R) T) (c : Channel F) :
    price c (W+R) = price c (W+T) :=
  (price_weaken h g.tiny c).antisymm (price_weaken g h.tiny c)

lemma price_det (c : Channel F) (W : Config F Λ) (x : Point) {g : Λ → B}
    (h : ∀ l l', f l = f l' → g l = g l') :
    price c (.record x g ::ₘ W) ≤ price c (.record x f ::ₘ W) := by
  rw [← plus_singleton,← plus_singleton]
  apply price_weaken _ (tiny_rec x f)
  rw [spare_rec,plus_singleton]
  exact (holds_rec W x f).det h

lemma price_det_eq (c : Channel F) (W : Config F Λ) (x : Point) {g : Λ → B}
    (h : ∀ l l', f l = f l' ↔ g l = g l') :
    price c (.record x f ::ₘ W) = price c (.record x g ::ₘ W) :=
  (price_det _ _ _ (fun _ _ => (h _ _).mpr)).antisymm
    (price_det _ _ _ (fun _ _ => (h _ _).mp))

end Config
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
