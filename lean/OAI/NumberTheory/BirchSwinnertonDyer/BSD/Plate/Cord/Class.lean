module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Extensions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Stable

/-!
# Extension class of a short exact sequence of Cords
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
open scoped TensorProduct
open ExtQ Function

variable {G : Mesh} {X Y Z : Cord G}

theorem delta_id (X : Cord G) : X.delta X (fun _ => LinearMap.id) = 0 :=
  (delta_eq_zero ..).mpr (hom_id X)

namespace Seq
variable {i p} (h : X.Seq Y Z i p)

/-- Representative from our chosen rational splitting. -/
@[no_expose] def rep (h : X.Seq Y Z i p) : Z.Edge X := Edge.post X h.r (Z.delta Y h.s)

/-- Class of a short exact sequence. -/
def cls (h : X.Seq Y Z i p) : Z.Ext X := Ext.mk Z X h.rep

include h

theorem post_rep : Edge.post Y i h.rep = Z.delta Y h.s := by
  have hz : Edge.post Z p (Z.delta Y h.s) = 0 := by
    have : (fun v => p v ∘ₗ h.s v) = fun _ => LinearMap.id :=
      funext fun v => LinearMap.ext (h.ps v)
    rw [h.right.post_delta, this, delta_id]
  refine Edge.ext fun e x => h.bc_ir _ _ _ ?_
  rw [← Edge.post_apply, hz]; rfl

/-- Relation with the chosen splitting. -/
theorem rep_apply {v w} (e : G.E v w) (x) :
    (i w).baseChange ℂ (h.rep e x) = Z.delta Y h.s e x := by
  rw [← Edge.post_apply, post_rep]

theorem rep_fly {v w} (e : G.E v w) (x) :
    (i w).baseChange ℂ (h.rep e (Z.fly e x)) =
      Y.fly e ((h.s v).baseChange ℂ x) - (h.s w).baseChange ℂ (Z.fly e x) := by
  rw [rep_apply, delta_fly]

variable {A B C : Cord G}

/-- A representative of a pullback extension amounts to a rational lift
with given defect of equivariance. -/
theorem pull_cls_iff {f} (hf : A.Hom Z f) (r : A.Edge X) :
    hf.pull h.cls = Ext.mk A X r ↔
      ∃ t : ∀ v, A v →ₗ[ℚ] Y v, (∀ v x, p v (t v x) = f v x) ∧
        Edge.post Y i r = A.delta Y t := by
  let s v := h.s v ∘ₗ f v
  have hs v x : p v (s v x) = f v x := h.ps _ _
  have h0 : Edge.post Y i (Edge.pre A f h.rep) = A.delta Y s := by
    rw [show Edge.post Y i (Edge.pre A f h.rep) = Edge.pre A f (Edge.post Y i h.rep) from rfl]
    rw [post_rep, hf.pre_delta]
  rw [cls, hf.pull_mk, eq_comm, Ext.mk_eq]
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨s + (fun v => i v ∘ₗ g v), fun v x => ?_, ?_⟩
    · simp [h.zero, hs]
    · rw [map_add, ← h.left.post_delta, hg, map_sub, h0]
      abel
  · rintro ⟨t,ht,e⟩
    let g v := h.r v ∘ₗ (t v - s v)
    have hg : (fun v => i v ∘ₗ g v) = t - s := funext fun v => LinearMap.ext fun x =>
      h.ir v ((t v - s v) x) (by simp [hs, ht])
    refine ⟨g, Edge.post_injective Y h.inj ?_⟩
    rw [h.left.post_delta, hg, map_sub, map_sub, e, h0]

theorem cls_iff (r : Z.Edge X) :
    h.cls = Ext.mk Z X r ↔
      ∃ t : ∀ v, Z v →ₗ[ℚ] Y v, (∀ v x, p v (t v x) = x) ∧
        Edge.post Y i r = Z.delta Y t := by
  rw [← Hom.pull_id h.cls]
  exact h.pull_cls_iff (hom_id Z) r

theorem pull_cls_zero_iff {f} (hf : A.Hom Z f) :
    hf.pull h.cls = 0 ↔ ∃ g, A.Hom Y g ∧ ∀ v x, p v (g v x) = f v x := by
  rw [← map_zero (Ext.mk A X), pull_cls_iff]
  exact exists_congr fun g => by rw [map_zero, eq_comm (a := 0), delta_eq_zero, and_comm]

theorem cls_zero_iff :
    h.cls = 0 ↔ ∃ g, Z.Hom Y g ∧ ∀ v x, p v (g v x) = x := by
  rw [← Hom.pull_id h.cls]
  exact h.pull_cls_zero_iff (hom_id _)

theorem right_pull_cls : h.right.pull h.cls = 0 :=
  (h.pull_cls_zero_iff _).mpr ⟨_, hom_id _, fun _ _ => rfl⟩

theorem left_push_cls : h.left.push h.cls = 0 := by
  rw [cls, Hom.push_mk, post_rep, Ext.mk_delta]

/-- Extending a map on the kernel, with prescribed value on our splitting. -/
theorem extend_iff {a} (ha : X.Hom A a) (t : ∀ v, Z v →ₗ[ℚ] A v) :
    (∃ b, Y.Hom A b ∧ (∀ v x, b v (i v x) = a v x) ∧ (∀ v z, b v (h.s v z) = t v z)) ↔
      Edge.post A a h.rep = Z.delta A t := by
  constructor
  · rintro ⟨b,hb,hi,hs⟩
    have e : Edge.post A a h.rep = Edge.post A b (Edge.post Y i h.rep) := by
      have : a = fun v => b v ∘ₗ i v := (funext (fun v => LinearMap.ext (hi v))).symm
      rw [this]
      exact Edge.ext fun _ _ => by simp [Edge.post_apply, LinearMap.baseChange_comp]
    have : (fun v => b v ∘ₗ h.s v) = t := funext fun v => LinearMap.ext (hs v)
    rw [e, post_rep, hb.post_delta, this]
  · intro e
    let b v := a v ∘ₗ h.r v + t v ∘ₗ p v
    have hi v : b v ∘ₗ i v = a v := LinearMap.ext fun x => by simp [b, h.ri, h.zero]
    have hs v : b v ∘ₗ h.s v = t v := LinearMap.ext fun x => by simp [b, h.rs, h.ps]
    refine ⟨b, ⟨?_⟩, fun v => DFunLike.congr_fun (hi v), fun v => DFunLike.congr_fun (hs v)⟩
    intro v w u y
    have hi' v x : (b v).baseChange ℂ ((i v).baseChange ℂ x) = (a v).baseChange ℂ x := by
      rw [← hi, LinearMap.baseChange_comp]; rfl
    have hs' v x : (b v).baseChange ℂ ((h.s v).baseChange ℂ x) = (t v).baseChange ℂ x := by
      rw [← hs, LinearMap.baseChange_comp]; rfl
    rw [← h.bc_ir_sp ℂ v y]
    simp only [map_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [← h.left.comm, hi', hi', ha.comm]
    · generalize (p v).baseChange ℂ y = x
      rw [hs', ← sub_add_cancel (A.fly u _) ((t w).baseChange ℂ (Z.fly u x)),
        ← delta_fly Z A t, ← e, Edge.post_apply, ← hi', h.rep_fly, map_sub, hs',
        sub_add_cancel]

theorem push_cls_zero_iff {a} (ha : X.Hom A a) :
    ha.push h.cls = 0 ↔ ∃ b, Y.Hom A b ∧ ∀ v x, b v (i v x) = a v x := by
  rw [cls, Hom.push_mk, Ext.mk_eq_zero]
  constructor
  · rintro ⟨t,e⟩
    obtain ⟨b,hb,hi,-⟩ := (h.extend_iff ha t).mpr e.symm
    exact ⟨b,hb,hi⟩
  · rintro ⟨b,hb,hi⟩
    exact ⟨fun v => b v ∘ₗ h.s v, ((h.extend_iff ha _).mp ⟨b,hb,hi,fun _ _ => rfl⟩).symm⟩

theorem cls_zero_iff_left :
    h.cls = 0 ↔ ∃ b, Y.Hom X b ∧ ∀ v x, b v (i v x) = x := by
  rw [← Hom.push_id h.cls]
  exact h.push_cls_zero_iff (hom_id _)

variable {j q}

/-- Map of short exact sequences, with given maps on the ends,
iff extension classes agree (after respective push and pull). -/
theorem push_eq_pull_iff (k : A.Seq B C j q)
    {a c} (ha : X.Hom A a) (hc : Z.Hom C c) :
    ha.push h.cls = hc.pull k.cls ↔
      ∃ b, Y.Hom B b ∧ (∀ v x, b v (i v x) = j v (a v x)) ∧
        (∀ v y, q v (b v y) = c v (p v y)) := by
  rw [cls, Hom.push_mk, eq_comm, k.pull_cls_iff]
  have : Edge.post B j (Edge.post A a h.rep) =
      Edge.post B (fun v => j v ∘ₗ a v) h.rep :=
    Edge.ext fun _ _ => by simp [Edge.post_apply, LinearMap.baseChange_comp]
  simp only [this, ← h.extend_iff (k.left.comp ha)]
  constructor
  · rintro ⟨t,ht,b,hb,hi,hs⟩
    refine ⟨b,hb,hi, fun v y => ?_⟩
    rw [← h.ir_sp v y]
    simp [hi,hs,ht,h.zero,h.ps,k.zero]
  · rintro ⟨b,hb,hi,hq⟩
    refine ⟨fun v => b v ∘ₗ h.s v, fun v x => ?_, b,hb,hi, fun _ _ => rfl⟩
    rw [LinearMap.comp_apply, hq, h.ps]

theorem naturality (k : A.Seq B C j q) {a b c}
    (ha : X.Hom A a) (hb : Y.Hom B b) (hc : Z.Hom C c)
    (hi : ∀ v x, b v (i v x) = j v (a v x)) (hq : ∀ v y, q v (b v y) = c v (p v y)) :
    ha.push h.cls = hc.pull k.cls :=
  (h.push_eq_pull_iff k ha hc).mpr ⟨b,hb,hi,hq⟩

theorem push_eq_cls_iff (k : A.Seq B Z j q) {a} (ha : X.Hom A a) :
    ha.push h.cls = k.cls ↔
      ∃ b, Y.Hom B b ∧ (∀ v x, b v (i v x) = j v (a v x)) ∧
        (∀ v y, q v (b v y) = p v y) := by
  rw [← Hom.pull_id k.cls]
  exact h.push_eq_pull_iff k ha (hom_id _)

theorem cls_eq_pull_iff (k : X.Seq B C j q) {c} (hc : Z.Hom C c) :
    h.cls = hc.pull k.cls ↔
      ∃ b, Y.Hom B b ∧ (∀ v x, b v (i v x) = j v x) ∧
        (∀ v y, q v (b v y) = c v (p v y)) := by
  rw [← Hom.push_id h.cls]
  exact h.push_eq_pull_iff k (hom_id _) hc

theorem cls_eq_cls_iff (k : X.Seq B Z j q) :
    h.cls = k.cls ↔
      ∃ b, Y.Hom B b ∧ (∀ v x, b v (i v x) = j v x) ∧ (∀ v y, q v (b v y) = p v y) := by
  rw [← Hom.push_id h.cls]
  exact h.push_eq_cls_iff k (hom_id _)

/-- Short five lemma, injective case, at a vertex. -/
theorem middle_injective (k : A.Seq B C j q)
    {v} (a : X v →ₗ[ℚ] A v) (b : Y v →ₗ[ℚ] B v) (c : Z v →ₗ[ℚ] C v)
    (hi : ∀ x, b (i v x) = j v (a x)) (hq : ∀ y, q v (b y) = c (p v y))
    (ha : Injective a) (hc : Injective c) : Injective b := by
  apply (injective_iff_map_eq_zero b).mpr
  intro y hy
  have hp : p v y = 0 := hc (by rw [← hq,hy,map_zero,map_zero])
  obtain ⟨x,rfl⟩ := (h.ex v y).mp hp
  have : x = 0 := ha ((k.inj v) (by rw [← hi,hy,map_zero,map_zero]))
  rw [this,map_zero]

theorem middle_surjective (k : A.Seq B C j q)
    {v} (a : X v →ₗ[ℚ] A v) (b : Y v →ₗ[ℚ] B v) (c : Z v →ₗ[ℚ] C v)
    (hi : ∀ x, b (i v x) = j v (a x)) (hq : ∀ y, q v (b y) = c (p v y))
    (ha : Surjective a) (hc : Surjective c) : Surjective b := by
  intro t
  obtain ⟨z,hz⟩ := hc (q v t)
  obtain ⟨y,rfl⟩ := h.surj v z
  obtain ⟨u,hu⟩ := (k.ex v (t - b y)).mp (by simp [hq,hz])
  obtain ⟨x,rfl⟩ := ha u
  exact ⟨i v x + y, by simp [hi,hu]⟩

end Seq

/-! ## Triangular representative -/

variable (X Y)

/-- The canonical extension for a matrix family. Coordinates are quotient first,
then kernel. -/
@[instance_reducible] def tri (r : X.Edge Y) : Cord G where
  fiber v := X v × Y v
  fly e := TensorProduct.prodRight ℚ ℂ ℂ _ _ ≪≫ₗ
    (X.fly e).skewProd (Y.fly e) (r e ∘ₗ (X.fly e).toLinearMap) ≪≫ₗ
    (TensorProduct.prodRight ℚ ℂ ℂ _ _).symm

section
variable {k : Type} [Field k] [CharZero k] {A B : Type}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]

theorem prodRight_inl (x : k ⊗[ℚ] A) :
    TensorProduct.prodRight ℚ k k A B ((LinearMap.inl ℚ A B).baseChange k x) = (x,0) := by
  induction x <;> apply Prod.ext <;> simp [*]

theorem prodRight_inr (x : k ⊗[ℚ] B) :
    TensorProduct.prodRight ℚ k k A B ((LinearMap.inr ℚ A B).baseChange k x) = (0,x) := by
  induction x <;> apply Prod.ext <;> simp [*]

end

theorem tri_fly (r : X.Edge Y) {v w} (e : G.E v w) (x) :
    TensorProduct.prodRight ℚ ℂ ℂ (X w) (Y w) ((X.tri Y r).fly e x) =
      let t := TensorProduct.prodRight ℚ ℂ ℂ (X v) (Y v) x
      (X.fly e t.1, Y.fly e t.2 + r e (X.fly e t.1)) := by
  simp [tri, LinearEquiv.skewProd_apply]

theorem tri_seq (r : X.Edge Y) : Y.Seq (X.tri Y r) X
    (fun _ => LinearMap.inr ..) (fun _ => LinearMap.fst ..) where
  left := ⟨fun {_ w} e x => by
    apply (TensorProduct.prodRight ℚ ℂ ℂ (X w) (Y w)).injective
    erw [prodRight_inr, tri_fly, prodRight_inr]; simp⟩
  right := ⟨fun {v w} e x =>
    (BC.fst_prodRight (V := X w) (W := Y w) ((X.tri Y r).fly e x)).symm.trans <|
      (congrArg Prod.fst (tri_fly X Y r e x)).trans <|
        congrArg (X.fly e) (BC.fst_prodRight (V := X v) (W := Y v) x)⟩
  inj _ _ _ h := congrArg Prod.snd h
  ex _ t := ⟨fun h => ⟨t.2, Prod.ext h.symm rfl⟩, by rintro ⟨_,rfl⟩; rfl⟩
  surj _ x := ⟨(x,0),rfl⟩

theorem tri_cls (r : X.Edge Y) : (X.tri_seq Y r).cls = Ext.mk X Y r := by
  rw [Seq.cls_iff]
  refine ⟨fun _ => LinearMap.inl .., fun _ _ => rfl, Edge.ext_fly fun {v w} e x => ?_⟩
  rw [delta_fly, Edge.post_apply]
  apply (TensorProduct.prodRight ℚ ℂ ℂ (X w) (Y w)).injective
  erw [prodRight_inr, map_sub, tri_fly, prodRight_inl, prodRight_inl]
  apply Prod.ext <;> simp

variable {X Y} in
theorem Ext.exists_seq (x : X.Ext Y) :
    ∃ W : Cord G, ∃ i p, ∃ h : Y.Seq W X i p, x = h.cls := by
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
  exact ⟨_,_,_,tri_seq X Y r,(tri_cls X Y r).symm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
