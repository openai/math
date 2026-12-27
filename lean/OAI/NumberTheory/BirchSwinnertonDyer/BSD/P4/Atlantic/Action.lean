module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.Atlantic

/-!
# Atlantic action on global points; rules and their prefix extension
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Atlantic

open Depth Depth.RCat Filter Topology
open Wide Laurent

variable {V : Type} {o : V} {h : V → ℝ}
  {C : Type*} [Category* C] [Preadditive C] [RankCat C] {T : TameSys C}
  [T.Law] [T.RankComplete] [T.AllObj] [T.AllMap] {P : Pack C} [T.Packs P]
variable {A B D : Atlantic o h T P} {a b : Pole V} {R S U : C}

local notation "J" => RCat.core T Regime.L

namespace G

private lemma acts (f : A ⟶ B) (x : A.G R) :
    ∃ y, ∀ v, localAt v y = Point.post (f.localMap v) (localAt v x) := by
  classical
  apply exists_global
  intro ε e
  obtain ⟨a,ha,g,b⟩ := approx x e
  let s : Finset V := {o}
  have hs : o ∈ s := by simp [s]
  obtain ⟨d,hd⟩ := f.exists_target (s:=s) a
  obtain ⟨z,hz⟩ := mem_window A s a hs ha (.refl ..) g
  refine ⟨window B s d hs (Point.post (f.actΓ s a d hs) z), fun v => ?_⟩
  rw [localAt_window, ← Point.post_comp,Hom.actΓ_exp hs hd v,Point.post_comp,
    ← localAt_window, hz, ← map_sub, ← map_sub]
  rw [← total_localAt v] at b
  exact (Point.total_post ..).trans b.le

private def shot (f : A ⟶ B) (x : A.G R) : B.G R := (acts f x).choose

private lemma shot_eq (f : A ⟶ B) (x : A.G R) (v : V) :
    localAt v (shot f x) = Point.post (f.localMap v) (localAt v x) :=
  (acts f x).choose_spec _

/-- The action. -/
def act (f : A ⟶ B) : A.G R →+ B.G R where
  toFun := shot f
  map_zero' := localAt_injective o (by simp [shot_eq])
  map_add' _ _ := localAt_injective o (by simp [shot_eq])

variable (x : A.G R)

lemma localAt_act (f : A ⟶ B) (v : V) :
    localAt v (act f x) = Point.post (f.localMap v) (localAt v x) :=
  shot_eq ..

lemma norm_act (f : A ⟶ B) : ‖act f x‖ ≤ ‖x‖ := by
  rw [← total_localAt o,localAt_act, ← total_localAt o]
  exact Point.total_post ..

lemma lip_act (f : A ⟶ B) : LipschitzWith 1 (act (R:=R) f) :=
  LipschitzWith.of_dist_le_mul fun _ _ => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm_sub, dist_eq_norm_sub, ← map_sub]
    exact norm_act ..

@[fun_prop] lemma continuous_act (f : A ⟶ B) : Continuous (act (R:=R) f) :=
  (lip_act _).continuous

lemma pre_act (f : A ⟶ B) (g : S ⟶ R) :
    pre g (act f x) = act f (pre g x) :=
  localAt_injective o (by rw [localAt_pre, localAt_act,localAt_act,localAt_pre,
    Point.pre_post])

@[simp] lemma act_id : act (𝟙 A) x = x :=
  localAt_injective o (by rw [localAt_act, Hom.localMap_id, Point.post_id])

lemma act_comp (f : A ⟶ B) (g : B ⟶ D) :
    act (f ≫ g) x = act g (act f x) :=
  localAt_injective o (by rw [localAt_act, Hom.localMap_comp, localAt_act,localAt_act,
    Point.post_comp])

@[simp] lemma act_zero : act (0 : A ⟶ B) x = 0 :=
  localAt_injective o (by rw [localAt_act,Hom.localMap_zero,Point.post_zero,map_zero])

@[simp] lemma act_neg (f : A ⟶ B) : act (-f) x = - act f x :=
  localAt_injective o (by rw [localAt_act,Hom.localMap_neg,Point.post_neg,map_neg,
    localAt_act])

lemma act_add (f g : A ⟶ B) : act (f+g) x = act f x + act g x :=
  localAt_injective o (by rw [localAt_act,Hom.localMap_add,Point.post_add,map_add,
    localAt_act, localAt_act])

lemma act_sub (f g : A ⟶ B) : act (f-g) x = act f x - act g x := by
  rw [sub_eq_add_neg,act_add,act_neg,sub_eq_add_neg]

lemma act_sum {ι : Type*} (s : Finset ι) (f : ι → (A ⟶ B)) :
    act (∑ i ∈ s, f i) x = ∑ i ∈ s, act (f i) x :=
  map_sum (⟨⟨fun g => act g x, act_zero _⟩, act_add x⟩ : (A ⟶ B) →+ B.G R) f s

lemma act_ext [Nontrivial V] {f g : A ⟶ B}
    (h : ∀ {R : C} (x : A.G R), act f x = act g x) : f = g := by
  refine hom_ext fun v => Point.post_ext fun x =>
    (A.denseRange_localAt v).induction_on x
      (isClosed_eq (Point.continuous_post _) (Point.continuous_post _))
      (fun _ => ?_)
  rw [← localAt_act, h,localAt_act]

lemma plant_ext [Nontrivial V] {f g : A ⟶ B}
    (h : ∀ {a : Pole V} ha, act f (plant A ha (𝟙 (A.wide.E a))) =
      act g (plant A ha (𝟙 (A.wide.E a)))) : f = g := by
  refine act_ext fun x => induction x
    (isClosed_eq (continuous_act _) (continuous_act _)) (fun ha w => ?_)
  rw [← Category.comp_id w, ← pre_plant, ← pre_act, h, pre_act]

lemma act_window {s : Finset V} (hs : o ∈ s) (f : A ⟶ B)
    (h : f.AllowsOff s a b) (x : Point R (A.Γ s a hs)) :
    act f (window A s a hs x) = window B s b hs (Point.post (f.actΓ s a b hs) x) :=
  localAt_injective o (by rw [localAt_act,localAt_window,localAt_window,
    ← Point.post_comp, ← Point.post_comp, Hom.actΓ_exp hs h])

lemma act_plant {f : A.wide ⟶ B.wide} (hf : Lifts A B f) (ha : A.wide.High a)
    (hb : B.wide.High b) (e : f.Allows a b) (w : R ⟶ A.wide.E a) :
    act (ofSmooth A B f hf) (plant A ha w) = plant B hb (w ≫ f.onE ha hb e) :=
  localAt_injective o (by rw [localAt_act,localAt_plant,localAt_plant,
    Point.post_of, Category.assoc, A.expand_ofSmooth _ _ _ _ ha hb e,
    ← Functor.map_comp_assoc])

end G

open G

/-- A rule on global sections, valued in global points. -/
@[ext] structure Rule (A B : Atlantic o h T P) where
  put {a : Pole V} (ha : A.wide.High a) : B.G (A.wide.E a)
  inc {a b : Pole V} (ha : A.wide.High a) (h : a ≤ b) :
    pre (A.wide.inc ha h) (put (ha.mono h)) = put ha

/-- Rule coming from an Atlantic arrow. -/
def rule (f : A ⟶ B) : Rule A B where
  put ha := act f (plant A ha (𝟙 _))
  inc ha h := by rw [pre_act,pre_plant,Category.comp_id,
    ← Category.id_comp (A.wide.inc ..),plant_inc]

variable (r : Rule A B) (f : A ⟶ B) (ha : A.wide.High a)

lemma rule_put : (rule f).put ha = act f (plant A ha (𝟙 _)) := by rfl

lemma rule_injective [Nontrivial V] : Function.Injective (rule (A:=A) (B:=B)) :=
  fun _ _ e => plant_ext fun ha => by rw [← rule_put,e,rule_put]

namespace Rule

lemma pre_inc (h : a ≤ b) (x : R ⟶ A.wide.E a) :
    pre (x ≫ A.wide.inc ha h) (r.put (ha.mono h)) = pre x (r.put ha) := by
  rw [pre_comp,r.inc]

variable (v : V)

/-- Prefix estimate sufficing for uniform extension at a place. -/
@[expose] def Modulus : Prop :=
  ∀ (l : ℤ) (ε : ℝ), 0 < ε → ∃ k : ℤ,
    ∀ {a : Pole V} ha {R : C} (x : R ⟶ A.wide.E a),
    Point.rate l (localAt v (pre x (r.put ha))) ≤
    Point.rate k (localAt v (plant A ha x)) + ε

private structure Test (A : Atlantic o h T P) (R : C) where
  a : Pole V
  ha : A.wide.High a
  x : R ⟶ A.wide.E a

private def input (t : Test A R) := localAt v (plant A t.ha t.x)

private def output (t : Test A R) := localAt v (pre t.x (r.put t.ha))

private lemma sub_pair (p q : Test A R) : ∃ z,
    input v z = input v p - input v q ∧
    output r v z = output r v p - output r v q := by
  refine ⟨⟨p.a ⊔ q.a, p.ha.mono le_sup_left, p.x ≫ A.wide.inc p.ha le_sup_left -
    q.x ≫ A.wide.inc q.ha le_sup_right⟩, ?_⟩
  simp only [input, output]
  rw [map_sub,map_sub,plant_inc,plant_inc,pre_sub,map_sub,pre_inc,pre_inc]
  exact ⟨rfl,rfl⟩

variable [Nontrivial V]

private lemma dense_input : DenseRange (input (A:=A) (R:=R) v) := by
  intro x
  refine (A.denseRange_localAt v).induction_on x isClosed_closure fun y =>
    G.induction y (isClosed_closure.preimage (continuous_localAt _))
      fun ha f => subset_closure ⟨⟨_,ha,f⟩, rfl⟩

private lemma extend (hr : r.Modulus v) :
    ∃ g : Point R (A.LA v) → Point R (B.LA v), Continuous g ∧
      ∀ t : Test A R, g (input v t) = output r v t := by
  let : PseudoMetricSpace (Test A R) := PseudoMetricSpace.induced (input v) inferInstance
  have hi : Isometry (input (A:=A) (R:=R) v) := fun _ _ => rfl
  have u : UniformContinuous (output (R:=R) r v) := by
    refine Metric.uniformContinuous_iff.mpr fun ε e => ?_
    have e' : 0 < ε/3 := by positivity
    obtain ⟨l,n⟩ := Point.norm_via (R:=R) (X:=B.LA v) e'
    obtain ⟨k,m⟩ := hr l _ e'
    obtain ⟨δ,d,w⟩ := Metric.continuousAt_iff.mp
      ((Point.continuous_rate (R:=R) (X:=A.LA v) k).tendsto 0) _ e'
    refine ⟨δ,d,fun p q c => ?_⟩
    obtain ⟨z,a,b⟩ := r.sub_pair v p q
    rw [← hi.dist_eq,dist_eq_norm_sub,← a] at c
    have s := w (show dist (input v z) 0 < δ by simpa)
    rw [Point.rate_zero,dist_zero_right,Real.norm_of_nonneg (Point.rate_nonneg ..)] at s
    rw [dist_eq_norm_sub,← b]
    calc
      _ ≤ _ := n _
      _ ≤ Point.rate k (input v z) + ε/3 + ε/3 := add_le_add_left (m ..) _
      _ < _ := by linarith
  have d : IsDenseInducing (input (A:=A) (R:=R) v) :=
    ⟨hi.isUniformInducing.isInducing, dense_input _⟩
  exact ⟨d.extend _, (uniformContinuous_uniformly_extend
    hi.isUniformInducing d.dense u).continuous, d.extend_eq u.continuous⟩

variable {r v} (hr : r.Modulus v)

private def xact := (extend (R:=R) _ _ hr).choose

private lemma xcont : Continuous (xact (R:=R) hr) :=
  (extend _ _ hr).choose_spec.1

private lemma xinput (t : Test A R) : xact hr (input v t) = output r v t :=
  (extend _ _ hr).choose_spec.2 t

private lemma xsub (x y : Point R (A.LA v)) :
    xact hr (x-y) = xact hr x - xact hr y := by
  refine (dense_input v).induction_on₂
    (p:=fun x y => xact hr (x-y) = xact hr x - xact hr y)
    (isClosed_eq ((xcont hr).comp (continuous_fst.sub continuous_snd))
      (((xcont hr).comp continuous_fst).sub ((xcont hr).comp continuous_snd))) ?_ x y
  intro p q
  obtain ⟨z,a,b⟩ := r.sub_pair v p q
  rw [← a,xinput,xinput,xinput,b]

namespace Modulus

/-- Induced action on points of LA. -/
def send (hr : r.Modulus v) : Point R (A.LA v) →+ Point R (B.LA v) :=
  AddMonoidHom.mk' (xact hr) (fun x y =>
    sub_eq_iff_eq_add.mp (by rw [← xsub,add_sub_cancel_right]))

@[fun_prop]
lemma continuous_send : Continuous (send (R:=R) hr) := xcont hr

lemma send_plant (x : R ⟶ A.wide.E a) :
    hr.send (localAt v (plant A ha x)) = localAt v (pre x (r.put ha)) :=
  xinput hr ⟨a,ha,x⟩

lemma pre_send (g : S ⟶ R) (x : Point R (A.LA v)) :
    Point.pre g (hr.send x) = hr.send (Point.pre g x) := by
  refine (dense_input v).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  rintro ⟨a,ha,f⟩
  rw [input,hr.send_plant,← localAt_pre,← localAt_pre,pre_plant,hr.send_plant,pre_comp]

lemma rate_send {k l : ℤ} {ε : ℝ} (h : ∀ {a : Pole V} ha (x : R ⟶ A.wide.E a),
    Point.rate l (localAt v (pre x (r.put ha))) ≤
    Point.rate k (localAt v (plant A ha x)) + ε)
    (x : Point R (A.LA v)) :
    Point.rate l (hr.send x) ≤ Point.rate k x + ε := by
  refine (dense_input v).induction_on x (isClosed_le (by fun_prop) (by fun_prop)) ?_
  rintro ⟨a,ha,f⟩
  rw [input,hr.send_plant]
  exact h _ _

/-- A depth matrix agrees with `send` if its entries do. -/
lemma send_post (m : A.LA v ⟶ B.LA v)
    (h : ∀ i j, Point.post ((B.LA v).πCore j)
      (hr.send (Point.of ((A.LA v).ιCore i))) = Point.of ((J).map (m j i)))
    (x : Point R (A.LA v)) :
    hr.send x = Point.post m x := by
  have base (i) : hr.send (Point.of ((A.LA v).ιCore i)) =
      Point.post m (Point.of ((A.LA v).ιCore i)) :=
    Point.ext fun j => by rw [h,← Point.post_comp, Point.post_of,sandwich]
  refine Point.span (P:=fun x => hr.send x = Point.post m x) x
    (isClosed_eq (continuous_send hr) (Point.continuous_post m)) (by simp)
    (fun x y p q => by rw [map_add,map_add,p,q]) ?_
  intro i g
  rw [← Point.pre_of, ← pre_send,base, Point.pre_post]

lemma sends_expand :
    hr.send (Point.of (A.expand v ha)) = localAt v (r.put ha) := by
  have t := hr.send_plant ha (𝟙 _)
  rw [localAt_plant,(J).map_id,Category.id_comp,pre_id] at t
  exact t

end Modulus
end Rule

end BSD.P4.Atlantic

end OAI.NumberTheory.BirchSwinnertonDyer
