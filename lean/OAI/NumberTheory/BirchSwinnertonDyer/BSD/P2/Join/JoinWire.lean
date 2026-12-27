module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DiagonalStage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sheet.Spectate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Into
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory SharedCat SharedCat.FM
open Filter Topology

attribute [local instance 2000] Preorder.smallCategory

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] [Length.Complete C]
  [MonoidalCategory C] [TensorExact C]

namespace Join

variable {r : ℝ} {W : Wire C} (J : Join W r)
variable [Length.Multiplicative C]

open Sheet

inductive Side | x | y

namespace Side

@[expose] def fst {M : Type*} [One M] (s : Side) (f : M) : M :=
  match s with
  | x => f
  | y => 1

@[expose] def snd {M : Type*} [One M] (s : Side) (f : M) : M :=
  match s with
  | x => 1
  | y => f

end Side

private def F₀ (s : Side) (n : ℕ) : C ⥤ C :=
  match s with
  | .x => tensorRight (W.obj (J.zH n))
  | .y => tensorLeft (W.obj (J.zH n))

variable (s : Side)

private instance (n) : PreservesFiniteLimits (J.F₀ s n) := by
  cases s <;> simp only [F₀] <;> infer_instance

private instance (n) : PreservesFiniteColimits (J.F₀ s n) := by
  cases s <;> simp only [F₀] <;> infer_instance

private lemma scale₀ (X : C) :
    Tendsto (fun n => J.weight n * len ((J.F₀ s n).obj X)) filter (𝓝 (r * len X)) := by
  refine tendsto_const_nhds.congr' (.of_forall fun n => ?_)
  have hz : len (W.obj (J.zH n)) = r * J.T.z n := by
    rw [J.lengths, J.width_zH, posPart_eq_self.mpr (J.T.z_pos n).le]
  cases s
  · change _ = J.weight n * len (X ⊗ W.obj (J.zH n))
    rw [Length.Multiplicative.len_tensor,hz,weight]
    field_simp [(J.T.z_pos n).ne']
  · change _ = J.weight n * len (W.obj (J.zH n) ⊗ X)
    rw [Length.Multiplicative.len_tensor,hz,weight]
    field_simp [(J.T.z_pos n).ne']

private abbrev F : C ⥤ J.U.UL :=
  J.U.into (J.F₀ s) (fun X => Ultra.scaled_bounded_of_tendsto (J.scale₀ s X))

private lemma scale (X) : len ((J.F s).obj X) = r * len X :=
  tendsto_nhds_unique (J.scaled.tendsto_len _) (J.scale₀ s X)

/-- Joined wire, defined using x. -/
def wire : Wire J.U.UL :=
  W.mapLeftExact (J.F .x)

variable {p q : Pole}

private def arm (p : Pole) : J.Box :=
  match s with
  | .x => ⟨fun n => (p,J.zH n),p,0,fun n =>
      ⟨le_add_of_nonneg_right (J.zH_nonneg n), (zero_add _).ge⟩⟩
  | .y => ⟨fun n => (J.zH n,p),0,p,fun n =>
      ⟨(zero_add _).ge, le_add_of_nonneg_right (J.zH_nonneg n)⟩⟩

private def arm₀ (p : Pole) (n : ℕ) :
    (J.F₀ s n).obj (W.obj p) ⟶ J.K n ((J.arm s p).atN n) :=
  match s with
  | .x => J.π n (p,J.zH n)
  | .y => J.π n (J.zH n,p)

private def deliver (p : Pole) :
    (J.F s).obj (W.obj p) ⟶ J.stage (J.arm s p) :=
  J.U.arrow _ _ (J.arm₀ s p)

private instance (p) : IsIso (J.deliver s p) := by
  apply J.U.isIso_arrow
  refine .of_forall fun n => ?_
  cases s
  · exact J.isIso_π (D := (p,_)) (.inr (J.width_zH n).le)
  · exact J.isIso_π (D := (_,p)) (.inl (J.width_zH n).le)

variable {f : W.Operator}

omit [Length.Multiplicative C] in
private lemma armMove (hf : Cost f (q-p)) :
    J.Move (s.fst f) (s.snd f) (J.arm s p) (J.arm s q) := by
  intro n
  cases s
  · exact ⟨hf,Cost.one.mono (sub_nonneg.mpr le_rfl)⟩
  · exact ⟨Cost.one.mono (sub_nonneg.mpr le_rfl),hf⟩


omit [Length C] [Length.Complete C] [MonoidalCategory C] [TensorExact C]
  [Length.Multiplicative C] in
private lemma one_arrow (h : p ≤ q) :
    (Sends.one (S := W) h).restrict = W.incl h := by
  apply ap_ext; intro z; apply W.emb_injective; simp

private lemma deliver_act (hf : Cost f (q-p)) (h : Sends f p q) :
    (J.F s).map h.restrict ≫ J.deliver s q =
      J.deliver s p ≫ J.act (J.armMove s hf) := by
  unfold F
  rw [Ultra.into_map, deliver, deliver, act, Ultra.arrow_comp_arrow,
    Ultra.arrow_comp_arrow]
  apply J.U.arrow_congr
  refine .of_forall fun n => ?_
  cases s
  · change (h.restrict ▷ W.obj (J.zH n)) ≫ _ =
      J.π n (p,J.zH n) ≫ J.step n (J.armMove .x hf n)
    rw [π_step, ← tensorHom_id, ← W.incl_refl, ← one_arrow]
    rfl
  · change (W.obj (J.zH n) ◁ h.restrict) ≫ _ =
      J.π n (J.zH n,p) ≫ J.step n (J.armMove .y hf n)
    rw [π_step, ← id_tensorHom, ← W.incl_refl, ← one_arrow]
    rfl

private def enter (p : Pole) :
    El ((J.F s).obj (W.obj p)) →ₗ[R J.U.UL] J.ambient :=
  J.inject _ ∘ₗ ap (J.deliver s p)

private lemma enter_injective (p) : Function.Injective (J.enter s p) :=
  (J.injective _).comp (injective_ap (J.deliver s p))

private lemma enter_incl (h : p ≤ q) (x) :
    J.enter s q (ap ((J.F s).map (W.incl h)) x) = J.enter s p x := by
  have hs : J.arm s p ≤ J.arm s q := by
    intro n
    cases s
    · exact ⟨h,le_rfl⟩
    · exact ⟨le_rfl,h⟩
  simp only [enter, LinearMap.comp_apply]
  rw [← ap_comp, ← one_arrow, J.deliver_act s (Cost.one.mono (sub_nonneg.mpr h)),
    ap_comp]
  cases s <;> exact J.inject_up hs _

private lemma enter_range_arm (p) :
    LinearMap.range (J.enter s p) = J.range (J.arm s p) := by
  rw [enter, LinearMap.range_comp, LinearMap.range_eq_top.mpr (surjective_ap _), Submodule.map_top]

private lemma len_arm (hp : 0 ≤ p.width) :
    len (J.stage (J.arm s p)) = r^2 * p.width := by
  rw [← len_of_isIso (J.deliver s p), J.scale, J.lengths, posPart_eq_self.mpr hp,
    sq, mul_assoc]

private lemma enter_range (hp : 0 ≤ p.width) :
    LinearMap.range (J.enter s p) = J.range (J.pad p 0) := by
  have hz : 0 ≤ Pole.width 0 := by simp
  rw [J.enter_range_arm]
  cases s
  · apply J.range_eq
    · intro n
      exact ⟨le_add_of_nonneg_right (J.zH_nonneg n), (zero_add _).ge⟩
    · rw [J.len_arm _ hp, J.len_pad hp hz, add_zero]
  · have e : J.range (J.pad p 0) = J.range (J.pad 0 p) :=
      le_antisymm (J.compare hp hz hz hp (by simp)) (J.compare hz hp hp hz (by simp))
    rw [e]
    apply J.range_eq
    · intro n
      exact ⟨(zero_add _).ge, le_add_of_nonneg_right (J.zH_nonneg n)⟩
    · rw [J.len_arm _ hp, J.len_pad hz hp, zero_add]

private lemma same_range (p) :
    LinearMap.range (J.enter s p) = LinearMap.range (J.enter .x p) := by
  rcases le_total 0 p.width with hp|hp
  · rw [J.enter_range _ hp,J.enter_range _ hp]
  · have h s' : LinearMap.range (J.enter s' p) = ⊥ := by
      have hz : IsZero ((J.F s').obj (W.obj p)) := by
        rw [← len_eq_zero,J.scale,J.lengths,posPart_eq_zero.mpr hp,mul_zero,mul_zero]
      apply le_bot_iff.mp
      rintro _ ⟨x,rfl⟩
      rw [(FM.isZero_iff _).mp hz x, map_zero]
      exact Submodule.zero_mem _
    rw [h,h]

private def sideIso (p) :
    (J.F s).obj (W.obj p) ≅ (J.F .x).obj (W.obj p) :=
  isoOfEl <| LinearEquiv.ofInjective _ (J.enter_injective s p) ≪≫ₗ
    LinearEquiv.ofEq _ _ (J.same_range s p) ≪≫ₗ
    (LinearEquiv.ofInjective _ (J.enter_injective .x p)).symm

private lemma enter_side (p) (x) :
    J.enter .x p (ap (J.sideIso s p).hom x) = J.enter s p x := by
  rw [sideIso,ap_isoOfEl_hom,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    LinearEquiv.ofInjective_symm_apply]
  rfl

/-- The spectator identification on either side. -/
def image : W.Image J.wire r where
  F := J.F s
  scale := J.scale s
  app := J.sideIso s
  naturality h := by
    change (J.F s).map (W.incl h) ≫ (J.sideIso s _).hom =
      (J.sideIso s _).hom ≫ (J.F .x).map (W.incl h)
    apply ap_ext; intro x
    apply J.enter_injective .x
    rw [ap_comp, enter_side, enter_incl, ap_comp, enter_incl, enter_side]

lemma lengths_wire : J.wire.HasLengths (r^2) := by
  rw [sq]; exact (J.image .x).lengths J.lengths

private def lift : J.wire.Union →ₗ[R J.U.UL] J.ambient :=
  J.wire.lift (J.enter .x) (fun _ _ => J.enter_incl .x)

private lemma lift_emb (p) (x) :
    J.lift (J.wire.emb p x) = J.enter .x p x :=
  J.wire.lift_emb ..

private lemma sum_range (hp : 0 ≤ p.width) (hq : 0 ≤ q.width) :
    J.range (J.pad p q) ≤ LinearMap.range (J.enter .x (p+q)) := by
  have h : 0 ≤ (p+q).width := by rw [Pole.width_add]; exact add_nonneg hp hq
  rw [J.enter_range _ h]
  exact J.compare hp hq h (by simp) (by simp)

private lemma lift_bijective : Function.Bijective J.lift := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v
    obtain ⟨p,x,rfl⟩ := J.wire.exists_emb v
    rw [lift_emb]
    intro e
    have : x = 0 := J.enter_injective .x p (e.trans (map_zero _).symm)
    rw [this,map_zero]
  · intro w
    obtain ⟨b,h⟩ := J.covers w
    obtain ⟨p,q,hp,hq,hb⟩ := J.capped b
    obtain ⟨x,rfl⟩ := J.sum_range hp hq (J.range_mono hb h)
    exact ⟨_,J.lift_emb _ x⟩

/-- Embedding of each stage into the joined wire union. -/
def restrict (a) : El (J.stage a) →ₗ[R J.U.UL] J.wire.Union :=
  (LinearEquiv.ofBijective _ J.lift_bijective).symm.toLinearMap ∘ₗ J.inject a

variable {a b d : J.Box}

private lemma lift_restrict (a) (x) :
    J.lift (J.restrict a x) = J.inject a x :=
  (LinearEquiv.ofBijective _ J.lift_bijective).apply_symm_apply _

lemma restrict_injective (a) : Function.Injective (J.restrict a) := by
  intro x y e
  apply J.injective
  rw [← lift_restrict, e, lift_restrict]

lemma restrict_up (h : a ≤ b) (x) :
    J.restrict b (ap (J.up h) x) = J.restrict a x := by
  apply J.lift_bijective.injective
  rw [lift_restrict,lift_restrict,inject_up]

lemma exists_restrict (w : J.wire.Union) : ∃ a x, J.restrict a x = w := by
  obtain ⟨a,x,h⟩ := J.covers (J.lift w)
  exact ⟨a,x,J.lift_bijective.injective ((J.lift_restrict ..).trans h)⟩

lemma restrict_mem (hp : 0 ≤ p.width) (hq : 0 ≤ q.width) (h : a ≤ J.pad p q) (x) :
    J.restrict a x ∈ J.wire.span (p+q) := by
  obtain ⟨y,he⟩ := J.sum_range hp hq (J.range_mono h ⟨x,rfl⟩)
  refine (J.wire.mem_span ..).mpr ⟨y,J.lift_bijective.injective ?_⟩
  rw [lift_restrict,lift_emb]
  exact he

/-! ## Joined operators -/

structure Linked (f g : W.Operator) (op : J.wire.Operator) : Prop where
  moves : ∀ a, ∃ b, J.Move f g a b
  comm {a b : J.Box} (h : J.Move f g a b) (x) :
    J.restrict b (ap (J.act h) x) = op (J.restrict a x)

variable {f' g g' : W.Operator} {op op' : J.wire.Operator}

private lemma linked_of (hm : ∀ a, ∃ b, J.Move f g a b)
    (he : ∀ w, ∃ a b, ∃ h : J.Move f g a b, ∃ x, J.restrict a x = w ∧
      J.restrict b (ap (J.act h) x) = op w) :
    J.Linked f g op where
  moves := hm
  comm h x := by
    obtain ⟨_,_,h',y,h₁,h₂⟩ := he (J.restrict _ x)
    rw [← h₂]
    apply J.lift_bijective.injective
    rw [lift_restrict,lift_restrict]
    apply J.action_unique h h' hm
    rw [← lift_restrict, ← lift_restrict, h₁]

lemma linked_one : J.Linked 1 1 1 := by
  apply J.linked_of (fun a => ⟨a,.one le_rfl⟩)
  intro w
  obtain ⟨a,x,rfl⟩ := J.exists_restrict w
  exact ⟨a,a,.one le_rfl,x,rfl,J.restrict_up le_rfl x⟩

variable {J} in
lemma Linked.mul (h : J.Linked f g op) (h' : J.Linked f' g' op') :
    J.Linked (f*f') (g*g') (op*op') := by
  apply J.linked_of
  · intro a
    obtain ⟨b,hb⟩ := h'.moves a
    obtain ⟨d,hd⟩ := h.moves b
    exact ⟨d,hd.mul hb⟩
  · intro w
    obtain ⟨a,x,rfl⟩ := J.exists_restrict w
    obtain ⟨b,hb⟩ := h'.moves a
    obtain ⟨d,hd⟩ := h.moves b
    refine ⟨a,d,hd.mul hb,x,rfl,?_⟩
    rw [← J.act_mul hd hb,ap_comp,h.comm,h'.comm]
    rfl

variable {J} in
lemma Linked.unique (h : J.Linked f g op) (h' : J.Linked f g op') : op = op' := by
  apply LinearMap.ext; intro w
  obtain ⟨a,x,rfl⟩ := J.exists_restrict w
  obtain ⟨b,hb⟩ := h.moves a
  rw [← h.comm hb, h'.comm]

variable {J} in
lemma Linked.commute (h : J.Linked f g op) (h' : J.Linked f' g' op')
    (hf : Commute f f') (hg : Commute g g') : Commute op op' := by
  apply (h.mul h').unique
  rw [hf.eq,hg.eq]
  exact h'.mul h

private lemma restrict_deliver (p) (x) :
    J.restrict _ (ap (J.deliver s p) x) =
      J.wire.emb p (ap ((J.image s).app p).hom x) := by
  apply J.lift_bijective.injective
  rw [lift_restrict,lift_emb]
  exact (J.enter_side ..).symm

lemma linked_side {c} (hf : Cost f c) (ho : Cost op c)
    (he : ∀ p, (J.image s).map (hf p).restrict = (ho p).restrict) :
    J.Linked (s.fst f) (s.snd f) op := by
  apply J.linked_of
  · intro a
    cases s
    · exact J.exists_move a hf Cost.one
    · exact J.exists_move a Cost.one hf
  · intro w
    obtain ⟨p,y,rfl⟩ := J.wire.exists_emb w
    obtain ⟨x,rfl⟩ := surjective_ap ((J.image s).app p).hom y
    have hm : Cost f (p+c-p) := by simpa using hf
    refine ⟨_,_,J.armMove s hm,_,J.restrict_deliver s p x,?_⟩
    have hh : (J.image s).F.map (hf p).restrict ≫ ((J.image s).app (p+c)).hom =
        ((J.image s).app p).hom ≫ (ho p).restrict := by
      rw [← he]
      exact ((J.image s).app_map _).symm
    rw [← ap_comp, ← J.deliver_act s hm (hf p), ap_comp, restrict_deliver]
    change (J.wire.emb _) (ap _ (ap ((J.image s).F.map _) x)) = _
    rw [← ap_comp, hh, ap_comp, emb_ap_restrict]

end Join
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
