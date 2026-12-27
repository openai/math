module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Operators
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Along.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SharpDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.WiresTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Std
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.UltraComplete
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mul
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth
import Mathlib.Algebra.Colimit.DirectLimit


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

public noncomputable section

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory SharedCat SharedCat.FM
open Filter Topology

attribute [local instance 2000] Preorder.smallCategory

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] [Length.Complete C]
  [MonoidalCategory C] [TensorExact C]

structure Join (W : Wire C) (r : ℝ) where
  T : Along.TubeSeq
  lengths : W.HasLengths r
  sharp : W.square.IsSharp (r^2)
  glued : T.Glued W.square (r^2)

namespace Join

open Sheet

variable {r : ℝ} {W : Wire C} (J : Join W r)
  {f f' g g' : W.Operator} {A B D : Pole × Pole}

/-- The seam quotient. -/
def K (n : ℕ) (D : Pole × Pole) : C := (W.square.vanish D (J.T.edge n)).quot

def π (n) (D) : W.obj D.1 ⊗ W.obj D.2 ⟶ J.K n D :=
  (W.square.vanish D (J.T.edge n)).proj

instance (n) (D) : Epi (J.π n D) :=
  inferInstanceAs (Epi (W.square.vanish D (J.T.edge n)).proj)

lemma kernel_π (n) (D) : kernelSubobject (J.π n D) = W.square.vanish D (J.T.edge n) := by
  exact Subobject.kernel_proj _

lemma isIso_π {n} (h : D.1.width ≤ J.T.z n ∨ D.2.width ≤ J.T.z n) :
    IsIso (J.π n D) := by
  have : Mono (J.π n D) :=
    Subobject.kernel_eq_bot_iff.mp ((J.kernel_π ..).trans (J.glued.small h))
  exact isIso_of_mono_of_epi _

lemma len_K (n) (D) : len (J.K n D) = J.T.klen W.square n D := len_quot _

/-- Costs for a pair of operators. -/
structure License (f g : W.Operator) (A B : Pole × Pole) : Prop where
  cx : Cost f (B.1 - A.1)
  cy : Cost g (B.2 - A.2)

namespace License

omit [Length C] [Length.Complete C] [MonoidalCategory C] [TensorExact C] in
section

lemma one (h : A ≤ B) : License (1 : W.Operator) 1 A B :=
  ⟨Cost.one.mono (sub_nonneg.mpr h.1), Cost.one.mono (sub_nonneg.mpr h.2)⟩

lemma mul (h : License f g B D) (h' : License f' g' A B) :
    License (f*f') (g*g') A D :=
  ⟨by simpa using h.cx.mul h'.cx, by simpa using h.cy.mul h'.cy⟩

lemma sub (h : License f g A B) (p) : License f g (A - p) (B - p) :=
  ⟨by simpa using h.cx, by simpa using h.cy⟩

lemma x (h : License f g A B) : Sends f A.1 B.1 := by simpa using h.cx A.1
lemma y (h : License f g A B) : Sends g A.2 B.2 := by simpa using h.cy A.2

end

private def full (h : License f g A B) : W.square.obj A ⟶ W.square.obj B :=
  h.x.restrict ⊗ₘ h.y.restrict

omit [Length C] [Length.Complete C] in
section

private lemma full_one (h : A ≤ B) :
    (one (W := W) h).full = W.square.incl h := by
  have aux {a b : Pole} (hab : a ≤ b) :
      (Sends.one (S := W) hab).restrict = W.incl hab := by
    apply ap_ext; intro z; apply W.emb_injective; simp
  rw [W.square_incl, ← aux, ← aux]
  rfl

private lemma push_cut (h : License f g A B) {p} (hp : 0 ≤ p) :
    (W.square.cut (sub_le_self A hp)).push h.full ≤ W.square.cut (sub_le_self B hp) := by
  have e : W.square.incl (sub_le_self A hp) ≫ h.full =
      (h.sub p).full ≫ W.square.incl (sub_le_self B hp) := by
    rw [W.square_incl, W.square_incl, full, full,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp only [Sends.incl_restrict, Sends.restrict_incl]
  rw [cut_eq_image, ← Subobject.image_comp, e, Subobject.image_comp, cut_eq_image,
    ← Subobject.push_top (W.square.incl (sub_le_self B hp))]
  exact Subobject.push_mono _ le_top

end

private lemma push_vanish (h : License f g A B) (p) :
    (W.square.vanish A p).push h.full ≤ W.square.vanish B p := by
  rw [PairSheet.le_vanish]
  intro x y q
  refine le_trans (Subobject.push_mono _ (W.square.vanish_le_test A q)) ?_
  rw [PairSheet.test_eq, PairSheet.test_eq, Subobject.push_sup]
  exact sup_le_sup (h.push_cut (p := (x.pole,0)) ⟨x.nonneg, le_rfl⟩)
    (h.push_cut (p := (0,y.pole)) ⟨le_rfl, y.nonneg⟩)

end License

def step (n) (h : License f g A B) : J.K n A ⟶ J.K n B :=
  Subobject.quotMap h.full (h.push_vanish _)

@[reassoc] lemma π_step (n) (h : License f g A B) :
    J.π n A ≫ J.step n h = (h.x.restrict ⊗ₘ h.y.restrict) ≫ J.π n B :=
  Subobject.proj_quotMap h.full _

lemma step_mul (n) (h : License f g B D) (h' : License f' g' A B) :
    J.step n (h.mul h') = J.step n h' ≫ J.step n h := by
  rw [← cancel_epi (J.π n A), π_step, π_step_assoc, π_step, ← Category.assoc,
    tensorHom_comp_tensorHom, ← Sends.restrict_mul, ← Sends.restrict_mul]

abbrev inc (n) (h : A ≤ B) : J.K n A ⟶ J.K n B :=
  J.step n (License.one h)

@[reassoc] lemma π_inc (n) (h : A ≤ B) :
    J.π n A ≫ J.inc n h = (W.incl h.1 ⊗ₘ W.incl h.2) ≫ J.π n B := by
  change _ = W.square.incl h ≫ _
  rw [← License.full_one]
  exact J.π_step ..

instance (n) (h : A ≤ B) : Mono (J.inc n h) := by
  rw [inc,step]
  apply (Subobject.mono_quotMap_iff ..).mpr
  rw [License.full_one]
  exact J.sharp.pullback (J.T.edge_nonneg n) (J.T.edge n).smooth h

@[simp] lemma inc_refl (n) (A) : J.inc n (le_refl A) = 𝟙 _ := by
  rw [← cancel_epi (J.π n A), π_inc]
  simp

private lemma pull_image_inc (n) (h : A ≤ B) :
    (imageSubobject (J.inc n h)).pull (J.π n B) = W.square.cut h ⊔ W.square.vanish B (J.T.edge n) := by
  rw [← Subobject.image_comp_epi (J.π n A), π_inc, Subobject.image_comp,
    Subobject.pull_push, kernel_π, sup_comm]
  rfl

lemma dirDist_image_inc (n) (ha : A ≤ D) (hb : B ≤ D) :
    dirDist (imageSubobject (J.inc n ha)) (imageSubobject (J.inc n hb)) =
      J.T.gap W.square n ha hb := by
  rw [← dirDist_pull_of_epi (J.π n D), pull_image_inc, pull_image_inc]
  rfl

/-! ## Images of tensor bands -/

@[expose] def band (n) (D) (U : Subobject (W.obj D.1)) (V : Subobject (W.obj D.2)) :
    Subobject (J.K n D) :=
  (U.tensor V).push (J.π n D)

variable {U U' : Subobject (W.obj A.1)} {V V' : Subobject (W.obj A.2)}

lemma band_mono (n) (hU : U ≤ U') (hV : V ≤ V') :
    J.band n A U V ≤ J.band n A U' V' :=
  Subobject.push_mono _ (Subobject.tensor_mono hU hV)

lemma push_step (n) (h : License f g A B) (U V) :
    (J.band n A U V).push (J.step n h) =
      J.band n B (U.push h.x.restrict) (V.push h.y.restrict) := by
  rw [band, band, ← Subobject.push_comp, π_step, Subobject.push_comp, Subobject.push_tensor]

lemma band_kernel (n) (h : License f g A B)
    (hv : U ≤ kernelSubobject h.x.restrict ∨ V ≤ kernelSubobject h.y.restrict) :
    J.band n A U V ≤ kernelSubobject (J.step n h) := by
  rw [← Subobject.push_eq_bot_iff, push_step, band]
  rcases hv with hx|hy
  · rw [Subobject.push_eq_bot_iff.mpr hx, Subobject.bot_tensor, Subobject.push_bot]
  · rw [Subobject.push_eq_bot_iff.mpr hy, Subobject.tensor_bot, Subobject.push_bot]

lemma band_image_inc (n) (h : B ≤ A) (hu : U ≤ W.cut h.1) (hv : V ≤ W.cut h.2) :
    J.band n A U V ≤ imageSubobject (J.inc n h) := by
  rw [band, Subobject.push_le_iff_le_pull, pull_image_inc, W.square_cut]
  exact le_sup_of_le_left (Subobject.tensor_mono hu hv)

section Thin
variable [Length.Multiplicative C] {n : ℕ} {p : Pole}

lemma size_band (hp : p ≤ A.1) (hz : p.width ≤ J.T.z n) (hu : U ≤ W.cut hp) (V) :
    size (J.band n A U V) = size U * size V := by
  have ha : (p,A.2) ≤ A := ⟨hp,le_rfl⟩
  have hz' : W.square.cut ha ⊓ W.square.vanish A (J.T.edge n) = ⊥ := by
    rw [cut_eq_image, ← Subobject.push_pull,
      J.sharp.pullback (J.T.edge_nonneg n) (J.T.edge n).smooth, J.glued.small (.inl hz),
      Subobject.push_bot]
  have hc : U.tensor V ≤ W.square.cut ha := by
    rw [W.square_cut]
    exact Subobject.tensor_mono hu (by rw [W.cut_refl]; exact le_top)
  have hc' : U.tensor V ⊓ W.square.vanish A (J.T.edge n) = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_right _ hc).trans hz'.le)
  rw [band, size_push_eq_dirDist, kernel_π, dirDist, hc', size_bot, sub_zero, size_tensor]

lemma inf_band_kernel {q} (hp : p ≤ A.1) (hz : p.width ≤ J.T.z n) (hu : U ≤ W.cut hp) (V)
    (h : License 1 g A (A.1,q)) :
    J.band n A U V ⊓ kernelSubobject (J.step n h) =
      J.band n A U (V ⊓ kernelSubobject h.y.restrict) := by
  symm
  apply eq_of_le_of_size_eq
  · exact le_inf (J.band_mono n le_rfl inf_le_left) (J.band_kernel n h (.inr inf_le_right))
  have he : h.x.restrict = 𝟙 _ := by
    apply ap_ext; intro z; apply W.emb_injective; simp
  refine add_right_cancel (b := size ((J.band n A U V).push (J.step n h))) ?_
  rw [size_inf_add_size_push, push_step, he, Subobject.push_id,
    J.size_band hp hz hu, J.size_band (A := (A.1,q)) hp hz hu, J.size_band hp hz hu,
    ← mul_add, size_inf_add_size_push]

end Thin

lemma desc {n} {X : C} (b : W.obj A.1 ⊗ W.obj A.2 ⟶ X)
    (h : kernelSubobject (J.π n A) ≤ kernelSubobject b) :
    ∃ c : J.K n A ⟶ X, J.π n A ≫ c = b := by
  rw [kernel_π, Subobject.le_kernel_iff] at h
  exact ⟨cokernel.desc _ _ h, cokernel.π_desc _ _ h⟩

/-- Paired read kills the kernel. -/
lemma ker_pair {n} {x y : Tick} (hq : (J.T.edge n).Qual x y)
    {X Y : C} (a : W.obj A.1 ⟶ X) (b : W.obj A.2 ⟶ Y)
    (ha : W.cut (sub_le_self _ x.nonneg) ≤ kernelSubobject a)
    (hb : W.cut (sub_le_self _ y.nonneg) ≤ kernelSubobject b) :
    kernelSubobject (J.π n A) ≤ kernelSubobject (a ⊗ₘ b) := by
  rw [kernel_π]
  refine (W.square.vanish_le_test A hq).trans ?_
  rw [PairSheet.test_eq, W.square_cut, W.square_cut]
  apply sup_le
  · rw [← Subobject.push_eq_bot_iff, Subobject.push_tensor, Subobject.push_eq_bot_iff.mpr ha,
      Subobject.bot_tensor]
  · rw [← Subobject.push_eq_bot_iff, Subobject.push_tensor, Subobject.push_eq_bot_iff.mpr hb,
      Subobject.tensor_bot]

end Join
end BSD.P2

end

/-!
# The stages of the arithmetic join

We take the weighted rank ultralimit of seam quotients with parameters in
a bounded range of boxes (bounded above by some fixed pair with standard
padding). By the quantitative estimates these have bounded weighted
length, and padded boxes at nonnegative widths compare in the limit
according to total poles. Work inside their directed union.
-/

public noncomputable section

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory SharedCat SharedCat.FM
open Filter Topology

attribute [local instance 2000] Preorder.smallCategory

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] [Length.Complete C]
  [MonoidalCategory C] [TensorExact C]

namespace Join

variable {r : ℝ} {W : Wire C} (J : Join W r)


/-! ## The limit -/

abbrev filter : Ultrafilter ℕ := Ultrafilter.of atTop

lemma filter_le : (filter : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

@[expose] def weight (n : ℕ) : ℝ := (J.T.z n)⁻¹

lemma weight_pos (n) : 0 < J.weight n := inv_pos.mpr (J.T.z_pos n)

abbrev U : Ultra (fun _ : ℕ => C) := Ultra.scaled _ filter J.weight

lemma scaled : J.U.ScaledBy J.weight :=
  Ultra.scaled_scaledBy (.of_forall fun n => (J.weight_pos n).le)

example : Length.Complete J.U.UL := inferInstance


/-! ## Indexing -/

@[expose] section

structure Box where
  atN : ℕ → Pole × Pole
  cap : ∃ p q, ∀ n, atN n ≤ J.T.pad n p q

instance : Preorder J.Box := .lift Box.atN

def pad (p q : Pole) : J.Box :=
  ⟨fun n => J.T.pad n p q, p,q,fun _ => le_rfl⟩

abbrev zH (n) := J.T.z n • Pole.H

lemma zH_nonneg (n) : 0 ≤ J.zH n := smul_nonneg (J.T.z_pos n).le Pole.H_nonneg

lemma width_zH (n) : (J.zH n).width = J.T.z n := by simp [zH]

def spot (p q : Pole) : J.Box :=
  ⟨fun _ => (p,q),p,q,fun _ => ⟨le_add_of_nonneg_right (J.zH_nonneg _),
    le_add_of_nonneg_right (J.zH_nonneg _)⟩⟩

instance : Nonempty J.Box := ⟨J.pad 0 0⟩

end

variable {p p' q q' : Pole}

lemma pad_mono (hp : p ≤ p') (hq : q ≤ q') :
    J.pad p q ≤ J.pad p' q' :=
  fun _ => ⟨add_le_add_left hp _, add_le_add_left hq _⟩

lemma capped (b : J.Box) : ∃ p q, 0 ≤ p.width ∧ 0 ≤ q.width ∧ b ≤ J.pad p q := by
  obtain ⟨p,q,h⟩ := b.cap
  refine ⟨p ⊔ 0,q ⊔ 0,Pole.width_nonneg le_sup_right,
    Pole.width_nonneg le_sup_right,le_trans (b := J.pad p q) h ?_⟩
  exact J.pad_mono le_sup_left le_sup_left

instance : IsDirectedOrder J.Box where
  directed a b := by
    obtain ⟨p,q,_,_,h⟩ := J.capped a
    obtain ⟨p',q',_,_,h'⟩ := J.capped b
    exact ⟨J.pad (p ⊔ p') (q ⊔ q'), h.trans (J.pad_mono le_sup_left le_sup_left),
      h'.trans (J.pad_mono le_sup_right le_sup_right)⟩

private lemma tendsto_pad (hp : 0 ≤ p.width) (hq : 0 ≤ q.width) :
    Tendsto (fun n => J.weight n * len (J.K n ((J.pad p q).atN n))) filter
      (𝓝 (r^2 * (p+q).width)) := by
  simp only [weight, ← div_eq_inv_mul, len_K]
  exact (J.glued.length hp hq).mono_left filter_le

lemma bounded (b : J.Box) : J.U.Bounded (fun n => J.K n (b.atN n)) := by
  obtain ⟨p,q,hp,hq,h⟩ := J.capped b
  have hb : J.U.Bounded (fun n => J.K n ((J.pad p q).atN n)) :=
    Ultra.scaled_bounded_of_tendsto (J.tendsto_pad hp hq)
  exact hb.of_mono (fun n => J.inc n (h n))

/-! ## The stages and action -/

@[expose] def stage (b : J.Box) : J.U.UL where
  rep n := J.K n (b.atN n)
  bounded := J.bounded b

lemma len_pad (hp : 0 ≤ p.width) (hq : 0 ≤ q.width) :
    len (J.stage (J.pad p q)) = r^2 * (p+q).width :=
  tendsto_nhds_unique (J.scaled.tendsto_len _) (J.tendsto_pad hp hq)

variable {a b d : J.Box} {f f' g g' : W.Operator}

@[expose] def Move (f g : W.Operator) (a b : J.Box) : Prop :=
  ∀ n, License f g (a.atN n) (b.atN n)

lemma Move.one {J : Join W r} {a b : J.Box} (h : a ≤ b) :
    J.Move 1 1 a b := fun n => .one (h n)

variable {J} in
lemma Move.mul (h : J.Move f g b d) (h' : J.Move f' g' a b) :
    J.Move (f*f') (g*g') a d := fun n => (h n).mul (h' n)

@[expose] def act (h : J.Move f g a b) : J.stage a ⟶ J.stage b :=
  J.U.arrow (J.stage a) (J.stage b) (fun n => J.step n (h n))

abbrev up (h : a ≤ b) : J.stage a ⟶ J.stage b :=
  J.act (.one h)

lemma up_eq (h : a ≤ b) :
    J.up h = J.U.arrow (J.stage a) (J.stage b) (fun n => J.inc n (h n)) := rfl

instance (h : a ≤ b) : Mono (J.up h) :=
  J.U.mono_arrow _ _ (.of_forall fun n => inferInstanceAs (Mono (J.inc n (h n))))

@[simp] lemma up_refl (a : J.Box) : J.up (le_refl a) = 𝟙 _ := by
  rw [up_eq, ← J.U.arrow_id]
  exact J.U.arrow_congr _ _ (.of_forall fun n => J.inc_refl n _)

lemma act_mul (h : J.Move f g b d) (h' : J.Move f' g' a b) :
    J.act h' ≫ J.act h = J.act (h.mul h') := by
  rw [act, act, act, J.U.arrow_comp_arrow]
  exact J.U.arrow_congr _ _ (.of_forall fun n => (J.step_mul n (h n) (h' n)).symm)

lemma act_congr (h : J.Move f g a b) (h' : J.Move f' g' a b) (hf : f = f') (hg : g = g') :
    J.act h = J.act h' := by subst f'; subst g'; rfl

lemma up_trans (h : a ≤ b) (h' : b ≤ d) :
    J.up h ≫ J.up h' = J.up (h.trans h') :=
  (J.act_mul ..).trans (J.act_congr _ _ (mul_one _) (mul_one _))

lemma act_square {c : J.Box} (h : J.Move f g a b) (h' : J.Move f g c d)
    (h₁ : a ≤ c) (h₂ : b ≤ d) :
    J.act h ≫ J.up h₂ = J.up h₁ ≫ J.act h' := by
  unfold up
  rewrite [act_mul, act_mul]
  exact J.act_congr _ _ (by simp) (by simp)

variable {J} in
lemma Move.mono (h : J.Move f g a b) (h' : b ≤ d) : J.Move f g a d := by
  simpa using (Move.one h').mul h

lemma exists_move (a : J.Box) (hf : Sheet.Cost f p) (hg : Sheet.Cost g q) :
    ∃ b, J.Move f g a b := by
  obtain ⟨s,t,ha⟩ := a.cap
  refine ⟨J.pad (p+s) (q+t), fun n => ⟨hf.mono ?_, hg.mono ?_⟩⟩
  · rw [le_sub_iff_add_le]
    change _ ≤ p + s + _
    rw [add_assoc]
    exact add_le_add_right (ha n).1 _
  · rw [le_sub_iff_add_le]
    change _ ≤ q + t + _
    rw [add_assoc]
    exact add_le_add_right (ha n).2 _

private lemma compare_up (hp : 0 ≤ p.width) (hq : 0 ≤ q.width)
    (hp' : 0 ≤ p'.width) (hq' : 0 ≤ q'.width)
    (hle : p+q ≤ p'+q') (h : J.pad p q ≤ d) (h' : J.pad p' q' ≤ d) :
    imageSubobject (J.up h) ≤ imageSubobject (J.up h') := by
  rw [up_eq, up_eq, ← J.U.cut_image, ← J.U.cut_image, ← dirDist_eq_zero]
  refine tendsto_nhds_unique (J.scaled.tendsto_dirDist ..) ?_
  refine ((J.glued.compare hp hq hp' hq' hle h h').mono_left filter_le).congr'
    (.of_forall fun n => ?_)
  rw [div_eq_inv_mul]
  exact congrArg (J.weight n * ·) (J.dirDist_image_inc n (h n) (h' n)).symm

/-! ## Union of stages -/

private def upEl (a b : J.Box) (h : a ≤ b) :
    El (J.stage a) →ₗ[R J.U.UL] El (J.stage b) := ap (J.up h)

private instance : DirectedSystem (fun a => El (J.stage a)) (fun a b h => J.upEl a b h) where
  map_self a x := by simp [upEl]
  map_map a b c h h' x := by rw [upEl, upEl, upEl, ← ap_comp, up_trans]

def ambient : ModuleCat.{max v u} (R J.U.UL) :=
  ModuleCat.of _ (DirectLimit (fun a => El (J.stage a)) J.upEl)

def inject (a) : El (J.stage a) →ₗ[R J.U.UL] J.ambient :=
  DirectLimit.Module.of _ _ _ J.upEl a

lemma injective (a) : Function.Injective (J.inject a) := by
  intro x y e
  obtain ⟨b,h,_,e⟩ := Quotient.exact e
  exact injective_ap (J.up h) e

lemma inject_up (h : a ≤ b) (x) :
    J.inject b (ap (J.up h) x) = J.inject a x :=
  DirectLimit.Module.of_f (f := J.upEl) (hij := h)

lemma covers (x : J.ambient) : ∃ a, x ∈ LinearMap.range (J.inject a) :=
  DirectLimit.induction _ (fun a y => ⟨a,y,rfl⟩) x

abbrev range (a : J.Box) := LinearMap.range (J.inject a)

lemma range_mono (h : a ≤ b) : J.range a ≤ J.range b := by
  rintro _ ⟨x,rfl⟩
  exact ⟨_,J.inject_up h x⟩

lemma range_eq (h : a ≤ b) (hlen : len (J.stage a) = len (J.stage b)) :
    J.range a = J.range b := by
  refine le_antisymm (J.range_mono h) ?_
  rintro _ ⟨x,rfl⟩
  have := isIso_of_mono_of_len_le (J.up h) hlen.ge
  obtain ⟨y,rfl⟩ := surjective_ap (J.up h) x
  exact ⟨_,(J.inject_up h y).symm⟩

lemma compare (hp : 0 ≤ p.width) (hq : 0 ≤ q.width)
    (hp' : 0 ≤ p'.width) (hq' : 0 ≤ q'.width)
    (hle : p+q ≤ p'+q') :
    J.range (J.pad p q) ≤ J.range (J.pad p' q') := by
  obtain ⟨d,h,h'⟩ := exists_ge_ge (J.pad p q) (J.pad p' q')
  rintro _ ⟨x,rfl⟩
  have hm : ap (J.up h) x ∈ imageSubobject (J.up h') := by
    apply FM.mem_of_le (J.compare_up hp hq hp' hq' hle h h')
    exact (mem_imageSubobject ..).mpr ⟨x,rfl⟩
  obtain ⟨y,he⟩ := (mem_imageSubobject ..).mp hm
  exact ⟨y, by rw [← J.inject_up h, ← he, J.inject_up]⟩

lemma action_unique {c : J.Box} (h : J.Move f g a b) (h' : J.Move f g c d)
    (ht : ∀ s, ∃ t, J.Move f g s t)
    (x y) (he : J.inject a x = J.inject c y) :
    J.inject b (ap (J.act h) x) = J.inject d (ap (J.act h') y) := by
  obtain ⟨s,ha,hc⟩ := exists_ge_ge a c
  obtain ⟨t₁,h₁⟩ := ht s
  obtain ⟨u,hb,hd⟩ := exists_ge_ge b d
  obtain ⟨t,h₂,hu⟩ := exists_ge_ge t₁ u
  have ht := h₁.mono h₂
  have he' : ap (J.up ha) x = ap (J.up hc) y := J.injective s (by rw [inject_up, inject_up, he])
  rw [← J.inject_up (hb.trans hu), ← J.inject_up (hd.trans hu), ← ap_comp, ← ap_comp,
    J.act_square h ht ha, J.act_square h' ht hc, ap_comp, ap_comp, he']

end Join
end BSD.P2

end
end OAI.NumberTheory.BirchSwinnertonDyer
