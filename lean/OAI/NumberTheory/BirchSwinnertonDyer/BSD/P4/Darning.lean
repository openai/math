module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.Meromorphic
import OAI.NumberTheory.BirchSwinnertonDyer.Presentation

/-!
# Weaving by density

An IP arrow from one completed local Laurent band to another is determined by
its restriction to global sections. Indeed through a finite level we see
only a finite prefix (once the start is fixed); every interval is spanned
by global sections. We use this to verify naturality of
pointwise identifications of completed bands. This requires another place
for high sections; available by guardedness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat P3.Stars
open Wide

variable {C : Type*} [Category* C] [Abelian C]

namespace Wide.Band

variable (X Y : Band C)


lemma continuous (k j : ℝ) (f : X.tail k ⟶ Y.head j) :
    ∃ l : ℝ, k ≤ l ∧ ∃ g, f = X.tailπ k l ≫ g := by
  obtain ⟨i, u, hu⟩ := Ind.stage (A := X.tailPro k) (Y.isColimitHead j) f
  obtain ⟨v,rfl⟩ := Ind.yoneda.map_surjective (Y := Pro.const.obj (Y.B i.unop j)) u
  obtain ⟨l, w, rfl⟩ := Pro.stage (limit.isLimit (X.tailDiagram k ⋙ Pro.const)) v
  refine ⟨_,le_max_left k l.unop,
    IP.const.map (X.tr le_rfl (le_max_right k l.unop)) ≫ Ind.yoneda.map w ≫ Y.headι i.unop j, ?_⟩
  rw [X.tailπ_tr_assoc]
  unfold tailπ
  erw [Ind.yoneda.map_comp_assoc] at hu
  exact hu.symm

end Wide.Band


namespace Rect.Valid

variable {p : Cfg} {X : Raw p C} (x : Valid X) (s : p.Plays) (v : p.V)

/-- Density in one Laurent component. -/
lemma lv_ext (Y : Band C)
    (f g : (x.lv v).obj s ⟶ Y.laur)
    (w : (x.glv v).app s ≫ f = (x.glv v).app s ≫ g) :
    f = g := by
  rw [← sub_eq_zero]
  have van : (x.glv v).app s ≫ (f - g) = 0 := by rw [Preadditive.comp_sub,w,sub_self]
  let B := (x.bl v).obj s
  apply Y.into_laur_ext
  intro j
  apply B.laurIP_ext
  intro k
  obtain ⟨l,kl,g,eg⟩ := B.continuous Y k j (B.tailι k ≫ (f-g) ≫ Y.headπ j)
  obtain ⟨a,ha,-,hl⟩ := (x.spec.wide s 0).raise_away ((0 : Pole p.V).update v (-l)) v
  simp at hl
  let b := a.update v (-k)
  have hk : b v = -k := by classical simp [b,Finsupp.update_apply]
  have bump : Bump v a b := .update (by simpa only [hl] using neg_le_neg kl)
  replace hl : l = -a v := by simp [hl]
  replace hk : k = -b v := by simp [hk]
  -- b depends on k. generalize b
  clear_value b
  subst l k
  have epi : Epi (x.highTail s v 0 b le_rfl ≫ B.tailπ (-b v) (-a v)) := by
    rw [x.highTail_π]
    have := (x.spec.expand_ses ha bump).epi
    infer_instance
  have : g = 0 := by
    rw [← cancel_epi (x.highTail s v 0 b le_rfl ≫ B.tailπ (-b v) (-a v))]

    rw [comp_zero, Category.assoc, ← eg, x.highTail_ι_assoc,
        ← x.highG_glv, Category.assoc, ← Category.assoc ((x.glv v).app s), van, zero_comp, comp_zero]
  rw [zero_comp, comp_zero,eg,this,comp_zero]



variable {r : Rate p}
open Filter

private abbrev Mesh (r : Rate p) (s) :=
  { t : ℝ × PVec p // r.High s t.1 t.2 }

private lemma mesh_high (r : Rate p) (s) (d : ℝ) (b : PVec p) :
    ∃ i : Mesh r s, (d,b) ≤ i.val := by
  obtain ⟨a,ha,le⟩ := ((r.eventually_high s d).and (eventually_ge_atTop b)).exists
  exact ⟨⟨(d,a),ha⟩,le_rfl,le⟩

lemma ticktack (h : Strong X r) {Z : IP C}
    (f : ∀ {c a}, r.High s c a → (IP.const.obj (X.high s c a) ⟶ Z))
    (w : ∀ {c a d b} (t : r.Trip s s c a d b),
      IP.const.map (X.carry t.le c a d b) ≫ f t.dst = f t.src) :
    ∃ g : x.g.obj s ⟶ Z, ∀ {c a} (a : r.High s c a), x.highG s c _ ≫ g = f a := by
  have : Nonempty (Mesh r s) := (mesh_high r s 0 0).nonempty
  have : IsDirectedOrder (Mesh r s) := by
    constructor
    intro i j
    obtain ⟨⟨d,b⟩,hi,hj⟩ := exists_ge_ge i.val j.val
    obtain ⟨k,hk⟩ := mesh_high r s d b
    exact ⟨k,hi.trans hk,hj.trans hk⟩
  let l := x.profileColimit s h
    (fun t : Mesh r s => t.val.1) (fun t => t.val.2)
    (fun {i j} e => i.2.trip j.2 e.le.1 e.le.2) (mesh_high r s)
  refine ⟨l.desc ⟨Z,
    { app := fun t => f t.2
      naturality := fun i j e =>
        (w (i.2.trip j.2 e.le.1 e.le.2)).trans (Category.comp_id _).symm }⟩,
    fun {c a} ha => l.fac _ ⟨(c,a),ha⟩⟩
variable {x s v} {Y : Raw p C} {y : Valid Y} {t : p.Plays}
    (g : x.g.obj s ⟶ y.g.obj t) (l : (x.lv v).obj s ⟶ (y.lv v).obj t)
    (gl : CommSq ((x.glv v).app s) g l ((y.glv v).app t))
    {A B : IP C} {a : x.g.obj s ⟶ A} {b : y.g.obj t ⟶ B} (m : A ⟶ B)
    (ab : CommSq a g m b)
    {u : A ⟶ (x.lv v).obj s} {w : B ⟶ (y.lv v).obj t}
    (au : a ≫ u = (x.glv v).app s)
    (bw : b ≫ w = (y.glv v).app t)

include gl ab au bw

lemma natural_from_dense
    (lift : ∃ f, u ≫ f = m ≫ w) :
    u ≫ l = m ≫ w := by
  obtain ⟨f,hf⟩ := lift
  have : l = f := by
    apply x.lv_ext
    rw [gl.w, ← au, Category.assoc, hf, ab.w_assoc,bw]
  rw [this,hf]

lemma natural_from_dense_iso [IsIso u] :
    u ≫ l = m ≫ w :=
  natural_from_dense g l gl m ab au bw ⟨_, IsIso.hom_inv_id_assoc u _⟩

lemma natural_from_dense_ses {Z : IP C} {k : Z ⟶ A} (h : IsSES k u)
    (e : k ≫ m ≫ w = 0) :
    u ≫ l = m ≫ w :=
  natural_from_dense g l gl m ab au bw ⟨_, h.g_desc _ e⟩

end Rect.Valid


namespace Spindle

/-!
Compact tests for the principal parts square have source constant-Ind.
Each such test against a meromorphic object or a union of tails lifts
to a single stage. Thus it will be enough to solve a single-interval problem.
-/

open Category

lemma exact_of_warps {X Y Z : Ind C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : f ≫ g = 0)
    (lift : ∀ {A : C} (u : Ind.yoneda.obj A ⟶ Y), u ≫ g = 0 → ∃ v, v ≫ f = u) :
    ExactPair f g := by
  refine ⟨h, (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).mpr ?_⟩
  change kernel.ι g ≫ cokernel.π f = 0
  have aux {A : C} (u : Ind.yoneda.obj A ⟶ kernel g) :
      u ≫ kernel.ι g ≫ cokernel.π f = u ≫ 0 := by
    obtain ⟨v,hv⟩ := lift (u ≫ kernel.ι g) (by simp)
    rw [← assoc, ← hv, assoc, cokernel.condition, comp_zero, comp_zero]
  exact (Ind.presentationIsColimit (kernel g)).hom_ext fun i => aux _

attribute [local instance] Abelian.hasFiniteBiproducts


lemma principal {W X Y Z : Ind C} {f : W ⟶ X} {g : W ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
    [Mono f] [Mono j]
    (h : f ≫ i = g ≫ j)
    (surj : ∃ x y, x ≫ i + y ≫ j = 𝟙 Z)
    (glue : ∀ {A : C} (x : Ind.yoneda.obj A ⟶ X) (y : Ind.yoneda.obj A ⟶ Y),
      x ≫ i = y ≫ j → ∃ u, u ≫ f = x) :
    IsSES (biprod.lift f g) (biprod.desc i (-j)) := by
  refine ⟨exact_of_warps _ _ ?_ ?_, mono_of_mono_fac (biprod.lift_fst ..), ?_⟩
  · rw [biprod.lift_desc, Preadditive.comp_neg,h, add_neg_cancel]
  · intro A m hm
    rw [biprod.desc_eq, Preadditive.comp_neg, Preadditive.comp_add, Preadditive.comp_neg,
        ← sub_eq_add_neg, sub_eq_zero, ← assoc, ← assoc] at hm
    obtain ⟨u,hu⟩ := glue _ _ hm
    refine ⟨u, ?_⟩
    ext
    · rw [assoc, biprod.lift_fst, hu]
    · rw [assoc,biprod.lift_snd, ← cancel_mono j, assoc u, ← h, ← assoc, hu,hm]
  · obtain ⟨x,y,e⟩ := surj
    have w : biprod.lift x (-y) ≫ biprod.desc i (-j) = 𝟙 Z := by
      rw [biprod.lift_desc,Preadditive.neg_comp,Preadditive.comp_neg,neg_neg,e]
    exact epi_of_epi_fac w


/-- Attach the remaining places to the completion step `W → X → L(arch)`. -/
lemma darn {W X Y L U : C} {f : W ⟶ X} {e : X ⟶ U} (h : IsSES f e)
    (u : U ⟶ L) (p : L ⟶ U) (v : Y ⟶ L) (q : L ⟶ Y)
    (up : u ≫ p = 𝟙 _) (uq : u ≫ q = 0)
    (vp : v ≫ p = 0) (vq : v ≫ q = 𝟙 _)
    (all : p ≫ u + q ≫ v = 𝟙 _) :
    IsSES (biprod.lift f (0 : W ⟶ Y)) (biprod.desc (e ≫ u) v) := by
  have := h.mono
  have zero : biprod.lift f (0 : W ⟶ Y) ≫ biprod.desc (e ≫ u) v = 0 := by simp [h.zero_assoc]
  refine ⟨⟨zero,(ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).mpr ?_⟩, mono_of_mono_fac (biprod.lift_fst ..), ?_⟩
  · suffices ∀ {A} (z : A ⟶ X ⊞ Y), z ≫ biprod.desc (e ≫ u) v = 0 →
        z ≫ cokernel.π (biprod.lift f 0) = 0 from this _ (kernel.condition _)
    intro A z ez
    have a : (z ≫ biprod.fst) ≫ e = 0 := by
      simpa [biprod.desc_eq,Preadditive.add_comp,up,vp] using ez =≫ p
    have b : z ≫ biprod.snd = 0 := by
      simpa [biprod.desc_eq,Preadditive.add_comp,uq,vq] using ez =≫ q
    have s : h.lift _ a ≫ biprod.lift f 0 = z := by
      ext <;> simp [h.lift_f,b]
    rw [← s, assoc,cokernel.condition,comp_zero]
  · have := h.epi
    constructor
    intro Z a b e'
    have eu : u ≫ a = u ≫ b := (cancel_epi e).mp (by
      simpa using (biprod.inl ≫= e'))
    have ev : v ≫ a = v ≫ b := by simpa using (biprod.inr ≫= e')
    rw [← id_comp a, ← id_comp b, ← all, Preadditive.add_comp, Preadditive.add_comp]
    simp only [assoc,eu,ev]

end Spindle

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
