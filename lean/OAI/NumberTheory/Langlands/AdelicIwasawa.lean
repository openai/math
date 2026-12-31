module

public import OAI.NumberTheory.Langlands.MGL.Level
public import OAI.NumberTheory.Langlands.MGL.Maps
public import OAI.NumberTheory.Langlands.ParabolicMap
import OAI.NumberTheory.Langlands.Decompose
import OAI.NumberTheory.Langlands.CongruenceBlocks
import OAI.NumberTheory.Langlands.LocalIwasawa

/-!
# Iwasawa decomposition over adeles, and related lemmas on parabolics
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {n : ℕ} {F : Type} [Field F] [NumberField F]
variable {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι) {m : ℕ}
local notation "G" => MGL n (Adele F)

namespace MGL

lemma eval_transpose (v : Place F) (g : G) :
    eval v (transpose g) = transpose (eval v g) := rfl

lemma eval_contragredient (v : Place F) (g : G) :
    eval v (contragredient g) = contragredient (eval v g) := rfl

lemma transpose_mem_adelK {g : G} (h : g ∈ adelK n F) :
    transpose g ∈ adelK n F :=
  mem_adelK.mpr fun v ↦ by rw [eval_transpose]; exact transpose_mem_maxK (mem_adelK.mp h v)

lemma contragredient_mem_adelK {g : G} (h : g ∈ adelK n F) :
    contragredient g ∈ adelK n F :=
  mem_adelK.mpr fun v ↦ by rw [eval_contragredient]; exact contragredient_mem_maxK (mem_adelK.mp h v)

lemma levelAt_cases (m : ℕ) (v : Place F) :
    (∀ n, levelAt n m v = ⊥) ∨
      ∃ (_h : IsUltrametricDist v.Comp) (r : ℕ), ∀ n, levelAt n m v = congrK n v.Comp r := by
  by_cases hm : m = 0
  · left; simp [hm]
  cases v with
  | finite v => exact Or.inr ⟨inferInstance, _, fun _ ↦ levelAt_finite hm v⟩
  | infinite _ => exact Or.inl fun _ ↦ rfl

lemma transpose_mem_levelK {g : G} (h : g ∈ levelK n F m) :
    transpose g ∈ levelK n F m := by
  refine mem_levelK.mpr fun v ↦ ?_
  have hv := mem_levelK.mp h v
  rw [eval_transpose]
  rcases levelAt_cases m v with e|⟨_, r, e⟩ <;> rw [e] at hv ⊢
  · simp [Subgroup.mem_bot.mp hv]
  · exact transpose_mem_congrK hv

lemma contragredient_mem_levelK {g : G} (h : g ∈ levelK n F m) :
    contragredient g ∈ levelK n F m :=
  transpose_mem_levelK ((levelK n F m).inv_mem h)

lemma weyl_mem_adelK (w : Equiv.Perm (Fin n)) :
    weyl (Adele F) w ∈ adelK n F :=
  mem_adelK.mpr fun v ↦ by rw [eval_weyl]; exact weyl_mem_maxK _

lemma long_mem_adelK : long n (Adele F) ∈ adelK n F := weyl_mem_adelK _

lemma diag_mem_adelK (a : Fin n → Idele F) :
    diag a ∈ adelK n F ↔ ∀ v : Place F, ∀ i, ‖(a i v : v.Comp)‖ = 1 := by
  simp only [mem_adelK, eval_diag, diag_mem_maxK]

end MGL

namespace Blocks

open MGL

lemma eval_block (v : Place F) (d : ∀ i, MGL (s.size i) (Adele F)) :
    eval v (s.block d) = s.block fun i ↦ eval v (d i) :=
  s.map_block _ _

lemma rat_block (d : ∀ i, MGL (s.size i) F) :
    rat (s.block d) = s.block fun i ↦ rat (d i) :=
  s.map_block _ _

lemma single_block (v : Place F) (d : ∀ i, MGL (s.size i) v.Comp) :
    single v (s.block d) = s.block fun i ↦ single v (d i) := by
  refine ext_eval fun w ↦ ?_
  rcases eq_or_ne w v with rfl|h
  · simp [eval_block]
  · simp only [eval_block, eval_single_of_ne h]
    exact (map_one _).symm

lemma mem_parabolic_iff_eval {g : G} :
    g ∈ s.parabolic (Adele F) ↔ ∀ v : Place F, eval v g ∈ s.parabolic v.Comp := by
  refine ⟨fun h v ↦ s.map_mem_parabolic _ h, fun h ↦ ?_⟩
  exact s.mem_parabolic.mpr fun _ _ he ↦ DFunLike.ext _ _ fun v ↦
    s.mem_parabolic.mp (h v) he

lemma mem_unipotent_iff_eval {g : G} :
    g ∈ s.unipotent (Adele F) ↔ ∀ v : Place F, eval v g ∈ s.unipotent v.Comp := by
  refine ⟨fun h v ↦ s.map_mem_unipotent _ h, fun h ↦ s.mem_unipotent.mpr fun i j he ↦
    DFunLike.ext _ _ fun v ↦ ?_⟩
  change (eval v g).val i j = (eval v 1).val i j
  rw [s.mem_unipotent.mp (h v) he, map_one]
  rfl

lemma mem_lower_iff_eval {g : G} :
    g ∈ s.lower (Adele F) ↔ ∀ v : Place F, eval v g ∈ s.lower v.Comp := by
  simp only [mem_lower_iff_transpose, mem_parabolic_iff_eval, eval_transpose]

lemma mem_lowerUnipotent_iff_eval {g : G} :
    g ∈ s.lowerUnipotent (Adele F) ↔ ∀ v : Place F, eval v g ∈ s.lowerUnipotent v.Comp := by
  simp only [mem_lowerUnipotent_iff_transpose, mem_unipotent_iff_eval, eval_transpose]

variable (v : Place F)

lemma single_mem_parabolic (g : MGL n v.Comp) :
    single v g ∈ s.parabolic (Adele F) ↔ g ∈ s.parabolic v.Comp := by
  rw [mem_parabolic_iff_eval]
  refine ⟨fun h ↦ by simpa using h v, fun h w ↦ ?_⟩
  rcases eq_or_ne w v with rfl|hne <;> simp [*]

lemma rat_mem_parabolic (g : MGL n F) :
    rat g ∈ s.parabolic (Adele F) ↔ g ∈ s.parabolic F :=
  s.map_mem_parabolic_iff _ (algebraMap F (Adele F)).injective g

lemma single_mem_unipotent (g : MGL n v.Comp) :
    single v g ∈ s.unipotent (Adele F) ↔ g ∈ s.unipotent v.Comp := by
  rw [mem_unipotent_iff_eval]
  refine ⟨fun h ↦ by simpa using h v, fun h w ↦ ?_⟩
  rcases eq_or_ne w v with rfl|hne <;> simp [*]

lemma rat_mem_unipotent (g : MGL n F) :
    rat g ∈ s.unipotent (Adele F) ↔ g ∈ s.unipotent F :=
  s.map_mem_unipotent_iff _ (algebraMap F (Adele F)).injective g

lemma single_mem_lower (g : MGL n v.Comp) :
    single v g ∈ s.lower (Adele F) ↔ g ∈ s.lower v.Comp := by
  rw [mem_lower_iff_eval]
  refine ⟨fun h ↦ by simpa using h v, fun h w ↦ ?_⟩
  rcases eq_or_ne w v with rfl|hne <;> simp [*]

lemma rat_mem_lower (g : MGL n F) :
    rat g ∈ s.lower (Adele F) ↔ g ∈ s.lower F :=
  s.map_mem_lower_iff _ (algebraMap F (Adele F)).injective g

lemma single_mem_lowerUnipotent (g : MGL n v.Comp) :
    single v g ∈ s.lowerUnipotent (Adele F) ↔ g ∈ s.lowerUnipotent v.Comp := by
  rw [mem_lowerUnipotent_iff_eval]
  refine ⟨fun h ↦ by simpa using h v, fun h w ↦ ?_⟩
  rcases eq_or_ne w v with rfl|hne <;> simp [*]

lemma rat_mem_lowerUnipotent (g : MGL n F) :
    rat g ∈ s.lowerUnipotent (Adele F) ↔ g ∈ s.lowerUnipotent F :=
  s.map_mem_lowerUnipotent_iff _ (algebraMap F (Adele F)).injective g

lemma block_mem_adelK (a : ∀ i, MGL (s.size i) (Adele F)) :
    s.block a ∈ adelK n F ↔ ∀ i, a i ∈ adelK (s.size i) F := by
  simp only [mem_adelK, eval_block, block_mem_maxK]
  exact forall_comm

lemma block_mem_levelAt (a : ∀ i, MGL (s.size i) v.Comp) :
    s.block a ∈ levelAt n m v ↔ ∀ i, a i ∈ levelAt (s.size i) m v := by
  rcases levelAt_cases m v with e|⟨_, r, e⟩
  · simp only [e, Subgroup.mem_bot]
    rw [← map_one (s.block (R := v.Comp)), block_inj]
    exact funext_iff
  · simp only [e, block_mem_congrK]

lemma block_mem_levelK (a : ∀ i, MGL (s.size i) (Adele F)) :
    s.block a ∈ levelK n F m ↔ ∀ i, a i ∈ levelK (s.size i) F m := by
  simp only [mem_levelK, eval_block, block_mem_levelAt]
  exact forall_comm

lemma eval_proj (g : s.parabolic (Adele F)) (i : ι) :
    eval v (s.proj g i) = s.proj ⟨eval v g.val, s.mem_parabolic_iff_eval.mp g.prop v⟩ i :=
  rfl

lemma proj_mem_adelK (g : s.parabolic (Adele F)) (h : g.val ∈ adelK n F) (i : ι) :
    s.proj g i ∈ adelK (s.size i) F := by
  refine mem_adelK.mpr fun w ↦ ?_
  rw [eval_proj]
  apply s.proj_mem_maxK
  exact mem_adelK.mp h w

lemma proj_mem_levelAt (g : s.parabolic v.Comp) (h : g.val ∈ levelAt n m v) (i : ι) :
    s.proj g i ∈ levelAt (s.size i) m v := by
  rcases levelAt_cases m v with e|⟨_, r, e⟩ <;> rw [e] at h ⊢
  · have hg : g = 1 := Subtype.ext h
    simp [hg]
  · exact s.proj_mem_congrK g h i

lemma proj_mem_levelK (g : s.parabolic (Adele F)) (h : g.val ∈ levelK n F m) (i : ι) :
    s.proj g i ∈ levelK (s.size i) F m := by
  refine mem_levelK.mpr fun w ↦ ?_
  rw [eval_proj]
  apply s.proj_mem_levelAt
  exact mem_levelK.mp h w

lemma eval_lowerProj (g : s.lower (Adele F)) (i : ι) :
    eval v (s.lowerProj g i) = s.lowerProj ⟨eval v g.val, s.mem_lower_iff_eval.mp g.prop v⟩ i :=
  rfl

lemma lowerProj_mem_adelK (g : s.lower (Adele F)) (h : g.val ∈ adelK n F) (i : ι) :
    s.lowerProj g i ∈ adelK (s.size i) F := by
  refine mem_adelK.mpr fun w ↦ ?_
  rw [eval_lowerProj]
  apply s.lowerProj_mem_maxK
  exact mem_adelK.mp h w

lemma lowerProj_mem_levelAt (g : s.lower v.Comp) (h : g.val ∈ levelAt n m v) (i : ι) :
    s.lowerProj g i ∈ levelAt (s.size i) m v := by
  rcases levelAt_cases m v with e|⟨_, r, e⟩ <;> rw [e] at h ⊢
  · have hg : g = 1 := Subtype.ext h
    simp [hg]
  · exact s.lowerProj_mem_congrK g h i

lemma lowerProj_mem_levelK (g : s.lower (Adele F)) (h : g.val ∈ levelK n F m) (i : ι) :
    s.lowerProj g i ∈ levelK (s.size i) F m := by
  refine mem_levelK.mpr fun w ↦ ?_
  rw [eval_lowerProj]
  apply s.lowerProj_mem_levelAt
  exact mem_levelK.mp h w

lemma iwasawa_adel (g : G) :
    ∃ (p : s.parabolic (Adele F)) (k : adelK n F), g = p.val * k.val := by
  choose p k e using fun v : Place F ↦ s.iwasawa (eval v g)
  let a : G := assemble (fun v ↦ (k v).val) (Filter.Eventually.of_forall fun v ↦ (k v).prop)
  have ea (v : Place F) : eval v a = (k v).val := eval_assemble ..
  refine ⟨⟨g * a⁻¹, s.mem_parabolic_iff_eval.mpr fun v ↦ ?_⟩,
    ⟨a, mem_adelK.mpr fun v ↦ ?_⟩, (inv_mul_cancel_right _ _).symm⟩
  · rw [map_mul, map_inv, e, ea, mul_inv_cancel_right]
    exact (p v).prop
  · rw [ea]; exact (k v).prop

lemma iwasawa_block_adel (g : G) :
    ∃ (u : s.unipotent (Adele F)) (a : ∀ i, MGL (s.size i) (Adele F)) (k : adelK n F),
      g = u.val * s.block a * k.val := by
  obtain ⟨p, k, rfl⟩ := s.iwasawa_adel g
  exact ⟨s.unipotentPart p, s.proj p, k, by rw [unipotentPart_mul_block]⟩

lemma iwasawa_lower_adel (g : G) :
    ∃ (p : s.lower (Adele F)) (k : adelK n F), g = p.val * k.val := by
  obtain ⟨p, k, h⟩ := s.iwasawa_adel (contragredient g)
  refine ⟨s.lowerEquiv.symm p, ⟨_, contragredient_mem_adelK k.prop⟩, ?_⟩
  simpa only [map_mul, contragredient_contragredient, coe_lowerEquiv_symm] using
    congrArg contragredient h

end Blocks

namespace MGL

lemma mem_unip_iff_eval {g : G} :
    g ∈ unip n (Adele F) ↔ ∀ v : Place F, eval v g ∈ unip n v.Comp :=
  (Blocks.ones n).mem_unipotent_iff_eval

lemma single_mem_unip (v : Place F) (g : MGL n v.Comp) :
    single v g ∈ unip n (Adele F) ↔ g ∈ unip n v.Comp :=
  (Blocks.ones n).single_mem_unipotent v g

lemma iwasawa_borel_adel (g : G) :
    ∃ (b : borel n (Adele F)) (k : adelK n F), g = b.val * k.val :=
  (Blocks.ones n).iwasawa_adel g

lemma iwasawa_adel (g : G) :
    ∃ (u : unip n (Adele F)) (a : Fin n → Idele F) (k : adelK n F),
      g = u.val * diag a * k.val := by
  obtain ⟨b, k, rfl⟩ := iwasawa_borel_adel g
  exact ⟨unipPart b, diagProj b, k, by rw [unipPart_mul_diag]⟩

end MGL

end OAI.NumberTheory.Langlands
