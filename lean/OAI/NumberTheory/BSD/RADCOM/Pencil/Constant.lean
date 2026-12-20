module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Tens
import OAI.NumberTheory.BSD.RADCOM.Pencil.MapAdd
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Tensor

/-!
# Pencil with no marks

The constant pen and the unit law.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet Arr

variable {T : Tower} {C : Sheet} {F G : Pen T C}
variable {D : Set (HMat ℕ)} {u : HMat ℕ}

theorem width_empty : u.Width ∅ ↔ u = 0 := by
  constructor
  · intro h
    apply HMat.ext
    apply QMat.ext
    intro i j
    by_contra hz
    exact Finset.notMem_empty i (h.on.1 hz)
  · rintro rfl
    exact .zero

theorem all_empty : all ∅ = {0} :=
  Set.ext fun _ => width_empty

theorem Widths.eq_singleton (hd : Widths ∅ D) (hne : D.Nonempty) : D = {0} := by
  ext
  rw [Set.mem_singleton_iff]
  refine ⟨fun hu => width_empty.mp (hd.width hu), ?_⟩
  rintro rfl
  obtain ⟨u, hu⟩ := hne
  exact width_empty.mp (hd.width hu) ▸ hu

theorem domain_empty_supp : Domain ∅ {0} := all_empty ▸ domain_all ∅

theorem boxDom_zero (D) : boxDom D {0} = D := by ext; simp [boxDom]
theorem zero_boxDom (D) : boxDom {0} D = D := by ext; simp [boxDom]

variable [C.Linear KB]
section
variable (T) (X : C.Ob)

@[simp] theorem constant_supp : (constant T X).supp = ∅ := rfl
@[simp] theorem constant_dom : (constant T X).dom = {0} := rfl
@[simp, wt] theorem constant_obj (w) : (constant T X).obj w = X := rfl

theorem constant_map (u v) (a : KB) :
    (constant T X).map u v (algebraMap KB T.A a) = X.sca a := by
  unfold constant
  dsimp
  congr 1
  have h : ∃ b, algebraMap KB T.A b = algebraMap KB T.A a := ⟨_, rfl⟩
  exact (algebraMap KB T.A).injective (Classical.epsilon_spec h)

theorem constant_linear : (constant T X).Linear := ⟨fun _ _ => constant_map ..⟩

end

section Singleton
variable [T.BasicLaws] {f : C.Arr}

theorem Linear.homOn_singleton (hf : F.Linear) (hg : G.Linear)
    (hu : u ∈ F.dom) (hv : u ∈ G.dom) (h : f :ₒ F.obj u ⟶ G.obj u) :
    F.HomOn G (fun _ => f) {u} where
  on := by rintro _ rfl; exact h
  natural := by
    rintro _ _ s rfl rfl hs
    rw [sub_self, Tower.mem_H_zero] at hs
    obtain ⟨a,rfl⟩ := hs
    rwₒ [hf.map_sca hu, hg.map_sca hv, comp_sca, sca_comp]

theorem Linear.isoOn_singleton (hf : F.Linear) (hg : G.Linear)
    (hu : u ∈ F.dom) (hv : u ∈ G.dom) (h : f :ₒ F.obj u ⟶ G.obj u) (hi : f.Iso) :
    F.IsoOn G (fun _ => f) {u} :=
  ⟨hf.homOn_singleton hg hu hv h, fun _ => hi⟩

theorem Linear.eqOn_singleton (hf : F.Linear) (hg : G.Linear)
    (hu : u ∈ F.dom) (hv : u ∈ G.dom) (h : F.obj u = G.obj u) :
    F.EqOn G {u} where
  obj := by rintro _ rfl; exact h
  map := by
    rintro _ _ s rfl rfl hs
    rw [sub_self, Tower.mem_H_zero] at hs
    obtain ⟨a,rfl⟩ := hs
    rw [hf.map_sca hu, hg.map_sca hv, h]

theorem Linear.act_of_subsingleton (h : F.Linear) (hd : Widths F.supp F.dom)
    (hs : F.dom.Subsingleton) : F.Act where
  toWidths := hd
  map_one hu := by simpa [Ob.sca_one] using h.map_sca hu 1
  map_add hu hv ha hb := by
    cases hs hu hv
    rw [sub_self, Tower.mem_H_zero] at ha hb
    obtain ⟨a,rfl⟩ := ha
    obtain ⟨b,rfl⟩ := hb
    rw [← map_add, h.map_sca hu, h.map_sca hu, h.map_sca hu, Ob.sca_add]
  map_comp hu hv hw ha hb := by
    cases hs hu hv
    cases hs hu hw
    rw [sub_self, Tower.mem_H_zero] at ha hb
    obtain ⟨a,rfl⟩ := ha
    obtain ⟨b,rfl⟩ := hb
    rw [← map_mul, h.map_sca hu, h.map_sca hu, h.map_sca hu, Ob.sca_mul]

theorem constant_act (X : C.Ob) : (constant T X).Act :=
  (constant_linear T X).act_of_subsingleton domain_empty_supp.toWidths
    (Set.subsingleton_singleton)

variable {X Y : C.Ob}

theorem constant_hom (h : f :ₒ X ⟶ Y) :
    (constant T X).Hom (constant T Y) (fun _ => f) :=
  ((constant_linear T X).homOn_singleton (constant_linear T Y)
    (u := 0) rfl rfl h).mono Set.inter_subset_left

theorem constant_iso (h : f :ₒ X ⟶ Y) (hi : f.Iso) :
    (constant T X).Iso (constant T Y) (fun _ => f) :=
  ⟨constant_hom h, fun _ => hi⟩

end Singleton

section
variable [T.Laws] [Laws] [C.Reg]

omit [C.Linear KB] in
theorem Act.ex_of_empty_supp (h : F.Act) (hs : F.supp = ∅)
    (hd : Domain F.supp F.dom) : F.Ex :=
  RawEx.ex { hd.grid, h with exists_ex := by simp [hs] } hd

theorem Linear.ex_of_empty (h : F.Linear) (hs : F.supp = ∅) (hd : F.dom = {0}) : F.Ex := by
  have d : Domain F.supp F.dom := by rw [hs, hd]; exact domain_empty_supp
  exact (h.act_of_subsingleton d.toWidths (by simp [hd])).ex_of_empty_supp hs d

theorem constant_ex (X : C.Ob) : (constant T X).Ex :=
  (constant_linear T X).ex_of_empty rfl rfl

theorem constant_isOne [C.Tensor] : (constant T (1 : C.Ob)).IsOne := by
  exact { constant_ex _, constant_linear _ _ with supp := rfl, dom := rfl, obj := rfl }

end

section Unit
variable [C.Tensor]

omit [C.Linear KB] in
theorem tensR_one (F : Pen T C) : F.tensR 1 = F := by
  unfold tensR
  simp [Ob.id_one]

omit [C.Linear KB] in
theorem tensL_one (F : Pen T C) : F.tensL 1 = F := by
  unfold tensL
  simp [Ob.id_one]

variable [C.Compatible KB] [T.BasicLaws]

theorem Act.tensR_joint (hf : F.Act) (lf : F.Linear) (lg : G.Linear)
    (hs : G.supp = ∅) (hd : G.dom = {0}) :
    (F.tensR (G.obj 0)).Joint F G where
  supp := by simp [hs]
  disjoint := by simp [hs]
  mem hu hv := by rw [hd] at hv; rcases hv with rfl; simpa
  obj _ hv := by rw [hd] at hv; rcases hv with rfl; simp
  map hu hu' hv hv' hs ht := by
    rw [hd] at hv hv'; rcases hv with rfl; rcases hv' with rfl
    rw [sub_self, Tower.mem_H_zero] at ht
    obtain ⟨b,rfl⟩ := ht
    have hz : 0 ∈ G.dom := by simp [hd]
    rw [mul_comm, ← Algebra.smul_def, tensR_map, add_zero, add_zero,
      hf.map_smul lf hu hu' hs, lg.map_sca hz, ← smul_id, smul_mul_arr, mul_smul_arr]

theorem Act.tensL_joint (hf : F.Act) (lf : F.Linear) (lg : G.Linear)
    (hs : G.supp = ∅) (hd : G.dom = {0}) :
    (F.tensL (G.obj 0)).Joint G F where
  supp := by simp [hs]
  disjoint := by simp [hs]
  mem hv hu := by rw [hd] at hv; rcases hv with rfl; simpa
  obj hv _ := by rw [hd] at hv; rcases hv with rfl; simp
  map hv hv' hu hu' ht hs := by
    rw [hd] at hv hv'; rcases hv with rfl; rcases hv' with rfl
    rw [sub_self, Tower.mem_H_zero] at ht
    obtain ⟨b,rfl⟩ := ht
    have hz : 0 ∈ G.dom := by simp [hd]
    rw [← Algebra.smul_def, tensL_map, zero_add, zero_add,
      hf.map_smul lf hu hu' hs, lg.map_sca hz, ← smul_id, smul_mul_arr, mul_smul_arr]

theorem Lex.tensR_product (hf : F.Lex) (lf : F.Linear) (lg : G.Linear)
    (hs : G.supp = ∅) (hd : G.dom = {0}) :
    (F.tensR (G.obj 0)).Product F G :=
  ⟨hf.tensR_joint lf lg hs hd,
    by simp [hs, hd, boxDom_zero, hf.toDomain.hull_eq]⟩

theorem Lex.product_constant_right (hf : F.Lex) (lf : F.Linear) (X : C.Ob) :
    (F.tensR X).Product F (constant T X) :=
  hf.tensR_product lf (constant_linear _ _) rfl rfl

theorem IsOne.joint_right (hg : G.IsOne) (hf : F.Act) (lf : F.Linear) : F.Joint F G := by
  have h := hf.tensR_joint lf hg.toLinear hg.supp hg.dom
  rwa [hg.obj, tensR_one] at h

theorem IsOne.product_right (hg : G.IsOne) (hf : F.Lex) (lf : F.Linear) :
    F.Product F G := by
  have h := hf.tensR_product lf hg.toLinear hg.supp hg.dom
  rwa [hg.obj, tensR_one] at h

theorem Lex.tensL_product (hf : F.Lex) (lf : F.Linear) (lg : G.Linear)
    (hs : G.supp = ∅) (hd : G.dom = {0}) :
    (F.tensL (G.obj 0)).Product G F :=
  ⟨hf.tensL_joint lf lg hs hd,
    by simp [hs, hd, zero_boxDom, hf.toDomain.hull_eq]⟩

theorem Lex.product_constant_left (hf : F.Lex) (lf : F.Linear) (X : C.Ob) :
    (F.tensL X).Product (constant T X) F :=
  hf.tensL_product lf (constant_linear _ _) rfl rfl

theorem IsOne.joint_left (hg : G.IsOne) (hf : F.Act) (lf : F.Linear) : F.Joint G F := by
  have h := hf.tensL_joint lf hg.toLinear hg.supp hg.dom
  rwa [hg.obj, tensL_one] at h

theorem IsOne.product_left (hg : G.IsOne) (hf : F.Lex) (lf : F.Linear) :
    F.Product G F := by
  have h := hf.tensL_product lf hg.toLinear hg.supp hg.dom
  rwa [hg.obj, tensL_one] at h

end Unit
end OAI.NumberTheory.BSD.RADCOM.Pen
