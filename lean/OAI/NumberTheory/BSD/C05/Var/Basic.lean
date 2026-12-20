module
public import OAI.NumberTheory.BSD.C05.Var.Term
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.BSD.Cat.Mat.Biproduct

/-! # Term calculus: direct sums, lattice and linear operations -/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.C05.Term

variable {M : MarkAlg} {C : Stage} [C.Tensor] {W : Ground M C}
variable {s : Scope}
variable {X Y Z : Bundle W}
variable {I : Type} [Finite I] {A B : I → Bundle W}

namespace Arrow

theorem id (hx : X.Good s) : Arrow s X.id where
  src := hx
  tgt := hx
  act := by intros; simp [Bundle.id]
  join _ := by simp [Bundle.id]

theorem zero (hx : X.Good s) (hy : Y.Good s) : Arrow s (0 : X.Map Y) where
  src := hx
  tgt := hy
  act := by intros; simp
  join _ := by simp

theorem add {f g : X.Map Y} (hf : Arrow s f) (hg : Arrow s g) : Arrow s (f + g) where
  src := hf.src
  tgt := hf.tgt
  act σ _ _ hx hy _ h := by
    simp only [Pi.add_apply, Hom.add_comp, Hom.comp_add, hf.act σ hx hy h, hg.act σ hx hy h]
  join h := by
    simp only [Pi.add_apply, Hom.add_comp, Hom.add_tens, Hom.comp_add, hf.join h, hg.join h]

theorem neg {f : X.Map Y} (hf : Arrow s f) : Arrow s (-f) where
  src := hf.src
  tgt := hf.tgt
  act σ _ _ hx hy _ h := by
    simp only [Pi.neg_apply, Hom.neg_comp, Hom.comp_neg, hf.act σ hx hy h]
  join h := by
    simp only [Pi.neg_apply, Hom.neg_comp, Hom.neg_tens, Hom.comp_neg, hf.join h]

theorem sub {f g : X.Map Y} (hf : Arrow s f) (hg : Arrow s g) : Arrow s (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem comp {f : X.Map Y} {g : Y.Map Z} (hg : Arrow s g) (hf : Arrow s f) :
    Arrow s (g.comp f) where
  src := hf.src
  tgt := hg.tgt
  act σ _ _ hx hy _ h := by
    unfold Bundle.Map.comp
    rw [Hom.assoc, hf.act σ hx hy h, ← Hom.assoc, hg.act σ hx hy h, Hom.assoc]
  join h := by
    unfold Bundle.Map.comp
    rw [Hom.assoc, hf.join h, ← Hom.assoc, hg.join h,
      Hom.assoc, Hom.tens_comp_tens, Hom.id_comp]

theorem sum {ι : Type*} {S : Finset ι} {f : ι → X.Map Y}
    (hx : X.Good s) (hy : Y.Good s) (h : ∀ i ∈ S, Arrow s (f i)) :
    Arrow s (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero hx hy
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem act_proj {f : X.Map Y} {g : Y.Map Z} (hg : Arrow s g) (hf : Arrow s (g.comp f))
    {σ : Site} {x y : Vtx σ.ax} (hx : σ.OK s x.face.val) (hy : σ.OK s y.face.val)
    {a : FLbl M σ.ax} (h : Edge x a y) :
    g ⟨σ,y⟩ ∘ₒ f ⟨σ,y⟩ ∘ₒ X.act σ x y a = g ⟨σ,y⟩ ∘ₒ Y.act σ x y a ∘ₒ f ⟨σ,x⟩ := by
  have e := hf.act σ hx hy h
  unfold Bundle.Map.comp at e
  rw [← Hom.assoc, e, ← Hom.assoc, ← hg.act σ hx hy h, Hom.assoc]

theorem join_proj {f : X.Map Y} {g : Y.Map Z} (hg : Arrow s g) (hf : Arrow s (g.comp f))
    {σ τ} {J : Join W σ.ax τ.ax} {x z} (h : Runs s σ τ J x z) :
    g ⟨τ,z⟩ ∘ₒ f ⟨τ,z⟩ ∘ₒ X.join σ τ J x z =
      g ⟨τ,z⟩ ∘ₒ Y.join σ τ J x z ∘ₒ f ⟨σ,x⟩ ⊗ₕ J.right.id := by
  have e := hf.join h
  unfold Bundle.Map.comp at e
  rw [← Hom.assoc, e]
  symm
  rw [← Hom.assoc, hg.join h, Hom.assoc, Hom.tens_comp_tens, Hom.id_comp]

theorem fst (hx : X.Good s) (hy : Y.Good s) : Arrow s (X.fst Y) :=
  ⟨hx.prod hy, hx, by intros; rfl, by intros; rfl⟩

theorem snd (hx : X.Good s) (hy : Y.Good s) : Arrow s (X.snd Y) :=
  ⟨hx.prod hy, hy, by intros; rfl, by intros; rfl⟩

theorem eval (ha : ∀ i, (A i).Good s) (i : I) : Arrow s (Bundle.eval A i) :=
  ⟨.pi ha, ha i, by intros; rfl, by intros; rfl⟩

theorem of_prod {f : Z.Map (X.prod Y)} (hl : Arrow s ((X.fst Y).comp f))
    (hr : Arrow s ((X.snd Y).comp f)) : Arrow s f where
  src := hl.src
  tgt := hl.tgt.prod hr.tgt
  act _ _ _ hx hy _ h := Hom.prod_ext
    ((fst hl.tgt hr.tgt).act_proj hl hx hy h)
    ((snd hl.tgt hr.tgt).act_proj hr hx hy h)
  join h := Hom.prod_ext
    ((fst hl.tgt hr.tgt).join_proj hl h)
    ((snd hl.tgt hr.tgt).join_proj hr h)

theorem of_pi {f : X.Map (Bundle.pi A)} (hx : X.Good s)
    (h : ∀ i, Arrow s ((Bundle.eval A i).comp f)) : Arrow s f where
  src := hx
  tgt := .pi fun i => (h i).tgt
  act _ _ _ hx' hy _ k := Hom.pi_ext fun i =>
    (eval (fun j => (h j).tgt) i).act_proj (h i) hx' hy k
  join k := Hom.pi_ext fun i =>
    (eval (fun j => (h j).tgt) i).join_proj (h i) k

theorem prod {f : X.Map Y} {g : X.Map Z} (hf : Arrow s f) (hg : Arrow s g) :
    Arrow s (f.prod g) :=
  of_prod hf hg

theorem prodMap {X' Y' : Bundle W} {f : X.Map X'} {g : Y.Map Y'}
    (hf : Arrow s f) (hg : Arrow s g) : Arrow s (f.prodMap g) :=
  of_prod (hf.comp (fst hf.src hg.src)) (hg.comp (snd hf.src hg.src))

theorem inl (hx : X.Good s) (hy : Y.Good s) : Arrow s (X.inl Y) :=
  of_prod (id hx) (zero hx hy)

theorem inr (hx : X.Good s) (hy : Y.Good s) : Arrow s (X.inr Y) :=
  of_prod (zero hy hx) (id hy)

theorem pi {f : ∀ i, X.Map (A i)} (hx : X.Good s) (h : ∀ i, Arrow s (f i)) :
    Arrow s (Bundle.Map.pi f) :=
  of_pi hx h

theorem piMap {f : ∀ i, (A i).Map (B i)} (h : ∀ i, Arrow s (f i)) :
    Arrow s (Bundle.Map.piMap f) :=
  of_pi (.pi fun i => (h i).src) fun i => (h i).comp (eval (fun j => (h j).src) i)

theorem single [DecidableEq I] (ha : ∀ i, (A i).Good s) (i : I) :
    Arrow s (Bundle.single A i) := by
  refine of_pi (ha i) fun j => ?_
  by_cases e : j = i
  · subst j
    have eq : (Bundle.eval A i).comp (Bundle.single A i) = (A i).id := by
      funext w
      ext x
      simp [Bundle.Map.comp, Bundle.eval, Bundle.single, Bundle.id]
    exact eq.symm ▸ id (ha i)
  · have eq : (Bundle.eval A j).comp (Bundle.single A i) = 0 := by
      funext w
      ext x
      simp [Bundle.Map.comp, Bundle.eval, Bundle.single, e]
    exact eq.symm ▸ zero (ha i) (ha j)

end Arrow

variable {U U' : X.Cut} {V : Y.Cut}

theorem PP.congr (h : PP s U) (e : ∀ w, w.Valid s → U w = U' w) : PP s U' := by
  obtain ⟨Y,Z,f,g,hf,hg,eq⟩ := h
  exact ⟨Y,Z,f,g,hf,hg, fun w hw => (e w hw).symm.trans (eq w hw)⟩

theorem PP.mk {f : X.Map Z} {g : Y.Map Z} (hf : Arrow s f) (hg : Arrow s g)
    (h : ∀ w, w.Valid s → ∀ x, x ∈ U w ↔ ∃ y, g w y = f w x) :
    PP s U :=
  ⟨_,_,f,g,hf,hg, fun w hw =>
    Cut.ext fun x => (h w hw x).trans (Hom.mem_range.symm.trans Hom.mem_comap.symm)⟩

theorem PP.comap {f : X.Map Y} (h : PP s V) (hf : Arrow s f) :
    PP s (f.comap V) := by
  obtain ⟨B,D,g,k,hg,hk,eq⟩ := h
  refine ⟨_,_,_,_,hg.comp hf,hk, fun w hw => ?_⟩
  unfold Bundle.Map.comap
  rw [eq w hw]
  exact Cut.ext fun _ => Iff.rfl

theorem Arrow.range {f : X.Map Y} (hf : Arrow s f) : PP s f.range :=
  ⟨_,_,_,_,Arrow.id hf.tgt,hf, fun _ _ => Cut.ext fun _ => Iff.rfl⟩

theorem Arrow.ker {f : X.Map Y} (hf : Arrow s f) : PP s f.ker := by
  refine PP.mk hf (Arrow.zero hf.src hf.tgt) fun w _ x => ?_
  exact Hom.mem_ker.trans ⟨fun e => ⟨0,e.symm⟩, fun ⟨_,e⟩ => e.symm⟩

namespace PP

theorem bot (hx : X.Good s) : PP s (⊥ : X.Cut) :=
  (Arrow.id hx).ker.congr fun _ _ => Cut.ext fun _ => Iff.rfl

theorem top (hx : X.Good s) : PP s (⊤ : X.Cut) :=
  (Arrow.id hx).range.congr fun _ _ => Cut.ext fun x =>
    ⟨fun _ => trivial, fun _ => Hom.mem_range.mpr ⟨x,rfl⟩⟩

theorem exists_ker (h : PP s U) :
    ∃ (Y Z : Bundle W) (f : Y.Map Z) (g : Y.Map X), Arrow s f ∧ Arrow s g ∧
      ∀ w, w.Valid s → U w = (g w).map (f w).ker := by
  obtain ⟨A,Z,f,g,hf,hg,eq⟩ := h
  have F := Arrow.fst hf.src hg.src
  have G := Arrow.snd hf.src hg.src
  refine ⟨_,_,_,_,(hg.comp G).sub (hf.comp F),F, fun w hw => Cut.ext fun x => ?_⟩
  rw [eq w hw, Hom.mem_comap, Hom.mem_range, Hom.mem_map]
  change _ ↔ ∃ p : X.obj w × A.obj w, g w p.2 - f w p.1 = 0 ∧ p.1 = x
  simp only [sub_eq_zero, Prod.exists]
  exact ⟨fun ⟨a,e⟩ => ⟨x,a,e,rfl⟩, by rintro ⟨_,a,e,rfl⟩; exact ⟨a,e⟩⟩

theorem of_ker {f : Y.Map Z} {g : Y.Map X} (hf : Arrow s f) (hg : Arrow s g)
    (eq : ∀ w, w.Valid s → U w = (g w).map (f w).ker) : PP s U := by
  refine mk (Arrow.inr hf.tgt hg.tgt) (hf.prod hg) fun w hw x => ?_
  rw [eq w hw, Hom.mem_map]
  exact exists_congr fun y =>
    show _ ↔ (f w y, g w y) = (0,x) from (Prod.mk.injEq ..).to_iff.symm

theorem map {f : X.Map Y} (h : PP s U) (hf : Arrow s f) : PP s (f.map U) := by
  obtain ⟨A,Z,k,g,hk,hg,eq⟩ := h.exists_ker
  refine of_ker hk (hf.comp hg) fun w hw => ?_
  unfold Bundle.Map.map Bundle.Map.comp
  rw [eq w hw, Hom.comp_map]

theorem prod (h : PP s U) (k : PP s V) : PP s (U.prod V) := by
  obtain ⟨A,B,f,g,hf,hg,e⟩ := h
  obtain ⟨A',B',f',g',hf',hg',e'⟩ := k
  refine mk (hf.prodMap hf') (hg.prodMap hg') fun w hw p => ?_
  rw [Bundle.Cut.prod, Cut.mem_prod, e w hw, e' w hw, Hom.mem_comap, Hom.mem_comap,
    Hom.mem_range, Hom.mem_range]
  constructor
  · rintro ⟨⟨x,hx⟩, ⟨y,hy⟩⟩
    exact ⟨(x,y), Prod.ext hx hy⟩
  · rintro ⟨⟨x,y⟩, he⟩
    exact ⟨⟨x, congrArg Prod.fst he⟩, ⟨y, congrArg Prod.snd he⟩⟩

theorem pi {u : ∀ i, (A i).Cut} (h : ∀ i, PP s (u i)) : PP s (Bundle.Cut.pi u) := by
  unfold PP at h
  choose B D f g hf hg eq using h
  refine mk (Arrow.piMap hf) (Arrow.piMap hg) fun w hw x => ?_
  rw [Bundle.Cut.pi, Cut.mem_pi]
  simp only [eq _ w hw, Hom.mem_comap, Hom.mem_range]
  rw [Classical.skolem]
  exact exists_congr fun _ => funext_iff.symm

theorem inf (h : PP s U) (k : PP s U') : PP s (U ⊓ U') :=
  have i := Arrow.id h.good
  ((h.prod k).comap (i.prod i)).congr fun _ _ => Cut.ext fun _ => Iff.rfl

theorem sup (h : PP s U) (k : PP s U') : PP s (U ⊔ U') := by
  refine ((h.prod k).map ((Arrow.fst h.good h.good).add (Arrow.snd h.good h.good))).congr
    fun w _ => Cut.ext fun x => ?_
  rw [Bundle.Map.map, Hom.mem_map, Pi.sup_apply, Cut.mem_sup]
  constructor
  · rintro ⟨⟨a,b⟩, ⟨ha,hb⟩, e⟩
    exact ⟨a,ha,b,hb,e⟩
  · rintro ⟨a,ha,b,hb,e⟩
    exact ⟨(a,b), ⟨ha,hb⟩, e⟩

theorem finset_sup {ι : Type*} {S : Finset ι} {u : ι → X.Cut}
    (hx : X.Good s) (h : ∀ i ∈ S, PP s (u i)) : PP s (S.sup u) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact bot hx
  | @insert i S _ ih =>
    rw [Finset.sup_insert]
    exact (h i (Finset.mem_insert_self ..)).sup (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem finset_inf {ι : Type*} {S : Finset ι} {u : ι → X.Cut}
    (hx : X.Good s) (h : ∀ i ∈ S, PP s (u i)) : PP s (S.inf u) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.inf_empty]; exact top hx
  | @insert i S _ ih =>
    rw [Finset.inf_insert]
    exact (h i (Finset.mem_insert_self ..)).inf (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem act (h : PP s U) (σ : Site) {x y : Vtx σ.ax}
    (hx : σ.OK s x.face.val) (hy : σ.OK s y.face.val)
    {a : FLbl M σ.ax} (ha : Edge x a y) :
    (X.act σ x y a).map (U ⟨σ,x⟩) ≤ U ⟨σ,y⟩ := by
  obtain ⟨A,B,f,g,hf,hg,e⟩ := h
  rw [e ⟨σ,x⟩ hx, e ⟨σ,y⟩ hy, Hom.map_le]
  intro v hv
  rw [Hom.mem_comap, Hom.mem_range] at hv ⊢
  obtain ⟨u,hu⟩ := hv
  refine ⟨A.act σ x y a u, ?_⟩
  rw [← Hom.comp_apply, ← Hom.comp_apply, hf.act σ hx hy ha, hg.act σ hx hy ha]
  exact congrArg (B.act σ x y a) hu

theorem act_mem (h : PP s U) (σ : Site) {x y : Vtx σ.ax}
    (hx : σ.OK s x.face.val) (hy : σ.OK s y.face.val)
    {a : FLbl M σ.ax} (ha : Edge x a y) {v} (hv : v ∈ U ⟨σ,x⟩) :
    X.act σ x y a v ∈ U ⟨σ,y⟩ :=
  Hom.map_le.mp (h.act σ hx hy ha) hv

end PP

/-! ## Evaluation lemmas

Not simp by default; add as needed. Careful with dependent
rewriting of objects; `change` to exploit definitional equality.
-/

namespace Bundle

variable (w : World)

section
variable (σ τ : Site) (J : Join W σ.ax τ.ax)
  (x y : Vtx σ.ax) (z : Vtx τ.ax) (a : FLbl M σ.ax)

theorem prod_obj : (X.prod Y).obj w = (X.obj w ×ₒ Y.obj w) := rfl

theorem prod_act : (X.prod Y).act σ x y a =
    (X.act σ x y a).prodMap (Y.act σ x y a) := rfl

theorem prod_join : (X.prod Y).join σ τ J x z =
    (X.join σ τ J x z ∘ₒ Obj.fst _ _ ⊗ₕ J.right.id).prod
      (Y.join σ τ J x z ∘ₒ Obj.snd _ _ ⊗ₕ J.right.id) := rfl

theorem pi_obj : (pi A).obj w = C.pi fun i => (A i).obj w := rfl

theorem pi_act : (pi A).act σ x y a =
    Hom.piMap fun i => (A i).act σ x y a := rfl

theorem pi_join : (pi A).join σ τ J x z =
    Hom.pi fun i => (A i).join σ τ J x z ∘ₒ Obj.eval _ i ⊗ₕ J.right.id := rfl

variable {K : C.Obj} {r : Warp}

theorem atom_obj : (atom W K r).obj w = K ⊗ₒ (W w.site.ax).obj (r w.site w.v) := rfl

theorem atom_act : (atom W K r).act σ x y a =
    K.id ⊗ₕ groundAct W (r σ x) (r σ y) a := rfl

theorem atom_join : (atom W K r).join σ τ J x z =
    K.id ⊗ₕ J.push (r σ x) (r τ z) ∘ₒ (Obj.assoc ..).hom := rfl

theorem pull_obj : (X.pull r).obj w = X.obj (r.world w) := rfl

theorem pull_act : (X.pull r).act σ x y a = X.act σ (r σ x) (r σ y) a := rfl

theorem pull_join : (X.pull r).join σ τ J x z = X.join σ τ J (r σ x) (r τ z) := rfl

end

theorem id_apply : X.id w = (X.obj w).id := rfl

theorem fst_apply : X.fst Y w = (X.obj w).fst (Y.obj w) := rfl

theorem snd_apply : X.snd Y w = (X.obj w).snd (Y.obj w) := rfl

theorem inl_apply : X.inl Y w = (X.obj w).inl (Y.obj w) := rfl

theorem inr_apply : X.inr Y w = (X.obj w).inr (Y.obj w) := rfl

theorem eval_apply (i : I) : eval A i w = Obj.eval (fun j => (A j).obj w) i := rfl

theorem single_apply [DecidableEq I] (i : I) :
    single A i w = Obj.single (fun j => (A j).obj w) i := rfl

namespace Map

variable {f : X.Map Y}

theorem pull_apply {r : Warp} : f.pull r w = f (r.world w) := rfl

theorem comp_apply {g : Y.Map Z} : g.comp f w = g w ∘ₒ f w := rfl

theorem prod_apply {g : X.Map Z} : f.prod g w = (f w).prod (g w) := rfl

theorem prodMap_apply {Z' : Bundle W} {g : Z.Map Z'} :
    f.prodMap g w = (f w).prodMap (g w) := rfl

theorem pi_apply {g : ∀ i, X.Map (A i)} : pi g w = Hom.pi fun i => g i w := rfl

theorem piMap_apply {g : ∀ i, (A i).Map (B i)} :
    piMap g w = Hom.piMap fun i => g i w := rfl

theorem map_apply : f.map U w = (f w).map (U w) := rfl
theorem comap_apply : f.comap V w = (f w).comap (V w) := rfl
theorem ker_apply : f.ker w = (f w).ker := rfl
theorem range_apply : f.range w = (f w).range := rfl

end Map

namespace Cut

theorem pull_apply {r : Warp} : U.pull r w = U (r.world w) := rfl
theorem prod_apply : U.prod V w = (U w).prod (V w) := rfl
theorem pi_apply {u : ∀ i, (A i).Cut} : pi u w = Obj.Cut.pi fun i => u i w := rfl

end Cut

end Bundle

end OAI.NumberTheory.BSD.C05.Term
