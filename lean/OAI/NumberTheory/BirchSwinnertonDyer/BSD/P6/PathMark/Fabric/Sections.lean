module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Exact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Good

/-!
# Affine sections

Basic affine calculus and patching via scaled sections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark.Fabric

scoped instance : GoodBase ℚ := .of_field (algebraMap ℚ ℂ)

variable {X : QP ℚ} {F G H : Fabric X} {x : X.space.All} {c : X.space.AffChart}

theorem noeth (X : QP ℚ) (c : X.space.AffChart) : IsNoetherianRing c.S :=
  have := c.goodBase
  GoodBase.noeth c.S

/-- Sections on an affine chart, represented by extending by zero. -/
structure Sect (F : Fabric X) (c : X.space.AffChart) where
  val : F.Raw
  valid {x : X.space.All} : x ∈ c.region → F.Valid val x
  out {x : X.space.All} : x ∉ c.region → val x = 0

namespace Sect

theorem val_injective : Function.Injective (val (F := F) (c := c)) := by
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl

theorem ext {s t : F.Sect c} (h : ∀ x ∈ c.region, s.val x = t.val x) : s = t := by
  refine val_injective (funext fun x ↦ ?_)
  by_cases hx : x ∈ c.region
  · exact h x hx
  · rw [s.out hx,t.out hx]

instance : Zero (F.Sect c) := ⟨⟨0,fun _ ↦ F.zero _,fun _ ↦ rfl⟩⟩

instance : Add (F.Sect c) := ⟨fun s t ↦
  ⟨s.val+t.val,fun hx ↦ F.add (s.valid hx) (t.valid hx),
    fun hx ↦ by rw [Pi.add_apply,s.out hx,t.out hx,add_zero]⟩⟩

instance : Neg (F.Sect c) := ⟨fun s ↦
  ⟨-s.val,fun hx ↦ F.neg (s.valid hx),fun hx ↦ by rw [Pi.neg_apply,s.out hx,neg_zero]⟩⟩

@[simp] theorem val_zero : (0 : F.Sect c).val = 0 := rfl
@[simp] theorem val_add (s t : F.Sect c) : (s+t).val = s.val+t.val := rfl
@[simp] theorem val_neg (s : F.Sect c) : (-s).val = -s.val := rfl

instance : AddCommGroup (F.Sect c) where
  add_assoc _ _ _ := val_injective (add_assoc _ _ _)
  zero_add _ := val_injective (zero_add _)
  add_zero _ := val_injective (add_zero _)
  neg_add_cancel _ := val_injective (neg_add_cancel _)
  add_comm _ _ := val_injective (add_comm _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem val_sub (s t : F.Sect c) : (s-t).val = s.val-t.val := by
  rw [sub_eq_add_neg,val_add,val_neg,←sub_eq_add_neg]

@[simp] theorem val_sum {ι : Type*} (s : Finset ι) (v : ι → F.Sect c) :
    (∑ i ∈ s, v i).val = ∑ i ∈ s, (v i).val :=
  map_sum (⟨⟨val,rfl⟩,fun _ _ ↦ rfl⟩ : F.Sect c →+ F.Raw) v s

instance : SMul c.S (F.Sect c) := ⟨fun a s ↦
  ⟨c.value a • s.val,fun hx ↦ F.smul (c.algAt hx a) (s.valid hx),
    fun hx ↦ by rw [Pi.smul_apply',s.out hx,smul_zero]⟩⟩

@[simp] theorem val_smul (a : c.S) (s : F.Sect c) :
    (a • s).val = c.value a • s.val := rfl

instance : Module c.S (F.Sect c) where
  one_smul _ := ext fun x hx ↦ by rw [val_smul,Pi.smul_apply',c.value_one hx,one_smul]
  mul_smul _ _ _ := val_injective (by simp only [val_smul,c.value_mul,mul_smul])
  smul_zero _ := val_injective (smul_zero _)
  smul_add _ _ _ := val_injective (smul_add _ _ _)
  add_smul _ _ _ := val_injective (by simp only [val_smul,c.value_add,val_add,add_smul])
  zero_smul _ := val_injective (by simp only [val_smul,c.value_zero,zero_smul,val_zero])

def eval (hx : x ∈ c.region) : F.Sect c →ₛₗ[c.lift hx] F.fiber x where
  toFun s := s.val x
  map_add' _ _ := rfl
  map_smul' _ _ := by rw [val_smul,Pi.smul_apply',c.value_eq hx]

end Sect

/-- Valid on a region. -/
def On (F : Fabric X) (U : Set X.space.All) (v : F.Raw) : Prop :=
  ∀ ⦃x⦄, x ∈ U → F.Valid v x

theorem Sect.on (s : F.Sect c) : F.On c.region s.val := fun _ ↦ s.valid

open Classical in
/-- Cut field to region. -/
def cut (c : X.space.AffChart) {v} (h : F.On c.region v) : F.Sect c where
  val x := if x ∈ c.region then v x else 0
  valid hx := F.cong (h hx) ((c.region_mem hx).mono fun _ k ↦ (_root_.ite_eq_left k).symm)
  out hx := _root_.ite_eq_right hx

theorem cut_val {v} (h : F.On c.region v) (hx : x ∈ c.region) :
    (cut c h).val x = v x := _root_.ite_eq_left hx

def Hom.sect (f : F ⟶ G) (c : X.space.AffChart) : F.Sect c →ₗ[c.S] G.Sect c where
  toFun s := ⟨f.act s.val,fun h ↦ f.valid (s.valid h),fun h ↦ f.act_zero (s.out h)⟩
  map_add' _ _ := Sect.val_injective (map_add f.act _ _)
  map_smul' _ _ := Sect.val_injective (map_smul f.act _ _)

@[simp] theorem val_sect (f : F ⟶ G) (s : F.Sect c) :
    (f.sect c s).val = f.act s.val := rfl

/-- Bump by a chart function around any point. -/
theorem bump (hx : x ∈ c.region) {P : X.space.All → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ a : c.S, c.value a x ≠ 0 ∧ ∀ y, c.value a y ≠ 0 → P y := by
  obtain ⟨a,ha,k⟩ := c.exists_away_region hx h
  exact ⟨a,(c.mem_region_away _ _).mp ha,fun y hy ↦ k y ((c.mem_region_away _ _).mpr hy)⟩

theorem denom (hx : x ∈ c.region) {f} (hf : AlgAt f x) :
    ∃ a b : c.S, c.value a x ≠ 0 ∧ c.value a * f = c.value b := by
  obtain ⟨s,t,hs,e⟩ := hf.exists_away c hx
  obtain ⟨n,b,hb⟩ := c.extend_away s t
  refine ⟨s^(n+1), s*b, ?_, ?_⟩
  · rw [c.value_pow hx]; exact pow_ne_zero _ ((c.mem_region_away _ _).mp hs)
  · funext y
    rw [pow_succ', c.value_mul,c.value_mul,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,mul_assoc]
    by_cases hy : c.value s y = 0
    · simp [hy]
    · have k := (c.mem_region_away _ _).mpr hy
      rw [c.value_pow (AffChart.region_mono (c.away_le _) k),e k, ←hb y k]
      ring

/-- Locally in a module of sections: some nonvanishing multiplier lands in the module. -/
def Absorb (M : Submodule c.S (F.Sect c)) (x : X.space.All) (v : F.Raw) : Prop :=
  ∃ a : c.S, c.value a x ≠ 0 ∧ ∃ s ∈ M, s.val = c.value a • v

namespace Absorb

variable {M N : Submodule c.S (F.Sect c)} {v w : F.Raw}

theorem region (h : Absorb M x v) : x ∈ c.region :=
  have ⟨_,k,_⟩ := h
  by_contra fun hx ↦ k (c.value_out hx _)

theorem mono (h : Absorb M x v) (k : M ≤ N) : Absorb N x v :=
  have ⟨a,k',s,m,e⟩ := h
  ⟨a,k',s,k m,e⟩

theorem cong (h : Absorb M x v) (e : ∀ᶠ y in 𝓝 x, v y = w y) : Absorb M x w := by
  obtain ⟨b,hb,t⟩ := bump h.region e
  obtain ⟨a,ha,s,m,r⟩ := h
  refine ⟨b*a,by rw [c.value_mul]; exact mul_ne_zero hb ha, _, M.smul_mem b m, ?_⟩
  rw [Sect.val_smul,r,c.value_mul,mul_smul]
  funext y
  by_cases k : c.value b y = 0
  · simp [Pi.smul_apply', k]
  · simp only [Pi.smul_apply', t y k]

theorem of_mem {s : F.Sect c} (hs : s ∈ M) (hx : x ∈ c.region) : Absorb M x s.val :=
  ⟨1,by rw [c.value_one hx]; exact one_ne_zero,_,M.smul_mem 1 hs,rfl⟩

theorem zero (hx : x ∈ c.region) : Absorb M x 0 :=
  of_mem (M.zero_mem) hx

theorem add (h : Absorb M x v) (k : Absorb M x w) : Absorb M x (v+w) := by
  obtain ⟨a,ha,s,m,e⟩ := h
  obtain ⟨b,hb,t,n,r⟩ := k
  refine ⟨a*b,by rw [c.value_mul]; exact mul_ne_zero ha hb,
    _,M.add_mem (M.smul_mem b m) (M.smul_mem a n),?_⟩
  rw [Sect.val_add,Sect.val_smul,Sect.val_smul,e,r,smul_comm,c.value_mul,smul_add,
    mul_smul,mul_smul]

theorem smul (h : Absorb M x v) {f} (hf : AlgAt f x) : Absorb M x (f • v) := by
  obtain ⟨b,d,hb,r⟩ := denom h.region hf
  obtain ⟨a,ha,s,m,e⟩ := h
  refine ⟨a*b,by rw [c.value_mul]; exact mul_ne_zero ha hb, _, M.smul_mem d m, ?_⟩
  rw [Sect.val_smul,e,←r,smul_comm,c.value_mul,mul_smul,mul_smul]

theorem of_generates {ι : Type} [Fintype ι] {s : ι → F.Raw} (hs : F.GeneratesAt s x)
    (hx : x ∈ c.region) (h : ∀ i, Absorb M x (s i)) (hv : F.Valid v x) : Absorb M x v := by
  obtain ⟨a,ha,e⟩ := hs.spans hv
  have k : Absorb M x (∑ i, a i • s i) :=
    Finset.sum_induction _ (Absorb M x) (fun _ _ ↦ add) (zero hx) (fun i _ ↦ (h i).smul (ha i))
  exact k.cong (by simpa)

theorem mem {s : F.Sect c} (h : ∀ x ∈ c.region, Absorb M x s.val) : s ∈ M := by
  suffices (1 : c.S) • s ∈ M by simpa
  refine c.one_of_local (fun a ↦ a • s ∈ M) (by simp)
    (fun m n ↦ by rw [add_smul]; exact M.add_mem m n)
    (fun a _ m ↦ by rw [mul_smul]; exact M.smul_mem a m) ?_
  intro x hx
  obtain ⟨a,ha,t,m,e⟩ := h x hx
  exact ⟨a,(show t = a • s from Sect.val_injective e) ▸ m,ha⟩

theorem top (h : ∀ x ∈ c.region, ∀ v, F.Valid v x → Absorb M x v) : M = ⊤ :=
  eq_top_iff.mpr fun s _ ↦ mem (fun x hx ↦ h x hx _ (s.valid hx))

theorem event (h : Absorb M x v) : ∀ᶠ y in 𝓝 x, Absorb M y v := by
  have hx := h.region
  obtain ⟨a,ha,k⟩ := h
  exact ((c.algAt hx a).eventually_ne ha).mono fun _ hy ↦ ⟨a,hy,k⟩

theorem map (h : Absorb M x v) (f : F ⟶ G) :
    Absorb (M.map (f.sect c)) x (f.act v) := by
  obtain ⟨a,ha,s,m,e⟩ := h
  exact ⟨a,ha,_,⟨s,m,rfl⟩,by rw [val_sect,e,map_smul]⟩

theorem repr (h : Absorb M x v) :
    ∃ s ∈ M, ∃ a, AlgAt a x ∧ ∀ᶠ y in 𝓝 x, a y • s.val y = v y := by
  have hx := h.region
  obtain ⟨a,ha,s,m,e⟩ := h
  exact ⟨s,m,_,(c.algAt hx a).inv ha, ((c.algAt hx a).eventually_ne ha).mono
    fun _ hy ↦ by rw [e,Pi.inv_apply,Pi.smul_apply', inv_smul_smul₀ hy]⟩

end Absorb

variable {ι : Type} [Fintype ι] {s : ι → F.Sect c}

theorem span_of_generates (h : ∀ x ∈ c.region, F.GeneratesAt (fun i ↦ (s i).val) x) :
    Submodule.span c.S (Set.range s) = ⊤ :=
  Absorb.top fun x hx _ ↦ Absorb.of_generates (h x hx) hx
    (fun i ↦ .of_mem (Submodule.subset_span (Set.mem_range_self i)) hx)

theorem generates_of_absorb (hx : x ∈ c.region)
    (h : ∀ v, F.Valid v x → Absorb (Submodule.span c.S (Set.range s)) x v) :
    F.GeneratesAt (fun i ↦ (s i).val) x where
  valid i := (s i).valid hx
  spans {_} hv := by
    obtain ⟨t,m,a,ha,e⟩ := (h _ hv).repr
    obtain ⟨b,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp m
    exact ⟨fun i ↦ a * c.value (b i),fun i ↦ ha.mul (c.algAt hx _),
      by simpa [Finset.smul_sum,mul_smul] using e⟩

theorem expansion {s : ι → F.Raw}
    (h : ∀ x ∈ c.region, F.GeneratesAt s x) {v} (hv : F.On c.region v) :
    ∃ a : ι → c.S, ∀ x ∈ c.region, ∑ i, c.value (a i) x • s i x = v x := by
  have hs i : F.On c.region (s i) := fun _ hx ↦ (h _ hx).valid i
  let t i := cut c (hs i)
  have m : cut c hv ∈ Submodule.span c.S (Set.range t) := by
    rw [span_of_generates]
    · trivial
    exact fun x hx ↦ (h x hx).congr fun i ↦ (c.region_mem hx).mono fun _ hy ↦ (cut_val _ hy).symm
  obtain ⟨a,e⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp m
  exact ⟨a,fun x hx ↦ by
    simpa [t,cut_val _ hx] using congrArg (fun z ↦ z.val x) e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric
