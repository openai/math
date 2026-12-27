module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.ComplexDR
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Holo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Unit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Trunc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pre.Sub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Cohomology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dolbeault

/-!
# Holomorphic to smooth complex, Hodge filtration
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.Scene

open Filter Topology Function

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (C : Scene X) (D : Scene Y)
variable {x : X} {p q : ℤ} {f : X → Y} {a : C.Form}

lemma sub_F (p : ℤ) :
    C.pre.IsSub (fun a x => C.Good a x ∧ ∀ᶠ y in 𝓝 x, (C.J y).High p (a y)) where
  good h := h.1
  eventually h := h.1.eventually.and (eventually_eventually_nhds.mpr h.2)
  nul e :=
    let h := C.pre_null.mp e
    ⟨C.good_zero.congr h.symm, h.mono fun _ hy => hy.symm ▸ Tint.high_zero _ _⟩
  add h k := ⟨h.1.add k.1, (h.2.and k.2).mono fun _ l => l.1.add l.2⟩
  neg h := ⟨h.1.neg,h.2.mono fun _ l => l.neg⟩
  part h i := ⟨h.1.part i,h.2.mono fun _ l => (C.J _).bi.total_high l i⟩
  d h := ⟨h.1.d, (h.1.eventually.and (eventually_eventually_nhds.mpr h.2)).mono
    fun _ l => l.1.d_high l.2⟩

lemma sub_hol : C.pre.IsSub C.Holo where
  good h := h.good
  eventually h := h.eventually
  nul e := C.holo_zero.congr (C.pre_null.mp e).symm
  add := Holo.add
  neg := Holo.neg
  part := Holo.part
  d := Holo.d

/-- Hodge filtration (left degree ≥ p). -/
def F (p : ℤ) : C.deRham.Sub := (C.sub_F p).sub

/-- Holomorphic de Rham complex. -/
def hol : C.deRham.Sub := C.sub_hol.sub

lemma germ_mem_F (ha : C.Good a x) :
    C.germ x a ∈ C.F p x ↔ ∀ᶠ y in 𝓝 x, (C.J y).High p (a y) :=
  ((C.sub_F p).germ_mem ha).trans (and_iff_right ha)

lemma germ_mem_hol (ha : C.Good a x) :
    C.germ x a ∈ C.hol x ↔ C.Holo a x :=
  C.sub_hol.germ_mem ha

lemma exists_germ_F {z} (h : z ∈ C.F p x) :
    ∃ a, C.Good a x ∧ (∀ᶠ y in 𝓝 x, (C.J y).High p (a y)) ∧ C.germ x a = z := by
  obtain ⟨a,⟨ha,h⟩,e⟩ := (C.sub_F p).exists_germ h
  exact ⟨_,ha,h,e⟩

lemma exists_germ_hol {z} (h : z ∈ C.hol x) :
    ∃ a, C.Holo a x ∧ C.germ x a = z :=
  C.sub_hol.exists_germ h

instance (p) : (C.F p).Linear ℂ :=
  (C.sub_F p).linear_iff.mpr fun r _ _ h => ⟨h.1.smul r,h.2.mono fun _ l => l.smul _⟩

instance : C.hol.Linear ℂ :=
  C.sub_hol.linear_iff.mpr fun _ _ _ h => h.smul _

lemma F_anti : Antitone C.F :=
  fun _ _ h => (C.sub_F _).mono (C.sub_F _) fun _ _ ha =>
    ⟨ha.1,ha.2.mono fun _ l => l.mono h⟩

lemma F_top (h : p ≤ 0) : C.F p = ⊤ := by
  apply top_unique
  exact (C.pre.sub_le_iff).mpr fun _ _ ha _ => (C.germ_mem_F ha).mpr
    (.of_forall fun y => (C.J y).leftTint.high_of_nonpos h _)

lemma F_bot (h : ∀ x, C.cdim x < p) : C.F p = ⊥ := by
  apply bot_unique
  exact ((C.sub_F p).le_iff _).mpr fun _ _ ha =>
    (C.germ_eq_zero ha.1).mpr (ha.2.mono fun y l => (C.J y).zero_of_high l (h y))

lemma F_eventually_bot : ∀ᶠ p in Filter.atTop, C.F p = ⊥ := by
  obtain ⟨n,h⟩ := C.cdim_bound
  filter_upwards [eventually_gt_atTop (n : ℤ)] with i hi
  exact C.F_bot fun x => lt_of_le_of_lt (by exact_mod_cast h x) hi

lemma F_pull (hf : C.Hol D f) (p) :
    (C.deRhamPull D.toStage hf.smooth).Maps (D.F p) (C.F p) := by
  intro x z hz
  have ht := hf x
  obtain ⟨a,ha,h,rfl⟩ := D.exists_germ_F hz
  rw [C.deRhamPull_germ D.toStage hf.smooth ha,C.germ_mem_F (ha.pull (hf.smooth x))]
  exact (ht.continuousAt.eventually h).mono fun y l => (hf y).high_pull l

lemma hol_pull (hf : C.Hol D f) :
    (C.deRhamPull D.toStage hf.smooth).Maps D.hol C.hol := by
  intro x z hz
  obtain ⟨a,ha,rfl⟩ := D.exists_germ_hol hz
  rw [C.deRhamPull_germ D.toStage hf.smooth ha.good]
  exact C.sub_hol.mem (ha.pull (hf x))

lemma F_cup (p q) : C.deRhamCup.Maps (C.F p) (C.F q) (C.F (p+q)) := by
  intro x z hz w hw
  obtain ⟨a,ha,h,rfl⟩ := C.exists_germ_F hz
  obtain ⟨b,hb,k,rfl⟩ := C.exists_germ_F hw
  rw [C.deRhamCup_germ ha hb,C.germ_mem_F (ha.mul hb)]
  exact (h.and k).mono fun _ l => l.1.mul l.2

lemma F_cup' (p x a) {b} (hb : b ∈ C.F p x) :
    C.deRhamCup x a b ∈ C.F p x := by
  simpa using C.F_cup 0 p x a (by rw [C.F_top le_rfl]; trivial) b hb

lemma hol_cup : C.deRhamCup.Maps C.hol C.hol C.hol := by
  intro x z hz w hw
  obtain ⟨a,ha,rfl⟩ := C.exists_germ_hol hz
  obtain ⟨b,hb,rfl⟩ := C.exists_germ_hol hw
  rw [C.deRhamCup_germ ha.good hb.good]
  exact C.sub_hol.mem (ha.mul hb)

lemma hol_unit (x a) : C.deRhamUnit x a ∈ C.hol x := by
  rw [C.deRhamUnit_germ]
  exact C.sub_hol.mem (C.holo_one.smul _)

end BSD.Plate.Scene
namespace BSD.Plate.Stage

open Filter Topology

variable {X : Type} [TopologicalSpace X]

lemma germ_mem_tail (M : Stage X) {x p a} (ha : M.Good a x) :
    M.germ x a ∈ M.deRham.tail p x ↔ ∀ᶠ y in 𝓝 x, Blade.total.High p (a y) := by
  constructor
  · intro h
    filter_upwards [ha.eventually,ha.germ.tail h] with y hy h
    intro i hi
    have e := DG.mem_tail.mp h i hi
    rw [M.part_germ hy, M.germ_eq_zero (hy.part _)] at e
    exact e.eq
  · intro h
    rw [Sheaf.tail_apply,DG.mem_tail]
    intro i hi
    rw [M.part_germ ha, M.germ_eq_zero (ha.part _)]
    exact h.mono fun _ k => k i hi

end BSD.Plate.Stage
namespace BSD.Plate.Scene

open Function

variable {X : Type} [TopologicalSpace X] (C : Scene X)

lemma F_le_tail (p) : C.F p ≤ C.deRham.tail p := by
  intro x z h
  obtain ⟨a,ha,l,rfl⟩ := C.exists_germ_F h
  exact (C.germ_mem_tail ha).mpr (l.mono fun _ k => (C.J _).bi.high_total k)

lemma hol_mem_F {p x z} (h : z ∈ C.hol x) :
    z ∈ C.F p x ↔ z ∈ C.deRham.tail p x := by
  obtain ⟨a,ha,rfl⟩ := C.exists_germ_hol h
  rw [C.germ_mem_F ha.good,C.germ_mem_tail ha.good]
  exact Filter.eventually_congr (ha.eventually.mono fun _ l => l.high_iff)

lemma hol_inf_F (p) : C.hol ⊓ C.F p = C.hol ⊓ C.deRham.tail p := by
  apply le_antisymm (inf_le_inf_left _ (C.F_le_tail p))
  intro x z hz
  exact ⟨hz.1,(C.hol_mem_F hz.1).mpr hz.2⟩

lemma hol_comap_F (p) : (C.F p).comap C.hol.ι = C.hol.sheaf.tail p := by
  rw [← Sheaf.Sub.comap_ι_tail]
  exact le_antisymm (fun _ z h => (C.hol_mem_F z.2).mp h)
    (fun _ z h => (C.hol_mem_F z.2).mpr h)

lemma hol_high_compare {p x a} (ha : a ∈ C.F p x)
    (hd : (C.deRham.stalk x).d a ∈ C.hol x) :
    ∃ b ∈ C.F p x, a - (C.deRham.stalk x).d b ∈ C.hol x := by
  obtain ⟨α,hα,h,rfl⟩ := C.exists_germ_F ha
  rw [C.d_germ hα,C.germ_mem_hol hα.d] at hd
  obtain ⟨β,hβ,h,k⟩ := hα.high_compare h hd
  refine ⟨C.germ x β,(C.germ_mem_F hβ).mpr (.of_forall h.apply),?_⟩
  rw [C.d_germ hβ]
  exact C.pre.germ_sub hα hβ.d ▸ C.sub_hol.mem k

private lemma criterion {A B : DG} (f : A.Hom B) (S : B → Prop) (i : Injective f)
    (mem : ∀ x, S (f x))
    (lift : ∀ y, S y → ∃ x, f x = y)
    (key : ∀ y, S (B.d y) → ∃ z, S (y - B.d z)) :
    f.QI := by
  rw [DG.Hom.qi_iff,DG.Hom.H_injective_iff,DG.Hom.H_surjective_iff]
  constructor
  · rintro x _ ⟨y,e⟩
    obtain ⟨z,h⟩ := key y (e.symm ▸ mem x)
    obtain ⟨u,k⟩ := lift _ h
    exact ⟨u,i (by rw [← f.d_apply₀,k,map_sub,DG.d_d,sub_zero,e])⟩
  · intro y hy
    obtain ⟨z,h⟩ := key y (by rw [hy.eq,← map_zero f]; exact mem _)
    obtain ⟨x,k⟩ := lift _ h
    exact ⟨x,f.cycle_of i (by rw [k]; exact hy.sub (B.cycle_d z)),
      z,by rw [k,sub_sub_cancel]⟩

lemma hol_qi : C.hol.ι.QI := by
  intro x
  refine criterion _ (· ∈ C.hol x) Subtype.val_injective (fun a => a.2)
    (fun y h => ⟨⟨y,h⟩,rfl⟩) ?_
  intro y h
  have hy : y ∈ C.F 0 x := by rw [C.F_top le_rfl]; trivial
  obtain ⟨z,_,m⟩ := C.hol_high_compare hy h
  exact ⟨z,m⟩

lemma hol_filtered_qi_aux {p} {A : Sheaf X} (u : A.Hom (C.F p).sheaf)
    (i : u.Injective) (m : ∀ x a, (u x a).val ∈ C.hol x)
    (l : ∀ x y, y ∈ C.F p x → y ∈ C.hol x → ∃ a, (u x a).val = y) :
    u.QI := by
  intro x
  refine criterion _ (fun y => y.val ∈ C.hol x) (i x) (m x) ?_ ?_
  · intro y hy
    obtain ⟨a,e⟩ := l x y.val y.2 hy
    exact ⟨a, Subtype.ext e⟩
  · intro y hy
    obtain ⟨z,hz,h⟩ := C.hol_high_compare y.2 hy
    exact ⟨⟨z,hz⟩,h⟩

lemma hol_filtered_qi (p) :
    (Sheaf.Sub.inclusion (inf_le_right : C.hol ⊓ C.F p ≤ C.F p)).QI :=
  C.hol_filtered_qi_aux _
    (fun _ _ _ e => Subtype.ext (congrArg (·.val) e))
    (fun _ a => a.2.1)
    (fun _ y hy k => ⟨⟨y,⟨k,hy⟩⟩,rfl⟩)

lemma hol_maps_tail (p) :
    C.hol.ι.Maps (C.hol.sheaf.tail p) (C.F p) := by
  rw [← C.hol_comap_F]
  exact fun _ _ h => h

lemma hol_tail_qi (p) :
    (C.hol.ι.subMap _ _ (C.hol_maps_tail p)).QI := by
  apply C.hol_filtered_qi_aux
  · intro x _ _ e
    exact Subtype.ext (Subtype.ext (congrArg (·.val) e))
  · intro x a
    exact a.val.property
  · intro x y hy k
    have h : (⟨y,k⟩ : C.hol.sheaf.stalk x) ∈ C.hol.sheaf.tail p x := by
      rw [← C.hol_comap_F]
      exact hy
    exact ⟨⟨_,h⟩,rfl⟩

lemma dRToΓ_mem_F {p a} : C.dRToΓ a ∈ (C.F p).Γ ↔ a ∈ C.dRF p := by
  rw [Sheaf.Sub.mem_Γ,C.mem_dRF,C.high_iff_forall]
  simp_rw [Stage.dRToΓ_apply,C.germ_mem_F (C.dR_good _ _)]
  exact ⟨fun h x => (h x).self_of_nhds, fun h _ => .of_forall h⟩

lemma dRToΓ_mem_hol {a} : C.dRToΓ a ∈ C.hol.Γ ↔ ∀ x, C.Holo a.val x := by
  rw [Sheaf.Sub.mem_Γ]
  simp_rw [Stage.dRToΓ_apply,C.germ_mem_hol (C.dR_good _ _)]

def dRFToΓ (p) : (C.dRF p).dg.Hom (C.F p).sheaf.Γ :=
  Sheaf.Γ.lift (fun x =>
    ((C.deRham.eval x).comp C.dRToΓ).restrict _ (C.F p x) (fun _ ha =>
      Sheaf.Sub.mem_Γ.mp (C.dRToΓ_mem_F.mpr ha) x))
    (fun a x => (C.dRToΓ a.val).good x)

lemma dRFToΓ_apply (p a x) :
    (C.dRFToΓ p a x).val = C.germ x a.val.val := rfl

lemma dRFToΓ_ι (p a) :
    (C.F p).ι.Γ (C.dRFToΓ p a) = C.dRToΓ a.val := rfl

lemma dRFToΓ_linear (p) : (C.dRFToΓ p).Linear ℂ :=
  fun c a => Sheaf.Γ.ext fun x => Subtype.ext (C.pre.germ_smul (C.dR_good a.val x) c)

lemma dRFToΓ_bijective (p) : Bijective (C.dRFToΓ p) := by
  constructor
  · intro a b e
    exact Subtype.ext (C.dRToΓ_bijective.1 (congrArg (C.F p).ι.Γ e))
  · intro y
    obtain ⟨a,e⟩ := C.dRToΓ_bijective.2 ((C.F p).ι.Γ y)
    have ha : a ∈ C.dRF p := by
      rw [← C.dRToΓ_mem_F,e,Sheaf.Sub.mem_Γ]
      exact fun x => (y x).2
    exact ⟨⟨a,ha⟩, Sheaf.Γ.ext fun x => Subtype.ext (congrArg (· x) e)⟩

end BSD.Plate.Scene

end OAI.NumberTheory.BirchSwinnertonDyer
