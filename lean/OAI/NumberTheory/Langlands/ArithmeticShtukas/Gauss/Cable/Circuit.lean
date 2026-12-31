module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Cable.Line

/-!
Transmitting circuits: closure properties for linked matrix families.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open Digit
open AddMonoidHom (fst snd inl inr)

variable {p : ℕ} [Fact p.Prime] {Z : Type*} {T : ℝ}
variable {D E F : Type} [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]

namespace Cable

private lemma fst_apply (x : DLoc p (D × E)) :
    DA.loc p (fst _ _) x = one x := rfl
private lemma snd_apply (x : DLoc p (D × E)) :
    DA.loc p (snd _ _) x = two x := rfl

lemma Whole.join {f : Mat p D E} {g : Mat p D F} (hf : Whole f) (hg : Whole g) :
    Whole (Cable.join f g) :=
  fun _ hx => duo_base.mpr ⟨hf hx,hg hx⟩

variable [Finite D] [PPower p D] [Finite E] [PPower p E] [Finite F] [PPower p F]
variable [ShellAPI] {C : Cable p Z T}

lemma Linked.pair {f : Z → ℝ → Mat p D E} {g : Z → ℝ → Mat p D F}
    (hf : C.Linked f) (hg : C.Linked g) :
    C.Linked (fun z u => join (f z u) (g z u)) := by
  have h1 := impose (fst _ _) ((fst _ _).comp (snd _ _)) hf
    (standard (D × E × F) C) (by
      intro z u _ y hy
      exact ⟨duo 0 (duo y 0),by simpa using hy,one_duo ..,by
        rw [DA.loc_comp,LinearMap.comp_apply,snd_apply,two_duo,fst_apply,one_duo]⟩)
  have h2 := impose (fst _ _) ((snd _ _).comp (snd _ _)) hg h1 (by
    intro z u _ y hy
    refine ⟨duo 0 (duo 0 y),?_⟩
    simp [mem_test,DA.loc_comp,fst_apply,snd_apply,hy])

  apply C.congr h2
  intro z u hu
  ext x
  simp only [mem_test,DA.loc_comp,LinearMap.comp_apply,fst_apply,snd_apply,cableLine]
  have up := line_upper C.time ((hf.whole z hu).join (hg.whole z hu)) (u := u)
  rw [← and_iff_right_of_imp (show x ∈ line T u _ → _ from @up x)]
  rw [mem_line, deep_pair, map_sub, map_sub, join_apply, one_duo, two_duo, and_assoc]
  apply and_congr_right
  intro hx
  rw [and_iff_right (base_pair.mp hx).1]

lemma Linked.comp {f : Z → ℝ → Mat p D E} {g : Z → ℝ → Mat p E F}
    (hg : C.Linked g) (hf : C.Linked f) :
    C.Linked (fun z u => g z u ∘ₗ f z u) := by
  have h1 := impose ((fst _ _).comp (snd _ _)) (fst _ _) hf
    (standard (E × D × F) C) (by
      intro z u _ y hy
      refine ⟨duo y 0, ?_⟩
      simp [DA.loc_comp,fst_apply,snd_apply,hy])
  have h2 := impose (fst _ _) ((snd _ _).comp (snd _ _)) hg h1 (by
    intro z u _ y hy
    refine ⟨duo 0 (duo 0 y),?_⟩
    simp [mem_test,DA.loc_comp,fst_apply,snd_apply,hy])
  apply project_if h2 line_shared

  intro z u hu
  have wf := hf.whole z hu
  have wg := hg.whole z hu
  have ww : Whole (g z u ∘ₗ f z u) := fun _ hx => wg (wf hx)
  ext x
  simp only [right,project,Submodule.mem_map,mem_test,DA.loc_comp,LinearMap.comp_apply,
    fst_apply,snd_apply,cableLine]
  constructor
  · rintro ⟨y,⟨⟨hy,hf'⟩,hg'⟩,rfl⟩
    apply mem_line.mpr
    refine ⟨(base_pair.mp (base_pair.mp hy).2).1,?_⟩
    have := Submodule.add_mem _ hg' (wg.deeply hf')
    rwa [map_sub, sub_add_sub_cancel] at this
  · intro h
    have hbase := line_upper C.time ww h
    obtain ⟨h1,h2⟩ := mem_line.mp h
    refine ⟨duo (f z u (one x)) x, ?_,two_duo ..⟩
    rw [duo_base, one_duo, two_duo, sub_self]
    exact ⟨⟨⟨wf h1,hbase⟩,Submodule.zero_mem _⟩, h2⟩

lemma Linked.add {f g : Z → ℝ → Mat p D E} (hf : C.Linked f) (hg : C.Linked g) :
    C.Linked (fun z u => f z u + g z u) := by
  have w : Whole (one + two : Mat p (E × E) E) :=
    fun _ hx => Submodule.add_mem _ (base_pair.mp hx).1 (base_pair.mp hx).2
  refine ((C.const w).comp (hf.pair hg)).congr ?_
  intro z u _
  ext x
  simp [join_apply]

lemma Linked.sum {ι : Type*} (s : Finset ι) {f : ι → Z → ℝ → Mat p D E}
    (h : ∀ i, C.Linked (f i)) :
    C.Linked (fun z u => ∑ i ∈ s, f i z u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact C.const whole_zero
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

variable (p D) in
def scale (r : AinfC p) : Mat p D D := r • LinearMap.id

lemma Linked.pow {r : Z → ℝ → AinfC p}
    (h : C.Linked (fun z u => scale p D (r z u))) (n : ℕ) :
    C.Linked (fun z u => scale p D (r z u ^ n)) := by
  induction n with
  | zero =>
    simp only [scale,pow_zero,one_smul]
    exact C.const whole_id
  | succ n ih =>
    refine (ih.comp h).congr ?_
    intro z u _
    ext
    simp [scale,pow_succ,mul_smul]

variable (T) in
def imprint (f : Z → ℝ → Mat p D E) (z : Z) : DShell p E :=
  fun u => (base p D).map (f z u) ⊔ deep p E T u

omit [ShellAPI] in
lemma Linked.print {f : Z → ℝ → Mat p D E} (hf : C.Linked f)
    {Y : Z → DShell p E}
    (hc : Shared Y)
    (h : ∀ z, Set.EqOn (imprint T f z) (Y z) (slit p)) : C.Good Y := by
  apply project_out hf _ hc
  intro z
  refine Set.EqOn.trans ?_ (h z)
  intro u _
  ext x
  simp only [right,project,Submodule.mem_map,cableLine,mem_line,snd_apply,
    imprint,Submodule.mem_sup]

  constructor
  · rintro ⟨y,⟨hy,hz⟩,rfl⟩
    exact ⟨_,⟨_,hy,rfl⟩,_,hz,add_sub_cancel ..⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,t,ht,rfl⟩
    refine ⟨duo y _,?_,two_duo ..⟩
    rw [one_duo,two_duo,add_sub_cancel_left]
    exact ⟨hy,ht⟩

/-! One polynomial column on a cyclic free input. -/
section Column

abbrev Cell (p m : ℕ) := ZMod (p ^ m)
variable {m : ℕ}

variable (p m) in
def seed := inc p _ (DA.ι p (1 : Cell p m))

variable (p m) in
omit [ShellAPI] in
lemma cell_mem (x : DLoc p (Cell p m)) :
    x ∈ base p _ ↔ ∃ a : AinfC p, a • seed p m = x := by
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨a,rfl⟩ := DA.cyclic_surjective p (p ^ m) y
    exact ⟨a,(map_smul (inc p _) a _).symm⟩
  · rintro ⟨a,rfl⟩; exact Submodule.smul_mem _ _ ⟨_,rfl⟩

def driverHom (h : ∀ x : DA p D, p ^ m • x = 0) (x : DA p D) :
    Cell p m →+ DA p D :=
  (ZMod.lift _) ⟨zmultiplesHom _ x, by
    change ((p ^ m : ℕ) : ℤ) • x = 0
    rw [natCast_zsmul, h]⟩

def driver (h : ∀ x : DA p D, p ^ m • x = 0) (x : DA p D) : Mat p (Cell p m) D :=
  locMap (DA.extend p (driverHom h x))

omit [ShellAPI] [Finite D] [PPower p D] in
lemma driver_seed (h : ∀ x : DA p D, p ^ m • x = 0) (x : DA p D) :
    driver h x (seed p m) = inc p _ x := by
  rw [driver, seed, locMap_inc, DA.extend_ι,driverHom,← Int.cast_one (R := Cell p m), ZMod.lift_coe]
  simp

lemma drive (h : ∀ x : DA p D, p ^ m • x = 0) {r : Z → ℝ → AinfC p}
    (hr : C.Linked (fun z u => scale p (Cell p m) (r z u)))
    (s : Finset ℕ) {c : ℕ → ℝ → DA p D} (hc : ∀ i, StepOn (c i) (slit p)) :
    ∃ f, C.Linked f ∧
      ∀ z u, f z u (seed p m) = inc p _ (∑ i ∈ s, (r z u)^i • c i u) := by
  have hc' (i) : C.Linked (fun _ u => driver h (c i u)) :=
    C.fixed ((hc i).map (driver h)) (fun _ _ => whole_map _)
  refine ⟨_,Linked.sum s (fun i => (hc' i).comp (hr.pow i)),?_⟩
  intro z u
  rw [LinearMap.sum_apply,map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [LinearMap.comp_apply,scale,LinearMap.smul_apply,LinearMap.id_apply,map_smul,
    driver_seed,map_smul]

variable {ι : Type} [Fintype ι]

open Pi (evalAddMonoidHom)

def bank (f : ι → Mat p (Cell p m) D) : Mat p (ι → Cell p m) D :=
  ∑ i, f i ∘ₗ DA.loc p (evalAddMonoidHom _ i)

omit [ShellAPI] [Finite D] [PPower p D] in
lemma bank_map (f : ι → Mat p (Cell p m) D) :
    (base p _).map (bank f) =
      Submodule.span (AinfC p) (Set.range (fun i => f i (seed p m))) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [bank,LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i _
    have y := whole_loc p (evalAddMonoidHom _ i) hx
    obtain ⟨a,e⟩ := (cell_mem p m _).mp y
    rw [LinearMap.comp_apply, ← e, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    let bj : ι → Cell p m := Pi.single j 1
    refine ⟨inc p _ (DA.ι p bj), ⟨_,rfl⟩,?_⟩
    rw [bank, LinearMap.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [LinearMap.comp_apply, DA.loc_inc, DA.map_ι]
      simp [bj,seed]
    · intro i _ hij
      rw [LinearMap.comp_apply, DA.loc_inc, DA.map_ι]
      simp [bj,hij]

lemma link_bank {f : ι → Z → ℝ → Mat p (Cell p m) D} (h : ∀ i, C.Linked (f i)) :
    C.Linked (fun z u => bank (fun i => f i z u)) := by
  unfold bank
  apply Linked.sum
  intro j
  have cj := C.const (whole_loc p (evalAddMonoidHom (fun _ : ι => Cell p m) j))
  exact (h j).comp cj

/-- Cable transmission of polynomial images. Given a family of one-cell
matrices (varying scalar) transmitting in all cyclic thicknesses, the same
holds for images of arbitrary systems polynomial in this scalar, provided
colength does not jump. -/
lemma polynomial {r : Z → ℝ → AinfC p}
    (hr : ∀ m : ℕ, 0 < m → C.Linked (fun z u => scale p (Cell p m) (r z u)))
    (s : Finset ℕ) {c : ι → ℕ → ℝ → DA p D} (hc : ∀ j i, StepOn (c j i) (slit p))
    {X : Z → DShell p D} (hx : Shared X)
    (gen : ∀ z u, u ∈ slit p →
      X z u = Submodule.span (AinfC p)
        (Set.range (fun j => inc p _ (∑ i ∈ s, (r z u)^i • c j i u))) ⊔ deep p D T u) :
    C.Good X := by
  obtain ⟨m,hm⟩ := PPower.exists_kill (p := p) (D := DA p D)
  have hm' := fun x => PPower.kill_mono (Nat.le_succ _) (hm x)
  choose f hf e using (fun j => drive hm' (hr _ m.succ_pos) s (hc j))
  have g := link_bank hf
  apply g.print hx
  intro z u hu
  rw [imprint,bank_map,gen z u hu]
  simp_rw [e]

end Column
end Cable
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
