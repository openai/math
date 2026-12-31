module

public import OAI.NumberTheory.Langlands.BlochKato.Descent.Euler
public import OAI.NumberTheory.Langlands.BlochKato.Section.Paste

/-!
# Continuity for finitary changes in a twist lattice

These estimates are stated after subtracting the terms supported on single patches.
The cross difference bound of `Euler` is local in the sense that its right side only
requires data for the two patches; telescoping reduces simultaneous arbitrary changes
to such differences.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Descent

open Section Filter MeasureTheory Set

variable {M : Type} [Lattice M] {D : DivSys} [Twists M D]
variable {adm : M → Prop} {χ : M → ℝ} {o x x' y y' z : M} {d e : D}
variable {ι : Type*} {i : ι} {s : Finset ι} {g : ι → D} {X Y : ι → M}

/-- A change on a patch. -/
def Patch (adm : M → Prop) (o : M) (d : D) (x : M) : Prop := adm x ∧ Near d o x

namespace EulerLaw

variable (L : EulerLaw adm χ)
include L

lemma adm_paste (ho : adm o) (h : Split s g)
    (X₀ : ∀ i ∈ s, Patch adm o (g i) (X i)) :
    adm (paste o s g X) := by
  classical
  induction s using Finset.induction with
  | empty => simpa
  | @insert i s hi ih =>
    rw [paste_insert hi h (fun j hj => (X₀ j hj).2)]
    have a := X₀ i (Finset.mem_insert_self ..)
    have b := fun j (hj : j ∈ s) => X₀ j (Finset.mem_insert_of_mem hj)
    have p := paste_spec h.tail (fun j hj => (b j hj).2)
    have r := h.head hi
    exact L.glued (a.2.glue_spec p.near r.left r.right) r a.1 (ih h.tail b)
lemma inc_here (hx : adm x) (hy : adm y) (hx' : adm x') (hy' : adm y')
    (sx : Here d x x') (sy : Here d y y')
    (a : Near d x y) (b : Near d x' y') (e : D) :
    inc χ e x - inc χ e y = inc χ e x' - inc χ e y' := by
  obtain ⟨f,h,c,r⟩ := sx.both sy
  have g : Glue d f y x' y' := ⟨r,b⟩
  have z := rectangle a c r b h
  have m := L.modular hy hx' e
  rw [z.1,z.2,← L.modular hx hy'] at m
  linear_combination -m

lemma call_here (hx : adm x) (hy : adm y) (hx' : adm x') (hy' : adm y')
    (sx : Here d x x') (sy : Here d y y')
    (a : Near d x y) (b : Near d x' y') (e : D) :
    call χ d e x y = call χ d e x' y' := by
  have hd := sx.nonneg
  funext t
  have n : ∀ {x y : M}, Near d x y → Near d y (y ⊓ twist (t • d) x) := by
    intro u v m
    simpa using (Near.refl v).inf (m.symm.trans (.step hd t _)) hd
  exact L.inc_here hy (L.inf hy (L.tw hx _)) hy' (L.inf hy' (L.tw hx' _))
    sy (sy.inf (sx.tw _)) (n a) (n b) _

lemma energy_here (hx : adm x) (hy : adm y) (hx' : adm x') (hy' : adm y')
    (sx : Here d x x') (sy : Here d y y')
    (a : Near d x y) (b : Near d x' y') (e : D) :
    energy χ d e x y = energy χ d e x' y' := by
  unfold energy
  rw [L.call_here hx hy hx' hy' sx sy a b, L.call_here hy hx hy' hx' sy sx a.symm b.symm]

omit L in
lemma energy_comm (χ : M → ℝ) (d e : D) (x y : M) :
    energy χ d e x y = energy χ d e y x := add_comm _ _

omit L in
/-- The bound is symmetric. -/
def radius (χ : M → ℝ) (d e : D) (x y : M) : ℝ := Real.sqrt (2 * energy χ d e x y)

lemma rectangle_bound {t : M} (h : Separate d e)
    (ho : adm o) (hx : Patch adm o d x) (hy : Patch adm o e y)
    (g : Glue d e x y t) :
    |(χ t - χ y) - (χ x - χ o)| ≤ radius χ d e x o * radius χ e d y o := by
  have a : Glue d e x o x := ⟨.refl _,hx.2⟩
  have b : Glue d e o y y := ⟨hy.2,.refl _⟩
  have c := L.mixed_sq h ho hx.1 ho hy.1 ho hx.2 (.refl _) hy.2 (.refl _)
  dsimp [mix] at c
  rw [a.eq h,b.eq h,(Glue.refl _).eq h,g.eq h] at c
  unfold radius
  rw [← Real.sqrt_mul, ←Real.sqrt_sq_eq_abs]
  · apply Real.sqrt_le_sqrt
    linear_combination c
  · exact mul_nonneg (by norm_num) (L.energy_nonneg h hx.1 ho hx.2.symm)

end EulerLaw

/-- Admissible tuple. -/
def Mosaic (adm : M → Prop) (o : M) (s : Finset ι) (g : ι → D) (X : ι → M) : Prop :=
  ∀ i ∈ s, Patch adm o (g i) (X i)

namespace Mosaic

variable (h : Split s g)

lemma zero (ho : adm o) : Mosaic adm o s g (fun _ => o) := fun _ _ => ⟨ho,.refl _⟩

lemma of_mem (xy : ∀ i, X i = Y i ∨ X i = o) (y : Mosaic adm o s g Y) (ho : adm o) :
    Mosaic adm o s g X := by
  intro i hi
  rcases xy i with a|a
  · rw [a]; exact y i hi
  · rw [a]; exact ⟨ho,.refl _⟩

lemma update [DecidableEq ι] (p : Mosaic adm o s g X) (a : Patch adm o (g i) x) :
    Mosaic adm o s g (Function.update X i x) := by
  intro j hj
  by_cases h : j=i
  · rw [h,Function.update_self]
    exact a
  · rw [Function.update_of_ne h]
    exact p _ hj

include h
lemma whole (p : Mosaic adm o s g X) : Paste o s g X (paste o s g X) :=
  paste_spec h fun i hi => (p i hi).2

lemma congr (p : Mosaic adm o s g X) (q : Mosaic adm o s g Y) (xy : ∀ i ∈ s, X i = Y i) :
    paste o s g X = paste o s g Y :=
  (p.whole h).unique ((q.whole h).congr (fun i hi => by rw [xy i hi]; exact .refl (h.nonneg i hi) _))

lemma single [DecidableEq ι] (hi : i ∈ s) (a : Patch adm o (g i) x) :
    paste o s g (Function.update (fun _ => o) i x) = x := by
  apply Paste.eq
  refine ⟨a.2.mono (h.le_total hi),?_⟩
  intro j hj
  by_cases ji : j=i
  · rw [ji,Function.update_self]
    exact .refl (h.nonneg i hi) _
  · rw [Function.update_of_ne ji]
    exact a.2.here (h.apart hj hi ji)

lemma near (p : Mosaic adm o s g X) (q : Mosaic adm o s g Y)
    (hi : i ∈ s) (xy : ∀ j ∈ s, j ≠ i → X j = Y j) :
    Near (g i) (paste o s g X) (paste o s g Y) := by
  classical
  obtain ⟨s,his,rfl⟩ : ∃ t : Finset ι, i ∉ t ∧ s = insert i t :=
    ⟨s.erase i, by simp, (Finset.insert_erase hi).symm⟩
  have a : Mosaic adm o s g X := fun j hj => p j (Finset.mem_insert_of_mem hj)
  have b : Mosaic adm o s g Y := fun j hj => q j (Finset.mem_insert_of_mem hj)
  rw [paste_insert his h (fun j hj => (p j hj).2),paste_insert his h (fun j hj => (q j hj).2)]
  rw [a.congr h.tail b (fun j hj => xy j (Finset.mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj his))]
  have r := h.head his
  have t := (b.whole h.tail).near
  exact ((p i hi).2.glue_spec t r.left r.right).2.symm.trans
    ((q i hi).2.glue_spec t r.left r.right).2

end Mosaic

/- Generic telescoping bound. -/
private theorem telescope {A : Type*} [DecidableEq ι] (X Y : ι → A) (s : Finset ι)
    (F : (ι → A) → ℝ) (C : ι → ℝ)
    (change : ∀ i ∈ s, ∀ Z : ι → A, (∀ j ∈ s, Z j = X j ∨ Z j = Y j) →
      |F (Function.update Z i (X i)) - F (Function.update Z i (Y i))| ≤ C i)
    (eqn : ∀ Z : ι → A, (∀ i ∈ s, Z i = Y i) → F Z = F Y) :
    |F X - F Y| ≤ ∑ i∈s,C i := by
  suffices ∀ t ⊆ s, ∀ Z : ι → A, (∀ i∈s, Z i = if i∈t then X i else Y i) →
      |F Z - F Y| ≤ ∑ i∈t,C i by
    exact this s (by rfl) X (fun i hi => by rw [ite_eq_left hi])
  intro t
  induction t using Finset.induction with
  | empty =>
    intro _ Z h
    rw [eqn Z (by simpa using h)]
    simp
  | @insert i t hi ih =>
    intro hs Z h
    have ii := hs (Finset.mem_insert_self ..)
    rw [Finset.sum_insert hi]
    refine (abs_sub_le _ (F (Function.update Z i (Y i))) _).trans (add_le_add ?_ ?_)
    · have z := change i ii Z (fun j hj => by rw [h j hj]; split <;> simp)
      rw [← show Z i = X i by simpa using h i ii, Function.update_eq_self] at z
      exact z
    · refine ih ((Finset.subset_insert ..).trans hs) _ ?_
      intro j hj
      by_cases e : j=i
      · simp [e,hi]
      · rw [Function.update_of_ne e,h j hj]
        simp [e]

namespace EulerLaw

open Function
variable (L : EulerLaw adm χ) (h : Split s g) (ho : adm o)
include L h ho

lemma admissible (p : Mosaic adm o s g X) : adm (paste o s g X) :=
  L.adm_paste ho h p

lemma radius_here (p : Mosaic adm o s g X) (q : Mosaic adm o s g Y)
    (hi : i ∈ s) (xy : ∀ j ∈ s, j ≠ i → X j = Y j) (e : D) :
    radius χ (g i) e (paste o s g X) (paste o s g Y) =
    radius χ (g i) e (X i) (Y i) := by
  unfold radius
  rw [L.energy_here (L.admissible h ho p) (L.admissible h ho q) (p i hi).1 (q i hi).1
    ((p.whole h).here i hi).symm ((q.whole h).here i hi).symm (p.near h q hi xy)
    ((p i hi).2.symm.trans (q i hi).2)]
variable [DecidableEq ι]

lemma cross_change (p : Mosaic adm o s g X) {j : ι} (hi : i ∈ s) (hj : j ∈ s) (ji : j ≠ i)
    (a : Patch adm o (g i) x) (a' : Patch adm o (g i) x')
    (b : Patch adm o (g j) y) (b' : Patch adm o (g j) y') :
    let F := fun x y => χ (paste o s g (update (update X j y) i x))
    |(F x y - F x' y) - (F x y' - F x' y')| ≤
      radius χ (g i) (g j) x x' * radius χ (g j) (g i) y y' := by
  let F := fun x y => update (update X j y) i x
  have Xi (y : M) : ∀ k ∈ s, k ≠ i → F x y k = F x' y k := by
    intro k _ ki
    simp [F,ki]
  have Yj (x : M) : ∀ k ∈ s, k ≠ j → F x y k = F x y' k := by
    intro k _ kj
    by_cases ki : k=i
    · simp [F,ki]
    simp [F,ki,kj]
  have p00 := (p.update b').update a'
  have p01 := (p.update b).update a'
  have p10 := (p.update b').update a
  have p11 := (p.update b).update a
  have r := L.rectangle_bound (h.apart hi hj (Ne.symm ji)) (L.admissible h ho p00)
    ⟨L.admissible h ho p10, (p10.near h p00 hi (Xi y')).symm⟩
    ⟨L.admissible h ho p01, (p01.near h p00 hj (Yj x')).symm⟩
    ⟨(p11.near h p10 hj (Yj x)).symm, (p11.near h p01 hi (Xi y)).symm⟩
  rw [L.radius_here h ho p10 p00 hi (Xi y'), L.radius_here h ho p01 p00 hj (Yj x')] at r
  simpa [ji] using r

lemma change (p : Mosaic adm o s g X) (hi : i ∈ s)
    (a : Patch adm o (g i) x) (a' : Patch adm o (g i) x') :
    |(χ (paste o s g (update X i x)) - χ (paste o s g (update X i x'))) -
      (χ x - χ x')| ≤ ∑ j∈s, if j = i then 0 else
        radius χ (g i) (g j) x x' * radius χ (g j) (g i) (X j) o := by
  let F := fun Z =>
    χ (paste o s g (update Z i x)) - χ (paste o s g (update Z i x'))
  have base : F (fun _ => o) = χ x - χ x' := by
    unfold F
    rw [Mosaic.single h hi a, Mosaic.single h hi a']
  rw [←base]
  refine telescope X (fun _ => o) s F _ ?_ ?_
  · intro j hj Z hz
    have pz : Mosaic adm o s g Z := by
      intro k hk
      rcases hz k hk with e|e
      · rw [e]; exact p k hk
      rw [e]
      exact ⟨ho,.refl _⟩
    split
    · rename_i e
      subst j
      simp [F]
    · rename_i ji
      exact L.cross_change h ho pz hi hj ji a a' (p j hj) ⟨ho,.refl _⟩
  · intro Z hz
    have pz : Mosaic adm o s g Z := by
      intro k hk
      rw [hz k hk]
      exact ⟨ho,.refl _⟩
    have e (x) : ∀ j ∈s, update Z i x j = update (fun _ => o) i x j := by
      intro j hj
      by_cases ji : j=i
      · simp [ji]
      simp [ji,hz j hj]
    unfold F
    rw [(pz.update a).congr h ((Mosaic.zero ho).update a) (e x),
      (pz.update a').congr h ((Mosaic.zero ho).update a') (e x')]

/-- Bound switching every patch at once. -/
theorem osc (p : Mosaic adm o s g X) (q : Mosaic adm o s g Y) :
    |χ (paste o s g X) - χ (paste o s g Y) - ∑ i∈s,(χ (X i) - χ (Y i))| ≤
      ∑ i∈s, ∑ j∈s, if j=i then 0 else
        radius χ (g i) (g j) (X i) (Y i) *
          max (radius χ (g j) (g i) (X j) o) (radius χ (g j) (g i) (Y j) o) := by
  let F := fun Z => χ (paste o s g Z) - ∑ i∈s, χ (Z i)
  rw [Finset.sum_sub_distrib,show _ - _ = F X - F Y from
    (sub_sub_sub_comm (χ (paste o s g X)) _ _ _)]
  refine telescope X Y s F _ ?_ ?_
  · intro i hi Z hz
    have pz : Mosaic adm o s g Z := by
      intro j hj
      rcases hz j hj with e|e
      · rw [e]; exact p j hj
      rw [e]; exact q j hj
    unfold F
    rw [sub_sub_sub_comm,←Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i hi
      (fun j _ ne => by simp [ne]), update_self, update_self]
    refine (L.change h ho pz hi (p i hi) (q i hi)).trans ?_
    apply Finset.sum_le_sum
    intro j hj
    split
    · exact le_rfl
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rcases hz j hj with e|e
    · rw [e]; exact le_max_left ..
    rw [e]; exact le_max_right ..
  · intro Z hz
    have pz : Mosaic adm o s g Z := fun j hj => (hz j hj).symm ▸ q j hj
    unfold F
    rw [pz.congr h q hz, Finset.sum_congr (Finset.ext_iff.mpr fun _ => Iff.rfl)
      (fun j hj => congrArg χ (hz j hj))]

end EulerLaw
end OAI.NumberTheory.Langlands.BlochKato.Descent
