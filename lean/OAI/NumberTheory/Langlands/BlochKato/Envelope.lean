module

public import OAI.NumberTheory.Langlands.BlochKato.Meter
import OAI.NumberTheory.Langlands.BlochKato.Section.Crisp
import OAI.NumberTheory.Langlands.BlochKato.EulerSharp
import OAI.NumberTheory.Langlands.BlochKato.Section.FramePaint

/-!
# Collision envelope

Shrinking slots cannot increase the deficit of stage price from the
quadratic value on aligned rays (triangle bound in the Euler criterion).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam ArithmeticIntersections.Packet Descent Trace _root_.Filter _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D}
variable {ι : Type} [Fintype ι]

namespace Section.Fam.Affine

variable [BasicAPI] [AxisAPI] [RRAPI] [F.Sound]
variable (A : F.Affine)
include A

lemma cross_nonneg {d e : B.D} (h : Separate d e) : 0 ≤ B.cross d e := by
  have k := A.euler.inc_mono A.free (A.twist A.free d)
    (by simpa using Near.step h.left 1 F.free) h (twist_ge h.left _)
  unfold inc Fam.free at k
  simp only [F.line_twist,A.line,zero_add,B.form_zero,B.form_add] at k
  linarith

end Section.Fam.Affine

namespace Descent

def ample (d : ι → B.D) (r : ι → ℝ) := B.form (∑ i, r i • d i)

def unary (d : ι → B.D) (r : ι → ℝ) := ∑ i, r i ^ 2 * B.form (d i)

def collisions (d : ι → B.D) (r : ι → ℝ) := ample d r - unary d r

variable {d e : ι → B.D}

lemma unary_change (r : ι → ℝ) (i) (h : ∀ j, j ≠ i → d j = e j) :
    unary d r - unary e r = r i ^ 2 * B.form (d i) - r i ^ 2 * B.form (e i) := by
  rw [unary,unary, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ ne => by rw [h j ne,sub_self])

lemma collisions_change [DecidableEq ι] (r : ι → ℝ) (i) (h : ∀ j, j ≠ i → d j = e j) :
    collisions d r - collisions e r =
      ∑ j, if j = i then 0 else r i * (r j * B.cross (d i - e i) (d j)) := by
  rw [collisions,collisions, sub_sub_sub_comm,unary_change _ i h]
  unfold ample
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i), ←Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ←Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have eq : ∑ j ∈ Finset.univ.erase i, r j • e j = ∑ j ∈ Finset.univ.erase i, r j • d j :=
    Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_erase.mp hj).1]
  rw [eq,B.form_add,B.form_add,B.form_smul,B.form_smul,ite_eq_left rfl,zero_add]
  rw [add_sub_add_comm,add_sub_add_right_eq_sub,add_sub_cancel_left,
    ←LinearMap.sub_apply,← map_sub,← smul_sub,map_sum]
  exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1,mul_left_comm]

lemma ample_formula (d : ι → B.D) (r : ι → ℝ) :
    ample d r = (∑ i, ∑ j, r i * (r j * B.cross (d i) (d j))) / 2 := by
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_comm,ample,← B.cross_self]
  simp [map_sum,LinearMap.sum_apply,Finset.mul_sum,B.cross_comm]

@[fun_prop] lemma continuous_unary (d : ι → B.D) : Continuous (unary d) := by
  unfold unary
  fun_prop

@[fun_prop] lemma continuous_ample (d : ι → B.D) : Continuous (ample d) := by
  rw [show ample d = _ from funext (ample_formula d)]
  fun_prop

@[fun_prop] lemma continuous_collisions (d : ι → B.D) : Continuous (collisions d) := by
  unfold collisions
  fun_prop

omit [Fintype ι] in
lemma Tray.mono (h : Tray d) (he : 0 ≤ e) (le : e ≤ d) : Tray e where
  slot i := (h.slot i).of_le (he i) (le i)
  sep _ _ n := ((h.sep n).symm.mono (he _) (le _)).symm.mono (he _) (le _)

end Descent

namespace Cart

variable [Scene F] [Gates F] (C : Cart F) [Fintype B.Bad]

def radii (x : ι → Score2 C.Ext) (z : Money F) : ι ⊕ Bank B → ℝ :=
  Sum.elim (fun i => dist (x i) 0) (fun j => dist (z j) 0)

namespace Meter

variable [F.Sound] [AxisAPI] [BasicAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI]
variable {C} {d e : ι → B.D} (A : C.Meter) (t : Tray d)
variable {x : ι → Score2 C.Ext} {m : Mint F} {z : Money F}
include A t

open EulerLaw

omit A t [F.Sound] [AxisAPI] [BasicAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI]
    [Fintype B.Bad] [Fintype ι] in
lemma dist_point (j : ι ⊕ Bank B) : dist (C.point d x z j) 0 = C.radii x z j := by
  cases j <;> rfl

omit A t [F.Sound] [AxisAPI] [BasicAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI]
    [Fintype B.Bad] [Fintype ι] in
lemma coeff (j : ι ⊕ Bank B) (g) :
    (C.board d j).coeff g = Real.sqrt (B.cross ((C.board d).d j) g) := by
  cases j <;> rfl

lemma radius_chip (fx : Fine x) (hm : Coin m) {j} {g}
    (h : Separate ((C.board d).d j) g) :
    radius χ ((C.board d).d j) g (C.chips d x m j) F.free =
      Real.sqrt (B.cross ((C.board d).d j) g) * C.radii x (cash m) j := by
  have L := (A.law t).loc j
  rw [L.radius (A.hit t fx hm j) L.zero h,dist_point,coeff]

private lemma solo (fx : Fine x) (hm : Coin m) (i) :
    χ (C.chips d x m (.inl i)) = C.radii x (cash m) (.inl i) ^ 2 * B.form (d i) := by
  rw [((A.law t).loc _).value (A.hit t fx hm _),dist_point,mul_comm]
  rfl

private lemma one (fx : Fine x) (hm : Coin m) (he : 0 ≤ e) (le : e ≤ d)
    (i : ι) (h : ∀ j, j ≠ i → d j = e j) :
    let r := C.radii x (cash m)
    let f := (C.board d).d
    let g := (C.board e).d
    |(χ (C.bill d x m) - unary f r) - (χ (C.bill e x m) - unary g r)| ≤
      collisions f r - collisions g r := by
  classical
  intro r f g
  let k : ι ⊕ Bank B := .inl i
  have u := t.mono he le
  have o (j) (ne : j ≠ k) : f j = g j := by
    cases j
    · exact h _ (fun e => ne (congrArg _ e))
    · rfl
  let X := C.chips d x m
  let Y := C.chips e x m
  have p : Mosaic Model.Admissible F.free Finset.univ f X := (A.law t).mosaic (A.hit t fx hm)
  have q : Mosaic Model.Admissible F.free Finset.univ g Y := (A.law u).mosaic (A.hit u fx hm)
  let a := p k (Finset.mem_univ _)
  let b := q k (Finset.mem_univ _)
  let l := f k - g k
  have pos : 0 ≤ l := sub_nonneg.mpr (le i)
  have sm : l ≤ f k := sub_le_self _ (he i)
  have rate (c) :
      Near l (Y k) (X k) ∧ radius χ l c (Y k) (X k) = Real.sqrt (B.cross l c)*r k := by
    refine hearth_rate A.affine (C.ext.crisp A.std A.affine) pos (he i) (A.hit u fx hm k) ?_
    rw [show e i + l = d i from add_sub_cancel ..]
    exact A.hit t fx hm k
  have s : Split Finset.univ f := (A.law t).split
  have z := A.affine.euler.sharp s A.affine.free p (i:=k) (Finset.mem_univ _) a
    ⟨b.1,b.2.mono (le i)⟩ pos sm (rate 0).1
  have eq : Function.update X k (Y k) = Y := by
    funext j
    by_cases e : j = k
    · rw [e,Function.update_self]
    rw [Function.update_of_ne e]
    rcases j with j|j
    · change C.ext.flame _ (d j) _ = _
      rw [h j (fun n => e (congrArg _ n))]
      rfl
    · rfl
  have w : Section.paste F.free Finset.univ f Y = C.bill e x m :=
    (paste_widen (g':=g) s
      (fun j hj => ⟨(A.law u).split.nonneg j hj, by cases j; exact le _; exact le_rfl⟩)
      (fun j hj => (q j hj).2)).eq
  have cid : unary f r - unary g r = χ (X k) - χ (Y k) := by
    rw [unary_change _ k o]
    exact congrArg₂ _ (A.solo t fx hm i).symm (A.solo u fx hm i).symm
  rw [Function.update_eq_self,eq,w] at z
  rw [sub_sub_sub_comm, cid, collisions_change _ k o]
  refine z.trans_eq (Finset.sum_congr rfl fun j hj => ?_)
  split
  · rfl
  rename_i ne
  have sep := (s.apart (Finset.mem_univ _) hj (Ne.symm ne)).mono pos sm
  rw [show radius χ l (f j) (X k) (Y k) = radius χ l (f j) (Y k) (X k) by
    unfold radius; rw [energy_comm]]
  rw [(rate _).2]
  have v : radius χ (f j) l (X j) F.free = Real.sqrt (B.cross l (f j)) * r j := by
    rw [B.cross_comm]
    exact A.radius_chip t fx hm sep.symm
  rw [v]
  set a := B.cross l (f j)
  have ha : 0 ≤ a := A.affine.cross_nonneg sep
  change _ = _ * (_ * a)
  linear_combination r k * r j * Real.sq_sqrt ha

lemma envelope_bill (fx : Fine x) (hm : Coin m) (he : 0 ≤ e) (le : e ≤ d) :
    let r := C.radii x (cash m)
    let f := (C.board d).d
    let g := (C.board e).d
    |(χ (C.bill d x m) - unary f r) - (χ (C.bill e x m) - unary g r)| ≤
      collisions f r - collisions g r := by
  classical
  have h : ∀ j, j ∉ Finset.univ → d j = e j := by simp
  generalize (Finset.univ : Finset ι) = s at h
  induction s using Finset.induction_on generalizing d with
  | empty =>
    rw [show d = e from funext (fun j => h j (by simp))]
    simp
  | @insert i s _ ih =>
    let l := Function.update d i (e i)
    have eq j (ne : j ≠ i) : d j = l j := (Function.update_of_ne ne ..).symm
    have el : e ≤ l := fun j => by
      by_cases h : j=i
      · simp [h,l]
      · rw [←eq j h]
        exact le j
    have ld : l ≤ d := fun j => by
      by_cases h : j=i
      · simpa [h,l] using le i
      · exact (eq j h).symm.le
    have p := he.trans el
    have k := ih (t.mono p ld) el (fun j hj => by
      by_cases u : j=i
      · simp [u,l]
      · exact (eq j u).symm.trans (h j (by simp [u,hj])))
    exact (abs_sub_le _ _ _).trans ((add_le_add (A.one t fx hm p ld i eq) k).trans_eq
      (sub_add_sub_cancel ..))

theorem envelope (x : ι → Score2 C.Ext) (hz : Rich z) (he : 0 ≤ e) (le : e ≤ d) :
    let r := C.radii x z
    let f := (C.board d).d
    let g := (C.board e).d
    |(C.price d x z - unary f r) - (C.price e x z - unary g r)| ≤
      collisions f r - collisions g r := by
  obtain ⟨m,hm,hy⟩ := hz.approx
  let u n i := (x i).binApprox n
  have hx : Tendsto u atTop (𝓝 x) := tendsto_pi_nhds.mpr fun _ => Score2.tendsto_binApprox _
  have hu (n) : Fine (u n) ∧ Coin (m n) := ⟨fun _ => Score.finiteStep_binStep ..,hm _⟩
  have hr : Tendsto (fun n => C.radii (u n) (cash (m n))) atTop (𝓝 (C.radii x z)) := by
    apply tendsto_pi_nhds.mpr
    rintro (i|j)
    · exact (tendsto_pi_nhds.mp hx i).dist tendsto_const_nhds
    · exact (tendsto_pi_nhds.mp hy j).dist tendsto_const_nhds
  exact le_of_tendsto_of_tendsto'
    (((A.limit t hz (.of_forall hu) hx hy).sub ((continuous_unary _).continuousAt.tendsto.comp hr)).sub
      ((A.limit (t.mono he le) hz (.of_forall hu) hx hy).sub ((continuous_unary _).continuousAt.tendsto.comp hr))).abs
    (((continuous_collisions _).continuousAt.tendsto.comp hr).sub
      ((continuous_collisions _).continuousAt.tendsto.comp hr))
    (fun n => A.envelope_bill t (hu n).1 (hm n) he le)

lemma deficit (x : ι → Score2 C.Ext) (hz : Rich z) (he : 0 ≤ e) (le : e ≤ d) :
    C.price d x z - ample (C.board d).d (C.radii x z) ≤
    C.price e x z - ample (C.board e).d (C.radii x z) := by
  have h := (abs_le.mp (A.envelope t x hz he le)).2
  unfold collisions at h
  linarith

lemma scale_limit {α : Type*} {l : Filter α} {g : α → ι → B.D}
    {u : α → ι → Score2 C.Ext} {v : α → Money F}
    (hz : Rich z) (hv : ∀ᶠ a in l, Rich (v a)) (hx : Tendsto u l (𝓝 x)) (hy : Tendsto v l (𝓝 z))
    (hg : ∀ᶠ a in l, 0 ≤ g a ∧ g a ≤ d)
    (hc : ∀ i j, Tendsto (fun a => B.cross ((C.board (g a)).d i) ((C.board (g a)).d j)) l
      (𝓝 (B.cross ((C.board d).d i) ((C.board d).d j)))) :
    Tendsto (fun a => C.price (g a) (u a) (v a)) l (𝓝 (C.price d x z)) := by
  let r a := C.radii (u a) (v a)
  have hr : Tendsto r l (𝓝 (C.radii x z)) := by
    apply tendsto_pi_nhds.mpr
    rintro (i|j)
    · exact (tendsto_pi_nhds.mp hx i).dist tendsto_const_nhds
    · exact (tendsto_pi_nhds.mp hy j).dist tendsto_const_nhds
  let k a := (C.board (g a)).d
  let f := (C.board d).d
  have tu : Tendsto (fun a => unary (k a) (r a)) l (𝓝 (unary f (C.radii x z))) := by
    apply tendsto_finsetSum
    intro i _
    apply ((tendsto_pi_nhds.mp hr i).pow 2).mul
    simpa [B.cross_self] using (hc i i).div_const 2
  have tc : Tendsto (fun a => collisions (k a) (r a)) l (𝓝 (collisions f (C.radii x z))) := by
    apply Tendsto.sub _ tu
    simp_rw [ample_formula]
    exact (tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ =>
      (tendsto_pi_nhds.mp hr i).mul ((tendsto_pi_nhds.mp hr j).mul (hc i j))))).div_const 2
  let D a := (C.price d (u a) (v a) - unary f (r a)) -
    (C.price (g a) (u a) (v a) - unary (k a) (r a))
  have tend : Tendsto D l (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun a => collisions f (r a) - collisions (k a) (r a))
    · filter_upwards [hv,hg] with a vz gz
      exact A.envelope t (u a) vz gz.1 gz.2
    · simpa using (((continuous_collisions f).continuousAt.tendsto.comp hr).sub tc)
  have val := (((A.tendsto t hz hv hx hy).sub ((continuous_unary f).continuousAt.tendsto.comp hr)).sub tend).add tu
  simpa [Function.comp_def,D] using val

end Meter
end Cart
end OAI.NumberTheory.Langlands.BlochKato
