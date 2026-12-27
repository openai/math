module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal.Shade

/-!
# Multiplication factors through the diagonal

All paired reads at a fixed curve tuple factor together through
arithmetic restriction. After taking the (extended) z limit the
sample multiplication therefore kills the kernel of the composite
of arithmetic then curve restriction.

Also: scaling formulas for size and error in this limit.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal.Desk

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory SharedCat SharedCat.FM Filter Topology

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
  [MonoidalCategory C] [TensorExact C] [Length.Multiplicative C]

variable {ι : Type} [Fintype ι]
  {P : ι → Pencil} {T : Panel P C} {m : Pole} {a : ℚ}

namespace Run
variable {D : Desk T m a} {η : ℝ} (r : D.Run η) (n : ℕ)

abbrev world := r.J.K n (m,m)
abbrev π : D.V ⊗ D.V ⟶ r.world n := r.J.π n (m,m)

/-! ## Factorization -/

abbrev pairBox (j : r.I) :=
  (r.X.after (r.point j), r.Y.after (r.point j))

private abbrev xop (j : r.I) := D.X.op (r.X.cards (r.point j))
private abbrev yop (j : r.I) := D.X.op (r.Y.cards (r.point j))

private lemma license (j : r.I) :
    Join.License (r.xop j) (r.yop j) (m,m) (r.pairBox j) := by
  constructor
  · change Sheet.Cost _ (m+_-m)
    rw [add_sub_cancel_left]
    exact D.X.cost _
  · change Sheet.Cost _ (m+_-m)
    rw [add_sub_cancel_left]
    exact D.X.cost _

private def step (j : r.I) : r.world n ⟶ r.J.K n (r.pairBox j) :=
  r.J.step n (r.license j)

open Classical

private lemma factor (j : r.Idx n) :
    ∃ b, (r.sample n).e j ⊗ₘ (r.sample n).proj j =
      r.π n ≫ r.step n j.2 ≫ b := by
  let k := r.slots n j.1
  let x := r.point j.2
  obtain ⟨ex,hx⟩ := r.X.via (r.A n) k x
  obtain ⟨ey,hy⟩ := r.Y.via (r.B n) k x
  let px := Slot.project (r.X.fits_after (r.A n) k x)
  let py := Slot.project (r.Y.fits_after (r.B n) k x)
  have hp := r.J.ker_pair (A := r.pairBox j.2) ((r.pair n).qual k) px py
    (by unfold px; rw [Slot.kernel_project]
        exact (D.wire.cut_congr _ _ (by rw [r.dX])).le)
    (by unfold py; rw [Slot.kernel_project]
        exact (D.wire.cut_congr _ _ (by rw [r.dY])).le)
  obtain ⟨b,hb⟩ := r.J.desc _ hp
  refine ⟨b ≫ (ex ⊗ₘ (ey ≫ r.back n j)), ?_⟩
  change r.X.take (r.A n) k x ⊗ₘ (r.Y.take (r.B n) k x ≫ r.back n j) = _
  unfold π step
  rw [hx,hy,r.J.π_step_assoc, ← Category.assoc _ b, hb,
    tensorHom_comp_tensorHom,tensorHom_comp_tensorHom]
  simp only [Category.assoc]
  rfl

/-- Multiplication followed by inclusion. -/
@[expose] def fold : D.V ⊗ D.V ⟶ D.V ⊗ D.V :=
  (r.sample n).mu ≫ (r.incl n ▷ D.V)

private def pool (j : r.I) : r.J.K n (r.pairBox j) ⟶ D.V ⊗ D.V :=
  (∑ i, (r.factor n (i,j)).choose) ≫ (r.incl n ▷ D.V)

private lemma fold_sum :
    r.fold n = ∑ j, r.π n ≫ r.step n j ≫ r.pool n j := by
  rw [fold, Sample.mu]
  erw [Fintype.sum_prod_type_right]
  rw [Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  rw [pool, ← Category.assoc _ _ (_ ▷ _), ← Category.assoc _ _ (_ ▷ _),
    Preadditive.comp_sum, Preadditive.comp_sum]
  exact congrArg (· ≫ _) (Finset.sum_congr rfl (fun i _ => (r.factor n (i,j)).choose_spec))

/-- Extended ultralimit. -/
abbrev arena : r.J.U.Raw := ⟨fun _ => D.V ⊗ D.V⟩

@[expose] def M : r.arena ⟶ r.arena := r.J.U.rawArrow _ _ r.fold

def gate : r.arena ⟶ r.J.U.incl.obj r.center := r.J.U.rawArrow _ _ r.π


/-- Kernel of the composite restriction. -/
@[expose] def K : Subobject r.arena :=
  (r.dark.fmap r.J.U.incl).pull r.gate

private def hop (j : r.I) := r.J.act (r.J.moveSpots (r.license j))

private lemma M_sum :
    r.M = ∑ j, r.gate ≫ r.J.U.incl.map (r.hop j) ≫
      r.J.U.rawArrow _ r.arena (fun n => r.pool n j) := by
  simp only [gate, hop, Join.act, Ultra.incl_map_arrow, Ultra.rawArrow_comp_rawArrow]
  rw [← Ultra.rawArrow_sum, M]
  congr 1
  funext n
  exact r.fold_sum n

private lemma hop_zero (j) :
    r.dark.fmap r.J.U.incl ≤ kernelSubobject (r.J.U.incl.map (r.hop j)) := by
  rw [← Subobject.fmap_kernel]
  apply Subobject.fmap_mono
  rw [FM.le_iff]
  intro x h
  have hx := r.killed h
  let X := r.X.cards (r.point j)
  let Y := r.Y.cards (r.point j)
  have hv := r.duet.sample_zero hx X Y
    (fun i => r.X.depth i _) (fun i => r.Y.depth i _) (fun i => r.aligned i _)
  have l : r.J.Linked (r.xop j) (r.yop j) (r.duet.y.op Y * r.duet.x.op X) :=
    (r.J.linked_op .y D.X Y).mul (r.J.linked_op .x D.X X)
  exact (l.zero_iff (r.J.moveSpots (r.license j)) x).mp hv

/-- Factorization through the image of restriction. -/
lemma kills : r.K ≤ kernelSubobject r.M := by
  rw [FM.le_iff]
  intro x hx
  rw [mem_kernelSubobject, M_sum, ap_sum]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  have hz := (mem_kernelSubobject ..).mp
    (FM.mem_of_le (r.hop_zero j) ((mem_pull ..).mp hx))
  rw [ap_comp, ap_comp, hz, map_zero]

/-! ## Ribbons upstairs -/

abbrev source (X Y : Subobject D.V) : Subobject r.arena :=
  r.J.U.rawCut r.arena (fun _ => X.tensor Y)

abbrev target (Z : Subobject D.V) : Subobject r.arena :=
  r.J.U.rawCut r.arena (fun n => (r.smallCut n).tensor Z)

lemma source_mono {X X' Y Y' : Subobject D.V} (hx : X ≤ X') (hy : Y ≤ Y') :
    r.source X Y ≤ r.source X' Y' :=
  r.J.U.rawCut_mono r.arena fun _ => Subobject.tensor_mono hx hy

lemma target_mono {Z Z' : Subobject D.V} (hz : Z ≤ Z') :
    r.target Z ≤ r.target Z' :=
  r.J.U.rawCut_mono r.arena fun _ => Subobject.tensor_mono le_rfl hz

lemma push_source (X Y) :
    (r.source X Y).push r.gate = (r.inp X Y).fmap r.J.U.incl := by
  rw [source, gate, ← Ultra.rawCut_push, inp, Join.ribbon, Ultra.fmap_incl_cut]
  rfl

lemma push_target (Z) :
    (r.target Z).push r.gate = (r.out Z).fmap r.J.U.incl := by
  rw [target, gate, ← Ultra.rawCut_push, out, Join.ribbon, Ultra.fmap_incl_cut]
  rfl

private lemma unroll (Z : Subobject D.V) :
    (r.smallCut n).tensor Z = (Subobject.tensor ⊤ Z).push (r.incl n ▷ D.V) := by
  rw [Subobject.push_tensor_whiskerRight, Subobject.push_top]; rfl

lemma fixes (Z) : r.target Z ≤ kernelSubobject (r.M - 𝟙 _) := by
  rw [target, M, ← r.J.U.rawArrow_id, ← Ultra.rawArrow_sub, ← Ultra.rawCut_kernel]
  refine r.J.U.rawCut_mono r.arena (fun i => ?_)
  rw [unroll, ← Subobject.push_eq_bot_iff, ← Subobject.push_comp,
    Preadditive.comp_sub, fold, ← Category.assoc, incl_mu, Category.id_comp,
    Category.comp_id, sub_self, Subobject.push_zero]

/-- Arithmetic restriction injects here. -/
lemma inject (Z) : r.target Z ⊓ kernelSubobject r.gate = ⊥ := by
  rw [target, gate, ← Ultra.rawCut_kernel, ← Ultra.rawCut_inf, ← r.J.U.rawCut_bot]
  apply congrArg; funext i
  have h : size (((r.smallCut i).tensor Z).push (r.π i)) =
      size (r.smallCut i) * size Z :=
    r.J.size_band (A := (m,m)) (r.z_le i) (r.J.width_zH i).le (r.small_cut_le i) Z
  rw [size_push_eq_dirDist, dirDist, size_tensor] at h
  exact size_eq_zero.mp (sub_eq_self.mp h)

/-! ## Normalizations -/

@[expose] def norm : ℝ := (1-η/2)^2 * (r.s.a:ℝ)^Fintype.card ι

lemma norm_bound : (1-η)*(r.s.a:ℝ)^Fintype.card ι ≤ r.norm :=
  mul_le_mul_of_nonneg_right (by linarith [sq_nonneg η]) (pow_nonneg r.s.a_pos.le _)

lemma tendsto_norm :
    Tendsto (fun i => r.J.weight i * len (r.sample i).D) Join.filter (𝓝 r.norm) := by
  refine ((r.ratio.mono_left Join.filter_le).mul_const _).congr' (.of_forall fun i => ?_)
  dsimp only
  rw [len_sample, Join.weight]
  ring

lemma norm_pos : 0 < r.norm :=
  lt_of_lt_of_le (mul_pos (sub_pos.mpr r.small) (pow_pos r.s.a_pos _)) r.norm_bound


lemma size_target (Z) : esize (r.target Z) = ENNReal.ofReal (r.norm * size Z) := by
  let S i := (r.smallCut i).tensor Z
  refine tendsto_nhds_unique (r.J.U.tendsto_esize r.arena S)
    ((ENNReal.tendsto_ofReal (r.tendsto_norm.mul_const (size Z))).congr' ?_)
  filter_upwards [r.J.scaled] with i hi
  have he : size (S i) = len (r.sample i).D * size Z := by rw [size_tensor,size_smallCut]
  rw [mul_assoc, ← he]
  exact (hi.2 (S i)).symm

lemma tendsto_defect (X Y Z) :
    Tendsto (fun i => ENNReal.ofReal (r.J.weight i * len (r.sample i).D * (r.sample i).err X Y Z))
      Join.filter (𝓝 (edefect ((r.source X Y).push r.M) (r.target Z))) := by
  rw [source, M, ← Ultra.rawCut_push, target]
  refine (r.J.U.tendsto_edefect ..).congr' ?_
  filter_upwards [r.J.scaled] with i hi
  have e : dirDist ((X.tensor Y).push (r.fold i)) ((r.smallCut i).tensor Z) =
      len (r.sample i).D * (r.sample i).err X Y Z := by
    have : Mono (r.incl i ▷ D.V) := mono_of_mono_fac (r.incl_mu i)
    rw [fold, unroll, Subobject.push_comp, dirDist_push_of_mono, Sample.err_eq,
      mul_div_cancel₀ _ (r.sample i).pos.ne']
  rw [mul_assoc, ← e, dirDist_eq_defect]
  exact hi.2 (((r.smallCut i).tensor Z).grade _)

end Run
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal.Desk
