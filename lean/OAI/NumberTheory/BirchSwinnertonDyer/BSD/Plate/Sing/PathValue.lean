module
public import OAI.NumberTheory.BirchSwinnertonDyer.System
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Zero
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy

/-!
Evaluation of cocycles on paths. Degree-one cocycles = additive path functions.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.Path.Homotopic.Quotient Path.Homotopic.Quotient PathSys
open scoped unitInterval

noncomputable section
public section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x y z : X}
  {M N : Type} [AddCommGroup M] [AddCommGroup N]

theorem raw_ext_path {a b : Raw X M} (ha : (Raw X M).Deg 1 a) (hb : (Raw X M).Deg 1 b)
    (h : ∀ (x y) (p : Path x y), a (edge p.continuous) = b (edge p.continuous)) :
    a = b := by
  apply raw_ext_cube
  intro n c hc
  by_cases hn : n = 1
  · subst n
    let p : Path (c 0) (c 1) := {
      toFun t := c (fun _ ↦ t)
      source' := rfl
      target' := rfl }
    have : cube hc = edge p.continuous := cube_congr _ _ fun s ↦
      congrArg c (funext fun i ↦ congrArg s (Subsingleton.elim i 0))
    rw [this, h]
  · rw [ha.dual_zero (deg_cube hc) (by omega), hb.dual_zero (deg_cube hc) (by omega)]

/-- Additive value on path classes. -/
structure PathValue (X M : Type) [TopologicalSpace X] [AddCommGroup M] where
  on {x y : X} : PathQ x y → M
  on_trans {x y z : X} (p : PathQ x y) (q : PathQ y z) :
    on (p.trans q) = on p + on q

namespace PathValue

variable (u : PathValue X M)

@[simp] theorem on_refl (x : X) : u.on (.refl x) = 0 := by
  simpa using (u.on_trans (.refl x) (.refl x)).symm

@[simp] theorem on_symm (p : PathQ x y) : u.on p.symm = -u.on p :=
  eq_neg_of_add_eq_zero_left (by rw [← on_trans]; simp)

theorem on_congr (p : Path x y) {x' y'} (q : Path x' y') (h : ∀ t, p t = q t) :
    u.on (.mk p) = u.on (.mk q) := by
  obtain rfl : x = x' := by simpa using h 0
  obtain rfl : y = y' := by simpa using h 1
  obtain rfl : p = q := by ext; apply h
  rfl

private def cubeVal : ∀ n, (space X).Cube n → M
  | 1, c =>
    let p : Path (c 0) (c 1) := {
      toFun t := c (fun _ ↦ t)
      continuous_toFun := (show Continuous _ from c.good).comp (by fun_prop)
      source' := rfl
      target' := rfl }
    u.on (.mk p)
  | _, _ => 0

def raw : Raw X M := DG.dual.cut 1 (Shape.chainLift u.cubeVal)

theorem deg_raw : (Raw X M).Deg 1 u.raw := DG.dual.cut_deg ..

theorem raw_edge (p : Path x y) : u.raw (edge p.continuous) = u.on (.mk p) := by
  rw [raw, DG.dual.cut_apply, (deg_edge _).eq, edge, cube, Shape.chainLift_gen, cubeVal]
  · exact u.on_congr _ _ (fun _ ↦ rfl)
  · rintro ⟨i,hi⟩
    rw [cubeVal]
    refine (u.on_congr _ (.refl (p 0)) ?_).trans (u.on_refl _)
    exact fun t ↦ hi (fun _ ↦ t) (fun _ ↦ 0) fun j h ↦ (h (Subsingleton.elim j i)).elim

theorem exists_primitive (h : ∀ (x : X) (p : PathQ x x), u.on p = 0) :
    ∃ s : X → M, ∀ (x y) (p : PathQ x y), u.on p = s y - s x := by
  rcases isEmpty_or_nonempty X with _|_
  · exact ⟨isEmptyElim, isEmptyElim⟩
  let b (y : X) := Classical.epsilon (Joined y)
  have hb (y) : Joined (b y) y := (Classical.epsilon_spec ⟨_,Joined.refl y⟩).symm
  let q y : PathQ (b y) y := .mk (hb y).somePath
  refine ⟨fun y ↦ u.on (q y), fun x y p ↦ ?_⟩
  have e : b x = b y :=
    congrArg Classical.epsilon (funext fun _ ↦ propext ⟨p.joined.symm.trans, p.joined.trans⟩)
  suffices ∀ i j : X, i = j → ∀ r : PathQ i x, ∀ t : PathQ j y, u.on p = u.on t - u.on r from
    this _ _ e (q x) (q y)
  rintro i _ rfl r t
  have := h i ((r.trans p).trans t.symm)
  rw [on_trans, on_trans, on_symm, ← sub_eq_add_neg] at this
  exact (eq_sub_iff_add_eq').mpr (sub_eq_zero.mp this)

theorem raw_eq_d (s : X → M) (h : ∀ (x y) (p : PathQ x y), u.on p = s y - s x) :
    u.raw = (Raw X M).d (mkRaw₀ s) := by
  apply raw_ext_path u.deg_raw (deg_mkRaw₀ s).d
  intros; simp [raw_edge, h]

@[expose] def pull {f : Y → X} (hf : Continuous f) : PathValue Y M where
  on p := u.on (p.push hf)
  on_trans _ _ := by rw [PathQ.push_trans, on_trans]

theorem raw_pull {f : Y → X} (hf : Continuous f) :
    (u.pull hf).raw = Shape.rPull (space_map hf) M u.raw := by
  apply raw_ext_path (deg_raw _) ((Shape.rPull ..).deg₀ u.deg_raw)
  intro x y p
  rw [raw_edge, Shape.rPull_apply]
  change _ = u.raw (push hf _)
  rw [push_edge]
  exact (u.raw_edge (p.map hf)).symm

theorem cycle_raw : (Raw X M).Cycle u.raw := by
  unfold DG.Cycle
  apply raw_ext_cube
  intro n c hc
  have : ContractibleSpace (Box n) := by
    rw [contractible_iff_id_nullhomotopic]
    refine ⟨0, ContinuousMap.Homotopic.symm ⟨?_⟩⟩
    exact {
      toFun := fun z i ↦ z.1 * z.2 i
      continuous_toFun := continuous_pi fun i ↦ continuous_induced_rng.mpr
        (continuous_fst.subtype_val.mul (((continuous_apply i).comp continuous_snd).subtype_val))
      map_zero_left := by intros; ext; simp
      map_one_left := by intros; ext; simp }
  obtain ⟨s, hs⟩ := (u.pull hc).exists_primitive (fun x p ↦ by
    rw [Subsingleton.elim p (.refl x), on_refl])
  have : Shape.rPull (space_map hc) M ((Raw X M).d u.raw) = 0 := by
    rw [← DG.Hom.d_apply₀, ← raw_pull _ hc, raw_eq_d _ s hs, DG.d_d]
  let w := cube (continuous_id' (X := Box n))
  change _ = 0
  rw [show cube hc = push hc w from (push_cube _ _).symm]
  exact congrArg (fun a : Raw (Box n) M ↦ a w) this

end PathValue

/- Read any raw cocycle along paths by edge evaluation. We check the laws on
contractible test spaces, where the degree-one part is exact. -/

private theorem raw_exact [ContractibleSpace X] {a : Raw X M} (ha : (Raw X M).Cycle a) :
    ∃ b, (Raw X M).d b = (Raw X M).part 1 a := by
  apply (DG.cl_eq_zero (ha.part 1)).mp
  apply (q_qi X M).injective
  rw [map_zero, ← DG.part_cl ha, ← DG.Hom.part_apply₀,
    (Betti_single_contractible X M _).part, _root_.ite_eq_right (by decide)]

variable {a : Raw X M}

private def rawPlots (ha : (Raw X M).Cycle a) : Plots (fun _ : X ↦ M) where
  good _ hf s := ∀ x y (p : Path x y), a (edge (hf.comp p.continuous)) = s y - s x
  pull hs hg _ _ p := hs _ _ (p.map hg)
  through {A} _ _ _ f hf t v := by
    obtain ⟨b,hb⟩ := raw_exact ((Shape.rPull (space_map hf) M).cycle ha)
    let s x := b (point x) - b (point t) + v
    have h x y (p : Path x y) : a (edge (hf.comp p.continuous)) = s y - s x := by
      rw [← push_edge hf p.continuous]
      change Shape.rPull (space_map hf) M a _ = _
      rw [← (deg_edge _).eq, ← DG.dualOver.part_apply, ← hb,
        DG.dualOver.d_apply, d_edge, map_sub, p.source, p.target]
      dsimp only [s]; abel
    have ht : s t = v := by simp [s]
    refine ⟨s, ⟨h, ht⟩, ?_⟩
    rintro s' ⟨h',ht'⟩
    funext x
    apply sub_left_inj (a := v) |>.mp
    let p := PathConnectedSpace.somePath t x
    rw [← ht', ← h' t x p, h, ht', ht]

private theorem rawPlots_mk (ha : (Raw X M).Cycle a) (p : Path x y) (v) :
    (rawPlots ha).pathSys.along (.mk p) v = v + a (edge p.continuous) := by
  obtain ⟨s,hs,rfl⟩ := ((rawPlots ha).through _ p.continuous 0 v).exists
  have h := (rawPlots ha).flat hs unitPath
  let i : Path (0:I) 1 := ⟨⟨id, continuous_id⟩, rfl, rfl⟩
  change (rawPlots ha).pathSys.along (.mk (i.map p.continuous)) _ = _ at h
  have k : a (edge p.continuous) = s 1 - s 0 := hs _ _ i
  rw [k, add_sub_cancel, ← h]
  have hh {u v : X} (hx : u = x) (hy : v = y) :
      (rawPlots ha).pathSys.along (.mk p) (s 0) =
      (rawPlots ha).pathSys.along (.mk (p.cast hx hy)) (s 0) := by subst u v; rfl
  exact hh p.source p.target

variable {c c' : Co X M}

private theorem raw_edge_zero (ha : (Raw X M).Cycle a) (h : q X M a = 0)
    (p : Path x y) : a (edge p.continuous) = 0 := by
  obtain ⟨b,rfl⟩ := (DG.cl_eq_zero ha).mp ((q_qi X M).injective (by simp [h]))
  rw [← DG.Hom.d_apply₀] at h
  obtain ⟨b', hb, e⟩ := q_lift_cycle _ h
  have k z : b' (point z) = b (point z) := by rw [← atPt_q, e, atPt_q]
  simpa [k] using congrArg (fun r : Raw X M ↦ r (edge p.continuous)) hb.eq

/-- Value of a cocycle on a homotopy class of paths, via any raw cocycle lift. -/
def evalPath (p : PathQ x y) (c : Co X M) (hc : (Co X M).Cycle c) : M :=
  (rawPlots (q_lift_cycle _ hc).choose_spec.1).pathSys.along p 0

theorem evalPath_q (p : Path x y) (ha : (Raw X M).Cycle a) :
    evalPath (.mk p) (q X M a) ((q X M).cycle ha) = a (edge p.continuous) := by
  rw [evalPath, rawPlots_mk, zero_add]
  obtain ⟨hb,e⟩ := (q_lift_cycle _ ((q X M).cycle ha)).choose_spec
  exact sub_eq_zero.mp (raw_edge_zero (hb.sub ha) (by rw [map_sub, e, sub_self]) p)

@[simp] theorem evalPath_refl (x : X) (hc : (Co X M).Cycle c) :
    evalPath (.refl x) c hc = 0 := by rw [evalPath, along_refl]

@[simp] theorem evalPath_trans (p : PathQ x y) (q : PathQ y z) (hc : (Co X M).Cycle c) :
    evalPath (p.trans q) c hc = evalPath p c hc + evalPath q c hc := by
  induction q using Path.Homotopic.Quotient.ind
  unfold evalPath
  rw [along_trans, rawPlots_mk, rawPlots_mk, zero_add]

@[simp] theorem evalPath_symm (p : PathQ x y) (hc : (Co X M).Cycle c) :
    evalPath p.symm c hc = -evalPath p c hc := by
  apply eq_neg_of_add_eq_zero_left
  rw [← evalPath_trans]; simp

@[simp] theorem evalPath_cast (p : PathQ x y) (hc : (Co X M).Cycle c)
    {x' y'} (hx : x' = x) (hy : y' = y) :
    evalPath (p.cast hx hy) c hc = evalPath p c hc := by
  subst x' y'; rw [cast_rfl_rfl]

variable (p : PathQ x y)

theorem evalPath_congr {hc : (Co X M).Cycle c} {hc' : (Co X M).Cycle c'} (h : c = c') :
    evalPath p c hc = evalPath p c' hc' := by subst c'; rfl

private theorem evalPath_of_q (p : Path x y) {hc : (Co X M).Cycle c}
    (ha : (Raw X M).Cycle a) (h : q X M a = c) :
    evalPath (.mk p) c hc = a (edge p.continuous) := by subst c; exact evalPath_q p ha

@[simp] theorem evalPath_zero :
    evalPath p 0 (Co X M).cycle_zero = 0 := by
  induction p using Path.Homotopic.Quotient.ind
  exact evalPath_of_q _ (Raw X M).cycle_zero (map_zero _)

theorem evalPath_add (hc : (Co X M).Cycle c) (hc' : (Co X M).Cycle c') :
    evalPath p (c + c') (hc.add hc') = evalPath p c hc + evalPath p c' hc' := by
  obtain ⟨a,ha,rfl⟩ := q_lift_cycle _ hc
  obtain ⟨a',ha',rfl⟩ := q_lift_cycle _ hc'
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    rw [evalPath_q p ha, evalPath_q p ha']
    exact evalPath_of_q p (ha.add ha') (map_add ..)

theorem evalPath_sub (hc : (Co X M).Cycle c) (hc' : (Co X M).Cycle c') :
    evalPath p (c - c') (hc.sub hc') = evalPath p c hc - evalPath p c' hc' := by
  rw [eq_sub_iff_add_eq, ← evalPath_add]
  exact evalPath_congr _ (sub_add_cancel ..)

@[simp] theorem evalPath_d (b : Co X M) :
    evalPath p ((Co X M).d b) ((Co X M).cycle_d b) = atPt y b - atPt x b := by
  obtain ⟨b,rfl⟩ := q_surjective _ _ b
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    rw [evalPath_of_q p ((Raw X M).cycle_d b) (DG.Hom.d_apply₀ ..).symm]
    simp

theorem evalPath_pull {f : X → Y} (hf : Continuous f) {b : Co Y M}
    (hb : (Co Y M).Cycle b) :
    evalPath p (pull hf M b) ((pull hf M).cycle hb) = evalPath (p.push hf) b hb := by
  obtain ⟨a,ha,rfl⟩ := q_lift_cycle _ hb
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    rw [evalPath_of_q p ((Shape.rPull _ _).cycle ha) (pull_q hf a).symm]
    change a (push hf _) = evalPath (.mk (p.map hf)) _ _
    rw [push_edge, evalPath_q _ ha]

theorem evalPath_coeff (u : M →+ N) (hc : (Co X M).Cycle c) :
    evalPath p (coeff X u c) ((coeff X u).cycle hc) = u (evalPath p c hc) := by
  obtain ⟨a,ha,rfl⟩ := q_lift_cycle _ hc
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    rw [evalPath_q p ha]
    exact evalPath_of_q p ((Shape.rCoeff _ _).cycle ha) (coeff_q u a).symm

theorem evalPath_part (hc : (Co X M).Cycle c) (i : ℤ) :
    evalPath p ((Co X M).part i c) (hc.part i) = if i = 1 then evalPath p c hc else 0 := by
  obtain ⟨a,ha,rfl⟩ := q_lift_cycle _ hc
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    rw [evalPath_of_q p (ha.part i) (DG.Hom.part_apply₀ ..).symm,
      evalPath_q p ha, DG.dualOver.part_apply, (deg_edge _).part]
    by_cases h : i = 1 <;> simp [h]

theorem evalPath_ext (hc : (Co X M).Cycle c) (hc' : (Co X M).Cycle c')
    (dc : (Co X M).Deg 1 c) (dc' : (Co X M).Deg 1 c')
    (h : ∀ x y (p : PathQ x y), evalPath p c hc = evalPath p c' hc') : c = c' := by
  obtain ⟨a,ha,rfl⟩ := q_lift_cycle _ hc
  obtain ⟨a',ha',rfl⟩ := q_lift_cycle _ hc'
  rw [← dc.eq, ← dc'.eq, DG.Hom.part_apply₀, DG.Hom.part_apply₀]
  apply congrArg
  apply raw_ext_path (DG.deg_part ..) (DG.deg_part ..)
  intro x y p
  rw [DG.dualOver.part_apply, DG.dualOver.part_apply, (deg_edge _).eq,
    ← evalPath_q p ha, ← evalPath_q p ha']
  exact h _ _ _

namespace PathValue

@[expose] def ofCycle (hc : (Co X M).Cycle c) : PathValue X M where
  on p := evalPath p c hc
  on_trans p v := evalPath_trans p v hc

variable (u : PathValue X M)

/-- Every additive function on path classes as a degree-one cocycle. -/
def co : Co X M := q X M u.raw

theorem deg_co : (Co X M).Deg 1 u.co := (q X M).deg₀ u.deg_raw

theorem cycle_co : (Co X M).Cycle u.co := (q X M).cycle u.cycle_raw

@[simp] theorem evalPath_co : evalPath p u.co u.cycle_co = u.on p := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p => exact (evalPath_q p u.cycle_raw).trans (u.raw_edge p)

theorem co_ofCycle (hc : (Co X M).Cycle c) :
    (ofCycle hc).co = (Co X M).part 1 c :=
  evalPath_ext (cycle_co _) (hc.part 1) (deg_co _) (DG.deg_part ..)
    (fun _ _ _ ↦ by rw [evalPath_co, evalPath_part _ hc, _root_.ite_eq_left rfl]; rfl)

end PathValue

/-- If evaluation of `c` on loops vanishes, its degree-one part admits a primitive. -/
theorem part_one_boundary (hc : (Co X M).Cycle c)
    (h : ∀ x (p : PathQ x x), evalPath p c hc = 0) :
    (Co X M).Boundary ((Co X M).part 1 c) := by
  obtain ⟨s,hs⟩ := (PathValue.ofCycle hc).exists_primitive h
  rw [← PathValue.co_ofCycle hc, PathValue.co, PathValue.raw_eq_d _ s hs]
  exact ⟨_, DG.Hom.d_apply₀ ..⟩

end
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
