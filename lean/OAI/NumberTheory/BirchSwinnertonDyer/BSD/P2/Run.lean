module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TestDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Tick
variable (x y : Tick)

lemma width : x.pole.width = x.depth * x.cell.mass := by simp [pole]

lemma width_pos : 0 < x.pole.width :=
  x.width ▸ mul_pos x.pos (Cell.time _).mass_pos

lemma pole_pos : 0 < x.pole :=
  lt_of_le_of_ne x.nonneg (by
    intro e
    simpa [← e] using x.width_pos)

lemma pole_inf : x.pole ⊓ y.pole = 0 ↔ Disjoint x.cell.set y.cell.set := by
  rw [Set.disjoint_left]
  constructor
  · intro h t hx hy
    have h' := lt_min (pole_inr_pos.mpr hx) (pole_inr_pos.mpr hy)
    rw [← Pole.inf_apply,h] at h'
    exact lt_irrefl _ h'
  · intro h
    apply le_antisymm _ (le_inf x.nonneg y.nonneg)
    rintro (w|t)
    · simp [x.isAnchor w]
    · by_contra! e
      rw [Pole.zero_apply,Pole.inf_apply,lt_min_iff,pole_inr_pos,pole_inr_pos] at e
      exact h e.1 e.2

lemma atLevel : x.pole.AtLevel x.cell.F :=
  (Cell.time x.cell).atLevel.smul _

/-- Rescale depth. -/
def scale (a : ℝ) (h : 0 < a) : Tick :=
  ⟨x.cell, a * x.depth, mul_pos h x.pos⟩

@[simp] lemma scale_pole (a : ℝ) (h) : (x.scale a h).pole = a • x.pole :=
  mul_smul ..

@[simp] lemma scale_depth (a : ℝ) (h) : (x.scale a h).depth = a * x.depth := rfl

@[simp] lemma scale_cell (a : ℝ) (h) : (x.scale a h).cell = x.cell := rfl

lemma scale_le {a : ℝ} (ha : 0 < a) (h : a ≤ 1) : (x.scale a ha).pole ≤ x.pole := by
  rw [scale_pole]
  exact (smul_le_smul_of_nonneg_right h x.nonneg).trans_eq (one_smul ..)

end Tick

/-- Run of disjoint ticks. -/
structure TickRun where
  n : ℕ
  tick : Fin n → Tick
  disj : Pairwise fun i j => (tick i).pole ⊓ (tick j).pole = 0

namespace TickRun
variable (r : TickRun)

/-- Anchor increment of the run (sum of the individual increments). -/
def pole : Pole := ∑ i, (r.tick i).pole

lemma width : r.pole.width = ∑ i, (r.tick i).pole.width :=
  Pole.width_sum ..

lemma nonneg : 0 ≤ r.pole :=
  Finset.sum_nonneg (fun i _ => (r.tick i).nonneg)

lemma tick_le (i) : (r.tick i).pole ≤ r.pole :=
  Finset.single_le_sum (fun j _ => (r.tick j).nonneg) (Finset.mem_univ i)

lemma isAnchor : r.pole.IsAnchor := by
  intro w
  rw [pole,Pole.sum_apply]
  exact Finset.sum_eq_zero (fun i _ => (r.tick i).isAnchor w)

lemma disjoint :
    Pairwise fun i j => Disjoint (r.tick i).cell.set (r.tick j).cell.set :=
  fun _ _ hij => (Tick.pole_inf _ _).mp (r.disj hij)

lemma pole_eq {i z} (h : z ∈ (r.tick i).cell.set) :
    r.pole (.inr z) = (r.tick i).depth := by
  rw [pole,Pole.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
    Tick.pole_inr, _root_.ite_eq_left h]
  intro j _ hij
  rw [Tick.pole_inr,_root_.ite_eq_right (Set.disjoint_left.mp (r.disjoint hij.symm) h)]

lemma pole_inr_pos {z} :
    0 < r.pole (.inr z) ↔ ∃ i, z ∈ (r.tick i).cell.set := by
  simp only [pole,Pole.sum_apply,
    Finset.sum_pos_iff_of_nonneg (fun i _ => (r.tick i).nonneg _),
    Finset.mem_univ,true_and, Tick.pole_inr_pos]

lemma le_iff {a : Pole} (hn : 0 ≤ a) :
    r.pole ≤ a ↔ ∀ i, (r.tick i).pole ≤ a := by
  refine ⟨fun h i => (r.tick_le i).trans h, ?_⟩
  rintro h (w|z)
  · rw [r.isAnchor w]
    exact hn _
  · by_cases e : 0 < r.pole (.inr z)
    · obtain ⟨i, hi⟩ := r.pole_inr_pos.mp e
      simpa only [Tick.pole_inr, _root_.ite_eq_left hi, r.pole_eq hi] using h i (.inr z)
    · exact (not_lt.mp e).trans (hn _)

lemma atLevel {F : Level} (h : ∀ i, (r.tick i).cell.F ≤ F) : r.pole.AtLevel F :=
  Pole.AtLevel.sum (fun i _ => (r.tick i).atLevel.mono (h i))

lemma subset {x : Tick} (h : r.pole ≤ x.pole) (i) :
    (r.tick i).cell.set ⊆ x.cell.set :=
  (Tick.pole_le_pole.mp ((r.tick_le i).trans h)).1

lemma depth_eq {x : Tick} (h : r.pole = x.pole) (i) :
    (r.tick i).depth = x.depth := by
  rw [← r.pole_eq (r.tick i).center_mem, h, Tick.pole_inr,
    _root_.ite_eq_left (r.subset h.le i (r.tick i).center_mem)]

/-- Empty run. -/
instance : Zero TickRun := ⟨⟨0, Fin.elim0, fun i => i.elim0⟩⟩

@[simp] lemma zero_n : (0 : TickRun).n = 0 := rfl

@[simp] lemma pole_zero : pole 0 = 0 :=
  Finset.sum_eq_zero (fun i => Fin.elim0 i)

/-- Run of length one. -/
def single (x : Tick) : TickRun :=
  ⟨1, fun _ => x, fun _ _ h => (h (Subsingleton.elim ..)).elim⟩

@[simp] lemma single_n (x) : (single x).n = 1 := rfl
@[simp] lemma single_tick (x i) : (single x).tick i = x := rfl

@[simp] lemma single_pole (x) : (single x).pole = x.pole := by
  change (∑ _ : Fin 1, x.pole) = _
  simp

def scale (a : ℝ) (ha : 0 < a) : TickRun where
  n := r.n
  tick i := (r.tick i).scale a ha
  disj := fun _ _ h => (Tick.pole_inf _ _).mpr (r.disjoint h)

@[simp] lemma scale_n (a ha) : (r.scale a ha).n = r.n := rfl
@[simp] lemma scale_tick (a ha i) : (r.scale a ha).tick i = (r.tick i).scale a ha := rfl

@[simp] lemma scale_pole (a ha) : (r.scale a ha).pole = a • r.pole := by
  change ∑ i, ((r.tick i).scale a ha).pole = _
  simp [pole, Finset.smul_sum]

/-- A finite family of disjoint ticks defines a run. -/
def of {I : Type*} [Fintype I] (f : I → Tick)
    (hf : Pairwise fun i j => (f i).pole ⊓ (f j).pole = 0) : TickRun where
  n := Fintype.card I
  tick i := f ((Fintype.equivFin I).symm i)
  disj := fun _ _ h => hf ((Fintype.equivFin I).symm.injective.ne h)

variable {I : Type*} [Fintype I] (f : I → Tick)
    (hf : Pairwise fun i j => (f i).pole ⊓ (f j).pole = 0)

lemma of_ticks (i) : ∃ j, (of f hf).tick i = f j :=
  ⟨_,rfl⟩

@[simp] lemma of_pole : (of f hf).pole = ∑ i, (f i).pole :=
  (Fintype.equivFin I).symm.sum_comp (fun i => (f i).pole)

end TickRun

namespace Pole.IsAnchor

variable {a : Pole} {F : Level} {s : Finset Cell}

lemma run_of_adapted (h : a.IsAnchor) (hn : 0 ≤ a) (ha : a.Adapted s) (hs : Cell.Partition s F) :
    ∃ r : TickRun, r.pole = a ∧ ∀ i, Cell.time (r.tick i).cell ∈ s := by
  let t := s.filter (fun c => 0 < a c.center)
  have mem (i : ↥t) : (i : Cell) ∈ s :=
    (Finset.mem_filter.mp i.property).1
  have hex : ∀ i : ↥t, ∃ x : Tick, Cell.time x.cell = i.val ∧ x.depth = a i.val.center := by
    rintro ⟨c,hc⟩
    have hc' : 0 < a c.center := (Finset.mem_filter.mp hc).2
    cases c with
    | place K v => exact absurd (h _) hc'.ne'
    | time c => exact ⟨⟨c,_,hc'⟩, rfl, rfl⟩
  choose f hc hd using hex
  have hf : Pairwise fun i j => (f i).pole ⊓ (f j).pole = 0 := by
    intro i j hij
    apply (Tick.pole_inf _ _).mpr
    have hdisj := hs.disjoint (mem i) (mem j) (fun e => hij (Subtype.ext e))
    rw [← hc, ← hc] at hdisj
    exact Set.disjoint_left.mpr (fun _ hx hy =>
      Set.disjoint_left.mp hdisj ⟨_,hx,rfl⟩ ⟨_,hy,rfl⟩)
  refine ⟨TickRun.of f hf, ?_, ?_⟩
  · rw [TickRun.of_pole]
    simp only [Tick.pole, TimeCell.pole, hd, hc]
    refine (t.sum_attach (fun c => a c.center • c.pole)).trans ?_
    refine Eq.trans ?_ (ha.expand hs).symm
    unfold t
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    split
    · rfl
    next h' => rw [le_antisymm (not_lt.mp h') (hn _), zero_smul]
  · intro i
    obtain ⟨j, he⟩ := TickRun.of_ticks f hf i
    rw [he,hc]
    exact mem _

lemma run (h : a.IsAnchor) (hn : 0 ≤ a) : ∃ r : TickRun, r.pole = a := by
  obtain ⟨_,_,hs,ha⟩ := a.exists_adapted
  obtain ⟨r,e,_⟩ := h.run_of_adapted hn ha hs
  exact ⟨r,e⟩

lemma level_run (h : a.IsAnchor) (hn : 0 ≤ a) (ha : a.AtLevel F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : TickRun, r.pole = a ∧
      ∀ i, (r.tick i).cell.F = F ∧ (r.tick i).cell.dur ≤ δ := by
  obtain ⟨s,hs,had,hd⟩ := Pole.exists_partition_level {a} F (by simpa) hδ
  obtain ⟨r,e,hr⟩ := h.run_of_adapted hn (had _ (Finset.mem_singleton_self _)) hs
  exact ⟨r,e,fun i => ⟨hs.level _ (hr i), hd _ (hr i)⟩⟩

lemma fine_run (h : a.IsAnchor) (hn : 0 ≤ a) (F : Level) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : TickRun, r.pole = a ∧
      ∀ i, F ≤ (r.tick i).cell.F ∧ (r.tick i).cell.dur ≤ δ := by
  obtain ⟨K,hK⟩ := a.exists_atLevel
  obtain ⟨r,e,hr⟩ := h.level_run hn (hK.mono (show K ≤ K ⊔ F from le_sup_left)) hδ
  exact ⟨r,e,fun i => ⟨(hr i).1.symm ▸ le_sup_right, (hr i).2⟩⟩

end Pole.IsAnchor

namespace Profile

variable {p q : Profile} {r s : TickRun} {A A' B : Pole}

lemma covers_run_left (hb : B.IsAnchor) :
    p.Covers r.pole B ↔ ∀ i, p.Covers (r.tick i).pole B := by
  refine ⟨fun h i => h.mono le_rfl (r.tick_le i) le_rfl (r.tick i).isAnchor hb, ?_⟩
  intro h
  refine ⟨r.isAnchor, hb, ?_⟩
  intro u v hu hv
  obtain ⟨i,hi⟩ := r.pole_inr_pos.mp ((Pole.thick_pos _ _).mp hu)
  have he : r.pole.thick u = (r.tick i).pole.thick u := by
    rw [Tick.thick_eq hi, Pole.thick,r.pole_eq hi]
  rw [he] at hu ⊢
  exact (h i).bound _ _ hu hv

lemma covers_run_right (ha : A.IsAnchor) :
    p.Covers A s.pole ↔ ∀ i, p.Covers A (s.tick i).pole := by
  have e (X) : p.Covers A X ↔ p.transpose.Covers X A :=
    ⟨Covers.transpose, fun h => by simpa only [transpose_transpose] using h.transpose⟩
  simp_rw [e, covers_run_left ha]

lemma covers_runs :
    p.Covers r.pole s.pole ↔ ∀ i j, p.Covers (r.tick i).pole (s.tick j).pole := by
  rw [covers_run_left s.isAnchor]
  exact forall_congr' (fun i => covers_run_right (r.tick i).isAnchor)

lemma Covers.inf_nonpos (h : p.Covers A B) (h' : q.Covers A' B)
    (hb : ¬ B ≤ 0) (hd : p ⊓ q ≤ 0) :
    A ⊓ A' ≤ 0 := by
  obtain ⟨v,hv⟩ : ∃ v, 0 < B.thick v := by
    contrapose! hb
    rintro (w|v)
    · exact (h.right w).le
    · exact le_of_not_gt fun e => (hb v).not_gt ((Pole.thick_pos _ _).mpr e)
  rintro (w|u)
  · simp [h.left w]
  · by_contra! e
    rw [Pole.zero_apply, ← Pole.thick_pos, Pole.thick_inf, lt_min_iff] at e
    have := thick_mono u v hd
    rw [thick_inf,thick_zero] at this
    exact this.not_gt (lt_min
      ((add_pos e.1 hv).trans_le (h.bound _ _ e.1 hv))
      ((add_pos e.2 hv).trans_le (h'.bound _ _ e.2 hv)))

lemma Covers.inf_eq (h : p.Covers A B) (h' : q.Covers A' B)
    (hb : 0 < B) (hd : p ⊓ q ≤ 0) (ha : 0 ≤ A) (ha' : 0 ≤ A') :
    A ⊓ A' = 0 :=
  (h.inf_nonpos h' hb.not_ge hd).antisymm (le_inf ha ha')

end Profile
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
