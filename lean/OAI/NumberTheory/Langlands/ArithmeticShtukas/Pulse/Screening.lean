module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Album
import OAI.ArithmeticGeometry.Langlands.DirectedLengthGap
import OAI.NumberTheory.Langlands.Fr.SmallJoin
import OAI.NumberTheory.Langlands.Fr.Valuation
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Whole
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Twist
import OAI.NumberTheory.Langlands.SceneBounds
import OAI.NumberTheory.Langlands.StepRegular

/-!
# Combining diagonal chips
-/

@[expose] public section
noncomputable section

open OAI.ArithmeticGeometry.Langlands

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

namespace FilmStrip

open LatticeModifications Digit Fr FieldSetup Matrix.GeneralLinearGroup

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section

variable {p : ℕ} [Fact p.Prime]
variable {c x y z : Fr p ι}

structure Cong (x y : Fr p ι) : Prop where
  forth : ∀ {d}, SubAt d x y
  back : ∀ {d}, SubAt d y x

lemma Cong.symm (h : Cong x y) : Cong y x := ⟨h.back,h.forth⟩

lemma Cong.trans (h : Cong x y) (h' : Cong y z) : Cong x z :=
  ⟨h.forth.trans h'.forth,h'.back.trans h.back⟩

lemma Cong.left (h : Cong x y) (z : Fr p ι) : Cong (z*x) (z*y) :=
  ⟨h.forth.left z,h.back.left z⟩

lemma Cong.deg (h : Cong x y) : deg x = deg y := by
  let := degreeAPI p
  exact (h.back.deg_le zero_lt_one).antisymm (h.forth.deg_le zero_lt_one)

abbrev Clean (x : Fr p ι) := Cong x 1

lemma Clean.tail (h : Clean x) (y : Fr p ι) : Cong (y*x) y := by
  simpa using h.left y

lemma Clean.inv (h : Clean x) : Clean x⁻¹ := by
  simpa using (h.tail x⁻¹).symm

lemma Clean.mul (h : Clean x) (h' : Clean y) : Clean (x*y) :=
  (h'.tail x).trans h

lemma Clean.deg (h : Clean x) : deg x = 0 := by
  let := degreeAPI p
  rw [Cong.deg h, deg_one]

lemma Clean.int (h : Clean x) (d : ℝ) : IntM d x.val := by
  simpa [SubAt] using (h.forth (d := d))

def plate (p : ℕ) [Fact p.Prime] (n : ℤ) (m : ι → ℕ) : ι → (FrameC p)ˣ :=
  fun i => betaU p n ^ m i

def chip (c : Fr p ι) (n : ℤ) (m : ι → ℕ) : Fr p ι :=
  c⁻¹ * gdiag (plate p n m)

variable (c) (n : ℤ) (m k : ι → ℕ)

omit [Fintype ι] [DecidableEq ι] in
lemma plate_int (d : ℝ) (i : ι) : IsInt d (plate p n m i).val := by
  rw [plate,Units.val_pow_eq_pow_val]
  exact (isInt_algebraMap _).pow _

lemma chip_zero : chip c n 0 = c⁻¹ := by
  rw [chip, show plate p n (0 : ι → ℕ) = 1 from funext fun _ => pow_zero _, map_one, mul_one]

lemma chip_add : chip c n (m+k) = chip c n m * gdiag (plate p n k) := by
  have : plate p n (m+k) = plate p n m * plate p n k := funext fun _ => pow_add ..
  rw [chip,this,map_mul,← mul_assoc,chip]

lemma chip_sub (d : ℝ) : SubAt d (chip c n (m+k)) (chip c n m) := by
  rw [chip_add, SubAt, inv_mul_cancel_left, val_gdiag]
  intro i j
  by_cases e : i = j <;> simp [e, plate_int]

lemma chip_col (d : ℝ) {i} (h : m i = 0) :
    (c⁻¹).val.col i ∈ span d (chip c n m) := by
  have : (chip c n m).val.col i = (c⁻¹).val.col i := by
    funext j
    simpa [chip,plate,h] using mul_gdiag (c⁻¹) (plate p n m) j i
  rw [← this]
  exact col_mem _ _ _

lemma chip_joint (d : ℝ) (h : ∀ i, m i = 0 ∨ k i = 0) :
    span d c⁻¹ ≤ span d (chip c n m) ⊔ span d (chip c n k) := by
  refine span_le_of_col (le_trans deep_le_span le_sup_left) fun i => ?_
  rcases h i with e|e
  · exact Submodule.mem_sup_left (chip_col c n m d e)
  · exact Submodule.mem_sup_right (chip_col c n k d e)

variable {c}

lemma Clean.upper (h : Clean c) (d : ℝ) : SubAt d (chip c n m) 1 :=
  .trans (by simpa [chip_zero] using chip_sub c n 0 m d) h.inv.forth

lemma Clean.chip_deg (h : Clean c) :
    Fr.deg (chip c n (m+k)) = Fr.deg (chip c n m) + Fr.deg (chip c n k) := by
  let := degreeAPI p
  rw [chip_add, deg_mul, add_right_inj, chip, deg_mul, h.inv.deg, zero_add]

lemma chip_cell_sub (hx : Clean x) (hy : Clean y) (d : ℝ)
    {i j : ι} (row : ∀ t, x i t = y j t) (w : ℕ) :
    SubAt d (chip x n (Pi.single i w)) (chip y n (Pi.single j w)) := by
  have pair (t : ι) : (y*x⁻¹) j t = if i = t then 1 else 0 := by
    calc
      _ = (x*x⁻¹) i t := by simp only [Units.val_mul, Matrix.mul_apply, row]
      _ = _ := by rw [mul_inv_cancel, Units.val_one, Matrix.one_apply]
  rw [SubAt, chip, chip, mul_inv_rev, inv_inv, ← map_inv, mul_assoc, ← mul_assoc y]
  intro s t
  rw [gdiag_mul, mul_gdiag, Pi.inv_apply]
  by_cases e : s = j
  · subst s
    rw [pair]
    split
    · next e =>
        subst t
        rw [one_mul, plate, plate, Pi.single_eq_same, Pi.single_eq_same, Units.inv_mul]
        exact isInt_one
    · rw [zero_mul,mul_zero]; exact isInt_zero
  · rw [plate, Pi.single_eq_of_ne e, pow_zero, inv_one, Units.val_one, one_mul]
    exact ((hy.mul hx.inv).int d s t).mul (plate_int ..)

lemma chip_cell_cong (hx : Clean x) (hy : Clean y) {i j : ι}
    (row : ∀ t, x i t = y j t) (w : ℕ) :
    Cong (chip x n (Pi.single i w)) (chip y n (Pi.single j w)) :=
  ⟨chip_cell_sub n hx hy _ row _, chip_cell_sub n hy hx _ (fun t => (row t).symm) _⟩

end

/-! ## Projection of any step mask -/

variable {P : PlaceTower} {E : GField} {F : FilmStrip ι E}

namespace Eye

variable (e : F.Eye P)

abbrev p := e.j.1

def n := after e.p.val F.lo

def point (u : ℝ) : ℝ := u + e.n u * logP e.p.val

open Classical in
def lens (x : ℝ) : Fr e.p.val ι :=
  if x ∈ F.strip then map e.l.fr.toRingHom (map (algebraMap _ _) (F.C x)) else 1

def view (u : ℝ) : Fr e.p.val ι :=
  Coil.twist e.p (e.n u) (e.lens (e.point u))

def mask (m : ℝ → ι → ℕ) : Track F.Λ e.j :=
  ⟨fun u => chip (e.view u) (e.n u) (m (e.point u))⟩

lemma clean_map {c : GL ι e.j.2.val.Comp} (h : Same c 1) :
    Clean (map e.l.fr.toRingHom c) := by
  constructor <;> intro d <;> rw [← map_one (map e.l.fr.toRingHom)]
  · exact e.l.subAt h.2 d
  · exact e.l.subAt h.1 d

lemma clean_lens (x : ℝ) : Clean (e.lens x) := by
  by_cases h : x ∈ F.strip
  · rw [lens,ite_eq_left h]
    exact e.clean_map (e.good.C x h)
  · rw [lens,ite_eq_right h]
    exact ⟨.refl _, .refl _⟩

lemma clean_view (u : ℝ) : Clean (e.view u) := by
  have : (e.p.val : ℝ) ≠ 0 := by exact_mod_cast e.p.property.ne_zero
  constructor <;> intro d <;>
    rw [← map_one (Coil.twist e.p (e.n u) (ι := ι)),
      ← mul_div_cancel₀ d (zpow_ne_zero (e.n u) this), view, Coil.twist_subAt]
  · exact (e.clean_lens _).forth
  · exact (e.clean_lens _).back

lemma clean_g : Clean (rat (F.Λ.fin e.p.val)) := by
  rw [Clean,← map_one (rat (p := e.p.val) (ι := ι))]
  exact ⟨subAt_rat e.good.lat.le, subAt_rat e.good.lat.ge⟩

variable {m k : ℝ → ι → ℕ}

lemma pace (m : ℝ → ι → ℕ) :
    (e.mask m).pace = height (e.mask m).path := by
  unfold Track.pace rate Track.top
  simp [e.clean_g.deg]

lemma step_n : StepOn e.n (slit e.p.val) := step_after _ _

lemma step_point {α : Type*} {f : ℝ → α} (h : Step f) :
    StepOn (fun u => f (e.point u)) (slit e.p.val) := by
  have := e.step_n.finite_image.fintype
  have shift : StepOn (fun (u : ℝ) (j : e.n '' slit e.p.val) =>
      f (u + (j.val : ℝ) * logP e.p.val)) (slit e.p.val) :=
    .pi fun _ => h.comp_add_const _ (fun _ _ => trivial)
  refine (e.step_n.pair shift).of_fiber ?_
  intro x hx y _ h
  obtain ⟨h',h⟩ := Prod.mk.inj h
  rw [point,point,← h']
  exact congrFun h ⟨_,x,hx,rfl⟩

lemma inside (hf : F.Valid) (h : Step m) : (e.mask m).Inside := by
  constructor
  · classical
    have hs : Step e.lens := (show Step (· ∈ F.strip) from Step.mem_Ioc _ _).piecewise
      ((hf.C_step.mono Set.inter_subset_right).map fun c =>
        map e.l.fr.toRingHom (map (algebraMap _ _) c)) (.const 1)
    have hv : StepOn e.view (slit e.p.val) :=
      e.step_n.map₂ (e.step_point hs) fun k l => Coil.twist e.p k l
    exact (hv.pair e.step_n).map₂ (e.step_point h) (fun a => chip a.1 a.2)
  · intro _ u _
    exact ((e.clean_view u).upper _ _ _).trans e.clean_g.back

open _root_.MeasureTheory

lemma empty : (e.mask 0).Empty := by
  change (e.mask 0).pace = 0
  rw [pace,height]
  have h (u) : deg ((e.mask 0).path u) = 0 := by
    change deg (chip _ _ 0) = _
    rw [chip_zero]
    exact (e.clean_view u).inv.deg
  simp_rw [h,Int.cast_zero,integral_zero]

lemma splice (hf : F.Valid) (h : Step m) (g : Step k)
    (sep : ∀ x i, m x i = 0 ∨ k x i = 0) :
    (e.mask m).Splice (e.mask k) (e.mask (m+k)) := by
  constructor
  · change (e.mask _).pace = (e.mask _).pace + (e.mask _).pace
    rw [pace,pace,pace,height,height,height,← integral_add
      (integrable_deg (e.inside hf h).step) (integrable_deg (e.inside hf g).step)]
    congr 1
    funext u
    rw [← Int.cast_add]
    exact congrArg _ ((e.clean_view u).chip_deg _ _ _)
  · exact fun _ _ _ => chip_sub _ _ _ _ _
  · rw [add_comm]; exact fun _ _ _ => chip_sub _ _ _ _ _
  · have hm (d : ℝ) (u : ℝ) :
        span d (rat (e.mask m).top) ≤ span d ((e.mask m).path u) ⊔ span d ((e.mask k).path u) :=
      le_trans ((e.clean_g.trans (e.clean_view u).inv.symm).forth.span)
        (chip_joint _ _ _ _ _ (sep (e.point u)))
    refine ⟨0, fun t _ => ?_⟩
    unfold twin
    simp [boxOut_zero (hm _ _)]

end Eye

section
variable (P F) in
structure Cut (m : ℝ → ι → ℕ) : Prop where
  step : Step m
  album : Album.Pieced P (fun e : F.Eye P => e.mask m)

variable {m k : ℝ → ι → ℕ}

lemma Cut.zero (hf : F.Valid) : Cut P F 0 :=
  ⟨.const _, .nil (fun e => e.inside hf (.const _)) Eye.empty⟩

lemma Cut.add (hf : F.Valid) (h : Cut P F m) (g : Cut P F k)
    (sep : ∀ x i, m x i = 0 ∨ k x i = 0) : Cut P F (m+k) := by
  have s : Step (m+k) := h.step.map₂ g.step (· + ·)
  exact ⟨s, h.album.splice g.album (fun e => e.inside hf s)
    (fun e => e.splice hf h.step g.step sep)⟩

lemma Cut.lift (hf : F.Valid) (s : Step m)
    {x : Album F.Λ (Eye.j (F := F) (P := P))}
    (hx : Album.Pieced P x)
    (h : ∀ e u, Cong ((x e).path u) ((e.mask m).path u)) :
    Cut P F m := by
  refine ⟨s, hx.lift (fun e => e.inside hf s) (fun e _ u _ => (h e u).forth) (fun e => ?_)⟩
  unfold Track.pace Track.top rate height
  simp_rw [fun u => (h e u).deg]

end
end FilmStrip

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Cutting a strip into cells
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

namespace FilmStrip

open LatticeModifications Digit Fr FieldSetup Matrix.GeneralLinearGroup

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {P : PlaceTower} {E : GField} {F : FilmStrip ι E}

lemma frob {p : Nat.Primes} {v : AbovePrime E p} (l : P.Lens E v) (x : E) :
    Witt.Frame.frob (l.fr (algebraMap _ _ x)) = l.fr (algebraMap _ _ (v.val.arFrob ℚ x)) :=
  (CpUnram.toFrame_frob p.val _).symm.trans (congrArg _ (l.frob x))

lemma turn {p : Nat.Primes} {v : AbovePrime E p} (l : P.Lens E v) (x : E) (n : ℤ) :
    Coil.turn p n (l.fr (algebraMap _ _ x)) = l.fr (algebraMap _ _ ((v.val.arFrob ℚ ^ n) x)) := by
  induction n using Coil.all_int
  · rw [Coil.turn_zero,zpow_zero]; rfl
  · rw [Coil.turn_add,Coil.turn_one,zpow_add,zpow_one,AlgEquiv.mul_apply,← frob,
      Witt.Frame.frob.injective.eq_iff]

open Set

variable {a b : ℝ} {i : ι} {w : ℕ}

def pin (a b : ℝ) (i : ι) (w : ℕ) : ℝ → ι → ℕ :=
  (Ioc a b).indicator (fun _ => Pi.single i w)

def puncture (a b : ℝ) (i : ι) (w : ℕ) : Sheet ι (Fin w) :=
  ⟨fun _ => i,fun _ => a,fun _ => b⟩

namespace Eye

variable (e : F.Eye P)

lemma folded (sub : Ioc a b ⊆ F.strip) (i : ι) (w : ℕ) (θ : Equiv.Perm ι) (u : ℝ) :
    (puncture a b i w).fold (logP e.p.val) θ (betaU e.p.val) u =
      plate _ (e.n u) (pin a b ((θ ^ e.n u) i) w (e.point u)) := by
  funext j
  rw [Sheet.fold,finprod_eq_single _ (e.n u)]
  · rw [plate,Sheet.turn,← point,pin]
    by_cases h : e.point u ∈ Ioc a b
    · rw [indicator_of_mem h,Pi.single_apply]
      simp only [Sheet.count,puncture,Sheet.band,h,and_true,Equiv.Perm.inv_def,Equiv.eq_symm_apply]
      split <;> simp_all [eq_comm]
    · simp [Sheet.count,puncture,Sheet.band,h]
  · intro k hk
    have miss : u + k * logP e.p.val ∉ Ioc a b :=
      fun hx => hk ((after_eq _).mpr ⟨(sub hx).1, (sub hx).2.trans e.good.span⟩).symm
    simp [Sheet.turn,Sheet.count,puncture,Sheet.band,miss]

lemma pair (u : ℝ) (h : e.point u ∈ F.strip) (L : Lines ι E)
    (row : ∀ j, F.C (e.point u) i j = L.coeff i j) (j : ι) :
    L.eye P e.j.2 ((L.perm (e.j.2.val.arFrob ℚ) ^ e.n u) i) j = e.view u i j := by
  rw [L.eye_eq e.l,Lines.loc,view,lens,ite_eq_left h,Coil.twist_apply]
  change e.l.fr (algebraMap _ _ (L.coeff _ _)) =
    Coil.turn _ _ (e.l.fr (algebraMap _ _ (F.C _ _ _)))
  rw [row, turn, ← map_zpow, L.law]

lemma cell (sub : Ioc a b ⊆ F.strip) (L : Lines ι E)
    (row : ∀ x ∈ Ioc a b, ∀ j, F.C x i j = L.coeff i j)
    (l : Same (L.loc e.j.2) 1) (u : ℝ) :
    Cong ((Track.scene P e.j L F.Λ (puncture a b i w)).path u)
      ((e.mask (pin a b i w)).path u) := by
  have c : Clean (L.eye P e.j.2) := by
    rw [L.eye_eq e.l]
    exact e.clean_map l
  let j := (L.perm (e.j.2.val.arFrob ℚ) ^ e.n u) i
  change Cong ((puncture a b i w).path ..) (chip _ _ _)
  rw [Sheet.path,e.folded sub, twist]
  change Cong (chip (L.eye P e.j.2) _ (pin _ _ j _ _) * _) _
  refine ((c.mul e.clean_g).tail _).trans ?_
  by_cases h : e.point u ∈ Ioc a b
  · simp only [pin, indicator_of_mem h]
    exact chip_cell_cong _ c (e.clean_view _) (e.pair u (sub h) L (row _ h)) _
  · simp only [pin, indicator_of_notMem h, chip_zero]
    exact c.inv.trans (e.clean_view _).inv.symm

end Eye

lemma cut_pin (hf : F.Valid) (ab : a < b) (sub : Ioc a b ⊆ F.strip)
    (const : ∀ x ∈ Ioc a b, F.C x = F.C b) (i : ι) (w : ℕ) :
    Cut P F (pin a b i w) := by
  have hb : b ∈ F.strip := sub ⟨ab,le_rfl⟩
  refine Cut.lift hf ((Step.mem_Ioc _ _).indicator (.const _))
    (.scene (F.lines b i) (puncture a b i w) ?_) ?_
  · intro e
    refine ⟨e.good.unram, Lines.Splits.congr ?_ ((Period.same_iff_lat_eq ..).mpr e.good.lat.symm)⟩
    refine ⟨1,?_⟩
    rw [Lines.chart,map_one,mul_one,map_one]
    exact e.good.lines b hb i
  · intro e u
    refine e.cell sub _ ?_ (e.good.lines b hb i) u
    intro x hx j
    rw [const x hx]
    exact hf.row b hb i j

lemma cut_const (hf : F.Valid) (ab : a < b) (sub : Ioc a b ⊆ F.strip)
    (const : ∀ x ∈ Ioc a b, F.C x = F.C b) (v : ι → ℕ) :
    Cut P F ((Ioc a b).indicator fun _ => v) := by
  let m (s : Finset ι) := (Ioc a b).indicator fun _ i => if i ∈ s then v i else 0
  have h (s) : Cut P F (m s) := by
    induction s using Finset.induction_on with
    | empty =>
      have : m ∅ = 0 := by ext; simp [m, indicator]; split <;> rfl
      rw [this]
      exact .zero hf
    | @insert i s hi ih =>
      have : m (insert i s) = pin a b i (v i) + m s := by
        funext x j
        by_cases h : x ∈ Ioc a b
        · by_cases e : j = i <;> simp [m,pin,h,e,hi]
        · simp [m,pin,h]
      rw [this]
      refine Cut.add hf (cut_pin hf ab sub const ..) ih fun x j => ?_
      by_cases h : x ∈ Ioc a b
      · by_cases e : j = i <;> simp [m,pin,h,e,hi]
      · simp [pin,h]
  simpa [m] using h Finset.univ

lemma cut_strip (hf : F.Valid) : Cut P F (F.strip.indicator F.power) := by
  rcases lt_or_ge F.lo F.hi with h|h; swap
  · rw [strip,Ioc_eq_empty_of_le h,indicator_empty]
    exact .zero hf
  refine (hf.C_step.pair hf.power_step).chain (P := fun a b =>
    Cut P F ((Ioc a b).indicator F.power)) h ?_ ?_
  · intro l r hl lr hr const
    have w : EqOn F.power (fun _ => F.power r) (Ioc l r) :=
      fun x hx => (Prod.mk.inj (const x hx)).2
    rw [indicator_congr w]
    exact cut_const hf lr (Ioc_subset_Ioc hl hr) (fun x hx => (Prod.mk.inj (const x hx)).1) _
  · intro l m r _ lm mr _ h₁ h₂
    have d : Disjoint (Ioc l m) (Ioc m r) :=
      disjoint_left.mpr fun _ h h' => h'.1.not_ge h.2
    rw [← Ioc_union_Ioc_eq_Ioc lm.le mr.le, indicator_union_of_disjoint d]
    refine Cut.add hf h₁ h₂ fun x i => ?_
    by_cases h : x ∈ Ioc l m
    · right; simp [disjoint_left.mp d h]
    · left; simp [h]

-- As in Ledger.played.
lemma played_beta (p : Nat.Primes) (n : ℤ) :
    Coil.ft p n (Coil.beta p).z = betaU p n := by
  apply Units.ext
  change Coil.turn p n (Coil.beta p).z.val = _
  induction n using Coil.all_int
  · rw [Coil.turn_zero]
    have h : bead p 0 = Tilt.pFlat p := by
      apply Subtype.ext
      simp [bead,Tilt.scale_one]
    simp [Coil.beta,Tag.z,Tag.standard,betaU,beta,h]
  · next k =>
      rw [Coil.turn_add,Coil.turn_one]
      have hm (r : ℚ) (m : ℕ) : Tilt.scale p (r*m) = Tilt.scale p r ^ m := by
        induction m with
        | zero => simp
        | succ m ih => rw [Nat.cast_succ, mul_add, mul_one, Tilt.scale_add, ih, pow_succ]
      have h : bead p (1+k) = bead p k ^ p.val := by
        apply Subtype.ext
        change Tilt.scale _ (_ ^ (1+k)) = Tilt.scale _ (_ ^ k) ^ p.val
        rw [← hm, add_comm, zpow_add_one₀ (by exact_mod_cast p.property.ne_zero)]
      have s : Witt.Frame.frob (betaU p k).val = (betaU p (1+k)).val := by
        simp [betaU,beta,h]
      rw [← s,Witt.Frame.frob.injective.eq_iff]

lemma Eye.path_mask (e : F.Eye P) (u : ℝ) :
    F.path e.l u = (e.mask (F.strip.indicator F.power)).path u := by
  change Coil.twist e.p (e.n u) (F.frame e.l (e.point u)) = chip _ _ _
  rw [view,lens,frame]
  by_cases h : e.point u ∈ F.strip
  · rw [ite_eq_left h, ite_eq_left h, indicator_of_mem h, chip,map_mul,map_inv]
    congr 1
    rw [Coil.twist,map_gdiag]
    congr 1
    funext i
    rw [plate,map_pow,← played_beta]
    rfl
  · rw [ite_eq_right h,ite_eq_right h,indicator_of_notMem h,chip_zero,map_one,inv_one]

lemma pieced (hf : F.Valid) : Album.Pieced P (F.album P) := by
  have : F.album P = fun e => e.mask (F.strip.indicator F.power) := by
    funext e
    exact congrArg Track.mk (funext e.path_mask)
  rw [this]
  exact (cut_strip hf).album

end FilmStrip

theorem filmAlbum : FilmAlbum where
  pieced _ _ hf := FilmStrip.pieced hf

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
