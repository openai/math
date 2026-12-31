module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.RescueCard
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Linear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory

/-!
# Extracting the resonant price leaders

In the studio prescription interface, we
singled out the part of the change in the surrogate density which should
allow us to make corrections: `response`. It's a formal sum-over-degrees
calculation with quite special properties. Here we collect and apply these.
The main one is exact additivity of the terms we're keeping.

* `Recordable.add_eff`: marker-linear terms depend additively on the program.
* `edit_{space,program}`: reduction of change estimates to non-leading terms.
* `Takes.response_add`, `response_pair`: covariance.
* `Draft.realize`, `Draft.fit_realize`: real solutions from complex ones.
* `Armor.head`, `Armor.response`: tape preservation.

### Trick

The recordable-studio property detects additivity in the program data in the
coefficients using only one marker stamp; use a tape remembering an addition
identity. This avoids any need to reason directly about the solver.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc
open scoped Classical

variable [Zoom] {s : Studio} {a : Sky}

/-! ## Additivity -/

@[expose] def ClearTriangle (s : Studio) (a : Sky) : Prop :=
  s.air.Clear (fun _ : Seat (Fin 3) Empty => a)

namespace Triangle

open Hull

private abbrev F := Strip (Fin 3) Empty

private def pull (j : Fin 3) (f : F) : F :=
  fun _ => f j

private def T (n : ℕ) (f : F) : Prop :=
  Good f ∧
  (n = 0 → f = pull 0 f) ∧
  (n = 1 → pull 2 f = pull 0 f + pull 1 f)

private theorem stable [HullTheory] (n : ℕ) : Stable (T n) := by
  have p (j : Fin 3) : IsNormal (pull j) := normal_pull _ (fun _ => LiftsOn.id)
  by_cases h : n = 0
  · subst n
    apply (stable_good.comap_eq isNormal_id (p 0)).congr
    intro; simp [T]
  by_cases h' : n = 1
  · subst n
    apply (stable_good.comap_eq (p 2) ((p 0).add (p 1))).congr
    intro; simp [T]
  exact stable_good.congr (by intro; simp [T, h, h'])

private theorem map {M : F → F} (hm : IsNormal M)
    (hp : ∀ j f, pull j (M f) = M (pull j f))
    {n : ℕ} {f : F} (hf : T n f) :
    T n (M f) := by
  refine ⟨hm.good hf.1, fun h => (congrArg M (hf.2.1 h)).trans (hp ..).symm, fun h => ?_⟩
  have good (j) : Good (pull j f) := fun _ => hf.1 j
  rw [hp, hp, hp, hf.2.2 h]
  exact hm.map_add (good _) (good _) (hf.2.2 h ▸ good _)

private theorem mul {n m : ℕ} {f g : F} (hf : T n f) (hg : T m g) :
    T (n+m) (f*g) := by
  have prod j : pull j (f*g) = pull j f * pull j g := rfl
  have rep {f} (hf : T 0 f) (j) : pull j f = f :=
    (congrArg (pull j) (hf.2.1 rfl)).trans (hf.2.1 rfl).symm
  refine ⟨fun b => (hf.1 b).mul (hg.1 b), fun h => ?_, fun h => ?_⟩
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
    rw [prod, rep hf, rep hg]
  · rw [prod, prod, prod]
    rcases show n = 0 ∧ m = 1 ∨ n = 1 ∧ m = 0 by omega with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [rep hf, rep hf, rep hf, hg.2.2 rfl, mul_add]
    · rw [rep hg, rep hg, rep hg, hf.2.2 rfl, add_mul]

private theorem one : T 0 1 :=
  ⟨fun _ => .const _, fun _ => rfl, by simp⟩

private theorem deck [HullTheory] (sp : s.Specs) (clear : s.ClearTriangle a) :
    s.Deck (fun _ => a) (fun d : MI (s.Tag Unit) => T (s.count s.marker d)) where
  mild b i := ⟨a i, 0, Price.zero, by intro; simp⟩
  sound := {
    down := s.down_domain
    stable := fun _ => stable _
    one := by rw [count_zero]; exact one
    mul := by intro _ _ _ _ _ hf hg; rw [count_add]; exact mul hf hg
    signal := by
      intro f h; rw [count_zero]
      exact ⟨clear.1 f h, fun _ => rfl, by simp⟩
    echo := fun h _ hf => map (clear.2 _ h) (fun _ _ => rfl) hf
    translate := by
      refine ⟨0, ?_⟩; intro d f _ hf h _
      have nm : IsNormal (Strip.shift h : F → F) :=
        normal_pull _ (fun _ => LiftsOn.id.fst.pair (LiftsOn.id.snd.add (.const h)))
      exact map nm (fun _ _ => rfl) hf }
  wave hi := by
    rw [count_basis_inr, ite_eq_right]
    · exact one
    · rintro ⟨j, rfl⟩
      exact sp.not_wave j hi

omit [Zoom] in
private theorem unify {R : Type} [Prices R] {f : Fin 3 → R}
    (hf : ∀ i, ∃ q, Price q (f i)) : ∃ q, ∀ i, Price q (f i) := by
  choose q h using hf
  obtain ⟨j, -, hle⟩ := Finset.exists_min_image Finset.univ q Finset.univ_nonempty
  exact ⟨q j, fun i => (h i).mono (hle i (Finset.mem_univ i))⟩

private theorem script [RawTheory]
    (g : MF) (f : Fin 3 → s.Program) (h : ∀ j, (s.single a g (f j)).Fine)
    (e : f 2 = f 0 + f 1) :
    Scene.Script ⟨fun i => s.single a g (f i.1)⟩ (fun _ => a)
      (fun d => T (s.count s.marker d)) where
  sky _ := rfl
  fine := {
    head := fun i => (h i.1).head
    g_uniform := fun hd j => uniform_inert ((h j).g_uniform hd)
    f_uniform := fun k j => uniform_inert ((h j).f_uniform k)
    g_bounded := by
      intro d hd; obtain ⟨q, hq⟩ := (h 0).g_bounded hd
      exact ⟨q, fun _ => hq⟩
    f_bounded := by
      intro k; obtain ⟨q, hq⟩ := unify (fun j => (h j).f_bounded k)
      exact ⟨q, fun i => hq i.1⟩ }
  g := by
    intro d hd i j
    refine ⟨fun b =>
      (uniform_inert (RawTheory.uniform_matrix.mp ((h b).g_uniform hd) i j)).lifts,
      fun _ => rfl, fun h1 => ?_⟩
    have hz : d ≠ 0 := by rintro rfl; simp at h1
    have hn : d ≠ MI.basis (.inl ()) := by rintro rfl; simp at h1
    funext _ z
    change (s.single a g (f 2)).g d z.2 i j =
      (s.single a g (f 0)).g d z.2 i j + (s.single a g (f 1)).g d z.2 i j
    rw [single_other _ _ _ _ hz hn, single_other _ _ _ _ hz hn, single_other _ _ _ _ hz hn]
    exact (add_zero _).symm
  f := by
    intro k
    rw [count_basis_inr, ite_eq_left (show s.stamp k ∈ s.marker from ⟨k,rfl⟩)]
    refine ⟨fun b => (uniform_inert ((h b).f_uniform k)).lifts, by simp, fun _ => ?_⟩
    exact congrArg (fun p : s.Program => fun (_ : Fin 3) (z : Perch Empty) => p k z.2) e

end Triangle

theorem Recordable.add_eff [RawTheory] [HullTheory]
    (R : s.Recordable) (sp : s.Specs) (c : s.ClearTriangle a)
    {g : MF} {f u : s.Program}
    (hf : (s.single a g f).Fine) (hu : (s.single a g u).Fine)
    (hadd : (s.single a g (f+u)).Fine)
    {d} (hd : d.size ≤ s.cap) (hm : s.count s.marker d = 1) :
    (s.single a g (f+u)).eff d = (s.single a g f).eff d + (s.single a g u).eff d := by
  have ok := R.eff (Triangle.deck sp c)
    (Triangle.script g ![f,u,f+u]
      (by intro j; fin_cases j; exact hf; exact hu; exact hadd) rfl)
    (d := d) ⟨hd,hm.le⟩
  funext x
  exact Matrix.ext fun i j => congrFun (congrFun ((ok i j).2.2 hm) 0) (0,x)

/-! ## Eff comparisons -/

section
variable {g g' : MF} {f u : s.Program} {d : MI (s.Tag Unit)}
local notation "L" => MI.basis (Sum.inl () : s.Tag Unit)

/-- Changing the metric does not affect degrees with no user tag. -/
theorem eff_eq_right (a : Sky) (f : s.Program) (hne : ¬L ≤ d) :
    (s.single a g f).eff d = (s.single a g' f).eff d := by
  refine Take.eff_congr rfl ?_ (fun _ _ _ => rfl)
  intro e he
  by_cases hz : e = 0
  · rw [hz, single_head, single_head]
  have hne' : e ≠ L := fun h => hne (h ▸ he)
  rw [single_other _ _ _ _ hz hne', single_other _ _ _ _ hz hne']

/-- Changing the program does not affect degrees with no marker stamp. -/
theorem Works.eff_eq_left (ws : s.Works)
    (ht : (s.single a g f).Fine) (ht' : (s.single a g u).Fine)
    (hd : d.size ≤ s.cap) (hm : s.count s.marker d = 0) :
    (s.single a g f).eff d = (s.single a g u).eff d :=
  Take.eff_congr rfl (fun _ _ => rfl) fun _ he =>
    ws.seed_no_marker ht ht' rfl (s.down_domain.mem hd he)
      (Nat.eq_zero_of_le_zero ((s.count_mono _ he).trans_eq hm))

variable [RawTheory] [Logic.Theory]

/-- The surrogate equation of a single call consists precisely of
the effective equation's terms with ≤ one marker. -/
theorem Works.surrogate_eq (ws : s.Works) (ht : (s.single a g f).Fine) :
    (s.single a g f).F1 =
      ∑ e ∈ MI.cap s.cap, if s.Keep e then (s.single a g f).eff e else 0 := by
  apply Finset.sum_congr rfl; intro e he
  rw [Series.add_apply]
  by_cases h : s.Keep e
  · rw [ite_eq_left h, Take.bill_keep _ h, ws.eff_eq ht (MI.mem_cap.mp he)]
  rw [ite_eq_right h, Take.bill_kill _ h, add_zero]
  exact ws.bare_single s.marker a g f (by unfold Keep at h; omega)

omit [RawTheory] [Logic.Theory] in
private theorem bare_left (ws : s.Specs) (a : Sky) (g : MF) (f : s.Program) :
    (s.single a g f).bare L = Raw.L s.Λ (s.venue a) (g - s.venue a) := by
  have bg : ∀ z, Logic.Background s.w ((s.single a g f).meter 0 z) := by
    rw [Take.meter_apply, single_head]
    exact fun z => ws.venue_background a z.2
  rw [Take.bare_apply, Logic.dens_basis _ bg (by rw [Take.meter_apply]; exact Clocks.free_inert _),
    Take.meter_apply, Take.meter_apply, single_head, single_entry]
  rfl

/-- The derivative comes exactly from the user-tag basis degree. -/
theorem Works.left (ws : s.Works)
    (ht : (s.single a g f).Fine) (ht' : (s.single a g' f).Fine) :
    (s.single a g f).eff L - (s.single a g' f).eff L =
      Raw.L s.Λ (s.venue a) (g - g') := by
  have hd : MI.size L ≤ s.cap := by rw [MI.size_basis]; exact ws.cap_pos
  have cor : (s.single a g f).corr L = (s.single a g' f).corr L := by
    refine Take.corr_causal rfl ?_ rfl
    intro e he
    have sz := MI.size_lt_size he
    rw [MI.size_basis] at sz
    rw [MI.size_eq_zero.mp (show e.size = 0 by omega), single_head, single_head]
  have hg := ht.g_uniform hd; have hg' := ht'.g_uniform hd
  rw [single_entry] at hg hg'
  rw [ws.eff_eq ht hd, ws.eff_eq ht' hd, cor, add_sub_add_right_eq_sub,
    bare_left ws.toSpecs, bare_left ws.toSpecs,
    ← RawTheory.L_sub hg hg', sub_sub_sub_cancel_right]

theorem edit_space (ws : s.Works)
    (ht : (s.single a g f).Fine) (ht' : (s.single a g' f).Fine)
    {q : ℝ} (rest : ∀ d, d.size ≤ s.cap → 2 ≤ d.size →
      Price q ((s.single a g f).eff d - (s.single a g' f).eff d)) :
    Price q ((s.single a g f).F1 - (s.single a g' f).F1 - Raw.L s.Λ (s.venue a) (g-g')) := by
  let lin (d) := if d = L then Raw.L s.Λ (s.venue a) (g-g') else 0
  have hm : L ∈ MI.cap s.cap := MI.mem_cap.mpr (by rw [MI.size_basis]; exact ws.cap_pos)
  have sel : Raw.L s.Λ (s.venue a) (g-g') = ∑ d ∈ MI.cap s.cap, lin d := by
    rw [Finset.sum_eq_single_of_mem _ hm (fun _ _ hn => ite_eq_right hn)]
    exact (ite_eq_left rfl).symm
  rw [ws.surrogate_eq ht, ws.surrogate_eq ht', sel,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Price.sum; intro d hd
  unfold lin
  by_cases hn : d = L
  · subst d
    rw [ite_eq_left rfl, ite_eq_left (s.keep_basis _), ite_eq_left (s.keep_basis _), ws.left ht ht', sub_self]
    exact Price.zero
  rw [ite_eq_right hn, sub_zero]
  split
  · by_cases hs : 2 ≤ d.size
    · exact rest d (MI.mem_cap.mp hd) hs
    have ne : ¬ L ≤ d := fun h => hn (MI.eq_of_le_size h (by rw [MI.size_basis]; omega)).symm
    rw [eff_eq_right (g' := g') _ _ ne, sub_self]
    exact Price.zero
  · rw [sub_self]; exact Price.zero

theorem edit_program [HullTheory] (ws : s.Works) (R : s.Recordable)
    (c : s.ClearTriangle a)
    (ht : (s.single a g f).Fine) (hu : (s.single a g u).Fine)
    (hadd : (s.single a g (f+u)).Fine)
    {drive : Set s.Stamp}
    {q : ℝ} (rest : ∀ d, d.size ≤ s.cap → s.count s.marker d = 1 →
      Price q ((s.single a g u).eff d -
        if s.Front drive d then (s.single a (s.venue a) u).eff d else 0)) :
    Price q ((s.single a g (f+u)).F1 - (s.single a g f).F1 - s.head drive a u) := by
  rw [ws.surrogate_eq hadd, ws.surrogate_eq ht, head, Finset.sum_filter,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Price.sum; intro d hd
  rw [MI.mem_cap] at hd
  by_cases hm : s.count s.marker d = 1
  · have keep : s.Keep d := hm.le
    rw [ite_eq_left keep, ite_eq_left keep, R.add_eff ws.toSpecs c ht hu hadd hd hm,
      add_sub_cancel_left]
    exact rest d hd hm
  have hn : ¬ s.Front drive d := fun h => hm h.1
  rw [ite_eq_right hn, sub_zero]
  split
  · next h =>
      rw [ws.eff_eq_left hadd ht hd (by unfold Keep at h; omega), sub_self]
      exact Price.zero
  · rw [sub_self]; exact Price.zero

end

/-! ## Additivity and conjugation of the response -/

namespace Rescue
open scoped ComplexConjugate

/-- A globally bounded and uniformly broad field, at input room width. -/
structure Stock (s : Studio) {R S : Type} [Prices R] [Reps R S] [Arcs R]
    (f : K4 → R) : Prop where
  wide : UniformZ s.room f
  bounded : ∃ q, Price q f

namespace Stock

variable [RawTheory] {R S : Type} [AddCommGroup R] [Module K R]
  [Prices R] [Arcs R] [Cart R]
  [Reps R S] [AddCommGroup S] [Module ℝ S] [RepsCart R S]

theorem zero : Stock s (0 : K4 → R) :=
  ⟨RawTheory.of_const 0, 0, Price.zero⟩

theorem add {f g : K4 → R} (hf : Stock s f) (hg : Stock s g) :
    Stock s (f + g) where
  wide := RawTheory.add hf.wide hg.wide
  bounded :=
    let ⟨_, h⟩ := hf.bounded
    let ⟨_, k⟩ := hg.bounded
    ⟨_, (h.mono (min_le_left _ _)).add (k.mono (min_le_right _ _))⟩

end Stock

variable {drive : Set s.Stamp} {h h' : MF} {f f' : s.Program}

abbrev Leads (f : s.Program) : Prop := ∀ j, Stock s (f j)

theorem stock_venue (sp : s.Specs) (a : Sky) : Stock s (s.venue a) :=
  ⟨sp.venue_uniform a, _, sp.venue_price a⟩

section
variable [RawTheory]

theorem Leads.zero : Leads (0 : s.Program) := fun _ => Stock.zero

theorem Leads.add (hf : Leads f) (hg : Leads f') : Leads (f + f') :=
  fun j => (hf j).add (hg j)

theorem Leads.fine (hf : Leads f) (sp : s.Specs) (hh : Stock s h) :
    (s.single a h f).Fine :=
  sp.fine_single hh.wide hh.bounded (fun j => (hf j).wide) fun j => (hf j).bounded

theorem Leads.fine_venue (hf : Leads f) (sp : s.Specs) :
    (s.single a (s.venue a) f).Fine :=
  hf.fine sp (stock_venue sp a)

end

/-- For using the head on a subspace of programs. -/
structure Takes (s : Studio) (a : Sky) : Prop where
  works : s.Works
  recordable : s.Recordable
  clear : s.ClearTriangle a

namespace Takes

variable [RawTheory] [HullTheory] (t : Takes s a)
include t

theorem head_add (hf : Leads f) (hg : Leads f') :
    s.head drive a (f + f') = s.head drive a f + s.head drive a f' := by
  have sp := t.works.toSpecs
  rw [head, head, head, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro d hd
  obtain ⟨hd, hm⟩ := Finset.mem_filter.mp hd
  exact t.recordable.add_eff sp t.clear (hf.fine_venue sp) (hg.fine_venue sp)
    ((hf.add hg).fine_venue sp) (MI.mem_cap.mp hd) hm.1

theorem head_zero : s.head drive a 0 = 0 :=
  add_left_cancel ((t.head_add Leads.zero Leads.zero).symm.trans (by rw [zero_add, add_zero]))

theorem response_add (hh : Stock s h) (hh' : Stock s h') (hf : Leads f) (hf' : Leads f') :
    s.response drive a (h + h') (f + f') =
      s.response drive a h f + s.response drive a h' f' := by
  rw [response, t.head_add hf hf', RawTheory.L_add hh.wide hh'.wide]
  exact add_add_add_comm _ _ _ _

end Takes

section

variable [RawTheory] {ι : Type} {u : ι → s.Program} {I : Finset ι}

theorem Leads.sum (h : ∀ i ∈ I, Leads (u i)) : Leads (∑ i ∈ I, u i) := by
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun _ hj => h _ (Finset.mem_insert_of_mem hj)))

theorem Takes.head_sum [HullTheory] (t : Takes s a) (h : ∀ i ∈ I, Leads (u i)) :
    s.head drive a (∑ i ∈ I, u i) = ∑ i ∈ I, s.head drive a (u i) := by
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, t.head_zero]
  | insert i I hi ih =>
    have hu : ∀ j ∈ I, Leads (u j) := fun _ hj => h _ (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, t.head_add (h i (Finset.mem_insert_self ..))
      (Leads.sum hu), ih hu]

end

theorem head_pair [RawTheory] (ws : s.Works)
    (flip : ∀ i, s.flipStamp i ∈ drive ↔ i ∈ drive)
    (hf : Leads f) (hf' : Leads f') (pair : s.PairedProgram f f')
    (x i j) : conj (s.head drive a f x i j) = s.head drive a f' x i j := by
  have pair := ws.pair (hf.fine_venue ws.toSpecs) (hf'.fine_venue ws.toSpecs)
    (ws.pair_single (ws.venue_real a) pair)
  let F := (MI.cap s.cap).filter (s.Front drive)
  have inv : ∀ d ∈ F, s.flip d ∈ F := by
    intro d hd
    simpa only [F, Finset.mem_filter, MI.mem_cap, Front, ws.size_flip,
      ws.count_flip ws.toSpecs.flip_marker, ws.count_flip flip] using hd
  simp only [head, Finset.sum_apply, Matrix.sum_apply, map_sum]
  exact Finset.sum_nbij' _ _ inv inv (fun d _ => ws.flip_twice d) (fun d _ => ws.flip_twice d)
    fun _ hd => pair.eff (MI.mem_cap.mp (Finset.mem_filter.mp hd).1) x i j

theorem response_pair [RawTheory] (ws : s.Works)
    (flip : ∀ i, s.flipStamp i ∈ drive ↔ i ∈ drive)
    (hh : Stock s h) (hh' : Stock s h') (hf : Leads f) (hf' : Leads f')
    (ph : ∀ x i j, conj (h x i j) = h' x i j) (pf : s.PairedProgram f f')
    (x i j) : conj (s.response drive a h f x i j) = s.response drive a h' f' x i j := by
  have ph' y k l :
      conj ((h + s.venue a) y k l) = (h' + s.venue a) y k l := by
    rw [Pi.add_apply, Pi.add_apply, Matrix.add_apply, Matrix.add_apply, map_add, ph, ws.venue_real]
  have stock := stock_venue ws.toSpecs a
  have pair := ws.pair (hf.fine ws.toSpecs (hh.add stock) (a := a))
    (hf'.fine ws.toSpecs (hh'.add stock)) (ws.pair_single ph' pf)
  have hd : (MI.basis (Sum.inl () : s.Tag Unit)).size ≤ s.cap := by
    rw [MI.size_basis]; exact ws.cap_pos
  have left := pair.bare hd x i j
  rw [ws.flip_basis, show s.flipTag (.inl ()) = .inl () from rfl,
    bare_left ws.toSpecs, bare_left ws.toSpecs, add_sub_cancel_right, add_sub_cancel_right] at left
  simp only [response, Pi.add_apply, Matrix.add_apply, map_add,
    head_pair ws flip hf hf' pf, left]

/-! ## From complex to real solutions

It is enough for the internal prescription problem to solve for the
demanded density *without* requiring the reply to respect reality.
Here we prove the reduction (including synchrony and tape).
-/

section

variable [Request] [Design] [Forecast] {y : Year} {k : Year.Rank}
variable {β ρ : Type} [Finite ρ] {b : Booth s} {o : Order β ρ} {q : ℝ}

theorem Armor.stable (A : Armor y b o) : Hull.Stable o.P :=
  A.sound.stable (Set.mem_univ _)

variable {g : Strip β ρ} {X : Seat β ρ → MF} {F : Seat β ρ → s.Program}

section

variable [RawTheory] (A : Armor y b o) (room : y.x * c 75 ≤ s.room)
include A room

theorem Armor.slice (hg : o.P g) (i : Seat β ρ) :
    UniformZ s.room (fun x => g i.1 (i.2,x)) :=
  uniform_freeze (RawTheory.mono (A.wide hg _) room) i.2

theorem Armor.stock (hx : ∀ i j, o.P (fun t z => X (t,z.1) z.2 i j))
    (l) (h : Price q (X l)) : Stock s (X l) where
  wide := uniform_matrix.mpr (fun i j => A.slice room (hx i j) l)
  bounded := ⟨_, h⟩

theorem Reply.stock (r : Reply drive y k b o q X F) (l) : Stock s (X l) :=
  A.stock room r.space.rows _ (r.cost l).metric

theorem Reply.leads (r : Reply drive y k b o q X F) (l) : Leads (F l) :=
  fun m => ⟨A.slice room (r.signal.fields m) l, _, (r.cost l).program m⟩

end

/-- Like Reply but before imposing reality. -/
structure Draft (drive : Set s.Stamp) (y : Year) (k : Year.Rank) (b : Booth s)
    (o : Order β ρ) (q : ℝ) (X : Seat β ρ → MF) (F : Seat β ρ → s.Program) : Prop where
  symm (i x) : (X i x).IsSymm
  outside (i) {m} : m ∉ b.slots → F i m = 0
  rows (i j) : o.P (fun t z => X (t,z.1) z.2 i j)
  fields (m) : o.P (fun t z => F (t,z.1) m z.2)
  matrix {i j φ} : o.pair i j φ → ∀ x, X j (φ.pos x) = φ.mat (X i x)
  rotate {i j φ} : o.pair i j φ → ∀ m x, F j m (φ.pos x) = F i m x
  cost (i) : Cost drive y k q (X i) (F i)

/-- The enclosure respects reality. -/
structure Balance (drive : Set s.Stamp) (b : Booth s) : Prop where
  flip (i) : s.flipStamp i ∈ drive ↔ i ∈ drive
  slots (j) : s.flipSlot j ∈ b.slots ↔ j ∈ b.slots

omit [Finite ρ] [Request] [Design] [Forecast] in
theorem Balance.stamp (bal : Balance drive b) (sp : s.Specs) (m) :
    s.stamp (s.flipSlot m) ∈ drive ↔ s.stamp m ∈ drive := by
  rw [sp.stamp_flipSlot, bal.flip]

namespace Draft

def mirror (X : Seat β ρ → MF) : Seat β ρ → MF :=
  fun i x => (X i x).map conj

def dual (F : Seat β ρ → s.Program) : Seat β ρ → s.Program :=
  fun i m x => conj (F i (s.flipSlot m) x)

private def avg {M : Type} [Add M] [SMul KC M] (a b : M) := (2 : KC)⁻¹ • (a+b)

def fixSpace (X : Seat β ρ → MF) : Seat β ρ → MF := avg X (mirror X)

def fixSignal (F : Seat β ρ → s.Program) : Seat β ρ → s.Program := avg F (dual F)

variable (sp : s.Specs) (bal : Balance drive b) (A : Armor y b o) (r : Draft drive y k b o q X F)

omit [Finite ρ] [Request] [Design] [Forecast] in
private theorem pair (sp : s.Specs) (i) : s.PairedProgram (F i) (dual F i) := by
  intro m x
  rw [dual, sp.flipSlot_twice]

include sp bal A r in
private theorem reflected : Draft drive y k b o q (mirror X) (dual F) where
  symm i x := (r.symm i x).map _
  outside i {_} hm := by
    funext x
    rw [dual, r.outside i ((bal.slots _).not.mpr hm)]
    exact map_zero _
  rows i j := A.star (r.rows i j)
  fields m := A.star (r.fields _)
  matrix {i _ φ} hp x := by
    rw [mirror, mirror, r.matrix hp x]
    let C : Rotate.Map := ⟨.ident,true⟩
    have e : (C.scalar : KC → KC) = conj := funext fun z => C.scalar_apply z
    rw [← e]
    exact C.scalar_map_mat (X i x) φ
  rotate hp m x := by rw [dual, dual, r.rotate hp _ x]
  cost i := {
    metric := fun x j l => Price.conj (price_matrix_iff.mp ((r.cost i).metric.apply x) j l)
    program := by
      intro m
      have e : charge drive y k (s.flipSlot m) = charge drive y k m := by
        rw [charge, charge]
        simp only [bal.stamp sp]
      rw [← e]
      exact fun x => (((r.cost i).program _).apply x).conj }

section
omit [Finite ρ] [Request] [Design] [Forecast]

variable {M : Type} [AddCommGroup M] [Module KC M] {x z : M}

private theorem avg_twice : avg x z + avg x z = x + z := by
  rw [avg, ← add_smul, inv_eq_one_div, add_halves, one_smul]

variable [Prices M] [PriceSMul KC M]

private theorem price_half (p : Price q x) : Price q ((2 : KC)⁻¹ • x) := by
  have h : Price 0 ((2 : KC)⁻¹) := by simpa [map_ofNat] using (Price.real (2⁻¹)).ofK
  exact zero_add q ▸ h.smul p

private theorem price_avg [PriceGroup M] (p : Price q x) (p' : Price q z) : Price q (avg x z) :=
  price_half (p.add p')

private theorem price_of_twice (p : Price q (x+x)) : Price q x := by
  have h := price_half p
  rw [smul_add, ← add_smul, inv_eq_one_div, add_halves, one_smul] at h
  exact h

end

include sp bal A r

theorem realize : Reply drive y k b o q (fixSpace X) (fixSignal F) := by
  have r' := reflected sp bal A r
  exact {
    space := {
      symm := fun i x => ((r.symm i x).add (r'.symm i x)).smul (2 : KC)⁻¹
      real := by
        intro i x j l
        change conj ((2 : KC)⁻¹ * (X i x j l + conj (X i x j l))) =
          (2 : KC)⁻¹ * (X i x j l + conj (X i x j l))
        rw [map_mul, map_inv₀, map_ofNat, map_add, starRingEnd_self_apply, add_comm]
      rows := fun i j => A.stable.smul (2 : KC)⁻¹ (A.stable.add (r.rows i j) (r'.rows i j))
      rotate := by
        intro i j φ hp x
        change avg (X j (φ.pos x)) (mirror X j (φ.pos x)) =
          φ.mat (avg (X i x) (mirror X i x))
        rw [r.matrix hp x, r'.matrix hp x, avg, avg, φ.mat_smul, φ.mat_add] }
    signal := {
      outside := by
        intro i m hm
        change avg (F i m) (dual F i m) = 0
        rw [r.outside i hm, r'.outside i hm, avg, add_zero, smul_zero]
      real := by
        intro i m x
        change conj ((2 : KC)⁻¹ * (F i m x + conj (F i (s.flipSlot m) x))) =
          (2 : KC)⁻¹ * (F i (s.flipSlot m) x + conj (F i (s.flipSlot (s.flipSlot m)) x))
        rw [sp.flipSlot_twice,
          map_mul, map_inv₀, map_ofNat, map_add, starRingEnd_self_apply, add_comm]
      fields := fun m => A.stable.smul (2 : KC)⁻¹ (A.stable.add (r.fields m) (r'.fields m))
      rotate := by
        intro i j φ hp m x
        change avg (F j m (φ.pos x)) (dual F j m (φ.pos x)) = _
        rw [r.rotate hp m x, r'.rotate hp m x]
        rfl }
    cost := fun i => {
      metric := price_avg (r.cost i).metric (r'.cost i).metric
      program := fun m => price_avg ((r.cost i).program m) ((r'.cost i).program m) } }

omit sp
variable [RawTheory] (room : y.x * c 75 ≤ s.room)
include room

omit bal in
private theorem stock (l) : Stock s (X l) :=
  A.stock room r.rows _ (r.cost l).metric

omit bal in
private theorem leads (l) : Leads (F l) :=
  fun m => ⟨A.slice room (r.fields m) l, _, (r.cost l).program m⟩

theorem fit_realize [HullTheory] {l x} (t : Takes s (o.sky l))
    {p : ℝ} {d : KM} (hd : ∀ i j, conj (d i j) = d i j)
    (sol : Price p (s.response drive (o.sky l) (X l) (F l) x - d)) :
    Price p (s.response drive (o.sky l) (fixSpace X l) (fixSignal F l) x - d) := by
  have sp := t.works.toSpecs
  have r' := reflected sp bal A r
  have gx := stock A r room l
  have gx' := stock A r' room l
  have gf := leads A r room l
  have gf' := leads A r' room l
  have sol' : Price p (s.response drive (o.sky l) (mirror X l) (dual F l) x - d) := by
    refine price_matrix_iff.mpr fun i j => ?_
    have line := (price_matrix_iff.mp sol i j).conj
    rw [Matrix.sub_apply, map_sub, hd, response_pair t.works bal.flip gx gx' gf gf'
      (fun _ _ _ => rfl) (pair sp _)] at line
    exact line
  have r₀ := realize sp bal A r
  have gx₀ := r₀.stock A room l
  have gf₀ := r₀.leads A room l
  have tx : fixSpace X l + fixSpace X l = X l + mirror X l := avg_twice (x := X l)
  have tf : fixSignal F l + fixSignal F l = F l + dual F l := avg_twice (x := F l)
  apply price_of_twice
  rw [sub_add_sub_comm, ← Pi.add_apply, ← t.response_add gx₀ gx₀ gf₀ gf₀, tx, tf,
    t.response_add gx gx' gf gf', Pi.add_apply, ← sub_add_sub_comm]
  exact sol.add sol'

omit A bal r room [Request] [Design] [Forecast] [RawTheory] [Finite ρ] in
/-- The reality projection is pointwise in the signal and its mate. -/
theorem fixSignal_eq {l m x z}
    (e : F l m x = F l m z) (e' : F l (s.flipSlot m) x = F l (s.flipSlot m) z) :
    fixSignal F l m x = fixSignal F l m z :=
  congrArg₂ avg e (congrArg conj e')

end Draft
end

/-! ## Tape preservation of the leading response -/

namespace Armor

-- Amount of the tape to spend for one degree. k=0 for tracking the
-- program, k=1 to track user-metric insertions as well.

private def target (k : ℕ) (d : MI (s.Tag Unit)) : MI Unit :=
  fun _ => k * d (.inl ()) + s.count s.marker d

local notation "L" => MI.basis (Sum.inl () : s.Tag Unit)

private theorem target_zero (k : ℕ) : target (s := s) k 0 = 0 := by
  funext i; simp [target]

variable [Request] [Design] [Forecast] {y : Year}
variable {β ρ : Type} [Finite ρ] {b : Booth s} {o : Order β ρ}
variable (A : Armor y b o) (sp : s.Specs) (room : y.x * c 75 ≤ s.room)

include A sp

private theorem deck (k : ℕ) : s.Deck o.sky (fun d => o.tape (target k d)) where
  mild := A.mild
  sound := A.sound.regrade _ (target_zero _)
    (fun d e => by
      funext i
      simp only [target, Pi.add_apply, count_add, Nat.mul_add]
      exact add_add_add_comm _ _ _ _)
    s.down_domain (Set.mapsTo_univ ..)
  wave {i} hi := by
    have hn : i ∉ s.marker := by rintro ⟨j,rfl⟩; exact sp.not_wave j hi
    have t : target (s := s) k (MI.basis (.inr i)) = 0 := by
      funext
      simp [target, MI.basis_apply, count_basis_inr, hn]
    rw [t]; exact A.sound.one

variable [RawTheory]
variable {X : Seat β ρ → MF} {F : Seat β ρ → s.Program}
  (wx : ∀ t, UniformZ s.room (fun z : Perch ρ => X (t,z.1) z.2))
  (bx : ∃ p, ∀ i, Price p (X i))
  (sf : ∀ m, o.P (fun t z => F (t,z.1) m z.2))
  (bf : ∀ m, ∃ p, ∀ i, Price p (F i m))

include room

include wx bx sf bf in
private theorem uses (k : ℕ) (sx : OnTape o.tape (target k L) X) :
    Scene.Script ⟨fun i => s.single (o.sky i) (X i + s.venue (o.sky i)) (F i)⟩
      o.sky (fun d => o.tape (target k d)) := by
  let r : s.Scene Unit β ρ :=
    ⟨fun i => s.single (o.sky i) (X i + s.venue (o.sky i)) (F i)⟩
  change r.Script ..
  have qual d :
      (∀ t, UniformZ s.room (fun z : Perch ρ => (r (t,z.1)).g d z.2)) ∧
      (∃ p, ∀ i, Price p ((r i).g d)) ∧
      OnTape o.tape (target k d) (fun i => (r i).g d) := by
    unfold r
    dsimp only
    by_cases hz : d = 0
    · simp only [hz, single_head, target_zero]
      exact ⟨sp.venue_joint A.mild, ⟨_, fun _ => sp.venue_price _⟩,
        fun i j => A.sound.signal (sp.venue_cue i j)⟩
    by_cases hn : d = L
    · simp only [hn, single_entry, add_sub_cancel_right]
      exact ⟨wx, bx, sx⟩
    simp only [single_other _ _ _ _ hz hn]
    exact ⟨fun _ => RawTheory.of_const _, ⟨0,fun _ => Price.zero⟩,
      fun _ _ => (A.sound.stable (Set.mem_univ _)).zero⟩
  exact {
    fine := {
      head := fun _ => s.single_head ..
      g_uniform := fun _ => (qual _).1
      g_bounded := fun _ => (qual _).2.1
      f_bounded := bf
      f_uniform := fun m t => RawTheory.mono (A.wide (sf m) t) room }
    sky := fun _ => rfl
    g := fun _ => (qual _).2.2
    f := by
      intro m
      have ht : target (s := s) k (MI.basis (.inr (s.stamp m))) = MI.basis () := by
        funext ⟨⟩
        have hm : s.stamp m ∈ s.marker := ⟨_,rfl⟩
        simp [target, count_basis_inr, hm, MI.basis_apply]
      rw [ht]; exact sf m }

include sf bf in
theorem head (R : s.Recordable) :
    OnTape o.tape (MI.basis ()) (fun i => s.head drive (o.sky i) (F i)) := by
  have u := A.uses sp room (X := fun _ => 0) (fun _ => RawTheory.of_const 0)
    ⟨0, fun _ => Price.zero⟩ sf bf 0 (fun _ _ => (A.sound.stable (Set.mem_univ _)).zero)
  simp only [zero_add] at u
  intro i j
  let l (d) t (z : Perch ρ) :=
    (s.single (o.sky (t,z.1)) (s.venue (o.sky (t,z.1))) (F (t,z.1))).eff d z.2 i j
  have low : o.P (∑ d ∈ (MI.cap s.cap).filter (s.Front drive), l d) := by
    apply A.stable.sum; intro d hd
    obtain ⟨hd,hm⟩ := Finset.mem_filter.mp hd
    have out : o.tape (target 0 d) (l d) :=
      R.eff (A.deck sp 0) u ⟨MI.mem_cap.mp hd, hm.1.le⟩ i j
    have ht : target 0 d = MI.basis () := by funext ⟨⟩; simp [target, hm.1]
    rw [ht] at out; exact out
  refine (congrArg o.P (show _ = (fun t z => s.head drive (o.sky (t,z.1)) (F (t,z.1)) z.2 i j)
    from ?_)).mp low
  funext t z
  simp only [Finset.sum_apply, Studio.head, Matrix.sum_apply, l]

include bx sf bf in
theorem response (R : s.Recordable) (sx : OnTape o.tape (MI.basis ()) X) :
    OnTape o.tape (MI.basis ())
      (fun i => s.response drive (o.sky i) (X i) (F i)) := by
  have wx t : UniformZ s.room (fun z : Perch ρ => X (t,z.1) z.2) :=
    uniform_matrix.mpr (fun i j => RawTheory.mono (A.wide (sx i j) t) room)
  have ht : target 1 L = MI.basis () := by funext ⟨⟩; simp [target]
  have u := A.uses sp room wx bx sf bf 1 (ht.symm ▸ sx)
  obtain ⟨_, recd⟩ := R.thin (A.deck sp 1)
  have hd : L ∈ s.thin Unit := ⟨by rw [MI.size_basis]; exact sp.cap_pos, s.keep_basis _⟩
  have out : OnTape o.tape (target 1 L)
      (fun i => (s.single (o.sky i) (X i + s.venue (o.sky i)) (F i)).bare L) :=
    recd.bare u hd
  simp only [bare_left sp, ht, add_sub_cancel_right] at out
  have sums := A.head (drive := drive) sp room sf bf R
  exact fun i j => A.stable.add (out i j) (sums i j)

end Armor

section

variable [RawTheory] [HullTheory] [Request] [Design] [Forecast]
variable {β ρ : Type} [Finite ρ] {y : Year} {k : Year.Rank} {b : Booth s} {o : Order β ρ}
variable {q : ℝ} {d X : Seat β ρ → MF} {F : Seat β ρ → s.Program}

omit [RawTheory] [HullTheory] in
/-- Hard tape support, for matrices. -/
theorem HardDemand.zero (h : HardDemand y b o q d)
    (sx : OnTape o.tape (MI.basis ()) X) {l x} (hx : ¬ Hard (b.wing (o.sky l)) x) :
    X l x = 0 :=
  Matrix.ext fun i j =>
    not_ne_iff.mp fun hn => hx (h.support (sx i j) l.1 l.2 x hn)

/-- To solve a hard prescription problem, it suffices to find a
complex solution accurate at the hard points only. -/
theorem Draft.hard (ws : s.Works) (can : s.Recordable)
    (clear : ∀ l, s.ClearTriangle (o.sky l))
    (bal : Balance drive b) (room : y.x * c 75 ≤ s.room)
    (h : HardDemand y b o q d) (r : Draft drive y k b o q X F)
    (sol : ∀ l x, Hard (b.wing (o.sky l)) x →
      Price (q + y.x * c 176) (s.response drive (o.sky l) (X l) (F l) x - d l x)) :
    HardReply drive y k b o q d (fixSpace X) (fixSignal F) where
  toReply := r.realize ws.toSpecs bal h.armor
  fit l x := by
    refine r.fit_realize bal h.armor room ⟨ws,can,clear l⟩ (h.tensor.real l x) ?_
    by_cases hx : Hard (b.wing (o.sky l)) x
    · exact sol l x hx
    have post := h.armor.response (drive := drive) ws.toSpecs room
      ⟨_, fun i => (r.cost i).metric⟩ r.fields (fun m => ⟨_, fun i => (r.cost i).program m⟩)
      can r.rows
    rw [h.zero post hx, h.zero h.tensor.rows hx, sub_self]; exact Price.zero

end

end Rescue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio
