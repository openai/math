module
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Cell
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Edge
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Defs

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Eul Filter

/-- One trial. Vertical axis `y`, horizontal literal `z`, four pairs of test
markers (`edge i`). All ten axes distinct and colored E. -/
@[ext]
structure Draw where
  w : Width
  y : ℕ
  z : ℕ
  edge : Fin 4 → Edge
  y_ne_z : y ≠ z
  ey : color y = .E
  ez : color z = .E
  ea (i) : color (edge i).a = .E
  eb (i) : color (edge i).b = .E
  q (i) : (edge i).q = qb i
  fresh : FreshFamily {y,z} edge

instance : DecidableEq Draw := Classical.typeDecidableEq _

namespace Draw
variable (t : Draw)

/-- Four test edges. -/
def tests := Finset.univ.image t.edge

/-- Axes to be supplied by external tensors. -/
def extra := insert t.z (footprint t.tests)

/-- Footprint of the trial, including the used vertical axis. -/
def supp := insert t.y t.extra

structure Fits (s : Finset ℕ) : Prop where
  y : t.y ∈ s
  extra : Disjoint s t.extra

structure At (s : Finset ℕ) (A : HMat ℕ) : Prop extends t.Fits s where
  coord : A.diagonal t.y = t.w.a
  dp : A.DP s

@[simp] lemma edge_mem (i) : t.edge i ∈ t.tests :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma footprint_extra : footprint t.tests ⊆ t.extra :=
  Finset.subset_insert ..

lemma extra_supp : t.extra ⊆ t.supp := Finset.subset_insert ..

lemma a_mem (i) : (t.edge i).a ∈ footprint t.tests :=
  supp_subset (t.edge_mem i) (t.edge i).a_mem

lemma b_mem (i) : (t.edge i).b ∈ footprint t.tests :=
  supp_subset (t.edge_mem i) (t.edge i).b_mem

@[simp] lemma z_extra : t.z ∈ t.extra := Finset.mem_insert_self ..

@[simp] lemma y_supp : t.y ∈ t.supp := Finset.mem_insert_self ..

@[simp] lemma z_supp : t.z ∈ t.supp := t.extra_supp t.z_extra

lemma colors (k) (hk : k ∈ t.supp) : color k = .E := by
  simp only [supp, extra, footprint, tests, Finset.mem_insert, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_univ, true_and, Edge.supp,
    Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | ⟨_, ⟨i, rfl⟩, rfl | rfl⟩
  · exact t.ey
  · exact t.ez
  · exact t.ea _
  · exact t.eb _

lemma fresh_tests : Fresh {t.y,t.z} t.tests := t.fresh.image _

lemma batch : Batch t.tests := t.fresh_tests.batch

@[simp] lemma z_avoid : t.z ∉ footprint t.tests :=
  Finset.disjoint_left.mp t.fresh_tests.disjoint (by simp)

@[simp] lemma y_avoid : t.y ∉ t.extra := by
  simp [extra, t.y_ne_z]
  exact Finset.disjoint_left.mp t.fresh_tests.disjoint (by simp)

end Draw

/-- Valid draw batch, independent of where run. -/
def Compatible (S : Finset Draw) : Prop :=
  (S : Set Draw).PairwiseDisjoint Draw.supp

/-- The trial axes and widths are admissible at the given width on the given axes. -/
structure Plays (S : Finset Draw) (s : Finset ℕ) (A : HMat ℕ) : Prop where
  compatible : Compatible S
  dp : A.DP s
  each : ∀ ⦃t⦄, t ∈ S → t.At s A

variable {S T : Finset Draw} {s : Finset ℕ} {A : HMat ℕ} {t : Draw}

@[simp] lemma Compatible.empty : Compatible ∅ := by simp [Compatible]
@[simp] lemma Compatible.singleton : Compatible {t} := by simp [Compatible]

lemma Compatible.subset (h : Compatible T) (hs : S ⊆ T) : Compatible S :=
  Set.PairwiseDisjoint.subset h hs

lemma Compatible.insert (h : Compatible S) (ht : ∀ u ∈ S, Disjoint t.supp u.supp) :
    Compatible (insert t S) := by
  intro u hu v hv ne
  rcases Finset.mem_insert.mp hu with rfl | huS
  · exact ht _ ((Finset.mem_insert.mp hv).resolve_left (Ne.symm ne))
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact (ht u huS).symm
  exact h huS hv ne

lemma Plays.subset (h : Plays T s A) (hs : S ⊆ T) : Plays S s A :=
  ⟨h.compatible.subset hs, h.dp, fun _ hu => h.each (hs hu)⟩

lemma Plays.singleton (h : t.At s A) : Plays {t} s A :=
  ⟨.singleton, h.dp, by simpa⟩

/-! ## Supply of draws -/

private theorem buildDraw (w : Width) {y z N r : ℕ} (hy : color y = .E)
    (hz : color z = .E) (hne : y ≠ z) (hy' : y < 8*N) (hz' : z < 8*N)
    (hr : r < 8) (hr' : r % 2 = 0) :
    ∃ t : Draw, t.w = w ∧ t.y = y ∧ t.z = z ∧
      ∀ k ∈ footprint t.tests, 8*N ≤ k ∧ k < 8*(N+8) ∧ k % 8 = r := by
  let e (i : Fin 4) : Edge :=
    ⟨8*(N+i.val)+r, 8*(N+4+i.val)+r, qb i, by omega, qb.norm_eq_one i⟩
  have h (i : Fin 4) :
      color (e i).a = .E ∧ color (e i).b = .E := by
    simp [color, e, Nat.add_mod, hr']
    omega
  have hf : FreshFamily {y,z} e := by
    constructor
    · intro i
      simp [Finset.disjoint_left, Edge.supp, e]
      omega
    · intro i j hij
      simp [Finset.disjoint_left, Edge.supp, e]
      omega
  let t : Draw := ⟨w, y, z, e, hne, hy, hz, fun i => (h i).1, fun i => (h i).2,
    fun _ => rfl, hf⟩
  refine ⟨t, rfl, rfl, rfl, fun k hk => ?_⟩
  simp [footprint, Draw.tests, Edge.supp, t, e] at hk
  obtain ⟨i, hi⟩ := hk
  omega

/-- Choose an extra trial, fresh test axes in class 4 mod 8. -/
theorem exists_extra_draw {y z : ℕ} (hy : y ∈ s) (hz : z ∉ s) (ey : color y = .E)
    (ez : color z = .E) (w : Width) :
    ∃ t : Draw, t.Fits s ∧ t.y = y ∧ t.z = z ∧ t.w = w ∧
      ∀ k ∈ footprint t.tests, k % 8 = 4 := by
  let N := (s.sup id) + z + 1
  have bound k (hk : k ∈ s) : k < 8*N := by
    have : k ≤ s.sup id := Finset.le_sup (f := id) hk
    unfold N
    omega
  obtain ⟨t, hw, rfl, rfl, h⟩ :=
    buildDraw (r := 4) w ey ez (by rintro rfl; contradiction)
      (bound _ hy) (by unfold N; omega) (by decide) (by decide)
  refine ⟨t, ⟨hy, Finset.disjoint_left.mpr fun k hk hke => ?_⟩,
    rfl, rfl, hw, fun k hk => (h k hk).2.2⟩
  rcases Finset.mem_insert.mp hke with rfl | hke
  · contradiction
  · exact not_le.mpr (bound _ hk) (h k hke).1

/-- A sequence of prospective permanent trials starting with live set `s`. -/
structure Run (s : Finset ℕ) (d : ℕ → Draw) : Prop where
  pair : Pairwise fun m n => Disjoint (d m).supp (d n).supp
  disjoint (n) : Disjoint s (d n).supp
  resid (n k) : k ∈ (d n).supp → k % 8 = 2
  repeat_width (w : Width) : ∃ᶠ n in atTop, (d n).w = w

private theorem drawBlock (w : Width) (M : ℕ) :
    ∃ t : Draw, t.w = w ∧
      ∀ k ∈ t.supp, M*8 ≤ k ∧ k < (M+10)*8 ∧ k % 8 = 2 := by
  obtain ⟨t, hw, hy, hz, h⟩ :=
    buildDraw (y := M*8+2) (z := M*8+10) (r := 2) (N := M+2) w
      (by unfold color; rw [ite_eq_left (by omega)]) (by unfold color; rw [ite_eq_left (by omega)])
      (by omega) (by omega) (by omega) (by decide) (by decide)
  refine ⟨t, hw, fun k hk => ?_⟩
  simp only [Draw.supp, Draw.extra, Finset.mem_insert, hy, hz] at hk
  rcases hk with rfl | rfl | hk
  · omega
  · omega
  · have := h k hk; omega

private lemma repeat_exists : ∃ f : ℕ → Width, ∀ w : Width, ∃ᶠ n in atTop, f n = w := by
  have : Countable Width :=
    Function.Injective.countable (f := fun w : Width => (w.y,w.z)) (by
      intro w v hw
      simpa [Width.ext_iff] using hw)
  obtain ⟨g, hg⟩ := exists_surjective_nat Width
  refine ⟨fun n => g n.unpair.1, fun w => frequently_atTop.mpr fun N => ?_⟩
  obtain ⟨n, rfl⟩ := hg w
  exact ⟨Nat.pair n N, Nat.right_le_pair n N, by simp⟩

theorem exists_run (s : Finset ℕ) : ∃ d, Run s d := by
  obtain ⟨f,hf⟩ := repeat_exists
  choose d hd h using fun n => drawBlock (f n) (s.sup id + 1 + 10*n)
  refine ⟨d, ?_, ?_, fun n k hk => (h n k hk).2.2, ?_⟩
  · intro i j hij
    refine Finset.disjoint_left.mpr fun k hi hj => ?_
    have := h i k hi
    have := h j k hj
    omega
  · intro n
    refine Finset.disjoint_left.mpr fun k hk hk' => ?_
    have : k ≤ s.sup id := Finset.le_sup (f := id) hk
    have := h n k hk'
    omega
  · simpa only [hd] using hf

end OAI.NumberTheory.BSD.RADCOM.Trials
