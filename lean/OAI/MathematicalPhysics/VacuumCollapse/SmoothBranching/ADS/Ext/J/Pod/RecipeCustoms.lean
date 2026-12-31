module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.RecipeCodec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Trench

/-!
# Passing properties through the density calculation

Calculations in the junction recursion take place over `Roll σ`,
formal series over `Coil` (see `Recipe.Codec`). We give convenient
criteria for properties to pass through the calculation, by building
relations between two such rings.

* `Customs` for comparing two calculations at corresponding ink
  coefficients, possibly over different alphabets.
* `Booth` for a property of a single calculation, such as estimates
  on ink and beat components.
* `Hoists` to reassemble fields, comparing with a plain series calculation.

All work with the `Trench` API (density and boundary calculations).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped ZoomCalc.Tablet

variable [Zoom] [Request] [Design] [Forecast]

section Pair

/-- Comparison at a particular fee, degree and ink. -/
abbrev Rate₂ (σ : Type) (b : Book) : Type :=
  ℕ → MI σ → Ink b.Wave → Bin → Bin → Prop

variable {σ : Type} [Finite σ] (s : Stage) {b b' : Book}

/-- Closed under convolving the two beat spectra. -/
def Merge₂ (q : Rate₂ σ b) (k l p : ℕ) (d e : MI σ) : Prop :=
  ∀ {m n} {F G F' G' : Bin}, q k d m F F' → q l e n G G' →
    m.card ≤ d.size → n.card ≤ e.size →
    Binned s F → Binned s G → Binned s F' → Binned s G' →
    q p (d + e) (m + n) (fuse s F G) (fuse s F' G')

structure Customs (U : Set (MI σ)) (q : Rate₂ σ b) : Prop where
  down : MI.Down U
  cap {d} : d ∈ U → d.size ≤ s.shelves
  zero {k d m} : d ∈ U → q k d m 0 0
  one : q 0 0 0 (dc 1) (dc 1)
  half : q 0 0 0 (dc EE.half) (dc EE.half)
  add {k d m F G F' G'} : d ∈ U → q k d m F F' → q k d m G G' →
    q k d m (F + G) (F' + G')
  neg {k d m F F'} : d ∈ U → q k d m F F' → q k d m (-F) (-F')
  mono {k l d m F F'} : d ∈ U → q k d m F F' → k ≤ l → q l d m F F'
  merge {k l d e} : d + e ∈ U → Merge₂ s q k l (k + l) d e

/-- Additional positive-grade saving, when needed. -/
def Saves₂ (U : Set (MI σ)) (q : Rate₂ σ b) (k : ℕ) : Prop :=
  ∀ {d e}, d + e ∈ U → d ≠ 0 → e ≠ 0 → Merge₂ s q k k k d e

def Inspect₂ (b b' : Book) (φ : Atom b → Atom b') (U : Set (MI σ)) (q : Rate₂ σ b)
    (k : ℕ) (d : MI σ) (x x' : Coil) : Prop :=
  d ∈ U →
    Spun s b d.size x ∧ Spun s b' d.size x' ∧
    ∀ m, q k d m (monitor s b x m) (monitor s b' x' (m.map φ))

namespace Customs

omit [Zoom] [Request] [Design] [Forecast] in
private theorem antidiagonal_map {A B : Type} (f : A → B) (m : Multiset A) :
    (m.map f).antidiagonal =
    m.antidiagonal.map (Prod.map (Multiset.map f) (Multiset.map f)) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.map_cons, Multiset.antidiagonal_cons, ih, Multiset.map_add,
      Multiset.map_map, Function.comp_def, Prod.map, id_eq]

omit [Zoom] [Request] [Design] [Forecast] in
theorem sum_tears_map {A B C : Type} [AddCommMonoid C]
    {φ : ℤˣ × A → ℤˣ × B} (hφ : Function.Injective φ) (m : Ink A)
    (f : Ink B × Ink B → C) :
    ∑ p ∈ tears (m.map φ), f p =
    ∑ p ∈ tears m, f (p.1.map φ, p.2.map φ) := by
  refine (Finset.sum_nbij (fun p => (p.1.map φ, p.2.map φ)) ?_ ?_ ?_ ?_).symm
  · intro p hp
    rw [mem_tears, ← Multiset.map_add, mem_tears.mp hp]
  · intro p _ q _ hpq
    exact Prod.ext (Multiset.map_injective hφ (congrArg Prod.fst hpq))
      (Multiset.map_injective hφ (congrArg Prod.snd hpq))
  · intro q hq
    have k : q ∈ (m.map φ).antidiagonal :=
      Multiset.mem_antidiagonal.mpr (mem_tears.mp hq)
    rw [antidiagonal_map] at k
    obtain ⟨p, hp, e⟩ := Multiset.mem_map.mp k
    exact ⟨p, mem_tears.mpr (Multiset.mem_antidiagonal.mp hp), e⟩
  · exact fun _ _ => rfl

variable {s} {U : Set (MI σ)} {q : Rate₂ σ b} {φ : Atom b → Atom b'}
variable (h : Customs s U q)

include h

theorem sum {k d m} {ι : Type} {t : Finset ι} {F G : ι → Bin} (hd : d ∈ U)
    (a : ∀ i ∈ t, q k d m (F i) (G i)) :
    q k d m (∑ i ∈ t, F i) (∑ i ∈ t, G i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact h.zero hd
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact h.add hd (a i (Finset.mem_insert_self ..))
      (ih fun j hj => a j (Finset.mem_insert_of_mem hj))

variable [RecipeTheory]

theorem mul (hs : s.Valid) (hφ : Function.Injective φ)
    {k l p d e x y x' y'}
    (merge : d + e ∈ U → Merge₂ s q k l p d e)
    (hx : Inspect₂ s b b' φ U q k d x x') (hy : Inspect₂ s b b' φ U q l e y y') :
    Inspect₂ s b b' φ U q p (d + e) (x * y) (x' * y') := by
  intro hu
  have le := h.cap hu
  rw [MI.size_add] at le ⊢
  obtain ⟨sx, sx', ax⟩ := hx (h.down.mem hu le_self_add)
  obtain ⟨sy, sy', ay⟩ := hy (h.down.mem hu le_add_self)
  refine ⟨sx.mul hs sy le, sx'.mul hs sy' le, fun m => ?_⟩
  rw [sx.monitor_mul hs sy le, sx'.monitor_mul hs sy' le, cask, cask, sum_tears_map hφ]
  refine h.sum hu fun r hr => ?_
  rw [← mem_tears.mp hr]
  by_cases c : r.1.card ≤ d.size
  · by_cases c' : r.2.card ≤ e.size
    · exact merge hu (ax _) (ay _) c c'
        (sx.stocked.binned _) (sy.stocked.binned _)
        (sx'.stocked.binned _) (sy'.stocked.binned _)
    · rw [sy.stocked.vanish c', sy'.stocked.vanish (by rwa [Multiset.card_map]),
        fuse_zero_right, fuse_zero_right]
      exact h.zero hu
  · rw [sx.stocked.vanish c, sx'.stocked.vanish (by rwa [Multiset.card_map]),
      fuse_zero_left, fuse_zero_left]
    exact h.zero hu

private theorem gray (hs : s.Valid) (z : KC)
    (a : q 0 0 0 (dc (fun _ => z)) (dc (fun _ => z))) :
    Inspect₂ s b b' φ U q 0 0 (fun _ _ => z) (fun _ _ => z) := by
  have t := LiftsOn.const (A := K4) (U := Set.univ) z
  refine fun hd => ⟨.static hs t, .static hs t, fun m => ?_⟩
  rw [monitor_static hs t, monitor_static hs t]
  obtain rfl | ne := eq_or_ne m 0
  · rwa [Multiset.map_zero, ground_zero, ground_zero]
  · rw [ground_ne _ _ ne, ground_ne _ _ (by simpa using ne)]
    exact h.zero hd

theorem circuit (hs : s.Valid) (hφ : Function.Injective φ) :
    Circuit (Inspect₂ s b b' φ U q) where
  zero hd := ⟨.zero, .zero, fun _ => by rw [monitor_zero, monitor_zero]; exact h.zero hd⟩
  one := h.gray hs 1 h.one
  half := h.gray hs EE.half h.half
  add hx hy hd := by
    obtain ⟨sx, sx', ax⟩ := hx hd
    obtain ⟨sy, sy', ay⟩ := hy hd
    refine ⟨sx.add sy, sx'.add sy', fun m => ?_⟩
    rw [monitor_add, monitor_add]
    exact h.add hd (ax m) (ay m)
  neg hx hd := by
    obtain ⟨sx, sx', ax⟩ := hx hd
    refine ⟨sx.neg, sx'.neg, fun m => ?_⟩
    rw [monitor_neg, monitor_neg]
    exact h.neg hd (ax m)
  mono hx le hd := by
    obtain ⟨sx, sx', ax⟩ := hx hd
    exact ⟨sx, sx', fun m => h.mono hd (ax m) le⟩
  mul := h.mul hs hφ h.merge

theorem bonus (hs : s.Valid) (hφ : Function.Injective φ) {k}
    (save : Saves₂ s U q k) :
    Bonus (Inspect₂ s b b' φ U q) k :=
  fun _ _ nd ne => h.mul hs hφ (fun hu => save hu nd ne)

end Customs

end Pair

section Unary

abbrev Rate (σ : Type) (b : Book) : Type :=
  ℕ → MI σ → Ink b.Wave → Beat → (K4 → KC) → Prop

variable {σ : Type} [Finite σ] (s : Stage) {b : Book}

def Merge (q : Rate σ b) (k l p : ℕ) (d e : MI σ) : Prop :=
  ∀ {m n} {F G : Bin}, (∀ i, q k d m i (F i)) → (∀ i, q l e n i (G i)) →
    m.card ≤ d.size → n.card ≤ e.size → Binned s F → Binned s G →
    ∀ i, q p (d + e) (m + n) i (fuse s F G i)

structure Booth (U : Set (MI σ)) (q : Rate σ b) : Prop where
  down : MI.Down U
  cap {d} : d ∈ U → d.size ≤ s.shelves
  zero {k d m i} : d ∈ U → q k d m i 0
  one : q 0 0 0 0 1
  half : q 0 0 0 0 EE.half
  add {k d m i f g} : d ∈ U → q k d m i f → q k d m i g → q k d m i (f + g)
  neg {k d m i f} : d ∈ U → q k d m i f → q k d m i (-f)
  mono {k l d m i f} : d ∈ U → q k d m i f → k ≤ l → q l d m i f
  merge {k l d e} : d + e ∈ U → Merge s q k l (k + l) d e

def Saves (U : Set (MI σ)) (q : Rate σ b) (k : ℕ) : Prop :=
  ∀ {d e}, d + e ∈ U → d ≠ 0 → e ≠ 0 → Merge s q k k k d e

/-- For the unary rate only the left argument matters. -/
def Inspect (U : Set (MI σ)) (q : Rate σ b)
    (k : ℕ) (d : MI σ) (x _x' : Coil) : Prop :=
  d ∈ U →
    Spun s b d.size x ∧
    ∀ m i, q k d m i (monitor s b x m i)

namespace Booth

private def pair (q : Rate σ b) : Rate₂ σ b :=
  fun k d m F _ => ∀ i, q k d m i (F i)

variable {s} {U : Set (MI σ)} {q : Rate σ b} {k l p : ℕ} {d e : MI σ}

private theorem pair_iff {x x'} :
    Inspect₂ s b b id U (pair q) k d x x ↔ Inspect s U q k d x x' :=
  ⟨fun a hd => ⟨(a hd).1, (a hd).2.2⟩, fun a hd => ⟨(a hd).1, (a hd).1, (a hd).2⟩⟩

private theorem merge_pair (t : Merge s q k l p d e) :
    Merge₂ s (pair q) k l p d e :=
  fun a b c d e f _ _ => t a b c d e f

private theorem toCustoms (h : Booth s U q) : Customs s U (pair q) where
  down := h.down
  cap := h.cap
  zero hd _ := h.zero hd
  one i := by
    by_cases z : i = 0
    · rw [z, dc_zero]
      exact h.one
    · rw [dc_ne _ z]
      exact h.zero h.down.zero
  half i := by
    by_cases z : i = 0
    · rw [z, dc_zero]
      exact h.half
    · rw [dc_ne _ z]
      exact h.zero h.down.zero
  add hd a b i := h.add hd (a i) (b i)
  neg hd a i := h.neg hd (a i)
  mono hd a le i := h.mono hd (a i) le
  merge hd := merge_pair (h.merge hd)

variable [RecipeTheory]

theorem circuit (hs : s.Valid) (h : Booth s U q) : Circuit (Inspect s U q) := by
  have c := h.toCustoms.circuit hs Function.injective_id
  exact {
    zero := pair_iff.mp c.zero
    one := pair_iff.mp c.one
    half := pair_iff.mp c.half
    add := fun a b => pair_iff.mp (c.add (pair_iff.mpr a) (pair_iff.mpr b))
    neg := fun a => pair_iff.mp (c.neg (pair_iff.mpr a))
    mono := fun a le => pair_iff.mp (c.mono (pair_iff.mpr a) le)
    mul := fun a b => pair_iff.mp (c.mul (pair_iff.mpr a) (pair_iff.mpr b))
  }

theorem bonus (hs : s.Valid) (h : Booth s U q) (save : Saves s U q k) :
    Bonus (Inspect s U q) k := by
  have sp : Saves₂ s U (pair q) k := fun hu nd ne => merge_pair (save hu nd ne)
  intro d e nd ne x x' y y' hx hy
  exact pair_iff.mp (h.toCustoms.bonus hs Function.injective_id sp nd ne
    (pair_iff.mpr hx) (pair_iff.mpr hy))

end Booth
end Unary

section Reassemble

variable {σ : Type} [Finite σ]

def Hoists (s : Stage) (b : Book) (N : ℕ) (χ : Ink b.Wave → KC) (X : K4)
    (_ : ℕ) (d : MI σ) (x : Coil) (z : KC) : Prop :=
  d.size ≤ N → Spun s b d.size x ∧ mont s b χ x X = z

variable {s : Stage} {b : Book} {N : ℕ} {χ : Ink b.Wave → KC} {X : K4}

variable [RecipeTheory]

theorem hoists_const (hs : s.Valid) (h : Splitter b χ) (z : KC) :
    Hoists s b N χ X 0 (0 : MI σ) (fun _ _ => z) z := fun _ =>
  ⟨.static hs (LiftsOn.const z),
    congrFun (RecipeTheory.reassemble_ground hs h.zero (LiftsOn.const z)) _⟩

theorem mont_circuit (hs : s.Valid) (h : Splitter b χ) (cap : N ≤ s.shelves) :
    Circuit (Hoists (σ := σ) s b N χ X) where
  zero _ := ⟨.zero, by rw [mont_zero]; rfl⟩
  one := hoists_const hs h 1
  half := hoists_const hs h EE.half
  add hx hy hd := by
    obtain ⟨sx, rfl⟩ := hx hd
    obtain ⟨sy, rfl⟩ := hy hd
    exact ⟨sx.add sy, by rw [mont_add]; rfl⟩
  neg hx hd := by
    obtain ⟨sx, rfl⟩ := hx hd
    exact ⟨sx.neg, by rw [mont_neg]; rfl⟩
  mono hx _ := hx
  mul hx hy hd := by
    rw [MI.size_add] at hd ⊢
    obtain ⟨sx, rfl⟩ := hx (by omega)
    obtain ⟨sy, rfl⟩ := hy (by omega)
    exact ⟨sx.mul hs sy (hd.trans cap),
      congrFun (RecipeTheory.reassemble_mul hs h sx sy (hd.trans cap)) _⟩

end Reassemble

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod
