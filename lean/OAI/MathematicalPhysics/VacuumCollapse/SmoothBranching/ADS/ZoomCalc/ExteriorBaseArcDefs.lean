module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShape

/-!
# Locality and iterated directions over the Robinson field

Vocabulary for the analytic arc calculus.

* `NearZ x S` and `WideZ S`: a neighbourhood, resp. uniformly open set.
* `HolAt`: local version of the arc test `Hol`.
* `iterZ` iterated directional derivatives, `coeffZ` coefficients in one variable.

Also a few basic domain lemmas. The price inequalities allow a convenient
choice of neighbourhoods: a disc of "width" `p` uses increments **higher**
in valuation than `p`. Its centre can be shifted by any such increment.

`Hol` itself isn't an ordinary local property: a function can be locally
constant on the open unit disc without even being polynomially approximable
on a particular closed subdisc. So `HolAt` serves a different purpose
(germ-local operations, not enforcing analyticity on all scales of interest).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set

section Definitions

variable {A B : Type}

section
variable [Sub A] [Prices A]

/-- Contains a price neighbourhood. -/
def NearZ (x : A) (S : Set A) : Prop := ∃ p, disc p x ⊆ S

/-- Has room to move the argument by a high increment of some fixed price. -/
def WideZ (S : Set A) : Prop := ∃ p, ∀ x ∈ S, disc p x ⊆ S

/-- Continuity in the price topology at a point. -/
def ContAtZ [Sub B] [Prices B] (f : A → B) (x : A) : Prop :=
  ∀ p, ∃ q, MapsTo f (disc q x) (disc p (f x))

open Filter in
/-- Convergence in the price topology. With `atTop` agrees with `Convs`. -/
def LimZ {ι : Type} (l : Filter ι) (f : ι → A) (x : A) : Prop :=
  ∀ p : ℝ, ∀ᶠ i in l, Price p (f i - x)

/-- Has the arc property in some disc. -/
def HolAt [Zoom] [Arcs A] [Arcs B] (f : A → B) (x : A) : Prop :=
  ∃ p, Hol f (disc p x)

end

variable [Zoom] [Sub B] [SMul K B] [Prices B]

section
variable [Add A] [SMul K A]

open Classical in
/-- Difference quotient with the direction derivative at zero. -/
def slopeZ (f : A → B) (x v : A) (t : K) : B :=
  if t = 0 then difZ f x v else t⁻¹ • (f (x + t • v) - f x)

/-- Iterated directional derivatives. As usual for such a recursive definition,
values are only intended in a suitably regular setting. The first input vector
is used at the *outermost* differentiation. -/
def iterZ : (n : ℕ) → (A → B) → A → (Fin n → A) → B
  | 0, f, x, _ => f x
  | n+1, f, x, v => difZ (fun y => iterZ n f y (fun i => v i.succ)) x (v 0)

@[simp] theorem iterZ_zero (f : A → B) (x : A) (v) : iterZ 0 f x v = f x := by rw [iterZ]

theorem iterZ_succ (n : ℕ) (f : A → B) (x : A) (v) : iterZ (n+1) f x v =
    difZ (fun y => iterZ n f y (fun i => v i.succ)) x (v 0) := by rw [iterZ]

end

/-- Coefficient at the origin. -/
def coeffZ (f : K → B) (n : ℕ) : B :=
  (n.factorial : K)⁻¹ • iterZ n f 0 (fun _ => 1)

end Definitions

/-! ## Discs -/

section Disc
variable {A : Type} [Prices A] {x y : A} {p q : ℝ} {S T : Set A}

section
variable [Sub A]

theorem mem_disc : y ∈ disc p x ↔ High p (y - x) := Iff.rfl

theorem disc_anti (hp : p ≤ q) : disc q x ⊆ disc p x :=
  fun _ hy => (mem_disc.mp hy).mono hp

theorem NearZ.disc (p : ℝ) (x : A) : NearZ x (disc p x) := ⟨p, Subset.rfl⟩

theorem NearZ.univ : NearZ x univ := ⟨0, subset_univ _⟩

theorem NearZ.mono (h : NearZ x S) (g : S ⊆ T) : NearZ x T :=
  let ⟨p, h⟩ := h
  ⟨p, h.trans g⟩

theorem NearZ.inter (h : NearZ x S) (g : NearZ x T) : NearZ x (S ∩ T) :=
  let ⟨p, h⟩ := h
  let ⟨q, g⟩ := g
  ⟨max p q, subset_inter ((disc_anti (le_max_left ..)).trans h) ((disc_anti (le_max_right ..)).trans g)⟩

/-- Price neighbourhood filter. -/
def nhdsZ (x : A) : Filter A where
  sets := {S | NearZ x S}
  univ_sets := NearZ.univ
  sets_of_superset h := NearZ.mono h
  inter_sets h g := NearZ.inter h g

theorem mem_nhdsZ : S ∈ nhdsZ x ↔ NearZ x S := Iff.rfl

theorem WideZ.near (h : WideZ S) (hx : x ∈ S) : NearZ x S :=
  let ⟨p, h⟩ := h
  ⟨p, h x hx⟩

theorem WideZ.univ : WideZ (univ : Set A) :=
  ⟨0, fun _ _ => subset_univ _⟩

theorem WideZ.inter (h : WideZ S) (g : WideZ T) : WideZ (S ∩ T) :=
  let ⟨p, h⟩ := h
  let ⟨q, g⟩ := g
  ⟨max p q, fun x hx => subset_inter ((disc_anti (le_max_left ..)).trans (h x hx.1))
    ((disc_anti (le_max_right ..)).trans (g x hx.2))⟩

theorem WideZ.union (h : WideZ S) (g : WideZ T) : WideZ (S ∪ T) := by
  obtain ⟨p, h⟩ := h
  obtain ⟨q, g⟩ := g
  refine ⟨max p q, ?_⟩
  rintro x (hx|hx)
  · exact fun _ hy => .inl (h x hx (disc_anti (le_max_left ..) hy))
  · exact fun _ hy => .inr (g x hx (disc_anti (le_max_right ..) hy))

variable {B : Type} [Sub B] [Prices B]

theorem disc_prod (p : ℝ) (z : A × B) :
    disc p z = disc p z.1 ×ˢ disc p z.2 :=
  Set.ext fun _ => high_prod_iff

theorem NearZ.prod {V : Set B} {w : B} (h : NearZ x S) (g : NearZ w V) :
    NearZ (x, w) (S ×ˢ V) := by
  obtain ⟨p, h⟩ := h
  obtain ⟨q, g⟩ := g
  refine ⟨max p q, ?_⟩
  rw [disc_prod]
  exact fun _ hz => ⟨h (disc_anti (le_max_left ..) hz.1), g (disc_anti (le_max_right ..) hz.2)⟩

theorem WideZ.prod {V : Set B} (h : WideZ S) (g : WideZ V) : WideZ (S ×ˢ V) := by
  obtain ⟨p, h⟩ := h
  obtain ⟨q, g⟩ := g
  refine ⟨max p q, fun z hz => ?_⟩
  rw [disc_prod]
  exact fun _ hw => ⟨h _ hz.1 (disc_anti (le_max_left ..) hw.1),
    g _ hz.2 (disc_anti (le_max_right ..) hw.2)⟩

end

variable [AddCommGroup A] [PriceGroup A]

@[simp] theorem mem_disc_self : x ∈ disc p x := by
  rw [mem_disc, sub_self]
  exact .zero

theorem disc_subset (hy : y ∈ disc p x) : disc p y ⊆ disc p x :=
  fun _ hz => (mem_disc.mp hz).sub_trans hy

theorem disc_eq (hy : y ∈ disc p x) : disc p y = disc p x :=
  (disc_subset hy).antisymm (disc_subset (mem_disc.mp hy).sub_symm)

omit [PriceGroup A] in
theorem add_mem_disc (hy : High p y) : x + y ∈ disc p x := by
  rw [mem_disc, add_sub_cancel_left]
  exact hy

theorem NearZ.mem (h : NearZ x S) : x ∈ S :=
  let ⟨_, h⟩ := h
  h mem_disc_self

theorem WideZ.compl (h : WideZ S) : WideZ Sᶜ :=
  let ⟨p, h⟩ := h
  ⟨p, fun _ hx _ hy hy' => hx (h _ hy' (mem_disc.mp hy).sub_symm)⟩

theorem WideZ.disc (p : ℝ) (x : A) : WideZ (disc p x) :=
  ⟨p, fun _ => disc_subset⟩

end Disc

section
variable [Zoom] {t : K}

theorem mem_delta : t ∈ delta ↔ High 0 t := Iff.rfl

@[simp] theorem zero_mem_delta : (0 : K) ∈ delta := High.zero

theorem delta_eq_disc : delta = disc 0 (0 : K) :=
  Set.ext fun t => by rw [mem_delta, mem_disc, sub_zero]

theorem WideZ.delta : WideZ delta := by rw [delta_eq_disc]; exact WideZ.disc _ _

end

/-! ## Boxes -/

section Box

variable {ι : Type} {A : ι → Type} [∀ i, Prices (A i)] {r s : ι → ℝ} {x y : ∀ i, A i}

section
variable [∀ i, Sub (A i)]

theorem mem_box : y ∈ box r x ↔ ∀ i, High (r i) (y i - x i) := Iff.rfl

theorem box_anti (h : r ≤ s) : box s x ⊆ box r x :=
  fun _ hy i => (hy i).mono (h i)

theorem disc_subset_box {p : ℝ} (h : ∀ i, r i ≤ p) : disc p x ⊆ box r x :=
  fun _ hy i => ((mem_disc.mp hy).apply i).mono (h i)

theorem box_const [Finite ι] (p : ℝ) : box (fun _ => p) x = disc p x :=
  Set.ext fun _ => high_pi_iff.symm

end

variable [∀ i, AddCommGroup (A i)] [∀ i, PriceGroup (A i)]

@[simp] theorem mem_box_self : x ∈ box r x :=
  fun _ => mem_disc_self

theorem box_subset (hy : y ∈ box r x) : box r y ⊆ box r x :=
  fun _ hz i => (hz i).sub_trans (hy i)

theorem box_eq (hy : y ∈ box r x) : box r y = box r x :=
  (box_subset hy).antisymm (box_subset fun i => (hy i).sub_symm)

theorem WideZ.box [Finite ι] (r : ι → ℝ) (x : ∀ i, A i) : WideZ (box r x) :=
  let ⟨p, h⟩ := (Set.finite_range r).bddAbove
  ⟨p, fun _ hy => (disc_subset_box fun i => h ⟨i, rfl⟩).trans (box_subset hy)⟩

end Box

/-! ## Coordinate vectors -/

namespace Cart

variable [Zoom] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

open Classical in
/-- Coordinate vector. -/
@[no_expose] def unit (i : Index A) : A := coord.symm (Pi.single i 1)

theorem coord_unit [DecidableEq (Index A)] (i : Index A) :
    coord (unit i) = Pi.single i 1 := by
  rw [unit, LinearEquiv.apply_symm_apply]
  congr 1
  exact Subsingleton.elim _ _

theorem sum_coord [Fintype (Index A)] (x : A) :
    ∑ i, coord x i • unit i = x := by
  classical
  apply coord.injective
  simp_rw [map_sum, map_smul, coord_unit]
  ext i
  simp [Pi.single_apply]

theorem price_unit (i : Index A) : Price 0 (unit i) := by
  classical
  refine price_iff.mpr fun j => ?_
  rw [coord_unit, Pi.single_apply]
  split
  · exact .one
  · exact .zero

end Cart

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
