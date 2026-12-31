module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.DetAMACombat

/-!
# Block substitutions for action calculations

These are monomial substitutions in which we can still pick out
individual degrees; equivalently we consolidate several leaves
into one. We use them

* in calculating how a coefficient of the Euler density depends
  on the metric's coefficient at that degree (and variants);
* in extracting cubic couplings near poles;
* in consolidating an entire chain of attachments into one leaf.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section

noncomputable section

variable {σ τ R : Type}

/-! ## Blocks -/

namespace Det

/-- A monomial substitution, faithful on degrees; for convenience
we also assume it reflects order on multi-indices. -/
structure Blocks (σ τ : Type) where
  toFun : MI σ → MI τ
  map_zero' : toFun 0 = 0
  map_add' : ∀ i j, toFun (i + j) = toFun i + toFun j
  le_iff : ∀ {i j}, toFun i ≤ toFun j ↔ i ≤ j

namespace Blocks

variable (b : Blocks σ τ)

instance : CoeFun (Blocks σ τ) (fun _ => MI σ → MI τ) := ⟨fun a => a.toFun⟩

@[simp] theorem map_zero : b 0 = 0 := b.map_zero'

@[simp] theorem map_add (i j) : b (i + j) = b i + b j := b.map_add' ..

theorem injective : Function.Injective b := by
  intro i j h
  exact le_antisymm (b.le_iff.mp h.le) (b.le_iff.mp h.ge)

@[simp] theorem map_eq_zero {i} : b i = 0 ↔ i = 0 := b.injective.eq_iff' b.map_zero

theorem map_sub {i j} (h : j ≤ i) : b (i - j) = b i - b j := by
  exact (tsub_eq_of_eq_add (by rw [← map_add, tsub_add_cancel_of_le h])).symm

section
variable [Finite σ]

/-- Each block has a positive entry on which all other blocks vanish.
For example, mutually disjoint nonempty blocks. -/
def Private (w : σ → MI τ) : Prop :=
  ∀ i, ∃ j, 0 < w i j ∧ ∀ k, k ≠ i → w k j = 0

def make {w : σ → MI τ} (hw : Private w) : Blocks σ τ where
  toFun := MI.weight w
  map_zero' := MI.weight_zero ..
  map_add' := MI.weight_add _
  le_iff := by
    intro I J
    constructor
    · intro h i
      obtain ⟨j, hp, he⟩ := hw i
      have hm K : MI.weight w K j = K i * w i j := by
        unfold MI.weight
        rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i (MI.mem_letters i)]
        · rfl
        · intro k _ hn
          change K k * w k j = 0
          rw [he k hn, mul_zero]
      have ha := h j
      rw [hm, hm] at ha
      exact Nat.le_of_mul_le_mul_right ha hp
    · intro h
      rw [← add_tsub_cancel_of_le h, MI.weight_add]
      exact le_self_add

@[simp] theorem make_basis {w : σ → MI τ} (hw : Private w) (i) :
    make hw (MI.basis i) = w i := MI.weight_basis ..
end

open Classical in
/-- Re-index, extending by zero. -/
def inflate [Zero R] (u : Series σ R) : Series τ R :=
  ⟨fun j => if h : j ∈ Set.range b then u h.choose else 0⟩

@[simp] theorem inflate_on [Zero R] (u : Series σ R) (i) :
    b.inflate u (b i) = u i := by
  have h : b i ∈ Set.range b := Set.mem_range_self i
  rw [inflate]
  dsimp only
  rw [dite_eq_left h, b.injective h.choose_spec]

theorem inflate_off [Zero R] (u : Series σ R) {j} (h : j ∉ Set.range b) :
    b.inflate u j = 0 := dite_eq_right h

@[simp] theorem inflate_head [Zero R] (u : Series σ R) : b.inflate u 0 = u 0 :=
  b.map_zero ▸ b.inflate_on u 0

theorem eq_inflate [Zero R] {u : Series σ R} {v : Series τ R}
    (h : ∀ i, v (b i) = u i) (hz : ∀ j, j ∉ Set.range b → v j = 0) :
    v = b.inflate u := by
  ext j
  by_cases hj : j ∈ Set.range b
  · obtain ⟨i, rfl⟩ := hj
    rw [h, inflate_on]
  · rw [hz _ hj, b.inflate_off _ hj]

@[simp] theorem inflate_zero [Zero R] : b.inflate (R := R) 0 = 0 :=
  (b.eq_inflate (fun _ => rfl) (fun _ _ => rfl)).symm

variable [Semiring R] [Finite σ] [Finite τ]

theorem inflate_C (x : R) : b.inflate (Series.C x) = Series.C x := by
  classical
  refine (b.eq_inflate ?_ ?_).symm
  · simp [Series.C_apply]
  · rintro j hj
    refine Series.C_ne _ ?_
    rintro rfl
    exact hj ⟨_, b.map_zero⟩

/-- Inflation respects ring operations. -/
def hom : Series σ R →+* Series τ R where
  toFun := b.inflate
  map_one' := b.inflate_C 1
  map_zero' := b.inflate_zero
  map_add' u v := by
    refine (b.eq_inflate (by simp) ?_).symm
    intro j hj
    rw [Series.add_apply, b.inflate_off _ hj, b.inflate_off _ hj, add_zero]
  map_mul' u v := by
    classical
    refine (b.eq_inflate ?_ ?_).symm
    · intro i
      rw [Series.mul_apply, Series.mul_apply, MI.split_sum_eq, MI.split_sum_eq]
      let r := Finset.image b i.box
      have hr : r ⊆ (b i).box := by
        intro j hj
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
        exact MI.mem_box.mpr (b.le_iff.mpr (MI.mem_box.mp hk))
      rw [← Finset.sum_subset hr, Finset.sum_image b.injective.injOn]
      · apply Finset.sum_congr rfl
        intro k hk
        rw [← b.map_sub (MI.mem_box.mp hk), inflate_on, inflate_on]
      · intro j hj hj'
        rw [b.inflate_off, zero_mul]
        rintro ⟨k, rfl⟩
        exact hj' (Finset.mem_image_of_mem _ (MI.mem_box.mpr (b.le_iff.mp (MI.mem_box.mp hj))))
    · intro j hj
      rw [Series.mul_apply]
      refine Finset.sum_eq_zero ?_
      rintro ⟨k,l⟩ hkl
      by_cases hk : k ∈ Set.range b
      · obtain ⟨i, rfl⟩ := hk
        rw [b.inflate_off v, mul_zero]
        rintro ⟨i', rfl⟩
        exact hj ⟨_, (b.map_add i i').trans (MI.mem_split.mp hkl)⟩
      · rw [b.inflate_off _ hk, zero_mul]

end Blocks
end Det

/-! ## Change of series rings -/

namespace Invoice.File

section

variable {S : Type} [CommRing R] [CommRing S] [Finite σ] [Finite τ]

/-- Compatible projections to constants. -/
def Leads (φ : Series σ R →+* Series τ S) : Prop :=
  ∀ x, φ (Series.C (x 0)) = Series.C (φ x 0)

structure Follows (φ : Series σ R →+* Series τ S) (u : File σ R) (v : File τ S) : Prop where
  leads : Leads φ
  map (a : Port) : φ (u a) = v a

variable {φ : Series σ R →+* Series τ S}

theorem Leads.zero (h : Leads φ) {x} (hz : x 0 = 0) : φ x 0 = 0 := by
  simpa [hz] using congrArg Series.head (h x).symm

theorem Leads.one (h : Leads φ) {x} (hz : x 0 = 1) : φ x 0 = 1 := by
  simpa [hz] using congrArg Series.head (h x).symm

theorem Leads.inv (h : Leads φ) {x} (hx : x 0 = 0) :
    φ (Series.inv1 x) = Series.inv1 (φ x) := by
  have hk := congrArg φ (Series.mul_inv1 hx)
  rw [map_mul, map_add, map_one, mul_comm] at hk
  exact left_inv_eq_right_inv hk (Series.mul_inv1 (h.zero hx))

variable {u : File σ R} {v : File τ S}

theorem Follows.value (h : Follows φ u v) :
    u.g.v.map φ = v.g.v := Matrix.ext fun i j => h.map (.metric (.v i j))

theorem Follows.d (h : Follows φ u v) (k) :
    (u.g.d k).map φ = v.g.d k := Matrix.ext fun i j => h.map (.metric (.d k i j))

theorem Follows.dd (h : Follows φ u v) (k l) :
    (u.g.dd k l).map φ = v.g.dd k l := Matrix.ext fun i j => h.map (.metric (.dd k l i j))

theorem delta_head : u.delta 0 = 0 := by simp [delta, tail]

theorem Follows.change (h : Follows φ u v) : φ u.delta = v.delta := by
  rw [delta, delta, tail, tail, map_sub, h.leads, map_mul, h.map, RingHom.map_det,
    RingHom.mapMatrix_apply, h.value]

theorem Follows.inverse (h : Follows φ u v) :
    u.inv.map φ = v.inv := by
  rw [inv, inv, ← RingHom.mapMatrix_apply, Series.mapMatrix_smul, map_mul, h.map,
    h.leads.inv delta_head, h.change, RingHom.map_adjugate, RingHom.mapMatrix_apply, h.value]

variable [Algebra ℚ R] [Algebra ℚ S]

theorem Leads.sqrt (h : Leads φ) {x} (hx : x 0 = 0) :
    φ (Series.sqrt1 EE.half x) = Series.sqrt1 EE.half (φ x) := by
  ext n
  refine Series.Agree.of_square (MI.down_le n) ?_ ?_ (show n ≤ n from le_rfl)
  · rw [← map_mul, Series.sqrt1_sq _ hx EE.half_add_half, map_add, map_one,
      Series.sqrt1_sq _ (h.zero hx) EE.half_add_half]; exact .refl _
  · rw [h.one (by simp), Series.sqrt1_apply_zero]
    exact isUnit_iff_exists_inv.mpr ⟨EE.half, by rw [add_mul, one_mul, EE.half_add_half]⟩

theorem Follows.volume (h : Follows φ u v) : φ u.mu = v.mu := by
  rw [mu, mu, map_mul, h.map, h.leads.sqrt delta_head, h.change]

theorem Follows.density (h : Follows φ u v) (i j) :
    φ (u.density i j) = v.density i j := by
  have hm := EE.map_density φ (u .lam) u.mu u.g.v u.inv u.g.d u.g.dd
  simp only [h.map, h.volume, h.value, h.inverse, h.d, h.dd] at hm
  exact congrArg (fun a => a i j) hm

theorem Follows.lagr (h : Follows φ u v) : φ u.lagr = v.lagr := by
  unfold File.lagr
  simp only [EE.map_lagr, h.map, h.volume, h.inverse, h.d, h.dd]

end
end Invoice.File

/-! ## Moving field coefficients -/

namespace Rest

open ZoomCalc
variable [Finite σ] [Finite τ] [Zoom] (G : Rest) (b : Det.Blocks σ τ)

variable [Cal.ZoomTheory]
theorem jet4_zero (X : K4) : jet4 0 X = 0 := by
  funext a
  cases a <;> simp [jet4, EE.Spot.dm, EE.Spot.ddm, Cal.D_const]

variable (p : Series σ KC) (g : Series σ MF)

theorem follows_inflate (X : K4) :
    Invoice.File.Follows b.hom (G.post p g X)
      (G.post (b.inflate p) (b.inflate g) X) where
  leads x := by
    change b.inflate _ = Series.C (b.inflate x 0)
    rw [b.inflate_head, b.inflate_C]
  map a := by
    change b.inflate _ = _
    cases a with
    | metric v =>
      unfold post
      refine (b.eq_inflate (by simp) ?_).symm
      intro j hj
      dsimp only
      rw [b.inflate_off _ hj, jet4_zero]
      rfl
    | lam => rfl
    | _ => simp [post, b.inflate_C]

theorem scrap_inflate (i : MI σ) :
    G.scrap (b.inflate p) (b.inflate g) (b i) = G.scrap p g i := by
  ext X k l : 2
  change (G.post _ _ X).density k l _ = _
  rw [← (G.follows_inflate b p g X).density k l]
  exact b.inflate_on _ i

theorem paper_inflate (i : MI σ) :
    G.paper (b.inflate p) (b.inflate g) (b i) = G.paper p g i := by
  funext X
  change (G.post _ _ X).lagr _ = _
  rw [← (G.follows_inflate b p g X).lagr]
  exact b.inflate_on _ i

theorem hit_inflate (i : MI σ) :
    G.hit (b.inflate g) (b i) = G.hit g i := by
  rw [hit, hit, ← scrap_inflate G b]
  unfold rate
  rw [b.inflate_C]

theorem bill_inflate (i : MI σ) :
    G.bill (b.inflate g) (b i) = G.bill g i := by
  rw [bill, bill, ← paper_inflate G b]
  unfold rate
  rw [b.inflate_C]

end Rest

/-! ## Sparse variations -/

namespace Invoice.Recipe

variable [CommRing R] [Algebra ℚ R]
variable {i n : MI σ} {d c : ℕ} {x : File σ R → R}

/-- Difference supported above i depends only on base data
in complementary degrees. More precisely, the data of u−v
up to degree n and v up to degree n−i suffice, as u−v
is supported on degrees ≥ i. -/
theorem variation (r : Recipe n d c x) {u v w z : File σ R}
    (low : ∀ j, j ≤ n → ¬ i ≤ j → ∀ a, u a j = v a j)
    (same : ∀ j, j ≤ n → ∀ a, u a j - v a j = w a j - z a j)
    (base : ∀ j, i + j ≤ n → ∀ a, v a j = z a j) :
    x u - x v = x w - x z := by
  induction r with
  | atom => exact same _ le_rfl _
  | zero => rfl
  | one => rfl
  | half => rfl
  | mono _ _ ih => exact ih low same base
  | neg _ ih => linear_combination -(ih low same base)
  | add _ _ ih jh =>
    rw [add_sub_add_comm, ih low same base, jh low same base, add_sub_add_comm]
  | @mul n _ _ m _ _ x y hx hy ih jh =>
    specialize ih (fun j hj => low _ (hj.trans le_self_add))
      (fun j hj => same _ (hj.trans le_self_add))
      (fun j hj => base _ (hj.trans le_self_add))
    specialize jh (fun j hj => low _ (hj.trans le_add_self))
      (fun j hj => same _ (hj.trans le_add_self))
      (fun j hj => base _ (hj.trans le_add_self))
    have a : (x v - x z) * (y u - y v) = 0 := by
      by_cases h : i ≤ m
      · have e : x v = x z :=
          hx.congr fun j hj a _ => base j (by rw [add_comm i]; exact add_le_add hj h) a
        rw [e, sub_self, zero_mul]
      · have e : y u = y v :=
          hy.congr fun j hj a _ => low j (hj.trans le_add_self) (fun l => h (l.trans hj)) a
        rw [e, sub_self, mul_zero]
    have b : (y v - y z) * (x u - x v) = 0 := by
      by_cases h : i ≤ n
      · have e : y v = y z := hy.congr fun j hj a _ => base j (add_le_add h hj) a
        rw [e, sub_self, zero_mul]
      · have e : x u = x v :=
          hx.congr fun j hj a _ => low j (hj.trans le_self_add) (fun l => h (l.trans hj)) a
        rw [e, sub_self, mul_zero]
    dsimp only
    rw [sub_eq_iff_eq_add.mp ih.symm, sub_eq_iff_eq_add.mp jh.symm]
    linear_combination a + b

/-- A positive coefficient vanishes when all inputs carrying
a given variable vanish. -/
theorem vanish (r : Recipe n d c x) (u : File σ R) (b : σ)
    (hz : ∀ j, j ≤ n → 0 < j b → ∀ a, u a j = 0)
    (hn : 0 < n b) : x u = 0 := by
  induction r with
  | atom => exact hz _ le_rfl hn _
  | zero => rfl
  | one | half => exact (lt_irrefl 0 hn).elim
  | mono _ _ ih => exact ih hz hn
  | neg _ ih => simp only [ih hz hn, neg_zero]
  | add _ _ ih jh => simp only [ih hz hn, jh hz hn, add_zero]
  | @mul n _ _ m _ _ x y _ _ ih jh =>
    dsimp only
    rcases Nat.add_pos_iff_pos_or_pos.mp hn with h | h
    · rw [ih (fun _ l => hz _ (l.trans le_self_add)) h, zero_mul]
    · rw [jh (fun _ l => hz _ (l.trans le_add_self)) h, mul_zero]

end Invoice.Recipe

namespace Invoice.Recipe

variable [CommRing R] [Algebra ℚ R]
variable {i n : MI σ} {d c : ℕ} {x : File σ R → R}

/-- Read off a sparse difference on a smaller file. -/
theorem read (r : Recipe n d c x) {u v w : File σ R} (b : σ)
    (hn : 0 < n b)
    (low : ∀ j, j ≤ n → ¬ i ≤ j → ∀ a, u a j = v a j)
    (marked : ∀ j, j ≤ n → 0 < j b → ∀ a, w a j = u a j - v a j)
    (co : ∀ j, i + j ≤ n → ∀ a, w a j = u a j) :
    x u - x v = x w := by
  let z := w - (u - v)
  have hv : x z = 0 :=
    r.vanish z b (fun _ l h a => sub_eq_zero.mpr (marked _ l h a)) hn
  rw [← sub_zero (x w), ← hv]
  refine r.variation low (fun _ _ _ => (sub_sub_cancel ..).symm) ?_
  intro j l a
  change v a j = w a j - (u a j - v a j)
  rw [co j l, sub_sub_cancel]

theorem read_top (r : Recipe n d c x) {u v w : File σ R} (hn : n ≠ 0)
    (low : ∀ j, j < n → ∀ a, u a j = v a j)
    (head : ∀ a, w a 0 = u a 0)
    (lower : ∀ j, j ≠ 0 → j < n → ∀ a, w a j = 0)
    (top : ∀ a, w a n = u a n - v a n) :
    x u - x v = x w := by
  obtain ⟨b, hb⟩ := MI.exists_basis_le hn
  refine r.read b (MI.basis_le_iff.mp hb)
    (i := n) (fun j l h => low j (lt_of_le_not_ge l h)) ?_ ?_
  · intro j l h a
    rcases l.eq_or_lt with e | hj
    · rw [e]; exact top a
    · have h₀ : j ≠ 0 := by rintro rfl; exact lt_irrefl 0 h
      rw [lower _ h₀ hj, low _ hj, sub_self]
  · intro j l a
    have hj : j = 0 := by simpa using l
    rw [hj, head]

end Invoice.Recipe

namespace Det.Blocks

open Invoice

variable [Finite σ] [Finite τ] (b : Blocks σ τ)

def push [Zero R] (f : File σ R) : File τ R :=
  fun a => b.inflate (f a)

variable [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
theorem follows_push (f : File σ R) : File.Follows b.hom f (b.push f) where
  leads x := by
    change b.inflate _ = Series.C (b.inflate x 0)
    rw [b.inflate_head, b.inflate_C]
  map _ := rfl

theorem density_push (f : File σ R) (n : MI σ) (i j) :
    (b.push f).density i j (b n) = f.density i j n := by
  rw [← (b.follows_push f).density]
  exact b.inflate_on _ _

variable (r : Base R) (g : σ → Jet R)
omit [Finite σ] [Finite τ] [Algebra ℚ R]

theorem push_cube_basis (i : σ) (a) :
    b.push (cube r g) a (b (MI.basis i)) = base 0 0 0 (g i) a := by
  rw [push, inflate_on, cube_basis]

theorem push_cube_zero (a) : b.push (cube r g) a 0 = r a := by
  rw [push, inflate_head, cube_zero]

theorem push_cube_other {j} (hj : j ≠ 0) (h : ∀ i, j ≠ b (MI.basis i)) (a) :
    b.push (cube r g) a j = 0 := by
  by_cases hr : j ∈ Set.range b
  · obtain ⟨k, rfl⟩ := hr
    rw [push, inflate_on, cube_other _ _ (mt b.map_eq_zero.mpr hj)]
    rintro ⟨i, rfl⟩; exact h i rfl
  · exact b.inflate_off _ hr

end Det.Blocks

namespace Invoice.File

variable [Finite σ] [CommRing R] [Algebra ℚ R]
variable {u v : File σ R} {n : MI σ}

/-- Dependence on the top metric jet. -/
theorem density_sub_top (hn : n ≠ 0) (r : Base R) (g : Jet R)
    (low : ∀ k, k < n → ∀ a, u a k = v a k)
    (head : ∀ a, u a 0 = r a)
    (top : ∀ a, u a n - v a n = base 0 0 0 g a) (i j) :
    u.density i j n - v.density i j n = L r g i j := by
  obtain ⟨p, hp⟩ := MI.exists_basis_le hn
  let pri : Det.Blocks.Private (fun _ : Unit => n) :=
    fun _ => ⟨p, MI.basis_le_iff.mp hp, fun _ h => (h rfl).elim⟩
  let b := Det.Blocks.make pri
  have hb (a : Unit) : b (MI.basis a) = n := Det.Blocks.make_basis pri a
  unfold L
  rw [Matrix.of_apply, ← b.density_push, hb]
  refine (Invoice.density n i j).read_top hn low ?_ ?_ ?_
  · intro a; rw [b.push_cube_zero, head]
  · exact fun k h hk => b.push_cube_other _ _ h (fun a => (hb a).symm ▸ hk.ne)
  · intro a
    rw [top, ← hb (), b.push_cube_basis]

variable {a : σ}

/-- Dependence on one block joint with the mark: the Hessian term. -/
private theorem density_mixed (hn : n ≠ 0) (ha : n a = 0)
    (r : Base R) (g h : Jet R)
    (low : ∀ k, k ≤ n + MI.basis a → ¬ n ≤ k → ∀ l, u l k = v l k)
    (head : ∀ l, u l 0 = r l)
    (slot : ∀ l, u l (MI.basis a) = base 0 0 0 g l)
    (sub : ∀ l, u l n - v l n = base 0 0 0 h l)
    (top : ∀ l, u l (n + MI.basis a) = v l (n + MI.basis a))
    (i j) :
    u.density i j (n + MI.basis a) - v.density i j (n + MI.basis a) =
      B r g h i j := by
  obtain ⟨p, hp⟩ := MI.exists_basis_le hn
  have hp₀ := MI.basis_le_iff.mp hp
  have hpa : p ≠ a := by rintro rfl; simp [ha] at hp₀
  have pra : MI.basis a p = 0 := MI.basis_ne hpa
  have pri : Det.Blocks.Private (duo (MI.basis a) n) := by
    rintro (_ | _)
    · exact ⟨a, by simp [duo], by rintro (_ | _) h'; exact (h' rfl).elim; exact ha⟩
    · exact ⟨p, hp₀, by rintro (_ | _) h'; exact pra; exact (h' rfl).elim⟩
  let b := Det.Blocks.make pri
  have bf : b (MI.basis false) = MI.basis a := Det.Blocks.make_basis pri false
  have bt : b (MI.basis true) = n := Det.Blocks.make_basis pri true
  have cases_le (k : MI σ) (hk : k ≤ MI.basis a) : k = 0 ∨ k = MI.basis a := by
    refine or_iff_not_imp_left.mpr fun he => MI.eq_of_le_size hk ?_
    rw [MI.size_basis]; exact MI.size_pos.mpr he
  rw [B, Matrix.of_apply, ← b.density_push, b.map_add, bf, bt, add_comm (MI.basis a)]
  refine (Invoice.density _ i j).read p (by simpa [pra]) low ?_ ?_
  · intro k hk hkp l
    by_cases hk' : k = n
    · rw [hk', sub, ← bt, b.push_cube_basis]; rfl
    have kn : k ≠ 0 := by rintro rfl; exact lt_irrefl 0 hkp
    have hs : ∀ i, k ≠ b (MI.basis i) := by
      rintro (_ | _) he
      · rw [he, bf, pra] at hkp; exact lt_irrefl _ hkp
      · exact hk' (he.trans bt)
    rw [b.push_cube_other _ _ kn hs]
    symm
    refine sub_eq_zero.mpr ?_
    by_cases hle : n ≤ k
    · have ke := add_tsub_cancel_of_le hle
      rw [← ke] at hk
      rcases cases_le _ (le_of_add_le_add_left hk) with h' | h'
      · rw [h', add_zero] at ke; exact (hk' ke.symm).elim
      · rw [← ke, h', top]
    · exact low k hk hle _
  · intro k hk l
    rcases cases_le _ (le_of_add_le_add_left hk) with e | e
    · rw [e, head, b.push_cube_zero]
    · rw [e, slot, ← bf, b.push_cube_basis]; rfl

/-- Dependence on one block at a marked coefficient. -/
theorem density_sub_mark (hn : n ≠ 0) (ha : n a = 0)
    (r : Base R) (g h h' : Jet R)
    (low : ∀ k, k ≤ n + MI.basis a → ¬ n ≤ k → ∀ l, u l k = v l k)
    (head : ∀ l, u l 0 = r l)
    (slot : ∀ l, u l (MI.basis a) = base 0 0 0 g l)
    (sub : ∀ l, u l n - v l n = base 0 0 0 h l)
    (top : ∀ l, u l (n + MI.basis a) - v l (n + MI.basis a) = base 0 0 0 h' l)
    (i j) :
    u.density i j (n + MI.basis a) - v.density i j (n + MI.basis a) =
      L r h' i j + B r g h i j := by
  classical
  let m := n + MI.basis a
  let w : File σ R := fun l => ⟨fun k => if k = m then v l k else u l k⟩
  have h0 : m ≠ 0 := by simp [m, hn]
  have low' k (hk : k ≠ m) l : w l k = u l k := ite_eq_right hk
  have high l : w l m = v l m := ite_eq_left rfl
  have hw : u.density i j m - w.density i j m = L r h' i j :=
    density_sub_top h0 r h' (fun k hk l => (low' k hk.ne l).symm) head
      (fun l => by rw [high]; exact top l) i j
  have hw' : w.density i j m - v.density i j m = B r g h i j := by
    refine density_mixed hn ha r g h ?_ ?_ ?_ ?_ high i j
    · intro k hk hkn l
      have he : k ≠ m := by rintro rfl; exact hkn le_self_add
      rw [low' _ he, low k hk hkn]
    · intro l; rw [low' _ h0.symm, head]
    · intro l; rw [low' _ (Ne.symm (by simp [m, hn])), slot]
    · intro l; rw [low' _ (Ne.symm (by simp [m])), sub]
  rw [← hw, ← hw', sub_add_sub_cancel]

theorem density_pair (f : File σ R) {a b : σ} (hab : a ≠ b)
    (r : Base R) (g h t : Jet R)
    (head : ∀ l, f l 0 = r l)
    (fst : ∀ l, f l (MI.basis a) = base 0 0 0 g l)
    (snd : ∀ l, f l (MI.basis b) = base 0 0 0 h l)
    (top : ∀ l, f l (MI.basis a + MI.basis b) = base 0 0 0 t l)
    (i j) :
    f.density i j (MI.basis a + MI.basis b) = L r t i j + B r g h i j := by
  rw [add_comm (MI.basis a)] at top ⊢
  let v : Invoice.File σ R := fun l => ⟨fun k => if 0 < k b then 0 else f l k⟩
  let m := MI.basis b + MI.basis a
  have hb : 0 < m b := by simp [m]
  have hv k (h : 0 < k b) l : v l k = 0 := ite_eq_left h
  have zero : v.density i j m = 0 :=
    (Invoice.density m i j).vanish v b (fun k _ => hv k) hb
  change f.density i j m = _
  rw [← sub_zero (f.density i j m), ← zero]
  refine Invoice.File.density_sub_mark (MI.basis_ne_zero b) (MI.basis_ne hab)
    r g h t ?_ head fst ?_ ?_ i j
  · intro k _ hk l
    rw [MI.basis_le_iff] at hk
    exact (ite_eq_right hk).symm
  · intro l
    rw [hv _ (by simp), sub_zero]
    exact snd l
  · intro l
    rw [hv _ hb, sub_zero]
    exact top l

end Invoice.File

/-! ## Consequences for fields -/

namespace Rest

open ZoomCalc
variable [Zoom] [Finite σ] {G : Rest} {u v : Series σ MF}
variable [Cal.ZoomTheory]

theorem jet4_sub {f g : MF} {X} (hf : HolAt f X) (hg : HolAt g X) :
    jet4 (f - g) X = jet4 f X - jet4 g X := by
  rw [← Cal.niceM_zoom] at hf hg
  funext a; cases a with
  | v => rfl
  | d k i j => exact congrArg (fun a => a k i j) (EE.Spot.dm_sub hf hg)
  | dd k l i j => exact congrArg (fun a => a k l i j) (EE.Spot.ddm_sub hf hg)

theorem post_sub (G : Rest) (p : Series σ KC) {X} {n : MI σ}
    (hu : HolAt (u n) X) (hv : HolAt (v n) X) (a) :
    G.post p u X a n - G.post p v X a n =
      Invoice.base 0 0 0 (jet4 (u n - v n) X) a := by
  rw [jet4_sub hu hv]
  cases a <;> simp [post, Invoice.base]

/-- The top variation contributes via the linearized operator.
Regularity needed only there. -/
theorem Valid.scrap_sub (hG : G.Valid) (p : Series σ KC) (hp : p 0 = G.lam)
    (head : u 0 = G.gc) {n : MI σ} (hn : n ≠ 0) (h : ∀ k, k < n → u k = v k)
    {X} (hu : HolAt (u n) X) (hv : HolAt (v n) X) :
    G.scrap p u n X - G.scrap p v n X = G.L (u n - v n) X := by
  rw [hG.L_eq]
  ext i j : 1
  exact Invoice.File.density_sub_top hn _ _
    (fun k hk => G.post_congr rfl (h k hk) X)
    (fun a => by rw [G.post_congr (q := G.rate) (by simp [rate, hp]) rfl X a,
                     G.post_head head])
    (G.post_sub p hu hv) i j

theorem Valid.hit_sub (hG : G.Valid) (head : u 0 = G.gc)
    {n : MI σ} (hn : n ≠ 0) (h : ∀ k, k < n → u k = v k)
    (hu : Reg (u n)) (hv : Reg (v n)) :
    G.hit u n - G.hit v n = G.L (u n - v n) :=
  funext fun X => hG.scrap_sub _ (by simp [rate]) head hn h (hu.holAt X) (hv.holAt X)

/-- Sparse variation in a marked calculation (with constant
cosmological term). -/
theorem Valid.hit_sub_mark (hG : G.Valid) (head : u 0 = G.gc)
    {n : MI σ} {a} (hn : n ≠ 0) (ha : n a = 0)
    (low : ∀ k, k ≤ n + MI.basis a → ¬ n ≤ k → u k = v k)
    (hu : Reg (u n)) (hv : Reg (v n))
    (hu' : Reg (u (n + MI.basis a))) (hv' : Reg (v (n + MI.basis a))) :
    G.hit u (n + MI.basis a) - G.hit v (n + MI.basis a) =
      G.L (u (n + MI.basis a) - v (n + MI.basis a)) +
      G.D2 (u (MI.basis a)) (u n - v n) := by
  funext X
  rw [Pi.add_apply, hG.L_eq]
  ext i j : 1
  exact Invoice.File.density_sub_mark hn ha _ _ _ _
    (fun k hk e => G.post_congr rfl (low k hk e) X)
    (G.post_head head X)
    (G.post_pos _ _ (MI.basis_ne_zero _))
    (G.post_sub _ (hu.holAt _) (hv.holAt _))
    (G.post_sub _ (hu'.holAt _) (hv'.holAt _)) i j

omit [Cal.ZoomTheory] in
/-- Two slots. -/
theorem Valid.hit_pair (hG : G.Valid) (head : u 0 = G.gc) {a b} (hab : a ≠ b) :
    G.hit u (MI.basis a + MI.basis b) =
      G.L (u (MI.basis a + MI.basis b)) + G.D2 (u (MI.basis a)) (u (MI.basis b)) := by
  funext X
  rw [Pi.add_apply, hG.L_eq]
  ext i j : 1
  exact Invoice.File.density_pair (G.post G.rate u X) hab _ _ _ _
    (G.post_head head X) (G.post_pos _ _ (MI.basis_ne_zero _))
    (G.post_pos _ _ (MI.basis_ne_zero _)) (G.post_pos _ _ (by simp)) i j

end Rest

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
