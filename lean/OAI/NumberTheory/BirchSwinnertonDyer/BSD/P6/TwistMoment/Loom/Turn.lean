module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Loom.Gaussian

/-!
# Two expansions before and after a Poisson turn

In `yarn q v`, we have a Jacobi sum weighted by `dye`, over squarefree n.
`dye` = sum over all squares without coprimality. Factor a square multiplier
into soft parts and hard part: k=d*e*h, d supported on r, e on s (q=rs),
h coprime to q. Thus `yarn` becomes a sum over d,e of `spin` at shifted
scale, ready for Poisson.

In the other direction we need Mellin separation in a **slice** of
`spin` by size of the squarefree core. Here we face squares **with**
coprimality. Sieve this out, obtaining finite Dirichlet polynomials
times the Mellin weight of `dye`.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Loom
open Filter
open scoped Topology Real Complex ComplexConjugate Classical
open Finset

variable {q r s : ℕ+}

def bin (n : ℕ+) := ⌈ht n⌉₊

lemma bin_bounds {n : ℕ+} {k : ℕ} (h : bin n = k) :
    (k : ℝ)-1 ≤ ht n ∧ ht n ≤ k := by
  subst k
  exact ⟨sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (ht_nonneg n)).le, Nat.le_ceil _⟩

lemma finite_ht {α : Type} {m : α → ℕ+} (hi : Function.Injective m)
    (X : ℝ) (h : ∀ i, ht (m i) ≤ X) : Finite α := by
  refine Finite.of_injective (fun i => (⟨(m i).val, ?_⟩ : Set.Iic ⌈rexp X⌉₊))
    (fun i j e => by have := congrArg Subtype.val e; exact hi (PNat.coe_inj.mp this))
  refine Nat.cast_le (α := ℝ) |>.mp ?_
  rw [← exp_ht]
  exact (Real.exp_le_exp.mpr (h i)).trans (Nat.le_ceil _)

abbrev Cell (X : ℕ) := {n : Core // bin n.1 = X}

abbrev Tops (r : ℕ+) (D : ℕ) := {d : SoftPart r // bin d.1 = D}

instance (X : ℕ) : Fintype (Cell X) := by
  have := finite_ht (α := Cell X) (Subtype.val_injective.comp Subtype.val_injective)
    X (fun i => (bin_bounds i.2).2)
  exact Fintype.ofFinite _

instance (r : ℕ+) (D : ℕ) : Fintype (Tops r D) := by
  have := finite_ht (α := Tops r D) (Subtype.val_injective.comp Subtype.val_injective)
    D (fun i => (bin_bounds i.2).2)
  exact Fintype.ofFinite _

def yarn (q : ℕ+) (v : ℝ) :=
  ∑' i : Core × ℕ+, chi q i.1.1 * wave (ht i.1.1 - v + 2*ht i.2)

lemma yarn_double (q : ℕ+) (v : ℝ) :
    HasSum (fun i : Core × ℕ+ => chi q i.1.1 * wave (ht i.1.1 - v + 2*ht i.2)) (yarn q v) := by
  obtain ⟨C,h⟩ := bound_wave
  have f := (((pays_ht (-2) (by norm_num)).sub (fun i => Squarefree i.val)).prod
    (pays_ht (-4) (by norm_num))).const_add (C+2*v)
  exact (f.summable (g := fun i : Core × ℕ+ =>
    chi q i.1.1 * wave (ht i.1.1 - v + 2*ht i.2)) (fun i =>
      ((tab_chi ..).mul (h _)).mono (by linarith))).hasSum

lemma yarn_sum (q : ℕ+) (v : ℝ) :
    HasSum (fun n : Core => chi q n.1 * dye (ht n.1 - v)) (yarn q v) :=
  (yarn_double q v).prod_fiberwise (fun _ => (dye_sum _).mul_left _)

lemma spin_double (q : ℕ+) (v : ℝ) :
    HasSum (fun i : Core × Hard q => chi q i.1.1 * wave (ht i.1.1 - v + 2*ht i.2.1)) (spin q v) := by
  refine listFrom (spin_sum q v) (fun i => i.2.1^2 * i.1.1) ?_ ?_ ?_
  · intro i j h
    obtain ⟨e,f⟩ := core_unique h
    exact Prod.ext f (Subtype.ext e)
  · rintro n h
    obtain ⟨k,d,rfl⟩ := core_exists n
    have cp := chi_ne.mp (left_ne_zero_of_mul h)
    exact ⟨(d,⟨k,cp_sq₁.mp (cp_mul₁.mp cp).1⟩), rfl⟩
  · intro i
    rw [sq, PNat.mul_coe, PNat.mul_coe, Nat.cast_mul, Nat.cast_mul, chi_mul, chi_mul,
      chi_sq_one i.2.2, one_mul, ht_mul, ht_mul]
    ring_nf

private lemma triplet (hc : r.Coprime s) : Function.Bijective
    (fun i : (SoftPart r × SoftPart s) × (Core × Hard (r*s)) =>
      (i.2.1, i.1.1.1 * (i.1.2.1 * i.2.2.1))) := by
  constructor
  · let f (e : SoftPart s) (k : Hard (r*s)) : Hard r :=
      ⟨_, cp_mul₁.mpr ⟨e.2.cp hc, (cp_mul₂.mp k.2).1⟩⟩
    let g (k : Hard (r*s)) : Hard s := ⟨_, (cp_mul₂.mp k.2).2⟩
    rintro ⟨⟨d,e⟩, n, k⟩ ⟨⟨d',e'⟩, n', k'⟩ h
    obtain ⟨hn,hk⟩ := Prod.mk.inj h
    have eq : (d,f e k) = (d',f e' k') := (soft_split r).1 hk
    obtain ⟨hd,hf⟩ := Prod.mk.inj eq
    have eq' : (e,g k) = (e',g k') := (soft_split s).1 (congrArg Subtype.val hf)
    obtain ⟨he,hg⟩ := Prod.mk.inj eq'
    have : k = k' := by have := congrArg Subtype.val hg; exact Subtype.ext this
    exact Prod.ext (Prod.ext hd he) (Prod.ext hn this)
  rintro ⟨n,i⟩
  obtain ⟨⟨d,j⟩,rfl⟩ := (soft_split r).2 i
  obtain ⟨⟨e,k⟩,h⟩ := (soft_split s).2 j.1
  have cp : k.1.Coprime r := (cp_mul₁.mp (h.symm ▸ j.2)).2
  exact ⟨((d,e),n,⟨k.1,cp_mul₂.mpr ⟨cp,k.2⟩⟩), Prod.ext rfl (congrArg (d.1 * ·) h)⟩

lemma yarn_split (hc : r.Coprime s) (v : ℝ) :
    HasSum (fun i : SoftPart r × SoftPart s =>
      spin (r*s) (v - 2*ht i.1.1 - 2*ht i.2.1)) (yarn (r*s) v) := by
  refine (((Equiv.ofBijective _ (triplet hc)).hasSum_iff.mpr
    (yarn_double (r*s) v))).prod_fiberwise fun i => ?_
  refine (spin_double ..).congr_fun fun j => ?_
  change chi (r*s) j.1.1 * wave (ht j.1.1 - v + 2*ht (_ * (_ * _))) = _
  rw [ht_mul,ht_mul]
  ring_nf

def fold (r s : ℕ+) (v : ℝ) (D E : ℕ) :=
  ∑ d : Tops r D, ∑ e : Tops s E,
    spin (r*s) (v - 2*ht d.1.1 - 2*ht e.1.1)

lemma fold_sum (hc : r.Coprime s) (v : ℝ) :
    HasSum (fun i : ℕ × ℕ => fold r s v i.1 i.2) (yarn (r*s) v) := by
  refine collect (yarn_split hc v) (fun i => (bin i.1.1, bin i.2.1)) ?_
  rintro ⟨D,E⟩
  unfold fold
  rw [← Fintype.sum_prod_type']
  refine listVia (hasSum_fintype _) (fun i => ⟨(i.1.1,i.2.1), Prod.ext i.1.2 i.2.2⟩)
    ?_ ?_ (fun _ => rfl)
  · intro i j e
    obtain ⟨h,k⟩ := Prod.mk.inj (congrArg Subtype.val e)
    exact Prod.ext (Subtype.ext h) (Subtype.ext k)
  rintro ⟨⟨d,e⟩,h⟩ -
  obtain ⟨h,k⟩ := Prod.mk.inj h
  exact ⟨(⟨d,h⟩,⟨e,k⟩),rfl⟩

/-! ## Mobius -/

abbrev Dvs (r : ℕ+) := {d : ℕ+ // d ∣ r}

instance (r : ℕ+) : Fintype (Dvs r) := by
  have := finite_by (α := Dvs r) _ r (fun i => i.2) Subtype.val_injective
  exact Fintype.ofFinite _

lemma mob_dvs (r s : ℕ+) :
    (∑ d : Dvs r, if d.1 ∣ s then mob d.1 else 0) = if r.Coprime s then 1 else 0 := by
  refine (hasSum_fintype _).unique ?_
  refine listVia (mob_fork r s) (fun i => ⟨_,dv i.fst⟩) ?_ ?_ (fun i => _root_.ite_eq_left (dv i.snd))
  · intro i j e; exact Fork.ext (congrArg Subtype.val e)
  intro d hd
  obtain ⟨x,hx⟩ := d.2
  obtain ⟨y,hy⟩ : d.1 ∣ s := by_contra fun h => hd (_root_.ite_eq_right h)
  exact ⟨⟨_, x, y, hx.symm, hy.symm⟩, rfl⟩

def washed (r : ℕ+) (x : ℝ) :=
  ∑' k : Hard r, wave (x + 2*ht k.1)

lemma washed_sum (r : ℕ+) (x : ℝ) :
    HasSum (fun k : Hard r => wave (x + 2*ht k.1)) (washed r x) :=
  ((dye_sum x).summable.subtype _).hasSum

lemma washed_one (x : ℝ) : washed 1 x = (dye x : ℂ) :=
  (washed_sum ..).unique (listFrom (dye_sum x) _ Subtype.val_injective
    (fun a _ => ⟨⟨a,by simp⟩,rfl⟩) (fun _ => rfl))

lemma wash_next (hc : r.Coprime s) (x : ℝ) :
    washed (r*s) x = ∑ d : Dvs r, mob d.1 * washed s (x + 2*ht d.1) := by
  have h (d : Dvs r) : HasSum (fun k : Hard s =>
      (if d.1 ∣ k.1 then mob d.1 else 0) * wave (x + 2*ht k.1))
      (mob d.1 * washed s (x + 2*ht d.1)) := by
    refine listVia ((washed_sum ..).mul_left _)
      (fun i => ⟨d.1*i.1,cp_mul₁.mpr ⟨hc.coprime_dvd_left d.2,i.2⟩⟩) ?_ ?_ ?_
    · intro i j e
      have := congrArg Subtype.val e
      exact Subtype.ext (mul_left_cancel this)
    · intro k hk
      obtain ⟨u,hu⟩ : d.1 ∣ k.1 :=
        by_contra fun e => left_ne_zero_of_mul hk (_root_.ite_eq_right e)
      exact ⟨⟨u,k.2.coprime_dvd_left (dv' hu.symm)⟩,Subtype.ext hu.symm⟩
    · intro i
      rw [_root_.ite_eq_left (dvd_mul_right ..),ht_mul,mul_add,← add_assoc]
  have hs := hasSum_sum (s := univ) (fun d _ => h d)
  simp only [← sum_mul, mob_dvs] at hs
  refine (washed_sum ..).unique (listFrom hs
    (fun i => ⟨_,(cp_mul₂.mp i.2).2⟩) ?_ ?_ ?_)
  · intro i j e
    have := congrArg Subtype.val e
    exact Subtype.ext this
  · intro k hk
    have hc' : r.Coprime k.1 := by_contra fun e => left_ne_zero_of_mul hk (_root_.ite_eq_right e)
    exact ⟨⟨_,cp_mul₂.mpr ⟨hc'.symm,k.2⟩⟩,rfl⟩
  · intro i
    rw [_root_.ite_eq_left (cp_mul₂.mp i.2).1.symm, one_mul]

def soap (r : ℕ+) (z : ℂ) := ∑ d : Dvs r, mob d.1 * pw z (-4*ht d.1)

variable {a : ℝ}

private lemma line_next (hc : r.Coprime s) {f : ℂ → ℂ}
    (h : ∀ x, Line a (fun z => f z * pw z (-2*x)) (washed s x)) (x : ℝ) :
    Line a (fun z => soap r z * f z * pw z (-2*x)) (washed (r*s) x) := by
  rw [wash_next hc]
  refine (Line.sum (fun d _ => (h _).scale _)).congr (fun z _ => ?_)
  rw [soap,sum_mul,sum_mul]
  refine sum_congr rfl (fun d _ => ?_)
  rw [show -2*(x + 2*ht d.1) = -4*ht d.1 + -2*x by ring, pw_add]
  ring

lemma washed_line (ha : 0 < a) (hc : r.Coprime s) (x : ℝ) :
    Line a (fun z => soap r z * (soap s z * ink z) * pw z (-2*x)) (washed (r*s) x) := by
  refine line_next hc (fun y => ?_) x
  nth_rw 2 [← mul_one s]
  exact line_next (by simp) (fun t => washed_one t ▸ dye_line ha t) y

def slice (q : ℕ+) (v : ℝ) (X : ℕ) :=
  ∑ n : Cell X, chi q n.1.1 * washed q (ht n.1.1 - v)

lemma slice_sum (q : ℕ+) (v : ℝ) : HasSum (slice q v) (spin q v) := by
  have h : HasSum (fun n : Core => chi q n.1 * washed q (ht n.1 - v)) (spin q v) :=
    (spin_double ..).prod_fiberwise (fun _ => (washed_sum ..).mul_left _)
  exact collect h (fun n => bin n.1)
    (fun X => hasSum_fintype (fun n : Cell X => _))

def comb (X : ℕ) (z : ℂ) (r s : ℕ+) :=
  ∑ n : Cell X, chi r n.1.1 * pw z (-2*ht n.1.1) * chi s n.1.1

lemma slice_line (ha : 0 < a) (hc : r.Coprime s) (v : ℝ) (X : ℕ) :
    Line a (fun z => soap r z * (soap s z * ink z) * pw z (2*v) * comb X z r s)
      (slice (r*s) v X) := by
  unfold slice
  refine (Line.sum (fun _ _ => (washed_line ha hc _).scale _)).congr (fun z _ => ?_)
  rw [comb,mul_sum]
  refine sum_congr rfl (fun n _ => ?_)
  rw [mul_chi, show -2*(ht n.1.1 - v) = -2*ht n.1.1 + 2*v by ring, pw_add]
  ring

/-! ## Two faces of a box

V positive selects dual, nonpositive primal. `p` tracks prefactor,
`u` the scale; they are written per-variable and are to be added
across the two sides. -/

def p (V N R D : ℝ) := if 0 < V then N/2 - 2*D - R/2 else 0
def u (V N R D : ℝ) := if 0 < V then R - (N/2 - 2*D) else N/2 - 2*D
def flip (V : ℝ) : ℂ := if 0 < V then -1 else 1

lemma either_face (ho : Odd (r*s).val) (hs : Squarefree (r*s).val)
    (he : shade (r*s) = 1) (hq : r*s ≠ 1) (V N d e : ℝ) :
    spin (r*s) (N - 2*d - 2*e) =
      (flip V * (cexp (p V N (ht r) d) * cexp (p V N (ht s) e))) *
        spin (r*s) (u V N (ht r) d + u V N (ht s) e) := by
  unfold p u flip
  split
  · rw [spin_reflect ho hs he hq, ht_mul, ← Complex.exp_add,
      ← Complex.ofReal_add, neg_one_mul]
    ring_nf
  · simp; ring_nf

def box (r s : ℕ+) (V N : ℝ) (D E X : ℕ) :=
  ∑ d : Tops r D, ∑ e : Tops s E,
    (flip V * (cexp (p V N (ht r) (ht d.1.1)) * cexp (p V N (ht s) (ht e.1.1)))) *
      slice (r*s) (u V N (ht r) (ht d.1.1) + u V N (ht s) (ht e.1.1)) X

lemma box_sum (ho : Odd (r*s).val) (hs : Squarefree (r*s).val)
    (he : shade (r*s) = 1) (hq : r*s ≠ 1) (V N : ℝ) (D E : ℕ) :
    HasSum (box r s V N D E) (fold r s N D E) := by
  refine hasSum_sum (fun d _ => hasSum_sum (fun e _ => ?_))
  rw [either_face ho hs he hq V]
  exact (slice_sum ..).mul_left _

def arm (V N : ℝ) (D : ℕ) (z : ℂ) (r : ℕ+) :=
  ∑ d : Tops r D, cexp (p V N (ht r) (ht d.1.1)) *
    pw z (2*u V N (ht r) (ht d.1.1)) * soap r z

lemma box_line (ha : 0 < a) (hc : r.Coprime s) (V N : ℝ) (D E X : ℕ) :
    Line a (fun z => (flip V * ink z) *
      (arm V N D z r * arm V N E z s * comb X z r s)) (box r s V N D E X) := by
  unfold box
  refine (Line.sum (fun _ _ => Line.sum (fun _ _ => (slice_line ha hc _ _).scale _))).congr
    (fun z _ => ?_)
  rw [arm, arm, sum_mul, sum_mul, mul_sum]
  refine sum_congr rfl (fun d _ => ?_)
  rw [mul_sum, sum_mul, mul_sum]
  refine sum_congr rfl (fun e _ => ?_)
  rw [mul_add,pw_add]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Loom
