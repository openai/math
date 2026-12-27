module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Edge.Layer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Edge

open Press Gauss MeasureTheory Filter
open scoped Topology Classical

universe u v
variable {d : Type} [Fintype d]

variable {Op : Type v} [Ring Op] [Algebra ℚ Op]
variable {M : Arena Op} {D : Market Op d}

/-!
# Upgrades and balance

One can buy any finite number of additional marks, charging against
the gap on the original full tape. With total cost strictly below
gap, not all objective marks can be attained. By closedness and the
confined support of the initial rows, balance to obtain a final
vertical slope at which those rows have nonnegative order, but one
of them does not have positive order.
-/

variable {X : Space M D} {P : Page d} {x : X.A}

structure PaidStep (Y Z : Layer X) (z : ℝ) : Prop where
  le : Y ≤ Z
  good : ∀ ⦃O g⦄, D.Good Y.U O g → D.Good Z.U O (g-z)

/-- An easy-to-compose purchase specification. -/
def Buy (p : Layer X → Prop) (z : ℝ) : Prop :=
  ∀ Y : Layer X, ∃ Z, PaidStep Y Z z ∧ ∀ L, Z ≤ L → p L

variable {z z' : ℝ} {p p' : Layer X → Prop}

theorem Buy.mono (h : Buy p z) (hz : z ≤ z') : Buy p z' := by
  intro Y
  obtain ⟨Z,hZ,hp⟩ := h Y
  exact ⟨_,⟨hZ.le,fun _ _ hg => (hZ.good hg).mono (by linarith)⟩,hp⟩

theorem Buy.imp (h : Buy p z) (hp : ∀ Y, p Y → p' Y) : Buy p' z := by
  intro Y
  obtain ⟨Z,hZ,h⟩ := h Y
  exact ⟨_,hZ,fun _ hL => hp _ (h _ hL)⟩

theorem free (h : ∀ Y, p Y) : Buy p 0 :=
  fun _ => ⟨_,⟨le_rfl, fun _ _ hg => by simpa⟩, fun _ _ => h _⟩

theorem Buy.and (h : Buy p z) (h' : Buy p' z') : Buy (fun Y => p Y ∧ p' Y) (z+z') := by
  intro Y
  obtain ⟨Z,hZ,h⟩ := h Y
  obtain ⟨W,hW,h'⟩ := h' Z
  exact ⟨_, ⟨hZ.le.trans hW.le, fun _ _ hg => by rw [← sub_sub]; exact hW.good (hZ.good hg)⟩,
    fun _ hL => ⟨h _ (hW.le.trans hL),h' _ hL⟩⟩

theorem buy_sum {I : Type*} {s : Finset I} {g : I → Layer X → Prop} {r : I → ℝ}
    (h : ∀ i ∈ s, Buy (g i) (r i)) : Buy (fun Y => ∀ i ∈ s, g i Y) (∑ i ∈ s, r i) := by
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact free (by simp)
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi]
    exact ((h _ (Finset.mem_insert_self ..)).and
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).imp (by simp)

theorem pay {Y : Layer X} {R : Cell d} {a b c c' : ℝ}
    (ha : X.aug x = 0) (hr : X.In P x R)
    (h : Y.V c x a) (hc : Covers D.a R ⟨c,a⟩ ⟨c',b⟩ z) :
    ∃ Z, PaidStep Y Z z ∧ Z.V c' x b := by
  obtain ⟨f,rfl,hs⟩ := hr.merge ha
  rw [Space.aug_π] at ha
  have ho := Market.Closed.offer Y.based ha hc h.raw (hs.extend Y.extendsTape)
  obtain ⟨U,hU,hg,hc⟩ := D.close (insert (f,mark ⟨c',b⟩) Y.U)
  have hu : Y.U ⊆ U := (Set.subset_insert ..).trans hU
  exact ⟨⟨_,Y.extendsTape.trans hu,hc⟩,
    ⟨hu,fun _ _ hh => hg (hh.pay ho)⟩,
    Layer.v_π ha (hU (Set.mem_insert ..))⟩

theorem buy_v {R : Cell d} {a b c c' : ℝ} (ha : X.aug x = 0) (hr : X.In P x R)
    (h : X.start.V c x a) (hc : Covers D.a R ⟨c,a⟩ ⟨c',b⟩ z) :
    Buy (fun Y => Y.V c' x b) z := by
  intro Y
  obtain ⟨_,hs,h⟩ := pay ha hr (h.up Y.start_le) hc
  exact ⟨_,hs,fun _ => h.up⟩

/-- Positive order. -/
def Layer.High (Y : Layer X) (c : ℝ) (x : X.A) : Prop :=
  ∃ a > 0, Y.V c x a

variable {Y : Layer X}

theorem Layer.V.transfer {R : Cell d} {K a b c c' : ℝ} (h : Y.V c x a)
    (ha : X.aug x = 0) (hr : X.In P x R) (hk : ∀ z ∈ region D.a R, z.1 ≤ K)
    (hc : b + |c-c'| * K ≤ a) : Y.V c' x b := by
  refine h.compare hr (by simp [ha]) (fun z hz => ?_)
  have h0 := D.pos.trans hz.1
  have hv : (max c 0 - max c' 0) * z.1 ≤ |c-c'| * K := by
    gcongr
    · rcases le_total 0 c with hh|hh
      · simpa only [max_eq_left hh] using (sub_le_sub_left (le_max_left c' 0) c).trans
          (le_abs_self _)
      · rw [max_eq_right hh]
        linarith [le_max_right c' 0, abs_nonneg (c-c')]
    · exact hk z hz
  linarith only [hv,hc]

section

variable {I : Type*} [Fintype I] {v : I → X.A} {R : I → Cell d} {c₀ K : ℝ}
variable {P : I → Page d}

theorem balance
    (hv : ∀ i, X.aug (v i) = 0)
    (hr : ∀ i, X.In (P i) (v i) (R i))
    (hk : ∀ i z, z ∈ region D.a (R i) → z.1 ≤ K)
    (h2 : ∀ i, Y.V 2 (v i) 0)
    (h0 : ¬ ∀ i, Y.V c₀ (v i) 0) :
    ∃ c, c₀ < c ∧ c ≤ 2 ∧ (∀ i, Y.V c (v i) 0) ∧ (∃ i, ¬ Y.High c (v i)) := by
  let s := {c | ∀ i, Y.V c (v i) 0}
  have hl : ∀ c ∈ s, c₀ < c := fun c h =>
    lt_of_not_ge (fun hh => h0 fun i => (h i).slope hh)
  have hn : s.Nonempty := ⟨2,h2⟩
  have hb : BddBelow s := ⟨c₀,fun _ h => (hl _ h).le⟩
  let c := sInf s
  have ball (b a : ℝ) (h : b < a) : ∀ᶠ t in 𝓝 c, b + |t-c| * K ≤ a := by
    have h' : Continuous fun t => b + |t-c| * K := by fun_prop
    exact h'.continuousAt.eventually (ge_mem_nhds (by simpa))
  have hcs : c ∈ s := by
    intro i
    apply Layer.v_height
    intro a ha
    obtain ⟨t,ht,hts⟩ := mem_closure_iff_nhds.mp (csInf_mem_closure hn hb) _ (ball a 0 ha)
    exact (hts i).transfer (hv i) (hr i) (hk i) ht
  refine ⟨c,hl _ hcs,csInf_le hb h2,hcs,?_⟩
  by_contra! h
  have he : ∀ᶠ t in 𝓝 c, t ∈ s := by
    apply eventually_all.mpr
    intro i
    obtain ⟨a,ha,h⟩ := h i
    filter_upwards [ball 0 a ha] with t ht
    rw [abs_sub_comm] at ht
    exact h.transfer (hv i) (hr i) (hk i) ht
  obtain ⟨t,ht,ht'⟩ := ((he.filter_mono (nhdsWithin_le_nhds (s := Set.Iio c))).and
    eventually_mem_nhdsWithin).exists
  exact (csInf_le hb ht).not_gt ht'

end

namespace Space

def row (X : Space M D) (x : M.Row) : X.A := X.π (M.X x)

@[simp] theorem aug_row (x : M.Row) : X.aug (X.row x) = 0 := by simp [row]

end Space

/-! ## Aggregate lower bound API -/

variable {I : Type*} [Fintype I]

structure Seeded (Y : Layer X) (P : I → Page d) (v : I → M.Row)
    (R : I → Cell d) (spent : ℝ) : Prop where
  good : ∀ c ∈ Set.Icc 0 2, D.Good Y.U (Market.obj v c .univ)
    ((2-c) * ∑ i, Market.rmass (region D.a (R i)) - spent)
  loc (i) : X.In (P i) (X.row (v i)) (R i)
  two (i) : Y.V 2 (X.row (v i)) 0

open Cardinal

lemma launch (D : Market Op d) (hr : Room M d)
    (P : I → Page d) (R : I → Cell d) {K : ℝ}
    (hk : ∀ i x, x ∈ region D.a (R i) → x.1 ≤ K) :
    ∃ (X : Space M D) (v : I → M.Row), Seeded X.start P v R 0 := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat I
  let v := Infinite.natEmbedding M.Row ∘ f
  have hi : Function.Injective v := (Infinite.natEmbedding _).injective.comp hf
  obtain ⟨T,h1,h2,hT⟩ := (Market.launch_stage P v R K D hi hk Finset.univ).saturate
    (mk_compl_finset_of_infinite _) hr
  obtain ⟨X,h3,h4⟩ := hT.space
  have ht i k (hh : k ∈ pack (R i) (-2*K) ⟨2,0⟩) :
      (M.X (v i), Item.tag (P i) k) ∈ X.T :=
    h3 (h1 (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,in_put hh⟩))
  refine ⟨X,v,?_,fun i _ h => Space.conf_π (M.aug_X _) (ht i _ (facet_pack h)),
    fun i => Layer.v_π (M.aug_X _) (ht i _ mark_pack)⟩
  intro c hc
  rw [sub_zero]
  exact h4 (h2 ⟨_,hc,rfl,rfl⟩)

namespace Seeded

variable {P : I → Page d} {v : I → M.Row} {R : I → Cell d} {c₀ K spent : ℝ}

theorem next {Z : Layer X} (h : Seeded Y P v R spent) (hs : PaidStep Y Z z) :
    Seeded Z P v R (spent+z) :=
  ⟨fun c hc => by rw [← sub_sub]; exact hs.good (h.good _ hc),
    h.loc,fun i => (h.two i).up hs.le⟩

theorem bound (h : Seeded Y P v R spent) (hc : c₀ ∈ Set.Icc 0 2)
    (hv : ∀ i, Y.V c₀ (X.row (v i)) 0) :
    (2-c₀) * ∑ i, Market.rmass (region D.a (R i)) ≤ spent := by
  refine sub_nonpos.mp ((h.good _ hc).over (fun t ht => ?_))
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
  exact (hv i).raw

theorem promote {N : Arena Op} {L : Lift M N} {Z : Space N D}
    (h : Seeded Y P v R spent) (p : Promotion Y L Z) :
    Seeded Z.start P (L.y ∘ v) R spent := by
  constructor
  · intro c hc
    simpa only [Space.start,Market.obj,Finset.image_image,Function.comp_def,Lift.taps,Lift.push_X]
      using p.good (h.good c hc)
  · intro i C hc; simpa [Space.row] using p.conf (h.loc i C hc)
  · intro i; simpa [Space.row] using p.v (h.two i)

theorem balance (h : Seeded X.start P v R 0) (hc : c₀ ∈ Set.Icc 0 2)
    (hk : ∀ i z, z ∈ region D.a (R i) → z.1 ≤ K)
    (hp : Buy p z)
    (hz : z < (2-c₀) * ∑ i, Market.rmass (region D.a (R i))) :
    ∃ (Y : Layer X) (c : ℝ), p Y ∧ c₀ < c ∧ c ≤ 2 ∧
      (∀ i, Y.V c (X.row (v i)) 0) ∧
      (∃ i, ¬ Y.High c (X.row (v i))) := by
  obtain ⟨Y,hs,hp⟩ := hp X.start
  have h' := h.next hs
  rw [zero_add] at h'
  obtain ⟨c,hc⟩ := Edge.balance (fun i => Space.aug_row (v i)) h'.loc hk h'.two
    (c₀ := c₀) (fun hv => hz.not_ge (h'.bound hc hv))
  exact ⟨Y,c,hp _ le_rfl,hc⟩

end Seeded

/-! ## Residue arithmetic and the gap lemma

Residue here refers to nonnegative-order elements modulo positive-order.
We phrase this directly, without a second quotient.
-/
section
namespace Layer

variable {c : ℝ} {y : X.A}

theorem V.mul_zero (h : Y.V c x 0) (h' : Y.V c y 0) : Y.V c (x*y) 0 := by
  simpa using h.mul h'

theorem V.pow_zero (h : Y.V c x 0) (n : ℕ) : Y.V c (x^n) 0 := by
  simpa using h.pow n

theorem High.ge (h : Y.High c x) : Y.V c x 0 :=
  let ⟨_,ha,h⟩ := h; h.mono ha.le

theorem high_zero : Y.High c 0 := ⟨_,zero_lt_one,v_zero⟩

theorem High.neg (h : Y.High c x) : Y.High c (-x) :=
  let ⟨_,ha,h⟩ := h; ⟨_,ha,h.neg⟩

theorem High.add (h : Y.High c x) (h' : Y.High c y) : Y.High c (x+y) :=
  let ⟨_,ha,h⟩ := h; let ⟨_,hb,h'⟩ := h'
  ⟨_,lt_min ha hb,(h.mono (min_le_left ..)).add (h'.mono (min_le_right ..))⟩

theorem High.sub (h : Y.High c x) (h' : Y.High c y) : Y.High c (x-y) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem High.mul (h : Y.High c x) (h' : Y.V c y 0) : Y.High c (x*y) :=
  let ⟨_,ha,h⟩ := h; ⟨_,ha,by simpa using h.mul h'⟩

theorem High.proj (h : Y.High c x) (P : Page d) (C : Cut d) :
    Y.High c (X.proj P C x) :=
  let ⟨_,ha,h⟩ := h; ⟨_,ha,h.proj P C⟩

theorem high_sum {I : Type*} {s : Finset I} {f : I → X.A}
    (h : ∀ i ∈ s, Y.High c (f i)) : Y.High c (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => High.add) high_zero h

theorem high_root {n : ℕ} (hn : 0 < n) (h : Y.High c (x^n)) :
    Y.High c x := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a/n,by positivity,v_root hn (by rw [mul_div_cancel₀ _ (by positivity)]; exact h)⟩

theorem high_factor {n : ℕ} (hn : 0 < n) (hx : Y.V c x 0)
    (h : Y.High c (x*y^n)) : Y.High c (x*y) := by
  cases n with
  | zero => omega
  | succ n =>
    apply high_root hn
    rw [mul_pow,pow_succ x,mul_assoc,mul_comm (x^n)]
    exact h.mul (hx.pow_zero n)

/-- Nonnegative order with bounded residue along u. -/
def Bounded (Y : Layer X) (c : ℝ) (P : Page d) (u : Dir d) (x : X.A) : Prop :=
  Y.V c x 0 ∧ ∃ y a b, Y.High c (x-y) ∧ X.Conf P y ⟨u,a⟩ ∧ X.Conf P y ⟨-u,b⟩

variable {u : Dir d} {a b : ℝ}

theorem bounded (hx : Y.V c x 0) (h1 : X.Conf P x ⟨u,a⟩) (h2 : X.Conf P x ⟨-u,b⟩) :
    Y.Bounded c P u x :=
  ⟨hx,x,_,_,by rw [sub_self]; exact high_zero,h1,h2⟩

theorem bounded_zero : Y.Bounded c P u 0 :=
  bounded (a := 0) (b := 0) v_zero Space.conf_zero Space.conf_zero

theorem bounded_one : Y.Bounded c P u 1 :=
  bounded v_one (Space.conf_one le_rfl) (Space.conf_one le_rfl)

theorem Bounded.flip (hx : Y.Bounded c P u x) : Y.Bounded c P (-u) x :=
  let ⟨h,_,a,_,he,h1,h2⟩ := hx
  ⟨h,_,_,a,he,h2,by simpa⟩

theorem Bounded.add (hx : Y.Bounded c P u x) (hy : Y.Bounded c P u y) :
    Y.Bounded c P u (x+y) :=
  let ⟨h,x',_,_,he,h1,h2⟩ := hx
  let ⟨h',y',_,_,he',h1',h2'⟩ := hy
  ⟨h.add h',x'+y',_,_,by rw [add_sub_add_comm]; exact he.add he',
    (h1.mono (le_max_left ..)).add (h1'.mono (le_max_right ..)),
    (h2.mono (le_max_left ..)).add (h2'.mono (le_max_right ..))⟩

theorem Bounded.mul (hx : Y.Bounded c P u x) (hy : Y.Bounded c P u y) :
    Y.Bounded c P u (x*y) := by
  obtain ⟨h,x',_,_,he,h1,h2⟩ := hx
  obtain ⟨h',y',_,_,he',h1',h2'⟩ := hy
  refine ⟨h.mul_zero h',_,_,_,?_,h1.mul h1',h2.mul h2'⟩
  rw [show x*y - x'*y' = (x-x')*y + (y-y')*x' by ring]
  exact (he.mul h').add (he'.mul (by simpa using h.sub he.ge))

theorem Bounded.pow (hx : Y.Bounded c P u x) (n : ℕ) : Y.Bounded c P u (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact bounded_one
  | succ n ih => rw [pow_succ]; exact ih.mul hx

variable {I : Type*} {s : Finset I} {f : I → X.A}

theorem bounded_sum (h : ∀ i ∈ s, Y.Bounded c P u (f i)) :
    Y.Bounded c P u (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => Bounded.add) bounded_zero h

theorem bounded_prod (h : ∀ i ∈ s, Y.Bounded c P u (f i)) :
    Y.Bounded c P u (∏ i ∈ s, f i) :=
  Finset.prod_induction _ _ (fun _ _ => Bounded.mul) bounded_one h

variable {t : X.A}

private theorem diff_pow (hx : Y.V c x 0) (hy : Y.V c y 0)
    (h : Y.High c (t*(x-y))) (n : ℕ) : Y.High c (t*(x^n-y^n)) := by
  induction n with
  | zero => simpa using (high_zero (Y := Y) (c := c))
  | succ n ih =>
    rw [show t * (x^(n+1) - y^(n+1)) =
      (t*(x-y))*x^n + (t*(x^n-y^n))*y by ring]
    exact (h.mul (hx.pow_zero n)).add (ih.mul hy)

/-- Gap lemma. Annihilation in residue by a bounded element
distributes across a frequency gap. -/
theorem Bounded.gap (ht : Y.Bounded c P u t)
    (hx : Y.V c x 0) (hy : Y.V c y 0) (hl : X.Conf P x ⟨u,a⟩)
    (hr : X.Conf P y ⟨-u,-b⟩) (hab : a < b)
    (h : Y.High c (t*(x+y))) : Y.High c (t*x) ∧ Y.High c (t*y) := by
  obtain ⟨ht,t',r,s,he,h1,h2⟩ := ht
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 ((r+s)/(b-a)))
  have hn' : 0 < n := by exact_mod_cast lt_of_le_of_lt (le_max_left ..) hn
  have hd : Y.High c (t'*(x - -y)) := by
    rw [sub_neg_eq_add]
    simpa [sub_mul] using h.sub (he.mul (hx.add hy))
  have h' := diff_pow hx hy.neg hd n
  rw [mul_sub] at h'
  replace h' := h'.proj P ⟨u,r+n*a⟩
  have hc' : X.Conf P (t'*(-y)^n) ⟨-u,- -(s+n*(-b))⟩ := by
    rw [neg_neg]
    exact h2.mul (hr.neg.pow n)
  have hlt := (div_lt_iff₀ (sub_pos.mpr hab)).mp (lt_of_le_of_lt (le_max_right ..) hn)
  rw [map_sub,(h1.mul (hl.pow n)).fix,hc'.kill_lt (by linarith only [hlt]),sub_zero] at h'
  have htx : Y.High c (t*(x^n)) := by
    simpa [sub_mul] using (he.mul (hx.pow_zero n)).add h'
  have htx := high_factor hn' ht htx
  exact ⟨htx,by simpa [mul_add] using h.sub htx⟩

end Layer

end

end Edge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
