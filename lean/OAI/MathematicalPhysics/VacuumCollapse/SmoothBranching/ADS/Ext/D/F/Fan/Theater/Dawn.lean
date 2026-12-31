module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Theater
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Seeds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Reader
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# First layout choices for final splitting (ADS demit)

Clock and frequency budget; two different subpower margins for
placement of rays. Select the list of pairs of configurations: one
pair per short-debt target; assign the slots. Then work out
the splitting geometry. This does not yet involve the phases;
the placement of transactions, separation, and relationships
between packets at meetings are in terms of the *flat* models
of beams within Penrose charts.

* `Dawn`: initial choices.
* `Aim`: transverse slopes as well. The new beams are launched
  in near-tangent directions at the central meeting. We can
  translate entire configurations to get an angular hole for
  auxiliary work in emission.
* `Aim.ruling`, `Aim.separation`: geometric conclusions. Includes
  the all-but-one-implies-all rule, important in clipping spectra
  after nonlinear operations.
* `Offers` and `Next` allow successful partial layouts; we proceed
  replacing fields of `Theater`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Theater

set_option autoImplicit false

noncomputable section

open ZoomCalc Ultra E.Place T.Glide
open scoped Matrix

open scoped ZoomCalc.KGrow ZoomCalc.ZMove ZoomCalc.ZMove.Side

variable [Zoom] [Request] [Design] [Forecast]

@[expose] public section

/-- Parameters for proofs. -/
structure Gear where
  m : K
  shape : Shape

/-- Building the layout by stages, filling fields as we go. -/
def Offers (P : Theater → Gear → Prop) : Prop :=
  ∀ (p : Chance) (C : Cast) (lam : K),
    p.Valid → C.Clear p.y p.b p.mz lam (geo p.y) →
    ∃ S choir g, P ⟨p,C,lam,S,choir⟩ g

def Next (P Q : Theater → Gear → Prop) : Prop :=
  ∀ (t : Theater) (g), P t g → ∃ S choir, Q { t with S, choir } g

theorem Offers.step {P Q} (p : Offers P) (n : Next P Q) : Offers Q := by
  intro c C lam v s
  obtain ⟨S,k,g,h⟩ := p c C lam v s
  obtain ⟨S',k',q⟩ := n _ _ h
  exact ⟨S',k',g,q⟩

/-- Geometry budget (less permissive than price zero). -/
abbrev Gear.room (g : Gear) := kpoly g.m⁻¹

structure Dawn (t : Theater) (g : Gear) : Prop where
  valid : t.chance.Valid
  cast : t.C.Clear t.y t.b t.mz t.lam t.w
  clock : t.S.Clock t.y t.b
  seed : g.shape.Good (2*tests t.y)
  wt (i) : t.S.weight i = K.real (g.shape.wt i)

  pos : 0 < g.m
  small : g.m ≤ 1/2
  exact : ExactPrice 0 g.m
  angles : t.C.Separated t.y t.b g.m
  ratios : g.m * t.unit^2 ≤ t.L ∧ g.m * t.L ≤ t.unit^2
  bound (r) : |t.C.vx r| ≤ g.m⁻¹ ∧ |t.C.bias r| ≤ g.m⁻¹
  posε : 0 < t.S.ε
  exactε : ExactPrice 0 t.S.ε
  tiny : t.S.ε ≺ₖ[g.room] 1

  count : Price (-100*t.db) (tabCard t.S.Pair)
  target : Lifts t.S.target
  positive (a) : 0 < t.C.ax (t.S.target a)
  inj : Function.Injective t.S.target
  len (a) : t.C.len (t.S.target a) ≤ 2 * shoot t.y
  ample (a) : t.C.len a ≤ shoot t.y → 0 < t.C.ax a → ∃ k, t.S.target k = a

  slot : Lifts t.S.slot
  slot_unique {a b v} : t.S.onRay a = t.S.onRay b → IntK v →
    |t.S.slot a - t.S.slot b + v| ≤ 4*t.ticket → a=b ∧ v=0

end

section
omit [Request] [Design] [Forecast]
variable {A R : Type} [Reps A R] [DiscreteZ A]

public theorem threshold {f : A → K} (h : Lifts f) :
    ∃ p : A → Prop, Lifts p ∧
      (∀ a, p a → 0 ≤ f a) ∧ (∀ a, 0 < f a → p a) := by
  obtain ⟨g,h⟩ := h
  have r a := h.reads_univ (Reads.rep a)
  refine ⟨fun a => Ev (0 ≤ g (rep a)), ⟨fun x => 0 ≤ g x,fun a _ x hx =>
    Reads.congr (reads_prop_iff.mpr Iff.rfl)
      (((Reads.rep a).ev_eq hx).mono fun e => by rw [e])⟩,
    fun a ha => Reads.zero.le (r a) ha, ?_⟩
  intro a ha
  by_contra hn
  exact ha.not_ge ((r a).le Reads.zero ((ev_not.mpr hn).mono fun e => le_of_not_ge e))
public theorem int_ge {x : K} (hx : IntK x) (h : 0 < x) : 1 ≤ x :=
  (zero_add (1:K)).symm.trans_le (IntK.zero.add_one_le hx h)

public theorem lifts_sign {f : A → K} (h : Lifts f) (z : ∀ a, IntK (f a)) :
    Lifts (fun a => 0 < f a) := by
  obtain ⟨p,l,s,b⟩ := threshold (h.sub (.const (1/2)))
  refine l.congr fun a _ => propext ⟨fun ha => ?_,fun ha => b a ?_⟩
  · exact (half_pos zero_lt_one).trans_le (sub_nonneg.mp (s _ ha))
  · exact sub_pos.mpr ((half_lt_self zero_lt_one).trans_le (int_ge (z a) ha))

public theorem int_low {x : K} (hx : IntK x) (ne : x ≠ 0) : Low 0 x := by
  rcases ne.lt_or_gt with h|h
  · zprice +sign [int_ge hx.neg (neg_pos.mpr h)]
  · zprice +sign [int_ge hx h]
end

open scoped ZoomCalc.Tablet

section Pick
variable {p : Chance} {C : Cast} {lam : K}
variable (v : p.Valid) (c : C.Clear p.y p.b p.mz lam (geo p.y))

include v c in
private theorem pick_target :
    ∃ (P : Tablet) (f : P → C.Label),
      Price (-100*p.db) (tabCard P) ∧ Lifts f ∧ (∀ a, 0 < C.ax (f a)) ∧
      Function.Injective f ∧ (∀ a, C.len (f a) ≤ 2*shoot p.y) ∧
      (∀ a, C.len a ≤ shoot p.y → 0 < C.ax a → ∃ b, f b = a) := by
  obtain ⟨q,l,s,b⟩ := threshold ((LiftsOn.const (2*(shoot p.y : K))).sub c.published.len)
  have z a : IntK (C.ax a) := by
    rw [← div_mul_cancel₀ (C.ax a) v.mz_pos.ne']
    exact (c.ax a).mul v.mz_int
  let R := fun a => q a ∧ 0 < C.ax a
  have lr : Lifts R := l.and (lifts_sign c.published.ax z)
  let P := C.Label.filter R lr
  have i : Lifts (fun a : P => a.val) := LiftsOn.id.val
  refine ⟨P, _, c.count_label.of_abs_le ?_, i, fun a => a.2.2,
    Subtype.val_injective,fun a => sub_nonneg.mp (s _ a.2.1),?_⟩
  · rw [abs_of_nonneg tabCard_nonneg, abs_of_nonneg tabCard_nonneg]
    exact tabCard_le_of_inj i Subtype.val_injective
  intro a ha hz
  have n : (0:K) < shoot p.y := Nat.cast_pos.mpr (p.m.pos (by decide +kernel))
  exact ⟨⟨a,b _ (by linarith only [n,ha]),hz⟩,rfl⟩

section
omit [Request] [Design] [Forecast]
private def pack (d : ℝ) (j : K) (i : K) :=
  mon (0.00012*d) * j + mon (0.00001*d) * i

private theorem inject {d : ℝ} (h : 0 < d) {x y u : K} {i k : ℕ}
    (tx : Price (-0.0001*d) x) (ty : Price (-0.0001*d) y)
    (z : IntK (x-y)) (iu : IntK u)
    (he : Price (0.00015*d) (pack d x i - pack d y k + u)) :
    x=y ∧ i=k ∧ u=0 := by
  have s : Price (0.00015*d) (pack d (x-y) (i-k) + u) := by
    unfold pack at *
    rw [mul_sub,mul_sub,sub_add_sub_comm]
    exact he
  unfold pack at s
  have p : Price (-0.0001*d) (x-y) := tx.sub ty
  have e : u=0 := by
    by_contra n
    zprice [h,p,s,int_low iu n]
  subst u
  rw [add_zero] at s
  have n : i=k := by
    by_contra ne
    zprice [h,p,s,int_low ((IntK.natCast i).sub (IntK.natCast k))
      (sub_ne_zero.mpr (Nat.cast_injective.ne ne))]
  subst k
  refine ⟨?_,rfl,rfl⟩
  rw [sub_self,mul_zero,add_zero] at s
  by_contra ne
  zprice [h,s,int_low z (sub_ne_zero.mpr ne)]
end

include c in
private theorem pick_slot {P : Tablet} {f : P → C.Label} (l : Lifts f)
    (hf : Function.Injective f) :
    ∃ g : P × Fin 2 → K, Lifts g ∧
    ∀ {a b u}, C.ray (f a.1) = C.ray (f b.1) → IntK u →
      |g a - g b + u| ≤ 4 * mon (0.00015*p.db) → a=b ∧ u=0 := by
  refine ⟨fun a => pack p.db (C.code (f a.1)) a.2.val, ?_,?_⟩
  · unfold pack
    zmove [c.published.code, l, lifts_standard (fun i : Fin 2 => (i.val : K))] <;> zside
  · intro a b u hab iu hb
    obtain ⟨e,n,t⟩ := inject (mul_pos p.y.f_pos (db_pos p.m))
      (c.code_price (f a.1)) (c.code_price (f b.1))
      ((c.code _).sub (c.code _)) iu
      ((show Price (0.00015*p.db) (4 * mon (0.00015*p.db)) by zprice []).of_abs_le
        (hb.trans (le_abs_self _)))
    exact ⟨Prod.ext (hf (c.code_inj hab e)) (Fin.ext n),t⟩
section
omit [Request] [Design] [Forecast]

public theorem lamp_unit {l : Lamp} {b w d} (h : l.Clear b w d) :
    ExactPrice d l.D := by
  convert h.price.pow 5 using 1
  ring
  rfl

private theorem tune {r : ℝ} {x : K} (nx : x ≠ 0) (h : High r x) :
    ∃ i, IntK i ∧ ExactPrice r (i*x) := by
  obtain ⟨i,z,j⟩ := IntK.exists_nearest (mon r / x)
  have p : Price 0 (mon r / x - i) :=
    Price.of_abs_le (by zprice []) (j.trans (le_abs_self _))
  have e : mon r - i*x = (mon r / x - i)*x := by
    rw [sub_mul, div_mul_cancel₀ _ nx]
  exact ⟨i,z,by zprice [h,p,e]⟩
end

include c v in
private theorem pick_clock :
    ∃ beats turn, IntK beats ∧ IntK (2*K.pi*p.b.a*turn) ∧
      ExactPrice (-hiss p.y) (beats*C.lamp.L) ∧
      ExactPrice (tilt p.y - hiss p.y) (turn*C.lamp.D) := by
  obtain ⟨b,z,hb⟩ := tune (r := -hiss p.y) c.lamp_freq.ne_zero
    (c.lamp_freq.price.high (by eprice [p.y.f_pos]))
  have a := v.regular.a
  have d := lamp_unit c.lamp
  have n : 2*K.pi*p.b.a ≠ 0 := by zprice [a.pos]
  have r : tilt p.y < hiss p.y := by eprice [p.y.f_pos]
  obtain ⟨j,i,g⟩ := tune (r := tilt p.y - hiss p.y)
    (div_ne_zero d.ne_zero n) (by zprice [r,d,a.inv,c.lamp.small,c.lamp.nonneg])
  refine ⟨b, j/(2*K.pi*p.b.a), z, ?_, hb, ?_⟩
  · rwa [mul_div_cancel₀ _ n]
  rwa [div_mul_eq_mul_div,mul_div_assoc]
section
omit [Request] [Design] [Forecast]
open Filter

private theorem interpolate (a b : ℕ → K) (h : ∀ n m, a n ≤ b m) (p : 0 ≤ a 0) :
    ∃ x, ∀ n, a n ≤ x ∧ x ≤ b n := by
  have s (n : ℕ) :
      Ev (∃ x : ℝ, ∀ k ≤ n, (reprK (a k) : ℝ) ≤ x ∧ x ≤ reprK (b k)) := by
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.range (n+1)) a (by simp)
    refine ev_exists.mpr ⟨reprK (a i), ?_⟩
    refine (eventually_all_finite (Set.finite_Iic n) (p := fun k (j : UIdx) =>
      letI := j
      (reprK (a k) : ℝ) ≤ reprK (a i) ∧ (reprK (a i) : ℝ) ≤ reprK (b k))).mpr ?_
    exact fun k hk => (reprK_le.mpr (hi k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))).and
      (reprK_le.mpr (h _ _))
  obtain ⟨x,u⟩ := sat (fun k x => (reprK (a k) : ℝ) ≤ x ∧ x ≤ reprK (b k)) s
  have g : Moderate x := by
    apply (reads_reprK (b 0)).moderate.of_bound
    refine .of_le ?_ (u 0).right
    filter_upwards [reprK_zero,reprK_le.mpr p,(u 0).left] with i z hi u
    exact z ▸ hi.trans u
  exact ⟨_,fun n => ⟨(reads_reprK _).le g.reads (u n).left,
    g.reads.le (reads_reprK _) (u n).right⟩⟩
private theorem reserve {m : K} (hm : ExactPrice 0 m)
    (p : 0 < m) (big : KHuge m⁻¹) :
    ∃ ε : K, 0 < ε ∧ ExactPrice 0 ε ∧ ε ≺ₖ[kpoly m⁻¹] 1 := by
  obtain ⟨x,h⟩ := interpolate (fun n => mon (1/(n+1:ℝ))) (fun n => m^n/2)
    (fun n k => by
      have g : ExactPrice 0 (m^k/2) := by zprice [hm.pow k]
      have hp : 0 < m^k/2 := by positivity
      have np : 0 < 1/(n+1:ℝ) := by positivity
      zprice +sign [g,hp,np]) (mon_pos _).le
  have pos := (mon_pos _).trans_le (h 0).1
  refine ⟨x,pos,⟨?_,?_⟩,big.strict_poly_iff.mpr ?_⟩
  · have : x ≤ 1/2 := by simpa using (h 0).2
    zprice +sign [this,pos]
  · rintro ⟨q,pq,g⟩
    obtain ⟨n,en⟩ := exists_nat_one_div_lt pq
    zprice +sign [g,en,(mon_pos (1/(n+1:ℝ))), (h n).1]
  · intro n
    rw [abs_of_pos pos, abs_one, inv_pow, inv_mul_lt_iff₀ (pow_pos p _), mul_one]
    exact (h n).2.trans_lt (half_lt_self (pow_pos p _))
public theorem tablet_bound {P : Tablet} {f : P → K} (l : Lifts f)
    (p : ∀ x, Price 0 (f x)) :
    ∃ M : K, Price 0 M ∧ ∀ x, f x ≤ M := by
  rcases isEmpty_or_nonempty P with h|⟨a⟩
  · exact ⟨1, by zprice [], by simp⟩
  obtain ⟨g,h⟩ := l
  have : Ev (∃ y ∈ tableZ P, ∀ x ∈ tableZ P, (g x : ℝ) ≤ g y) :=
    (Reads.rep a.some).mem_tableZ.mono fun u => Finset.exists_max_image _ _ ⟨_,u⟩
  obtain ⟨y,w⟩ := ev_exists.mp this
  obtain ⟨b,r⟩ := (tabulates P).sound w.left
  refine ⟨_,p b,fun x => (h.reads_univ (.rep x)).le (h.reads_univ r) ?_⟩
  filter_upwards [w.right,(Reads.rep x).mem_tableZ] with i hi hx
  exact hi _ hx

end

include c in
private theorem margins :
    ∃ m ε : K,
      0 < m ∧ m ≤ 1/2 ∧ ExactPrice 0 m ∧ C.Separated p.y p.b m ∧
      (m*C.lamp.D^2 ≤ p.d.Ldiam ∧ m*p.d.Ldiam ≤ C.lamp.D^2) ∧
      (∀ r, |C.vx r| ≤ m⁻¹ ∧ |C.bias r| ≤ m⁻¹) ∧
      0 < ε ∧ ExactPrice 0 ε ∧ ε ≺ₖ[kpoly m⁻¹] 1 := by
  obtain ⟨r,rp,er,s⟩ := c.separated
  obtain ⟨x,px,hx⟩ := tablet_bound c.published.vx.abs (fun i => by zprice [c.vx i])
  obtain ⟨y,py,hy⟩ := tablet_bound c.published.bias.abs (fun i => by zprice [c.bias i])
  have pu := lamp_unit c.lamp
  have el : ExactPrice (2*p.db) p.d.Ldiam := by
    change ExactPrice _ (1e-14*(mon p.db)^2)
    zprice []
  have dp : 0 < C.lamp.D := pow_pos c.lamp.pos _
  have lp : 0 < p.d.Ldiam := mul_pos (by norm_num) (pow_pos (mon_pos p.db) _)
  let q := p.d.Ldiam/C.lamp.D^2
  have pq : ExactPrice 0 q := by unfold q; zprice [pu,el]
  let a := max K.logSize 2
  let b := max x y
  let d := max q q⁻¹
  let h := max (max a b) (max d r⁻¹)
  have ha : a ≤ h := le_max_of_le_left (le_max_left ..)
  have hb : b ≤ h := le_max_of_le_left (le_max_right ..)
  have hd : d ≤ h := le_max_of_le_right (le_max_left ..)
  have hr : r⁻¹ ≤ h := le_max_of_le_right (le_max_right ..)
  have two : 2 ≤ h := (le_max_right ..).trans ha
  have hp : 0 < h := zero_lt_two.trans_le two
  have em : ExactPrice 0 h⁻¹ := by
    dsimp only [h,a,b,d]
    kgrow [px,py,pq,er]
  have mn := inv_pos.mpr hp
  have big : KHuge h := by kgrow [show K.logSize ≤ h from (le_max_left ..).trans ha]
  have rm : h⁻¹ ≤ r := by rwa [inv_le_comm₀ hp rp]
  obtain ⟨ε,t⟩ := reserve em mn (by rwa [inv_inv])
  refine ⟨_,ε,mn,by rw [← one_div]; exact one_div_le_one_div_of_le zero_lt_two two,em,
    ⟨fun i _ hi => (pow_le_pow_left₀ mn.le rm _).trans (s.discr i hi),?_⟩,⟨?_,?_⟩,?_,t⟩
  · intro i j u ne hu
    exact (s.disjoint ne hu).imp_left fun g k hk =>
      (mul_le_mul_of_nonneg_right rm dp.le).trans (g k hk)
  · rw [inv_mul_le_iff₀ hp, ← div_le_iff₀ lp, ← inv_div]
    exact (le_max_right ..).trans hd
  · rw [inv_mul_le_iff₀ hp, ← div_le_iff₀ (pow_pos dp _)]
    exact (le_max_left ..).trans hd
  · rw [inv_inv]
    exact fun i => ⟨(hx i).trans ((le_max_left ..).trans hb),
      (hy i).trans ((le_max_right ..).trans hb)⟩

end Pick

public theorem dawn [Gen.Planar] : Offers Dawn := by
  intro p C lam v c
  obtain ⟨P,f,count,l,pos,inj,len,ample⟩ := pick_target v c
  obtain ⟨slot,si,su⟩ := pick_slot c l inj
  obtain ⟨seed,hs⟩ := Shape.exists_good (2 * tests p.y)
  obtain ⟨beats,turn,b,i,fr,shift⟩ := pick_clock v c
  obtain ⟨m,ε,mp,small,ex,ang,rat,bound,ep,ee,tiny⟩ := margins c
  exact
    ⟨⟨beats,turn,ε,0,fun i => K.real (seed.wt i),
      P,f,slot,0,0,0,Tablet.empty,
      isEmptyElim,isEmptyElim,0,0,0,id⟩,
      ⟨Tablet.empty,isEmptyElim⟩, ⟨m,seed⟩,
      v,c,⟨b,i,fr,shift⟩,hs,fun _ => rfl,
      mp,small,ex,ang,rat,bound,ep,ee,tiny,
      count,l,pos,inj,len,ample,si,su⟩

/-! ## Room budget -/

public section

variable {t : Theater} {g : Gear} {x : K}

theorem L_pos (t : Theater) : 0 < t.L :=
  mul_pos (by norm_num) (pow_pos (mon_pos t.db) _)

namespace Dawn

variable (h : t.Dawn g)
include h

theorem D_pos : 0 < t.unit := h.cast.D_pos

theorem thin : g.room ≤ ZoomCalc.thin :=
  kpoly_le_thin (by zprice [h.exact])

theorem margin : g.m ≐ₖ[g.room] 1 := by kgrow [h.pos, h.small]

theorem diameter : t.L ≐ₖ[g.room] t.unit^2 := by
  kgrow [h.margin, h.pos, h.ratios, t.L_pos]

theorem depth_pos : 0 < t.S.depth :=
  mul_pos (pow_pos h.posε _) (pow_pos h.D_pos _)

theorem depth_tiny : t.S.depth ≺ₖ[g.room] t.L := by
  unfold Stage.depth
  kgrow [h.diameter, h.tiny, t.L_pos]

theorem depth_band : |t.S.depth| ≤ 3*t.L := by kgrow [h.depth_tiny, t.L_pos]

theorem vx (r) : t.C.vx r ≲ₖ[g.room] 1 := by kgrow [h.margin, (h.bound r).1]
theorem bias (r) : t.C.bias r ≲ₖ[g.room] 1 := by kgrow [h.margin, (h.bound r).2]

theorem unitα (r) : (t.pane r).α ≐ₖ[g.room] 1 := (h.cast.α_unit r).mono (Budget.base_le _)
theorem unitβ (r) : (t.pane r).β ≐ₖ[g.room] 1 := (h.cast.β_unit r).mono (Budget.base_le _)
theorem unitκ (r) : (t.pane r).κ ≐ₖ[g.room] 1 := (h.cast.κ_unit r).mono (Budget.base_le _)
theorem sign (r) : t.C.sign r ≐ₖ[g.room] 1 := (h.cast.sign_unit r).mono (Budget.base_le _)

theorem limit (hx : |x| ≤ 3*t.L) : x/t.unit^2 ≲ₖ[g.room] 1 := by kgrow [h.diameter, hx]

theorem toPrice (hx : x ≲ₖ[g.room] 1) : Price 0 x := by
  simpa [price_iff_kbound] using hx.mono h.thin

theorem toExact (hx : x ≐ₖ[g.room] 1) : ExactPrice 0 x := by
  simpa [exactPrice_iff_ksame] using hx.mono h.thin

theorem discr_pos (r) (hx : |x| ≤ 3*t.L) : 0 < t.C.discr r x :=
  (pow_pos h.pos 2).trans_le (h.angles.discr _ hx)

theorem discr (r) (hx : |x| ≤ 3*t.L) : t.C.discr r x ≐ₖ[g.room] 1 := by
  refine ⟨?_, by kgrow [h.margin, h.angles.discr r hx]⟩
  have a := (h.unitα r).1
  refine KBound.add ?_ (KBound.mul_left (KBound.mul_left (by kgrow []) (h.unitκ r).1)
    ((a.mul_left (h.bias r)).sub (h.limit hx)))
  simpa using (a.mul_left (h.vx r)).pow 2

theorem speed (r) (hx : |x| ≤ 3*t.L) : K.sqrt (t.C.discr r x) ≐ₖ[g.room] 1 := by
  kgrow [h.discr r hx, h.discr_pos r hx]

theorem branch (r) (hx : |x| ≤ 3*t.L) : t.C.branch r x ≲ₖ[g.room] 1 := by
  rw [Cast.branch, div_eq_mul_inv]
  exact (((h.unitα r).1.mul_left (h.vx r)).sub
    ((h.sign r).1.mul_left (h.speed r hx).1)).mul_left (by kgrow [h.unitκ r])

theorem meeting (r) : t.S.meeting r ≲ₖ[g.room] 1 := h.branch r h.depth_band

theorem core (r) : t.S.core r ≲ₖ[g.room] 1 :=
  (h.bias r).add ((h.vx r).mul_left (h.meeting r))

end Dawn

variable (t) in
/-- Slope of depth at meeting, unsigned velocity on old ray. -/
@[expose] def face (r) := K.sqrt (t.C.discr r t.S.depth)

variable (t) in
/-- X velocity exactly tangent at meeting. -/
@[expose] def tangent (r) := (2*(t.pane r).κ / (t.pane r).α) * t.S.meeting r

namespace Dawn

variable (h : t.Dawn g)
include h

theorem face (r) : t.face r ≐ₖ[g.room] 1 := h.speed r h.depth_band
theorem face_pos (r) : 0 < t.face r := K.sqrt_pos.mpr (h.discr_pos _ h.depth_band)

private theorem meeting_mul (r) :
    t.S.meeting r * (2*(t.pane r).κ) =
    (t.pane r).α * t.C.vx r - t.C.sign r * t.face r :=
  div_mul_cancel₀ _ (mul_ne_zero two_ne_zero (h.cast.κ_price r).ne_zero)

theorem steer (r) (p) :
    t.C.cross r p - t.face r =
    - t.C.sign r * 2*(t.pane r).κ * (p 3 - t.S.meeting r) := by
  unfold Cast.cross
  linear_combination -t.C.sign r * h.meeting_mul r + t.face r * h.cast.sign_sq r

theorem hit (r) :
    (t.pane r).α * t.S.core r - (t.pane r).κ * t.S.meeting r ^ 2 = t.S.ε ^ 2 := by
  let p := ![0,0,t.S.core r,t.S.meeting r]
  have o : t.C.offset r p = 0 := by
    simp [p,Cast.offset,Stage.core]
  have f : t.C.cross r p = t.face r := by
    rw [← sub_eq_zero, h.steer]
    simp [p]
  have d := h.cast.discr_less r t.S.depth p
  rw [o, mul_zero, add_zero, f, Theater.face, K.sq_sqrt (h.discr_pos r h.depth_band).le,
    sub_self, Stage.depth, mul_div_cancel_right₀ _ (pow_ne_zero _ h.D_pos.ne')] at d
  exact (sub_eq_zero.mp ((mul_eq_zero.mp d.symm).resolve_left
    (mul_ne_zero (by norm_num) (h.cast.κ_price r).ne_zero))).symm

theorem tangent_diff (r) :
    t.tangent r - t.C.vx r ≐ₖ[g.room] 1 := by
  have e : t.tangent r - t.C.vx r = -(t.C.sign r * t.face r) / (t.pane r).α := by
    have := (h.cast.α_price r).ne_zero
    unfold tangent
    field_simp
    linear_combination h.meeting_mul r
  rw [e]
  kgrow [h.unitα r, h.sign r, h.face r]

theorem tangent (r) : t.tangent r ≲ₖ[g.room] 1 := by
  simpa only [sub_add_cancel] using (h.tangent_diff r).1.add (h.vx r)

/-! ## Lifts -/

theorem lifts_frame : Lifts (fun r => (t.pane r).tc.frame) := by
  obtain ⟨_,_,_,l,_,a⟩ := h.cast.array
  exact (l.frame.comp h.cast.published.eye (fun _ _ => h.cast.eye _)).congr fun r _ =>
    congrArg E.Touch.Chart.frame (a.tc _ (h.cast.eye _)).symm

theorem lifts_ratio : Lifts (fun r => (t.pane r).tc.ratio) := by
  obtain ⟨_,_,_,_,l,a⟩ := h.cast.array
  exact (l.comp h.cast.published.eye (fun _ _ => h.cast.eye _)).congr fun r _ =>
    congrArg E.Touch.Chart.ratio (a.tc _ (h.cast.eye _)).symm

theorem lifts_β : Lifts (fun r => (t.pane r).β) := by
  obtain ⟨_,_,_,_,_,a⟩ := h.cast.array
  exact a.β.comp h.cast.published.eye fun _ _ => h.cast.eye _

theorem lifts_κ : Lifts (fun r => (t.pane r).κ) := by
  obtain ⟨_,_,_,_,_,a⟩ := h.cast.array
  exact a.κ.comp h.cast.published.eye fun _ _ => h.cast.eye _

theorem lifts_α : Lifts (fun r => (t.pane r).α) := by
  unfold Glass.α; zmove [h.lifts_frame]

theorem lifts_discr : Lifts (Function.uncurry t.C.discr) := by
  unfold Function.uncurry Cast.discr
  simp only [div_eq_mul_inv]
  zmove [h.cast.published.vx, h.cast.published.bias, h.lifts_α, h.lifts_κ]
  zside

theorem lifts_branch : Lifts (Function.uncurry t.C.branch) := by
  have d := h.lifts_discr
  unfold Function.uncurry at *
  unfold Cast.branch
  zmove [h.cast.published.vx, h.cast.published.sign, h.lifts_α, h.lifts_κ, d] <;> try zside
  exact fun _ _ => mul_ne_zero two_ne_zero (h.cast.κ_price _).ne_zero

theorem lifts_meeting : Lifts t.S.meeting := by
  have d := h.lifts_branch
  unfold Function.uncurry at d
  unfold Stage.meeting
  zmove [d]; zside

theorem lifts_core : Lifts t.S.core :=
  h.cast.published.bias.add (h.cast.published.vx.mul h.lifts_meeting)

theorem lifts_angle : Lifts (Function.uncurry t.C.angle) := by
  have d := h.lifts_branch
  unfold Function.uncurry at *
  unfold Cast.angle
  zmove [h.cast.published.eye, h.lifts_β, d]; zside

theorem lifts_tangent : Lifts t.tangent := by
  unfold Theater.tangent
  zmove [h.lifts_κ, h.lifts_α, h.lifts_meeting]
  exact fun _ _ => (h.cast.α_price _).ne_zero

theorem lifts_onRay : Lifts t.S.onRay := by
  unfold Stage.onRay Stage.pay
  zmove [h.cast.published.ray, h.target] <;> zside

end Dawn

/-! ## Hole for emission -/

omit [Request] [Design] [Forecast] in
theorem round_table {A R : Type} [Reps A R] [DiscreteZ A] {f : A → K} (l : Lifts f) :
    ∃ g : A → K, Lifts g ∧ ∀ a, IntK (g a) ∧ |f a - g a| ≤ 1/2 := by
  obtain ⟨p,h⟩ := l
  let i (a : A) : Hy ℤ := round (p (rep a))
  have r a := h.reads_univ (.rep a)
  have d a : Ev (|p (rep a) - i a| ≤ 1/2) := .of_forall (abs_sub_round _)
  have m a : Moderate (fun [UIdx] => (↑(i a) : ℝ)) := by
    refine (((r a).abs.add (.real (1/2))).moderate).of_bound ?_
    refine .of_abs_le ((d a).mono fun e => ?_)
    refine le_trans ?_ (le_abs_self _)
    simpa using (abs_sub _ _).trans (add_le_add (le_refl |p (rep a)|) e)
  refine ⟨_, ⟨fun x => ↑(round (p x)), fun a _ x hx =>
    (m a).reads.congr (((Reads.rep a).ev_eq hx).mono fun e => by unfold i; rw [e])⟩,
    fun a => ⟨⟨i a,(m a).reads⟩, ?_⟩⟩
  simpa only [map_div₀,map_one,map_ofNat] using ((r a).sub (m a).reads).abs.le (.real (1/2)) (d a)

section
variable (t : Theater)

/-- Distance past meeting in scaled coordinates. -/
@[expose] def past (r) (s : K) := (s - t.S.meeting r) / t.S.ε

@[expose] def along (r) (Y : K) := t.past r ((Y - t.C.eye r)/t.unit/(t.pane r).β)

/-- Scaled flat depth on an outgoing beam of scaled slope A. -/
@[expose] def height (r) (A x : K) := 1 + (t.pane r).α * A * x - (t.pane r).κ * x^2

@[expose] def guide := t.b.a * t.b.center 0

/-- Scaled slope above tangent. -/
@[expose] def rise (a : t.S.Tx) (i : Leg) :=
  (t.S.vx a i - t.tangent (t.S.onRay a)) / t.S.ε

/-- Velocities chosen; avoid outgoing beams near the reserved angle
`guide`, by testing the quadratic depth polynomials there.
The two columns are translates by 10. -/
structure Aim (g : Gear) : Prop extends t.Dawn g where
  shape (p : t.S.Pair) : ∃ s : ℝ, (s = 0 ∨ s = 40) ∧
    ∀ (j : Fin 2) i, t.rise (p, j) i = K.real (g.shape.u i + s + 10*j.val)
  hole (a i) {v} : Turn v →
    let r := t.S.onRay a
    Low 0 (t.height r (t.rise a i) (t.along r (t.guide + t.b.a*v)))
  lifts (i) : Lifts (fun a => t.S.vx a i)

end

namespace Dawn

variable (h : t.Dawn g)
include h

/-! Shape estimates -/

variable {r : t.C.Ray}

theorem α_pos (r) : 0 < (t.pane r).α := by kgrow [h.cast.α_bound r]

theorem κ_pos (r) : 0 < (t.pane r).κ := by kgrow [(h.cast.lit r).κ_bound]

variable {A : K}

omit [Request] [Design] [Forecast] h in
private theorem parab_bound {b k x : K} (hb : b ≲ₖ 1) (hk : k ≐ₖ 1) (p : 0 < k)
    (lo : -4 ≤ 1 + b*x - k*x^2) : x ≲ₖ 1 := by kgrow [hb,hk,p,lo]

theorem bounded (a : A ≲ₖ 1) (lo : -4 ≤ t.height r A x) : x ≲ₖ 1 :=
  parab_bound ((h.cast.α_unit _).1.mul_left a) (h.cast.κ_unit _) (h.κ_pos _) lo

theorem reaches (a : A ≲ₖ 1) (hit : High 0 (t.height r A x)) : x ≐ₖ 1 := by
  refine ⟨h.bounded (r := r) a (by kgrow [hit]), ?_⟩
  unfold height at hit
  kgrow [hit,a,h.cast.α_unit r,h.cast.κ_unit r]

theorem avoid (a : A ≲ₖ 1) (away : A-30 ≐ₖ 1)
    (sgn : 0 ≤ (A-30)*(t.height r 30 x * x)) : Low 0 (t.height r A x) := by
  intro bad
  have bx := h.reaches a bad
  have : ((A-30)*x)^2 * (t.pane r).α ≤ (A-30)*x * t.height r A x := by
    unfold height at *
    linear_combination sgn
  have e : (A-30)*x ≐ₖ 1 := by simpa using away.mul bx
  kgrow [this, e, bad, h.cast.α_unit r, h.α_pos r]

theorem along_price {Y : K} (px : Price 0 (t.along r Y)) :
    Price t.db (Y - t.C.eye r) := by
  unfold along past at px
  zprice [px,h.cast.D_price,h.cast.β_price r,h.toPrice (h.meeting r),h.exactε]

private theorem choose_deck :
    ∃ y : t.C.Ray → K, Lifts y ∧
      ∀ r v, Turn v → Price t.db (t.guide + t.b.a*v - t.C.eye r) → y r = t.guide + t.b.a*v := by
  let period := t.b.a * (2*K.pi)
  have pn : period ≠ 0 := by unfold period; zprice [h.valid.regular.a.pos]
  have l : Lifts (fun r => (t.C.eye r - t.guide)/period) := by
    simp only [div_eq_mul_inv]
    zmove [h.cast.published.eye]
  obtain ⟨n,ln,g⟩ := round_table l
  refine ⟨fun r => t.guide + period * n r, by zmove [ln], ?_⟩
  intro r v iv pv
  let z := v / (2*K.pi)
  have ze : period*z = t.b.a*v := by
    rw [show period = _ * _ from rfl, mul_assoc, mul_div_cancel₀]
    zprice []
  have : High 0 (z - (t.C.eye r - t.guide)/period) := by
    rw [← mul_div_cancel_left₀ z pn, ← sub_div, ze, sub_sub_eq_add_sub, add_comm]
    unfold period
    zprice [pv,h.valid.regular.a.inv,h.valid.regular.a.pos,h.cast.lamp.small,h.cast.lamp.nonneg]
  have iz : IntK z := iv
  have : z = n r := by
    refine sub_eq_zero.mp (int_eq_zero (iz.sub (g r).1) ?_)
    kgrow [this, (g r).2]
  dsimp only
  rw [← this, ze]

private def profile (g : Gear) (s j : Fin 2) (i : Leg) :=
  K.real (g.shape.u i + 40*s.val + 10*j.val)

private theorem choose_shift :
    ∃ s : t.C.Ray → Fin 2, Lifts s ∧
      ∀ r j i v, Turn v →
        Low 0 (t.height r (profile g (s r) j i) (t.along r (t.guide + t.b.a*v))) := by
  classical
  obtain ⟨y,ly,eq⟩ := h.choose_deck
  have lx : Lifts (fun r => t.along r (y r)) := by
    unfold along past
    zmove [ly, h.cast.published.eye,h.lifts_β,h.lifts_meeting]
    exact fun _ _ => (h.cast.β_price _).ne_zero
  have l : Lifts (fun r => t.height r 30 (t.along r (y r)) * t.along r (y r)) := by
    unfold height
    zmove [lx,h.lifts_α,h.lifts_κ]
  obtain ⟨p,lp,hp,cp⟩ := threshold l
  refine ⟨fun r => if p r then 1 else 0,
    (lifts_standard (fun b : Prop => if b then (1 : Fin 2) else 0)).comp lp
      (fun _ _ => trivial), ?_⟩
  intro r j i v iv
  let s : Fin 2 := if p r then 1 else 0
  let a := g.shape.u i + 40*s.val + 10*j.val
  change Low 0 (t.height r (K.real a) _)
  have ab : K.real a ≲ₖ 1 := by kgrow []
  intro hit
  have bx := h.reaches ab hit
  have e := eq r v iv (h.along_price (r := r)
    (by simpa only [price_iff_kbound, mon_zero] using bx.1.mono (Budget.base_le _)))
  rw [← e] at hit
  have lo : 0 ≤ (j.val:ℝ) := Nat.cast_nonneg _
  have hi : (j.val:ℝ) < 2 := by exact_mod_cast j.isLt
  by_cases pr : p r
  · have sv : (s.val:ℝ) = 1 := by simp [s,pr]
    have pa : (30 : ℝ) < a := by
      dsimp only [a]; rw [sv]; linarith only [lo, (h.seed.angle i).1]
    exact h.avoid ab (by kgrow [pa])
      (mul_nonneg (by kgrow [pa]) (hp _ pr)) hit
  · have sv : (s.val:ℝ) = 0 := by simp [s,pr]
    have pa : a < 30 := by
      dsimp only [a]; rw [sv]; linarith only [hi, (h.seed.angle i).2]
    exact h.avoid ab (by kgrow [pa])
      (mul_nonneg_of_nonpos_of_nonpos (by kgrow [pa]) (le_of_not_gt (mt (cp r) pr))) hit

end Dawn

theorem aim : Next Dawn Aim := by
  intro t g h
  obtain ⟨s,ls,hole⟩ := h.choose_shift
  let b := fun a : t.S.Tx => s (t.S.onRay a)
  let vx := fun a i => t.tangent (t.S.onRay a) + t.S.ε * Dawn.profile g (b a) a.2 i
  let t' := { t with S := { t.S with vx } }
  have d : t'.Dawn g := { h with clock := { h.clock with } }
  have e (a : t.S.Tx) i : t'.rise a i = Dawn.profile g (b a) a.2 i := by
    change (vx a i - t.tangent (t.S.onRay a))/t.S.ε = _
    unfold vx
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ h.posε.ne']
  refine ⟨t'.S, t.choir, show t'.Aim g from ⟨d, ?_, ?_, ?_⟩⟩
  · intro p
    refine ⟨40 * (b (p,0)).val, ?_, fun j i => e (p,j) i⟩
    generalize b (p,0) = k
    fin_cases k <;> simp
  · intro a i v hv
    dsimp only
    rw [e]
    exact hole _ _ _ v hv
  · intro i
    change Lifts (fun a => vx a i)
    unfold vx b
    zmove [h.lifts_onRay, h.lifts_tangent, ls,
      lifts_standard (fun x : Fin 2 × Fin 2 => Dawn.profile g x.1 x.2 i)] <;> zside

/-! ## Shapes of beams -/

namespace Aim

variable (h : t.Aim g)
include h

theorem range (a : t.S.Tx) (i) : t.rise a i ∈ Set.Icc (1:K) 100 := by
  obtain ⟨p,j⟩ := a
  obtain ⟨s,hs,e⟩ := h.shape p
  rw [e]
  obtain ⟨lo,hi⟩ := h.seed.angle i
  have k : (j.val:ℝ) < 2 := by exact_mod_cast j.isLt
  rcases hs with rfl|rfl <;> constructor <;> kgrow [k, lo, hi]

theorem rise (a i) : t.rise a i ≐ₖ 1 := by kgrow [(h.range a i).1, (h.range a i).2]

theorem distinct (a : t.S.Tx) {i j} (e : i ≠ j) :
    t.rise a i - t.rise a j ≐ₖ 1 := by
  obtain ⟨p,b⟩ := a
  obtain ⟨s,_,v⟩ := h.shape p
  rw [v,v,← map_sub,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  exact KSame.real (sub_ne_zero.mpr (h.seed.distinct.ne e))

theorem rise_mul (a i) :
    t.rise a i * t.S.ε = t.S.vx a i - t.tangent (t.S.onRay a) :=
  div_mul_cancel₀ _ h.posε.ne'

theorem vx_delta (a i) :
    t.S.vx a i - t.C.vx (t.S.onRay a) ≐ₖ[g.room] 1 := by
  rw [← sub_add_sub_cancel _ (t.tangent (t.S.onRay a)), ← h.rise_mul]
  kgrow [h.rise a i,h.tiny,h.tangent_diff (t.S.onRay a)]

theorem travel (a i) : t.S.vx a i ≲ₖ[g.room] 1 := by
  simpa only [sub_add_cancel] using (h.vx_delta a i).1.add (h.vx (t.S.onRay a))

theorem delta_price (a i) : ExactPrice 0 (t.S.vx a i - t.C.vx (t.S.onRay a)) :=
  h.toExact (h.vx_delta a i)

theorem vx_price (a i) : Price 0 (t.S.vx a i) := h.toPrice (h.travel a i)

theorem distinct_price (a) {i j} (e : i ≠ j) :
    ExactPrice 0 (t.S.vx a i - t.S.vx a j) := by
  rw [← sub_sub_sub_cancel_right _ _ (t.tangent (t.S.onRay a)), ← h.rise_mul, ← h.rise_mul,
    ← sub_mul]
  kgrow [h.distinct a e,h.exactε]

theorem chart : t.S.Chart t.y t.b := by
  refine ⟨⟨_,h.pos,h.small,h.exact,h.angles,h.ratios.1,h.ratios.2,h.bound,?_⟩,h.posε,h.exactε,?_,
    h.range,fun _ _ _ e => h.distinct_price _ e⟩
  · intro n
    have p : g.m ^ n ≐ₖ[g.room] 1 :=
      ⟨by simpa using h.margin.1.pow n, by simpa using h.margin.2.pow n⟩
    kgrow [h.tiny,p,pow_pos h.pos n]
  intro a b u z iu e
  refine (h.slot_unique z iu ?_).1
  unfold ticket
  kgrow [e,t.y.pos]

end Aim

/-! ## Reader bands -/

variable {r : t.C.Ray} {q p : K4} {ξ : K}

theorem Band.le (b : t.Band q) : |q 2| ≤ 3*t.L :=
  le_trans b (by kgrow [t.L_pos])

theorem Reader.full (l : t.Reader r ξ q 0) : t.Reader r ξ q 2 := by
  have pos : 0 ≤ K.sqrt t.S.ε * t.unit := by kgrow [l.2]
  exact ⟨l.1.trans (mul_le_mul_of_nonneg_right (by norm_num) (pulse_pos _).le),
    l.2.trans (by rw [mul_assoc,mul_assoc]; gcongr; norm_num)⟩

namespace Dawn

variable (h : t.Dawn g)
include h

theorem angle (r) (hx : |x| ≤ 3*t.L) :
    (t.C.angle r x - t.C.eye r)/t.unit ≲ₖ[g.room] 1 := by
  rw [Cast.angle, add_sub_cancel_left, mul_assoc, mul_div_cancel_left₀ _ h.D_pos.ne']
  exact (h.unitβ r).1.mul_left (h.branch _ hx)

theorem angle_price (r) (hx : |x| ≤ 3*t.L) :
    Price t.db (t.C.angle r x - t.C.eye r) := by
  simpa only [div_mul_cancel₀ _ h.D_pos.ne', zero_add] using
    (h.toPrice (h.angle r hx)).mul h.cast.D_price.1

theorem found_old (sz : |q 2| ≤ 3*t.L) (l : t.C.Lives t.y r ξ q) :
    t.Reader r ξ q 0 := by
  refine ⟨by kgrow [l.slot 0.9 (by norm_num), pulse_pos t.y], ?_⟩
  have a := h.cast.angle_old (h.cast.back l.window) (h.cast.right l.window).symm
    h.pos h.exact (h.angles.discr _ sz) l.cross l.offset
  kgrow [a,h.exactε,h.posε,h.cast.D_price,h.D_pos,t.y.pos]

theorem reader_y (sz : |q 2| ≤ 3*t.L) (l : t.Reader r ξ q 2) :
    (q 3 - t.C.eye r)/t.unit ≲ₖ[g.room] 1 := by
  rw [← sub_add_sub_cancel _ (t.C.angle r (q 2)),add_div]
  refine KBound.add ?_ (h.angle _ sz)
  kgrow [l.2, h.tiny]

theorem window (sz : |q 2| ≤ 3*t.L) (l : t.Reader r ξ q 2) : q ∈ t.window r := by
  constructor
  · zprice [h.toPrice (h.limit sz), h.cast.D_price]
  · zprice [h.toPrice (h.reader_y sz l), h.cast.D_price]

theorem toReader (sz : |q 2| ≤ 3*t.L) (l : t.Reader r ξ q 2) :
    t.C.Reader t.y g.m r ξ q := by
  refine ⟨h.window sz l,l.1.trans_eq (by norm_num),l.2.trans_lt ?_⟩
  kgrow [h.tiny,h.margin,h.pos,h.D_pos]

theorem unique {u v r'} (sz : |q 2| ≤ 3*t.L) (iu : IntK u) (tv : Turn v)
    (l : t.Reader r ξ q 2)
    (l' : t.Reader r' (ξ+u) (q+Pi.single 3 (t.b.a*v)) 2) :
    r=r' ∧ u=0 ∧ v=0 :=
  h.cast.unique h.valid.regular h.angles sz iu tv (h.toReader sz l)
    (h.toReader (by simpa) l')

theorem early (hx : Price (0.9*t.db) x) : x ≲ₖ[g.room] t.S.ε := by
  kgrow [hx,h.exactε,t.y.pos,h.thin]

theorem reader_p (hp : p ∈ Glass.patch) (e : q = (t.pane r).port p)
    (sz : |q 2| ≤ 3*t.L) (l : t.Reader r ξ q 2) :
    p 2 ≲ₖ[g.room] 1 ∧ p 3 ≲ₖ[g.room] 1 := by
  subst q
  have s₀ := (h.reader_y sz l).sub ((h.early (h.cast.angle r hp)).trans h.tiny.bound)
  rw [sub_sub_cancel] at s₀
  have s : p 3 ≲ₖ[g.room] 1 := by kgrow [s₀,h.unitβ r]
  have x₀ := (h.limit sz).sub ((h.early ((h.cast.lit r).depth hp)).trans h.tiny.bound)
  rw [sub_sub_cancel] at x₀
  refine ⟨?_,s⟩
  kgrow [s,h.unitκ r,x₀,h.unitα r]

theorem angle_suff (sz : |x| ≤ 3*t.L)
    (small : x/t.unit^2 ≲ₖ[g.room] t.S.ε)
    {Y} (hy : (Y-t.C.eye r)/t.unit - (t.pane r).β*t.S.meeting r ≲ₖ[g.room] t.S.ε) :
    |Y - t.C.angle r x| ≤ (1+0)*K.sqrt t.S.ε*t.unit := by
  let a := K.sqrt (t.C.discr r x)
  have speed' : a ≐ₖ[g.room] 1 := h.speed _ sz
  have sq : (a - t.face r)*(a + t.face r) ≲ₖ[g.room] t.S.ε := by
    rw [mul_comm, ← sq_sub_sq, Theater.face, K.sq_sqrt (h.discr_pos _ sz).le,
      K.sq_sqrt (h.discr_pos _ h.depth_band).le,
      Cast.discr, Cast.discr, add_sub_add_left_eq_sub, ← mul_sub,
      sub_sub_sub_cancel_left, Stage.depth, mul_div_cancel_right₀ _ (pow_ne_zero _ h.D_pos.ne')]
    exact KBound.mul_left (by kgrow [h.unitκ r]) (KBound.sub (by kgrow [h.tiny]) small)
  have dif : t.face r - a ≲ₖ[g.room] t.S.ε := by
    rw [← neg_sub]
    kgrow [sq,speed',show 0 ≤ a from K.sqrt_nonneg _, h.face_pos r]
  have b : t.C.branch r x - t.S.meeting r ≲ₖ[g.room] t.S.ε := by
    rw [Stage.meeting,Cast.branch,Cast.branch, ← sub_div,
      sub_sub_sub_cancel_left, ← mul_sub, div_eq_mul_inv]
    exact ((h.sign r).1.mul_left dif).mul_right (by kgrow [h.unitκ r])
  rw [h.cast.error_eq _ _ _ (t.S.meeting r)]

  have err := hy.sub ((h.unitβ r).1.mul_left b)
  kgrow [err,h.D_pos,h.tiny,h.posε]

theorem past_mul (r s) : t.past r s * t.S.ε = s - t.S.meeting r :=
  div_mul_cancel₀ _ h.posε.ne'

theorem tangent_mul (r) :
    t.tangent r * (t.pane r).α = 2*(t.pane r).κ*t.S.meeting r := by
  rw [Theater.tangent,mul_right_comm,div_mul_cancel₀ _ (h.cast.α_price r).ne_zero]

theorem toSmall (hx : x/t.S.depth ≲ₖ[g.room] 1) : x/t.unit^2 ≲ₖ[g.room] t.S.ε := by
  rw [Stage.depth] at hx
  kgrow [hx,h.tiny,h.posε,h.D_pos]

end Dawn

/-! ## Quadratic depths on new legs -/

variable {a : t.S.Tx} {i : Leg}

namespace Aim

variable (h : t.Aim g)
include h

local notation "r₁" => t.S.onRay a

private theorem flat (a : t.S.Tx) (i p) :
    let r := t.S.onRay a
    let k := t.pane r
    k.α * p 2 - k.κ * p 3^2 =
      t.height r (t.rise a i) (t.past r (p 3)) * t.S.ε^2 + k.α * t.S.offset a i p := by
  intro r k
  unfold height Stage.offset
  rw [sub_mul,add_mul, mul_assoc k.κ, ← mul_pow,h.past_mul,
      sq t.S.ε, ← mul_assoc (_ * t.past _ _),mul_assoc _ (t.past _ _),h.past_mul,
      mul_right_comm (_ * t.rise _ _), mul_assoc _ (t.rise _ _), h.rise_mul]
  linear_combination h.hit r + (p 3 - t.S.meeting r)*h.tangent_mul r

theorem leg_depth (hp : p ∈ Glass.patch) (e : x = (t.pane r₁).port p 2)
    (err : Price (loose t.y) (t.S.offset a i p)) :
    Price (loose t.y) (x/t.S.depth - t.height r₁ (t.rise a i) (t.past r₁ (p 3))) := by
  have w := (h.cast.lit r₁).depth hp
  rw [← e,h.flat a i, ← sub_sub] at w
  have cost := (h.cast.α_price r₁).1.mul err
  rw [zero_add] at cost
  have diff := (w.mono (by eprice [t.y.pos])).add cost
  rw [sub_add_cancel] at diff
  have eps : ExactPrice 0 (t.S.ε ^ 2) := by zprice [h.exactε]
  have w := diff.div eps.2
  rw [sub_zero, sub_div, mul_div_cancel_right₀ _ eps.ne_zero, div_div, mul_comm] at w
  exact w

omit h in
theorem high_loose (hx : Price (loose t.y) x) : High 0 x :=
  hx.high (by eprice [t.y.pos])

theorem near (hp : p ∈ Glass.patch) (e : x = (t.pane r₁).port p 2)
    (err : Price (loose t.y) (t.S.offset a i p)) (lo : -(3*t.S.depth) ≤ x) :
    t.past r₁ (p 3) ≲ₖ 1 ∧ x/t.S.depth ≲ₖ 1 := by
  have d := high_loose (h.leg_depth hp e err)
  have k : -3 ≤ x/t.S.depth := (le_div_iff₀ h.depth_pos).mpr (by simpa using lo)
  have l : -4 ≤ t.height r₁ (t.rise a i) (t.past r₁ (p 3)) := by kgrow [k,d]
  have b := h.bounded (h.rise a i).1 l
  have c : t.height r₁ (t.rise a i) (t.past r₁ (p 3)) ≲ₖ 1 := by
    unfold height
    refine (KBound.rfl.add (((h.cast.α_unit _).1.mul_left (h.rise a i).1).mul_left b)).sub
      ((h.cast.κ_unit _).1.mul_left ?_)
    simpa using b.pow 2
  exact ⟨b,by kgrow [c,d]⟩

theorem new_small (hp : p ∈ Glass.patch)
    (err : Price (loose t.y) (t.S.offset a i p)) :
    (t.pane r₁).port p 2 < 1e-20 * t.L := by
  by_cases lo : -(3*t.S.depth) ≤ (t.pane r₁).port p 2
  · kgrow [(h.near hp rfl err lo).2,h.depth_pos,h.depth_tiny,t.L_pos]
  · exact lt_of_lt_of_le (not_le.mp lo) (by kgrow [h.depth_pos,t.L_pos])

theorem found_new (hp : p ∈ Glass.patch) (e : q = (t.pane r₁).port p)
    (err : Price (loose t.y) (t.S.offset a i p))
    (slot : |ξ - t.C.slot r₁| ≤ 0.91*pulse t.y)
    (lo : -(3*t.S.depth) ≤ q 2) (sz : |q 2| ≤ 3*t.L) :
    t.Reader r₁ ξ q 0 := by
  subst q
  obtain ⟨b,c⟩ := h.near hp rfl err lo
  refine ⟨by simpa using slot, h.angle_suff sz (h.toSmall (c.mono (Budget.base_le _))) ?_⟩
  rw [← sub_add_sub_cancel _ ((t.pane r₁).β*p 3)]
  refine (h.early (h.cast.angle _ hp)).add ?_
  rw [← mul_sub, ← h.past_mul]
  exact (h.unitβ _).1.mul_left ((b.mono (Budget.base_le _)).mul_left .rfl)

end Aim

/-! ## Around the meeting -/

namespace Dawn

variable (h : t.Dawn g)
include h

theorem ε3 : t.S.ε^3 ≺ₖ[g.room] 1 := by simpa using h.tiny.pow (n:=3) (by decide)

theorem near_s (hx : x - t.S.meeting r ≲ₖ[g.room] t.S.ε^3) : x ≲ₖ[g.room] 1 := by
  simpa using (hx.trans h.ε3.bound).add (h.meeting r)

theorem ε3_exact : ExactPrice 0 (t.S.ε^3) := by zprice [h.exactε]

theorem less3 (hx : High 0 x) : x ≲ₖ[g.room] t.S.ε^3 := by kgrow [hx,h.ε3_exact,h.thin]

theorem hinge_zone (hp : p ∈ Glass.patch)
    (s : p 3 - t.S.meeting r ≲ₖ[g.room] t.S.ε^3)
    (X : p 2 - t.S.core r ≲ₖ[g.room] t.S.ε^3) :
    0.99*t.S.depth ≤ (t.pane r).port p 2 ∧ (t.pane r).port p 2 ≤ 1.01*t.S.depth ∧
      0 < t.C.cross r p := by
  have f := (h.cast.lit r).depth hp
  have d : (t.pane r).port p 2/t.unit^2 - t.S.ε^2 ≲ₖ[g.room] t.S.ε^3 := by
    rw [← sub_add_sub_cancel _ ((t.pane r).α * p 2 - (t.pane r).κ * p 3^2)]
    refine (h.less3 (f.high (by eprice [t.y.pos]))).add ?_
    rw [← h.hit r, sub_sub_sub_comm, ← mul_sub, ← mul_sub, sq_sub_sq]
    exact ((h.unitα r).1.mul_left X).sub ((h.unitκ r).1.mul_left
      (((h.near_s s).add (h.meeting r)).mul_left s))
  have d' : (t.pane r).port p 2/t.unit^2 - t.S.ε^2 ≺ₖ t.S.ε^2 := by
    kgrow [d,h.tiny,h.posε]
  have both : 0.99*t.S.ε^2 ≤ (t.pane r).port p 2/t.unit^2 ∧
      (t.pane r).port p 2/t.unit^2 ≤ 1.01*t.S.ε^2 := by kgrow [d']
  rw [le_div_iff₀ (pow_pos h.D_pos 2),div_le_iff₀ (pow_pos h.D_pos 2),
    mul_assoc,mul_assoc] at both
  refine ⟨both.1,both.2,?_⟩
  have diff : t.C.cross r p - t.face r ≺ₖ[g.room] 1 := by
    rw [h.steer]
    exact (KBound.mul_left (by kgrow [h.sign r,h.unitκ r]) s).trans_strict h.ε3
  kgrow [diff,h.face_pos r,h.face r]

theorem close (j : t.Huddle r p) :
    0.99*t.S.depth ≤ (t.pane r).port p 2 ∧ (t.pane r).port p 2 ≤ 1.01*t.S.depth ∧
      0 < t.C.cross r p :=
  h.hinge_zone j.1 (h.less3 (Aim.high_loose j.2.1)) (h.less3 (Aim.high_loose j.2.2))

theorem depth_exact : ExactPrice (2*t.db) t.S.depth := by
  unfold Stage.depth
  zprice [h.exactε,h.cast.D_price]

theorem depth_small : t.S.depth < 1e-20 * t.L := by kgrow [h.depth_tiny,t.L_pos]

end Dawn

/-! ## Robust edge convention -/

section
omit [Request] [Design] [Forecast]

@[expose] def Edge (c : ℝ) (b x : K) : Prop := ∀ e : ℝ, c < e → x ≤ K.real e * b

namespace Edge

variable {b x y : K} {c : ℝ}

theorem within : Frame.within b x ↔ Edge 1 b x := by
  constructor
  · intro h e he
    simpa using h (e-1) (sub_pos.mpr he)
  · intro h e he
    simpa using h (1+e) (lt_add_of_pos_right _ he)

theorem below :
    (∀ e : ℝ, e < c → K.real e * b ≤ x) ↔ Edge (-c) b (-x) := by
  constructor
  · intro h e he
    rw [neg_le, ← neg_mul, ← map_neg]
    exact h _ (by simpa using neg_lt_neg he)
  · intro h e he
    simpa using h (-e) (neg_lt_neg he)

theorem mono (h : Edge c b x) (s : y ≤ x) : Edge c b y :=
  fun e he => s.trans (h e he)

theorem shift (h : Edge c b x) (pos : 0 < b) (s : y-x ≺ₖ b) : Edge c b y := by
  intro e he
  obtain ⟨d,u,v⟩ := exists_between he
  have g := kstrict_iff.mp s (e-d) (sub_pos.mpr v)
  rw [map_sub,sub_mul,abs_of_pos pos] at g
  exact (sub_le_sub_iff_right _).mp ((le_abs_self _).trans
    (g.le.trans (sub_le_sub le_rfl (h d u))))

end Edge
end

/-! ## Old interval -/

variable {u s : K}

structure StepAt (t : Theater) (r) (ξ u : K) (p : K4) (x : K) : Prop where
  patch : p ∈ Glass.patch
  foot : t.Foot r ξ u
  cross : 0 ≤ t.C.cross r p
  upper : Edge 1 (1e-10*t.L) x
  away : Edge (-0.5) t.S.depth (-x)

@[expose] def point (t : Theater) (r) (u s) := ![0,0,t.oldX r u s,s]

@[expose] def parab (t : Theater) (r) (u s) :=
  ((t.pane r).α * t.oldX r u s - (t.pane r).κ*s^2)*t.unit^2

theorem offset_point : t.C.offset r (t.point r u s) = u := by
  simp [Cast.offset,point,oldX]

theorem mem_step :
    s ∈ t.step r ξ u ↔ t.StepAt r ξ u (t.point r u s) ((t.pane r).port (t.point r u s) 2) := by
  constructor
  · intro a
    obtain ⟨d,w,o⟩ := a
    exact ⟨d,⟨o.slot, (offset_point (u:=u) (t:=t) (r:=r) (s:=s)) ▸ o.offset⟩,o.cross,
      Edge.within.mp w.2,Edge.below.mp o.away⟩
  · intro a
    refine ⟨a.patch,⟨Edge.within.mpr ?_,Edge.within.mpr a.upper⟩,
      a.foot.1,a.cross,?_,Edge.below.mpr a.away⟩
    · intro e he
      exact le_trans (by simpa [point] using a.away 0 (by norm_num))
        (mul_nonneg (by kgrow [he]) (mul_nonneg (by norm_num) t.L_pos.le))
    · exact show Price _ (t.C.offset r (t.point r u s)) from offset_point.symm ▸ a.foot.2

namespace Dawn

variable (h : t.Dawn g)
include h

theorem shift_step {x' : K} (h₀ : t.StepAt r ξ u p x) (s : x'-x ≺ₖ t.S.depth) :
    t.StepAt r ξ u p x' := by
  refine { h₀ with
    upper := h₀.upper.shift (mul_pos (by norm_num) t.L_pos) (by kgrow [s,h.depth_tiny])
    away := h₀.away.shift h.depth_pos (by rw [show -x' - -x = -(x'-x) by abel]; exact s.neg) }

theorem flat_error (hp : t.point r u s ∈ Glass.patch) :
    (t.pane r).port (t.point r u s) 2 - t.parab r u s ≺ₖ t.S.depth := by
  have c := (h.cast.lit r).depth hp
  have v := h.cast.D_price.pow 2
  have d := c.mul v.1
  rw [sub_mul,div_mul_cancel₀ _ v.ne_zero] at d
  have e : High (2*t.db) ((t.pane r).port (t.point r u s) 2 - t.parab r u s) :=
    d.high (by norm_num; eprice [t.y.pos])
  kgrow [e,h.depth_exact]

theorem step_flat :
    s ∈ t.step r ξ u ↔ t.StepAt r ξ u (t.point r u s) (t.parab r u s) :=
  mem_step.trans ⟨fun a => h.shift_step a (by rw [← neg_sub]; exact (h.flat_error a.patch).neg),
    fun a => h.shift_step a (h.flat_error a.patch)⟩

theorem point_patch (foot : t.Foot r ξ u) (b : Price 0 s) :
    t.point r u s ∈ Glass.patch := by
  have up : Price 0 u := foot.2.mono (by eprice [t.y.pos])
  refine ⟨(up.add (h.cast.bias _)).add ?_,b⟩
  simpa using (h.cast.vx r).mul b

omit h in
private theorem secant {z : K} (bs : 0 ≤ t.C.cross r (t.point r u s))
    (bz : 0 ≤ t.C.cross r (t.point r u z)) (le : s ≤ z) :
    t.C.sign r * t.parab r u s ≤ t.C.sign r * t.parab r u z := by
  rw [← sub_nonneg]
  have pos : 0 ≤ (z-s)*(t.C.cross r (t.point r u s) + t.C.cross r (t.point r u z))
      * t.unit^2 / 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr le) (add_nonneg bs bz)) (sq_nonneg _))
      (by norm_num)
  refine pos.trans_eq ?_
  simp [Cast.cross,point,parab,oldX]
  ring

theorem step : Set.OrdConnected (t.step r ξ u) := by
  constructor
  rintro s ps z pz y ⟨left,right⟩
  rw [h.step_flat] at *
  have patch : Price 0 y := by
    kgrow [left,right,show Price 0 s from ps.patch.2, show Price 0 z from pz.patch.2]
  have nn {a b : K} (e : a ≤ b) :
      (t.pane r).α * t.C.vx r - 2*(t.pane r).κ*b ≤
      (t.pane r).α * t.C.vx r - 2*(t.pane r).κ*a :=
    sub_le_sub le_rfl (mul_le_mul_of_nonneg_left e (mul_pos zero_lt_two (h.κ_pos _)).le)
  rcases ((h.toExact (h.sign r)).ne_zero).lt_or_gt with n|n
  · have c : 0 ≤ t.C.cross r (t.point r u y) :=
      ps.cross.trans (mul_le_mul_of_nonpos_left (nn left) n.le)
    have rev {x y} (h : t.C.sign r * x ≤ t.C.sign r * y) : y ≤ x := by
      rwa [← mul_le_mul_iff_right₀ (neg_pos.mpr n), neg_mul, neg_mul, neg_le_neg_iff]
    have lo := rev (secant c pz.cross right)
    have hi := rev (secant ps.cross c left)
    exact ⟨h.point_patch ps.foot patch,ps.foot,c,ps.upper.mono hi,pz.away.mono (neg_le_neg lo)⟩
  · have c : 0 ≤ t.C.cross r (t.point r u y) :=
      pz.cross.trans (mul_le_mul_of_nonneg_left (nn right) n.le)
    have lo := (mul_le_mul_iff_right₀ n).mp (secant ps.cross c left)
    have hi := (mul_le_mul_iff_right₀ n).mp (secant c pz.cross right)
    exact ⟨h.point_patch ps.foot patch,ps.foot,c,pz.upper.mono hi,ps.away.mono (neg_le_neg lo)⟩

theorem hinge (f : t.Foot r ξ u) (d : |s - t.S.meeting r| ≤ t.S.ε^3) :
    s ∈ t.step r ξ u := by
  have b : s - t.S.meeting r ≲ₖ[g.room] t.S.ε^3 := by kgrow [d]
  have patch := h.point_patch f (h.toPrice (h.near_s b))
  have bx : t.oldX r u s - t.S.core r ≲ₖ[g.room] t.S.ε^3 := by
    rw [oldX,Stage.core,add_assoc,add_sub_assoc,add_sub_add_left_eq_sub, ← mul_sub]
    exact (h.less3 (f.2.high (by eprice [t.y.pos]))).add ((h.vx r).mul_left b)
  obtain ⟨lo,hi,c⟩ := h.hinge_zone (r := r) patch b bx
  refine mem_step.mpr ⟨patch,f,c.le,fun e he => hi.trans ?_,
    fun e he => (neg_le_neg lo).trans ?_⟩
  · kgrow [h.depth_tiny,t.L_pos,he]
  · kgrow [he,h.depth_pos]

end Dawn

/-! ## Completion -/

theorem loose_le (t : Theater) : loose t.y ≤ pinch t.y := by eprice [t.y.pos]

theorem footprint (t : Theater) (i) :
    Stage.footprint t.y i ∈ Set.Icc (loose t.y) (pinch t.y) := by
  unfold Stage.footprint
  split <;> simp [t.loose_le]

omit [Zoom] [Forecast] in
theorem radius (i) : Stage.radius i ∈ Set.Icc 0.81 0.90 := by
  unfold Stage.radius
  split <;> norm_num

variable {η : K}

theorem fresh_price (f : t.S.Fresh t.y a i ξ η p) :
    Price (loose t.y) (t.S.offset a i p) :=
  f.foot.offset.mono (footprint t i).1

theorem fresh_pinch (f : t.S.Fresh t.y a i ξ η p) (e : i = mark ∨ i = second) :
    Price (pinch t.y) (t.S.offset a i p) := by
  simpa only [Stage.footprint, ite_eq_left e] using f.foot.offset

namespace Aim

variable (h : t.Aim g)
include h

theorem cutting : t.Cutting :=
  ⟨h.cast.vx,h.vx_price,h.delta_price,h.distinct_price⟩

theorem complete (hp : p ∈ Glass.patch) :
    Stage.Complete (t.S.pool t.y a ξ η p) := by
  constructor
  · intro f
    change ∀ i, t.S.Fresh t.y a i ξ η p at f
    have n := h.cutting.pair (fresh_pinch (f mark) (.inl rfl))
      (fresh_pinch (f second) (.inr rfl)) mark_ne_second
    obtain ⟨lo,_,pos⟩ := h.close ⟨hp,n.mono t.loose_le⟩
    exact ⟨by simpa [Stage.radius] using (f mark).foot.slot,pos.le,h.cutting.old n,
      fun e he => lo.trans' (by kgrow [he,h.depth_pos])⟩
  · intro i o f
    change t.S.Old t.y _ _ _ at o
    obtain ⟨j,fj,e⟩ : ∃ j, t.S.Fresh t.y a j ξ η p ∧ (j = mark ∨ j = second) := by
      by_cases g : mark = i
      · exact ⟨_, f second (g ▸ Ne.symm mark_ne_second), .inr rfl⟩
      · exact ⟨_, f mark g, .inl rfl⟩
    have n := h.cutting.both (fresh_pinch fj e) o.offset
    exact ⟨⟨fun e he => o.slot e ((radius i).1.trans_lt he), fj.foot.slot₂,
      (h.cutting.new n i).mono (footprint t i).2⟩,fj.away⟩

variable (b : t.S.Book t.y) {c : t.S.Clause}
include b

theorem exit (here : t.At c ξ η q) (d : q 2 ≤ 0.1*t.S.depth) :
    ∃ a i n, t.S.Pure c a i n := by
  let p := (t.pane (t.S.ray c)).back q
  have right : (t.pane (t.S.ray c)).port p = q := h.cast.right here.window
  have n : ¬t.S.Old t.y (t.S.ray c) ξ p := by
    intro o
    have w := o.away 0.4 (by norm_num)
    rw [right] at w
    kgrow [w,d,h.depth_pos]
  cases e : t.S.atTx c with
  | none => exact False.elim (n (here.live.old e))
  | some a =>
    obtain ⟨i,f⟩ := b.some_fresh here.live e
    have z := (b.roster.new e).1
    rw [z] at n right
    refine ⟨a,i,Stage.Book.leg_alone ((b.from_pool e).mp here.live) e n ?_⟩
    intro j fj
    by_contra ne
    have u := h.cutting.pair (fresh_price fj) (fresh_price f) ne
    have lo := (h.close ⟨h.cast.back here.window,u⟩).1
    rw [right] at lo
    kgrow [lo,d,h.depth_pos]

theorem heard (here : t.At c ξ η q) :
    -(3*t.S.depth) ≤ q 2 ∧
      (∀ {a}, t.S.atTx c = some a → Price (slit t.y) (η - t.S.slot a)) ∧
      (t.Band q → t.Reader (t.S.ray c) ξ q 0) := by
  let p := (t.pane (t.S.ray c)).back q
  have right : (t.pane (t.S.ray c)).port p = q := h.cast.right here.window
  cases e : t.S.atTx c with
  | none =>
    have o := here.live.old e
    have lo := o.away 0 (by norm_num)
    rw [right,map_zero,zero_mul] at lo
    refine ⟨by kgrow [lo,h.depth_pos],by simp,fun bq => h.found_old bq.le ?_⟩
    exact ⟨here.window,o.slot,o.cross,o.offset⟩
  | some a =>
    obtain ⟨i,f⟩ := b.some_fresh here.live e
    rw [(b.roster.new e).1] at right ⊢
    have lo := f.away (-3) (by norm_num)
    rw [right,map_neg,map_ofNat,neg_mul] at lo
    refine ⟨lo,fun eq => Option.some.inj eq ▸ f.foot.slot₂,
      fun bq => h.found_new (h.cast.back here.window) right.symm (fresh_price f) ?_ lo bq.le⟩
    kgrow [f.foot.slot 0.91 ((radius i).2.trans_lt (by norm_num))]

theorem ruling : t.Ruling where
  meeting r := h.toPrice (h.meeting r)
  core r := h.toPrice (h.core r)
  lifts := h.lifts_meeting
  depth_pos := h.depth_pos
  depth_small := h.depth_small
  depth_exact := h.depth_exact
  travel := h.vx_price
  delta := h.delta_price
  step := h.step
  hinge := h.hinge
  small := h.new_small
  close := h.close
  bounded {q r} _ sz l := by
    intro p
    have w := h.window sz.le l
    obtain ⟨k,v⟩ := h.reader_p (h.cast.back w) (h.cast.right w).symm sz.le l
    unfold p
    constructor
    · kgrow [k,h.tiny,h.posε]
    · kgrow [v,h.tiny,h.posε]
  live_depth l := (h.heard b l).1

theorem site (sz : t.Band q) (ξ η) : t.S.Site t.y ξ η q := by
  have ray {c c'} (l : t.At c ξ η q) (l' : t.At c' ξ η q) :
      t.S.ray c = t.S.ray c' :=
    (h.unique sz.le .zero (show Turn 0 by simp [Turn])
      ((h.heard b l).2.2 sz).full (by simpa using ((h.heard b l').2.2 sz).full)).1
  refine ⟨?_,ray,?_⟩
  · rintro _ w a rfl
    exact h.complete (h.cast.back w)
  · intro c c' a a' l l' e e'
    have z := ray l l'
    rw [(b.roster.new e).1,(b.roster.new e').1] at z
    refine h.chart.slot z .zero ?_
    simpa using ((h.heard b l').2.1 e').sub ((h.heard b l).2.1 e)

end Aim

/-! ## Aperture -/

theorem delta_pos (t : Theater) : 0 < t.d.Δ := mon_pos (t.f * Dial.room t.m)

theorem delta_exact (t : Theater) : ExactPrice (t.f * Dial.room t.m) t.d.Δ :=
  ExactPrice.mon _

theorem ap_shift {a y z : K} (hy : t.d.Ap t.b a y) (small : z-y ≺ₖ t.d.Δ) :
    t.d.Ap t.b a z := by
  rcases hy with h|⟨i,v,iv,h⟩
  · exact Or.inl h
  right
  refine ⟨i,v,iv,fun e he => ?_⟩
  have k := kstrict_iff.mp small _ (half_pos he)
  rw [abs_of_pos t.delta_pos] at k
  rw [← sub_add_sub_cancel z y]
  refine (abs_add_le ..).trans ((add_le_add k.le (h _ (half_pos he))).trans ?_)
  rw [add_left_comm, ← add_mul, ← map_add, add_halves]

namespace Dawn

variable (h : t.Dawn g)
include h

theorem aperture (hq : q ∈ t.window r) : t.d.Ap t.b 550 (q 3) :=
  ap_shift (h.cast.aperture r) (by
    have u : High (t.f * Dial.room t.m) (q 3 - t.C.eye r) :=
      hq.2.high (by eprice [t.y.pos])
    kgrow [u,t.delta_exact])

theorem guide : t.d.Ap t.b 525 t.guide := by
  right
  refine ⟨0,0,by simp [Turn], fun e he => ?_⟩
  have a := h.valid.regular.a
  have d := h.valid.regular.door
  unfold Theater.guide Dial.edge
  rw [add_zero, sub_self, abs_zero]
  kgrow [a.pos,d.pos,a.inv,d.inv,t.delta_exact,t.delta_pos,t.y.pos,he]

end Dawn

/-! ## Stability in width neighborhoods -/

variable {q' : K4} {ξ' η' : K}

theorem Shift.slot (s : t.Shift ξ η ξ' η' q q') {x} {c : ℝ}
    (w : Edge c (pulse t.y) |ξ-x|) :
    Edge c (pulse t.y) |ξ'-x| := by
  apply w.shift (pulse_pos _)
  refine (KBound.of_abs_le (abs_abs_sub_abs_le_abs_sub (ξ'-x) (ξ-x))).trans_strict ?_
  rw [sub_sub_sub_cancel_right]
  unfold pulse
  kgrow [s.xi,t.y.pos]

theorem Shift.window (s : t.Shift ξ η ξ' η' q q') (w : q ∈ t.window r) :
    q' ∈ t.window r := by
  constructor
  · rw [← sub_add_cancel (q' 2) (q 2)]
    exact (s.move.1.price.mono (by eprice [t.y.pos])).add w.1
  · rw [← sub_add_sub_cancel _ (q 3)]
    exact (s.move.2.price.mono (by eprice [t.y.pos])).add w.2

/-- Patch-wise stability data. -/
structure Change (t : Theater) (r : t.C.Ray) (p p' : K4) : Prop where
  patch : p ∈ Glass.patch
  x : Price (pinch t.y) (p' 2 - p 2)
  y : Price (pinch t.y) (p' 3 - p 3)
  band : t.Band ((t.pane r).port p)
  small : (t.pane r).port p' 2 - (t.pane r).port p 2 ≺ₖ t.S.depth

namespace Aim

variable (h : t.Aim g) (b : t.Base)
include h

include b in
theorem shift_back (sz : t.Band q) (s : t.Shift ξ η ξ' η' q q') (w : q ∈ t.window r) :
    t.Change r ((t.pane r).back q) ((t.pane r).back q') := by
  have w' := s.window w
  have u := (b.ray r).go (h.cast.back w) (h.cast.back w')
    (show 0 ≤ width t.y by eprice [t.y.pos])
  rw [h.cast.right w,h.cast.right w'] at u
  have v := (u.mp s.move).price.mono (show pinch t.y ≤ width t.y by eprice [t.y.pos])
  refine ⟨h.cast.back w,v.apply 0,v.apply 1,by rwa [h.cast.right w],?_⟩
  rw [h.cast.right w',h.cast.right w]
  kgrow [s.move.1,h.depth_exact,t.y.pos]

variable {p' : K4}

theorem change_away (z : t.Change r p p') {c : ℝ}
    (w : ∀ e : ℝ, e < c → K.real e * t.S.depth ≤ (t.pane r).port p 2) :
    ∀ e : ℝ, e < c → K.real e * t.S.depth ≤ (t.pane r).port p' 2 := by
  rw [Edge.below] at *
  apply w.shift h.depth_pos
  simpa only [neg_sub,neg_sub_neg] using z.small.neg

theorem change_on (z : t.Change r p p')
    (c : 0 ≤ t.C.cross r p) (d : Price (pinch t.y) (t.C.offset r p)) :
    0 ≤ t.C.cross r p' ∧ Price (pinch t.y) (t.C.offset r p') := by
  have low := (h.cast.branch_old z.patch rfl h.pos h.exact
    (h.angles.discr _ z.band.le) c d).1
  have high : High 0 (t.C.cross r p' - t.C.cross r p) := by
    unfold Cast.cross
    rw [← mul_sub,sub_sub_sub_cancel_left,← mul_sub,← neg_sub (p' 3)]
    have u : High 0 (p' 3 - p 3) := z.y.high (by eprice [t.y.pos])
    zprice [u,h.cast.κ_price r,h.cast.sign_price r]
  refine ⟨by kgrow [low,c,high],?_⟩
  rw [← sub_add_cancel (t.C.offset r p') (t.C.offset r p)]
  refine Price.add ?_ d
  unfold Cast.offset
  rw [sub_sub_sub_cancel_right,sub_sub_sub_comm,← mul_sub]
  exact z.x.sub (zero_add (pinch t.y) ▸ (h.cast.vx _).mul z.y)

variable (move : t.Shift ξ η ξ' η' q q')
include move

theorem change_old (z : t.Change r p p')
    (o : t.S.Old t.y r ξ p) : t.S.Old t.y r ξ' p' :=
  let ⟨c,d⟩ := h.change_on z o.cross o.offset
  ⟨move.slot o.slot,c,d,h.change_away z o.away⟩

theorem change_fresh (z : t.Change (t.S.onRay a) p p')
    (f : t.S.Fresh t.y a i ξ η p) : t.S.Fresh t.y a i ξ' η' p' := by
  refine ⟨⟨move.slot f.foot.slot, ?_, ?_⟩,h.change_away z f.away⟩
  · rw [← sub_add_sub_cancel _ η]
    exact (move.eta.price.mono (by eprice [t.y.pos])).add f.foot.slot₂
  · rw [← sub_add_cancel (t.S.offset a i p') (t.S.offset a i p)]
    refine Price.add (Price.mono ?_ (footprint t i).2) f.foot.offset
    unfold Stage.offset
    rw [sub_sub_sub_comm,sub_sub_sub_cancel_right,← mul_sub,sub_sub_sub_cancel_right]
    exact z.x.sub (zero_add (pinch t.y) ▸ (h.vx_price _ _).mul z.y)

include b

theorem change_at {c} (sz : t.Band q)
    (l : t.At c ξ η q) : t.At c ξ' η' q' := by
  have z := h.shift_back b sz move l.window
  refine ⟨move.window l.window,fun e => h.change_old move z (l.live.old e),?_⟩
  intro a e
  obtain ⟨k,o,n⟩ := l.live.span a e
  refine ⟨k, fun g => h.change_old move z (o g), fun i g => h.change_fresh move ?_ (n i g)⟩
  rwa [← (b.book.roster.new e).1]

theorem change_cast (sz : t.Band q)
    (l : t.C.Lives t.y r ξ q) : t.C.Lives t.y r ξ' q' :=
  let z := h.shift_back b sz move l.window
  let ⟨c,d⟩ := h.change_on z l.cross l.offset
  ⟨move.window l.window,move.slot l.slot,c,d⟩

omit move in
theorem separation : t.Separation where
  aperture := h.aperture
  cast sz := h.found_old sz.le
  heard sz l := (h.heard b.book l).2.2 sz
  slot l := (h.heard b.book l).2.1
  angle_price sz r := h.angle_price r (sz.trans (by kgrow [t.L_pos]))
  angle_lifts := h.lifts_angle.mono (Set.subset_univ _)
  unique sz := h.unique sz.le
  window sz := h.window sz.le
  slot_unique := h.slot_unique
  shift sz e := h.change_at b e sz
  shift_cast sz e := h.change_cast b e sz
  site sz := h.site b.book sz

end Aim

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Theater
