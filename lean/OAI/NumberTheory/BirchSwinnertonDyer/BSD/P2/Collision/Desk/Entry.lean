module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Desk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Line
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Glue

/-! Entries of literal list differences. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Polynomial Real Filter
open scoped Classical

namespace BSD.P2.Collision.Desk
open SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat

variable (D : Desk)

abbrev Page (n) := D.c n → Qbar

abbrev Sheet (I : Index) := Lists I D.c

abbrev ord (n) := Canvas.degrees family D.widths n ()

lemma ord_eventually :
    ∀ᶠ n in D.u.f, (D.ord n : ℝ) = n.factorial * (D.a:ℝ) := by
  filter_upwards [D.u.toFilter_le (Factorial.eventually_floor D.ha.le)] with n hn
  rw [mul_comm]
  simp [ord,Canvas.degrees,Pencil.power,widths,family]
  exact_mod_cast hn

variable {D} {n : ℕ} {p : Pole} {x : D.Page n}

abbrev Paid (D : Desk) (n : ℕ) (p : Pole) (s : ℝ) :=
  Price D.F n.factorial (D.ord n) p s


lemma lift_exact (h : ∀ i, Exact D.σ D.F p n (x i)) :
    ∃ y, y.map (val D.F) = poly x ∧ D.Paid n p 0 y := by
  have hh (i) : Exact D.σ D.F p n ((poly x).coeff i) := by
    rw [coeff_poly]
    split
    · exact h _
    · exact .zero
  obtain ⟨y,hy⟩ : poly x ∈ lifts (val D.F) :=
    (lifts_iff_coeff_lifts ..).mpr fun i => ⟨⟨_,(hh i).1⟩,rfl⟩
  change y.map (val D.F) = _ at hy
  refine ⟨y,hy,?_,fun v i => ?_⟩
  · rw [← natDegree_map_eq_of_injective (val D.F).injective,hy]
    exact deg_poly _
  rw [zero_mul,add_zero,Pole.down_eq]
  have := (hh i).2 (D.F.above v)
  rw [← hy,coeff_map] at this
  exact this

variable {y : D.F[X]} {s : ℝ}

lemma image_paid (hp : p.Valid D.F) (hy : y.map (val D.F) = poly x)
    (h : D.Paid n p s y) (i) :
    x i ∈ D.F.toIntermediateField ∧ ∀ v : AbsPlace, v.abs (x i) ≤
      exp (s * Pole.H (.inl v)) * D.σ.rad n (p (.inl v)) := by
  rw [← coeff_poly_coord x i,← hy,coeff_map,val_apply]
  refine ⟨(y.coeff _).2,fun v => ?_⟩
  have := h.paid (v.res D.F) (coord i)
  rw [gauge_res,hp.2.down_res,← down_H,(Pole.atLevel_H _).down_res,exp_add] at this
  rw [mul_comm]
  exact this

lemma paid_exact (hp : p.Valid D.F) (hy : y.map (val D.F) = poly x)
    (h : D.Paid n p 0 y) (i) : Exact D.σ D.F p n (x i) := by
  obtain ⟨h₁,h₂⟩ := image_paid hp hy h i
  exact ⟨h₁, by simpa using h₂⟩

variable {I : Index} {x : D.Sheet I}

lemma bb_paid (hp : p.Valid D.F)
    (h : ∀ᶠ n in D.σ.f, ∀ i, ∃ y, y.map (val D.F) = poly (x n i) ∧ D.Paid n p s y) :
    BB D.σ D.F p x where
  mem := h.mono fun n hn ⟨i,j⟩ => by
    obtain ⟨y,hy,h⟩ := hn i
    exact (image_paid hp hy h j).1
  point v ε hε := by
    filter_upwards [h, D.σ.mul_rad_le
      (show p (.inl v) < p (.inl v) + ε by exact lt_add_of_pos_right _ hε)
      (exp (s * Pole.H (.inl v)))] with n hn hrad ⟨i,j⟩
    obtain ⟨y,hy,h⟩ := hn i
    exact ((image_paid hp hy h j).2 v).trans hrad
  outside := by
    refine ⟨(Pole.H.finite_baseSupport.union p.finite_baseSupport).toFinset,
      h.mono fun n hn ⟨i,j⟩ v hv => ?_⟩
    rw [Set.Finite.mem_toFinset] at hv
    obtain ⟨y,hy,h⟩ := hn i
    have h₁ : Pole.H (.inl v) = 0 :=
      by_contra fun h => hv (.inl (Pole.mem_baseSupport h))
    have h₂ : p (.inl v) = 0 :=
      by_contra fun h => hv (.inr (Pole.mem_baseSupport h))
    simpa [h₁,h₂] using (image_paid hp hy h j).2 v

variable {q : Pole} {z : D.F} {t : ℝ}

abbrev count (t : ℝ) (K : ℕ) := ⌊K*t⌋₊

lemma in_atX (hp : p.Valid D.F) (hx : BB D.σ D.F p x) :
    In (D.read p I x) (D.cut p (atX z) t) ↔
      ∀ᶠ r in pairs D.σ I, Vanish (poly (delta x r)) z.val (count t r.n.factorial) := by
  simp_rw [vanish_iff_canvas]
  exact Canvas.in_jetScore hp (good z) hx t

lemma in_of_vanish (hp : p.Valid D.F) (hx : BB D.σ D.F p x)
    (h : ∀ᶠ n in D.σ.f, ∀ i, Vanish (poly (x n i)) z.val (count t n.factorial)) :
    In (D.read p I x) (D.cut p (atX z) t) :=
  (in_atX hp hx).mpr (((pairs_tendsto ..).eventually h).mono fun _ hr => by
    rw [delta,poly_sub]; exact (hr _).sub (hr _))


private lemma in_split (hp : p.Valid D.F) (hx : BB D.σ D.F p x)
    (hq : q.Valid D.F) (hqp : q ≤ p)
    {Y : Subobject (D.obj p)} (extra : ℕ → Qbar[X] → Prop)
    (criterion : ∀ y : D.Sheet I, BB D.σ D.F q y →
      (∀ᶠ n in D.σ.f, ∀ i, extra n (poly (y n i))) → In (D.read p I y) Y)
    (h : ∀ᶠ r in pairs D.σ I, ∃ y, D.Paid r.n q s y ∧ extra r.n (y.map (val D.F)) ∧
      Vanish (poly (delta x r) - y.map (val D.F)) z.val (count t r.n.factorial)) :
    In (D.read p I x) (D.cut p (atX z) t ⊔ Y) := by
  obtain ⟨g,hg,h⟩ := pairs_center h
  let b := center g x
  have hb : BB D.σ D.F p b := hx.sub (hx.reindex g)
  let prop (n) (i : I n) (a : D.Page n) :=
    (∃ y, y.map (val D.F) = poly a ∧ D.Paid n q s y) ∧ extra n (poly a) ∧
    Vanish (poly (b n i - a)) z.val (count t n.factorial)
  let y : D.Sheet I := fun n i => Classical.epsilon (prop n i)
  have he : ∀ᶠ n in D.σ.f, ∀ i, prop n i (y n i) := by
    filter_upwards [h] with n hn i
    obtain ⟨v,hv,ha,hb⟩ := hn i
    apply Classical.epsilon_spec
    refine ⟨vec (v.map (val D.F)),?_⟩
    dsimp only [prop]
    rw [poly_sub,poly_vec (natDegree_map_le.trans hv.deg)]
    exact ⟨⟨_,rfl,hv⟩,ha,hb⟩
  have hy : BB D.σ D.F q y := bb_paid hq (he.mono fun _ hh i => (hh i).1)
  have hb' := hb.sub (hy.mono hqp)
  refine in_sup.mpr ⟨_,_,in_of_vanish hp hb' (he.mono fun _ hh i => (hh i).2.2),
    criterion _ hy (he.mono fun _ hh i => (hh i).2.1),?_⟩
  have eq := Canvas.read_add (C := D.canvas) (P := family) (a := D.widths) hp hb' (hy.mono hqp)
  rw [sub_add_cancel] at eq
  exact eq.symm.trans ((Canvas.read_eq hp hx hb).mpr (cost_sub_center hg x)).symm

/-- To go from a place bound into a sum of two jet levels. -/
lemma drop_jets (hp : p.Valid D.F) (hq : q.Valid D.F) (hqp : q ≤ p)
    (z w : D.F) (s t r : ℝ)
    (h : ∀ᶠ K : ℕ in atTop, ∀ n : ℕ, (n:ℝ) = K * (D.a:ℝ) →
      ∀ x, Price D.F K n q 0 x → ∃ y,
        Price D.F K n p r y ∧ Vanish (x-y) z (count s K) ∧ Vanish y w (count t K)) :
    roomCut D.c D.F p q ≤ D.cut p (atX z) s ⊔ D.cut p (atX w) t := by
  refine le_of_in fun I b hb => ?_
  obtain ⟨x,hx,rfl⟩ := Canvas.read_surj (C := D.canvas) (P := family) (a := D.widths) hp b
  refine in_split (D := D) (t := s) (s := r) (z := z) hp hx hp le_rfl
    (fun n f => Vanish f w.val (count t n.factorial))
    (fun y hy => in_of_vanish hp hy) ?_
  filter_upwards [(in_roomCut_exact (c := D.c) hp hq hqp hx).mp hb, (pairs_tendsto D.σ I).eventually
    (D.ord_eventually.and (D.u.tendsto_factorial.eventually h))]
    with i hi ⟨hi₁,hi₂⟩
  obtain ⟨f,hf,hf'⟩ := lift_exact (D := D) hi
  obtain ⟨y,hy,hy₁,hy₂⟩ := hi₂ _ hi₁ f hf'
  refine ⟨_,hy,(vanish_map_iff (val D.F)).mpr hy₂,?_⟩
  rw [← hf,← Polynomial.map_sub]
  exact (vanish_map_iff (val D.F)).mpr hy₁

lemma jet_jet_drop (hp : p.Valid D.F) (hq : q.Valid D.F) (hqp : q ≤ p)
    (z w : D.F) (s t r : ℝ)
    (h : ∀ᶠ K : ℕ in atTop, ∀ n : ℕ, (n:ℝ) = K * (D.a:ℝ) →
      ∀ x, Price D.F K n p 0 x → Vanish x z (count s K) → ∃ y,
        Price D.F K n q r y ∧ Vanish (x-y) w (count t K)) :
    D.cut p (atX z) s ≤ D.cut p (atX w) t ⊔ roomCut D.c D.F p q := by
  refine le_of_in fun I b hb => ?_
  obtain ⟨x,hx,rfl⟩ := Canvas.read_surj (C := D.canvas) (P := family) (a := D.widths) hp b
  refine in_split (D := D) (t := t) (s := r) (z := w) hp hx hq hqp
    (fun _ _ => True) (fun y hy _ => (in_roomCut hp hq hqp (hy.mono hqp)).mpr
      ⟨_, by simp, hy⟩) ?_
  filter_upwards [(in_atX (z := z) hp hx).mp hb, BB.pairs_exact D.c hx hp,
    (pairs_tendsto D.σ I).eventually (D.ord_eventually.and (D.u.tendsto_factorial.eventually h))]
    with i hz hi ⟨hi₁,hi₂⟩
  obtain ⟨f,hf,hf'⟩ := lift_exact (D := D) hi
  rw [← hf] at hz
  obtain ⟨y,hy,hy₁⟩ := hi₂ _ hi₁ f hf' ((vanish_map_iff (val D.F)).mp hz)
  refine ⟨_,hy,trivial,?_⟩
  rw [← hf,← Polynomial.map_sub]
  exact (vanish_map_iff (val D.F)).mpr hy₁

private lemma split_of_in (hp : p.Valid D.F) (hx : BB D.σ D.F p x)
    {z w : D.F} {s t : ℝ} (h : In (D.read p I x) (D.cut p (atX z) s ⊔ D.cut p (atX w) t)) :
    ∀ᶠ r in pairs D.σ I, ∀ f, f.map (val D.F) = poly (delta x r) → ∃ g,
      D.Paid r.n p 0 g ∧ Vanish (f-g) z (count s r.n.factorial) ∧ Vanish g w (count t r.n.factorial) := by
  obtain ⟨a,b,ha,hb,h⟩ := in_sup.mp h
  obtain ⟨y,hy,rfl⟩ := Canvas.read_surj hp b
  have sub : D.read p I (x-y) = a := by
    rw [← add_left_inj (D.read p I y), h]
    have eq := Canvas.read_add (C := D.canvas) (P := family) (a := D.widths) hp (hx.sub hy) hy
    rw [sub_add_cancel] at eq
    exact eq.symm
  rw [← sub] at ha
  filter_upwards [(in_atX hp (hx.sub hy)).mp ha,(in_atX hp hy).mp hb,
    BB.pairs_exact D.c hy hp] with r hr₁ hr₂ hr f hf
  obtain ⟨g,hg,hg'⟩ := lift_exact (D := D) hr
  refine ⟨_, hg', (vanish_map_iff (val D.F)).mp ?_, (vanish_map_iff (val D.F)).mp ?_⟩
  · rw [Polynomial.map_sub, hf,hg, ← poly_sub]
    rwa [delta_sub] at hr₁
  · rwa [hg]

lemma splits_drop (hp : p.Valid D.F) (hq : q.Valid D.F) (hqp : q ≤ p)
    {ι : Type*} (S : Finset ι) (z w : ι → D.F) (s t : ℝ)
    {X : Subobject (D.obj p)}
    (hX : ∀ i ∈ S, X ≤ D.cut p (atX (z i)) s ⊔ D.cut p (atX (w i)) t)
    (h : ∀ᶠ K : ℕ in atTop, ∀ n : ℕ, (n:ℝ) = K * (D.a:ℝ) →
      ∀ x, Price D.F K n p 0 x →
      (∀ i ∈ S, ∃ y, Price D.F K n p 0 y ∧ Vanish (x-y) (z i) (count s K) ∧
        Vanish y (w i) (count t K)) →
      Price D.F K n q 0 x) :
    X ≤ roomCut D.c D.F p q := by
  refine le_of_in fun I b hb => ?_
  obtain ⟨x,hx,rfl⟩ := Canvas.read_surj (C := D.canvas) (P := family) (a := D.widths) hp b
  refine (in_roomCut_exact hp hq hqp hx).mpr ?_
  filter_upwards [BB.pairs_exact D.c hx hp, (eventually_all_finset S).mpr
    (fun i hi => split_of_in hp hx (hb.mono (hX _ hi))),
    (pairs_tendsto D.σ I).eventually (D.ord_eventually.and (D.u.tendsto_factorial.eventually h))]
    with r hr hr' ⟨hr₁,hr₂⟩
  obtain ⟨f,hf,hf'⟩ := lift_exact (D := D) hr
  exact paid_exact hq hf (hr₂ _ hr₁ f hf' (fun _ hi => hr' _ hi f hf))

end BSD.P2.Collision.Desk

end OAI.NumberTheory.BirchSwinnertonDyer
