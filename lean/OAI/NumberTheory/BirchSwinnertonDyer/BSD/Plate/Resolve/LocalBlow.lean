module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve.Coordinates

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve

/-! Stalk criterion at a blowup point. The universal property, used on
thickenings, already gives smoothness, lifting of vector fields and the
normal crossings rules. -/

open IsLocalRing

variable {k R S T : Type} [Field k] [CommRing R] [CommRing S] [CommRing T]
    [Algebra k R] [Algebra k S] [Algebra k T] {I : Ideal R}
    {p : R →ₐ[k] S} {e : S}

structure LocalBlow (I : Ideal R) (p : R →ₐ[k] S) (e : S) : Prop where
  exc : I.map p = Ideal.span {e}
  reg : IsRegular e
  lift {T : Type} [CommRing T] [Algebra k T] [IsLocalRing T]
      (q : T →ₐ[k] S) (sur : Function.Surjective q) (u : R →ₐ[k] T)
      (w : q.comp u = p) (cart : Cart (I.map u)) :
    ∃ s : S →ₐ[k] T, q.comp s = AlgHom.id _ _ ∧ s.comp p = u

/-- Lift a map of pairs over a nilpotent step. -/
lemma Clean.lift [Fine k R] (h : Clean k I) (q : T →ₐ[k] S)
    (sur : Function.Surjective q)
    (zero : (ker q)^2 = ⊥)
    (J : Ideal T) (le : I.map p ≤ J.map q) :
    ∃ u : R →ₐ[k] T, q.comp u = p ∧ I.map u ≤ J := by
  obtain ⟨w,rfl⟩ : ∃ w : R →ₐ[k] T, q.comp w = p :=
    ⟨_, Algebra.FormallySmooth.comp_liftOfSurjective p q sur ⟨2,zero⟩⟩
  have le' : I.map w ≤ J ⊔ ker q := by
    rw [← Ideal.map_mapₐ, Ideal.map_le_iff_le_comap,
      Ideal.comap_map_of_surjective q sur] at le
    exact le
  have low : (I^2).map w ≤ J := by
    rw [Ideal.map_pow]
    refine (Ideal.pow_right_mono le' 2).trans ?_
    rw [sq, Ideal.sup_mul,sup_le_iff,Ideal.mul_sup (ker q),← sq,zero,sup_bot_eq]
    exact ⟨_root_.Ideal.mul_le_left,_root_.Ideal.mul_le_right⟩
  obtain ⟨d,e⟩ := h
  obtain ⟨t⟩ : Nonempty (Table k R) := Table.nonempty
  choose a ha b hb eq using fun i =>
    Submodule.mem_sup.mp (le' (Ideal.mem_map_of_mem w (e.mem (t.f i))))
  let D (c : t.I → T) : Along w := ∑ i, c i • (show Along w from (t.vf i).post w)

  have eqn : D a + D b = (show Along w from d.post w) :=
    calc
      _ = D (fun i => a i + b i) := by simp [D,add_smul,Finset.sum_add_distrib]
      _ = _ := by rw [funext eq]; exact t.generate (show Along w from d.post w)
  have bker (x) : D b x ∈ ker q := by
    unfold D
    rw [Along.sum_apply]
    exact sum_mem fun i _ => Ideal.mul_mem_right _ _ (hb i)
  refine ⟨(D b).minus (fun x y => ?_), AlgHom.ext (fun x => ?_),
    Ideal.map_le_iff_le_comap.mpr (fun x hx => ?_)⟩
  · have := Ideal.mul_mem_mul (bker x) (bker y)
    rwa [← sq,zero,Ideal.mem_bot] at this
  · rw [AlgHom.comp_apply,Along.minus_apply,map_sub,show q (D b x) = 0 from bker x,sub_zero]
    rfl
  · have z := low (Ideal.mem_map_of_mem w (e.eqn hx))
    rw [map_sub] at z
    rw [Ideal.mem_comap,Along.minus_apply]
    have del : D a x + D b x = w (d x) := congrArg (· x) eqn
    rw [← del,sub_add_eq_sub_sub_swap] at z
    refine (J.sub_mem_iff_left ?_).mp z
    unfold D
    rw [Along.sum_apply]
    exact sum_mem fun i _ => Ideal.mul_mem_right _ _ (ha i)

namespace LocalBlow

variable [IsLocalRing S]

lemma through [IsLocalRing T] (h : LocalBlow I p e)
    (q : T →ₐ[k] S) (sur : Function.Surjective q)
    (u : R →ₐ[k] T) (w : q.comp u = p) (t : T) (v : q t = e)
    (r : IsRegular t) (le : I.map u ≤ Ideal.span {t}) :
    ∃ s : S →ₐ[k] T, q.comp s = AlgHom.id _ _ ∧ s.comp p = u ∧ t ∣ s e := by
  have eq : I.map u = Ideal.span {t} := by
    have m : e ∈ (I.map u).map q := by
      rw [Ideal.map_mapₐ,w,h.exc]
      exact Ideal.mem_span_singleton_self _
    obtain ⟨x,m,g⟩ := (Ideal.mem_map_iff_of_surjective q sur).mp m
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp (le m)
    rw [map_mul, v] at g
    have : IsLocalHom q := ⟨(IsLocalHom.of_surjective q.toRingHom sur).1⟩
    have unit : IsUnit a := (isUnit_map_iff q a).mp
      (by rw [h.reg.left (g.trans (mul_one e).symm)]; exact isUnit_one)
    exact le.antisymm ((Ideal.span_le.trans Set.singleton_subset_iff).mpr
      ((Ideal.unit_mul_mem_iff_mem _ unit).mp (by rwa [mul_comm])))
  obtain ⟨s,b,c⟩ := h.lift q sur u w ⟨_,eq,r⟩
  rw [← c,← Ideal.map_mapₐ,h.exc,Ideal.map_span,Set.image_singleton] at le
  exact ⟨s,b,c,Ideal.span_singleton_le_span_singleton.mp le⟩

lemma section_lift [IsLocalRing T] [Fine k R]
    (h : LocalBlow I p e) (c : Clean k I)
    (q : T →ₐ[k] S) (sur : Function.Surjective q) (zero : (ker q)^2 = ⊥)
    (t : T) (v : q t = e) (r : IsRegular t) :
    ∃ s : S →ₐ[k] T, q.comp s = AlgHom.id _ _ ∧ t ∣ s e := by
  obtain ⟨u,w,le⟩ := c.lift (p:=p) q sur zero (Ideal.span {t})
    (by rw [h.exc,Ideal.map_span,Set.image_singleton,v])
  obtain ⟨s,a,-,b⟩ := h.through q sur u w t v r le
  exact ⟨s,a,b⟩

omit [Algebra k S] [IsLocalRing S] in
lemma dual_regular (x : DualNumber S) (h : IsRegular x.fst) : IsRegular x := by
  rw [Commute.isRegular_iff (fun _ => mul_comm ..)]
  intro a b eq
  have g : a.fst = b.fst := h.left (congrArg TrivSqZeroExt.fst eq)
  have := congrArg TrivSqZeroExt.snd eq
  simp [g] at this
  exact TrivSqZeroExt.ext g (h.left this)

lemma moving [Fine k R] (h : LocalBlow I p e) (c : Clean k I)
    (ne : e ∈ maximalIdeal S) :
    ∃ d : VF k S, IsUnit (d e) := by
  have := dual_local (S:=S)
  obtain ⟨s,a,y,g⟩ := h.section_lift c (forget k S) (fun x => ⟨⟨x,0⟩,rfl⟩)
    (by
      rw [sq]
      exact bot_unique (Ideal.mul_le.mpr (fun _ hx _ hy => Common.SplitSq.sq_proj hx hy)))
    ⟨e,1⟩ rfl (dual_regular _ h.reg)
  have fst (x) : (s x).fst = x := AlgHom.congr_fun a x
  have one : y.fst = 1 := h.reg.left
    ((congrArg TrivSqZeroExt.fst g.symm).trans ((fst e).trans (mul_one e).symm))
  refine ⟨Along.ofDual s (p:=AlgHom.id _ _) fst, ?_⟩
  change IsUnit (s e).snd
  rw [g, TrivSqZeroExt.snd_mul,one]
  simp
  exact notMem_maximalIdeal.mp (by
    rw [Submodule.add_mem_iff_right _ (Ideal.mul_mem_right _ _ ne)]
    exact notMem_maximalIdeal.mpr isUnit_one)

lemma tangent (h : LocalBlow I p e) (d : Along p)
    (hd : ∀ x ∈ I, e ∣ d x) :
    ∃ g : VF k S, (∀ x, g (p x) = d x) ∧ e ∣ g e := by
  have := dual_local (S:=S)
  obtain ⟨s,a,b,y,u⟩ := h.through (forget k S) (fun x => ⟨⟨x,0⟩,rfl⟩)
    d.dual rfl ⟨e,0⟩ rfl (dual_regular _ h.reg) (by

      refine Ideal.map_le_iff_le_comap.mpr (fun x hx => ?_)
      obtain ⟨z,w⟩ := Ideal.mem_span_singleton.mp (h.exc.le (Ideal.mem_map_of_mem _ hx))
      obtain ⟨v,r⟩ := hd x hx
      exact Ideal.mem_comap.mpr (Ideal.mem_span_singleton.mpr
        ⟨⟨z,v⟩,TrivSqZeroExt.ext w (r.trans (by simp))⟩))
  refine ⟨Along.ofDual s (p:=AlgHom.id _ _) (AlgHom.congr_fun a),
    fun x => congrArg TrivSqZeroExt.snd (AlgHom.congr_fun b x), ?_⟩
  change e ∣ (s e).snd
  rw [u]; simp

end LocalBlow

lemma regular_der [IsLocalRing S] [IsNoetherianRing S] [CharZero k]
    (d : VF k S) (unit : IsUnit (d e)) : IsRegular e := by
  by_cases h : IsUnit e
  · exact h.isRegular
  suffices ∀ x, e*x=0 → x=0 by
    rw [Commute.isRegular_iff (fun _ => mul_comm ..)]
    exact fun _ _ g => sub_eq_zero.mp (this _ (by rw [mul_sub]; exact sub_eq_zero.mpr g))
  intro x hx
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing (Ideal.span {e})
    (by rwa [Ne,Ideal.span_singleton_eq_top])]
  simp only [Ideal.mem_iInf,Ideal.span_singleton_pow]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp ih
    rw [← mul_assoc,← pow_succ'] at hx
    replace hx := congrArg d hx
    rw [d.mul,d.pow,map_zero] at hx
    have u : IsUnit (n+1 : S) := by
      simpa using (isUnit_iff_ne_zero.mpr (show (n+1 : k) ≠ 0 by
        exact_mod_cast Nat.succ_ne_zero n)).map (algebraMap k S)
    refine ((Ideal.unit_mul_mem_iff_mem _ (u.mul unit))).mp ?_
    rw [show (_ * _) * (e ^ n * y) = y * ((n+1:S)*e^n*d e) by ring]
    simp only [AlgHom.id_apply] at hx
    rw [eq_neg_of_add_eq_zero_right hx]
    exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))

private lemma square_vf [Fine k T]
    (q : T →ₐ[k] S) (sur : Function.Surjective q) (d : VF k S) :
    ∃ g : VF k (T ⧸ (ker q)^2), ∀ x, q.kerSquareLift (g x) = d (q.kerSquareLift x) := by
  obtain ⟨w,r⟩ := Along.lift sur (AlgHom.id _ _) (d.pre q)
  change ∀ x, q (w x) = d (q x) at r
  have low (x) (hx : x ∈ ker q) : w x ∈ ker q := by
    change q (w x) = 0
    rw [r, show q x = 0 from hx,map_zero]
  let j := Ideal.Quotient.mkₐ k ((ker q)^2)
  have m : Function.Surjective j := Ideal.Quotient.mkₐ_surjective _ _
  obtain ⟨g,h⟩ := Along.desc m (v:=AlgHom.id _ _) (w.post j) (by
    intro x hx
    replace hx := Ideal.Quotient.eq_zero_iff_mem.mp hx
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    rw [sq] at hx ⊢
    refine Submodule.smul_induction_on hx (fun x hx y hy => ?_) (fun _ _ a b => ?_)
    · rw [smul_eq_mul,w.lin_apply,w.mul]
      exact add_mem (Ideal.mul_mem_mul hx (low y hy)) (Ideal.mul_mem_mul hy (low x hx))
    · rw [map_add]; exact add_mem a b)
  refine ⟨g,fun y => ?_⟩
  obtain ⟨x,rfl⟩ := m y
  rw [h]; exact r x

lemma LocalBlow.smooth [Fine k R] [Fine k T] [IsLocalRing T] [IsLocalRing S] [CharZero k]
    (h : LocalBlow I p e) (c : Clean k I)
    (q : T →ₐ[k] S) (sur : Function.Surjective q) : Algebra.FormallySmooth k S := by
  rw [Algebra.FormallySmooth.iff_split_surjection q sur]
  let J := (ker q)^2
  let j := Ideal.Quotient.mkₐ k J
  have m : Function.Surjective j := Ideal.Quotient.mkₐ_surjective _ _
  let g : (T ⧸ J) →ₐ[k] S := q.kerSquareLift
  have onto : Function.Surjective g := by
    intro y
    obtain ⟨x,rfl⟩ := sur y
    exact ⟨j x,rfl⟩
  have : Nontrivial (T ⧸ J) := onto.nontrivial
  have := IsLocalHom.of_surjective j.toRingHom m
  have := IsLocalRing.of_surjective j.toRingHom m
  have : IsLocalHom g := ⟨(IsLocalHom.of_surjective g.toRingHom onto).1⟩
  have zero : (ker g)^2 = ⊥ := by
    rw [sq]
    refine bot_unique (Ideal.mul_le.mpr (fun x hx y hy => ?_))
    obtain ⟨x,rfl⟩ := m x
    obtain ⟨y,rfl⟩ := m y
    rw [Ideal.mem_bot,← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by unfold J; rw [sq]; exact Ideal.mul_mem_mul hx hy)
  obtain ⟨t,ht⟩ := onto e
  refine (h.section_lift c g onto zero t ht ?_).imp (fun _ => And.left)

  by_cases u : IsUnit e
  · exact ((isUnit_map_iff g t).mp (by rwa [ht])).isRegular
  have := noeth (R:=T) k
  obtain ⟨d,v⟩ := h.moving c u
  obtain ⟨w,r⟩ := square_vf q sur d
  apply regular_der w
  exact (isUnit_map_iff g _).mp (by rw [show _ = _ from r t,ht]; exact v)

/-- Differential lifting after exceptional factor. -/
structure CarRide (p : R →ₐ[k] S) (e : S) (d : VF k R) (w : VF k S) : Prop where
  eqn (x) : w (p x) = e * p (d x)
  dvd : e ∣ w e

structure Carries (p : R →ₐ[k] S) (e : S) : Prop where
  reg : IsRegular e
  lift (d : VF k R) : ∃ w : VF k S, CarRide p e d w

lemma LocalBlow.carries [IsLocalRing S] (h : LocalBlow I p e) : Carries p e := by
  refine ⟨h.reg,fun d => ?_⟩
  obtain ⟨w,r,u⟩ := h.tangent (show Along p from e • d.post p)
    (fun _ _ => dvd_mul_right ..)
  exact ⟨w,r,u⟩

lemma Carries.one (sur : Function.Bijective p) : Carries p 1 := by
  refine ⟨isUnit_one.isRegular,fun d => ?_⟩
  obtain ⟨w,r⟩ := Along.desc sur.2 (v:=AlgHom.id _ _) (d.post p)
    (fun x hx => by
      have := sur.1 (hx.trans (map_zero p).symm)
      subst x; exact map_zero _)
  exact ⟨w,fun x => (r x).trans (one_mul _).symm,one_dvd _⟩

lemma CarRide.comp {q : S →ₐ[k] T} {f : T} {d : VF k R} {w : VF k S} {v : VF k T}
    (a : CarRide p e d w) (b : CarRide q f w v) :
    CarRide (q.comp p) (q e * f) d v := by
  refine ⟨fun x => by simp [b.eqn,a.eqn]; ring,?_⟩

  obtain ⟨x,h⟩ := a.dvd
  obtain ⟨y,j⟩ := b.dvd
  exact ⟨y + f * q x, by simp [v.mul,b.eqn,h,j]; ring⟩

lemma Carries.injective [IsLocalRing R] [Nontrivial S] [CharZero k] [Fine k R]
    (c : Carries p e) : Function.Injective p := by
  have := noeth (R:=R) k
  rw [RingHom.injective_iff_ker_eq_bot, ← vord_top,ENat.eq_top_iff_forall_ge]
  simp only [le_vord]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx
    refine (clean_max k).high (le_maximalIdeal (RingHom.ker_ne_top _) hx) (fun d => ih ?_)
    obtain ⟨w,h⟩ := c.lift d
    exact RingHom.mem_ker.mpr (c.reg.left (by
      dsimp; rw [← h.eqn, RingHom.mem_ker.mp hx,map_zero,mul_zero]))

lemma Carries.map_reg [IsLocalRing R] [IsLocalRing S] [CharZero k] [Fine k R] [Fine k S]
    (c : Carries p e) {x : R} (h : IsRegular x) : IsRegular (p x) := by
  have : IsDomain S := domain k
  exact (isRegular_iff_ne_zero.mpr ((map_ne_zero_iff p c.injective).mpr h.ne_zero))

lemma Carries.comp [IsLocalRing S] [IsLocalRing T] [CharZero k] [Fine k S] [Fine k T]
    {q : S →ₐ[k] T} {f : T}
    (a : Carries p e) (b : Carries q f) : Carries (q.comp p) (q e * f) := by
  refine ⟨(b.map_reg a.reg).mul b.reg,fun d => ?_⟩
  obtain ⟨w,r⟩ := a.lift d
  exact (b.lift w).imp fun _ => r.comp

def Transforms (p : R →ₐ[k] S) (e : S) (n : ℕ) (I : Ideal R) (J : Ideal S) : Prop :=
  I.map p = J * Ideal.span {e^n}

namespace Transforms

variable {J : Ideal S} {n : ℕ}

lemma of (a : Transforms p e n I J) {x} (hx : x ∈ I) :
    ∃ y ∈ J, y * e^n = p x :=
  Ideal.mem_mul_span_singleton.mp (a.le (Ideal.mem_map_of_mem _ hx))

lemma span (a : Transforms p e n I J) (r : IsRegular e) :
    J = Ideal.span {y | ∃ x ∈ I, y * e^n = p x} := by
  have c : Cart (Ideal.span {e^n}) := ⟨_,rfl,r.pow _⟩
  rw [← c.cancel_eq, ← a]
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr (fun x hx => ?_))
    (le_col.mp (Ideal.span_le.mpr ?_))
  · obtain ⟨y,_,eq⟩ := a.of hx
    exact Ideal.mem_comap.mpr (Ideal.mem_mul_span_singleton.mpr
      ⟨_, Ideal.subset_span ⟨x,hx,eq⟩,eq⟩)
  · rintro y ⟨x,hx,eq⟩
    exact col_span.mpr (eq.symm ▸ Ideal.mem_map_of_mem _ hx)

lemma map_le (a : Transforms p e n I J) : I.map p ≤ J :=
  a.le.trans _root_.Ideal.mul_le_left

lemma proper (a : Transforms p e n I J) (h : J ≠ ⊤) : I ≠ ⊤ :=
  fun z => ne_top_of_le_ne_top h a.map_le (by rw [z,Ideal.map_top])

lemma principal (a : Transforms p e n I J) (r : IsRegular e) (h : Principal I) :
    Principal J := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨y,_,w⟩ := a.of (Ideal.mem_span_singleton_self x)
  have c : Cart (Ideal.span {e^n}) := ⟨_,rfl,r.pow _⟩
  exact ⟨y,c.cancel_eq.mp (by rw [← a,Ideal.map_span,Set.image_singleton,
    Ideal.span_singleton_mul_span_singleton,w])⟩

end Transforms

namespace CarRide

variable {d : VF k R} {w : VF k S} {n : ℕ}

lemma deriv (c : CarRide p e d w) (r : IsRegular e)
    {x y} (a : y * e^(n+1) = p x) :
    ∃ u, (w y + y * u) * e^n = p (d x) := by
  obtain ⟨z,b⟩ := c.dvd
  refine ⟨(n+1)*z, r.left ?_⟩
  dsimp
  rw [← c.eqn,← a,w.mul,w.pow,b]
  simp only [AlgHom.id_apply]
  ring

lemma blind [IsLocalRing R] [IsLocalRing S] [IsLocalHom p]
    (c : CarRide p e d w) (r : IsRegular e)
    {J} (a : Transforms p e 1 I J) (ne : J ≠ ⊤) :
    Blind w J ↔ Blind d I := by
  have eq (x y) (hx : x ∈ I) (b : y * e^(0+1) = p x) :
      w y ∈ maximalIdeal S ↔ d x ∈ maximalIdeal R := by
    have mem : y ∈ J := by
      rw [a.span r]
      exact Ideal.subset_span ⟨x,hx,b⟩
    obtain ⟨u,h⟩ := c.deriv r b
    rw [← map_mem_max p,← h,pow_zero,mul_one,
      Submodule.add_mem_iff_left _ (Ideal.mul_mem_right u _ (le_maximalIdeal ne mem))]
  constructor
  · intro h x hx
    obtain ⟨y,m,b⟩ := a.of hx
    exact (eq x y hx b).mp (h y m)
  · intro h
    rw [Blind.span ne (a.span r)]
    rintro y ⟨x,hx,b⟩
    exact (eq x y hx b).mpr (h x hx)

end CarRide

section
variable [IsLocalRing R] [IsLocalRing S] [IsLocalHom p]
    {ι : Type} {W : ι → Ideal R} {V : ι → Ideal S} {u tag : Set ι}

lemma Carries.axes (c : Carries p e) (h : Axes k ⊥ W u)
    (r : ∀ i ∈ u, Transforms p e 1 (W i) (V i)) : Axes k ⊥ V u := by
  intro s hs ne
  obtain ⟨i,hi,d,-,x,b⟩ := h s
    (fun i hi => ⟨(hs i hi).1,(r i (hs i hi).1).proper (hs i hi).2⟩) ne
  obtain ⟨w,g⟩ := c.lift d
  have eq (i) (hi : i ∈ s) := g.blind c.reg (r i (hs i hi).1) (hs i hi).2
  exact ⟨i,hi,w,.bot _,mt (eq i hi).mp x,fun j hj n => (eq j hj).mpr (b j hj n)⟩

lemma LocalBlow.axes [Fine k R] (b : LocalBlow I p e) (c : Clean k I)
    (a : Axes k ⊥ W u)
    (center : I ≠ ⊤ → Axes k I W (u \ tag))
    (strict : ∀ i ∈ u, i ∈ tag → Transforms p e 1 (W i) (V i))
    (total : ∀ i ∈ u, i ∉ tag → (W i).map p = V i)
    {l : ι} (eq : V l = Ideal.span {e}) :
    Axes k ⊥ V (insert l u) := by

  by_cases unit : IsUnit e
  · have he : Ideal.span {e} = 1 := by rwa [Ideal.one_eq_top,Ideal.span_singleton_eq_top]
    apply Axes.select (b.carries.axes (V:=V) a (fun i hi => by
      by_cases g : i ∈ tag
      · exact strict i hi g
      · rw [Transforms,total i hi g,pow_one,he,mul_one]))
    rintro i (rfl|h) n
    · exact (n (by rw [eq,he,Ideal.one_eq_top])).elim
    · exact ⟨h,rfl⟩
  have em : e ∈ maximalIdeal S := unit
  have ne : V l ≠ ⊤ := by rwa [eq,Ne,Ideal.span_singleton_eq_top]
  have m : I ≠ ⊤ := fun h => ne (by rw [eq,← b.exc,h,Ideal.map_top])
  have log (w : VF k S) (h : e ∣ w e) : Blind w (V l) := by
    rw [Blind.gen ne eq]
    obtain ⟨r,h⟩ := h
    rw [h]; exact Ideal.mul_mem_right _ _ em
  intro s hs hn
  let t := s ∩ u
  by_cases g : (t ∩ tag).Nonempty
  · obtain ⟨i,hi,d,-,x,y⟩ := a (t ∩ tag) (fun i hi =>
      ⟨hi.1.2,(strict i hi.1.2 hi.2).proper (hs i hi.1.1).2⟩) g
    obtain ⟨w,r⟩ := b.carries.lift d
    have f (j) (hj : j ∈ t ∩ tag) :=
      r.blind b.reg (strict j hj.1.2 hj.2) (hs j hj.1.1).2

    refine ⟨i,hi.1.1,w,.bot _,mt (f i hi).mp x,fun j hj ji => ?_⟩
    rcases (hs j hj).1 with rfl|u
    · exact log w r.dvd
    by_cases v : j ∈ tag
    · exact (f j ⟨⟨hj,u⟩,v⟩).mpr (y j ⟨⟨hj,u⟩,v⟩ ji)
    · rw [Blind.span (hs j hj).2 (show V j = Ideal.span (p '' W j) from (total j u v).symm)]
      rintro _ ⟨z,_,rfl⟩
      rw [r.eqn]
      exact Ideal.mul_mem_right _ _ em
  have rem (j) (hj : j ∈ t) : j ∉ tag := fun v => g ⟨j,hj,v⟩
  have eqn (j) (hj : j ∈ t) := total j hj.2 (rem j hj)
  have thru (j) (hj : j ∈ t) : W j ≠ ⊤ := by
    rw [← map_ne p,eqn j hj]; exact (hs j hj.1).2
  by_cases g : t.Nonempty
  · obtain ⟨i,hi,d,bld,x,y⟩ := center m t (fun j hj =>
      ⟨⟨hj.2,rem j hj⟩,thru j hj⟩) g
    obtain ⟨v,pr,equiv⟩ := bld.improve m c
    obtain ⟨w,r,z⟩ := b.tangent (show Along p from v.post p)
      (fun a ha => Ideal.mem_span_singleton.mp (b.exc.le (Ideal.mem_map_of_mem _ (pr a ha))))
    have f (j) (hj : j ∈ t) : Blind w (V j) ↔ Blind d (W j) := by
      rw [← eqn j hj]
      exact (Blind.map p (d:=v) r (thru j hj)).trans (equiv _)

    refine ⟨i,hi.1,w,.bot _,mt (f i hi).mp x,fun j hj ji => ?_⟩
    rcases (hs j hj).1 with rfl|u
    · exact log _ z
    · exact (f j ⟨hj,u⟩).mpr (y j ⟨hj,u⟩ ji)
  have all (i) (hi : i ∈ s) : i = l :=
    (hs i hi).1.resolve_right (fun v => g ⟨i,hi,v⟩)
  obtain ⟨w,h⟩ := b.moving c em
  obtain ⟨i,hi⟩ := hn
  exact ⟨l,all i hi ▸ hi,w,.bot _, by rw [Blind.gen ne eq]; exact notMem_maximalIdeal.mpr h,
    fun j hj n => (n (all j hj)).elim⟩

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve
