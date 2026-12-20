module
public import OAI.NumberTheory.BSD.AG.Curve.PointDiv
import OAI.NumberTheory.BSD.AG.Curve.LocalDiv
import OAI.NumberTheory.BSD.AG.Curve.Chart

/-!
# Graphs as Cartier divisors

Existence: local equations are coordinate differences in a chart.
Regular-element test: any equation of the graph divides the
difference in u-coordinates within a chart. Multiplication by
the latter has cancellation on regular functions, tested after
pullback over the base component of our test point; here we use
the affine chart calculation (free over the polynomial ring in u).

This suffices over affine bases via LocalDiv. Then we glue over
plots on the base for the general Cartier criterion.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits.EC (Geo)
open scoped Ring

namespace Model

open LocalDiv Filter Topology

variable {S T : Space} {A B : Type} [CommRing A] [CommRing B] {R : LR}
variable {E : Geo} (m : Model E) {r : Bool}

/-! ## Divided differences -/

section

variable {K H : Type*} [CommRing K] [CommRing H]

def dd (E : Geo) (r : Bool) (a b : K) : K :=
  match r with
  | false => a^2+a*b+b^2+E.a
  | true => 1 + E.a*(a^2+a*b+b^2) + E.b*((a+b)*(a^2+b^2))

theorem map_dd (f : K →+* H) (E : Geo) (r : Bool) (a b : K) :
    f (dd E r a b) = dd E r (f a) (f b) := by cases r <;> simp [dd]

theorem dd_mul (E : Geo) (r : Bool) (a b : K) :
    dd E r a b * (a-b) = Air.curve E r a - Air.curve E r b := by
  cases r <;> simp only [dd, Air.curve] <;> ring

end

theorem reg_dd (p : Point S) (E : Geo) (r : Bool) {a b : Val S}
    (ha : RegAt p a) (hb : RegAt p b) : RegAt p (dd E r a b) := by
  rw [show dd E r a b = (regAtRing p).subtype (dd E r ⟨a,ha⟩ ⟨b,hb⟩)
      by rw [map_dd]; rfl]
  exact (dd E r (⟨a,ha⟩ : regAtRing p) ⟨b,hb⟩).prop

section
open IsLocalRing

theorem res_zero {a : A} [IsLocalRing A] :
    ¬IsUnit a ↔ residue A a = 0 := by
  rw [← isUnit_map_iff (residue A), isUnit_iff_ne_zero, not_not]

theorem nonsing [Nontrivial A] [Smooth E A] (u : A)
    (hu : Air.curve E false u = 0) (hd : dd E false u u = 0) : False := by
  simp only [Air.curve, dd] at hu hd
  have ea : (E.a : A) = -3*u^2 := by linear_combination hd
  rw [ea] at hu
  have eb : (E.b : A) = 2*u^3 := by linear_combination hu
  apply (Smooth.isUnit_disc E A).ne_zero
  rw [ea, eb]
  ring

theorem branches [IsLocalRing A] [Smooth E A] {a b v w : A}
    (hv : v^2 = Air.curve E r a) (hr : r = true → ¬IsUnit a) :
    (IsUnit (a-b) ∨ IsUnit (v+w)) ∨ (IsUnit (v-w) ∨ IsUnit (dd E r a b)) := by
  by_contra! h
  simp only [res_zero, map_sub, map_add, map_dd, sub_eq_zero] at h
  obtain ⟨⟨hab,hs⟩,hd,he⟩ := h
  rw [← hab] at he
  have := Smooth.map E (residue A)
  rw [← hd] at hs
  have vz : residue A v = 0 := (Smooth.two E _).mul_right_eq_zero.mp (by rwa [two_mul])
  cases r
  · exact nonsing _ (by rw [← Air.map_curve, ← hv, map_pow, vz]; simp) he
  · rw [res_zero.mp (hr rfl)] at he
    simp [dd] at he

end

/-! ## Local equations -/

section

variable {p : Point S} {f g : Hom S m.C}

theorem eventually_in (hf : m.In r (f p.x)) : ∀ᶠ q in 𝓝 p, m.In r (f q.x) :=
  ((m.graph f).pre (m.chart _ r)).2.mem_nhds hf

theorem regAt_uv (hf : m.In r (f p.x)) :
    RegAt p (f.val (m.u r)) ∧ RegAt p (f.val (m.v r)) := by
  let U := (m.graph f).pre (m.chart _ r)
  obtain ⟨hu,hv⟩ := m.reg_uv (r := r) (f.comp U.incl) (fun q => q.x.2)
  exact ⟨⟨U,hf,hu⟩,⟨U,hf,hv⟩⟩

theorem mixed (hf : m.In false (f p.x)) (hg : ¬m.In false (g p.x)) :
    ∀ᶠ q in 𝓝 p, f q.x ≠ g q.x := by
  have hd := (((m.pull_z f).pow 2).mul (m.pull_x g)).sub
    ((m.pull_x f).mul ((m.pull_z g).pow 2))
  have h₁ : IsUnit (m.z (f p.x) ^ 2 * m.x (g p.x)) :=
    (((m.in_false _).mp hf).pow _).mul ((m.cover _).resolve_left hg)
  have h₂ : ¬IsUnit (m.x (f p.x) * m.z (g p.x) ^ 2) :=
    fun h => hg ((isUnit_pow_iff (by decide : 2 ≠ 0)).mp (isUnit_of_mul_isUnit_right h))
  have aux {a b : p.R} (ha : IsUnit a) (hb : ¬IsUnit b) : IsUnit (a-b) :=
    (IsLocalRing.isUnit_or_isUnit_of_isUnit_add (show IsUnit (a-b+b) by simpa)).resolve_right hb
  filter_upwards [(hd p).eventually_unit (aux h₁ h₂)] with q hq eq
  apply hq.ne_zero
  change m.z (f q.x)^2 * m.x (g q.x) - m.x (f q.x) * m.z (g q.x)^2 = 0
  rw [eq, mul_comm, sub_self]

theorem dichotomy (f g : Hom S m.C) (p : Point S) :
    (∀ᶠ q in 𝓝 p, f q.x ≠ g q.x) ∨
      (∃ r, m.In r (f p.x) ∧ m.In r (g p.x) ∧
        (r = true → ¬IsUnit (m.u r (f p.x)))) := by
  by_cases hf : m.In false (f p.x) <;> by_cases hg : m.In false (g p.x)
  · exact .inr ⟨false,hf,hg,by simp⟩
  · exact .inl (m.mixed hf hg)
  · exact .inl ((m.mixed hg hf).mono fun _ => Ne.symm)
  · have hf' := (m.cover _).resolve_left hf
    exact .inr ⟨true,hf',(m.cover _).resolve_left hg,fun _ => mt (m.overlap hf').mp hf⟩

theorem eqn_miss (he : ∀ᶠ q in 𝓝 p, f q.x ≠ g q.x) :
    ∃ s, Equation (fun q => f q.x = g q.x) p s :=
  ⟨1,.one,he.mono fun _ h => iff_of_false one_ne_zero h⟩

theorem eqn (f g : Hom S m.C) (p : Point S) [Smooth E p.R] :
    ∃ s, Equation (fun q => f q.x = g q.x) p s := by
  rcases m.dichotomy f g p with h|⟨r,hf,hg,hr⟩
  · exact m.eqn_miss h
  obtain ⟨hu,hv⟩ := m.regAt_uv hf
  obtain ⟨hu',hv'⟩ := m.regAt_uv hg
  have diff {s : Val m.C} (hs : RegAt p (f.val s)) (hs' : RegAt p (g.val s)) :
      RegAt p (f.val s - g.val s) := (regAtRing p).sub_mem hs hs'
  have miss {s : Val m.C} (hs : RegAt p (f.val s)) (hs' : RegAt p (g.val s))
      (h : IsUnit (s (f p.x) - s (g p.x))) : ∀ᶠ q in 𝓝 p, f q.x ≠ g q.x :=
    ((diff hs hs').eventually_unit h).mono fun q hq e =>
      hq.ne_zero (sub_eq_zero.mpr (congrArg s.app e))
  rcases branches (b := m.u r (g p.x)) (w := m.v r (g p.x)) (m.curve hf) hr with
    (h|h)|(h|h)
  · exact m.eqn_miss (miss hu hu' h)
  · refine ⟨_,diff hu hu',?_⟩
    filter_upwards [m.eventually_in hf, m.eventually_in hg, (hv.add hv').eventually_unit h]
      with q hf hg hq
    change m.u r (f q.x) - m.u r (g q.x) = 0 ↔ _
    rw [sub_eq_zero]
    refine ⟨fun e => m.ext_chart hf hg e ?_, congrArg _⟩
    change IsUnit (m.v r (f q.x) + m.v r (g q.x)) at hq
    apply sub_eq_zero.mp
    apply hq.mul_right_eq_zero.mp
    rw [← sq_sub_sq, m.curve hf, m.curve hg, e, sub_self]
  · exact m.eqn_miss (miss hv hv' h)
  · refine ⟨_,diff hv hv',?_⟩
    have ed (q : Point S) :
        (dd E r (f.val (m.u r)) (g.val (m.u r))) q.x = dd E r (m.u r (f q.x)) (m.u r (g q.x)) :=
      map_dd (Val.eval q.x) _ _ _ _
    rw [← ed] at h
    filter_upwards [m.eventually_in hf, m.eventually_in hg, (reg_dd p E r hu hu').eventually_unit h]
      with q hf hg hq
    rw [ed] at hq
    change m.v r (f q.x) - m.v r (g q.x) = 0 ↔ _
    rw [sub_eq_zero]
    refine ⟨fun e => m.ext_chart hf hg ?_ e, congrArg _⟩
    apply sub_eq_zero.mp
    apply hq.mul_right_eq_zero.mp
    rw [dd_mul, ← m.curve hf, ← m.curve hg, e, sub_self]

end

/-! ## Cancellation -/

def delta (g : Hom S m.C) (r : Bool) : Val (m.over S) :=
  (Hom.snd _ _).val (m.u r) - (g.comp (Hom.fst _ _)).val (m.u r)

/-- X-coordinate minus constant is a nonzerodivisor
(cf. Air.regular_x). -/
theorem regular_sub [Smooth E A] (r : Bool) (a : A) :
    IsRegular (m.chartU (Spec A) r - algebraMap A _ a) := by
  have hi := (Polynomial.monic_X_sub_C a).isRegular
  have hc : IsLeftRegular (Air.x - algebraMap A (Air E A r) a) := by
    intro s t h
    apply Air.ext
    · apply hi.left; simpa using congrArg Air.re h
    · apply hi.left; simpa using congrArg Air.im h
  rw [← m.coeff_x A r, ← (m.coeff A r).commutes, ← map_sub]
  apply isLeftRegular_iff_isRegular.mp
  intro s t h
  obtain ⟨s,rfl⟩ := (m.coeff_bijective A r).2 s
  obtain ⟨t,rfl⟩ := (m.coeff_bijective A r).2 t
  dsimp only at h
  rw [← map_mul, ← map_mul] at h
  exact congrArg _ (hc ((m.coeff_bijective A r).1 h))

theorem delta_chart [Smooth E A] (g : Hom (Spec A) m.C)
    (hg : ∀ q : Point (Spec A), m.In r (g q.x))
    (p : Point (m.over (Spec A))) (hp : m.In r p.x.2) :
    CancelAt p (m.delta g r) := by
  have := m.affine_chart A r
  obtain ⟨a,ha⟩ := reg_iff.mp (m.reg_uv g hg).1 (Hom.id _)
  refine CancelAt.of_pull (X := (m.chart (Spec A) r).space) (p := ⟨_,p.x,hp⟩)
    (f := (m.chart _ r).incl) ?_
  have e : (m.chart _ r).incl.val (m.delta g r) =
      (m.chartU (Spec A) r - algebraMap A _ a).val :=
    Val.ext _ _ (fun {R} x => congrArg (m.u r x.1.2 - ·) (ha R x.1.1))
  rw [e]
  exact Cancel.affine _ (m.regular_sub r a) _

theorem delta_cancel (g : Hom S m.C) (p : Point (m.over S)) [Smooth E p.R]
    (hp : m.In r p.x.2) (hg : m.In r (g p.x.1)) :
    CancelAt p (m.delta g r) := by
  let f := test p.x.1
  have hd := m.delta_chart (g.comp f) (fun q =>
    ((m.graph g).pre (m.chart _ r)).piece.stable (x := p.x.1) hg q.x)
    (m.totalPt p.x.2) hp
  have e : (m.bc f).point (m.totalPt p.x.2) = p := by simp [Hom.point, f]; rfl
  rw [← e]
  exact CancelAt.of_pull hd

/-! ## Over good affine bases -/

section
variable [Smooth E A]

theorem divAt (p : Point (m.over (Spec A))) : DivAt p := by
  obtain ⟨r,hr⟩ := m.cover_chart p
  have := m.affine_chart A r
  exact DivAt.affine_open _ hr

theorem locus (g : Hom (Spec A) m.C) :
    Locus (fun q : Point (m.over (Spec A)) => q.x.2 = g q.x.1) where
  div := m.divAt
  loc p := by
    have := Smooth.map E p.x.1
    exact m.eqn (Hom.snd _ _) (g.comp (Hom.fst _ _)) p
  regular {p s} h := by
    have := Smooth.map E p.x.1
    suffices ∃ t, CancelAt p t ∧ RegAt p t ∧
        (∀ᶠ q in 𝓝 p, q.x.2 = g q.x.1 → t q.x = 0) by
      obtain ⟨t,hc,ht,hz⟩ := this
      obtain ⟨u,-,eu⟩ := m.divAt p h.reg ht
        ((h.zeros.and hz).mono fun _ hx => hx.2 ∘ hx.1.mp)
      exact hc.dvd (eu.mono fun _ eq => ⟨_,eq⟩)
    rcases m.dichotomy (Hom.snd _ _) (g.comp (Hom.fst _ _)) p with h'|⟨r,hp,hg,_⟩
    · exact ⟨1,.unit isUnit_one,.one,h'.mono fun _ h e => (h e).elim⟩
    · exact ⟨m.delta g r, m.delta_cancel g p hp hg,
        (regAtRing p).sub_mem (m.regAt_uv hp).1 (m.regAt_uv hg).1,
        Eventually.of_forall fun _ e => sub_eq_zero.mpr (congrArg (m.u r).app e)⟩

theorem cartier_affine {g : Hom (Spec A) m.C} {L s} (h : m.PointDiv g L s)
    (n : ℕ) : (n • L).Cartier (s^n) :=
  cartier m.divAt (h.isSection.pow n)
    (((m.locus g).cancel h.isSection (fun _ => h.zeros _)).pow h.isSection n)

end

end Model

/-! ## Descent of Cartier property -/

open Filter Topology

variable {X : Space} {L : Line X} {s : Val X}

/-- Testing regularity of a section on all plots. -/
public theorem section_of_plot
    (h : ∀ ⦃A : Type⦄ [CommRing A] (f : Hom (Spec A) X), (L.pull f).Section (f.val s)) :
    L.Section s := by
  intro p
  obtain ⟨V,hV,ho,hp⟩ := mem_nhds_iff.mp (L.coherence p)
  let U : Open X := ⟨V,ho⟩
  refine ⟨U,hp,reg_iff.mpr ?_⟩
  intro A _ g
  let f := U.incl.comp g
  suffices reg : Reg (f.val (((L.frame p)⁻¹).val * s)) from reg_iff.mp reg (Hom.id _)
  refine reg_iff_regAt.mpr ?_
  intro q
  have h' : RegAt q (f.val (((L.frame (f.point q))⁻¹).val * s)) := by
    rw [map_mul]
    exact h f q
  have k := (hV (show f.point q ∈ V from (g q.x).2)).2.pull.mul h'
  rwa [← map_mul, mul_assoc, Units.mul_inv_cancel_left] at k

variable {ι : Type*} {Y : ι → Space}

/-- A family such that
* Plots factor through some member.
* If a test point lands in two members, there is a common refinement through it.

We can test Cartier on such families, since divisions are compatible
through the refinements by cancellation there. -/
structure TestCover (f : (i : ι) → Hom (Y i) X) : Prop where
  plot {A : Type} [CommRing A] (g : Hom (Spec A) X) : ∃ i a, (f i).comp a = g
  common {R : LR} {i j : ι} (p : Y i R) (q : Y j R) :
    f i p = f j q →
      ∃ k, ∃ r : Y k R, ∃ a b, (f i).comp a = f k ∧ (f j).comp b = f k ∧ a r = p ∧ b r = q

namespace TestCover

variable {f : (i : ι) → Hom (Y i) X} (h : TestCover f)

include h

theorem restrict (U : Open X) : TestCover (fun i => (f i).restrict U) where
  plot g := by
    obtain ⟨i,a,ha⟩ := h.plot (U.incl.comp g)
    refine ⟨i, ((f i).pre U).lift a ?_, Hom.ext _ _ (fun x =>
      Subtype.ext (Hom.congr_app ha x))⟩
    intro p
    change ((f i).comp a).point p ∈ U
    rw [ha]
    exact (g p.x).2
  common {R i j} p q e := by
    obtain ⟨k,r,a,b,ha,hb,ea,eb⟩ := h.common p.val q.val (congrArg Subtype.val e)
    have hr : (⟨R,f k r⟩ : Point X) ∈ U := by
      rw [← ha, Hom.comp_apply, ea]
      exact p.2
    let lift (i : ι) (a : Hom (Y k) (Y i)) (ha : (f i).comp a = f k) :=
      ((f i).pre U).lift (a.comp ((f k).pre U).incl) (by
        intro q
        change ((f i).comp a).point ⟨q.R,q.x.val⟩ ∈ U
        rw [ha]
        exact q.x.2)
    exact ⟨k,⟨r,hr⟩,lift i a ha,lift j b hb,
      Hom.ext _ _ (fun x => Subtype.ext (Hom.congr_app ha x.val)),
      Hom.ext _ _ (fun x => Subtype.ext (Hom.congr_app hb x.val)),
      Subtype.ext ea,Subtype.ext eb⟩

theorem point {R : LR} (x : X R) : ∃ i y, f i y = x := by
  obtain ⟨i,a,ha⟩ := h.plot (test x)
  exact ⟨i,a (.id _),(Hom.congr_app ha _).trans (test_id x)⟩

theorem val_ext {s t : Val X} (eq : ∀ i, (f i).val s = (f i).val t) : s = t :=
  Val.ext _ _ (fun x => by
    obtain ⟨i,y,rfl⟩ := h.point x
    exact congrArg (Val.eval y) (eq i))

theorem sec (hs : ∀ i, (L.pull (f i)).Section ((f i).val s)) : L.Section s := by
  apply section_of_plot
  intro A _ g
  obtain ⟨i,a,rfl⟩ := h.plot g
  exact (hs i).pull a

theorem glue (u : ∀ i, Val (Y i))
    (hu : ∀ i j a, (f i).comp a = f j → a.val (u i) = u j) :
    ∃ v, ∀ i, (f i).val v = u i := by
  choose J p hp using fun q : Point X => h.point q.x
  refine ⟨.ofFun (fun {R} x => u (J ⟨R,x⟩) (p ⟨R,x⟩)), ?_⟩
  refine fun i => Val.ext _ _ ?_
  intro R y
  let q : Point X := ⟨R,f i y⟩
  obtain ⟨k,r,a,b,ha,hb,ea,eb⟩ := h.common (p q) y (hp q)
  change u (J q) (p q) = u i y
  rw [← ea]
  exact (congrArg (Val.eval r) ((hu _ _ _ ha).trans (hu _ _ _ hb).symm)).trans
    (congrArg (u i).app eb)

theorem cuts (hc : ∀ i, (L.pull (f i)).Cuts ((f i).val s)) : L.Cuts s where
  isSection := h.sec (fun i => (hc i).isSection)
  cancel ht hu e := h.val_ext (fun i => (hc i).cancel (ht.pull _) (hu.pull _)
    (by rw [← map_mul, ← map_mul, e]))
  divide {M t} ht hz := by
    choose u hu eu using fun i => (hc i).divide (ht.pull (f i)) (fun _ x => hz (f i x))
    simp only [← Line.sub_pull] at hu
    obtain ⟨v,hv⟩ := h.glue u (by
      intro i j a ha
      have sec : ((M-L).pull (f j)).Section (a.val (u i)) := by
        rw [← ha]
        exact (hu i).pull a
      refine (hc j).cancel sec (hu j) ?_
      rw [← eu j, ← ha]
      change a.val ((f i).val s) * a.val _ = a.val ((f i).val t)
      rw [← map_mul, ← eu])
    exact ⟨v,h.sec (fun i => by rw [hv]; exact hu i),
      h.val_ext (fun i => by rw [map_mul, hv, ← eu])⟩

theorem cartier (hc : ∀ i, (L.pull (f i)).Cartier ((f i).val s)) : L.Cartier s :=
  ⟨h.cuts (fun i => (hc i).toCuts),
   fun U => (h.restrict U).cuts (fun i => (hc i).on_open ((f i).pre U))⟩

end TestCover

namespace Model

structure Plot (S : Space) where
  ring : Type
  [inst : CommRing ring]
  map : Hom (Spec ring) S

attribute [local instance] Plot.inst

variable {E : Geo}

/-- The base changes over all plots of the base form a test cover. -/
theorem testCover (m : Model E) (S : Space) : TestCover (fun i : Plot S => m.bc i.map) where
  plot {A} _ g := ⟨⟨A,(Hom.fst _ _).comp g⟩,
    (Hom.id _).pair ((Hom.snd _ _).comp g), rfl⟩
  common {R i j} p q e := by
    let a := test p.1
    let b := test q.1
    have eq : j.map.comp b = i.map.comp a :=
      test_ext _ _ (by simp [a,b]; exact congrArg Prod.fst e.symm)
    have hq := congrArg Prod.snd e
    exact ⟨⟨R,i.map.comp a⟩, m.atPt p.2, m.bc a, m.bc b, rfl, congrArg m.bc eq,
      m.bc_atPt _ _, (m.bc_atPt _ _).trans (Prod.ext rfl hq)⟩

public theorem cartierAPI : CartierAPI where
  exists_div m _ _ _ g := by
    obtain ⟨L,s,hs,h⟩ := (m.locus g).realize
    exact ⟨L,s,hs,fun {R} x => h ⟨R,x⟩⟩
  cartier_pow {E m S} h {p L s} hs n := (m.testCover S).cartier (fun i => by
    rw [Line.nsmul_pull, map_pow]
    have := h.smooth i.map
    exact m.cartier_affine (hs.bc i.map) n)

end Model
end OAI.NumberTheory.BSD.AG.Curve
