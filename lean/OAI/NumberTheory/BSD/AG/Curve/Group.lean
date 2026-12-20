module
public import OAI.NumberTheory.BSD.AG.Curve.InternalDegree
public import OAI.NumberTheory.BSD.AG.Curve.Degree
import OAI.NumberTheory.BSD.AG.Curve.ModelExists

/-!
# Group law, cube lemma and field formulas

We discharge the model construction goal, defining addition via
classes of lines. By rigidity this is also the public curve's
addition. Then the cube identity follows from this description.
Also, we discharge RRAPI from the internal field and Picard results.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits.EC (Geo)
open scoped Ring

variable {E : Geo} {R : LR} {S T : Space} {A : Type} [CommRing A]

namespace Model

variable (m : Model E)

/-- Point to degree-zero class. -/
def jac (p : m.C R) : Pic (m.over (Spec R)) :=
  m.cp (test p) - m.cp (m.zero _)

@[simp] theorem jac_o : m.jac (m.o R) = 0 := by rw [jac, test_o, sub_self]

open scoped Classical in
def diff (p q : m.C R) : m.C R :=
  haveI : Nonempty (m.C R) := ⟨p⟩
  Classical.epsilon (fun u => m.jac u = m.jac p - m.jac q)

def opp (p : m.C R) := m.diff (m.o R) p
def plus (p q : m.C R) := m.diff p (m.opp q)

variable [CartierAPI] [PicAPI]

theorem jac_inj : Function.Injective (m.jac (R := R)) := by
  intro p q e
  by_cases h : Smooth E R
  · have k : test p = test q := cp_injective (sub_left_inj.mp e)
    rw [← test_id p, ← test_id q, k]
  · rw [m.eq_o p h, m.eq_o q h]

variable [FieldAPI]

section

variable [Smooth E R]

omit [PicAPI] in
theorem jac_has (p : m.C R) : HasClass (m.jac p) 0 := (cp_has _).sub (cp_has _)

theorem jac_surj {x : Pic (m.over (Spec R))} (h : HasClass x 0) :
    ∃ p, m.jac p = x := by
  obtain ⟨p,e⟩ := (h.add (cp_has (m.zero _))).cp
  let a := p (RingHom.id _ : Spec R R)
  have ha : test a = p := test_ext _ _ (test_id _)
  exact ⟨a, by rw [jac, ha, e, add_sub_cancel_right]⟩

end

@[simp] theorem jac_diff (p q : m.C R) :
    m.jac (m.diff p q) = m.jac p - m.jac q := by
  by_cases h : Smooth E R
  · exact Classical.epsilon_spec (m.jac_surj ((m.jac_has p).sub (m.jac_has q)))
  · rw [m.eq_o (m.diff p q) h, m.eq_o p h, m.eq_o q h, jac_o, sub_self]

@[simp] theorem jac_opp (p : m.C R) :
    m.jac (m.opp p) = -m.jac p := by rw [opp, jac_diff, jac_o, zero_sub]

@[simp] theorem jac_plus (p q : m.C R) :
    m.jac (m.plus p q) = m.jac p + m.jac q := by rw [plus, jac_diff, jac_opp, sub_neg_eq_add]

@[simp] theorem o_plus (p : m.C R) : m.plus (m.o R) p = p :=
  m.jac_inj (by simp)

@[simp] theorem plus_o (p : m.C R) : m.plus p (m.o R) = p :=
  m.jac_inj (by simp)

@[implicit_reducible]
def picGroup (R : LR) : AddCommGroup (m.C R) where
  add := m.plus
  zero := m.o R
  neg := m.opp
  nsmul := @nsmulRec _ ⟨m.o R⟩ ⟨m.plus⟩
  zsmul := @zsmulRec _ ⟨m.o R⟩ ⟨m.plus⟩ ⟨m.opp⟩ (@nsmulRec _ ⟨m.o R⟩ ⟨m.plus⟩)
  zero_add := m.o_plus
  add_zero := m.plus_o
  neg_add_cancel a := by
    change m.plus (m.opp a) a = m.o R
    apply m.jac_inj
    simp
  add_assoc a b c := by
    change m.plus (m.plus a b) c = m.plus a (m.plus b c)
    apply m.jac_inj
    simp [add_assoc]
  add_comm a b := by
    change m.plus a b = m.plus b a
    apply m.jac_inj
    simp [add_comm]

theorem plot_diff_good [Smooth E A] (p q : Hom (Spec A) m.C) :
    m.C.plot (A := A) (fun _ i => m.diff (p i) (q i)) := by
  let x := m.cp p - m.cp q + m.cp (m.zero _)
  have hx : HasClass x 1 := ((cp_has p).sub (cp_has q)).add (cp_has _)
  refine m.C.locality (hx.represent.mono ?_)
  rintro B _ f ⟨u,e⟩
  have := Smooth.map E f
  refine BSD.AG.plot_iff.mpr ⟨u,?_⟩
  funext R i
  apply m.jac_inj
  change m.jac (m.diff (p (i.comp f)) (q (i.comp f))) = m.jac (u i)
  rw [jac_diff, jac, jac, jac, sub_sub_sub_cancel_right, test_comp_spec, test_comp_spec,
    test_comp_spec, ← cp_pull m u, e, ← Pic.pull_comp, ← bc_comp, ← Spec.map_comp]
  unfold x
  rw [map_add, map_sub, cp_pull, cp_pull, cp_pull, zero_comp, add_sub_cancel_right]

theorem plot_diff {p q : Family m.C A} (hp : m.C.plot p) (hq : m.C.plot q) :
    m.C.plot (fun R i => m.diff (p R i) (q R i)) := by
  -- Around bad points the plots specialize to zero.
  refine m.C.locality (((m.plot_around p hp).and (m.plot_around q hq)).mono ?_)
  rintro B _ f ⟨ep,eq⟩
  by_cases h : Smooth E B
  · exact m.plot_diff_good (ofPlot (m.C.plot_res hp f)) (ofPlot (m.C.plot_res hq f))
  change m.C.plot (fun R i => m.diff (p.res f R i) (q.res f R i))
  have e (R : LR) : m.diff (m.o R) (m.o R) = m.o R := m.jac_inj (by simp)
  rw [ep.resolve_left h, eq.resolve_left h]
  simpa only [e] using m.plot_o B

theorem plot_opp {p : Family m.C A} (hp : m.C.plot p) :
    m.C.plot (fun R i => m.opp (p R i)) :=
  m.plot_diff (m.plot_o A) hp

theorem plot_plus {p q : Family m.C A} (hp : m.C.plot p) (hq : m.C.plot q) :
    m.C.plot (fun R i => m.plus (p R i) (q R i)) :=
  m.plot_diff hp (m.plot_opp hq)

/-- Addition via Picard. -/
@[implicit_reducible] def plusOp (p q : Hom S m.C) : Hom S m.C where
  app s := m.plus (p s) (q s)
  plot h := m.plot_plus (p.plot h) (q.plot h)

/-- The Picard group law does define an additive space structure. -/
@[implicit_reducible] def addSpace : AddSpace m.C where
  group := m.picGroup
  plot_zero := m.plot_o _
  plot_neg := m.plot_opp
  plot_add := m.plot_plus

end Model

open Model (CartierAPI PicAPI FieldAPI)

section

variable [CartierAPI] [PicAPI] [FieldAPI]

theorem coordAPI : CoordAPI := by
  refine coordAPI_of_exists fun E => ?_
  obtain ⟨m⟩ := nonempty_model E
  exact ⟨{S := m.C, group := m.addSpace, z := m.z, x := m.x, y := m.y},
    m.spec, fun {_} => ⟨m.z_o _, m.x_o _, m.y_o _⟩⟩

variable [CoordAPI] [ThetaAPI] [RigidAPI]

theorem model_plus (p q : Curve E R) :
    (publicModel E).plus p q = p + q := by
  let m := publicModel E
  let f : Hom (Curve.over E (Curve.over E (Curve E))) (Curve E) :=
    m.plusOp ((Hom.snd _ _).comp (Hom.fst _ _)) (Hom.snd _ _)
  have h := RigidAPI.square f p p q
  let op : Curve E R → Curve E R → Curve E R := (· + ·)
  change op (m.plus p q) (m.plus (m.o R) (m.o R)) =
    op (m.plus p (m.o R)) (m.plus (m.o R) q) at h
  rw [m.o_plus, m.plus_o, m.o_plus] at h
  exact (add_zero (M := Curve E R) _).symm.trans h

def jacHom (E : Geo) (R : LR) :
    Curve E R →+ Pic (Curve.over E (Spec R)) where
  toFun := (publicModel E).jac
  map_zero' := (publicModel E).jac_o
  map_add' p q := by rw [← model_plus, Model.jac_plus]

theorem jacHom_injective (E : Geo) (R : LR) :
    Function.Injective (jacHom E R) := (publicModel E).jac_inj

theorem cl_pointLine [Smooth E R] (p : Hom (Spec R) (Curve E)) :
    Pic.cl (pointLine p) =
      jacHom E R (p (RingHom.id _)) + Pic.cl (θOver E (Spec R)) := by
  have e : test (p (RingHom.id _ : Spec R R)) = p := test_ext _ _ (test_id _)
  let m := publicModel E
  change Pic.cl (pointLine p) =
    m.jac (p (RingHom.id _ : Spec R R)) + Pic.cl (m.thetaO _)
  rw [Model.jac, e, Model.cp_zero, sub_add_cancel]
  exact (public_pointDiv p).cl

end

/-! ## Cube -/

theorem section_of_plot_local {L : Line S} {s : Val S}
    (h : ∀ ⦃A : Type⦄ [CommRing A] (f : Hom (Spec A) S),
      Around A (fun i =>
        (L.pull (f.comp (Spec.map i))).Section ((f.comp (Spec.map i)).val s))) :
    L.Section s := by
  -- Work in a fixed frame; use locality for plot scalars.
  intro p
  obtain ⟨V,hV,ho,hp⟩ := mem_nhds_iff.mp (L.coherence p)
  let U : Open S := ⟨V,ho⟩
  refine ⟨U,hp,reg_iff.mpr ?_⟩
  intro A _ g
  refine Rep.locality ((h (U.incl.comp g)).mono ?_)
  intro B _ i hs
  let f := (U.incl.comp g).comp (Spec.map i)
  suffices reg : Reg (f.val (((L.frame p)⁻¹).val * s)) from reg_iff.mp reg (Hom.id _)
  refine reg_iff_regAt.mpr ?_
  intro q
  have h' : RegAt q (f.val (((L.frame (f.point q))⁻¹).val * s)) := by
    rw [map_mul]
    exact hs q
  have k := (hV (show f.point q ∈ V from (g (Spec.map i q.x)).2)).2.pull.mul h'
  rwa [← map_mul, mul_assoc, Units.mul_inv_cancel_left] at k

variable [RigidAPI]

private theorem fiber_ratio (L : Line (Curve.over E S)) (s : S R) (p : Curve E R) :
    ∃ t : R, IsUnit t ∧ (p = 0 → t = 1) ∧
      ∀ u : (Val (Curve.over E S))ˣ, L.Section u.val →
        t * u.val (s,0) = u.val (s,p) := by
  by_cases h : ∃ v : (Val (Curve.over E S))ˣ, L.Section v.val
  · obtain ⟨v,hv⟩ := h
    refine ⟨v.val (s,p) * (v⁻¹).val (s,0),
      (v.isUnit.map (Val.eval _)).mul ((v⁻¹).isUnit.map (Val.eval _)), ?_, ?_⟩
    · rintro rfl
      exact congrArg (Val.eval _) v.mul_inv
    intro u hu
    have hr := hv.inv_unit.mul hu
    rw [neg_add_cancel, Line.zero_section_iff] at hr
    rw [mul_assoc, ← Val.mul_apply, const_of_reg hr s 0 p,
      ← Val.mul_apply, Units.mul_inv_cancel_left]
  · exact ⟨1, isUnit_one, fun _ => rfl, fun u hu => (h ⟨u,hu⟩).elim⟩

/-- Ratios determined pointwise by trivializations after base change. -/
private theorem exists_ratio (L : Line (Curve.over E S)) (p : Hom S (Curve E)) :
    ∃ t : Val S, (∀ s : Point S, IsUnit (t s.x)) ∧
      (∀ ⦃R : LR⦄ (s : S R), p s = 0 → t s = 1) ∧
      ∀ ⦃T : Space⦄ (g : Hom T S), Pic.cl (L.pull (bc E g)) = 0 →
        ((L.pull (graph p) - L.pull (origin E S)).pull g).Section (g.val t) := by
  choose t ht ht0 hv using fun (R : LR) (s : S R) =>
    fiber_ratio (L.pull (bc E (test s))) (RingHom.id _ : Spec R R) (p s)
  refine ⟨Val.ofFun (fun {R} => t R), fun s => ht _ s.x, fun _ => ht0 _, ?_⟩
  intro T g h
  obtain ⟨i⟩ := Pic.cl_zero.mp h
  let u := i.symm.unit
  have hu : (L.pull (bc E g)).Section u.val := by
    simpa only [sub_zero] using i.symm.isSection'
  have he (R : LR) (x : T R) : t R (g x) * u.val (x,0) = u.val (x,p (g x)) := by
    let f := bc E (test x)
    let w := Units.map f.val.toMonoidHom u
    have hw : (L.pull (bc E (test (g x)))).Section w.val := by
      rw [test_comp]
      exact hu.pull f
    have k := hv R (g x) w hw
    change _ * u.val (test x (RingHom.id _),0) = u.val (test x (RingHom.id _),_) at k
    rwa [test_id] at k
  have e : g.val (Val.ofFun (fun {R} => t R)) =
      (graph (p.comp g)).val u.val * (origin E T).val (u⁻¹).val := by
    refine Val.ext _ _ (fun {R} x => ?_)
    change t R (g x) = u.val (x,p (g x)) * (u⁻¹).val (x,0)
    rw [← he, mul_assoc, ← Val.mul_apply, Units.mul_inv, Val.one_apply, mul_one]
  have k := hu.inv_unit.pull (origin E T)
  rw [Line.neg_pull] at k
  rw [Line.sub_pull, sub_eq_add_neg, e]
  exact (hu.pull (graph (p.comp g))).mul k

variable [CartierAPI] [PicAPI] [FieldAPI] [CoordAPI] [ThetaAPI]

theorem graph_constant (L : Line (Curve.over E S))
    (h : ∀ (R : LR) [Smooth E R] (g : Hom (Spec R) S), Pic.cl (L.pull (bc E g)) = 0)
    (p : Hom S (Curve E)) :
    Pic.cl (L.pull (graph p)) = Pic.cl (L.pull (origin E S)) := by
  obtain ⟨t,ht,ht0,hreg⟩ := exists_ratio L p
  refine (Pic.cl_eq.mpr ⟨.mk' t ?_ ht⟩).symm
  apply section_of_plot_local
  intro A _ g
  refine (around_bad (p.comp g)).trans ?_
  intro B _ i
  let f := g.comp (Spec.map i)
  rintro (hs | hz)
  · have har : Around B (fun j => Pic.cl (L.pull (bc E (f.comp (Spec.map j)))) = 0) :=
      Model.around_zero (m := publicModel E) (Pic.cl (L.pull (bc E f))) (fun R k => by
        have := Smooth.map E k
        exact h R (f.comp (Spec.map k)))
    exact har.mono (fun _ _ _ => hreg _)
  · -- On a plot through the origin section the ratio is 1.
    have hz' : (graph p).comp f = (origin E S).comp f :=
      congrArg (fun q => f.pair q) hz
    have he : f.val t = 1 :=
      Val.ext _ _ (fun s => ht0 (f s) (congrArg (fun q => q.app s) hz))
    have hh : ((L.pull (graph p) - L.pull (origin E S)).pull f).Section (f.val t) := by
      rw [he, Line.sub_pull, ← Line.pull_comp, ← Line.pull_comp, hz', sub_self]
      exact .one
    exact Around.of_all (fun _ _ j => hh.pull (Spec.map j))

private theorem cube_sub (p q r : Hom S (Curve E)) :
    Pic.cl ((θ E).pull (p - (q+r))) + Pic.cl ((θ E).pull p) +
      Pic.cl ((θ E).pull (-q)) + Pic.cl ((θ E).pull (-r)) =
    Pic.cl ((θ E).pull (p-q)) + Pic.cl ((θ E).pull (p-r)) + Pic.cl ((θ E).pull (-(q+r))) := by
  let L := pointLine (q+r) + θOver E S - pointLine q - pointLine r
  have hz (R : LR) [Smooth E R] (g : Hom (Spec R) S) :
      Pic.cl (L.pull (bc E g)) = 0 := by
    simp only [L, Line.sub_pull, Line.add_pull, pointLine_bc, θOver_bc, map_sub, map_add,
      cl_pointLine, Hom.comp_apply, Hom.add_apply]
    abel
  have h := graph_constant L hz p
  simp only [L, origin, Line.sub_pull, Line.add_pull, pointLine_graph, θOver_graph, zero_sub,
    θ_pull_zero, add_zero, map_sub, map_add] at h
  rw [← sub_add_cancel (Pic.cl _ + Pic.cl _) (Pic.cl ((θ E).pull (p-q))),
      ← sub_add_cancel (_ - _) (Pic.cl ((θ E).pull (p-r))), h]
  abel

private theorem even_cl (p : Hom S (Curve E)) :
    Pic.cl ((θ E).pull (-p)) = Pic.cl ((θ E).pull p) := by
  let M := (θ E).pull (-Hom.snd S _)
  have e (q : Hom S (Curve E)) : M.pull (graph q) = (θ E).pull (-q) := rfl
  let m := publicModel E
  have hM : m.PointDiv (0 : Hom S (Curve E)) M ((-Hom.snd S (Curve E)).val (Z E)) :=
    ⟨section_pull_Z _, fun x => Z_eq_zero.trans neg_eq_zero⟩
  have hz (R : LR) [Smooth E R] (g : Hom (Spec R) S) :
      Pic.cl ((M - θOver E S).pull (bc E g)) = 0 := by
    rw [Line.sub_pull, map_sub, sub_eq_zero]
    exact (hM.bc g).cl.trans (((m.thetaDiv S).bc g).cl.symm)
  have h := graph_constant _ hz p
  rwa [origin, Line.sub_pull, e, θOver_graph, Line.sub_pull, e, neg_zero, θOver_graph,
    sub_self, map_zero, map_sub, sub_eq_zero] at h

theorem cubeAPI : CubeAPI where
  even p := Pic.cl_eq.mp (even_cl p)
  cube p q r := by
    apply Pic.cl_eq.mp
    simpa only [map_add, ← neg_add, sub_neg_eq_add, neg_neg, add_assoc] using cube_sub p (-q) (-r)

end OAI.NumberTheory.BSD.AG.Curve
end
end

/-! ## Field formulas -/

noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits.EC (Geo)
open scoped Ring

variable {E F : Geo} {K : Type} [Field K]

lemma proportional {G : Type*} [AddCommGroup G] (d e : G →+ ℤ)
    {u : G} (hu : d u = 1) (he : ∀ x, 2 ≤ d x → 0 ≤ e x)
    (x : G) :
    e x = e u * d x := by
  have annih (y : G) (hy : d y = 0) : e y = 0 := by
    have h (n : ℤ) : 0 ≤ e u + e u + n * e y := by
      simpa using he (u + u + n • y) (by simp [hu, hy])
    have h0 := h 0
    have h1 : 0 < e u + e u + 1 := by linarith
    by_contra hz
    rcases lt_or_gt_of_ne hz with hl|hl
    · have h2 : 1 ≤ -e y := by omega
      linarith [h (e u + e u + 1), mul_le_mul_of_nonneg_left h2 h1.le]
    · have h2 : 1 ≤ e y := by omega
      linarith [h (-(e u + e u + 1)), mul_le_mul_of_nonneg_left h2 h1.le]
  rw [mul_comm]
  simpa [sub_eq_zero] using annih (x - d x • u) (by simp [hu])

lemma quad (f : ℤ → ℤ) (h0 : f 0 = 0) (h1 : f 1 = 1) (hm : f (-1) = 1)
    (h : ∀ x y, f (x+y+1) + f x + f y + f 1 = f (x+y) + f (x+1) + f (y+1))
    (n : ℤ) : f n = n^2 := by
  let g : ℤ →+ ℤ :=
    { toFun := fun x => f (x+1) - f x - 1
      map_zero' := by simp [h0, h1]
      map_add' := by intro x y; have := h x y; omega }
  have gm : g (-1) = -2 := by simp [g, h0, hm]
  have g1 : g 1 = 2 := by rw [map_neg] at gm; omega
  have step (x : ℤ) : f (x+1) - f x - 1 = x * 2 := by
    change g x = _
    simpa [g1] using map_zsmul g x 1
  induction n using Int.induction_on with
  | zero => simp [h0]
  | succ i ih => linarith [step i]
  | pred i ih =>
    have k := step (-i - 1)
    rw [sub_add_cancel] at k
    linarith

variable [Model.FieldAPI] [CoordAPI] [ThetaAPI]

omit [Model.FieldAPI] in
public theorem deg_eq : degree (E := E) (K := K) = Model.deg (m := publicModel E) := by
  funext L
  rw [degree, Model.deg, Model.h, Model.h]
  rfl

section

variable [Smooth E K]

omit [Model.FieldAPI] [Smooth E K] in
theorem formula_iso {L M : Line (Curve.over E (Spec K))} (h : Nonempty (L.Iso M)) :
    degree L = degree M :=
  by rw [deg_eq]; exact Model.deg_iso (m := publicModel E) h.some

theorem formula_add (L M : Line (Curve.over E (Spec K))) :
    degree (L+M) = degree L + degree M :=
  by rw [deg_eq]; exact ((publicModel E).field K).add L M

theorem formula_theta : degree (θOver E (Spec K)) = 1 :=
  by rw [deg_eq]; exact Model.deg_theta (m := publicModel E)

theorem formula_mul [CubeAPI] (n : ℤ) :
    degree ((θ E).pull (n • Hom.snd (Spec K) (Curve E))) = n^2 := by
  let p := Hom.snd (Spec K) (Curve E)
  refine quad (fun i => degree ((θ E).pull (i • p))) (by simp) ?_ ?_ ?_ n
  · rw [one_smul]
    exact formula_theta
  · rw [neg_smul, one_smul, formula_iso (CubeAPI.even p)]
    exact formula_theta
  · intro i j
    simpa only [add_smul, one_smul, formula_add] using
      formula_iso (CubeAPI.cube (i • p) (j • p) p)

theorem formula_pull [Smooth F K]
    (g : Hom (Curve.over E (Spec K)) (Curve.over F (Spec K)))
    (L : Line (Curve.over F (Spec K))) :
    degree (L.pull g) = degree ((θOver F (Spec K)).pull g) * degree L := by
  simp only [deg_eq]
  refine proportional ((publicModel F).degHom K)
    (((publicModel E).degHom K).comp (Line.pullHom g)) (Model.deg_theta (m := publicModel F)) ?_ L
  intro M h
  let p := atPt (0 : Curve E (LR.of K))
  obtain ⟨s,hs,u⟩ := ((publicModel F).field K).generate h (g p)
  exact ((publicModel E).field K).nonneg (hs.pull g)
    (fun e => u.ne_zero (congrArg (Val.eval p) e))

theorem formula_point (f : Hom (Spec K) (Curve E)) :
    degree (pointLine f) = 1 :=
  by rw [deg_eq]; exact ((publicModel E).field K).point (public_pointDiv f)

end

variable [Model.CartierAPI] [Model.PicAPI] [RigidAPI]

section

variable [Smooth E K]

theorem jac_center (L : Line (Curve.over E (Spec K))) :
    jacHom E (.of K) (center L) = Pic.cl L - degree L • Pic.cl (θOver E (Spec K)) := by
  let x := Pic.cl L - degree L • Pic.cl (θOver E (Spec K))
  let m := publicModel E
  have h : Model.HasClass (m := m) x 0 := by
    have h₁ : Model.HasClass (m := m) (Pic.cl L) (degree L) := by rw [deg_eq]; exact Model.has_field _
    have h₂ : Model.HasClass (m := m) (Pic.cl (θOver E (Spec K))) 1 := Model.has_theta
    simpa using h₁.sub (h₂.zsmul (degree L))
  obtain ⟨p,hp⟩ := m.jac_surj (R := LR.of K) h
  have e (q : Curve E (LR.of K)) :
      Nonempty (Line.Iso L (pointLine (test q) + (degree L - 1) • θOver E (Spec K))) ↔
      jacHom E (.of K) q = x := by
    rw [← Pic.cl_eq, map_add, cl_pointLine (R := LR.of K), test_id, map_zsmul,
      sub_smul, one_smul, add_assoc, add_sub_cancel, eq_comm, ← eq_sub_iff_add_eq]
  apply (e _).mp
  unfold center
  exact Classical.epsilon_spec (p := fun q : Curve E (LR.of K) =>
    Nonempty (L.Iso (pointLine (test q) + (degree L - 1) • θOver E (Spec K)))) ⟨p, (e _).mpr hp⟩

theorem formula_iff (L M : Line (Curve.over E (Spec K))) :
    Nonempty (L.Iso M) ↔ degree L = degree M ∧ center L = center M := by
  rw [← (jacHom_injective E (.of K)).eq_iff, jac_center, jac_center, ← Pic.cl_eq]
  constructor
  · intro h
    rw [h, formula_iso (Pic.cl_eq.mp h)]
    exact ⟨rfl,rfl⟩
  · rintro ⟨d,e⟩
    rwa [d, sub_left_inj] at e

end

public theorem rrAPI [CubeAPI] : RRAPI where
  degree_add := formula_add
  degree_point := formula_point
  degree_bc {E K} _ _ L F _ g := by
    simp only [deg_eq]
    exact ((publicModel E).field K).bc L g
  degree_pull L g := formula_pull _ L
  degree_theta_mul _ _ := formula_mul
  iso_iff := formula_iff
  center_add L M := jacHom_injective _ _ (by
    rw [map_add, jac_center, jac_center, jac_center, map_add, formula_add, add_smul]
    abel)
  center_point {E K} _ _ f := jacHom_injective _ _ (by
    rw [jac_center, formula_point, cl_pointLine (R := LR.of K), one_smul, add_sub_cancel_right])
  finite {E K} := ((publicModel E).field K).finite
  rank {E K} _ _ := by
    simp only [deg_eq]
    exact ((publicModel E).field K).rank
  nonneg {E K} _ _ := by
    simp only [deg_eq]
    exact ((publicModel E).field K).nonneg
  unit {E K} _ _ := by
    simp only [deg_eq]
    exact ((publicModel E).field K).unit
  generate {E K} _ _ := by
    simp only [deg_eq]
    exact ((publicModel E).field K).generate
  mul_ne {E K} := ((publicModel E).field K).mul_ne

end OAI.NumberTheory.BSD.AG.Curve
