module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Route
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.JetShift

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Deformation

variable {k : Type} [Field k] {d : ℕ} {P : Panel k d}


lemma jetπ_incl (R : P.Path) {i j} (h : i ≤ j) :
    R.X.thickIncl R.t h ≫ R.jetπ j = R.jetπ i ≫ R.B.thickIncl R.τ h := by
  have x : R.X.thickIncl R.t h ≫ R.jetι j = R.jetι i := R.X.cutIncl_ι ..
  have b : R.B.thickIncl R.τ h ≫ R.baseι j = R.baseι i := R.B.cutIncl_ι ..
  rw [← cancel_mono (R.baseι j), Category.assoc,R.jetπ_baseι, Category.assoc (R.jetπ i),
    b,R.jetπ_baseι,← Category.assoc,x]

lemma jetπ_closed (R : P.Path) {j} (h : 0 < j) :
    R.closed h ≫ R.jetπ j = P.π ≫ R.baseClosed h := by
  rw [← cancel_mono (R.baseι j), Category.assoc,Category.assoc,
    R.baseClosed_baseι,R.jetπ_baseι,R.closed_jetι_assoc,R.special.w]

namespace Hull

variable {B C : Base k} {M : Family B.S d} {r : C.S ⟶ B.S} {δ : Gauge C.S}
  (L : Hull M C r δ)

lemma eval_core (p : C.Place) (gd : δ.pull p.o = 1)
    {t} {line : C.S.Line} (reg : line.Reg t) (rt : ∀ z, IsRegular (t z))
    (hyp : p.o.IsHypersurface t)
    (R : P.Path) {i : R.X ⟶ M.X} {a : R.B ⟶ B.S}
    (pb : IsPullback i R.π M.s a) (paint : M.Painted R.F i) (w : R.b ≫ a = p.o ≫ r)
    (g : ∀ j, R.Base j ⟶ C.S)
    (ga : ∀ j, g j ≫ r = R.baseι j ≫ a) (gb : ∀ j, g j ≫ C.β = R.baseSp j)
    (gc : ∀ {j} (h : 0 < j), R.baseClosed h ≫ g j = p.o)
    (gh : ∀ j, (g j).IsHypersurface (t ^ j))
    (gi : ∀ {j k} (h : j ≤ k), R.B.thickIncl R.τ h ≫ g k = g j) :
    ∃ E : L.dilation.Eval R, E.b = p.o := by
  obtain ⟨f,pf,wf,ff⟩ := L.enter gd
    (w ▸ (R.special.paste_horiz pb)) (R.pull_i ▸ paint.pull R.i)
  have good (j) : δ.pull (g j) = 1 := by
    rw [Gauge.pull_eq_one] at gd ⊢
    intro z

    obtain ⟨x,h⟩ := (hyp.mem_range_iff (g j z)).mpr fun h => (gh j).nonunit z (h.pow _)
    rw [← h]
    exact gd x
  choose e pe we fe using fun j => L.enter (good j)
    (by rw [ga]; exact (R.jetSq j).paste_horiz pb) (paint.pull (R.jetι j))
  have de (j) : δ.pull (e j ≫ L.π) = 1 := by
    rw [(pe j).w,Gauge.pull_comp,good,Gauge.pull_one]
  refine ⟨{
    b := p.o
    b_β := p.eq
    line := line
    degree := hyp.degree_one p.eq C.dim.le reg rt
    t := t
    reg_t := reg
    regular_t := rt
    hyp := hyp
    fiber := f
    square := pf
    flag_fiber := ff
    jet := e
    jet_sp := ?_
    flag := fe
    δ := ?_
    cut := ?_
    compatible := ?_
    closed := ?_ },rfl⟩
  · intro j; change e j ≫ L.π ≫ C.β = _
    rw [← Category.assoc,(pe j).w,Category.assoc,gb,R.jetπ_baseSp]
  · intro j
    rw [← raw_comp]
    exact congrArg Gauge.t (de j)
  · intro j
    rw [← map_pow]; exact (gh j).pull (pe j).flip
  · intro j k h
    change _ ≫ e k = e j
    have x : R.X.thickIncl R.t h ≫ R.jetι k = R.jetι j := R.X.cutIncl_ι ..
    apply L.hom_ext
    · rw [Category.assoc,Gauge.pull_comp,de,Gauge.pull_one]
    · rw [Category.assoc,we,← Category.assoc,x,we]
    · rw [Category.assoc,(pe k).w,← Category.assoc,jetπ_incl,Category.assoc,gi,(pe j).w]
  · intro j h
    apply L.hom_ext
    · rw [Category.assoc,Gauge.pull_comp,de,Gauge.pull_one]
    · rw [Category.assoc,we,R.closed_jetι_assoc,wf]
    · rw [Category.assoc,(pe j).w,← Category.assoc,jetπ_closed,Category.assoc,gc,pf.w]

lemma eval (p : C.Place) (gd : p.point ∈ δ.good)
    {D : Base k} {u : D.S ⟶ B.S} {o : D.Place} (R : Route M P u o)
    (v : C.S ⟶ D.S) (vu : v ≫ u = r) (vo : p.o ≫ v = o.o)
    (vb : v ≫ D.β = C.β) (et : v.EtaleAt p.point) :
    ∃ E : L.dilation.Eval R.R, E.b = p.o := by
  have := R.et
  obtain ⟨line,t,reg,rt,hyp⟩ := Scheme.Hom.cut_section C.rdim p.eq
  let A : Stamp (Sp k) D.S :=
    ⟨_,_,_,_,R.R.reg_τ,R.R.hyp_b,R.a,fun _ => R.a.etaleAt _⟩
  let H : Stamp (Sp k) D.S :=
    ⟨_,_,_,_,reg,hyp,v,fun _ => by rwa [p.apply]⟩
  obtain ⟨g,w,c,h,i⟩ := A.shift H (R.point.trans vo.symm)
  change ∀ j, g j ≫ v = R.R.baseι j ≫ R.a at w
  subst r
  refine L.eval_core p ((δ.pull_eq_one _).mpr (fun x => by rwa [p.apply]))
    reg rt hyp R.R R.pb R.paint ?_ g ?_ ?_ c h i
  · rw [← Category.assoc,R.point,← Category.assoc,vo]
  · intro j; rw [← Category.assoc,w,Category.assoc]
  · intro j; rw [← vb,← Category.assoc,w,Category.assoc,R.β]

end Hull
end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
