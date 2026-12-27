module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Tempo


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
noncomputable section

open CategoryTheory Limits Depth P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {ι : Type} [DecidableEq ι] {k : Schedule ι}
variable {A E : Type*} [Category* A] [Category* E] [Preadditive A] [Preadditive E]
variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C] [CostLinear ℝ C]

variable {L : Ledger k A} {H : A ⥤ E} [H.Additive] [H.Faithful]
variable {G : A ⥤ PropCat C} [G.Additive] {σ : (L.map (castStatic G)).Steps}

namespace Glass
variable {dty : Duty A} (v : Glass L H dty)

omit [H.Additive] [G.Additive] in
private lemma clock (h : Tempo G L σ dty) (S : Venue k) (i) (hi : i ∈ S.face) :
    ∃ x, Reports G H .east (v.star S) (k.rebate i) x ∧ x.face = frame k := by
  obtain ⟨f,a,e⟩ := v.price S i hi
  have b n : Both H G ((v.star S).cut (k.rebate i ⁻¹' stripe .east (frame k) n))
      (G.map (f n)) := ⟨_,e n,rfl⟩
  have me := k.measurable_rebate i
  let q : Bit (G.obj (L.star S)) :=
    ⟨fun n => G.map (f n),
      fun i => ((b i).comp (b i)).eq (b i) ((v.star S).idem (me (stripe_meas _ _ _))),
      fun i j => (b j).comm (b i) ((v.star S).commute
        (me (stripe_meas _ _ _)) (me (stripe_meas _ _ _)))⟩
  refine ⟨⟨frame k,q,(h.budget a).tame q⟩,⟨me,?_,b⟩,rfl⟩
  exact (v.supported S).full (me measurableSet_Ioc) (fun r _ => rebate_frame k _ _)

private abbrev tick (T : Venue k) (i : ι) (r : k.Sky) :=
  k.selected T.toAster r i - k.selected T.toAster r T.root

omit [Linear ℝ C] [CostLinear ℝ C] [H.Additive] [H.Faithful] [G.Additive] in
private lemma spoke {T : Venue k} {i z} (short : T.Short)
    (hi : i ∈ T.face) (a : Spoke G L T i z) :
    Reports G H .west (v.star T) (tick T i) z := by
  have me : Measurable (tick T i) := (.sub (Schedule.measurable_selected _)
    (Schedule.measurable_selected _))
  refine ⟨me,(v.supported T).full (me measurableSet_Ico) ?_, fun n =>
    ⟨_,v.sectors T short (stripe_sector hi T.root_mem _ _ n), (a.bit n).symm⟩⟩
  rintro r ⟨_,g⟩
  change tick T i r ∈ z.face.frame
  rw [tick,Schedule.selected_diff short g hi T.root_mem]
  exact a.fits g

variable {S T : Venue k} {I : Finset ι}

omit [H.Faithful] [H.Additive] in
private lemma hit
    {U V W} (u : MeasurableSet U) (e : MeasurableSet V) (g : MeasurableSet W)
    (i : I ⊆ k.active T.face) {c}
    (h : (v.star T).cut U ≫ H.map ((v.page.star T).cut i c) ≫
        (v.star T).cut V ≫ (v.star T).cut W ≠ 0) :
    ∃ r n, r ∈ U ∧ r ∈ V ∧ r ∈ W ∧ r ∈ k.region c ∧ k.Meets T.toAster n r := by
  have t := k.measurable_region c
  rw [v.tile, ← MCut.inter _ e g, ← MCut.inter _ t (e.inter g),
    ← MCut.inter _ u (t.inter (e.inter g))] at h
  by_contra z
  apply h
  refine (v.supported T).zero (u.inter (t.inter (e.inter g))) ?_
  rintro r ⟨n,h⟩ ⟨b,d,j,l⟩
  exact z ⟨r,n,b,j,l,d,h⟩

omit [Linear ℝ C] [CostLinear ℝ C] in
private lemma carries {x y z o} (short : T.Short) (old : o ∈ T.face)
    (rx : Reports G H .east (v.star T) (k.rebate o) x)
    (ry : Reports G H .east (v.star T) (k.rebate T.root) y)
    (rz : Reports G H .west (v.star T) (tick T o) z)
    (i : I ⊆ k.active T.face) {c w} (d : Relative T o (k.region c) w) :
    x.Carries (G.map ((v.page.star T).cut i c)) y z (w*k.l) := by
  intro _ _ _ b f g h
  obtain ⟨r,n,r₁,r₂,r₃,r₄,meet⟩ := v.hit
    (rx.meas (show MeasurableSet (Edge.east.cell x.face b) from measurableSet_Ioc))
    (ry.meas (show MeasurableSet (Edge.east.cell y.face f) from measurableSet_Ioc))
    (rz.meas (show MeasurableSet (z.face.cell g) from measurableSet_Ico)) i
    (c:=c) (mt (((rx.cell b).comp
      ((Both.map H G _).comp ((ry.cell f).comp (rz.cell g)))).eq .zero) h)
  refine ⟨_,Edge.east.box x.face b r₁,_,Edge.east.box y.face f r₂,
    _,z.face.cell_box g r₃,?_⟩
  have e : n o - n T.root = w := d r₄ meet
  rw [tick,Schedule.selected_diff short meet old T.root_mem,k.sub_time,e]
  unfold Calendar.rebate
  ring

omit [H.Additive] [G.Additive] in
private lemma exp_twines {z τ q} (rz : Reports G H q (v.star T) τ z)
    (i : I ⊆ k.active T.face) (c) :
    z.exp ≫ (castStatic G).map ((v.page.star T).cut i c) =
      (castStatic G).map ((v.page.star T).cut i c) ≫ z.exp :=
  Clock.exp_square z z rfl (rz.comm (Both.map H G _) (by
    rw [v.tile]
    exact (v.star T).twine_cut (k.measurable_region c)))

omit [H.Additive] [G.Additive] in
private lemma exp_step {x y i} (a : L.admits S T) (hi : i ∈ S.face)
    (rx : Reports G H .east (v.star S) (k.rebate i) x)
    (ry : Reports G H .east (v.star T) (k.rebate i) y)
    (e : x.face = y.face) :
    x.exp ≫ (castStatic G).map (L.step a) =
      (castStatic G).map (L.step a) ≫ y.exp := by
  refine Clock.exp_square x y (f := G.map _) e (fun n =>
    ((rx.bit n).comp (Both.map H G _)).eq (.comp (.map _ _ _) (ry.bit n)) ?_)
  rw [e]
  exact v.step a (k.on_theta k.active_o (k.active_sub hi) (measurable_neg (stripe_meas _ _ _)))

variable (h : Tempo G L σ dty)
include h

private lemma change {x y} (a : L.admits S T)
    (rx : Reports G H .east (v.star S) (k.rebate S.root) x) (ex : x.face = frame k)
    (ry : Reports G H .east (v.star T) (k.rebate T.root) y)
    (i : I ⊆ k.active T.face) {c w} (d : Relative T S.root (k.region c) w) :
    x.exp ≫ σ S T a ≫ (castStatic G).map ((v.page.star T).cut i c) =
      (castStatic G).map (L.step a) ≫ (castStatic G).map ((v.page.star T).cut i c) ≫
        y.exp ≫ stamp _ (w*k.l) := by
  obtain ⟨z,sp,e⟩ := h.step a
  have short := (L.turn a).target
  have old := (L.turn a).le.1 S.root_mem
  have rz := v.spoke short old sp
  obtain ⟨x', rx', ex'⟩ := v.clock h T S.root old
  erw [e,Category.assoc,v.exp_twines rz,← Category.assoc,
    v.exp_step a S.root_mem rx rx' (ex.trans ex'.symm),Category.assoc]
  exact congrArg (_ ≫ ·) ((v.carries short old rx' ry rz i d).exp (ry.sync rz))

/-- The evaluation page at finite depth, with analytic turns and
reference rotation Frobenius times the period exponential. -/
theorem rebate :
    ∃ q : Page (twirl G L σ),
      (∀ B, q.rot B 1 = (castStatic G).map (v.page.rot B 1) ≫ stamp _ k.l) ∧
      ∀ α : L.Operator, v.Compatible α →
        q.Compatible (α.map (castStatic G)) := by
  choose x r ex using fun S => v.clock h S S.root S.root_mem
  let f := v.page.map (castStatic G)
  let a : f.Rates σ := {
    e := fun X => scalar X k.l
    central := fun _ g => stamp_natural _ g
    fee := fun S => (x S).exp
    invertible := fun S => inferInstanceAs (IsIso (x S).exp)
    twine := fun S _ i _ c => (v.exp_twines (r S) i c).symm
    change := fun t _ i _ _ d => v.change h t (r _) (ex _) (r _) i d }
  refine ⟨f.adjust a,fun _ => congrArg (_ ≫ ·) (scalar_one _ _), fun α u =>
    (u.page.map (castStatic G)).adjust a (fun S => ?_)⟩
  have w := u.mask S
  exact (Clock.exp_square (x S) (x S) rfl
    ((r S).comm (Both.map H G (α.star S)) w)).symm

end Glass

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
