module

public import OAI.NumberTheory.Langlands.EN.Patchbay
public import OAI.NumberTheory.Langlands.EN.FixedBay
public import OAI.NumberTheory.Langlands.EN.UltraAPI
public import OAI.NumberTheory.Langlands.EN.SortAt
public import OAI.NumberTheory.Langlands.Well
import OAI.NumberTheory.Langlands.EN.GeoUL.EmitSort
import OAI.NumberTheory.Langlands.EN.Socket.View

/-!
# Proofs of horizontal transfer

* Using emitter ultralimits we transfer predicates on wires representing
  additive cursors. View formulas show all the GP-map data transfer;
  on graphs we use the explicit shear formula.
* Specialize to replica cables for `patchTheorem`.
* Specialize to fixed labels for `fixedBayTheorem`.

Also records existence of patchbay inputs (horizontal data of a
`Well.Tank`) in the main application setup.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Filter ALab Arrows.Scene.Windows
open scoped Ac Topology

variable {I : Type} {F : LabelFamily I} {s : ULScale I} [Env]

section
variable {K : LabelKit} {E : LabLens F K}
  {Gs : (i : I) → Geo (F.K i)} {G : Geo K} (L : GeoUL E s Gs G)
  {Ss : ∀ i, Socket (Gs i)} {S : Socket G}
  [Control G] [Split G] [∀ i, Control (Gs i)] [∀ i, Split (Gs i)]

structure Port (E : LabLens F K) (Ss : ∀ i, Socket (Gs i)) (S : Socket G) where
  {A : ALab K}
  c : E.AddCursor A
  src : ∀ i, (Ss i).plan.Wire (c.seq i)
  tgt : S.plan.Wire A

namespace Port

variable (X Y : Port E Ss S)

abbrev prod : Port E Ss S :=
  ⟨X.c.prod Y.c, fun i => (X.src i).prod (Y.src i), X.tgt.prod Y.tgt⟩

abbrev Inputs (s : ULScale I) (h : ℝ) :=
  ∀ i, Sb ((Ss i).W.eval (h * s.T i) ((Ss i).box (X.src i)))

abbrev Target (h : ℝ) := Sb (S.W.eval h (S.box X.tgt))

omit [Env] in
lemma cap (s : ULScale I) (h : ℝ) (i : I) :
    max 0 (h * s.T i) = max 0 h * s.T i := by
  rw [max_mul_of_nonneg _ _ (s.T_pos i).le, zero_mul]

variable (h : ℝ)

lemma exists_sub (u : X.Inputs s h) :
    ∃ v : X.Target h,
      L.EmRep X.c (fun i => (Ss i).view _ (X.src i) (u i)) (S.view _ X.tgt v) := by
  obtain ⟨x, hx, lo, hi⟩ := L.exists_em X.c
    (fun i => (Ss i).view _ (X.src i) (u i)) (le_max_left 0 h)
    (Eventually.of_forall fun i => by
      rw [zero_mul, Em.c_zero, ← cap]
      exact ⟨(Ss i).view_nonneg .., (Ss i).view_le ..⟩)
  rw [Em.c_zero] at lo
  exact ⟨_, by rw [S.view_capture h X.tgt lo hi]; exact hx⟩

def sub (u : X.Inputs s h) : X.Target h :=
  (X.exists_sub L h u).choose

lemma rep (u) :
    L.EmRep X.c (fun i => (Ss i).view _ (X.src i) (u i)) (S.view _ X.tgt (X.sub L h u)) :=
  (X.exists_sub L h u).choose_spec

lemma eq_of_state {u : X.Inputs s h} {v : X.Target h}
    (p : L.RepAt X.c.cursor (fun i => ((Ss i).view _ (X.src i) (u i)).state)
      (S.view _ X.tgt v).state) : X.sub L h u = v :=
  S.view_injective h X.tgt (Em.ext ((X.rep L h u).state.unique p))

lemma eq_of {u : X.Inputs s h} {v : X.Target h}
    (p : L.EmRep X.c (fun i => (Ss i).view _ (X.src i) (u i)) (S.view _ X.tgt v)) :
    X.sub L h u = v :=
  X.eq_of_state L h p.state

lemma lon (u) :
    Tendsto (fun i => (len _).sb (u i) / s.L i) F.U.f (𝓝 ((len _).sb (X.sub L h u))) := by
  simpa only [Socket.rk_view] using (X.rep L h u).rk

lemma sub_bot : X.sub L h (fun _ => ⊥) = ⊥ := by
  apply X.eq_of
  simp only [Socket.view_bot]
  exact L.em_zero _

lemma sub_top : X.sub L h (fun _ => ⊤) = ⊤ := by
  apply X.eq_of
  simp only [Socket.view_top, cap]
  exact L.em_c _ (s.tendsto_T _)

lemma sub_prod (u v) :
    (X.prod Y).sub L h (fun i => ((Ss i).W.dual _).prodSb (u i) (v i)) =
      (S.W.dual h).prodSb (X.sub L h u) (Y.sub L h v) := by
  apply eq_of
  simp only [prod, Socket.view_prodSb]
  exact (X.rep L h u).pair (Y.rep L h v)

lemma cross {a b t} (u v)
    (p : ∀ i, (Ss i).W.Cross (a * s.T i) (b * s.T i) (t * s.T i) (u i) (v i)) :
    S.W.Cross a b t (X.sub L a u) (X.sub L b v) := by
  rw [S.cross_iff_view X.tgt]
  refine (X.rep L a u).le ((X.rep L b v).shift (s.tendsto_T t)) (Eventually.of_forall ?_)
  exact fun i => ((Ss i).cross_iff_view (X.src i)).mp (p i)

section
variable [UltraResults] [SortTheorem]

lemma sub_inf (u v) :
    X.sub L h (fun i => u i ⊓ v i) = X.sub L h u ⊓ X.sub L h v := by
  apply eq_of
  simp only [Socket.view_inf]
  exact (X.rep L h u).inf (X.rep L h v)

lemma sub_sup (u v) :
    X.sub L h (fun i => u i ⊔ v i) = X.sub L h u ⊔ X.sub L h v := by
  apply eq_of
  simp only [Socket.view_sup]
  exact (X.rep L h u).sup (X.rep L h v)

lemma sub_drop {a b t} (q : Step a b t) (u) :
    X.sub L b (fun i => (Ss i).W.drop _ _ (t * s.T i) (u i)) =
      S.W.drop a b t (X.sub L a u) := by
  apply eq_of
  simp only [Socket.view_drop _ _ (q.scale s _), S.view_drop _ q, ← neg_mul]
  exact ((X.rep L a u).shift (s.tendsto_T (-t))).sup (L.em_zero X.c)

end

lemma sub_graph
    (fs : ∀ i, Approx (Ss i).plan.N (Y.c.seq i) (X.c.seq i))
    (f : Approx S.plan.N Y.A X.A)
    (hf : ∀ v, f (Y.c.cls v) = X.c.cls (fun i => fs i (v i))) :
    (X.prod Y).sub L h (fun i => ((Ss i).W.dual _).graphSb
        (((Ss i).W.dual _).map ((Y.src i).dual (X.src i) (fs i)))) =
      (S.W.dual h).graphSb ((S.W.dual h).map (Y.tgt.dual X.tgt f)) := by
  apply eq_of_state
  simp only [prod, Socket.state_view_graph, cap]
  refine ((L.anchorAt X.c.cursor (s.tendsto_T _)).tens (L.anchorAt Y.c.cursor ?_)).pushAt
      (X.c.cursor.prod Y.c.cursor) _ (fun i => (upperShear (fs i)).gate.symm) ?_
  · simp only [zero_div]; exact tendsto_const_nhds
  intro x
  change (upperShear f).gate.symm ((X.c.cursor.prod Y.c.cursor).cls x) =
    (X.c.cursor.prod Y.c.cursor).cls _
  rw [LabLens.Cursor.cls_prod, LabLens.Cursor.cls_prod]
  let u := fun i => (x i).1
  let v := fun i => (x i).2
  refine Prod.ext ?_ rfl
  change X.c.cls u + -f (Y.c.cls v) = _
  rw [hf, ← X.c.cls_neg]
  exact (X.c.cls_add u _).symm

end Port
end

namespace Patchbay

variable (B : Patchbay F s)

abbrev portOf (X : B.C) : Port F.lens B.Ss B.S :=
  ⟨X.rep.addCursor, X.src, X.tgt⟩

lemma eq_of {h X u v} (p : B.Rep h X u v) : (B.portOf X).sub B.L h u = v :=
  (B.portOf X).eq_of_state B.L h p

variable [UltraResults] [SortTheorem]

def atH (h) : Cable.Transfer F (B.first h) (B.last h) where
  sub X := (B.portOf X).sub B.L h
  bot X := (B.portOf X).sub_bot B.L h
  top X := (B.portOf X).sub_top B.L h
  inf X := (B.portOf X).sub_inf B.L h
  sup X := (B.portOf X).sub_sup B.L h
  prod X Y := (B.portOf X).sub_prod B.L (B.portOf Y) h
  graph X Y f := (B.portOf X).sub_graph B.L (B.portOf Y) h
    (fun i => .exact _ (f i)) (.exact _ (Y.rep.limitHom X.rep f)) (Y.rep.limitHom_cls X.rep f)

theorem liveProof : B.Live where
  uniq p q := (B.eq_of p).symm.trans (B.eq_of q)
  exists_transfer h := ⟨B.atH h, fun X u => ((B.portOf X).rep B.L h u).state⟩
  cross {a b t X us vs _ _} pu pv p := by
    rw [← B.eq_of pu, ← B.eq_of pv]
    exact (B.portOf X).cross B.L us vs p
  lim_len {h X u _} p := by
    rw [← B.eq_of p]
    exact (B.portOf X).lon B.L h u

end Patchbay

namespace FixedBay

open CategoryTheory.Langlands

variable {U : UFrame I} (B : FixedBay U s)

abbrev wire (X : B.Row) := B.S.plan.wire X

abbrev portOf (X : B.Row) : Port U.fixedLens B.Ss B.S :=
  ⟨U.fixedCursor _, fun _ => B.wire X, B.wire X⟩

lemma rep_read (h) (X : B.Row) (u) :
    B.L.Rep (fun i => Em.state ((B.Ss i).W.read _ (u i)))
      (Em.state (B.S.W.read _ ((B.portOf X).sub B.L h u))) := by
  simp only [← Socket.view_wire]
  exact ((B.portOf X).rep B.L h u).state

variable [UltraResults] [SortTheorem]

def atH (h) : GPMap (B.first h) (B.last h) where
  sub {X} := (B.portOf X).sub B.L h
  bot X := (B.portOf X).sub_bot B.L h
  top X := (B.portOf X).sub_top B.L h
  inf {X} := (B.portOf X).sub_inf B.L h
  sup {X} := (B.portOf X).sub_sup B.L h
  prod {X Y} := (B.portOf X).sub_prod B.L (B.portOf Y) h
  graph {X Y} g := by
    obtain ⟨f, rfl⟩ := (B.wire Y).dual_surjective (B.wire X) g
    exact (B.portOf X).sub_graph B.L (B.portOf Y) h (fun _ => f) f
      (U.reps_fixed (A := (B.S.plan.label Y).lab) (B := (B.S.plan.label X).lab) f)

def provide : B.Transfer where
  atWidth := B.atH
  rep_view h {_} w u := by
    simp only [Socket.state_view]
    exact (B.rep_read h w.row u).push w.gate (fun _ => w.gate) (U.reps_fixed w.gate)
  sub_drop {_ _ _} q {X} := (B.portOf X).sub_drop B.L q
  len h {X} := (B.portOf X).lon B.L h

end FixedBay

omit [Env] in
public theorem patchTheorem [UltraResults] [SortTheorem] : PatchTheorem where
  live B := B.liveProof

omit [Env] in
public theorem fixedBayTheorem [UltraResults] [SortTheorem] : FixedBayTheorem where
  exists_transfer B := ⟨B.provide⟩

end OAI.NumberTheory.Langlands.EN

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open EN Filter
open scoped Topology

public theorem Well.exists_tank [Env] [UltraResults]
    {I : Type} {d : LabScale I} {p : ℕ} [Fact p.Prime] {e : I → PosReal}
    (w : Well d p e) (u : I → PosReal) : Nonempty (w.Tank u) := by
  have ht (A : Lab d.kit) :
      Tendsto (fun i => rate (w.geo i) (d.family.lens.seq A i) / (unitScale u).R i)
        d.U.f (𝓝 (d.rate A)) := by
    simp only [w.rates, unitScale.R, div_one]
    exact d.tendsto_rate A
  have hb : RateBound d.family.lens (unitScale u) w.geo :=
    fun A => ⟨d.rate A + 1, (ht A).eventually (ge_mem_nhds (lt_add_one _))⟩
  obtain ⟨G, ⟨L⟩⟩ := UltraResults.geo _ _ _ hb
  exact ⟨{ G := G
           control := L.control
           split := L.split
           L := L
           rates := fun A => tendsto_nhds_unique (L.rate A) (ht A) }⟩

end OAI.NumberTheory.Langlands.WeightMonodromy
