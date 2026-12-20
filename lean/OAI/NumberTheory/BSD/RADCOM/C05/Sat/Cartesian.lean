module
public import OAI.NumberTheory.BSD.RADCOM.C05.Sat.Lift
public import OAI.NumberTheory.BSD.RADCOM.C05.Sat.Defect
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Equation
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# Pullbacks for grids

Smoothness and defect control for a grid obtained by pullback.
Compatibility of thin modification with left exact sequences.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Sat

open OAI.NumberTheory.HeckeWeil.AR Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} {k : Kinds}

variable {D : GridDom} {S P Q R : Grid T C}

/-- Cartesian square of grid morphisms. -/
structure Cartesian (D : GridDom) (S P Q R : Grid T C)
    (f g i j : Face → HMat ℕ → C.Arr) : Prop where
  hom_f : S.Hom D P f
  hom_g : S.Hom D Q g
  hom_i : P.Hom D R i
  hom_j : Q.Hom D R j
  sq {F A} : D.Node F → D.Valid A → IsPullback (f F A) (g F A) (i F A) (j F A)

section
open Arr Ob
variable {f g i j : Face → HMat ℕ → C.Arr} [C.Linear KB]

theorem Cartesian.smooth [T.Laws] (c : Cartesian D S P Q R f g i j)
    (d : D.Closed) (s : S.Typed D)
    (p : Smooth D P) (q : Smooth D Q) (r : Smooth D R) :
    Smooth D S where
  toLaws := by
    apply Grid.Laws.of_joint d s
    intro F A hf ha X a b ta tb e
    have := c.hom_f.on hf ha
    exact (c.sq hf ha).cancel (by wt) (by wt)
      (e p.toLaws c.hom_f) (e q.toLaws c.hom_g)
  mem {F A w} hf ha hw hm := by
    have hb := d.wall.step ha hw
    have tf := c.hom_f.on hf hb
    have tg := c.hom_g.on hf hb
    have tf' := c.hom_f.on hf ha
    have tg' := c.hom_g.on hf ha
    have := s.d hf ha hw
    apply (c.sq hf hb).cancel (by wt) (by wt)
    · rw [c.hom_f.d hf ha hw, p.mem hf ha hw hm]
      exact Arr.ext (by wt) (by wt) (by simp)
    · rw [c.hom_g.d hf ha hw, q.mem hf ha hw hm]
      exact Arr.ext (by wt) (by wt) (by simp)
  alt hf ha hw hm hv he := by
    have hb := d.wall.step ha hv
    have ts := s.d hf ha hv
    have tp := p.toLaws.typed.d hf ha hv
    have tq := q.toLaws.typed.d hf ha hv
    have tr := r.toLaws.typed.d hf ha hv
    have tf := c.hom_f.on hf ha
    have tg := c.hom_g.on hf ha
    have ti := c.hom_i.on hf ha
    have tf' := c.hom_f.on hf hb
    have tg' := c.hom_g.on hf hb
    have ti' := c.hom_i.on hf hb
    exact (c.sq hf ha).iso_lift (c.sq hf hb)
      (p.alt hf ha hw hm hv he) (q.alt hf ha hw hm hv he) (r.alt hf ha hw hm hv he)
      (by wt) (by wt) (by wt) (by wt)
      (c.hom_f.d hf ha hv).symm (c.hom_g.d hf ha hv).symm
      (c.hom_i.d hf ha hv).symm (c.hom_j.d hf ha hv).symm

theorem Cartesian.defect [C.Length] (c : Cartesian D S P Q R f g i j)
    (d : D.Closed) (s : S.Typed D)
    (p : Smooth D P) (q : Smooth D Q) (r : Smooth D R)
    {F : Face} {t : Trial T} (ht : t.Valid D F) :
    (t.line S F).defect ≤
      (t.line P F).defect + (t.line Q F).defect + (t.line R F).defect := by
  have cp := ht.complex d p
  have cq := ht.complex d q
  have cr := ht.complex d r
  have tp := p.toLaws.typed
  have tq := q.toLaws.typed
  have tr := r.toLaws.typed
  apply ht.cases_shape d
  · intro G A B x y hf hg ha hb hx hy e
    have aux {W V : Grid T C} {a} (w : W.Typed D) (v : V.Typed D)
        (h : W.Hom D V a) :
        Line.Hom (t.line W F) (t.line V F) (a F A) (a F B) (a G B) := by
      rw [e W, e V]
      exact .path (hx.on w) (hy.on w) (hx.on v) (hy.on v)
        (h.on hf ha) (h.on hf hb) (h.on hg hb) (hx.comm h) (hy.comm h)
    exact (Line.pullback cp cq cr
      (aux s tp c.hom_f) (aux s tq c.hom_g)
      (aux tp tr c.hom_i) (aux tq tr c.hom_j)
      (c.sq hf ha) (c.sq hf hb) (c.sq hg hb)).2
  · intro A B B' X x y z l hf ha hb hb' hX hx hy hz hl e
    have aux {W V : Grid T C} {a} (w : W.Typed D) (v : V.Typed D)
        (h : W.Hom D V a) :
        Line.Hom (t.line W F) (t.line V F) (a F A) (a F B ⊞ a F B') (a F X) := by
      rw [e W, e V]
      exact .fork (hx.on w) (hy.on w) (hz.on w) (hl.on w)
        (hx.on v) (hy.on v) (hz.on v) (hl.on v)
        (h.on hf ha) (h.on hf hb) (h.on hf hb') (h.on hf hX)
        (hx.comm h) (hy.comm h) (hz.comm h) (hl.comm h)
    exact (Line.pullback cp cq cr
      (aux s tp c.hom_f) (aux s tq c.hom_g)
      (aux tp tr c.hom_i) (aux tq tr c.hom_j)
      (c.sq hf ha) ((c.sq hf hb).plus (c.sq hf hb')) (c.sq hf hX)).2

end

variable {d : Dial k} {s : Finset ℕ} {v : QRow ℕ} {n : ℕ}

theorem Thin.cartesian [C.Linear KB] (t : Thin d s n P S)
    (w : P.Laws (dom k s)) (r : (k.coord s).Ray v) :
    Cartesian (chart d s v) S (first P v n) (first P v n) (second P v n)
      (t.f v) (t.g v) (u P v n) (z P v n) where
  hom_f := t.hom_f r
  hom_g := t.hom_g r
  hom_i := (hom_u w r n).restrict chart_le
  hom_j := (hom_z w r n).restrict chart_le
  sq := t.sq r

/-- Thin modification lifts a left exact sequence. -/
theorem Thin.left [C.Length] [C.Ranked] {P' Q' R' : Grid T C}
    (p : Thin d s n P P') (q : Thin d s n Q Q') (r : Thin d s n R R')
    (h : Left (dom k s) P Q R) :
    Left (dom k s) P' Q' R' := by
  obtain ⟨x, y, hx, hy, e⟩ := h
  obtain ⟨a, ax⟩ := p.exists_lift q hx
  obtain ⟨b, by'⟩ := q.exists_lift r hy
  refine ⟨a, b, ax.hom hx, by'.hom hy, ?_⟩
  intro F A hf ha
  rcases Shape.Node.cases hf with hp | hc
  · rw [ax.point hp, by'.point hp]
    exact e hf ha
  have hv := d.ray hc
  have m : Here d s (d.v s F) F := .inr ⟨hc, rfl⟩
  have b1 := (fee_valid hv n).add ha
  have b2 := ((fee_valid hv n).add (fee_valid hv n)).add ha
  refine Line.pullback_lex (e hf b1) (e hf b1) (e hf b2) ?_ ?_ ?_ ?_
    (p.sq hv m ha) (q.sq hv m ha) (r.sq hv m ha)
  · exact .path (ax.on hf ha) (by'.on hf ha) (hx.on hf b1) (hy.on hf b1)
      (p.on_f hv m ha) (q.on_f hv m ha) (r.on_f hv m ha)
      (ax.comm_f hv m ha).symm (by'.comm_f hv m ha).symm
  · exact .path (ax.on hf ha) (by'.on hf ha) (hx.on hf b1) (hy.on hf b1)
      (p.on_g hv m ha) (q.on_g hv m ha) (r.on_g hv m ha)
      (ax.comm_g hv m ha).symm (by'.comm_g hv m ha).symm
  · exact .path (hx.on hf b1) (hy.on hf b1) (hx.on hf b2) (hy.on hf b2)
      (u_on p.typedW hv hf ha n) (u_on q.typedW hv hf ha n) (u_on r.typedW hv hf ha n)
      (comm_u hx hv hf ha n).symm (comm_u hy hv hf ha n).symm
  · exact .path (hx.on hf b1) (hy.on hf b1) (hx.on hf b2) (hy.on hf b2)
      (z_on p.typedW hv hf ha n) (z_on q.typedW hv hf ha n) (z_on r.typedW hv hf ha n)
      (comm_z hx hv hf ha n).symm (comm_z hy hv hf ha n).symm

/-! ## Smoothness of modifications by gluing -/

variable {W V : Grid T C} {F : Face} {A : HMat ℕ} {r : Trial T}

section
variable [C.Linear KB]

private theorem Smooth.shift_chart (w : Smooth (dom k s) W)
    (b : (k.coord s).Valid true A) : Smooth (chart d s v) (W.shift A) where
  toLaws := (w.toLaws.shift b.dom_shift).restrict chart_le
  mem hf ha hp hm := by
    rw [Grid.shift_d, w.mem (Here.node hf) (b.add ha) hp hm,
      Grid.shift_X, Grid.shift_X, add_assoc]
  alt hf ha hp hm := w.alt (Here.node hf) (b.add ha) hp hm

/-- Smoothness can be tested chartwise. Each law only touches a base
node and nodes refining it. -/
private theorem smooth_glue
    (h : ∀ ⦃F⦄, (k.coord s).Node F →
      ∃ v, Here d s v F ∧ Smooth (chart d s v) V) :
    Smooth (dom k s) V where
  wall hf := by
    obtain ⟨_, m, b⟩ := h hf
    exact b.wall m
  mark hf := by
    obtain ⟨_, m, b⟩ := h hf
    exact b.mark m
  linear hf := by
    obtain ⟨_, m, b⟩ := h hf
    exact b.linear m
  res_on hf hg r := by
    obtain ⟨_, m, b⟩ := h hf
    exact b.res_on m (m.forward hg r) r
  res_self hf := by
    obtain ⟨_, m, b⟩ := h hf
    exact b.res_self m
  res_trans hf hg hh r s := by
    obtain ⟨_, m, b⟩ := h hf
    exact b.res_trans m (m.forward hg r) ((m.forward hg r).forward hh s) r s
  res_d hf hg r := by
    obtain ⟨_, m, b⟩ := h hf
    exact b.res_d m (m.forward hg r) r
  res_mark hf hg r := by
    obtain ⟨_, m, b⟩ := h hf
    exact b.res_mark m (m.forward hg r) r
  mem hf := by
    obtain ⟨_, m, b⟩ := h hf
    exact b.mem m
  alt hf := by
    obtain ⟨_, m, b⟩ := h hf
    exact b.alt m

theorem Ready.exists_thin [T.Laws] [C.Reg] [C.Length] (w : Ready d s W) (n : ℕ) :
    ∃ V, Nonempty (Thin d s n W V) ∧ Smooth (dom k s) V := by
  by_cases ex : ∃ v, (k.coord s).Ray v
  swap
  · exact ⟨W, ⟨.self w.toLaws (fun _ _ r => (ex ⟨_, r⟩).elim) d n⟩, w.toSmooth⟩
  obtain ⟨V, ⟨t⟩⟩ := Sat.exists_thin w.toLaws
    (fun _ hf _ _ _ ha hp hq he => wall_pull w.toLaws ((k.coord s).dom_closed true)
      hf.node ha hp hq (w.point hf ⟨hf.node, ha, hp, hq, he⟩))
    d n
  refine ⟨V, ⟨t⟩, smooth_glue (d := d) ?_⟩
  intro F hf
  obtain ⟨v, hv, m⟩ : ∃ v, (k.coord s).Ray v ∧ Here d s v F := by
    rcases hf.cases with hp | hc
    · obtain ⟨v, r⟩ := ex
      exact ⟨v, r, .inl hp⟩
    · exact ⟨_, d.ray hc, .inr ⟨hc, rfl⟩⟩
  have b := fee_valid hv n
  exact ⟨v, m, (t.cartesian w.toLaws hv).smooth chart_closed
    (t.typedV.restrict chart_le) (w.toSmooth.shift_chart b)
    (w.toSmooth.shift_chart b) (w.toSmooth.shift_chart (b.add b))⟩

end

/-! ## Ranks and limiting estimates -/

theorem Thin.point_line (t : Thin d s n W V) (hf : (k.coord s).Point F) :
    r.line V F = r.line W F := by
  have wall (w A) : V.d F w A = W.d F w A :=
    t.point_arrow (e := .wall F w A) hf
  have mark (H A x) : V.mark F H A x = W.mark F H A x :=
    t.point_arrow (e := .mark F H A x) hf
  have res (G A) : V.res F G A = W.res F G A :=
    t.point_arrow (e := .res F G A) hf
  cases r <;> simp only [Trial.line, wall, mark, res]

theorem Trial.Valid.chart_local (ht : r.Valid (dom k s) F) (m : Here d s v F) :
    r.Valid (chart d s v) F := by
  cases r with
  | wall => exact ⟨m, ht.2⟩
  | mark => exact ⟨m, ht.2⟩
  | cut =>
    obtain ⟨_, ha, hp, hn, hg⟩ := ht
    exact ⟨m, ha, hp, hn, m.forward hg (Face.refines_insert ..)⟩

theorem second_eq : second W v n = first W v (n+n) := by
  simp [second, first, fee, p, Wall.wt, add_smul]

variable [C.Length]

theorem Thin.rank (t : Thin d s n W V) (hc : (k.coord s).Curve F)
    (ha : (k.coord s).Valid true A) :
    (V.X F A).rk = len (spin W F A (d.v s F) n).ker := by
  have hv := d.ray hc
  have m : Here d s (d.v s F) F := .inr ⟨hc, rfl⟩
  have pb := t.sq hv m ha
  calc
    _ = len (((t.f (d.v s F) F A).pair (t.g (d.v s F) F A)).im) := by
      rw [Arr.len_im, pb.mono.len_eq, Arr.src_pair, (t.on_f hv m ha).src]
    _ = _ := congrArg len pb.exact.eq

open Filter Topology

variable [C.Linear KB] {Vs : ℕ → Grid T C}

/-- Convergence of trial defects of modifications of a ready grid,
including for trials on curves. -/
theorem Ready.mod_defect (w : Ready d s W)
    (t : ∀ n, Thin d s n W (Vs n)) (sm : ∀ n, Smooth (dom k s) (Vs n))
    (ht : r.Valid (dom k s) F) :
    Tendsto (fun n => (r.line (Vs n) F).defect) atTop (𝓝 0) := by
  rcases Shape.Node.cases ht.1 with hp | hc
  · simpa only [fun n => (t n).point_line (r := r) hp, (w.point hp ht).defect] using
      (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))
  have h := w.defect hc ht
  have h' := h.comp (show Tendsto (fun n => n+n) atTop atTop from
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id)
  have lo (n) := (ht.complex ((k.coord s).dom_closed true) (sm n)).nonneg
  have hi := (h.add h).add h'
  rw [zero_add, zero_add] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi lo
  intro n
  have hv := d.ray hc
  have m : Here d s (d.v s F) F := .inr ⟨hc, rfl⟩
  have b := fee_valid hv n
  have hi := ((t n).cartesian w.toLaws hv).defect chart_closed
    ((t n).typedV.restrict chart_le) (w.toSmooth.shift_chart b)
    (w.toSmooth.shift_chart b) (w.toSmooth.shift_chart (b.add b))
    (ht.chart_local m)
  rw [second_eq] at hi
  exact hi

end OAI.NumberTheory.BSD.RADCOM.C05.Sat
