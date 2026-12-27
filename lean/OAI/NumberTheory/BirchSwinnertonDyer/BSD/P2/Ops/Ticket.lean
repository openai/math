module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Gate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.PivotCover
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Master


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

open Classical

variable {I K : Type} {z : Ribbon} {D : Finset (Coord I K)}
variable {r : ℝ}


namespace Ctx

def On (D : Finset (Coord I K)) (c : Ctx z I K) := ∀ i ∉ D, c i = 0

lemma On.add {c c' : Ctx z I K} (h : c.On D) (h' : c'.On D) : (c+c').On D :=
  fun i hi => by simp [h i hi,h' i hi]

lemma on_box {B : Box (Coord I K)} (h : B.On D) : (box (z:=z) B).On D :=
  fun i hi => by simp [h i hi]

lemma on_only {i} (hi : i ∈ D) (p) : (only (z:=z) i p).On D :=
  fun j hj => by simp [(ne_of_mem_of_not_mem hi hj).symm]

end Ctx

lemma Gate.on_leaf (g : Gate z D r) (e) : (g.leaf e).On D :=
  (Ctx.on_box g.on_rail).add (Ctx.on_only g.hj _)

namespace Gates

variable (t : Gates z D r) {E : Finset (Box (Coord I K))}

abbrev c := Circuit.build t
abbrev Pin (t : Gates z D r) (E : Finset (Box (Coord I K))) := t.c.Pin E

def bind (e : ℝ) (H : Box (Coord I K)) : t.Pin E → Box (Coord I K)
  | .head => H
  | .error k => k
  | .node _ => patch D (r+e)

lemma on_bind {H} (hH : H.On D) (hE : ∀ B ∈ E, B.On D) (e) (i : t.Pin E) :
    (t.bind e H i).On D := by
  cases i with
  | head => exact hH
  | error k => exact hE _ k.2
  | node _ => exact Box.on_patch

end Gates

lemma Dial.push_head {A L : Type*} [Ring A] [Lattice L] [OrderBot L] (d : Dial z D A L)
    {t : Gates z D r} {e} {E : Finset (Box (Coord I K))} {x : t.Pin E → A} {S : L} {B}
    (h : t.c.Linked x)
    (leaf : ∀ i, d.push (x (t.c.leafPin i)) S ≤ d.step (t.c.label i) e)
    (err : ∀ k, d.push (x (.error k)) S ≤ d.W (k.val+B)) :
    d.push (x .head) S ≤ d.act t e ⊔ E.sup (fun C => d.W (C+B)) :=
  (Circuit.push_head d.toGauge S (fun g => d.step g e) _ t x h leaf err).trans
    (sup_le_sup le_rfl (Finset.sup_le fun k _ => Finset.le_sup (f:=fun C => d.W (C+B)) k.2))

open _root_.CategoryTheory CategoryTheory SharedCat
open Medium.Patch

namespace Master

variable [Fintype I] [Fintype K]
variable {C : Type} [SmallCategory C] [Abelian C] [LengthInf C]
variable {m : Medium C} (s : Master z I K m)
variable {F H : Box (Coord I K)} {E : Finset (Box (Coord I K))}

def scene (D : Finset (Coord I K)) (F : Box (Coord I K)) : Dial z D s.A m.Patch :=
  s.dial.freeze (Finset.subset_univ D) F

abbrev stage (D) := s.scene D (.cube 1)

lemma density_stage : (s.stage D).density = 1 := by
  change 1 * (Box.cube 1).volOn (Finset.univ \ D) = _
  simp [Box.cube_volOn]

lemma scene_read (x) : (s.scene D F).read x = s.space (.mix D x (.box F)) := by
  rw [scene,s.dial.read_freeze,s.dial_read]

lemma scene_W (H) : (s.scene D F).W H = s.space (.box (.mix D H F)) := rfl

lemma spectator {c c' : Ctx z I K} (hc : c.On D) {δ} (hδ : 0 ≤ δ)
    (hle : c' ≤ c + .box (.ball δ)) :
    (s.scene D (.cube δ)).read c' ≤ s.space (c + .box (.ball δ)) := by
  rw [scene_read]
  apply s.mono
  intro i
  by_cases hi : i ∈ D
  · rw [Ctx.mix_mem hi]
    exact hle i
  · simpa [hi, hc i hi] using Box.cube_le_ball hδ i

lemma spectator_self {c : Ctx z I K} (hc : c.On D) {δ} (hδ : 0 ≤ δ) :
    (s.scene D (.cube δ)).read c ≤ s.space (c + .box (.ball δ)) :=
  s.spectator hc hδ (le_add_of_nonneg_right
    (by rw [← Ctx.box_zero,Ctx.box_le_box]; exact Box.ball_nonneg hδ))

lemma fits_scene {a} {c : Ctx z I K} (h : s.Fits a c) (hc : c.On D) (p) :
    (s.scene D F).push a ((s.scene D F).read p) ≤ (s.scene D F).read (p+c) := by
  rw [scene_read,scene_read]
  refine (h _).trans_eq (congrArg _ ?_)
  funext i
  by_cases hi : i ∈ D
  · simp [hi]
  · simp [hi,hc i hi]

def spaceAt (t : Gates z D r) (e : ℝ) (E : Finset (Box (Coord I K))) (H F) :=
  (s.scene D F).W H ⊓ ((s.scene D F).act t e ⊔ E.sup (s.scene D F).W)

variable {t : Gates z D r} {e : ℝ}

lemma size_spaceAt :
    (s.spaceAt t e E H F).size = (s.spaceAt t e E H (.cube 1)).size * F.volOn (Finset.univ \ D) := by
  have encode : ∃ a : LatTerm (Ctx z I K), ∀ B,
      (s.scene D B).act t e ⊔ E.sup (s.scene D B).W = a.eval (s.scene D B).read := by
    induction E using Finset.induction_on with
    | empty =>
      exact ⟨t.map (·.leaf e), fun _ => by
        rw [Finset.sup_empty,sup_bot_eq,LatTerm.eval_map]
        rfl⟩
    | insert H _ _ ih =>
      obtain ⟨a,ha⟩ := ih
      exact ⟨.sup (.atom (.box H)) a, fun B => by
        rw [Finset.sup_insert,sup_left_comm,ha,LatTerm.eval,LatTerm.eval,Dial.read_box]⟩
  obtain ⟨a,ha⟩ := encode
  have rep B : s.spaceAt t e E H B =
      s.dial.showing D B (.inf (.atom (.box H)) a) := by
    rw [spaceAt,ha,← Dial.read_box,Dial.showing,LatTerm.eval,LatTerm.eval]
    rw [scene,funext (s.dial.read_freeze _ _)]
  rw [rep,rep]
  exact s.dial.size_showing ..

/-- FM feasibility of the circuit. A positive head image stays positive
with arbitrarily short positive fixed intervals. -/
lemma feasible (hr : 0 ≤ r) (he : 0 ≤ e) (h : s.spaceAt t e E H (.cube 1) ≠ ⊥) {δ} (hδ : 0 < δ) :
    let d := s.scene D (.cube δ)
    ∃ x : t.Pin E → m.M, (∀ i, x i ∈ d.W (t.bind e H i)) ∧
      (∀ i, x (t.c.leafPin i) ∈ d.step (t.c.label i) e) ∧
      t.c.Linked x ∧ x .head ≠ 0 := by
  intro d
  have pos : 0 < (s.spaceAt t e E H (.cube δ)).size := by
    rw [s.size_spaceAt,Box.cube_volOn,max_eq_left hδ.le]
    exact mul_pos (by simpa using size_strictMono (bot_lt_iff_ne_bot.mpr h)) (by positivity)
  have : ∃ y ∈ s.spaceAt t e E H (.cube δ), y ≠ 0 := by
    by_contra! h
    rw [le_bot_iff.mp (le_iff_mem.mpr fun y hy => (mem_bot _).mpr (h y hy)),size_bot] at pos
    exact lt_irrefl _ pos
  obtain ⟨y,hy,ne⟩ := this
  change y ∈ d.W H ⊓ (d.act t e ⊔ E.sup d.W) at hy
  rw [mem_inf,mem_sup] at hy
  obtain ⟨hy,p,hp,q,hq,hpq⟩ := hy
  obtain ⟨z,hz,hz'⟩ := (mem_finset_sup ..).mp hq
  obtain ⟨u,hu,hp,ub,ul⟩ := Circuit.assigns (fun h hx => le_iff_mem.mp h hx) ((mem_sup ..).mp)
    (fun g => d.step g e) (fun g => d.step_le g hr he) t hp
  refine ⟨(fun
    | .head => y
    | .error k => -z k
    | .node i => u i), ?_, ul, (Circuit.linked_iff ..).mpr ⟨hu,?_⟩, ne⟩
  · rintro (_|k|i)
    · exact hy
    · exact neg_mem _ (hz k k.2)
    · exact ub i
  · change u (Circuit.build t).root = y + ∑ k : E, -z k
    rw [hp,Finset.sum_neg_distrib,Finset.sum_coe_sort _ z,hz',← hpq,add_neg_cancel_right]

private lemma lift (hr : 0 ≤ r) (onH : H.On D) (onE : ∀ B ∈ E, B.On D)
    (h : s.spaceAt t 0 E H (.cube 1) ≠ ⊥) :
    ∃ x : t.Pin E → s.A, t.c.Linked x ∧ s.Pure (x .head) ∧
      s.board.Bounds (x .head) H ∧
      (∀ k, s.board.Bounds (x (.error k)) k) ∧
      (∀ i, s.Fits (x (t.c.leafPin i)) ((t.c.label i).leaf 0)) := by
  let tag : t.Pin E → Ctx z I K := Function.extend t.c.leafPin
    (fun i => (t.c.label i).leaf 0) (fun j => .box (t.bind 0 H j))
  have good i : tag (t.c.leafPin i) = (t.c.label i).leaf 0 :=
    t.c.inj_leafPin.extend_apply ..
  have bad {j} (hj : ¬ ∃ i, t.c.leafPin i = j) :
      tag j = .box (t.bind 0 H j) := Function.extend_apply' _ _ _ hj
  let eq : Eqs (t.Pin E) := fun S T => ∃ i, S = {i} ∧ t.c.Link i T
  have hp : Possible (s.pad tag) eq .head := by
    refine possible_of_all fun δ hδ => ?_
    obtain ⟨x,hx,hl,he,hn⟩ := s.feasible hr le_rfl h hδ
    refine ⟨x,fun j => ?_,?_,hn⟩
    · unfold Theater.pad
      by_cases hj : ∃ i, t.c.leafPin i = j
      · obtain ⟨i,rfl⟩ := hj
        rw [good]
        exact le_iff_mem.mp (s.spectator_self (Gate.on_leaf _ _) hδ.le) (hl i)
      · rw [bad hj]
        apply le_iff_mem.mp (s.spectator_self (Ctx.on_box (t.on_bind onH onE _ _)) hδ.le)
        simpa using hx j
    · rintro _ T ⟨i,rfl,hi⟩
      simpa using he i T hi
  obtain ⟨x,hx,he,hu⟩ := s.witness.solve hp
  refine ⟨x,fun i T hi => ?_,hu, (hx .head).bounds ?_,fun k => (hx (.error k)).bounds ?_,fun i => ?_⟩
  · simpa using he _ _ ⟨i,rfl,hi⟩
  · exact (bad (by simp [Circuit.leafPin])).le
  · exact (bad (by simp [Circuit.leafPin])).le
  · rw [← good]; exact hx _

lemma bounds_scene {a} (h : s.board.Bounds a H) (hh : H.On D) :
    (s.scene D F).Bounds a H :=
  h.freeze hh (Finset.subset_univ _) _

lemma tile_arrow {a} (h : s.board.Bounds a H) (hh : H.On D) (ha : s.Pure a) :
    (s.stage D).TileArrow H a := by
  refine ⟨s.bounds_scene h hh, fun _ => ha.size_push _,fun x hx => ?_⟩
  obtain ⟨b,hb,hu⟩ := s.witness.translation (Ctx.flat_pointBox x)
  have on : (pointBox x).On D := fun i hi => by simp [hx i hi]
  exact ⟨b,hu,Commute.all .., (s.bounds_scene (hb.bounds le_rfl) on).push_point hu⟩

lemma tickets (t : Gates z D r) (hr : 0 < r) (he : 0 < e) :
    (s.stage D).Tickets r e ((s.stage D).act t 0) ((s.stage D).act t e) := by
  refine ⟨s.density_stage,hr,(s.stage D).act_base hr.le t,he,?_⟩
  intro E hE H hH h
  have onH := Box.on_patch.of_le hH
  have onE := fun B h => Box.on_patch.of_le (hE B h)
  obtain ⟨x,hx,hu,hh,he,hl⟩ := s.lift (t:=t) hr.le onH onE h
  refine ⟨_,s.tile_arrow hh onH hu,fun δ hδ hδ' => ?_⟩
  refine Dial.push_head _ hx (fun i => ?_) (fun k => ?_)
  · rw [← Dial.read_box]
    refine (s.fits_scene (hl i) (Gate.on_leaf _ _) _).trans ?_
    refine le_trans ?_ ((s.stage D).step_mono _ hδ')
    rw [Dial.step,Gate.leaf,Gate.leaf,← add_assoc,← Ctx.box_add,add_comm (patch D δ),
      Gate.rail_add _ le_rfl hδ.le,zero_add]
  · rw [add_comm]
    exact s.bounds_scene (he k) (onE _ k.2) _

end Master

/-- One test of term length, as input for prescription. -/
structure Take (z : Ribbon) (I K : Type) where
  D : Finset (Coord I K)
  active : D.Nonempty
  card : D.card ≤ 2
  n : ℕ
  pos : 0 < n
  t : Gates z D n
  e : ℝ
  he : 0 < e

namespace Master

variable [Fintype I] [Fintype K]
variable {C : Type} [SmallCategory C] [Abelian C] [LengthInf C]
variable {m : Medium C} (s : Master z I K m)

theorem prescribe (a : Take z I K) :
    let d := s.stage a.D
    ∃ p : Targets a.D (patch a.D (a.n+a.e)),
      (∀ B ∈ p.get, B ≤ patch a.D a.n) ∧
      d.size (d.act a.t 0) - a.e ≤ p.gross ∧
      d.W (patch a.D (a.n+a.e)) ≤ d.act a.t a.e ⊔ p.error.sup d.W :=
  (s.tickets a.t (Nat.cast_pos.mpr a.pos) a.he).prescribe a.he

def targets (a : Take z I K) := (s.prescribe a).choose

lemma lots (a : Take z I K) :
    (s.stage a.D).size ((s.stage a.D).act a.t 0) - a.e ≤ (s.targets a).gross :=
  (s.prescribe a).choose_spec.2.1

structure Request extends Take z I K where
  x : Coord I K → ℝ
  here : (s.targets toTake).Interior x

namespace Request

variable {s} (q : s.Request)

def E := (s.targets q.toTake).error
abbrev Pin := q.t.Pin q.E
abbrev Leaf := q.t.c.Leaf
abbrev Packet := q.Pin ⊕ q.Leaf

abbrev gate := q.t.c.label

abbrev leafPin := q.t.c.leafPin (E:=↥q.E)

lemma cover :
    let d := s.stage q.D
    d.W (patch q.D (q.n+q.e)) ≤ d.act q.t q.e ⊔ q.E.sup d.W :=
  (s.prescribe q.toTake).choose_spec.2.2

lemma e_sub (B) (h : B ∈ q.E) : B ≤ patch q.D (q.n+q.e) :=
  (s.targets q.toTake).sub B ((s.targets q.toTake).errors h)

def box : q.Packet → Box (Coord I K)
  | .inl i => q.t.bind q.e (pointBox q.x) i
  | .inr i => (q.gate i).rail q.e

def shift (v) := q.box v + pointBox (-q.x)

lemma on_box (v) : (q.box v).On q.D := by
  have hp : (pointBox q.x).On q.D := fun i hi => by simp [q.here.off i hi]
  rcases v with i | i
  · exact q.t.on_bind hp (fun B h => Box.on_patch.of_le (q.e_sub B h)) _ i
  · exact (q.gate i).on_rail

lemma on_shift (v) : (q.shift v).On q.D :=
  (q.on_box v).add fun i hi => by simp [q.here.off i hi]

end Request

end Master

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
