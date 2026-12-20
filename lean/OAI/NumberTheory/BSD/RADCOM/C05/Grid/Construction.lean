module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Approximation
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Packet
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Solve

/-!
# Construction of sections and volume approximation

Applying slow exhaustion and compatible tuple solvers.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Grid

open Sheet Filter Topology Exhaust
open scoped Classical

variable {T : Tower} {C : Sheet} {k : Kinds}
  {W : Grid T C} {s : Shape k} {rw : Bool} {m : ℝ}
  {F G P : Face} {A : HMat ℕ}

/-! ## Limit cone conventions -/

abbrev Limit (W : Grid T C) (d : Face → Prop) (A : HMat ℕ) (L : Cone C) : Prop :=
  W.IsLimit d A L.X L.π

theorem IsLimit.congr {d X p Y q} (l : W.IsLimit d A X p) (eq : Y = X)
    (e : ∀ ⦃F⦄, d F → q F = p F) :
    W.IsLimit d A Y q where
  on f := by rw [eq, e f]; exact l.on f
  res f g r := by rw [e f, e g]; exact l.res f g r
  ext hx hy h := by subst Y; exact l.ext hx hy fun _ f => by rw [← e f]; exact h f
  lift h := by
    subst Y
    obtain ⟨x, hx, t⟩ := l.lift h
    exact ⟨x, hx, fun _ f => by rw [e f]; exact t f⟩
  lift_arr a b := by
    subst Y
    obtain ⟨x, hx, t⟩ := l.lift_arr a b
    exact ⟨x, hx, fun _ f => by rw [e f]; exact t f⟩

theorem sections_X_eq :
    (W.sections s).X F A = (W.starCone s.Node F A).X := by
  simp only [sections, X, complete, starCone]
  by_cases h : s.Node F <;> simp [h]

theorem sections_res_eq (g : s.Node G) :
    (W.sections s).res F G A = (W.starCone s.Node F A).π G := by
  simp only [sections, complete, starCone]
  by_cases h : s.Node F <;> simp [h, g]

variable [C.Length] [C.Linear KB]

namespace IsGrid

variable (w : W.IsGrid s rw m)
include w

theorem star_of_exists (a : s.Valid rw A) {X p}
    (l : W.IsLimit (Star s.Node F) A X p) :
    W.Limit (Star s.Node F) A (W.starCone s.Node F A) := by
  unfold starCone
  split
  · next f =>
    have me : Star s.Node F F := ⟨f, .refl _⟩
    exact {
      on := fun g => w.res_on f g.1 g.2 a
      res := fun g h r => w.res_trans f g.1 h.1 g.2 r a
      lift := fun h => ⟨_, h.mem me, fun _ g => h.res me g g.2⟩
      lift_arr := fun t u => ⟨_, t me, fun _ g => u me g g.2⟩
      ext := fun hx hy h => by
        have e := h me
        dsimp only at *
        rwa [w.res_self f a, Ob.id_apply hx, Ob.id_apply hy] at e }
  exact Classical.epsilon_spec (p := W.Limit (Star s.Node F) A) ⟨⟨X,p⟩, l⟩

variable [HMat.RegionTheory] [C.Complete]

theorem closed {d x y} (a : s.Valid rw A) (sub : d ≤ s.Node)
    (hx : W.Compatible d A x) (hy : W.Compatible d A y) :
    Closed s A d (fun F => x F = y F) where
  forward g h r eq := by rw [← hx.res g h r, ← hy.res g h r, eq]
  backward g p l eq := by
    have on := w.res_on (sub _ g) (sub _ p) l.refines a
    apply (w.res_mono_node l (sub _ g) a).inj
    · rw [on.src]; exact hx.mem g
    · rw [on.src]; exact hy.mem g
    rw [hx.res g p l.refines, hy.res g p l.refines, eq]

variable (q : Sequence s F)

theorem determines_stage (a : s.Valid rw A) {n : ℕ} (h : q.threshold A ≤ n) :
    W.Determines A (· ∈ q.stage (q.threshold A)) (· ∈ q.stage n) := by
  induction n, h using Nat.le_induction with
  | base => exact .refl
  | succ n hn ih =>
    refine ih.trans ?_ (fun _ f => q.mono (Nat.le_succ _) f)
    intro x y hx hy e
    exact fun _ => q.step hn a.real (w.closed a (fun _ f => (q.star f).1) hx hy)
      (fun _ f => e f) _

theorem determines_star (a : s.Valid rw A) {n : ℕ} (h : q.threshold A ≤ n) :
    W.Determines A (· ∈ q.stage n) (Star s.Node F) := by
  intro x y hx hy e G g
  obtain ⟨j, m⟩ := q.cover g
  have sub : (· ∈ q.stage (max j n)) ≤ Star s.Node F := fun _ => q.star
  exact w.determines_stage q a (h.trans (le_max_right j n))
    (hx.restrict sub) (hy.restrict sub) (fun _ f => e (q.mono h f))
    (q.mono (le_max_left j n) m)

variable [C.Ab] [C.HonestMeets]

theorem solution (a : s.Valid rw A) :
    W.Limit (Star s.Node F) A (W.starCone s.Node F A) ∧
    Tendsto (fun n => (equations (q.stage n)).len W A) atTop (𝓝 (W.vol s F A)) ∧
    (∀ n ≥ q.threshold A, W.vol s F A ≤ (equations (q.stage n)).len W A) ∧
    ∀ n, (equations (q.stage n)).len W A ≤ m * (q.M * (1 + ‖A‖)^q.d) := by
  choose X p lim rk using fun n => Equations.solve w.toLaws
    (b := q.stage n) (fun _ g => (q.star g).1) a
  let t := q.threshold A
  have cover G : Star s.Node F G ↔ ∃ n, G ∈ q.stage (n+t) := by
    constructor
    · intro g
      obtain ⟨n,h⟩ := q.cover g
      exact ⟨n, q.mono (by omega) h⟩
    · rintro ⟨n,g⟩; exact q.star g
  have chain := limit_chain (d := Star s.Node F)
    (fun _ _ g h r => w.res_on g.1 h.1 r a) cover
    (fun _ _ h => q.mono (by omega))
    (fun n => by rw [zero_add]; exact w.determines_stage q a (by unfold t; omega))
    (fun n => lim (n+t))
  obtain ⟨Y, _, L, yc⟩ := chain
  have star := w.star_of_exists a L
  have v : W.vol s F A = Y.rk := by
    rw [vol, sections_X_eq]
    exact IsLimit.rk_eq star L
  simp only [← rk, v]
  refine ⟨star, (tendsto_add_atTop_iff_nat t).mp yc, fun n hn =>
    (lim n).rk_ge L (fun _ => q.star) (w.determines_star q a hn), fun n => ?_⟩
  have early (i) (hi : i ≤ q.threshold A) :
      (X i).rk ≤ m * (q.M * (1 + ‖A‖)^q.d) := by
    let : Fintype (equations (q.stage i)).α := FinsetCoe.fintype _
    rw [rk]
    apply (ResTest.len_bound ..).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (q.bound hi) w.mass_nonneg)
    change (∑ j : q.stage i, (W.X j A).rk) ≤ _
    rw [bulk, Finset.mul_sum, ← (q.stage i).sum_attach, Finset.attach_eq_univ]
    exact Finset.sum_le_sum fun j _ => (w.rk (q.star j.2).1 a).le
  rcases le_total n (q.threshold A) with hn|hn
  · exact early n hn
  exact ((lim _).rk_ge (lim n) (fun _ g => q.mono hn g)
      (w.determines_stage q a hn)).trans (early _ le_rfl)

theorem star_ok (f : s.IsFace F) (a : s.Valid rw A) :
    W.Limit (Star s.Node F) A (W.starCone s.Node F A) := by
  obtain ⟨q⟩ := sequence f
  exact (w.solution q a).1

theorem solved (f : s.IsFace F) (a : s.Valid rw A) :
    W.IsLimit (Star s.Node F) A ((W.sections s).X F A)
      (fun G => (W.sections s).res F G A) :=
  IsLimit.congr (w.star_ok f a) sections_X_eq (fun _ g => sections_res_eq g.1)

theorem mono_large (l : s.Large F P A) (a : s.Valid rw A) :
    ((W.sections s).res F P A).Mono := by
  have L := w.solved l.face a
  rw [Arr.mono_iff, (L.on ⟨l.point.node, l.refines⟩).src]
  intro x hx e
  have cl := w.closed a (fun _ g => g.1) (L.compatible x) (L.compatible 0)
  exact L.ext hx (Cut.zero_mem _) (fun _ g => cl.of_large a.real l (by simpa using e) g)

end IsGrid
end OAI.NumberTheory.BSD.RADCOM.C05.Grid

namespace OAI.NumberTheory.BSD.RADCOM.C05.Grid

public theorem volumeTheory [HMat.RegionTheory] : VolumeTheory where
  exists_tests f :=
    let ⟨q⟩ := Exhaust.sequence f
    ⟨{
      test := fun n => equations (q.stage n)
      threshold := q.threshold
      M := q.M
      d := q.d
      valid := fun _ => Equations.valid fun _ g => (q.star g).1
      estimate := fun w a => (w.solution q a).2 }⟩

/-! ## Action on sections -/

open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} {k : Kinds}
  {W : Grid T C} {s : Shape k} {rw : Bool} {m : ℝ}
  {F G H : Face} {A B : HMat ℕ}

theorem IsLimit.chosen {L : Cone C} {d : Face → Prop}
    (l : W.IsLimit d A L.X L.π) {X : C.Ob} {f : Face → C.Arr}
    (on : ∀ ⦃F⦄, d F → f F :ₒ X ⟶ W.X F A)
    (res : ∀ ⦃F G⦄, d F → d G → G.Refines F → W.res F G A ⊚ f F = f G) :
    (L.lift d X f :ₒ X ⟶ L.X) ∧ ∀ ⦃F⦄, d F → L.π F ⊚ L.lift d X f = f F :=
  Classical.epsilon_spec (l.lift_arr on res)

/-- An action on a pair of widths, lifted to sections. -/
structure Raised (W : Grid T C) (s : Shape k) (F : Face) (A B : HMat ℕ)
    (u : Face → C.Arr) (v : C.Arr) : Prop where
  node {G : Face} : s.Node G → u G :ₒ W.X G A ⟶ W.X G B
  res {G H : Face} : s.Node G → s.Node H → H.Refines G →
    W.res G H B ⊚ u G = u H ⊚ W.res G H A
  on : v :ₒ (W.sections s).X F A ⟶ (W.sections s).X F B
  square {G : Face} : Star s.Node F G →
    (W.sections s).res F G B ⊚ v = u G ⊚ (W.sections s).res F G A

theorem Raised.eval {u v} (r : Raised W s F A B u v) (g : Star s.Node F G) (x : C.El) :
    (W.sections s).res F G B (v x) = u G ((W.sections s).res F G A x) := by
  rw [← Arr.comp_apply, r.square g, Arr.comp_apply]

namespace IsGrid

variable [C.Length] [C.Complete] [C.HonestMeets] [C.Ab] [C.Linear KB] [HMat.RegionTheory]
  (w : W.IsGrid s rw m)

local notation "V" => Grid.sections W s

include w

theorem raise {u v} (f : s.IsFace F) (a : s.Valid rw A) (b : s.Valid rw B)
    (node : ∀ ⦃G⦄, s.Node G → u G :ₒ W.X G A ⟶ W.X G B)
    (res : ∀ ⦃G H⦄, s.Node G → s.Node H → H.Refines G →
      W.res G H B ⊚ u G = u H ⊚ W.res G H A)
    (yes : s.Node F → v = u F)
    (no : ¬s.Node F → v =
      (W.starCone s.Node F B).lift (Star s.Node F) (W.starCone s.Node F A).X
        (fun G => u G ⊚ (W.starCone s.Node F A).π G)) :
    Raised W s F A B u v := by
  by_cases h : s.Node F
  · rw [yes h]
    refine ⟨fun g => node g, fun g => res g, ?_, ?_⟩
    · rw [W.sections_X h]; exact node h
    · intro G g
      rw [W.sections_res h]
      exact res h g.1 g.2
  rw [no h]
  have la := w.star_ok f a
  have lb := w.star_ok f b
  obtain ⟨o, e⟩ := IsLimit.chosen lb (fun _ g => (node g.1).comp (la.on g)) (by
    intro G H g h r
    rw [← Arr.comp_assoc, res g.1 h.1 r, Arr.comp_assoc, la.res g h r])
  refine ⟨fun g => node g, fun g => res g, by rwa [sections_X_eq, sections_X_eq], ?_⟩
  intro G g
  rw [sections_res_eq g.1, sections_res_eq g.1]
  exact e g

theorem raise_d (f : s.IsFace F) (a : s.Valid rw A) {p} (t : s.Step rw p) :
    Raised W s F A (A+p.wt) (fun G => W.d G p A) ((V).d F p A) :=
  w.raise f a ((s.dom_closed rw).wall.step a t)
    (fun _ g => w.typed.d g a t) (fun _ _ g h r => w.res_d g h r a t)
    (fun h => by rw [W.sections_d h])
    (fun h => by simp [Grid.sections, complete, d, h])

theorem raise_mark (f : s.IsFace F) (a : s.Valid rw A) {L x} (l : s.Allows L) (hx : x ∈ T.H L) :
    Raised W s F A (A+L) (fun G => W.mark G L A x) ((V).mark F L A x) :=
  w.raise f a ((s.dom_closed rw).valid_add a l)
    (fun _ g => w.typed.mark g a l hx) (fun _ _ g h r => w.res_mark g h r a l hx)
    (fun h => by rw [W.sections_mark h])
    (fun h => by simp [Grid.sections, complete, h])

theorem raised_res (f : s.IsFace F) (g : s.IsFace G) (r : G.Refines F) (a : s.Valid rw A) :
    ((V).res F G A :ₒ (V).X F A ⟶ (V).X G A) ∧
    ∀ ⦃H⦄, Star s.Node G H →
      (V).res G H A ⊚ (V).res F G A = (V).res F H A := by
  have sub : Star s.Node G ≤ Star s.Node F := fun _ h => ⟨h.1, h.2.trans r⟩
  by_cases gn : s.Node G
  · rw [W.sections_X gn, W.sections_res gn]
    exact ⟨(w.solved f a).on ⟨gn, r⟩, fun _ h =>
      (w.solved f a).res ⟨gn, r⟩ (sub _ h) h.2⟩
  have fn : ¬ s.Node F := fun h => gn (h.of_refines g r)
  have defn : (V).res F G A =
      (W.starCone s.Node G A).lift (Star s.Node G) (W.starCone s.Node F A).X
        (W.starCone s.Node F A).π := by simp [Grid.sections, complete, fn, gn]
  have l := w.star_ok f a
  obtain ⟨on, e⟩ := IsLimit.chosen (w.star_ok g a) (fun _ h => l.on (sub _ h))
    (fun _ _ h i => l.res (sub _ h) (sub _ i))
  rw [defn, sections_X_eq, sections_X_eq]
  refine ⟨on, fun _ h => ?_⟩
  rw [sections_res_eq h.1, sections_res_eq h.1]
  exact e h


theorem raised_laws [T.BasicLaws] : (V).Laws (s.all rw) := by
  have typed : (V).Typed (s.all rw) := by
    intro _ e
    cases e with
    | wall f a p => exact (w.raise_d f a p).on
    | mark f a l hx => exact (w.raise_mark f a l hx).on
    | res f g r a => exact (w.raised_res f g r a).1
  refine Laws.of_anchor (s.all_closed rw) typed (N := s.Node) w.toLaws (V).res
    (fun _ _ _ f g r a => (w.solved f a).on ⟨g,r⟩)
    (fun _ _ _ _ f g r a p => (w.raise_d f a p).square ⟨g,r⟩)
    (fun _ _ _ _ _ f g r a l hx => (w.raise_mark f a l hx).square ⟨g,r⟩)
    (fun _ _ _ _ f g h r u a => (w.raised_res f g r a).2 ⟨h,u⟩) ?_
  intro F A f a _ _ _ o p eq
  apply o.ext p
  intro x _
  refine (w.solved f a).ext (o.apply_mem x) (p.apply_mem x) (fun _ i => ?_)
  rw [← Arr.comp_apply, eq i.1 i.2, Arr.comp_apply]

theorem raised_kills : (V).KillsMembers (s.all rw) := by
  intro F A p f a t m x
  have b := (s.all_closed rw).wall.step a t
  have r := w.raise_d f a t
  obtain ⟨P, l⟩ := Shape.IsFace.exists_large f b
  have node : Star s.Node F P := ⟨l.point.node,l.refines⟩
  have on := (w.solved f b).on node
  apply (w.mono_large l b).inj _ (Cut.zero_mem _)
  · rw [r.eval node, w.mem l.point.node a t (l.subset m), Ob.zero_apply, map_zero]
  · rw [on.src]; exact r.on.apply_mem x


theorem raised_pullback {D E : HMat ℕ} {i j u v r t x y}
    (f : s.IsFace F)
    (a : s.Valid rw A) (b : s.Valid rw B) (d : s.Valid rw D) (e : s.Valid rw E)
    (i' : Raised W s F A B i r) (j' : Raised W s F A D j t)
    (u' : Raised W s F B E u x) (v' : Raised W s F D E v y)
    (pb : ∀ ⦃G⦄, s.Node G → IsPullback (i G) (j G) (u G) (v G)) :
    IsPullback r t x y := by
  apply IsPullback.of_lift_el (i'.on.tgt.trans u'.on.src.symm)
    (j'.on.tgt.trans v'.on.src.symm)
  · apply (u'.on.comp i'.on).ext (v'.on.comp j'.on)
    intro z _
    rw [Arr.comp_apply, Arr.comp_apply]
    refine (w.solved f e).ext (u'.on.apply_mem _) (v'.on.apply_mem _) (fun G g => ?_)
    rw [u'.eval g, i'.eval g, v'.eval g, j'.eval g,
      ← Arr.comp_apply, (pb g.1).comm, Arr.comp_apply]
  · rw [Arr.mono_iff, Arr.src_pair, i'.on.src]
    intro z hz zero
    rw [← map_zero (r.pair t).run, i'.on.pair_apply j'.on, i'.on.pair_apply j'.on,
      Ob.zip_eq_iff (i'.on.apply_mem _) (j'.on.apply_mem _)
        (i'.on.apply_mem _) (j'.on.apply_mem _)] at zero
    refine (w.solved f a).ext hz (Cut.zero_mem _) (fun G g => ?_)
    have mem z : (V).res F G A z ∈ (i G).src.full := by
      rw [(i'.node g.1).src]; exact ((w.solved f a).on g).apply_mem z
    apply (pb g.1).inj (mem _) (mem _)
    · rw [← i'.eval g, ← i'.eval g, zero.1]
    · rw [← j'.eval g, ← j'.eval g, zero.2]
  · intro m n hm hn eq
    rw [u'.on.src] at hm
    rw [v'.on.src] at hn
    have lb := w.solved f b
    have ld := w.solved f d
    have lift_node G (g : Star s.Node F G) : ∃ z, z ∈ (i G).src.full ∧
        i G z = (V).res F G B m ∧ j G z = (V).res F G D n := by
      apply (pb g.1).lift_el
      · rw [(u'.node g.1).src]; exact (lb.on g).apply_mem m
      · rw [(v'.node g.1).src]; exact (ld.on g).apply_mem n
      rw [← u'.eval g, ← v'.eval g, eq]
    choose! z mem ez gz using lift_node
    have cz : W.Compatible (Star s.Node F) A z := by
      refine ⟨fun g => (i'.node g.1).src ▸ mem _ g, ?_⟩
      intro G H g h ref
      have on := w.res_on g.1 h.1 ref a
      apply (pb h.1).inj _ (mem H h)
      · rw [← Arr.comp_apply, ← i'.res g.1 h.1 ref, Arr.comp_apply,
          ez G g, ez H h, (lb.compatible m).res g h ref]
      · rw [← Arr.comp_apply, ← j'.res g.1 h.1 ref, Arr.comp_apply,
          gz G g, gz H h, (ld.compatible n).res g h ref]
      rw [(i'.node h.1).src]
      exact on.apply_mem _
    obtain ⟨p, hp, ep⟩ := (w.solved f a).lift cz
    rw [i'.on.src]
    refine ⟨p, hp, lb.ext (i'.on.apply_mem p) hm (fun G g => ?_),
      ld.ext (j'.on.apply_mem p) hn (fun G g => ?_)⟩
    · rw [i'.eval g, ep g, ez G g]
    · rw [j'.eval g, ep g, gz G g]

theorem raised_regular [T.BasicLaws] : (V).Regular (s.all rw) := by
  have d := s.all_closed rw
  apply w.raised_kills.regular d w.raised_laws
  · intro F f A p q a hp hq alt
    have b := d.wall.step a hp
    have c := d.wall.step a hq
    have r := w.raise_d f c hp
    rw [add_right_comm A q.wt p.wt] at r
    exact w.raised_pullback f a b c (d.wall.step b hq)
      (w.raise_d f a hp) (w.raise_d f a hq) (w.raise_d f b hq) r
      (fun _ g => w.lex g a hp hq alt)
  · intro F f A H x y a h hs pencil
    have b := d.valid_add a h
    exact w.raised_pullback f a b b (d.valid_add b h)
      (w.raise_mark f a h pencil.left) (w.raise_mark f a h pencil.right)
      (w.raise_mark f b h pencil.right) (w.raise_mark f b h pencil.left)
      (fun _ g => w.markLex g a h hs pencil)

end IsGrid

public theorem sectionsTheory [HMat.RegionTheory] : SectionsTheory where
  spec w := {
    regular := w.raised_regular
    limit := w.solved
    mono := w.mono_large }

end OAI.NumberTheory.BSD.RADCOM.C05.Grid
