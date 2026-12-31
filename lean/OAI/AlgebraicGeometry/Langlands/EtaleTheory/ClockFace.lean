module

public import Mathlib.Data.ZMod.Basic
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.KStep
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Pre

/-!
# An additive character from changes of frame

On a chart covering the space we have an additive phase per probe, in
ZMod m, such that differences on overlaps are locally constant. Construct
a rank-two unipotent lisse sheaf, yielding a corresponding character of
loops.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false

open CategoryTheory Site Topology Filter NumberTheory.Langlands.AG.Space

structure ClockFace (S : Site) {X Y : Spc} (f : Y ⟶ X) (m : ℕ) where
  chart : S.Chart f
  surj : Function.Surjective (Pt.map (S := S) · f)
  val : S.Pt Y → ZMod m
  change_loc {U} (u v : U ⟶ Y) (e : u ≫ f = v ≫ f) (p : S.Pt U) :
    ∀ᶠ q in 𝓝 p, val (q.map u) - val (q.map v) = val (p.map u) - val (p.map v)

namespace ClockFace

abbrev Two (m : ℕ) := ULift.{1} (ZMod m × ZMod m)

variable {S : Site} {X Y : Spc} {f : Y ⟶ X} {m : ℕ} (c : ClockFace S f m)

def turn (t : ZMod m) : Two m →+ Two m where
  toFun x := ⟨x.down.1,x.down.2 + t * x.down.1⟩
  map_zero' := by simp; rfl
  map_add' x y := by
    apply ULift.ext
    refine Prod.ext rfl ?_
    change x.down.2 + y.down.2 + t * (x.down.1 + y.down.1) =
      x.down.2 + t * x.down.1 + (y.down.2 + t * y.down.1)
    rw [mul_add]
    abel

lemma turn_add (t u : ZMod m) (x : Two m) :
    turn t (turn u x) = turn (t+u) x := by
  apply ULift.ext
  refine Prod.ext rfl ?_
  simp [turn,add_mul]
  abel

lemma turn_bijective (t : ZMod m) : Function.Bijective (turn t) := by
  have (x : Two m) : turn 0 x = x := by simp [turn]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨turn (-t),fun x => by rw [turn_add,neg_add_cancel,this],
     fun x => by rw [turn_add,add_neg_cancel,this]⟩

def rule : Sh.Rule (fun _ : S.Pt X => Two m) :=
  fun U u s => ∀ ⦃V⦄ (v : V ⟶ U) (w : V ⟶ Y), w ≫ f = v ≫ u →
    ∀ p : S.Pt V, ∀ᶠ q in 𝓝 p, turn (-c.val (q.map w)) (s (q.map v)) =
      turn (-c.val (p.map w)) (s (p.map v))

def frame (x : Two m) (q : S.Pt Y) : Two m := turn (c.val q) x

lemma frame_mem (x) : c.rule f (c.frame x) := by
  intro _ v w e p
  filter_upwards [c.change_loc v w e.symm p] with q h
  simp only [frame,turn_add]
  congr 2
  rw [add_comm, ← sub_eq_add_neg, h, sub_eq_add_neg, add_comm]

lemma rule_lc {U} {u : U ⟶ X} {s}
    (hs : c.rule u s) (h : Two m → Prop)
    (inv : ∀ t x, h (turn t x) ↔ h x)
    (p) (hp : h (s p)) :
    ∀ᶠ q in 𝓝 p, h (s q) := by
  obtain ⟨_,e⟩ := c.surj (p.map u)
  obtain ⟨z,rfl,_⟩ := Pt.through e.symm
  refine Pt.eventually_of_chart (S.fst _ c.chart) ?_
  filter_upwards [hs _ _ (pb.condition u f).symm z] with q hq
  exact (inv _ _).mp (hq.symm ▸ (inv _ _).mpr hp)

@[instance_reducible]
def pre : Sh.Pre S X where
  pt _ := Ab.of (Two m)
  rule := c.rule
  stable := by
    intro U V u s h v _ t w
    exact h (t ≫ v) w
  zero _ := fun _ _ _ _ _ => Eventually.of_forall fun _ =>
    (map_zero _).trans (map_zero _).symm
  sub h k _ v w e p := by
    filter_upwards [h v w e p,k v w e p] with q a b
    simp only [Pi.sub_apply,map_sub,a,b]
  detect h p hp := Pt.eventually_iff.mp (c.rule_lc h (· = 0)
    (fun t x => map_eq_zero_iff _ (turn_bijective t).1) p hp)
  gen p x := by
    obtain ⟨q,rfl⟩ := c.surj p
    obtain ⟨x,rfl⟩ := (turn_bijective (c.val q)).2 x
    exact Sh.Rule.Reach.mk (A := fun _ => Two m) c.chart (c.frame_mem x) q

variable [NeZero m]

lemma lisse : c.pre.sheaf.FinLisse := by
  refine Sh.finLisse_iff.mpr (fun p => ⟨_,_,c.chart,?_,c.surj p⟩)
  exact ⟨Two m, inferInstance, c.frame,fun x => c.pre.mem (c.frame_mem x),
    fun _ => turn_bijective _⟩

variable {p q : S.Pt X}

def motion (a : Journey p q) : Two m ≃+ Two m :=
  a.map c.lisse

abbrev reading (x : ZMod m) : Two m := ⟨1,x⟩

lemma fixed (a : Journey p q) (y : ZMod m) :
    c.motion a ⟨0,y⟩ = ⟨0,y⟩ :=
  a.section_eq c.lisse (s := fun _ => ⟨0,y⟩) (c.pre.mem
    (fun _ _ _ _ _ => Eventually.of_forall fun _ => by simp [turn]))

def delta (a : Journey p q) : ZMod m :=
  (c.motion a (reading 0)).down.2

lemma reading_zero (a : Journey p q) :
    c.motion a (reading 0) = reading (c.delta a) := by
  let g : Two m →+ Two m :=
    { toFun := fun x => ⟨0,x.down.1⟩
      map_zero' := rfl
      map_add' := fun _ _ => ULift.ext _ _ (Prod.ext (zero_add _).symm rfl) }
  let h : c.pre.sheaf.Hom c.pre.sheaf := c.pre.hom (fun _ => g)
    (fun _ _ _ h => c.pre.mem (by
      intro _ v w e p
      filter_upwards [h v w e p] with q eq
      have := congrArg (fun x => x.down.1) eq
      simpa [turn,g] using this))
  have t : g (c.motion a (reading 0)) = c.motion a ⟨0,1⟩ :=
    (a.natural c.lisse c.lisse h (reading 0)).symm
  rw [fixed] at t
  exact ULift.ext _ _ (Prod.ext (congrArg (fun x => x.down.2) t) rfl)

lemma motion_reading (a : Journey p q) (y : ZMod m) :
    c.motion a (reading y) = reading (c.delta a + y) := by
  have e (x : ZMod m) : reading (x+y) = reading x + ⟨0,y⟩ :=
    ULift.ext _ _ (Prod.ext (add_zero _).symm rfl)
  conv_lhs => rw [← zero_add y, e, map_add, reading_zero, fixed]
  rw [e]

lemma delta_mul (a b : Loop p) : c.delta (a*b) = c.delta a + c.delta b := by
  change (c.motion a (c.motion b (reading 0))).down.2 = _
  rw [reading_zero,motion_reading]

lemma delta_local (a : Journey p q) : ∀ᶠ b in 𝓝 a, c.delta b = c.delta a :=
  (a.locally_map c.lisse).mono (fun _ h => by rw [delta,motion,h]; rfl)

lemma delta_step {p q : S.Pt Y} (s : Pt.Step p q) :
    c.delta (s.map f).journey = c.val q - c.val p := by
  have e (p : S.Pt Y) : c.frame (reading 0) p = reading (c.val p) := by
    simp [frame,turn,reading]
  have t : c.motion (s.map f).journey (c.frame (reading 0) p) = c.frame (reading 0) q :=
    c.pre.sheaf.step_section s (c.pre.mem (c.frame_mem _))
  rw [e,e,motion_reading] at t
  exact eq_sub_of_add_eq (congrArg (fun x => x.down.2) t)

lemma delta_lift (r : S.Pt Y) (s : Pt.Step (r.map f) q) :
    c.delta s.journey =
      c.val ⟨q.probe,s.σ ≫ r.x⟩ - c.val r := by
  induction s using Pt.Step.induction with
  | h t =>
    exact c.delta_step (.into r t)

end ClockFace

/-- Cyclic torsor argument. -/
lemma ClockFace.cyclic {S : Site} {X Y : Spc} {f : Y ⟶ X} {m : ℕ}
    (chart : S.Chart f) (surj : Function.Surjective (Pt.map (S := S) · f))
    (d : ℕ → (Y ⟶ Y)) (add : ∀ a b, d (a+b) = d a ≫ d b)
    (over : ∀ a, d a ≫ f = f)
    (reach : ∀ p q : S.Pt Y, p.map f = q.map f → ∃ a, p.map (d a) = q)
    (unique : ∀ (p : S.Pt Y) a b, p.map (d a) = p.map (d b) →
      (a : ZMod m) = b) :
    ∃ c : ClockFace S f m, ∀ n p, c.val (Pt.map p (d n)) - c.val p = n := by
  choose base hb using (show Function.Surjective _ from surj)
  choose l hl using fun p => reach (base (p.map f)) p (hb _)
  let v (p) : ZMod m := l p
  have plus (p : S.Pt Y) (a : ℕ) : v (p.map (d a)) - v p = a := by
    rw [sub_eq_iff_eq_add, add_comm]
    change (_ : ZMod m) = ↑(l p) + ↑a
    rw [← Nat.cast_add]
    have h := hl (p.map (d a))
    rw [show (p.map (d a)).map f = p.map f by change p.map (d a ≫ f) = _; rw [over]] at h
    refine unique _ _ _ (h.trans ?_)
    rw [add]
    exact congrArg (Pt.map · (d a)) (hl p).symm
  refine ⟨⟨chart,surj,v,?_⟩,fun n p => plus p n⟩
  intro U u w e p
  obtain ⟨a,ha⟩ := reach (p.map w) (p.map u) (congrArg p.map e.symm)
  rw [← ha, plus]
  obtain ⟨M,t⟩ := S.exists_equalizer chart u (w ≫ d a)
    (by rw [Category.assoc,over,e]) p.x
    (eq_of_heq (Pt.mk.inj ha.symm).2)
  refine Pt.eventually_iff.mpr ⟨_,_,M.chart,fun q => ?_,⟨_,M.t⟩,congrArg _ M.w⟩
  change v (q.map (M.u ≫ u)) - _ = _
  rw [t]
  exact plus ((q.map M.u).map w) a

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
