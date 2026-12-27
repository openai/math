module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Restr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Push
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.CRT
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift

/-!
# Testing lifts: restriction and narrow ranges

A `Pledge` is a candidate for `Has`. We can test lifting on a
particular pair of twists, and test this by passing to smaller slots
when restriction is split monic for the target.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log Filter

namespace Rig

lemma lift_of_pair
    {P C : Type*} [Category* P] [Category* C] [Preadditive P] [Preadditive C]
    [HasBinaryBiproducts P] {F : P ⥤ C} [F.Additive] {a b c d : C}
    {u : Rig F a} {v : Rig F b} {f : a ⟶ b}
    (r : Rig F c) (s : Rig F d)
    (g : v.rep ⟶ r.rep) (h : v.rep ⟶ s.rep)
    (hs : IsSplitMono (biprod.lift g h))
    (hg : u.Lift r (f ≫ v.ap r g)) (hh : u.Lift s (f ≫ v.ap s h)) :
    u.Lift v f := by
  let k := retraction (biprod.lift g h)
  have e : g ≫ biprod.inl ≫ k + h ≫ biprod.inr ≫ k = 𝟙 _ := by
    rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, ← biprod.lift_eq]
    simp [k]
  refine ((hg.comp (r.lift_ap v (biprod.inl ≫ k))).add
    (hh.comp (s.lift_ap v (biprod.inr ≫ k)))).congr ?_
  rw [Category.assoc, Category.assoc, ← Preadditive.comp_add,
    ← ap_comp, ← ap_comp, ← ap_add, e, ap_id, Category.comp_id]

end Rig

variable {α I : Type}
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable [Finite I] [LinearOrder I] {D : Dial b I T}


namespace Station

variable {S : Station R B D} {ps qs rs : List (Cut T)} {d d' : T}
variable {x y : α → Wrd I} {f : ∀ i, WOp (x i) (y i)}

/-- Candidate for lift. -/
structure Pledge (S : Station R B D) (ps : List (Cut T)) (d : T)
    {x y : α → Wrd I} (f : ∀ i, WOp (x i) (y i)) : Prop where
  src : S.Slot ps x
  tgt : S.Slot ps y
  cost (i : α) : (f i).cost ≤ D.eval i d
  admits (s : Sonde R b B) : (f s.i).Admits s.sense (s.cuts D ps)

lemma Has.pledge (hf : S.Has ps d f) : S.Pledge ps d f :=
  ⟨hf.src, hf.tgt, hf.cost, hf.admits⟩

namespace Pledge

lemma res (hf : S.Pledge ps d f) (hx : S.Slot qs x) (hy : S.Slot qs y)
    (h : S.Restr ps qs) : S.Pledge qs d f :=
  ⟨hx, hy, hf.cost, fun s => (hf.admits s).res (h s)⟩

lemma relax (hf : S.Pledge ps d f) (h : d ≤ d') : S.Pledge ps d' f :=
  ⟨hf.src, hf.tgt, fun i => (hf.cost i).trans ((D.eval i).monotone' h), hf.admits⟩

variable (p : S.Pledge ps d f) (q : S.Pledge qs d f) (r : S.Pledge rs d f)
variable {a a' c c' : T}


abbrev arrow := evalArrow R B ps f p.cost

/-- Lifts at these twists. -/
abbrev Lifts (a c : T) (h : a + d ≤ c) :=
  (p.src.rig a).Lift (p.tgt.rig c) (p.arrow.app a c h)

lemma lifts (hf : S.Has ps d f) (a c : T) (h : a + d ≤ c) :
    p.Lifts a c h :=
  hf.lift_app ..

lemma high (h : ∀ᶠ a in D.rays.high, p.Lifts a (a + d) le_rfl) :
    S.Has ps d f :=
  has_high p.src p.tgt p.cost p.admits h

lemma pre (ha : a' ≤ a) (h : a + d ≤ c)
    (l : p.Lifts a c h) :
    p.Lifts a' c ((add_le_add_left ha d).trans h) :=
  ((p.src.scan.lift_up ha).comp l).congr (p.arrow.pre ..)

lemma post (hc : c ≤ c') (h : a + d ≤ c)
    (l : p.Lifts a c h) :
    p.Lifts a c' (h.trans hc) :=
  (l.comp (p.tgt.scan.lift_up hc)).congr (p.arrow.post ..)

lemma of_pre (ha : a' ≤ a) (h : a + d ≤ c)
    (e : IsSplitEpi ((Γ (S.slot x ps)).map (homOfLE ha)))
    (l : p.Lifts a' c ((add_le_add_left ha d).trans h)) :
    p.Lifts a c h := by
  apply ((p.src.rig a').lse_ap (p.src.rig a) ((Γ (S.slot x ps)).map (homOfLE ha))).lift_of_comp
  rw [p.src.scan.ap_up, p.arrow.pre]
  exact l


lemma of_post (hc : c ≤ c') (h : a + d ≤ c)
    (e : IsSplitMono ((Γ (S.slot y ps)).map (homOfLE hc)))
    (l : p.Lifts a c' (h.trans hc)) :
    p.Lifts a c h := by
  apply ((p.tgt.rig c).lsm_ap (p.tgt.rig c') ((Γ (S.slot y ps)).map (homOfLE hc))).lift_of_comp
  rw [p.tgt.scan.ap_up, p.arrow.post]
  exact l

lemma res_arrow (hpq : S.Restr ps qs) (h : a + d ≤ c) :
    (p.src.rig a).ap (q.src.rig a) ((Γmap (q.src.res hpq)).app a) ≫ q.arrow.app a c h =
    p.arrow.app a c h ≫ (p.tgt.rig c).ap (q.tgt.rig c) ((Γmap (q.tgt.res hpq)).app c) := by
  rw [p.src.scan.ap_nat q.src.scan (p.src.natRel_res q.src hpq),
    p.tgt.scan.ap_nat q.tgt.scan (p.tgt.natRel_res q.tgt hpq)]
  funext s
  have := congrArg (sections I _).map ((p.admits s).res_eval (hpq s) _ _ (p.arrow.fee s h))
  rw [Functor.map_comp, Functor.map_comp] at this
  exact this


lemma lifts_res (hpq : S.Restr ps qs) (h : a + d ≤ c) (l : q.Lifts a c h) :
    (p.src.rig a).Lift (q.tgt.rig c)
      (p.arrow.app a c h ≫ (p.tgt.rig c).ap (q.tgt.rig c) ((Γmap (q.tgt.res hpq)).app c)) :=
  (((p.src.rig a).lift_ap _ _).comp l).congr (p.res_arrow q hpq h)

lemma of_res (hpq : S.Restr ps qs) (h : a + d ≤ c)
    (e : IsSplitMono ((Γmap (q.tgt.res hpq)).app c))
    (l : q.Lifts a c h) : p.Lifts a c h :=
  ((p.tgt.rig c).lsm_ap (q.tgt.rig c) _).lift_of_comp (p.lifts_res q hpq h l)

lemma lifts_of_res (hpq : S.Restr ps qs) (h : a + d ≤ c)
    (e : IsSplitEpi ((Γmap (q.src.res hpq)).app a))
    (l : p.Lifts a c h) : q.Lifts a c h := by
  apply ((p.src.rig a).lse_ap (q.src.rig a) ((Γmap (q.src.res hpq)).app a)).lift_of_comp
  rw [p.res_arrow q hpq]
  exact l.comp ((p.tgt.rig c).lift_ap (q.tgt.rig c) _)


lemma of_pair (hpq : S.Restr ps qs) (hpr : S.Restr ps rs) (h : a + d ≤ c)
    (e : IsSplitMono (biprod.lift
      ((Γmap (q.tgt.res hpq)).app c) ((Γmap (r.tgt.res hpr)).app c)))
    (l : q.Lifts a c h) (m : r.Lifts a c h) :
    p.Lifts a c h :=
  Rig.lift_of_pair _ _ _ _ e (p.lifts_res q hpq h l) (p.lifts_res r hpr h m)

private lemma split_map {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [HasBinaryBiproducts C] [HasBinaryBiproducts D]
    (F : C ⥤ D) [F.Additive] {A B X : C} {f : X ⟶ A} {g : X ⟶ B}
    (h : IsSplitMono (biprod.lift f g)) :
    IsSplitMono (biprod.lift (F.map f) (F.map g)) := by
  let k := retraction (biprod.lift f g)
  refine IsSplitMono.mk' ⟨biprod.desc (F.map (biprod.inl ≫ k)) (F.map (biprod.inr ≫ k)), ?_⟩
  rw [biprod.lift_desc, ← F.map_comp, ← F.map_comp, ← F.map_add, ← Category.assoc,
    ← Category.assoc, ← Preadditive.add_comp, ← biprod.lift_eq]
  simp [k]

include p

/-- Split detection. -/
lemma pair_high (hpq : S.Restr ps qs) (hpr : S.Restr ps rs)
    (l : S.Has qs d f) (m : S.Has rs d f)
    (e : ∀ᶠ c in D.rays.high, IsSplitMono (biprod.lift
      ((Γmap (l.tgt.res hpq)).app c) ((Γmap (m.tgt.res hpr)).app c))) :
    S.Has ps d f := by
  apply p.high
  filter_upwards [(D.rays.high_shift d).eventually e] with a ha
  exact p.of_pair l.pledge m.pledge hpq hpr le_rfl ha (l.lift_app ..) (m.lift_app ..)

/-- Binary split detection already on sheaves. -/
lemma pair (hpq : S.Restr ps qs) (hpr : S.Restr ps rs)
    (l : S.Has qs d f) (m : S.Has rs d f)
    (e : IsSplitMono (biprod.lift (l.tgt.res hpq) (m.tgt.res hpr))) :
    S.Has ps d f := by
  apply p.pair_high hpq hpr l m
  apply Eventually.of_forall
  intro c
  exact split_map ((evaluation T _).obj c ⋙ sections I _) e

end Pledge

open scoped Cut

lemma restr_shrink {p q : Cut T} (h : q ≤ p) :
    S.Restr [p] [q] :=
  S.restr_of_le (by simpa)

/-- Binary CRT detection. -/
lemma Pledge.crt {a b c : Cut T} (p : S.Pledge [a] d f)
    (h : a = b + c)
    (e : ∀ t, IsIso (QSlot.inc (S.slot y [b]) c t))
    (l : S.Has [b] d f) (m : S.Has [c] d f) :
    S.Has [a] d f := by
  subst a
  apply p.pair (restr_shrink le_self_add) (restr_shrink le_add_self) l m
  have e' : IsIso (QSlot.increase (S.slot y [b]) c) :=
    by exact @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ e
  suffices ∀ {A B : Sh I T (Obj (House R _ _))} (f : A ⟶ B), IsIso f → IsSplitMono f from
    this _ (QSlot.isIso_shrink _ e')
  intro _ _ _ _
  infer_instance


lemma Slot.shrink {p q : Cut T} (hx : S.Slot [p] x) (h : q ≤ p) :
    S.Slot [q] x :=
  ⟨hx.valid,
    QSlot.regular_singleton.mpr ((QSlot.regular_singleton.mp hx.reg).of_le h),
    fun s => QSlot.regular_singleton.mpr
      ((QSlot.regular_singleton.mp (hx.regSense s)).of_le ((s.tw D).cut.monotone' h))⟩

end Station

omit [Finite I] [LinearOrder I] [R.World]

lemma Dial.eval_cut_unaryCut (D : Dial b I T) (i : α) (j : I) (p : Cut (Ctrl b.u Pole)) :
    (TMap.ofHom (D.eval i)).cut (D.cut (unaryCut j p)) =
      LegTwist.pinCut j (p.atIndex i) := by
  apply Subtype.ext
  simp
  rfl

lemma Sonde.tw_cut_unaryCut (s : Sonde R b B) (D : Dial b I T) (j : I)
    (p : Cut (Ctrl b.u Pole)) :
    (s.tw D).cut (D.cut (unaryCut j p)) = STw.ordPin s.p j (p.atIndex s.i) := by
  rw [← STw.ofTT_cut_pinCut, ← D.eval_cut_unaryCut]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
