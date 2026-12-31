module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day.Auricle
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CashAPI
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Bends.CashLaw

/-!
# Reading action laws on the tester itself
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open LatticeModifications DG _root_.CategoryTheory Collapse

variable {ι : Type} {S : Test ι}

namespace Unwind

set_option backward.isDefEq.lazyProjDelta false

variable (m n : S.Push)

variable [Test.PushLaw]

theorem at_arrow {C : DGCat.{0}} (F : Enh S.T C) (X) :
    atV ((m.mark C).arrow F) X = F.h.map (m.core.arrow X) := by
  change atV (_ : F ⟶ F.comp m.core.T) X = _
  rw [m.arrow_mark,atV_comp,Test.atV_eqToHom,atV_postMap]
  exact Category.id_comp _

end Unwind

namespace DialBack

variable {C D : DGCat.{0}}

/-- Observation of curves. -/
structure Watch (C D : DGCat.{0}) where
  act : D.Obj ⥤ (C.Obj ⥤ C.Obj)
  fst : D.Obj
  id : act.obj fst ≅ 𝟭 _

variable (w : Watch C D)

abbrev Watch.atX (X) := w.act.flip.obj X

/-- A dual translation. -/
structure Dual (m : Mark C) (m' : Mark D) where
  iso F : w.act.obj (m'.obj F) ≅ m.h ⋙ w.act.obj F
  seq {F G} (f : F ⟶ G) X :
    (w.atX X).map (m'.h.map f) ≫ (iso G).hom.app X =
      (iso F).hom.app X ≫ (w.atX (m.obj X)).map f
  step F X :
    (w.atX X).map (m'.arrow F) ≫ (iso F).hom.app X =
      (w.act.obj F).map (m.arrow X)

namespace Dual

variable {w} {m n : Mark C} {m' n' : Mark D}
  (a : Dual w m m') (b : Dual w n n')

private def once : w.act.obj (m'.obj w.fst) ≅ m.h :=
  a.iso w.fst ≪≫ Functor.isoWhiskerLeft m.h w.id

private def twice : w.act.obj (m'.obj (n'.obj w.fst)) ≅ m.h ⋙ n.h :=
  a.iso _ ≪≫ Functor.isoWhiskerLeft _ b.once

private lemma first (X) :
    (w.atX X).map (m'.arrow w.fst) ≫ a.once.hom.app X =
      w.id.hom.app X ≫ m.arrow X := by
  change _ ≫ (a.iso _).hom.app _ ≫ _ = _
  erw [← Category.assoc,a.step]
  exact w.id.hom.naturality _

private lemma second (X) :
    (w.atX X).map (m'.arrow (n'.obj w.fst)) ≫ (a.twice b).hom.app X =
      b.once.hom.app X ≫ n.h.map (m.arrow X) := by
  change _ ≫ (a.iso _).hom.app _ ≫ _ = _
  erw [← Category.assoc,a.step]
  exact b.once.hom.naturality _

private lemma moved (X) :
    (w.atX X).map (n'.h.map (m'.arrow w.fst)) ≫ (b.twice a).hom.app X =
      b.once.hom.app X ≫ m.arrow (n.obj X) := by
  change _ ≫ (b.iso _).hom.app _ ≫ a.once.hom.app _ =
    ((b.iso _).hom.app _ ≫ _) ≫ _
  erw [← Category.assoc,b.seq,Category.assoc,first,Category.assoc]
  rfl

include a b in
private lemma comm (h : m'.Backs m' n'.h) : m.Backs m n.h := by
  intro X
  obtain ⟨i,e⟩ := h w.fst
  -- arrow to (b a) then (a b) = translated self.
  let u : _ ≅ n.obj (m.obj X) := (a.twice b).app X
  let v : _ ≅ m.obj (n.obj X) := (b.twice a).app X
  let j := (w.atX X).mapIso i
  refine ⟨u.symm ≪≫ j.symm ≪≫ v, ?_⟩
  change _ ≫ u.inv ≫ j.inv ≫ v.hom = _
  erw [← cancel_epi (b.once.hom.app X),← Category.assoc,← a.second b,← a.moved b,
    Category.assoc]
  change _ ≫ u.hom ≫ _ = _
  erw [Iso.hom_inv_id_assoc,← e,(w.atX X).map_comp]
  change (_ ≫ j.hom) ≫ _ = _

  erw [Category.assoc,Iso.hom_inv_id_assoc]
  rfl

include a in
private lemma stable (h : m'.Self) : m.Self := by
  intro X
  apply (cancel_epi (a.once.hom.app X)).mp
  refine (a.moved a _).symm.trans (Eq.trans ?_ (a.second a _))
  exact congrArg (fun f => (w.atX X).map f ≫ (a.twice a).hom.app X) (h _).symm

end Dual

variable {E : Type} [AddCommMonoid E] {w}
    {m : E → Mark C} {n : E → Mark D}

open _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.DialBack.Dual

theorem law (a : ∀ e, Dual w (m e) (n e)) (h : Mark.Law n) :
    Mark.Law m where
  self d := stable (a d) (h.self d)
  comm d e := comm (a d) (a e) (h.comm d e)
  zero X := by
    have := h.zero w.fst
    have : IsIso (w.id.hom.app X ≫ (m 0).arrow X) := by
      erw [← (a 0).first]
      let t := (w.atX X).mapIso (asIso ((n 0).arrow w.fst)) ≪≫ (a 0).once.app X
      exact inferInstanceAs (IsIso t.hom)
    exact IsIso.of_isIso_comp_left (w.id.hom.app X) _
  add d e X := by
    rw [add_comm d e]
    obtain ⟨i,k⟩ := h.add e d w.fst
    let u := (a (e+d)).once.app X
    let v := ((a d).twice (a e)).app X
    refine ⟨u.symm ≪≫ (w.atX X).mapIso i ≪≫ v, ?_⟩
    apply (cancel_epi (w.id.hom.app X)).mp
    erw [← Category.assoc, ← (a (e+d)).first,Category.assoc]
    change _ ≫ u.hom ≫ u.inv ≫ (w.atX X).map i.hom ≫ v.hom = _

    erw [Iso.hom_inv_id_assoc,← Category.assoc,← (w.atX X).map_comp,k,(w.atX X).map_comp,
      Category.assoc]
    change _ ≫ _ ≫ ((a d).twice (a e)).hom.app X = _
    erw [(a d).second,← Category.assoc,(a e).first,Category.assoc, ← Mark.naturality]

end DialBack

namespace Unwind

open DialBack

variable [Test.PushLaw]

private def view (C : DGCat.{0}) : Watch C (C ⇉ C) where
  act := underlying C C
  fst := C.eta
  id := eqToIso C.eta_h

omit [Test.PushLaw] in
private lemma eval {C : DGCat.{0}} {F G : Enh C C} (f : F ⟶ G) (X) :
    ((view C).atX X).map f = atV f X := rfl

set_option backward.isDefEq.lazyProjDelta false in
private def spin (m : S.Push) : Dual (view S.T) m.core (m.mark S.T) where
  iso F := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro _ _ f
    erw [Iso.refl_hom,Iso.refl_hom,Category.id_comp,Category.comp_id]
    exact F.comp_h_map _ _)
  seq f X := by
    change atV ((m.core.T.pre S.T).enh.h.map f) X ≫ 𝟙 _ = 𝟙 _ ≫ atV f _
    erw [Category.id_comp,Category.comp_id,Strict.enh_h_map,atV_pre]
    rfl
  step F X := by
    rw [eval,at_arrow]
    exact Category.comp_id _

theorem core {E : Type} [AddCommMonoid E] {m : E → S.Push} (h : Test.Push.Law m) :
    Mark.Law (fun d => (m d).core) :=
  law (fun d => spin (m d)) (h.mark S.T)

end Unwind

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

end

/-!
# The relief motor
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache PIT Wall Emission Supply Rees Peak Lab

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x} {K : Type}

lemma Festival.pitch (t : d.Festival p q K) :
    ∃ k : ℚ, 0 < k ∧ d.Q.ledger.live (k • d.boost) t.e.val := by
  obtain ⟨c,s⟩ := t.spark.1
  obtain ⟨k,g⟩ := exists_rat_gt (max 0 c)
  obtain ⟨kp,h⟩ := max_lt_iff.mp g
  refine ⟨k,by exact_mod_cast kp,(d.Q.live_iff).mpr ⟨boost_supports _,?_⟩⟩
  have l := (d.Q.live_iff.mp t.twin.lhs.live).2
  have m := (l.smul (sub_pos.mpr h)).add_silver s
  rw [d.Q.label_zero,boost, d.F.pack_extend,← d.Q.hor_qr,sub_smul,map_smul,
    ← add_sub_assoc,sub_add_cancel,d.Q.v_apply] at m
  have eq : d.Q.ledger.label (k • d.boost) t.e.val =
      k • d.beam - d.Q.relax t.e := by
    rw [← d.Q.label_relax,beam,← Ledger.label_smul,← Ledger.label_sub]
    simp
  rwa [eq,map_sub,map_smul,← Rat.cast_smul_eq_qsmul ℝ,
    beam,d.Q.label_zero,boost,d.F.pack_extend,← d.Q.hor_qr]


abbrev Relief (d : Day S x) (p : Pass x) (e : d.Q.E) :=
  (d.ed p).relief e.val

abbrev gap (d : Day S x) (p : Pass x) (e : d.Q.E) :=
  (d.Relief p e).core

abbrev punch (d : Day S x) (p : Pass x) (e : d.Q.E) (a : ℚ≥0) :=
  d.gap p (a • e)

private def dose (e : d.Q.E) : ℚ≥0 →+ d.Q.Yaw where
  toFun a := a • e.val
  map_zero' := zero_smul ..
  map_add' _ _ := add_smul ..

namespace Ready

omit [Serre.Available]

variable [ReliefAPI] (u : d.Ready p)

/-- Incline at a fee. -/
@[instance_reducible]
def incline (u : d.Ready p) (e : d.Q.E) : Spar (d.ed p) where
  bend := ReliefAPI.bends u.basic
  fee :=
    { toFun := fun a => a • e.val
      map_zero' := zero_smul ..
      map_add' := fun _ _ => add_smul .. }
  eff h := u.window.toPosted.ledger.eff_smul h e.property

variable [Test.PushLaw]
include u

lemma elastic (e : d.Q.E) (X : d.Pack p) :
    ∃ i : (d.gap p e).obj (cell X) ≅ cell (easier X e.val),
      (d.gap p e).arrow (cell X) ≫ i.hom =
        (d.tester p).gen.map
          (((ReliefAPI.bends u.basic).toLeans.fly (d := e.val) e.property).app X) := by
  rw [gap, Relief,(ReliefAPI.bends u.basic).relief e.property]
  obtain ⟨i,c⟩ := ((ReliefAPI.bends u.basic).push (d := e.val) e.property).core_on
  exact ⟨i.app X,c X⟩

theorem punch_law (e : d.Q.E) : Collapse.Mark.Law (d.punch p e) :=
  Unwind.core ((ReliefAPI.bends u.basic).law (dose e) (fun a => (a • e).property))

end Ready

variable [ReliefAPI] [Test.PushLaw]

omit [Serre.Available] [ReliefAPI] [Test.PushLaw] in
lemma labels_easier (X : d.Pack p) (e : d.Q.E) (a : ℚ≥0) :
    (d.tester p).label (easier X (a • e).val) =
      (d.tester p).label X + (a:ℚ) • d.unwind e := by
  change d.Q.ledger.label (_ + 0) (_ + -_) = d.Q.ledger.label _ _ + _
  rw [unwind,← Ledger.label_smul,smul_zero,smul_neg,← Ledger.label_add]
  rfl

variable [Teller.DepositLaw] [Forge.DialLaw]

theorem Ready.motor (u : d.Ready p) (e : d.Q.E) {k : ℚ} (h : 0 ≤ k)
    (l : d.Q.ledger.live (k • d.boost) e.val) :
    Pump.Motor (S := d.tester p) (d.punch p e) d.beam (d.unwind e) k where
  ranked := u.stock.choose_spec.rich.toRanked
  rate := h
  law := u.punch_law e
  shift a X h := ⟨_,labels_easier X e a,h,⟨(u.elastic (a • e) X).choose⟩⟩
  rails := ⟨_,u.rails e l⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end
