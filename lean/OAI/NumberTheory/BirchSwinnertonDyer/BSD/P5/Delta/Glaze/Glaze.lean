module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Walk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sonar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Len
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Complete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfMetric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.SoundG.Repr

/-!
# Viewer comparisons

* Step: the two film charts agree through the comparison on sensor
  sections. Thus compatible arrows have the same finite reading
  (`steps_peer`). See also `Film.peer_red` for reduction in Sonar.
* The readings have support controlled by the platform (`peer_over`).
* Evaluation after viewing agrees with evaluation of sensor sections.
 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Glaze

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Log P2 P4 SharedCat

variable {R : Realization}

open Skip WX.Box


section

variable {C : Context} {W V : WX C}
variable (d : W.Step V) (t : V.Probe)

attribute [local instance] Vec.pushComp Vec.spanPush_comp

private lemma test_aux
    {R Q : Type} [Ring R] [Ring Q] {I J : Type} {L : Plot R}
    {A : I → Subring R} {B : J → Subring R}
    {a : Budget I} {b : Budget J}
    {S T : Subring Q} {φ : R →+* Q}
    (r : J → I) (le : (a.comp r).Le b)
    (h : ∀ j, A (r j) ≤ B j) (j)
    (u : ∀ x ∈ A (r j), φ x ∈ S) (v : ∀ x ∈ B j, φ x ∈ T)
    (g : S ≤ T) :
    Vec.SamePush (VP.pull (L := L) r le h ⋙ VP.evalOver j ⋙ RawOver.baseChange φ v)
      ((VP.evalOver (r j) ⋙ RawOver.baseChange φ u) ⋙ RawOver.enlarge g) :=
  .of_unit rfl .rfl

private lemma passive_same :
    Vec.SamePush (d.pullG (.clear _) ⋙ t.change) ((d.probe t).change ⋙ d.probePull t) :=
  test_aux d.r _ _ t.i _ _ _

variable {x : W.Box} {y : V.Box} (hx : x.Solid) (hy : y.Solid) (e : d.MatchBox x y)

private lemma steps_same :
    ((d.slotTxnG hx.blank hy.blank e.toMatchTray).trans (hy.test t)).Same
      ((hx.test (d.probe t)).trans (d.probeSlotTxn hx hy e.toMatchTray t)) := by
  have h := d.push_slotTxn hx hy e.toMatchTray t
  refine Txn.Same.of_pt (h.rays.trans (t.rays_tw V.dial))
    hx.scan.pm.spannedHigh (hy.scan.pmSense t).toIsWeak ?_ ?_
  · exact (Vec.SamePush.change_comp ..).symm.trans
      ((passive_same d t).change.trans (Vec.SamePush.change_comp ..))
  intro z
  rw [Txn.pt_trans, Txn.pt_trans]
  exact h.pt z

include e in
lemma twist :
    d.probeTM t ((d.probe t).tw W.dial x.d) = t.tw V.dial y.d :=
  (d.tw_tm t x.d).symm.trans (congrArg _ e.d)

abbrev skip : Skip (x.xs (d.probe t)) (y.xs t) :=
  (d.probeSlotTxn hx hy e.toMatchTray t).skip (twist d t e)

lemma steps_trace :
    d.skip hx.blank hy.blank e ≫ₛ trace t hy =
      trace (d.probe t) hx ≫ₛ skip d t hx hy e := by
  refine (congrArg₂ Skip.seq rfl ((hy.test t).skip_rfl ..).symm).trans ?_
  refine (Txn.skip_trans _ _ e.d rfl).trans (((steps_same d t hx hy e).skip _
    (twist d t e)).trans ?_)
  refine (Txn.skip_trans _ _ rfl (twist d t e)).symm.trans ?_
  exact congrArg₂ Skip.seq (Txn.skip_rfl _) rfl

variable {X : Dress C}

private lemma smaller {A : Type} [Ring A] {S T : Subring A} (h : S ≤ T) :
    Obj.change (RawOver.enlarge h) ⋙ Obj.change (RawOver.forget T) =
      Obj.change (RawOver.forget S) :=
  (Obj.change_comp ..).symm

lemma passive_base :
    Obj.change (d.probePull t) ⋙ Obj.change t.forget = Obj.change (d.probe t).forget :=
  smaller _

lemma steps_base (a : x.Film (d.probe t).i X) (b : y.Film t.i X) :
    (skip d t a.solid b.solid e ≫ₛ (b.chart t).ray).base = (a.chart _).ray.base :=
  passive_base d t

lemma steps_ray (a : x.Film (d.probe t).i X) (b : y.Film t.i X) :
    skip d t a.solid b.solid e ≫ₛ (b.chart t).ray = (a.chart _).ray := by
  apply (tight_trace (d.probe t) a.solid).cancel
  · exact steps_base ..
  rw [← reassoc (steps_trace ..), b.chart_spec, a.chart_spec]
  exact reassoc' (a.sees.step_ray d b.sees e) _

lemma steps_peer {x' : W.Box} {y' : V.Box} {Y : Dress C} (e' : d.MatchBox x' y')
    (a : x.Film (d.probe t).i X) (b : y.Film t.i X)
    (a' : x'.Film (d.probe t).i Y) (b' : y'.Film t.i Y)
    {f : x.xs (d.probe t) ⟶ x'.xs (d.probe t)} {g : y.xs t ⟶ y'.xs t}
    (h : here f ≫ₛ skip d t a'.solid b'.solid e' =
      skip d t a.solid b.solid e ≫ₛ here g) :
    (a.chart _).peer (a'.chart _) f = (b.chart _).peer (b'.chart _) g := by
  rw [Viewer.peer_eq, ← steps_ray d t e' a' b', ← steps_ray d t e a b,
    reassoc h, (((b.chart _).peer_eq ..).mp rfl), Skip.assoc]

end

lemma playback {I J : Type} [Finite I] [Finite J] [LinearOrder I] [LinearOrder J]
    {T U : Type} [AddCommGroup T] [AddCommGroup U] [Preorder T] [Preorder U]
    [IsOrderedAddMonoid T] [IsOrderedAddMonoid U]
    {P Q : Type*} [Category* P] [Category* Q] [Abelian P] [Abelian Q]
    {X X' : Sh I T P} {Y Y' : Sh J U Q} {F : P ⥤ Q} {τ : TMap T U}
    {a : Txn F τ X Y} {b : Txn F τ X' Y'} {f g} (h : a.NatRel b f g)
    {t u} (e : τ t = u) :
    here ((Γmap f).app t) ≫ₛ b.skip e = a.skip e ≫ₛ here ((Γmap g).app u) := by
  subst u
  rw [Txn.skip_rfl, Txn.skip_rfl]
  exact square_iff.mpr (h.comm t)

/-! ## Support -/

abbrev palette (R : Realization) [R.World] (p : Nat.Primes) (n : ℕ) (U : Set ℝ) :=
  (R.refine p).palettePlus n (phy '' U)

lemma over_reduce [R.World] (p : Nat.Primes) (n : ℕ) {U : Set ℝ} {X Y : Raw R.A} {f : X ⟶ Y}
    (h : f.over (R.palette.live U)) :
    ((Raw.baseChange (R.reduce (p.val ^ n))).map f).over (palette R p n U) := by
  intro i j
  apply (R.refine p).le_plus
  exact R.reduce_Asupport _ (h i j)

section

variable {C : Context} {W : WX C} {x y : W.Box} {X Y : Dress C}
    (t : W.Probe) (a : x.Film t.i X) (b : y.Film t.i Y)

private lemma localized [Subsingleton W.α] :
    ∃ (v : t.sense.P) (r : RepBy (x.xs t) v) (e : t.forget.obj v ≅ t.raw.obj X.raw),
      e.hom.over t.sense.support ∧ e.inv.over t.sense.support ∧
      (a.chart t).ray = r.skip ≫ₛ repSkip t.forget e.hom := by
  obtain ⟨u, ⟨i⟩⟩ := (a.sees.sound inferInstance).repr
  let r : RepBy x.sec u := ⟨i.symm⟩
  let e := a.sees.cmp r
  refine ⟨_, (r.change t.change).pre (transfer t a.solid).symm, t.raw.mapIso e,
    ?_, ?_, ?_⟩
  · exact over_reduce t.p t.n (U := W.support t.i) (a.sees.cmp_over r).1
  · exact over_reduce t.p t.n (U := W.support t.i) (a.sees.cmp_over r).2
  · apply (tight_trace t a.solid).cancel
    · change _ = 𝟭 _ ⋙ _
      rw [Functor.id_comp]; rfl
    rw [a.chart_spec, a.sees.ray_cmp r, Skip.assoc, repSkip_id_seq,
      reassoc (r.push_skip t.change (transfer t a.solid)), repSkip_seq_id]
    rfl

lemma peer_over [Subsingleton W.α] (f : x.xs t ⟶ y.xs t) :
    ((a.chart t).peer (b.chart t) f).over (palette C.R t.p t.n (W.support t.i)) := by
  obtain ⟨u, r, e, -, h, i⟩ := localized t a
  obtain ⟨w, j, d, k, -, m⟩ := localized t b
  have p : (a.chart t).peer (b.chart t) f = e.inv ≫ t.forget.map (r.send j f) ≫ d.hom := by
    rw [Viewer.peer_eq, i, m, reassoc (r.rel_send j f).skip, repSkip_left,
      Skip.assoc, repSkip_right, Iso.hom_inv_id_assoc]
  have v : (t.forget.map (r.send j f)).over t.sense.support := (r.send j f).good
  rw [p]
  exact h.comp (v.comp k)

end

/-! ## Evaluation -/

variable {C : Context} {W : WX C} (t : W.Probe)
variable {X Y : Obj t.sense.P} {x y : t.Chip}
    (r : Viewer t.forget X x) (s : Viewer t.forget Y y)

abbrev eval := C.R.evalMod (t.p.val ^ t.n)

abbrev through := C.R.sat.apply (eval t)

/-- Evaluation in the viewed matrix. -/
def glass : t.sense.apply.obj X ≅ (eval t).obj x :=
  (through t).mapIso r.iso ≪≫ (C.R.sat.applyReps (eval t)).app x

lemma eval_peer (f : X ⟶ Y) :
    t.sense.apply.map f ≫ (glass t s).hom =
      (glass t r).hom ≫ (eval t).map (r.peer s f) := by
  let n := (C.R.sat.applyReps (eval t)).hom
  let g := (Obj.change t.forget).map f
  change (through t).map g ≫ (through t).map s.iso.hom ≫ n.app y =
    ((through t).map r.iso.hom ≫ n.app x) ≫ (eval t).map (r.send s g)
  rw [← Functor.map_comp_assoc, (r.rel_send s g).hom,
    Functor.map_comp_assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (n.naturality (r.send s g))

/-!
## Joint coherence from unary coherence

A countably additive system of projection-valued events
(rank topology) can be tested on marginals. This also works
to test coherence between expressions at different precisions.
-/

section

variable {B : Type*} [Category* B] [Abelian B] [LengthInf B]
variable {D : Type} [MeasurableSpace D] {x y : B}
open ERankMetric Filter
attribute [-simp] End.one_def End.mul_def

def Counted (f : Set D → (x ⟶ x)) : Prop :=
  ∃ E : Events D (End x), E.IsCountablyAdditive ∧
    ∀ u, MeasurableSet u → f u = (E u).coeHom

omit [LengthInf B] in
private abbrev turn (e : x ≅ y) : End x →+* End y where
  toFun a := End.coeEnd (e.inv ≫ a.coeHom ≫ e.hom)
  map_zero' := by simp [End.coeEnd_zero]
  map_add' := by simp [Preadditive.comp_add, Preadditive.add_comp, End.coeEnd_add]
  map_one' := by simp [End.coeEnd_id]
  map_mul' := by simp [← End.coeEnd_comp]

lemma Counted.change {f : Set D → (x ⟶ x)} {g : Set D → (y ⟶ y)}
    (h : Counted f) (e : x ≅ y)
    (k : ∀ u, MeasurableSet u → f u ≫ e.hom = e.hom ≫ g u) :
    Counted g := by
  obtain ⟨E, hE, w⟩ := h
  refine ⟨E.map (turn e),
    hE.map _ ((lipschitzWith_pre _).continuous.comp (lipschitzWith_post _).continuous),
    fun u hu => ?_⟩
  change g u = e.inv ≫ (E u).coeHom ≫ e.hom
  rw [← w _ hu, k _ hu, Iso.inv_hom_id_assoc]

variable {I : Type}

abbrev strip (i : I) (u : Set D) : Set (I → D) := (fun f => f i) ⁻¹' u

/-- It suffices to test intertwining on unary marginals. -/
lemma all {f : Set (I → D) → (x ⟶ x)} {g : Set (I → D) → (y ⟶ y)}
    (p : Counted f) (q : Counted g) (t : x ⟶ y)
    (h : ∀ i u, MeasurableSet u → f (strip i u) ≫ t = t ≫ g (strip i u))
    (u) (hu : MeasurableSet u) :
    f u ≫ t = t ≫ g u := by
  obtain ⟨E, hE, w⟩ := p
  obtain ⟨F, hF, z⟩ := q
  rw [w _ hu, z _ hu]
  refine (hE.pair hF).all MeasurableSpace.pi_eq_generateFrom_projections
    (fun x => x.1.coeHom ≫ t = t ≫ x.2.coeHom) (by simp) ?_ ?_ ?_ ?_ u
  · rintro _ ⟨i, v, hv, rfl⟩
    have m : MeasurableSet (strip i v) := measurable_pi_apply i hv
    change (E (strip i v)).coeHom ≫ t = t ≫ (F (strip i v)).coeHom
    rw [← w _ m, ← z _ m, h _ _ hv]
  · intro a e
    simp [Preadditive.sub_comp, Preadditive.comp_sub, e]
  · intro a b e k
    simp only [Prod.fst_mul, Prod.snd_mul, End.coeHom_mul, Category.assoc]
    rw [e, ← Category.assoc, k, Category.assoc]
  · intro a b l k
    have c : IsClosed {x : End x × End y | x.1.coeHom ≫ t = t ≫ x.2.coeHom} :=
      isClosed_eq ((lipschitzWith_post _).continuous.comp continuous_fst)
        ((lipschitzWith_pre _).continuous.comp continuous_snd)
    exact c.mem_of_tendsto l (Eventually.of_forall k)

end

variable {D I : Type} [MeasurableSpace D]

lemma peer_counted (f : Set D → (X ⟶ X))
    (h : Counted (fun u => t.sense.apply.map (f u))) :
    Counted (fun u => (eval t).map (r.peer r (f u))) :=
  h.change (glass t r) (fun _ _ => eval_peer t r r _)

/-- Evaluation on a fixed platform precision. -/
lemma equal {m : ℕ} {X : Raw (End (R.Wmod m))}
    (f g : Set (I → D) → (X ⟶ X))
    (p : Counted (fun u => (R.evalMod m).map (f u)))
    (q : Counted (fun u => (R.evalMod m).map (g u)))
    (h : ∀ i u, MeasurableSet u → f (strip i u) = g (strip i u))
    (u) (hu : MeasurableSet u) :
    f u = g u := by
  apply (R.evalMod m).map_injective
  simpa using all p q (𝟙 _) (fun i u hu => by rw [h _ _ hu]; simp) u hu

variable {m n : ℕ} (d : m ∣ n) {A : Raw R.A}

abbrev plate (R : Realization) (m) :=
  Raw.baseChange (R.reduce m)

private lemma square : (R.red d).comp (R.reduce n) = R.reduce m :=
  RingHom.ext (fun _ => R.red_reduce ..)

private abbrev ort := (eqToHom (Raw.cseq (square (R := R) d))).app A

/-- Comparison after evaluation. -/
private abbrev floor (A : Raw R.A) :=
  (R.evalTrans d).app ((plate R n).obj A) ≫
    (R.evalMod m).map (ort d)

private lemma square_iff {B C : Type*} [Category* B] [Category* C]
    (F : B ⥤ C) [F.Faithful] {X Y : B} (a : X ⟶ X) (b : Y ⟶ Y) (e : X ⟶ Y) :
    a ≫ e = e ≫ b ↔ F.map a ≫ F.map e = F.map e ≫ F.map b := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact ⟨congrArg _, fun h => F.map_injective h⟩

private lemma lift
    (f : (plate R n).obj A ⟶ (plate R n).obj A)
    (g : (plate R m).obj A ⟶ (plate R m).obj A) :
    g.matrix = f.matrix.map (R.red d) ↔
    (R.evalMod n).map f ≫ floor d A = floor d A ≫ (R.evalMod m).map g := by
  have := (R.isReduction_evalTrans d ((plate R n).obj A)).epi
  unfold floor
  rw [Raw.matrix_cseq_map_iff (square d),
    (R.evalTrans d).naturality_assoc, Category.assoc, cancel_epi, Functor.comp_map]
  exact square_iff (R.evalMod m) ((Raw.baseChange (R.red d)).map f) g (ort d)

/-- Coherence in precision on unary masks implies joint coherence. -/
lemma reduction
    (f : Set (I → D) → ((plate R n).obj A ⟶ (plate R n).obj A))
    (g : Set (I → D) → ((plate R m).obj A ⟶ (plate R m).obj A))
    (p : Counted (fun u => (R.evalMod n).map (f u)))
    (q : Counted (fun u => (R.evalMod m).map (g u)))
    (h : ∀ i u, MeasurableSet u →
      (g (strip i u)).matrix = (f (strip i u)).matrix.map (R.red d))
    (u) (hu : MeasurableSet u) :
    (g u).matrix = (f u).matrix.map (R.red d) :=
  (lift d ..).mpr (all p q (floor d A)
    (fun i u hu => (lift d ..).mp (h i u hu)) u hu)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Glaze
