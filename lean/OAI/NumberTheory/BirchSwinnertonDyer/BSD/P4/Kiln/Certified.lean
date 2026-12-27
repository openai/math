module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Works
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchWeight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.MacroGlobal

/-!
# Certifying unary operations, uniform and Betti comparisons
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Kiln

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 Log SharedCat _root_.CategoryTheory CategoryTheory Short BSD.Bound Urn

open scoped Kronecker

set_option maxHeartbeats 30000

variable {R : Realization} [R.World]
variable {α I : Type} [Finite I] [LinearOrder I]
  {b : Budget α} {B : α → AxBlock ℝ I}
  {w v z : α → Wrd I}
  {k : Letter → ℝ}
  {u : Urn R b B w} {t : Urn R b B v}
  {P : Panel b I} {V : Set I}
  {M : ModelPlan} {C : Catalog R M ⊤}

lemma certify (gate : Gate b I) {hp : P.Safe} (eq : P.cuts = gate.cuts (.ord b I))
    {hw : M.Valid b B w} {hv : M.Valid b B v}
    {f : BrushAll V w v} (sg : ∀ i, (f i).op.Single (gate.key i))
    (p : (C.urn hw).Paints (C.urn hv) hp f) :
    (C.station b B).Has (gate.cuts (.ord b I)) 0 (fun i => (f i).op) :=
  Station.has_painted _ eq (hp.slot C hw) (hp.slot C hv) sg p.active p.run

lemma unary (h : C.Pure)
    (gate : Gate b I) (wf : gate.WF) (hp : P.Safe) (eq : P.cuts = gate.cuts (.ord b I))
    (hw : M.Valid b B w) (hv : M.Valid b B v)
    (f : BrushAll V w v) (sg : ∀ i, (f i).op.Single (gate.key i))
    (p : ∀ {z : α → Wrd I} {u : Urn R b B (w*z)} {t : Urn R b B (v*z)},
      u.Pure M.cost → t.Pure M.cost → u.Paints t hp (fun i => (f i).right (z i))) :
    (C.station b B).Works gate 0 (fun i => (f i).op) := by
  have : (C.station b B).Standard := {
    one hx := ModelPlan.Valid.one b (ModelPlan.Valid.allows hx)
    mul := ModelPlan.Valid.mul
    gate hk hx := C.gate hx hk
    weave hx hy := C.weave hx hy
  }
  refine Station.Works.mk' wf hw hv sg (fun i => (f i).avail) ?_
  intro z hz
  exact certify _ eq (f := fun i => (f i).right (z i)) (fun i => (sg i).right _)
    (p (h (hw.mul hz)) (h (hv.mul hz)))

lemma uniform (h : C.Pure)
    (hw : M.Valid b B w) (hv : M.Valid b B v)
    {f : ∀ i, Matrix (v i).ι (w i).ι ℤ}
    (hu : ∀ i, WW.Uniform (w i) (v i) (f i)) (hb : BoxMat f) :
    (C.station b B).Works .glob 0 (fun i => (WAtom.coeff (w i) (v i) (f i)).op) := by
  refine unary h .glob trivial Panel.safe_nil rfl hw hv
    (fun i => Brush.uniform ∅ _ (hu i)) (by simp) ?_
  intro z u t a b
  refine (a.uniformImpl b _ (fun i => (hu i).prod (.one (z i))) (hb.kron .one)).congr ?_
  intro i p g
  simp
  rw [Matrix.castInt_kronecker, Matrix.castInt_one]

omit [Finite I] [LinearOrder I] in
lemma cuts (x : I) (s : Cut (Ctrl b.u ℝ)) :
    (Panel.beacon x s).cuts = (Gate.arch x s).cuts (.ord b I) :=
  congrArg (fun y => [y]) (iarch_eq x s)

lemma bleach (h : C.Pure)
    (hw : M.Valid b B w) (x : I) {c} (hc : Lin b.u c)
    {s : Cut (Ctrl b.u ℝ)} (hs : Slate c s.val) :
    (C.urn hw).Tints (C.urn (hw.bleach x c)) (Panel.safe_beacon x s)
      (fun i => Wash.bleachAt (w i) x (c i) (s.atIndex i)) :=
  ((h hw).bleachesImpl x hc hs (h _)).congr (fun _ _ _ => rfl)

lemma bleachHas (h : C.Pure) (b : Budget α) (B : α → AxBlock ℝ I) :
    (C.station b B).BleachHas where
  bleachOut hw x _ hc s hs :=
    certify _ (cuts x s) (by simp) (bleach h hw x hc hs).hom
  bleachIn hw x _ hc s hs :=
    certify _ (cuts x s) (by simp) (bleach h hw x hc hs).inv

lemma betti {u : Urn R b B (w*z)} {t : Urn R b B ((fun i => WW.base (w i).ι)*z)}
    (hu : u.Pure k) (ht : t.Pure k)
    (x : I) {c} (hc : Lin b.u c)
    {s : Cut (Ctrl b.u ℝ)} (hs : Slate c s.val)
    (ha : ∀ i, (w i).All (WW.Bleaching x (c i))) :
    u.Tints t (Panel.safe_beacon x s) (fun i =>
      (Wash.betti (w i) x (ha i).bleach_axes (s.atIndex i)).right (z i)) := by
  obtain ⟨_,hu',a⟩ := hu.bleach x hc hs
  obtain ⟨_,ht',d⟩ := ht.bleach x hc hs
  refine Tints.of_tints a d a.active
    ((hu'.weaveImpl ht' (fun i =>
      (ha i).bleachWeave.prod (.refl ((z i).bleach x (c i))))).on _) ?_
  intro i p g
  rw [Wash.bleach_hom_mat, Wash.bleach_hom_mat, Wash.weave_hom_op, WOp.mat_weave]
  simp
  rw [WW.Weave.mat_prod, WW.All.bleachWeave_mat, WW.Weave.mat_refl, Matrix.one_kronecker_one,
      Matrix.castInt_one, Matrix.one_mul, WW.bleachMat_all _ _ _ _ _ (ha i),
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

lemma bettiWorks (h : C.Pure)
    (a : Letter) (x : I) {c : α → ℝ}
    (hw : M.Valid b B (fun i => .ins a x (c i)))
    (s : Cut (Ctrl b.u ℝ)) (hs : Slate c s.val) :
    (C.station b B).Works (.arch x s) 0
      (fun i => (WAtom.bettiOut (.ins a x (c i)) x (s.atIndex i)).op) ∧
    (C.station b B).Works (.arch x s) 0
      (fun i => (WAtom.bettiIn (.ins a x (c i)) x (s.atIndex i)).op) := by
  have hc : Lin b.u c := hw.ctrl.radius.of_le' (fun _ => le_rfl)
  have ha (i) : (Wrd.ins a x (c i)).All (WW.Bleaching x (c i)) := by simp [WW.Bleaching]
  have v := ModelPlan.Valid.base b hw.allows a.ι
  exact ⟨unary h (.arch x s) trivial (Panel.safe_beacon x s) (cuts x s) hw v
    (fun i => (Wash.betti _ x (ha i).bleach_axes (s.atIndex i)).hom) (by simp)
    (fun hu ht => (betti hu ht x hc hs ha).hom),
    unary h (.arch x s) trivial (Panel.safe_beacon x s) (cuts x s) v hw
    (fun i => (Wash.betti _ x (ha i).bleach_axes (s.atIndex i)).inv) (by simp)
    (fun hu ht => (betti ht hu x hc hs ha).inv)⟩

lemma arch (u : Urn R b B w) (x : I) (s : Cut (Ctrl b.u ℝ))
    {φ : ArchSector → ℤ} (hc : IsLocallyConstant φ) :
    u.Shade u (Panel.safe_beacon x s) (fun _ _ g => φ (.ofRep (g x)) • 1) := by
  obtain ⟨_,hu⟩ := u.framed
  have hx := u.slot (Panel.safe_beacon x s)
  rw [cuts] at hx
  have h := hx.archWeight hu.cr hc
  rw [← cuts] at h
  intro y
  have l := (add_zero y).le
  have v := h.vote _ l
  exact ⟨_,(Panel.armed_beacon x s).openOn R B,_,v.evidence (by simp [ArchKeys]),
    v.lift h l⟩

lemma prism {x : I} {s : Cut (Ctrl b.u ℝ)} {Y : Type} {f : ArchSector → Y}
    (hc : IsLocallyConstant f)
    (z : Y → Ballot w v) (h : ∀ y, u.Shade t (Panel.safe_beacon x s) (z (f y))) :
    u.Shade t (Panel.safe_beacon x s) (fun i p g => z (f (.ofRep (g x))) i p g) := by
  classical
  let := hc.range_finite.fintype
  let φ (y : Set.range f) (a : Y) : ℤ := if (y:Y) = a then 1 else 0
  have h (y : Set.range f) : u.Shade t (Panel.safe_beacon x s) (z y) := by
    obtain ⟨_,a,rfl⟩ := y; exact h a
  refine (Shade.sum (fun y => (arch _ x s (hc.comp (φ y))).mul (h y))).congr ?_
  intro i p g
  simp only [Finset.sum_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (⟨_,Set.mem_range_self (.ofRep (g x))⟩ : Set.range f)]
  · simp [φ]
  · intro y _ hn
    simp [φ, mt Subtype.ext hn]
  · simp

/-- Unary operation concentrated at one axis, with cutoffs
across an interval of bounded length. The `sector` condition
is the local integer-matrix description in Betti coordinates. -/
structure Roller (b : Budget α) (f : BrushAll ∅ w v) (x : I) (c d : α → ℝ) : Prop where
  lin : Lin b.u c
  width : ∃ K, ∀ i, d i ≤ c i + K
  low (i : α) : (w i).All (WW.Bleaching x (c i))
  low' (i : α) : (v i).All (WW.Bleaching x (c i))
  high (i : α) : (w i).Ceiling x (d i)
  high' (i : α) : (v i).Ceiling x (d i)
  sector : ∃ j : ArchSector → Board w v,
    IsLocallyConstant j ∧ (∀ a, BoxMat (j a)) ∧
    ∀ i p g, let a := ArchSector.ofRep (g x)
      (j a i).castInt _ * (w i).coeff.act p a.gal =
        (v i).coeff.act p a.gal * (f i).op.mat p g

namespace Roller
variable {f : BrushAll ∅ w v} {x : I} {c d e : α → ℝ}

def Runs (R : Realization) [R.World] (b : Budget α) (B : α → AxBlock ℝ I)
    (k : Letter → ℝ) (f : BrushAll ∅ w v) (z : α → Wrd I) : Prop :=
  ∀ u : Urn R b B (w*z), ∀ t : Urn R b B (v*z), u.Pure k → t.Pure k →
    u.Paints t Panel.safe_nil (fun i => (f i).right (z i))

omit [Finite I] [LinearOrder I] in
lemma pull (h : Roller b f x c d) {β : Type} (r : β → α) :
    Roller (w := w ∘ r) (v := v ∘ r) (b.comp r) (fun i => f (r i)) x (c ∘ r) (d ∘ r) := by
  obtain ⟨K,hK⟩ := h.width
  obtain ⟨j,hj,hb,hs⟩ := h.sector
  exact ⟨h.lin.comp r, ⟨K,fun i => hK _⟩, fun i => h.low _, fun i => h.low' _,
    fun i => h.high _, fun i => h.high' _, fun a i => j a (r i),
    hj.comp (fun m i => m (r i)), fun a => (hb a).reindex r, fun i => hs _⟩

lemma finish (h : Roller b f x c d) (hz : ∀ i, (z i).Ceiling x (d i)) :
    Runs R b B k f z := by
  intro u t hu ht
  obtain ⟨K,hK⟩ := h.width
  obtain ⟨j,hj,hb,sq⟩ := h.sector
  refine hu.paints_of_beacon ht x h.lin
    ((hu.ctrl.tab_scale k (fun i => WW.ceiling_mul.mpr ⟨h.high i,hz i⟩)).shift K hK)
    ((ht.ctrl.tab_scale k (fun i => WW.ceiling_mul.mpr ⟨h.high' i,hz i⟩)).shift K hK) ?_
  intro s hs
  obtain ⟨u',hu',p⟩ := hu.bleach x h.lin hs
  obtain ⟨t',ht',q⟩ := ht.bleach x h.lin hs
  let g (m : Board w v) : Board (faded (w*z) x c) (faded (v*z) x c) :=
    fun i => m i ⊗ₖ (1 : Matrix (z i).ι (z i).ι ℤ)
  have hg a : u'.Slip t' (Panel.safe_beacon x s) (g (j a)) :=
    (hu'.uniformImpl ht').slip _
      (fun i => (WW.Uniform.scalar (h.low i).bleach_length (h.low' i).bleach_length
        (j a i)).prod (.one ((z i).bleach x (c i)))) ((hb a).kron .one)
  refine Paints.of_shade (openOn_empty _ _ _) (Shade.of_tints p q
    (prism hj (fun m => coats _ _ (g m)) hg) ?_)
  intro i ℓ r
  rw [Wash.bleach_hom_mat, Wash.bleach_hom_mat]
  dsimp only [Pi.mul_apply]
  rw [WW.bleachMat_mul (w i) (z i), WW.bleachMat_mul (v i) (z i),
    WW.bleachMat_all _ _ _ _ _ (h.low i),
    WW.bleachMat_all _ _ _ _ _ (h.low' i), Brush.right_op, WOp.mat_right]
  change (j _ i ⊗ₖ (1 : Matrix (z i).ι (z i).ι ℤ)).castInt _ * _ = _
  rw [Matrix.castInt_kronecker, Matrix.castInt_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, sq,
    Matrix.one_mul, Matrix.mul_one]

lemma Runs.shade (r : Runs R b B k f z) (hp : P.Safe)
    {w' v' : α → Wrd I} (ew : w' = w*z) (ev : v' = v*z)
    {u : Urn R b B w'} {t : Urn R b B v'} (hu : u.Pure k) (ht : t.Pure k)
    (g : Ballot w' v')
    (eq : HEq g (fun i => ((f i).right (z i)).op.mat)) :
    u.Shade t hp g := by
  subst w' v'
  rw [eq_of_heq eq]
  exact ((r u t hu ht).on hp).shade

lemma step (h : Roller b f x c d) (pk : Peak b z x e)
    (gt : ∀ i, d i < e i)
    (r : Runs R b B k f (faded z x e)) : Runs R b B k f z := by
  intro u t hu ht
  refine hu.paints_of_beacon ht x pk.lin
    (hu.ctrl.tab_scale k (fun i =>
      WW.ceiling_mul.mpr ⟨(h.high i).mono (gt i).le,pk.ceiling i⟩))
    (ht.ctrl.tab_scale k (fun i =>
      WW.ceiling_mul.mpr ⟨(h.high' i).mono (gt i).le,pk.ceiling i⟩)) ?_
  intro s hs
  obtain ⟨u',hu',p⟩ := hu.bleach x pk.lin hs
  obtain ⟨t',ht',q⟩ := ht.bleach x pk.lin hs
  have ew i : ¬ (w i).Hit x (e i) := fun z => (gt i).not_ge (z.le (h.high i))
  have ev i : ¬ (v i).Hit x (e i) := fun z => (gt i).not_ge (z.le (h.high' i))
  have ew' : faded (w*z) x e = w * faded z x e :=
    funext fun i => congrArg (· * faded z x e i) (WW.bleach_self (ew i))
  have ev' : faded (v*z) x e = v * faded z x e :=
    funext fun i => congrArg (· * faded z x e i) (WW.bleach_self (ev i))
  refine Paints.of_shade (openOn_empty _ _ _) (Shade.of_tints p q
    (r.shade _ ew' ev' hu' ht' (fun i => ((f i).right (faded z x e i)).op.mat) HEq.rfl) ?_)
  intro i ℓ a
  rw [Wash.bleach_hom_mat, Wash.bleach_hom_mat]
  dsimp only [Pi.mul_apply]
  rw [WW.bleachMat_mul, WW.bleachMat_mul,
    WW.bleachMat_no _ _ _ _ _ (ew i), WW.bleachMat_no _ _ _ _ _ (ev i),
    Brush.right_op, WOp.mat_right, Brush.right_op, WOp.mat_right,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]

omit [Finite I] [LinearOrder I] in
lemma peak (hc : WrdCtrl b.u z) (h : ∀ i, ¬ (z i).Ceiling x (d i)) :
    ∃ e, Peak b z x e ∧ ∀ i, d i < e i := by
  choose a e gt p using fun i => (WW.ceiling_or_pivot ..).resolve_left (h i)
  exact ⟨e, ⟨hc.lin_pivot (x := fun _ => x) (fun i => ⟨_,p i⟩),
    fun i => (p i).hit, fun i => (p i).ceiling⟩,gt⟩

lemma bounded (h : Roller b f x c d) (n : ℕ) (hn : ∀ i, (z i).length ≤ n) :
    Runs R b B k f z := by
  classical
  induction n generalizing α with
  | zero =>
    refine h.finish fun i => ?_
    rcases WW.ceiling_or_pivot (z i) x (d i) with hc|⟨_,_,_,p⟩
    · exact hc
    · exact absurd (p.hit.length_lt.trans_le (hn i)) (Nat.not_lt_zero _)
  | succ n ih =>
    let col i := decide ((z i).Ceiling x (d i))
    intro u t hu ht
    refine Paints.of_patch (openOn_empty _ _ _) col (fun j => ?_)
    obtain ⟨_,hu',p⟩ := hu.pull (fiberIn col j)
    obtain ⟨_,ht',q⟩ := ht.pull (fiberIn col j)
    refine ⟨_,_,Panel.safe_nil,p,q,?_⟩
    have h' := h.pull (fiberIn col j)
    cases j
    · have hc : WrdCtrl (b.comp (fiberIn col false)).u (z ∘ fiberIn col false) :=
        WrdCtrl.of_mul_right (w := w ∘ fiberIn col false) hu'.ctrl
      obtain ⟨_,pk,gt⟩ := peak (b := b.comp _) (x := x) (d := d ∘ fiberIn col false) hc
        (fun i => of_decide_eq_false i.property)
      exact h'.step pk gt (ih h' (fun i =>
        Nat.lt_succ_iff.mp ((pk.hit i).length_lt.trans_le (hn i)))) _ _ hu' ht'
    · exact h'.finish (z := z ∘ fiberIn col true)
        (fun i => of_decide_eq_true i.property) _ _ hu' ht'

lemma works (hC : C.Pure) (hw : M.Valid b B w) (hv : M.Valid b B v)
    (f : BrushAll ∅ w v) (x : I) (c d : α → ℝ)
    (sg : ∀ i, (f i).op.Single .glob)
    (h : Roller b f x c d) :
    (C.station b B).Works .glob 0 (fun i => (f i).op) := by
  refine unary hC .glob trivial Panel.safe_nil rfl hw hv _ sg ?_
  intro z _ _ hu ht
  obtain ⟨n,hn⟩ := (WrdCtrl.of_mul_right (w := w) (z := z) hu.ctrl).length_le
  exact h.bounded n hn _ _ hu ht

end Roller

lemma focused (h : C.Pure) {L N : Type}
    (w : WW L) (v : WW N) (f : Coeff.GeoMap w.coeff v.coeff)
    (x : I) {c d} (hc : Lin b.u c) (hd : Lin b.u d)
    (near : ∃ K, ∀ i, |c i - d i| ≤ K)
    (hw : M.Valid b B (fun i => w.focus x (c i)))
    (hv : M.Valid b B (fun i => v.focus x (d i)))
    (ha : ∀ i, (WAtom.coeff (w.focus x (c i)) (v.focus x (d i)) f.matrix).op.Avail) :
    (C.station b B).Works .glob 0 (fun i =>
      (WAtom.coeff (w.focus x (c i)) (v.focus x (d i)) f.matrix).op) := by
  refine Roller.works h hw hv (fun i => Brush.coeff _ _ _ _ (ha i))
    x (fun i => min (c i) (d i)) (fun i => max (c i) (d i)) (by simp) ?_
  refine ⟨hc.min hd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨K,hK⟩ := near
    exact ⟨K,fun i => by rw [← sub_le_iff_le_add', max_sub_min_eq_abs, abs_sub_comm]; exact hK i⟩
  · simp [WW.Bleaching]
    exact fun _ _ _ _ => trivial
  · simp [WW.Bleaching]
    exact fun _ _ _ _ => trivial
  · simp [WW.ceiling_iff]
    exact fun _ _ _ _ => trivial
  · simp [WW.ceiling_iff]
    exact fun _ _ _ _ => trivial
  · refine ⟨fun a _ => f.conj a.gal, ?_, fun a => BoxMat.const _, ?_⟩
    · exact (f.isLocallyConstant.comp_continuous
        (show Continuous ArchSector.gal from continuous_subtype_val)).comp (fun g i => g)
    intro i p g
    dsimp only
    rw [WW.coeff_act_focus, WW.coeff_act_focus]
    exact (f.spec p _).symm

lemma shortWorks (h : C.Pure) (b : Budget α) (B : α → AxBlock ℝ I) :
    (C.station b B).ShortWorks where
  uniform hw hv _ hu hb := uniform h hw hv hu hb
  bettiOut a x _ hw s hs := (bettiWorks h a x hw s hs).1
  bettiIn a x _ hw s hs := (bettiWorks h a x hw s hs).2
  geo w v f x _ hc hw hv :=
    focused h w v f x hc hc ⟨0, by simp⟩ hw hv
      (fun _ => WOp.geo_avail w v x _ f)
  refocus w x _ _ lc ld near hw hv ha :=
    focused h w w (.id _) x lc ld near hw hv ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Kiln
