module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bench
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Retreat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Anvil.Prices
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.HardUnpin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LegUnpin


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P2.RepBy.Rel
open SharedCat

universe h
variable {P : Type*} [Category.{h} P] [Preadditive P]

variable {I : Type*} [Finite I] [LinearOrder I]
  {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {X Y : Sh I T (Obj P)} {t : T} {x y : P}
  {r : RepAt X t x}

omit [LinearOrder I] in
lemma reflects_unit {s : RepAt Y t y}
    {f : Sat X Y 0} {p : Cut T} {j : x ⟶ y} (h : r.Rel s (f.Γ.now t) j)
    (k : f.Recovers p)
    (hx : ∀ d, IsIso (QSlot.inc X p d))
    (hy : ∀ d, IsIso (QSlot.inc Y p d)) :
    IsIso j :=
  h.iso_of_iso (k.isoΓ t (fun _ => by infer_instance) (hy _))

omit [LinearOrder I] in
lemma pull_back {a b : T} {z : P}
    {rz : RepAt Y a z} {rx : RepAt X b x} {ry : RepAt Y b y}
    {f : Sat X Y 0} {p : Cut T} (hf : f.Recovers p) (le : a + p.val ≤ b)
    {j : x ⟶ y} {i : z ⟶ y}
    (hj : rx.Rel ry (f.Γ.now b) j)
    {e : a ≤ b} (hi : rz.Rel ry ((Γ Y).map (homOfLE e)) i) :
    ∃ g, g ≫ j = i := by
  obtain ⟨g,hg⟩ := hf.Γ.pull a b le
  exact ⟨_, ((rz.rel_send rx g).comp hj).unique (hg.symm ▸ hi)⟩

end BSD.P2.RepBy.Rel

namespace BSD.P4.WX
open P2 P3.Vol Log SharedCat QSlot _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound LegTwist Anvil

attribute [local irreducible] P2.Γ

variable {C : Context} {W : WX C} {N : W.α → ℝ}
section
variable {X Y : W.RatSh} {a b : W.T} {x y z : W.vpG (.rat _)}
  {f : Sat X Y 0}
  {rz : RepAt Y a z} {rx : RepAt X b x} {ry : RepAt Y b y}

lemma pull_prec {p : Cut W.T} (hf : (paidSat N f).Recovers p)
    (le : a + p.val ≤ b) {j : x ⟶ y} {i : z ⟶ y}
    (hj : rx.Rel ry (f.Γ.now b) j)
    {e : a ≤ b} (hi : rz.Rel ry ((Γ Y).map (homOfLE e)) i) :
    ∃ g, g ≫ (W.toPrec N).map j = (W.toPrec N).map i :=
  RepBy.Rel.pull_back hf le
    ((hj.push_app W.toArch).push_app (W.mist N))
    ((hi.push_inc W.toArch).push_inc (W.mist N))

lemma pull_weight (hy : y.IsConcrete) (hz : z.IsConcrete)
    {j : x ⟶ y} {i : z ⟶ y}
    (hf : ∃ g, g ≫ (W.toPrec N).map j = (W.toPrec N).map i) :
    ∃ f : W.toReal.obj z ⟶ W.toReal.obj x,
      MWeight W.b.u (-N)
        (fun t => ((i.raw t).toReal - f.raw t ≫ (j.raw t).toReal).matrix) := by
  obtain ⟨g,hg⟩ := hf
  obtain ⟨f,rfl⟩ := W.portray_surjective N g
  have e : W.portray N (W.toReal.map i) = W.portray N (f ≫ W.toReal.map j) :=
    hg.symm.trans (W.portray_comp ..).symm
  have w := (W.portray_eq_iff _ _ _ hz hy).mp e
  have l := W.b.linLe_basic_u.le
  exact ⟨f,w.rescale l.rel l.scaleRatio' l.scaleRatio⟩

end

namespace Bench

variable (k : W.Bench) {q r : W.Heat} (a : Forge) (h : q ≤ r)

/-! ## Sections with added archimedean allowance -/

lemma rebate {p : Cut W.T} (s : W.Retreat N (a.height • k.cut h) p) :
    (paidSat N (k.slash k.cuts (charge a h))).Recovers p := by
  obtain ⟨_,i⟩ := k.recovers a h
  have b := paid_inv N i
  exact Sat.Recovers.of_killed ⟨_,b⟩ (reg_prec N (k.regular _ _ h))
    (reg_prec N (k.regular _ _ h)) (s.slot (k.tray k.cuts _) (k.valid _)).killed

lemma funded {p : Cut W.T} (s : W.Retreat N (a.height • k.cut h) p) {l m : W.Cap}
    (hr : k.High (hot a r) l) (hq : k.High (hot a q) m) (e : l ≤ m)
    (b : k.twist l + p.val ≤ k.twist m) :
    ∃ g, g ≫ (W.toPrec N).map (k.rise a h hq (k.high_mono hr e)) =
      (W.toPrec N).map (k.inc hr e) :=
  pull_prec (k.rebate a h s) b (k.relE (charge a h) hq (k.high_mono hr e))
    (k.rel_inc hr e)

variable {l m : W.Cap}

lemma coverage (e : l ≤ m) (nn : 0 ≤ N)
    (pay : ∀ i, (k.stair h).per i * N i ≤ (m-l) i (.infinite ())) :
    ∃ p, W.Retreat N (a.height • k.cut h) p ∧ k.twist l + p.val ≤ k.twist m := by
  have nn' : 0 ≤ m - l := sub_nonneg.mpr e
  let d : Cut W.P := ⟨Ctrl.uniform (m-l),fun i => by
    simpa using Pole.uniform_le.mpr (nn' i)⟩
  refine ⟨pinCut k.root d,(k.stair h).retreat' nn ?_ _,?_⟩
  · intro i
    change _ • Pole.H ≤ Pole.uniform ((m-l) i)
    rw [Pole.H, ← Pole.uniform_single, Pole.uniform_le]
    intro x
    rcases eq_or_ne x (.infinite ratInf) with rfl | ne
    · rw [Finsupp.single_eq_same]
      exact pay i
    · rw [Finsupp.single_eq_of_ne ne]
      exact nn' i x
  · change k.lays.twist + W.pole k.root l + W.pole k.root (m-l) ≤
      k.lays.twist + W.pole k.root m
    rw [add_assoc, ← map_add, add_sub_cancel]

abbrev shore (A : Primary) (i : W.α) := (k.lays.valid i).shore A

private lemma settle (p r d : ℝ) (h : 0 ≤ d) :
    let v := -(-d / XTide.budget p r)
    0 ≤ v ∧ p * Real.exp r * v ≤ d := by
  have pos : 0 < XTide.budget p r := zero_lt_one.trans_le (le_max_left ..)
  rw [neg_div, neg_neg]
  exact ⟨div_nonneg h pos.le,
    (mul_le_mul_of_nonneg_right (le_max_right ..) (div_nonneg h pos.le)).trans
      (mul_div_cancel₀ d pos.ne').le⟩

lemma shrink (A : Primary) (hr : k.High (hot (.plain A) r) l)
    (hq : k.High (hot (.plain A) q) m) (e : l ≤ m) :
    Shrink C.bulkRate W.b.u (k.shore A) (q := q.val) (r := r.val) h
      (a := l.val) (b := m.val) hr hq e := by
  let w := fun i => -((m-l) i (.infinite ())) / XTide.budget C.bulkRate (r.val i)
  have settle' (i) := settle C.bulkRate (r.val i) _ ((sub_nonneg.mpr e) i (.infinite ()))
  obtain ⟨p,s,b⟩ := k.coverage (.plain A) h e (N := -w) (fun i => (settle' i).1) (fun i => (settle' i).2)
  obtain ⟨f,u⟩ := pull_weight (k.strictE (k.high_mono hr e)) (k.strictE hr)
    (k.funded (.plain A) h s hr hq e b)
  rw [neg_neg] at u
  exact ⟨f.raw,u⟩

/-! ## Bands at finite places -/

private abbrev nail (v : W.Plc) (t : Cut W.Depth) : Cut W.P :=
  RefinesPole.pinCutCtrl Pole v v.ctrl t

private lemma pin_nail (i : W.I) (v : W.Plc) (t : W.Depth) :
    W.pin i v t = pinCut i (nail v ⟨max t 0,le_sup_right⟩) := by
  refine Subtype.ext ?_
  rw [coe_pin,pole_apply,coe_pinCut]
  refine congrArg _ (Ctrl.ext (funext fun _ => ?_))
  rw [Ctrl.uniform_apply,Places.single_apply,Pole.uniform_single]
  rfl

private lemma unit_nail (v : W.Plc) (l m : W.Depth) (x)
    (p : Cut W.T)
    (s : SlotAcyclic (RΓ (W.XG (.rat _) (k.word x)))
        [p, pinCut k.root (nail v ⟨max (m - l) 0,le_sup_right⟩)]) :
    ∀ d, IsIso (QSlot.inc (k.slot (k.pinCuts v (m-l)) x) p d) := by
  apply ((W.isPMatG _ (k.valid x)).toIsSheaf.iso_qslot_iff
    (k.ratB x v l m).sound.blank.regular).mpr
  apply s.of_mem
  exact List.mem_cons.mpr (.inl (pin_nail ..).symm)

abbrev band (v : W.Plc) (l m : W.Depth) := k.drawB (charge a h) v l m

lemma band_recovers (v : W.Plc) (d : W.Depth) :
    (k.slash (k.pinCuts v d) (charge a h)).Recovers (a.height • k.cut h) :=
  (k.bid_charge a h).recovers_eval (.rat _) (k.mark _ v d) (k.mark _ v d)

lemma band_raw (A : Primary) (v : W.Plc) (l m : W.Depth) (i) :
    (k.band (.plain A) h v l m).raw i =
      (k.shore A i).rational.alphaBand (h i) (v i) (l i) (m i) :=
  ((k.shore A i).toTide.push_alphaBand (Shore.rat C.R) (h i) (v i) (l i) (m i)).symm

end Bench

namespace Bench
variable (k : W.Bench) {q r : W.Heat} (a : Forge) (h : q ≤ r)
  {v : W.Plc} (hv : ∀ i, v i ≠ .infinite ()) (l m : W.Depth)

include hv in
lemma band_iso : IsIso (k.band a h v l m) := by
  let d : Cut W.Depth := ⟨max (m-l) 0,le_sup_right⟩
  have away (i) : apart ((nail v d).val i) Pole.H := by
    change apart (d.val i • Pole.atBase (v i)) _
    rw [← Pole.uniform_single]
    exact Pole.apart_uniform_H (Finsupp.single_eq_of_ne (hv i).symm)
  have s := W.unpinned_finite (a.height • (k.stair h).band) (nail v d)
    (fun i => (Pole.isPin_atBase (v i)).smul _) away
  have iso (x) := k.unit_nail v l m x (a.height • k.cut h) (by rw [(k.stair h).thick_cut]; exact s (k.valid x) k.root)
  exact (k.relB (charge a h) v l m).reflects_unit (k.band_recovers a h v _) (iso _) (iso _)

private lemma good_inverse {I : Type} {R : Type*} [Ring R]
    {b : Budget I} {L : Plot R} {S : I → Subring R}
    {X Y : VP L b S} (x : X.IsConcrete) (y : Y.IsConcrete)
    {f : X ⟶ Y} (i : IsIso f)
    {g : ∀ t, Y.raw t ⟶ X.raw t} (e : ∀ t, g t ≫ f.raw t = 𝟙 _) :
    L.Good b (VP.matrices g) := by
  have c (t) : f.raw t ≫ (inv f).raw t = 𝟙 _ :=
    congrArg (fun j => j.raw t) (IsIso.hom_inv_id f)
  have eq : g = (inv f).raw := funext fun t => by
    rw [← Category.id_comp ((inv f).raw _), ← e t, Category.assoc, c, Category.comp_id]
  rw [eq]
  exact (VP.good_iff_concrete y x _).mp (inv f).good

variable (v) (A : Primary)

abbrev back (i) :=
  Tide.Regular.back (k.shore A i).regular (h i) (v i) (l i) (m i)

lemma cancel_back (i) :
    k.back h v l m A i ≫ (k.band (.plain A) h v l m).raw i = 𝟙 _ := by
  rw [band_raw]
  have : IsIso ((k.shore A i).rational.alphaBand (h i) (v i) (l i) (m i)) :=
    (k.shore A i).regular ..
  exact IsIso.inv_hom_id _

include hv

theorem good_back : Good W.b.u (k.back h v l m A) :=
  (good_inverse (k.strictB ..) (k.strictB ..)
    (k.band_iso (.plain A) h hv l m) (k.cancel_back h v l m A)).mono W.b.linLe_basic_u.le

end BSD.P4.WX.Bench

/-! ## Reading anchor via Mayer–Vietoris -/

namespace BSD.P4.Anvil
open P2 P3.Vol Log SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {I : Type} {X : I → Ribbon}
  (u : I → ℝ) (v : ∀ i, (X i).Valid C) (A : Primary)
  {q r t : I → ℝ} (h : q ≤ r) (k : r ≤ t)
  (a : I → Wide.Pole (Place ℚ))

variable (X) in
abbrev rim (s : I → ℝ) (i : I) :=
  (X i).prim A (s i)

variable (X) in
abbrev twist (q r s : I → ℝ) (i : I) :=
  (rim X A s i).minus (q i) (r i) A.height

abbrev Q (C : Context) (X : Ribbon) (a : Wide.Pole (Place ℚ)) :=
  (Shore.rat C.R).obj ((X.wide C).E a)

abbrev Sec (C : Context) (X : I → Ribbon) (a : I → Wide.Pole (Place ℚ)) :=
  ∀ i, ((X i).wide C).High (a i)

abbrev alpha (hr : Sec C (rim X A r) a) (ht : Sec C (rim X A t) a) (i) :=
  (Forge.plain A).alphaQ (v i) (k i) (hr i) (ht i)

abbrev mu (hμ : Sec C (twist X A q r t) a) (ht : Sec C (rim X A t) a) (i) :=
  (Forge.plain A).muQ (v i) A.height (h i) (hμ i) (ht i)

/-- Mayer–Vietoris anchor before reading. -/
def Moor (uniform : Prop) : Prop :=
  Sec C (rim X A q) a ∧ ∃ (hr : Sec C (rim X A r) a)
    (ht : Sec C (rim X A t) a)
    (hμ : Sec C (twist X A q r t) a)
    (f : ∀ i, Q C (rim X A t i) (a i) ⟶ Q C (rim X A r i) (a i)),
    Good u f ∧ (uniform → ∃ d : ℕ, 0 < d ∧ ∀ i, (d • f i).over C.R.W.iAQ) ∧
      ∀ i, ∃ g, f i ≫ alpha v A k a hr ht i + g ≫ mu v A h a hμ ht i = 𝟙 _

namespace Moor
variable {u v A h k a} {fixed : Prop}

private lemma read_span {D : Type*} [Category* D] [Preadditive D]
    {r t m l : D} {α : r ⟶ t} {μ : m ⟶ t} {f : t ⟶ r} {a : r ⟶ l} {b : t ⟶ l}
    (e : ∃ g, f ≫ α + g ≫ μ = 𝟙 _) (x : α ≫ b = a) (y : μ ≫ b = 0) : f ≫ a = b := by
  obtain ⟨g,h⟩ := e
  nth_rw 1 [← Category.id_comp b]
  rw [← h,Preadditive.add_comp,Category.assoc,Category.assoc,x,y,Limits.comp_zero,add_zero]

lemma dock (w : Moor u v A h k a fixed) :
    Dock u (fun i => (v i).pilot A) fixed h t a := by
  obtain ⟨hq,hr,ht,hμ,f,i,d,e⟩ := w
  refine ⟨hq,hr,ht,f,i,fun z => ?_,fun i => read_span (e i) ?_ ?_⟩
  · obtain ⟨n,p,q⟩ := d z
    exact .const p q
  · unfold alpha
    rw [← Forge.alpha_eq]
    exact (((v i).pilot A).read (h i)).alpha_atE (k i) (hr i) (ht i)
  · exact (v i).mu_pilot A (h i) _ _ _ _

end BSD.P4.Anvil.Moor

namespace BSD.P4.WX.Bench
open P2 P3.Vol Log SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Anvil

variable {C : Context} {W : WX C}

/-- Estimates on any arrow of VP in strict gauges. -/
lemma estimates {X Y : W.vpG (.rat _)} (x : X.IsConcrete) (y : Y.IsConcrete) (f : X ⟶ Y) :
    Good W.b.u f.raw ∧ ((∃ c, ∀ i, W.b.u i ≤ c) →
      ∃ d : ℕ, 0 < d ∧ ∀ i, (d • f.raw i).over C.R.W.iAQ) := by
  have g := (VP.good_iff_concrete x y _).mp f.good
  refine ⟨g.mono W.b.linLe_basic_u.le, ?_⟩
  rintro ⟨c,h⟩
  obtain ⟨d,p,q⟩ := (C.R.W.plotAQ_good_iff.mp g).2 c
  refine ⟨d,p,fun i j k => ?_⟩
  let e : (X.raw i ⟶ Y.raw i) →+ C.R.W.AQ := ⟨⟨fun g => g.matrix j k, rfl⟩,fun _ _ => rfl⟩
  change e _ ∈ _
  rw [map_nsmul]
  exact q i (h i) j k

lemma moor (k : W.Bench) (A : Primary) {q r t : W.Heat} (h : q ≤ r) (s : r ≤ t)
    {b : W.Cap}
    (hq : k.High (hot (.plain A) q) b)
    (hr : k.High (hot (.plain A) r) b)
    (ht : k.High (hot (.plain A) t) b)
    (mr : k.High (minus (hot (.plain A) r) q r A.height) b)
    (mt : k.High (minus (hot (.plain A) t) q r A.height) b)
    {fixed : Prop} (hx : fixed → ∃ c, ∀ i, W.b.u i ≤ c) :
    Moor W.b.u k.lays.valid A (q := q.val) (r := r.val) (t := t.val) h s b fixed := by
  obtain ⟨_,e⟩ := k.mv (.plain A) A.height h s mr mt hr ht
  obtain ⟨f,g,w⟩ := e.span
  obtain ⟨x,y⟩ := estimates (k.strictE ht) (k.strictE hr) f
  exact ⟨hq,hr,ht,mt,f.raw,x,fun z => y (hx z),
    fun i => ⟨g.raw i,congrArg (fun j => j.raw i) w⟩⟩

end BSD.P4.WX.Bench

end OAI.NumberTheory.BirchSwinnertonDyer
