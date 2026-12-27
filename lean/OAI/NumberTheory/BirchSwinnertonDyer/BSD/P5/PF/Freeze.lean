module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.PF.Shadow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PadApi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.SharpLat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Market
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank

/-!
# The freezing lemma: sharp cost by comparison

For products on slim rectangles limited only by scene correctness,
eligibility (splits with guard and seam data), and control on the
widths/guards/total spokes. In particular we don't ask here for prior
cost control: we can just bootstrap.
-/

@[expose] public noncomputable section

/-! ## Funding a literal projection pulse -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.PF
open P2 SharedCat P4

abbrev spokeCut (w : Spoke) : Cut Seam := ⟨_,w.seam_nonneg⟩
def stud (v : Place ℚ) (m : ℝ) : Cut Pole :=
  ⟨(m ⊔ 0) • Pole.atBase v, smul_nonneg (le_sup_right) (Pole.atBase_nonneg v)⟩

lemma coe_stud (v : Place ℚ) {m : ℝ} (h : 0 ≤ m) :
    (stud v m).val = m • Pole.atBase v := by simp [stud,h]

lemma stud_width (v : Place ℚ) {m : ℝ} (h : 0 ≤ m) :
    (stud v m).val.width = m := by simp [coe_stud v h]

lemma stud_pin (v : Place ℚ) (m : ℝ) :
    (stud v m).val.IsPin := (Pole.isPin_atBase v).smul _


/-- Left/right portions of the spoke. -/
structure Request where
  a : Spoke
  b : Spoke
  guard : Cut Pole

structure Eligible (r : Request) (w : Spoke) (K : Cut Pole) : Prop where
  sum : r.a.seam + r.b.seam = w.seam
  separate : apart r.a.seam r.b.seam
  guarded : Guards (.ofSeam r.a.seam) (.ofSeam r.b.seam) r.guard.val
  fresh : apart r.guard.val K.val

def Request.whole (w : Spoke) : Request := ⟨w,0,0⟩

lemma Eligible.whole (w K) : Eligible (.whole w) w K := by
  simp only [Request.whole]
  constructor
  · simp
  · intro z; right; simp
  · simp
  · intro z; left; rfl

/-- Projection at width n on a leaf of width m, using pin at v. -/
structure Shoot where
  w : Spoke
  v : Place ℚ
  n : ℝ
  m : ℝ
  n0 : 0 ≤ n
  lt : n < w.mass
  le : w.mass ≤ m

namespace Shoot

variable (s : Shoot) (r : Request)

def pad : Cut Seam := ⟨_, s.w.pad_nonneg (sub_nonneg.mpr s.lt.le)⟩
def p := stud s.v (s.m - s.n)
def plan : Plan :=
  ⟨seamMix s.pad,
   seamMix (spokeCut r.a),
   seamMix (spokeCut r.b) + poleMix s.p,
   poleMix (stud s.v s.m)⟩

def fee := stud s.v (s.w.price s.v (s.m-s.n))

def bill : Bill :=
  ⟨r.guard + s.fee, stud s.v (s.w.lock (s.w.mass-s.n) s.v s.m)⟩


variable {K : Cut Pole} {r}

lemma gap : 0 < s.w.mass - s.n := sub_pos.mpr s.lt
lemma m_nn : 0 ≤ s.m := s.n0.trans (s.lt.le.trans s.le)
lemma diff_nn : 0 ≤ s.m - s.n := sub_nonneg.mpr (s.lt.le.trans s.le)

lemma paid (h : Eligible r s.w K) :
    Prepaid (s.plan r) (s.bill r) s.m := by
  have pad : heft (seamMix s.pad).val = s.w.mass - s.n :=
    (heft_seamMix _).trans (s.w.pad_mass _)
  refine ⟨⟨?_,(heft_poleMix _).trans (stud_width _ s.m_nn),?_,?_,?_,
      (nulls Seam).zero_mem⟩, pad.le.trans (by linarith [s.n0,s.le]), ?_,
    ⟨fun _ => .inr rfl, .zero, stud_pin _ _, fun _ => .inl rfl⟩,
    h.guarded.pin.add (stud_pin _ _), stud_pin _ _⟩
  · simp only [plan,show ∀ x y : Cut Mix,(x+y).val = x.val+y.val from fun x y => show _ = x.val + y.val from rfl, map_add,pad,heft_seamMix,heft_poleMix]
    rw [← add_assoc, ← map_add]
    change mass (r.a.seam+r.b.seam) + s.p.val.width = _
    rw [h.sum,p,stud_width _ s.diff_nn]
    change s.w.mass + _ = _
    abel
  · intro I v
    have av := le_add_of_nonneg_right r.b.seam_nonneg |>.trans_eq h.sum
    have j : Rx.ofSeam r.a.seam ≤ Rx.ofSeam s.w.seam := (Rx.ofSeam_le_ofSeam ..).mpr av
    simp only [plan,bill,show ∀ x y, v.cut (x+y) = v.cut x + v.cut y from
      fun _ _ => Subtype.ext (map_add ..), v.cut_seamMix, v.cut_poleMix]
    refine Toll.add (.single (.costEdges v.ne r.a.compact r.b.compact h.separate
      ((Seam.costEdges_pole ..).mpr h.guarded))) (.single (.costPin v.ne
      ((Seam.costPin_pole ..).mpr ⟨s.p.property,stud_pin _ _,?_⟩)))
    rw [p,fee,coe_stud _ s.diff_nn,coe_stud _ (s.w.price_nonneg s.v s.diff_nn)]
    exact (s.w.guards_price _ s.diff_nn).weaken j le_rfl
  · intro I v
    rw [plan,bill]
    simp only [v.cut_seamMix, v.cut_poleMix]
    refine .single (.costPin v.ne
      ((Seam.costPin_pole ..).mpr ⟨Subtype.property _,stud_pin _ _,?_⟩))
    rw [coe_stud _ s.m_nn,coe_stud _ (s.w.lock_nonneg _ s.v s.m_nn)]
    exact s.w.guards_lock _ s.gap.le _ s.m_nn
  · change s.pad.val - r.a.seam - (r.b.seam+0) ∈ _
    rw [add_zero,sub_sub,h.sum]
    exact s.w.pad_nulls s.gap
  · refine ⟨?_,.zero,?_, fun _ => .inl rfl⟩
    · change apart r.a.seam (r.b.seam+0)
      rw [add_zero]; exact h.separate
    · change (0 + s.p.val).IsPin
      rw [zero_add]
      exact stud_pin _ _


lemma fresh (h : Eligible r s.w K) (a : apart (Pole.atBase s.v) K.val) :
    (s.bill r).Fresh K := by
  have p n : apart (stud s.v n).val K.val :=
    fun z => (a z).imp_left fun e => by simp [stud,e]
  refine ⟨?_, p _⟩
  intro z
  change r.guard.val z + s.fee.val z = 0 ∨ _
  rcases h.fresh z with e|e
  · rw [e,zero_add]; exact p _ z
  · exact .inr e

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I : Type} {u : I → ℝ} {s : I → Shoot} {r : I → Request}

lemma costs
    (hw : Spoke.Ctrl u (fun i => (s i).w))
    (hv : ExpLin u (fun i => (s i).v.size))
    (hm : ExpLin u (fun i => (s i).m))
    (hi : ExpLin u (fun i => ((s i).w.mass - (s i).n)⁻¹))
    (hg : ExpLin u (fun i => (r i).guard.val.width)) :
    ExpLin u (fun i => ((s i).bill (r i)).fee.val.width) := by
  have hn : ExpLin u (fun i => (s i).n) := hw.mass.of_le' fun i =>
    (abs_of_nonneg (s i).n0).le.trans (s i).lt.le
  refine ((hg.add (hw.price hv (hm.sub hn))).add (hw.lock (hw.mass.sub hn) hi hv hm)).congr fun i => ?_
  simp [Bill.fee,bill,fee,stud_width,
    (s i).w.price_nonneg (s i).v (s i).diff_nn,
    (s i).w.lock_nonneg _ (s i).v (s i).m_nn]

end Shoot
end BSD.P5.PF

/-! ## Freeze -/
open _root_.CategoryTheory CategoryTheory

namespace BSD.P5.PF
open P2 SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P4

variable {C : Context}

variable {I : Type} {u : I → ℝ}


section Point

variable {J : Type} [Fintype J] {D : C.R.Rect} {a : Panel ℝ J}
variable {K : Cut Pole} {v : Place ℚ}

lemma vol_bound {E : C.R.Rect} (i) (off : ∀ j, j ≠ i → E j = D j)
    {m} (hm : (E i).width ≤ m) (nn : 0 ≤ m) :
    E.volume ≤ D.capacity / C.R.b * m := by
  have eq : E = D.update i (E i) := by
    ext j : 1; by_cases h : j = i <;> simp [h]
    exact off j h
  have c : (D.update i C.R.ref).capacity ≤ D.capacity :=
    (le_mul_of_one_le_left (Box.capacity_nonneg _) (Box.ratio_sup_one _)).trans
      (D.capacity_axis i).ge
  rw [eq,Box.volume_update,Box.ratio,C.R.mass_ref]
  change max (E i).width 0 / C.R.b * _ ≤ _
  calc
    _ ≤ m / C.R.b * D.capacity :=
      mul_le_mul
        (div_le_div_of_nonneg_right (max_le hm nn) C.R.b_pos.le)
        ((Box.volume_le_capacity _).trans c) (Box.volume_nonneg _) (div_nonneg nn C.R.b_pos.le)
    _ = _ := by ring

lemma rank_bound (f : End (C.specs.obj D)) :
    C.R.rankA.raw f ≤ D.volume := by
  have w := C.R.rankA.raw_comp_le_left (𝟙 _) f
  rw [Category.id_comp] at w
  exact w.trans ((C.R.rankA_rectW D.physical).trans (Box.volume_onAxes ..)).le

end Point

variable {J : I → Type} [∀ i, Fintype (J i)]
variable {a : ∀ i, Panel ℝ (J i)} {D : I → C.R.Rect}

private lemma exp_width (slim : Box.Slim u D) (j : I → ℝ)
    (nn : ∀ i, 0 ≤ (D i (j i)).width) :
    ExpLin u (fun i => (D i (j i)).width) :=
  (slim.mass_bound j).of_le' fun i => (abs_of_nonneg (nn i)).le.trans
    (mass.monotone' (le_sup_left (a := D i (j i))))

private lemma exp_sum (sz : Lin u (fun i => Fintype.card (J i)))
    (f : ∀ i, J i → ℝ) (h : ExpLin (u ∘ Sigma.fst) (fun z => f z.1 z.2)) :
    ExpLin u (fun i => ∑ x, f i x) := by
  obtain ⟨c,_,w⟩ := h.bound
  refine (sz.expLin.mul ((Lin.refl _).pace.const_mul c).exp).of_le' fun i => ?_
  rw [← Finset.card_univ, ← nsmul_eq_mul,← Finset.sum_const]
  exact (Finset.abs_sum_le_sum_abs ..).trans <| Finset.sum_le_sum fun x _ => w ⟨i,x⟩

/-- Sharp cost of a parallel layer by freezing prepaid plans. -/
theorem freeze
    {K : I → Cut Pole} {t : ∀ i, J i → Plan}
    {q : ∀ i, J i → End (C.specs.obj (D i))}
    (slim : Box.Slim u D)
    (sz : Lin u (fun i => Fintype.card (J i)))
    (inj : ∀ i, Function.Injective (a i).j)
    (width : ∀ i, (D i (a i).i).width = (K i).val.width)
    (g : ∀ i, J i → Bill)
    (ok : ∀ i x, Prepaid (t i x) (g i x) (D i ((a i).j x)).width)
    (fresh : ∀ i x, (g i x).Fresh (K i))
    (fee : ExpLin (u ∘ Sigma.fst) (fun z => (g z.1 z.2).fee.val.width))
    (scene : ∀ i, Scene (a i) (K i) (t i) (q i)) :
    SubQ u (fun i => nprod Finset.univ (q i)) := by
  have nn i : 0 ≤ (D i (a i).i).width :=
    (width i).symm ▸ map_nonneg mass (K i).property
  have w := (exp_width slim _ nn).add (exp_sum sz (fun i x => (g i x).fee.val.width) fee)
  let v := boostedScale u
  have l := lin_boostedScale u
  choose T ceil err using fun z : I × ℝ => (scene z.1).approximate (width z.1)
    (Real.exp_pos (-8 * pace (v z))) (ok z.1) (fresh z.1)
  have vol : ExpLin v (fun z => (T z).ceiling.volume) :=
    ((((slim.capacity.div_const C.R.b).mul w).comp _).mono l).of_le' fun z =>
      (abs_of_nonneg (Box.volume_nonneg _)).le.trans (vol_bound _ (T z).slice.off
        (ceil z).le (add_nonneg (nn _) (Finset.sum_nonneg fun _ _ => Bill.fee_nonneg _)))
  apply Affordable.bootstrapA
  refine ⟨_,Stock.subQ_path T ((sz.comp _).mono l)
    (fun z => inj z.1) vol ((slim.comp _).mono l), Filter.Eventually.of_forall fun z => ?_⟩
  have e := err z
  rw [C.R.rankA_raw] at e
  exact e

end BSD.P5.PF

end OAI.NumberTheory.BirchSwinnertonDyer
