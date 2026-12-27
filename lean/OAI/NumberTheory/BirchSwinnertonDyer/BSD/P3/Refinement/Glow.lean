module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Blaze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RelayMeasured

/-!
# Integrating simple Witt scalars
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Refinement

open SharedCat _root_.MeasureTheory MeasureTheory Filter Common.Hodge

variable {p : Nat.Primes} {R : Type*} [Ring R]

structure Heart (E : Events (Phase p) R) : Prop where
  cent (s) (x : R) : Commute (E s) x
  ae {s t} : MeasurableSet s → MeasurableSet t → s =ᵐ[volume] t → E s = E t

namespace Heart
variable {E : Events (Phase p) R} (H : Heart E)
include H

lemma eq_of_loc {x y : R} {s} (hs : MeasurableSet s)
    (h : ∀ᶠ c in cells p, c.s ⊆ s → x * E c.s = y * E c.s) : x * E s = y * E s :=
  cell_glue E H.ae (P := fun z => x*z=y*z) (by simp)
    (fun _ _ e f => by rw [mul_add,mul_add,e,f]) hs h

lemma eq {x y : R} (h : ∀ᶠ c in cells p, x * E c.s = y * E c.s) : x = y := by
  simpa using H.eq_of_loc MeasurableSet.univ (h.mono fun _ h _ => h)

variable {L : Type*}

omit H in
lemma loc_sum (f : SimpleFunc (Phase p) L) (g : L → R) (E : Events (Phase p) R) :
    ∀ᶠ c in cells p,
      (∑ i ∈ f.range, g i * E (f ⁻¹' {i})) * E c.s = g (f c.q) * E c.s := by
  filter_upwards [cell_simple f] with c h
  rw [Finset.sum_mul, Finset.sum_eq_single (f c.q)]
  · rw [mul_assoc,← E.inter (f.measurableSet_fiber _) c.meas,
      Set.inter_eq_self_of_subset_right (show c.s ⊆ f ⁻¹' {f c.q} from fun x => h x)]
  · intro b _ hb
    have e : f ⁻¹' {b} ∩ c.s = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
        hb ((show f x = b from hx.1).symm.trans (h x hx.2))
    rw [mul_assoc,← E.inter (f.measurableSet_fiber _) c.meas,e]
    simp
  · simp

variable {K : Type*} [Ring K] (g : K →+* R)

def paste : SimpleFunc (Phase p) K →+* R where
  toFun f := ∑ i ∈ f.range, g i * E (f ⁻¹' {i})
  map_one' := by
    apply H.eq
    filter_upwards [loc_sum 1 g E] with c h
    simpa using h
  map_zero' := by
    simp
  map_add' x y := by
    apply H.eq
    filter_upwards [loc_sum (x+y) g E, loc_sum x g E, loc_sum y g E] with c z a b
    rw [add_mul,a,b, z]; simp [add_mul]
  map_mul' x y := by
    apply H.eq
    filter_upwards [loc_sum (x*y) g E, loc_sum x g E, loc_sum y g E] with c z a b
    rw [z,mul_assoc,b, ← (H.cent _ (g (y c.q))).eq, ← mul_assoc,a,mul_assoc,
      (H.cent _ (g (y c.q))).eq]
    simp [mul_assoc]

lemma local_paste (f) :
    ∀ᶠ c in cells p, H.paste g f * E c.s = g (f c.q) * E c.s :=
  loc_sum f g E

lemma paste_map (f : SimpleFunc (Phase p) L) (m : L → K) :
    H.paste g (f.map m) = ∑ i ∈ f.range, g (m i) * E (f ⁻¹' {i}) := by
  apply H.eq
  filter_upwards [H.local_paste g (f.map m), loc_sum f (fun i => g (m i)) E] with c h h'
  rw [h,h']; rfl

lemma paste_const (x : K) :
    H.paste g (SimpleFunc.const _ x) = g x :=
  H.eq (H.local_paste _ _)

lemma paste_on {s} (hs : MeasurableSet s) {x y : SimpleFunc (Phase p) K}
    (h : ∀ᵐ q, q ∈ s → x q = y q) :
    H.paste g x * E s = H.paste g y * E s := by
  apply H.eq_of_loc hs
  filter_upwards [H.local_paste g x,H.local_paste g y,cell_ae h] with c a b e sub
  rw [a,b,e _ c.mem (sub c.mem)]

end Heart
end BSD.P3.Refinement

namespace BSD.P3.Refinement

open _root_.CategoryTheory CategoryTheory Limits _root_.MeasureTheory MeasureTheory Filter
open Common.Hodge SharedCat QSlot P2
open scoped ENNReal NNReal Cut
variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable (M : Refinement R z p p) (n : ℕ)
variable {I : Type} [Finite I] [LinearOrder I] (B : AxBlock (Axis z) I)
local notation "Q[" n "," B "]" => R.apply _ (M.palettePlus n (AxBlock.s B))
set_option quotPrecheck false in
local notation "X[" n "," B "]" => ((M.fplus n).mat B)
local notation "T" => Twist I (RefinedPole p) Seam

variable (i : I)

lemma heart : Heart ((M.flame n B).event i) :=
  ⟨M.center n B i, (M.flame n B).event_ae i⟩

lemma charFlick : (p : TowerEnd X[n,B] [expPin p i 1])^n = 0 := by
  simpa using congrArg (shiftTower i) (M.windowStamp n B i).killed

def hot : WInt p n →+* TowerEnd X[n,B] [expPin p i 1] :=
  WInt.lift (M.flick n B i).t (M.charFlick n B i)

def glow : SimpleFunc (Phase p) (WInt p n) →+* TowerEnd X[n,B] [expPin p i 1] :=
  (M.heart n B i).paste (M.hot n B i)

lemma hot_map (x) : M.hot n B i (WInt.map p n x) = (M.flick n B i).t x :=
  WInt.lift_map ..

lemma glow_map (x) :
    M.glow n B i (SimpleFunc.const _ (WInt.map p n x)) = (M.flick n B i).t x :=
  ((M.heart n B i).paste_const _ _).trans (M.hot_map ..)

open TowerEnd

lemma glow_ind {P : TowerEnd X[n,B] [expPin p i 1] → Prop}
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y)) (mul : ∀ x y, P x → P y → P (x*y))
    (t : ∀ x, P ((M.flick n B i).t x)) (event : ∀ s, P ((M.flame n B).event i s)) (f) :
    P (M.glow n B i f) := by
  change P (∑ x ∈ f.range, M.hot n B i x * (M.flame n B).event i (f ⁻¹' {x}))
  apply Finset.sum_induction _ _ add zero
  intro x _
  apply mul _ _ _ (event _)
  obtain ⟨x,rfl⟩ := WInt.map_surjective x
  rw [hot_map]
  exact t _

lemma glow_carry {j : I} {ps}
    (live : ∀ qs, Live X[n,B] ps qs ↔ Live X[n,B] [expPin p j 1] qs)
    (y : TowerEnd X[n,B] ps) (h : ∀ x, Comm ((M.flick n B i).t x) y) (f) :
    Comm (M.glow n B i f) y := by
  refine M.glow_ind n B i (P := fun x => Comm x y) ?_ ?_ ?_ h ?_ f
  · intro qs l k; simp
  · intro x z a b qs l k
    rw [map_add]; exact (a qs l k).add_left (b qs l k)
  · intro x z a b qs l k
    rw [map_mul]; exact (a qs l k).mul_left (b qs l k)
  · intro s
    exact (M.phaseSetting n B).comm_single [i]
      ((M.flame_measured n B).event_interlock i s) _ live y

lemma glow_window (j : I) (f k) : Comm (M.glow n B i f) ((M.windowActs n B j).eval k) := by
  refine M.glow_carry n B i (j := j) (fun _ => live_expPin_iff.symm) _ ?_ f
  intro x qs l r
  by_cases e : i = j
  · subst j
    exact ((M.broadcast n B i rfl).laws.t_comm x k).map (slot qs r)
  exact M.window_comm n B e (.t x) k qs (live_expPin_iff.mp l) r

lemma glow_comm (j : I) (f g) : Comm (M.glow n B i f) (M.glow n B j g) :=
  M.glow_carry n B i (fun _ => Iff.rfl) _ (fun x _ l r =>
    (M.glow_window n B j i g (.t x) _ r (live_expPin_iff.mp l)).symm) f

variable (b : SimpleFunc (Phase p) (TiltInt p))

def pulse := M.glow n B i (b.map (WInt.teich p n))

lemma pulse_formula :
    M.pulse n B i b = ∑ x ∈ b.range,
      (M.flick n B i).t (AInf.teich x) * (M.flame n B).event i (b ⁻¹' {x}) := by
  rw [pulse,glow, Heart.paste_map]
  simp only [← WInt.map_teich, hot_map]

private lemma sumRel {ι R S : Type*} [AddCommMonoid R] [AddCommMonoid S] (P : R → S → Prop)
    (z : P 0 0) (add : ∀ {x y u v}, P x y → P u v → P (x+u) (y+v))
    (s : Finset ι) (f : ι → R) (g : ι → S) (h : ∀ i, P (f i) (g i)) :
    P (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact add (h i) ih

lemma pulse_rel {J : Type} [Finite J] [LinearOrder J] {m} {C : AxBlock (Axis z) J} {j : J}
    {τ} {F} (U : Txn F τ X[n,B] X[m,C]) [F.Additive]
    (h : ∀ d, τ.cut (durationPin i d) = durationPin j d)
    (r : (M.windowActs n B i).Rel (M.windowActs m C j) U.TowerRel) :
    U.TowerRel (M.pulse n B i b) (M.pulse m C j b) := by
  rw [pulse_formula,pulse_formula]
  refine sumRel _ (Txn.TowerRel.zero ..) Txn.TowerRel.add _ _ _ (fun x => ?_)
  exact ((r (.t (AInf.teich x))).restrict
    (fun _ => live_expPin_iff.mp) (fun _ => live_expPin_iff.mp)).mul
    ((M.phaseSetting m C).event_rel U ((M.flame n B).shaded i) ((M.flame m C).shaded j) h _)


lemma pulse_cells :
    ∀ᶠ c in cells p,
      M.pulse n B i b * (M.flame n B).event i c.s =
        (M.flick n B i).t (AInf.teich (b c.q)) * (M.flame n B).event i c.s := by
  rw [pulse_formula]
  exact Heart.loc_sum b (fun x => (M.flick n B i).t (AInf.teich x)) _

lemma Blaze.ashes {n} {S : Type*} [Ring S] {E : Events (Phase p) S}
    {A : WindowActions p S} {κ}
    (H : Blaze n (Duration.valuationCut b).val E A κ)
    (hb : ∀ᵐ q, b q ≠ 0) :
    ∑ x ∈ b.range, A.t (AInf.teich x) * E (b ⁻¹' {x}) = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  apply H.depth
  filter_upwards [Duration.valuationCut_ae b, hb] with q e ne
  rintro (h : b q = x)
  rw [e,mul_div_cancel_right₀ _ (Phase.delta_pos q).ne',
    Duration.coe_exponentOf (by exact_mod_cast ne), h]

lemma pulse_zero (hb : ∀ᵐ q, b q ≠ 0) :
    slot _ (live_duration (Duration.valuationCut b)) (M.pulse n B i b) = 0 := by
  rw [pulse_formula, _root_.map_sum]
  have h := Blaze.ashes b (M.blaze n B i (Duration.valuationCut b) (live_duration _) (killed _ List.mem_cons_self)) hb
  simpa only [map_mul,Events.map_apply] using! h


section
variable {S : Type*} [Ring S] {A : Type*} [Category* A] [Preadditive A] {V W : A}

def Recoil (φ : S →+* End V) (a t : S) (π : V ⟶ W) : Prop :=
  ∀ {N : A} (x : N ⟶ V), x ≫ (φ a).coeHom = 0 → x ≫ (φ t).coeHom ≫ π = 0

lemma Recoil.right {φ : S →+* End V} {a t : S} {π : V ⟶ W} (h : Recoil φ (a*t) t π)
    {e g} (he : t*e = e) (hg : g = a*e) : Recoil φ g e π := by
  have hg : g = a*t*e := by rw [hg,mul_assoc,he]
  intro N x hx
  nth_rw 1 [← he]
  rw [hg,map_mul] at hx
  rw [map_mul]
  change x ≫ ((φ e).coeHom ≫ _) ≫ _ = 0
  rw [Category.assoc, ← Category.assoc]
  apply h
  rwa [Category.assoc]

end

variable (P : Scope ((M.fplus n).mat B) (R.apply _ (M.palettePlus n B.s)))

lemma recoil (hn : n = 1) {u v : ℝ≥0} (hv : v ≤ u) (a : TiltInt p) (s : Set ℝ)
    (h : ∀ t ∈ s, Tilt.v a.val ≤ ↑(((u:ℝ) - v)*Real.exp t)) :
    Recoil (P.read (Duration.window p u))
      ((M.flick n B P.i).t (AInf.teich a) * (M.flick n B P.i).time s)
      ((M.flick n B P.i).time s) (P.cut (Duration.window_mono p hv)) := by
  let Z := M.windowActs n B P.i
  have key (d d' : Cut T) (hd : d = window p P.i u) (hd' : d' = window p P.i v)
      (l : Live X[n,B] [window p P.i 1] [d]) (le : d' ≤ d) :
      Recoil (probe Q[n,B] _ l P.t) (Z.t (AInf.teich a) * Z.time s) (Z.time s)
        (Q[n,B].map ((Γmap (shrink X[n,B] le)).app P.t)) := by
    subst d d'; exact fun {N} => (M.windowStamp n B P.i).rebound hn hv a s h P.t N
  change Recoil _ (shiftTower P.i (Z.t _) * shiftTower P.i (Z.time s)) _ _
  rw [← map_mul]
  exact fun {N} => key _ _ (durationPin_window ..) (durationPin_window ..)
    (live_expPin_iff.mp (live_duration _)) ((durationPin P.i).monotone' (Duration.window_mono p hv))

lemma high_set (v : ℝ) (a : WithTop ℝ) :
    MeasurableSet {t | a ≤ ↑(v * Real.exp t)} := by
  induction a
  · simp [-WithTop.coe_mul]
  · simp only [WithTop.coe_le_coe]; exact measurableSet_le measurable_const
      (measurable_const.mul Real.measurable_exp)

lemma pulse_rebound [Subsingleton I] (hn : n = 1) (hb : ∀ᵐ q, b q ≠ 0)
    (k : Cut (Duration p)) {N} (x : N ⟶ P.view (k + Duration.valuationCut b))
    (hx : x ≫ (P.read (k + Duration.valuationCut b) (M.pulse n B P.i b)).coeHom = 0) :
    x ≫ P.cut (show k ≤ k + Duration.valuationCut b from
      le_add_of_nonneg_right (Duration.valuationCut b).prop) = 0 := by
  have h : k ≤ k + Duration.valuationCut b :=
    le_add_of_nonneg_right (Duration.valuationCut b).prop
  refine (P.clear (M.beacon n B)).rebound (M.flame n B) h (M.pulse n B P.i b) ?_ x hx
  filter_upwards [cell_ae hb, cell_simple b, cell_ae (Duration.valuationCut_ae b),
    cell_ae (Lp.coeFn_add k.val (Duration.valuationCut b).val),
    M.pulse_cells n B P.i b] with c hb val cost add matchCell v u hv scale
  change Recoil _ _ _ _
  refine Recoil.right (M.recoil n B P hn hv (b c.q)
    {t | Tilt.v (b c.q).val ≤ ↑(((u:ℝ)-v)*Real.exp t)} (fun _ h => h))
      ((M.tag_flick n B P.i c.s).time (high_set _ _) ?_)
      (((M.center n B P.i _ _).eq).trans matchCell)
  intro q hq
  have cAdd : (k + Duration.valuationCut b).val q =
    k.val q + (Duration.valuationCut b).val q := add q hq
  have sq := (scale q hq).2
  rw [cAdd,cost q hq,add_sub_cancel_left] at sq
  rw [← val q hq]
  rw [_root_.Set.mem_ofPred,← Duration.coe_exponentOf (by exact_mod_cast hb q hq),WithTop.coe_le_coe,
    ← mul_le_mul_iff_left₀ q.delta_pos]
  refine sq.trans ?_
  rw [Phase.delta,mul_mul_mul_comm,← Real.exp_add]
  simp

end BSD.P3.Refinement

end OAI.NumberTheory.BirchSwinnertonDyer
