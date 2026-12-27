module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Postal.Packets
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Early
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.LevelTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Snip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Units
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.WordFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Phase.FiniteDeck
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WZone.ColorGuard


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Postal
open P2 P3 SharedCat Real TopologicalSpace
variable {p : Nat.Primes} {F : Level}


section

open scoped Classical
open Topology

private lemma local_iff (x : GQ) :
    (∃ a, (ratPlace p).loc a = x) ↔
      x • PlaceOver.origin (.finite p) = PlaceOver.origin (.finite p) := by
  rw [← MulAction.mem_stabilizer_iff,PlaceOver.stabilizer_origin]; rfl

lemma pilot_exists (F : Level) (p : Nat.Primes) : Nonempty (Pilot F p) := by
  let D := (locals F p).range
  have : ∀ i : F.G, ∃ a,
      i * locals F p a = Quotient.out (QuotientGroup.mk (s := D) i) := by
    intro i
    let q := QuotientGroup.mk (s := D) i
    obtain ⟨a,ha⟩ : i⁻¹ * q.out ∈ D := QuotientGroup.eq.mp q.out_eq.symm
    exact ⟨a,eq_inv_mul_iff_mul_eq.mp ha⟩
  choose adjust ha using this

  let h (v : PhasePlace p) := v.transport * (ratPlace p).loc (adjust (F.res v.transport))
  have origin v : h v • PlaceOver.origin (.finite p) = v := by
    unfold h
    rw [mul_smul, (local_iff _).mp ⟨_,rfl⟩, Phase.transport_smul_origin]
  refine ⟨⟨h, ?_, origin, ?_⟩⟩
  · exact PhasePlace.continuous_transport.mul
      ((ratPlace p).loc.continuous.comp
        (continuous_of_discreteTopology.comp (F.continuous_res.comp PhasePlace.continuous_transport)))
  · intro v u r hit hue
    obtain ⟨a,ha'⟩ : ∃ a, (ratPlace p).loc a = (h v)⁻¹ * r * h u := by
      rw [local_iff,mul_smul,origin,mul_smul,hit,inv_smul_eq_iff,origin]
    refine ⟨⟨a,?_⟩, ha'⟩
    change F.res ((ratPlace p).loc a) = 1
    rw [ha', map_mul, map_mul, hue, map_inv,mul_one,inv_mul_eq_one]
    -- Every adjusted color is a chosen coset representative.
    have rep (w : PhasePlace p) :
        Quotient.out (QuotientGroup.mk (s := D) (F.res (h w))) = F.res (h w) := by
      have eq : F.res (h w) = Quotient.out (QuotientGroup.mk (s := D) (F.res w.transport)) := by
        rw [← ha]; exact map_mul _ _ _
      rw [eq]; exact congrArg _ (Quotient.out_eq _)
    rw [← rep v,← rep u]
    refine congrArg _ (QuotientGroup.eq.mpr ⟨a,?_⟩)
    change F.res ((ratPlace p).loc a) = _
    rw [ha',map_mul,map_mul,hue,map_inv,mul_one]

variable (P : Pilot F p)

private def source (v : PhasePlace p) (r : GQ) : GQ :=
  (P.h v)⁻¹ * r * P.h (r⁻¹ • v)

private def image (v : PhasePlace p) (r : GQ) :=
  if F.res r = 1 then source P v r else 1

private lemma exists_val (v : PhasePlace p) (r : GQ) :
    ∃ k : K F p, (ratPlace p).loc k.val = image P v r := by
  unfold image
  split
  · exact P.rel v _ r (smul_inv_smul ..) (by assumption)
  · exact ⟨1,map_one _⟩

def Pilot.relVal (v : PhasePlace p) (r : GQ) : K F p :=
  (exists_val P v r).choose

private lemma rel_spec (v : PhasePlace p) (r : GQ) :
    (ratPlace p).loc (P.relVal v r).val = image P v r :=
  (exists_val ..).choose_spec

lemma continuous_relVal :
    Continuous (fun x : PhasePlace p × GQ => P.relVal x.1 x.2) := by
  apply IsInducing.subtypeVal.continuous_iff.mpr
  apply (ratPlace p).isClosedEmbedding_loc.isEmbedding.isInducing.continuous_iff.mpr
  simp only [Function.comp_def,rel_spec,image]
  apply Continuous.if
  · have c : IsClopen {x : PhasePlace p × GQ | F.res x.2 = 1} :=
      (isClopen_discrete ({1} : Set F.G)).preimage (F.continuous_res.comp continuous_snd)
    rw [c.frontier_eq]
    simp
  · exact (((P.continuous.comp continuous_fst).inv).mul continuous_snd).mul
      (P.continuous.comp (continuous_snd.inv.smul continuous_fst))
  · exact continuous_const

lemma rel_val {v : PhasePlace p} {r : GQ} (hue : F.res r = 1) :
    (ratPlace p).loc (P.relVal v r).val = (P.h v)⁻¹ * r * P.h (r⁻¹ • v) := by
  rw [rel_spec,image, ite_eq_left hue]; rfl

variable (ink : Ink F p)

def weight (v : PhasePlace p) (r : GQ) : ink.T :=
  ink.act (P.relVal v r)

lemma lc_weight :
    IsLocallyConstant (fun x : PhasePlace p × GQ => weight P ink x.1 x.2) :=
  ink.lcd.comp_continuous (continuous_relVal P)

lemma letters {s : Stamp p} {t : ink.T} (h : Hue F 1 s.E.val)
    (w : ∀ z, 0 < s.E.val z → ∀ v ∈ s.V, weight P ink v z.g = t) :
    ink.Letters P s t := by
  intro z hz v hv u e
  refine ⟨_,w z hz v hv,?_⟩
  rw [rel_val P (h z hz), inv_smul_eq_iff.mpr e.symm]

lemma weight_inv {v : PhasePlace p} {r : GQ} (hue : F.res r = 1) :
    weight P ink (r⁻¹ • v) r⁻¹ = (weight P ink v r)⁻¹ := by
  rw [weight,weight,← map_inv]
  apply congrArg _
  apply Subtype.ext
  apply (ratPlace p).loc_injective
  rw [rel_val P (by rw [map_inv,hue,inv_one]), Subgroup.coe_inv,map_inv,rel_val P hue,
    inv_inv,smul_inv_smul]
  group

private lemma ink_same (k d : K F p)
    (e : localDegreeMap ℚ_[p] k.val = localDegreeMap ℚ_[p] d.val) :
    ink.act k = ink.act d := by
  rw [← div_eq_one,← map_div]
  apply ink.inertia
  rw [← localDegreeMap_eq_one_iff, Subgroup.coe_div,map_div,div_eq_one,e]

/-- For colors touching at v, increasing time by d log p changes code
by the local Frobenius action of degree d. -/
lemma weight_jump (w : WeilGroup p) (hw : WeilGroup.gal w ∈ K F p)
    (z y : TimeAxis) (hz : F.res z.g = 1) (hy : F.res y.g = 1)
    (t : |y.t - z.t - w.deg * Phase.period p| < Phase.period p)
    (q : Phase p) (e : z⁻¹ • q = y⁻¹ • q) :
    weight P ink q.place y.g = ink.act ⟨_,hw⟩ * weight P ink q.place z.g := by
  have hp : z.g⁻¹ • q.place = y.g⁻¹ • q.place := by
    simpa only [Phase.place_smul,TimeType.inv_g] using congrArg Phase.place e
  obtain ⟨x,rfl⟩ := Phase.of_surjective q
  let v := (Phase.of p x).place
  obtain ⟨u, hu⟩ := (Phase.of_eq (p := p) (x := y⁻¹ * x) (y := z⁻¹ * x)).mp e.symm
  have ratio : y / z = x * WeilGroup.deck u / x := by
    rw [div_eq_mul_inv,eq_div_iff_mul_eq',mul_assoc,hu]; group

  have ud : u.deg = w.deg := by
    have time : y.t - z.t = u.deg * Phase.period p := by
      simpa using congrArg TimeType.t ratio
    rw [time, ← sub_mul, abs_mul, abs_of_pos (Phase.period_pos _),
      mul_lt_iff_lt_one_left (Phase.period_pos _)] at t
    have : |u.deg - w.deg| < 1 := by exact_mod_cast t
    exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp this)
  rw [weight,weight,← div_eq_iff_eq_mul,← map_div]
  apply ink_same
  obtain ⟨a,ha⟩ : ∃ a, (ratPlace p).loc a = (P.h v)⁻¹ * x.g := by
    rw [local_iff,mul_smul,inv_smul_eq_iff,P.origin,← Phase.place_of]
  have diff :
      (P.relVal v y.g / P.relVal v z.g).val = a * WeilGroup.gal u / a := by
    apply (ratPlace p).loc_injective
    rw [Subgroup.coe_div,map_div,rel_val P hy,rel_val P hz,← hp,map_div,map_mul,ha]
    have r : y.g / z.g = x.g * (ratPlace p).loc (WeilGroup.gal u) / x.g := by
      exact congrArg TimeType.g ratio
    simp only [v,div_eq_mul_inv]
    rw [div_eq_iff_eq_mul.mp r,div_eq_mul_inv]
    group
  change localDegreeMap ℚ_[p] (P.relVal v y.g / P.relVal v z.g).val =
    localDegreeMap ℚ_[p] (WeilGroup.gal w)
  rw [diff,map_div,map_mul, WeilGroup.degree_gal, WeilGroup.degree_gal,ud]
  exact mul_div_cancel_left ..

end

/-!
## Cutting into cells

Any locally constant class on colors & places depends on a finite basin
and the color. Within such a basin we can split a seam into pieces of
constant class. If collisions are compatible with the class, the pieces
are cold. (Compare the cyclotomic special case in `Ratio`.)
-/

section

variable {V : Clopens (PhasePlace p)} {T : Type}

/-- No contacts at places in V. -/
@[expose] def Cold (V : Clopens (PhasePlace p)) (A B : Cut Seam) : Prop :=
  ∀ z y : TimeAxis, 0 < A.val z → 0 < B.val y → ∀ q : Phase p, q.place ∈ V →
    z⁻¹ • q ≠ y⁻¹ • q

open scoped Cut Classical
open Set

private lemma finite_view {f : GQ → T} (h : IsLocallyConstant f) :
    ∃ F : Level, ∀ g g', F.res g = F.res g' → f g = f g' := by
  let : TopologicalSpace T := ⊥
  let : DiscreteTopology T := ⟨rfl⟩
  exact Level.exists_res_eq_imp h.continuous

lemma finite_read {f : PhasePlace p × GQ → T} (h : IsLocallyConstant f) :
    ∃ L : Level, ∀ j : L.G, ∀ v ∈ basin p j, ∀ u ∈ basin p j,
      ∀ r, f (v,r) = f (u,r) := by
  have hc : IsLocallyConstant (fun v r => f (v,r)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro v

    have op : IsOpen {x : PhasePlace p × GQ | f x = f (v,x.2)} :=
      h.prodMk (h.comp_continuous (continuous_const.prodMk continuous_snd)) {x | x.1=x.2}
    obtain ⟨a,b,ha,-,hv,hb,hab⟩ :=
      generalized_tube_lemma (s := {v}) isCompact_singleton isCompact_univ op (by
        rintro ⟨_,r⟩ ⟨rfl,-⟩; rfl)
    filter_upwards [ha.mem_nhds (hv rfl)] with u hu
    exact funext fun r => hab ⟨hu,hb (mem_univ r)⟩
  have co : Continuous (fun g : GQ => g • (PlaceOver.origin (.finite p))) :=
    continuous_id.smul continuous_const
  obtain ⟨L,hL⟩ := finite_view (hc.comp_continuous co)
  refine ⟨L, fun j v hv u hu r => ?_⟩
  change L.res v.transport = j at hv
  change L.res u.transport = j at hu
  simpa only [Function.comp_apply,Phase.transport_smul_origin]
    using congrFun (hL _ _ (hv.trans hu.symm)) r

private lemma piece (E : Cut Seam) {f : GQ → T} (h : IsLocallyConstant f) (t : T) :
    ∃ A : Cut Seam, ∀ z : TimeAxis, A.val z = if f z.g = t then E.val z else 0 := by
  obtain ⟨L,hL⟩ := finite_view h
  let s : Finset L.G := {i | ∃ g, L.res g = i ∧ f g = t}
  refine ⟨⟨∑ i ∈ s, E.val.color L i, Finset.sum_nonneg fun _ _ =>
    Seam.color_nonneg E.2 _ _⟩,fun z => ?_⟩

  have hs : L.res z.g ∈ s ↔ f z.g = t := by
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun ⟨g,r,e⟩ => (hL z.g g r.symm).trans e,fun e => ⟨_,rfl,e⟩⟩
  let eval : Seam →+ ℝ := ⟨⟨fun A => A z,rfl⟩,fun _ _ => rfl⟩
  change eval (∑ i ∈ s, E.val.color L i) = _
  rw [map_sum]
  change ∑ i ∈ s, E.val.color L i z = _
  simp [hs]

lemma dye (E : Cut Seam) {f : GQ → T} (h : IsLocallyConstant f) (t : T) :
    ∃ A B : Cut Seam, E = A+B ∧
      (∀ z, 0 < A.val z → f z.g = t) ∧ (∀ z, 0 < B.val z → f z.g ≠ t) := by
  obtain ⟨A,hA⟩ := piece E h t
  have le : A ≤ E := by
    intro z
    rw [hA]
    split
    · exact le_rfl
    · exact E.2 _
  refine ⟨A,Cut.diff le,(Cut.add_diff le).symm,fun z => ?_,fun z => ?_⟩
  · rw [hA]
    split
    · exact fun _ => by assumption
    · exact fun h => (lt_irrefl _ h).elim
  · intro h eq
    change 0 < E.val z - A.val z at h
    rw [hA,ite_eq_left eq,sub_self] at h
    exact lt_irrefl _ h

/-- Induct by binary splittings within the sector V. -/
lemma sort (E : Cut Seam) {f : GQ → T} (h : IsLocallyConstant f)
    (contact : ∀ z y, 0 < E.val z → 0 < E.val y → ∀ q : Phase p, q.place ∈ V →
      z⁻¹ • q = y⁻¹ • q → f z.g = f y.g)
    (P : Cut Seam → Prop)
    (cell : ∀ e ≤ E, ∀ t, (∀ z, 0 < e.val z → f z.g = t) → P e)
    (pair : ∀ a b, a+b ≤ E → Cold V a b → P a → P b → P (a+b)) :
    P E := by
  suffices ∀ s : Finset T, ∀ e ≤ E, (∀ z, 0 < e.val z → f z.g ∈ s) → P e from
    this h.range_finite.toFinset E le_rfl fun _ _ => by simp
  intro s
  induction s using Finset.induction with
  | empty =>
    intro e l c
    exact cell e l (f 1) fun z hz => (Finset.notMem_empty _ (c z hz)).elim
  | insert t s _ ih =>
    intro e l c
    obtain ⟨a,b,rfl,ha,hb⟩ := dye e h t
    have la : a ≤ a+b := le_self_add
    have lb : b ≤ a+b := le_add_self
    refine pair a b l ?_ (cell a (la.trans l) t ha) (ih b (lb.trans l) ?_)
    · intro z y hz hy q hq w
      have eq := contact z y (hz.trans_le ((la.trans l) z)) (hy.trans_le ((lb.trans l) y)) q hq w
      exact hb y hy (eq.symm.trans (ha z hz))
    · intro y hy
      exact (Finset.mem_insert.mp (c y (hy.trans_le (lb y)))).resolve_left (hb y hy)

end

/-!
## Slot regularity from frozen contacts

Many of the techniques are the same as `Ratio.Proof`; here
localized to a sector.
-/

section

open _root_.CategoryTheory CategoryTheory Limits LegTwist QSlot
open scoped Cut
variable {V : Clopens (PhasePlace p)} {a : Cut ℝ}
variable {A B : Cut Seam}

lemma rev_pos {z : TimeAxis} :
    0 < (revCut A).val z ↔ 0 < A.val z⁻¹ := by
  change 0 < A.val.toProfile.transpose z ↔ _
  rw [Profile.transpose_apply,mul_pos_iff_of_pos_left (inv_pos.mpr z.R_pos)]

private lemma Cold.rev (h : Cold V A B)
    (z y : TimeAxis) (hz : 0 < (revCut A).val z) (hy : 0 < (revCut B).val y)
    (q : Phase p) (hq : q.place ∈ V) : z • q ≠ y • q := by
  simpa using h _ _ (rev_pos.mp hz) (rev_pos.mp hy) q hq

lemma mask_on {x : Label} (hx : (mask a V).val x ≠ 0) :
    ∃ v ∈ V, x = PlaceOver.lab v := by
  induction x using PlaceOver.lab_cases (.finite p) with
  | onLab v =>
    refine ⟨v,?_,rfl⟩
    by_contra h
    apply hx
    simp [Pole.sector_lab,h]
  | off x h =>
    exact (hx (by simp [Pole.sector_off _ _ h])).elim

private lemma Cold.guard (h : Cold V A B) (a : Cut ℝ) (q : Phase p) (hq : q.place ∈ V)
    (ha : A.val.Compact) (hb : B.val.Compact) :
    apart (revCut B).val (revCut A).val ∧ ∃ u : Cut Pole,
      costEdges (revCut B).val (revCut A).val u.val ∧ apart (mask a V).val u.val := by
  have d : apart (revCut B).val (revCut A).val := by
    intro z
    by_contra! hn
    exact h.rev z z (lt_of_le_of_ne' ((revCut A).2 z) hn.2)
      (lt_of_le_of_ne' ((revCut B).2 z) hn.1) q hq rfl
  obtain ⟨F,lb,la⟩ := ((revCut B).val.eventually_atLevel.and
    (revCut A).val.eventually_atLevel).exists
  refine ⟨d,⟨_,leastGuard_nonneg F _ _⟩,(Seam.costEdges_pole ..).mpr
    ((finiteCosts_apart (revCut B).2 (revCut A).2 d hb.transpose ha.transpose).guards
      ((Rx.atLevel_ofSeam ..).mpr lb) ((Rx.atLevel_ofSeam ..).mpr la)),?_⟩

  intro x
  refine or_iff_not_imp_left.mpr fun hx => ?_
  obtain ⟨w,hw,rfl⟩ := mask_on hx
  obtain ⟨r,rfl⟩ := Phase.place_surjective w
  change (leastGuard F _ _) (.inl r.place.1) = 0
  rw [← (leastGuard_level ..).down_res]
  cases hv : r.place.1.res F with
  | infinite v =>
    have := (r.place.1.below F).trans r.place.2
    rw [hv] at this; cases this
  | finite v =>
    apply leastGuard_zero
    apply cost_fin_zero
    intro y z hy hz e
    obtain ⟨y,rfl⟩ := F.surjective_resTime y
    obtain ⟨z,rfl,g⟩ := ((Phase.covers hv).lift_iff _ _).mp e
    rw [lb.down_resTime] at hy
    rw [la.down_resTime] at hz
    exact h.rev z y hz hy r hw g

variable {R : Realization} [R.World] {ℓ : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] {S : Sense R ℓ I} {i j : I}

/-- On slots imposing A and the mask, B remains regular.
In fact a unit there. -/
lemma Cold.reg (h : Cold V A B) (ha : A.val.Compact) (hb : B.val.Compact)
    (ne : i ≠ j) {ps}
    (ea : S.Killed ps (edgeCut i j A))
    (em : S.Killed ps (STw.ordPin ℓ i (mask a V))) (x : Wrd I) :
    Reg (S.slot x ps) (edgeCut i j B) := by
  by_cases z : mask a V = 0
  · rw [z,_root_.map_zero] at em
    have hz := S.isZero_slot x em
    intro t
    exact (((evaluation _ _).obj _).map_isZero hz).mono _

  obtain ⟨v,hv⟩ : ∃ v, v ∈ V := by
    by_contra! bad
    refine z (Subtype.ext (Pole.ext fun y => ?_))
    by_contra m
    obtain ⟨v,hv,-⟩ := mask_on m
    exact bad v hv
  obtain ⟨q,rfl⟩ := Phase.place_surjective v
  obtain ⟨ap,u,g,d⟩ := h.guard a q hv ha hb
  have r := S.regular_edge_pair x ne.symm hb.transpose ha.transpose ap
  have k := S.killed_edge_pair ne.symm hb.transpose ha.transpose ap g
  rw [edgeCut_rev,edgeCut_rev] at r k
  have hu : UnitCut (S.slot x ps) (STw.ordPin ℓ i u) :=
    UnitCut.iff_inc.mpr (S.iso_inc_of_acyclic x (S.acyclic_ordPin_pair x i d) em)
  have hr : S.Restr [edgeCut i j A] ps := by simpa
  exact (hu.of_slides ((Sat.Slides.of_killed r.head (k x)).descend (hr x))).reg

omit [Finite I] [LinearOrder I] in
lemma edge_add (a b : Cut Seam) :
    (edgeCut i j (a+b) : Cut (STw ℓ I)) = edgeCut i j a + edgeCut i j b :=
  Subtype.ext (map_add (pair i j) a.val b.val)

private lemma edge_weaker {ps} (c d : Cut (STw ℓ I)) (le : d ≤ c) :
    S.Restr (c::ps) (d::ps) := by
  apply S.restr_of_le
  intro b mem
  rcases List.mem_cons.mp mem with rfl|m
  · exact ⟨d,List.mem_cons_self,le⟩
  · exact ⟨b,.tail _ m,le_rfl⟩

section

open Page

variable {t : STw ℓ I} {x : Wrd I} {u : Page S} {X : Obj S.P} {f : X ⟶ u.sec t x}

private lemma fades_perm {v w : Page S} (e : List.Perm v.ps w.ps)
    (h : Fades f v) : Fades f w := by
  have p : w.Edge v := S.restr e.symm.subset
  have q : v.Edge w := S.restr e.subset
  intro a
  have := congrArg (· ≫ (q.turn t).hom x) (h (a.trans p))
  rw [Category.assoc,Turn.hom_trans,zero_comp] at this
  exact this

private lemma fades_seam_pair {cs} {d g c : Cut (STw ℓ I)} (eq : d+g=c)
    (reg : Reg (S.slot x (d::cs)) g)
    (l : Fades f ⟨d :: cs⟩) (r : Fades f ⟨g :: cs⟩) : Fades f ⟨c :: cs⟩ := by
  subst c
  intro e
  let v : Page S := ⟨(d+g) :: cs⟩
  have go {w} (p : v.Edge w) (h : Fades f w) :
      (f ≫ (e.turn t).hom x) ≫ (p.turn t).hom x = 0 ≫ (p.turn t).hom x := by
    rw [Category.assoc,Turn.hom_trans,zero_comp]
    exact h (e.trans p)
  have p : v.Edge ⟨d :: cs⟩ := edge_weaker _ _ le_self_add
  have q : v.Edge ⟨g :: cs⟩ := edge_weaker _ _ le_add_self
  have L := go p l
  have R' := go q r
  rw [Edge.hom_eval p] at L
  rw [Edge.hom_eval q] at R'

  exact ext_pair ((evaluation _ _).obj t ⋙ sections _ _) rfl reg (p x) (q x) L R'

lemma Cold.detect (h : Cold V A B) (ha : A.val.Compact) (hb : B.val.Compact) (ne : i ≠ j)
    (l : Fades f ((Stamp.mk A V).page S i j a))
    (r : Fades f ((Stamp.mk B V).page S i j a)) :
    Fades f ((Stamp.mk (A+B) V).page S i j a) := by
  refine fades_perm (v := ⟨[edgeCut i j (A+B), STw.ordPin ℓ i (mask a V)]⟩) (.swap ..) ?_
  exact fades_seam_pair (edge_add A B).symm
    (h.reg ha hb ne (S.killed List.mem_cons_self) (S.killed (.tail _ (.head _))) x)
    (fades_perm (.swap ..) l) (fades_perm (.swap ..) r)

end

end

/-!
## Detection from sorted packets
-/

section

variable {E : Cut Seam}

open scoped Cut

lemma narrow_sub (h : Narrow F E) {D : Cut Seam} (le : D ≤ E) :
    Narrow F D where
  compact := (h.span.restrict le).compact D.2
  span := h.span.restrict le
  hue z hz := h.hue z (hz.trans_le (le z))

/-- Closure under contacts. -/
def Cohesive (E : Cut Seam) {T : Type} (g : PhasePlace p × GQ → T) : Prop :=
  ∀ z y, 0 < E.val z → 0 < E.val y → ∀ q : Phase p, z⁻¹ • q = y⁻¹ • q →
    g (q.place,z.g) = g (q.place,y.g)

lemma period_low (p : Nat.Primes) : log 2 ≤ Phase.period p :=
  log_le_log (by norm_num) (by exact_mod_cast p.2.two_le)

lemma cohesive_weight (P : Pilot F p) (ink : Ink F p) (h : Narrow F E) :
    Cohesive E (fun x => weight P ink x.1 x.2) := by
  intro z y hz hy q e
  have hw : WeilGroup.gal 1 ∈ K F p := by simp
  have s : |y.t - z.t| < Phase.period p :=
    lt_of_lt_of_le (abs_sub_lt_iff.mpr ⟨h.span _ _ hy hz,h.span _ _ hz hy⟩) (period_low p)
  have := weight_jump P ink 1 hw z y (h.hue z hz) (h.hue y hy) (by simpa) q e
  rw [show (⟨_,hw⟩ : K F p) = 1 from Subtype.ext (map_one _),map_one,one_mul] at this
  exact this.symm

variable {T : Type}

/-- Choose sectors and a recipe reading g from arrival-sector and edge color. -/
lemma recipes {g : PhasePlace p × GQ → T} (lc : IsLocallyConstant g) :
    ∃ L : Level, ∀ c : L.G, ∃ k : GQ → T, IsLocallyConstant k ∧
      ∀ v ∈ basin p c, ∀ r, g (v,r) = k r := by
  obtain ⟨L,hL⟩ := finite_read lc
  refine ⟨L,fun c => ?_⟩
  obtain ⟨u,hu⟩ : ∃ u, ∀ v ∈ basin p c, u ∈ basin p c := by
    by_cases h : ∃ v, v ∈ basin p c
    · obtain ⟨u,hu⟩ := h
      exact ⟨u,fun _ _ => hu⟩
    · exact ⟨PlaceOver.origin _,fun v hv => (h ⟨v,hv⟩).elim⟩
  exact ⟨_,lc.comp_continuous ((continuous_const (y := u)).prodMk continuous_id),
    fun v hv => hL c v hv u (hu v hv)⟩

variable {R : Realization} [R.World] {ℓ : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] {S : Sense R ℓ I} {i j : I}
variable {a : Cut ℝ}

lemma sorted (h : Narrow F E) (ne : i ≠ j)
    {g : PhasePlace p × GQ → T} (lc : IsLocallyConstant g) (co : Cohesive E g)
    {test : Stamp p → Prop}
    (packet : ∀ s, s.E ≤ E → ∀ t,
      (∀ z, 0 < s.E.val z → ∀ v ∈ s.V, g (v,z.g) = t) → test s) :
    Detect S i j E a test := by
  intro u X t x f htest
  obtain ⟨L,recipe⟩ := recipes lc

  let fade (V : Clopens (PhasePlace p)) e := Page.Fades f ((Stamp.mk e V).page S i j a)
  refine basins (F := L) (fun V => fade V E) ?_ ?_
  · intro c
    obtain ⟨k,lk,rk⟩ := recipe c
    refine sort (V := basin p c) E lk ?_ (fade _) ?_ ?_
    · intro z y hz hy q hq e
      rw [← rk _ hq, ← rk _ hq]
      exact co z y hz hy q e
    · intro e le d gk
      let s := Stamp.mk e (basin p c)
      exact htest s le (packet s le d (fun z hz v hv => (rk v hv _).trans (gk z hz)))
    · intro A B le cold
      exact cold.detect (narrow_sub h (le_self_add.trans le)).compact
        (narrow_sub h (le_add_self.trans le)).compact ne
  · intro U V d
    obtain ⟨eq,ap⟩ := mask_pair a U V d
    exact Page.fades_pair _ _ eq ap f

theorem hop (P : Pilot F p) (ink : Ink F p) (h : Narrow F E) (ne : i ≠ j) :
    Detect S i j E a fun s => ∃ t, ink.Letters P s t :=
  sorted h ne (lc_weight P ink) (cohesive_weight P ink h)
    fun _ le t w => ⟨t,letters P ink (narrow_sub h le).hue w⟩

end

/-!
## Two edges

For the crossing calculation fix two edges in x ← y orientation.
The blue plateau covers a Frobenius shift of the red edge with high
enough thickness for Frobenius incidence.
-/

section

open LegTwist

variable {E B : Cut Seam} {a b : Cut ℝ} {w : WeilGroup p}

lemma narrow_rev (h : Narrow F B) : Narrow F (revCut B) where
  compact := h.compact.transpose
  span := h.span.transpose
  hue z hz := by
    simpa using h.hue z⁻¹ (rev_pos.mp hz)

structure Express (F : Level) (E B : Cut Seam) (w : WeilGroup p) (a b : Cut ℝ) : Prop where
  red : Narrow F E
  blue : Narrow F B
  near : ∀ z y, 0 < E.val z → 0 < B.val y →
    |y.t - z.t - w.deg * Phase.period p| < Phase.period p
  bridge : Bridges p E a b
  thick : Incidence.Bounds p ⊤ E B a

lemma express_exists (h : Narrow F E)
    (rose : ∀ z, 0 < E.val z → z.t ∈ Set.Icc 0 (log 2 / 2))
    (hw : WeilGroup.gal w ∈ K F p) (bridge : Bridges p E a b) :
    ∃ B, Express F E B w a b ∧
      Beam (revCut B).val (- (w.deg * Phase.period p) - 3 * log 2 / 4) := by
  have light : Beacon (F := F) ⊤ w 1 := by
    intro x _
    refine ⟨x.transport,Phase.transport_smul_origin x,?_⟩
    change locals F p _ = 1 at hw
    rw [hw,mul_one,mul_inv_cancel]
  obtain ⟨D,beam,hue,m⟩ := light.mate h.hue rose a.2
  refine ⟨⟨D,beam.nonneg⟩, ⟨h, ⟨beam.span.compact beam.nonneg,hue,beam.span⟩, ?_, bridge, m⟩, ?_⟩
  · intro z y hz hy
    obtain ⟨lz,rz⟩ := rose z hz
    obtain ⟨ly,ry⟩ := beam.range y hy
    rw [abs_lt]
    constructor <;> linarith [period_low p, Phase.period_pos p]
  · refine ⟨(revCut _).2,fun z hz => ?_⟩
    obtain ⟨l,r⟩ := beam.range z⁻¹ (rev_pos.mp hz)
    rw [TimeType.inv_t] at l r
    constructor <;> linarith

lemma masked (a : Cut ℝ) (V : Clopens (PhasePlace p)) :
    mask a V ≤ WKey.duration (.finite p) a :=
  smul_le_smul_of_nonneg_left (Pole.sector_le _ _) a.2

private lemma plain (a : Cut ℝ) (V : Clopens (PhasePlace p)) : (mask a V).val.IsPin :=
  WZone.Over.isPin ⟨_,masked a V⟩

/-- y-sector compatible with a red subpacket. -/
def Returns (s : Stamp p) (Y : Clopens (PhasePlace p)) : Prop :=
  ∀ z, 0 < s.E.val z → ∀ v ∈ s.V, z.g⁻¹ • v ∈ Y

variable {s : Stamp p} {Y : Clopens (PhasePlace p)}

lemma Returns.guard (r : Returns s Y) (g : Bridges p E a b) (le : s.E ≤ E) :
    costPin s.E.val (mask a s.V).val (mask b Y).val := by
  let u := WKey.duration (.finite p) b
  have broad : costPin s.E.val (mask a s.V).val u.val :=
    (Seam.costPin_pole ..).mpr ⟨(mask _ _).2, plain _ _,
      g.weaken ⟨le,le_rfl,le_rfl⟩ ⟨le_rfl,masked _ _,le_rfl⟩⟩
  apply WZone.trimCostPin broad (plain _ _)
  intro z w hz hw
  obtain ⟨v,hv,e⟩ := mask_on hw.ne'
  have eq : w = (z.g⁻¹ • v).1 := by
    rw [PlaceOver.val_smul, eq_inv_smul_iff]
    exact Sum.inl.inj e

  dsimp only [u]
  rw [eq,WKey.duration_on]
  change _ ≤ (b.val • Pole.sector (.finite p) Y) (PlaceOver.lab (z.g⁻¹ • v))
  simp [Pole.sector_lab,r z hz v hv]

variable {R : Realization} [R.World] {ℓ : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] {S : Sense R ℓ I} {i j : I}

lemma Returns.killed (r : Returns s Y) (g : Bridges p E a b) (le : s.E ≤ E) (ne : i ≠ j) :
    S.Killed (s.page S i j a).ps (STw.ordPin ℓ j (mask b Y)) := by
  suffices S.Killed [edgeCut i j s.E, STw.ordPin ℓ i (mask a s.V)]
      (STw.ordPin ℓ j (mask b Y)) from
    this.res (S.restr (List.Perm.swap ..).subset)
  rw [Sense.ordPin_base,Sense.ordPin_base]
  refine S.killed_rule (.costPin ne ?_)
  exact ⟨_,_,rfl,rfl,(Seam.costPin_pole ..).mp (r.guard g le)⟩

lemma Express.killed (e : Express F E B w a b) (le : s.E ≤ E) (ne : i ≠ j) :
    S.Killed (s.page S i j a).ps (edgeCut i j B) := by
  have k := S.killed_bounds ne p E B e.red.compact e.blue.compact a e.thick
  apply k.res
  rw [S.restr_cons,S.restr_cons]
  exact ⟨(S.killed (.tail _ (.head _))).mono (OrderHomClass.mono (pair i j) le),
    (S.killed (.head _)).mono (OrderHomClass.mono (STw.ordPin ℓ i) (masked a s.V)),S.restr_nil _⟩

open _root_.CategoryTheory CategoryTheory Limits QSlot
open scoped Cut

private lemma cancel_reg {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* C] [Abelian C] {G : T ⥤ C} {p q : Cut T}
    (h : Killed G (p+q)) (r : Reg G q) : Killed G p := by
  intro x
  let i : x ⟶ x + (q : T) := homOfLE (le_add_of_nonneg_right q.2)
  have : Mono (G.map i) := r.mono_map _ le_rfl
  rw [← cancel_mono (G.map i),zero_comp]
  dsimp [inc]
  rw [← Functor.map_comp]
  apply h.eq_zero
  change x - p + ((p : T) + q) ≤ x + q
  rw [← add_assoc,sub_add_cancel]

lemma Express.clip (e : Express F E B w a b) (le : s.E ≤ E) (ret : Returns s Y)
    {C D : Cut Seam} (eq : B = C+D) (cold : Cold s.V s.E D)
    (ne : i ≠ j) :
    ((Stamp.mk (revCut C) Y).page S j i b).Edge (s.page S i j a) := by
  have d : D ≤ B := le_add_self.trans eq.ge
  rw [Page.Edge, Stamp.page, Page.head, edgeCut_rev]
  rw [S.restr_cons,S.restr_cons]
  refine ⟨ret.killed e.bridge le ne,fun x => ?_,S.restr_nil _⟩
  have k := e.killed (S := S) le ne x
  rw [eq,edge_add] at k
  exact cancel_reg k (cold.reg (narrow_sub e.red le).compact (narrow_sub e.blue d).compact ne
    (S.killed (.tail _ (.head _))) (S.killed (.head _)) x)

section

variable (P : Pilot F p) (ink : Ink F p) (L : Level)

/-- Red reader reporting both the weight and intended blue arrival-basin. -/
private def read (x : PhasePlace p × GQ) : ink.T × L.G :=
  (weight P ink x.1 x.2, L.res (x.2⁻¹ • x.1).transport)

private lemma lc_read : IsLocallyConstant (read P ink L) :=
  (lc_weight P ink).prodMk ((IsLocallyConstant.iff_continuous _).mpr
    (L.continuous_res.comp (PhasePlace.continuous_transport.comp
      (continuous_snd.inv.smul continuous_fst))))

private lemma cohesive_read (h : Narrow F E) : Cohesive E (read P ink L) := by
  intro z y hz hy q hq
  have hp : z.g⁻¹ • q.place = y.g⁻¹ • q.place := by
    simpa only [Phase.place_smul,TimeType.inv_g] using congrArg Phase.place hq
  exact Prod.ext (cohesive_weight P ink h z y hz hy q hq)
    (congrArg (fun v : PhasePlace p => L.res v.transport) hp)

end

lemma Express.cross (e : Express F E B w a b) (hw : WeilGroup.gal w ∈ K F p) :
    Cross ⟨_,hw⟩ E (revCut B) a b := by
  intro P ink R _ ℓ I _ _ S i j ne
  obtain ⟨L,recipe⟩ := recipes (lc_weight P ink)
  refine sorted e.red ne (lc_read P ink L) (cohesive_read P ink L e.red) ?_
  rintro s le ⟨t,c⟩ red
  have ret : Returns s (basin p c) :=
    fun z hz v hv => congrArg Prod.snd (red z hz v hv)
  have weight_red : ∀ z, 0 < s.E.val z → ∀ v ∈ s.V, weight P ink v z.g = t :=
    fun z hz v hv => congrArg Prod.fst (red z hz v hv)
  obtain ⟨k,lc,blue⟩ := recipe c
  let t' := (ink.act ⟨_,hw⟩ * t)⁻¹
  obtain ⟨C,D,eq,hC,hD⟩ := dye B (lc.comp_continuous continuous_inv) t'
  have leC : C ≤ B := le_self_add.trans eq.ge
  have leD : D ≤ B := le_add_self.trans eq.ge
  refine ⟨t,letters P ink (narrow_sub e.red le).hue weight_red,⟨revCut C,basin p c⟩,
    WZone.revCut_mono leC,?_,e.clip le ret eq ?_ ne⟩
  · refine letters P ink (narrow_rev (narrow_sub e.blue leC)).hue ?_
    intro z hz v hv
    rw [blue v hv]
    simpa [t'] using hC z⁻¹ (rev_pos.mp hz)

  · -- Wrong color precludes a contact.
    intro z y hz hy q hq hit
    have r := hz.trans_le (le z)
    have b := hy.trans_le (leD y)
    have move := weight_jump P ink w hw z y (e.red.hue z r) (e.blue.hue y b)
      (e.near z y r b) q hit
    have mem : y.g⁻¹ • q.place ∈ basin p c := by
      have hp : z.g⁻¹ • q.place = y.g⁻¹ • q.place := by
        simpa only [Phase.place_smul,TimeType.inv_g] using congrArg Phase.place hit
      exact hp ▸ ret z hz _ hq
    apply hD y hy
    change k y.g⁻¹ = _
    rw [← blue _ mem, weight_inv P ink (e.blue.hue y b), move, weight_red z hz _ hq]

theorem packet_results : Results where
  pilot := pilot_exists
  hop := by
    intro _ _ P ink _ hE _ _ _ _ _ _ _ _ _ _ ne
    exact hop P ink hE ne
  cross hE rose _ hw _ _ bridge := by
    obtain ⟨B,e,beam⟩ := express_exists hE rose hw bridge
    exact ⟨_,narrow_rev e.blue,beam,e.cross hw⟩

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Postal
