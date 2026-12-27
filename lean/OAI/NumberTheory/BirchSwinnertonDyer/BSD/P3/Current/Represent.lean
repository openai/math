module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.Thread
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Access
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile.DensityStrict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TowerSetting

/-!
# Representing profile-ring elements by tower operators

For a given pass, use contact-window relation ideals. They are
open locally, by the strict falls law and absence of positive-value
ties with a fixed profile. Use countable event pasting to get a
representative operating on the entire tower.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge _root_.MeasureTheory MeasureTheory Filter
open scoped SharedCat.Cut

attribute [local irreducible] QSlot

variable {p : Nat.Primes} {n : ℕ}
variable {I : Type} [Finite I] [LinearOrder I] {x y : I}
variable {M D : Type*} [Category* M] [Preadditive M] [Category* D] [Abelian D] [LengthInf D]
  {Q : Obj M ⥤ D} [Q.Additive] {c : ℝ}
variable {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)}

local notation "T" => Twist I (RefinedPole p) Seam

namespace Layer

variable (L : Layer n Q c X x y)

open Cyc Edge
open scoped ERankMetric

variable {s t : Set (Pair p)} {h k : EdgeProfile p}

abbrev lim (h : EdgeProfile p) : (basis h).Limit h.R := (presents p).lim h

abbrev bound (e : Pass h s) (u : Set (Pair p)) :=
  L.contact e.compact (conv p e.a) (s ∩ u)

private lemma local_open (f : L.FallsLaw) (e : Pass h s) :
    ∀ᶠ i in L.proj.localFilter, Open h (L.bound e i.s) := by
  let R := {q : ℚ // (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1}
  let V (q : R) := (h.scale q.val).overSet e.seam ∪ sᶜ
  have m (q) : MeasurableSet (V q) :=
    (EdgeProfile.measurableSet_overSet ..).union e.m.compl
  apply L.proj.eventually_local m
  · apply L.ae_volume
    filter_upwards [e.covers.ae_scale] with z hz
    rw [Set.mem_iUnion]
    by_cases hs : z ∈ s
    · obtain ⟨t,h0,h1,d⟩ := hz hs
      obtain ⟨q,l,r⟩ := exists_rat_btwn h1
      exact ⟨⟨q,h0.trans_lt l,r⟩,Or.inl fun w =>
        (d w).trans (EdgeProfile.scale_mono le_rfl l.le w)⟩
    · obtain ⟨q,l,r⟩ := exists_rat_btwn (zero_lt_one' ℝ)
      exact ⟨⟨q,l,r⟩,Or.inr hs⟩
  · intro q i sub
    have d : Strict (h.scale q.val) h := by simpa using Strict.of_scale (h := h) q.2.1 q.2.2
    obtain ⟨k,b,l⟩ := d.between
    refine ⟨⟨_,_,L.p_mem ..,L.cap_mem ..⟩,k,l,f _ _ (e.m.inter i.meas) ?_ b⟩
    exact Eventually.of_forall fun z hz => (sub hz.2).resolve_right (not_not.mpr hz.1)

def Close (e : Pass h s) (a : h.R) (u : Set (Pair p)) (w : Bi p) : Prop :=
  ∃ ho : Open h (L.bound e u), (lim h).π ⟨_,ho⟩ a = Ideal.Quotient.mk _ w

def Rep (e : Pass h s) (a : h.R) (z : Ops X x y) : Prop :=
  ∀ᶠ i in L.proj.localFilter, ∃ w, L.Close e a i.s w ∧ z * L.proj i.s = L.crop i.s w

variable {L} {e : Pass h s} {a b : h.R} {z d : Ops X x y}

lemma Rep.add (ha : L.Rep e a z) (hb : L.Rep e b d) : L.Rep e (a+b) (z+d) := by
  filter_upwards [ha,hb]
  rintro i ⟨u,⟨ho,hu⟩,eu⟩ ⟨w,⟨_,hw⟩,ew⟩
  exact ⟨u+w,⟨ho,by rw [map_add,map_add,hu,hw]⟩,by rw [add_mul,eu,ew,map_add]⟩

lemma Rep.neg (ha : L.Rep e a z) : L.Rep e (-a) (-z) := by
  filter_upwards [ha]
  rintro i ⟨u,⟨ho,hu⟩,eu⟩
  exact ⟨-u,⟨ho,by rw [map_neg,map_neg,hu]⟩,by rw [neg_mul,eu,map_neg]⟩

lemma Rep.mul (ha : L.Rep e a z) (hb : L.Rep e b d) : L.Rep e (a*b) (z*d) := by
  filter_upwards [ha,hb]
  rintro i ⟨u,⟨ho,hu⟩,eu⟩ ⟨w,⟨_,hw⟩,ew⟩
  refine ⟨u*w,⟨ho,by rw [map_mul,map_mul,hu,hw]⟩,?_⟩
  rw [mul_assoc,ew,crop_eq, ← (L.proj_bi ..).eq, ← mul_assoc,eu,crop_eq,mul_assoc,
    (L.proj_bi ..).eq,crop_eq,map_mul,mul_assoc]

lemma rep_incl (f : L.FallsLaw) (w) : L.Rep e ((lim h).incl w) (L.bi w) := by
  filter_upwards [L.local_open f e] with i ho
  exact ⟨w,⟨ho,(lim h).pi_incl ..⟩,rfl⟩

lemma Rep.comm (ha : L.Rep e a z)
    (hp : ∀ t, Commute d (L.proj t)) (hb : ∀ w, Commute d (L.bi w)) :
    Commute d z := by
  let := TowerEnd.rank Q X (pins p x y)
  have := L.setting.t2 L.pins_regular
  apply L.proj_ica.eq_of_local
  filter_upwards [ha]
  rintro i ⟨u,-,eq⟩
  rw [mul_assoc,mul_assoc,(hp _).eq, ← mul_assoc z,eq]
  exact (hb u).mul_right (hp _)

lemma Rep.proj (ha : L.Rep e a z) (t) : Commute (L.proj t) z :=
  ha.comm (L.proj.commute _) (L.proj_bi t)

lemma Rep.act (ha : L.Rep e a z) (j u) : Commute z (L.act j u) :=
  (ha.comm (fun _ => (L.commute_proj_act ..).symm) (L.act_bi j u)).symm

lemma Rep.relation (ha : L.Rep e 0 z) :
    TowerEnd.slot _ (e.live X x y) (L.proj s * z) = 0 := by
  rw [(ha.proj _).eq]
  have sub : contactCuts p x y e.seam (conv p e.a) ⊆ e.cuts x y := by
    rw [contactCuts, ← phys_eq]
    simp [Pass.cuts,Edge.box]
  apply zero_res (L.live e.compact _) _ (QSlot.killed_of_subset _ sub)
  refine L.zero_local _ (L.regular _ _) z e.m ?_
  filter_upwards [ha]
  rintro i ⟨w,⟨ho,hu⟩,eq⟩ sub
  rw [_root_.map_zero,eq_comm,Ideal.Quotient.eq_zero_iff_mem] at hu
  rw [eq, ← L.mem_relations, ← Set.inter_eq_self_of_subset_right sub]
  exact hu

lemma Close.mono {u v w} (ha : L.Close e a u w)
    (mu : MeasurableSet u) (mv : MeasurableSet v) (sub : v ⊆ u) : L.Close e a v w := by
  obtain ⟨ho,hu⟩ := ha
  have le : L.bound e u ≤ L.bound e v :=
    L.smaller _ (e.m.inter mu) (e.m.inter mv) (.of_forall fun _ hz => ⟨hz.1,sub hz.2⟩)
  exact ⟨ho.mono le,(lim h).lower_q le hu⟩

private lemma sync (f : L.FallsLaw) (e : Pass h s) (g : Pass k t)
    (le : k ≤ h) (a : h.R) :
    ∀ᶠ i in L.proj.localFilter, ∃ w, L.Close e a i.s w ∧ L.Close g (h.res k le a) i.s w := by
  filter_upwards [L.local_open f e,L.local_open f g] with i ho hp
  obtain ⟨j,hj⟩ := (presents p).cont h k le ⟨_,hp⟩
  obtain ⟨q,hq,r⟩ := exists_le_le j ⟨_,ho⟩
  obtain ⟨w,hw⟩ := (lim h).approx q a
  refine ⟨w, ⟨ho,(lim h).lower_q r hw⟩,hp,?_⟩
  rw [← (lim h).pi_incl] at hw
  refine (hj ((lim h).lower hq hw)).trans ?_
  rw [(presents p).res_incl]
  exact (lim k).pi_incl ..

/-- Countable event selection with values. -/
private lemma glue {S R W : Type*} [MeasurableSpace S] [Ring R] [TopologicalSpace R]
    [Events.HasPasting R] [Nonempty W] {F : Events S R} (ica : F.IsCountablyAdditive)
    (P : Set S → W → Prop)
    (m : ∀ {s t w}, P s w → MeasurableSet s → MeasurableSet t → t ⊆ s → P t w)
    (val : W → R) (h : ∀ᶠ i in F.localFilter, ∃ w, P i.s w) :
    ∃ z : R, ∀ᶠ i in F.localFilter, ∃ w, P i.s w ∧ z * F i.s = val w * F i.s := by
  classical
  obtain ⟨s,ms,ae,ex⟩ := F.eventually_local_iff.mp h
  have lifts (j) : ∃ w, (s j).Nonempty → P (s j) w := by
    by_cases h : (s j).Nonempty
    · obtain ⟨x,hx⟩ := h
      obtain ⟨w,hw⟩ := ex j ⟨_,x,ms j,hx⟩ (Set.Subset.refl _)
      exact ⟨w,fun _ => hw⟩
    · exact ⟨Classical.ofNonempty,fun h' => (h h').elim⟩
  choose w hw using lifts
  have e (x) : ∃ j, x ∈ s j ∪ (⋃ k, s k)ᶜ := by
    by_cases hx : x ∈ ⋃ k, s k
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
      exact ⟨j,Or.inl hj⟩
    · exact ⟨0,Or.inr hx⟩
  let f x := Nat.find (e x)
  have mf : Measurable f := measurable_find e (fun j => (ms j).union (.compl (.iUnion ms)))
  obtain ⟨z,hz⟩ := Events.HasPasting.exists_paste _ (ica.push f mf) (fun j => val (w j))
  refine ⟨z,F.eventually_local (fun j => (ms j).inter (mf (.singleton j))) ?_ ?_⟩
  · apply mem_of_superset ae
    intro x hx
    exact Set.mem_iUnion.mpr ⟨f x,(Nat.find_spec (e x)).resolve_right (not_not.mpr hx),rfl⟩
  · intro j i sub
    refine ⟨w j,m (hw j ⟨_,(sub i.mem).1⟩) (ms j) i.meas (fun _ hi => (sub hi).1),?_⟩
    rw [← F.mul_of_subset' (fun _ hi => (sub hi).2) (mf (.singleton j)),
      ← F.push_apply f mf (.singleton j), ← mul_assoc,hz,mul_assoc]

variable [Length.Complete (LengthInf.Fin D)]

lemma joint (f : L.FallsLaw) (e : Pass h s) (g : Pass k t)
    (le : k ≤ h) (a : h.R) :
    ∃ z, L.Rep e a z ∧ L.Rep g (h.res k le a) z := by
  let := TowerEnd.rank Q X (pins p x y)
  have := L.setting.hasPasting L.pins_regular
  obtain ⟨z,hz⟩ := glue L.proj_ica (fun u w => L.Close e a u w ∧ L.Close g (h.res k le a) u w)
    (fun r mu mv sub => ⟨r.1.mono mu mv sub,r.2.mono mu mv sub⟩)
    L.bi (sync f e g le a)
  refine ⟨z,hz.mono ?_,hz.mono ?_⟩
  · exact fun _ ⟨w,⟨h,_⟩,r⟩ => ⟨w,h,r⟩
  · exact fun _ ⟨w,⟨_,h⟩,r⟩ => ⟨w,h,r⟩

def bridge (h : L.Buoyant) : Edge.Bridge L.A L.ne where
  Rep := L.Rep
  add := Rep.add
  mul := Rep.mul
  neg := Rep.neg
  le {k _} e a := by
    have r := rep_incl (e := e) h.falls ((amb p).x a)
    rw [(presents p).incl_x,L.bi_x] at r
    exact r
  ri {k _} e a := by
    have r := rep_incl (e := e) h.falls ((amb p).y a)
    rw [(presents p).incl_y,L.bi_y] at r
    exact r
  commute r := ⟨r.proj,r.act .fst,r.act .snd⟩
  jointly e g le _ := joint h.falls e g le
  relation := Rep.relation
  propagates := L.propagates
  rules r := L.boxRules r h

end Layer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current
