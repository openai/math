module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.Layer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Unit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Descend

/-!
# Reading a unary duration at any live slot

Cut times are physical times: `window` with parameter `w` spends
`w * log p`. We compare to exponent-one duration `delta(q)`, in
either direction, restricting to events in phase pairs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge MeasureTheory Filter
open scoped SharedCat.Cut

attribute [local irreducible] QSlot

section
variable {C T : Type*} [Category* C] [Preadditive C] [HasCokernels C]
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] {F : T ⥤ C}

def Reads (f : End F) (d : Cut T) : Prop :=
  ∃ g : Sat F F (-d.val), IsIso g.asNat ∧ (g.relax (neg_nonpos.mpr d.2)).nat = f.coeHom

omit [Preadditive C] [HasCokernels C] in
lemma Reads.factor {f : End F} {d : Cut T} (h : Reads f d) (t) :
    ∃ e : F.obj t ≅ F.obj (t - d), f.coeHom.app t = e.hom ≫ QSlot.inc F d t := by
  obtain ⟨g,hg,rfl⟩ := h
  have ee : t + -d.val = t - d := (sub_eq_add_neg ..).symm
  have := Sat.IsInvertible.app_eq hg ee
  exact ⟨asIso _,(g.post ee.le _).symm⟩

omit [HasCokernels C] in
lemma Reads.zero {f : End F} {d : Cut T} (h : Reads f d)
    (k : QSlot.Killed F d) : f = 0 := by
  refine End.ext (NatTrans.ext (funext fun t => ?_))
  change f.coeHom.app t = 0
  obtain ⟨e,ee⟩ := h.factor t
  rw [ee, k t, comp_zero]

private lemma slot_reads {ps qs} {a : TowerEnd F ps} {d : Cut T}
    (l : QSlot.Live F ps qs) (h : a.Duration d) :
    Reads (TowerEnd.slot _ l a) d := by
  obtain ⟨n,r⟩ := l.exists_level
  obtain ⟨g,hg,e⟩ := h n
  refine ⟨g.descend r r, ?_, ?_⟩
  · exact Sat.IsInvertible.transfer hg _ (QSlot.res_isQuotient r)
      (QSlot.res_isQuotient r) (g.res_descend r r)
  · rw [← Sat.descend_relax, Sat.nat_descend,e]
    exact TowerEnd.descend_slot a (.level F ps n) r

end


variable {p : Nat.Primes} {n : ℕ}
variable {I : Type} [Finite I] [LinearOrder I] {x y : I}
variable {M D : Type*} [Category* M] [Preadditive M] [Category* D] [Abelian D] [LengthInf D]
  {Q : Obj M ⥤ D} [Q.Additive] {c : ℝ}
variable {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)}

local notation "T" => Twist I (RefinedPole p) Seam


namespace Layer

open QSlot (Live Killed)
variable (L : Layer n Q c X x y)
variable {qs : List (Cut (Twist I (RefinedPole p) Seam))}
variable (l : QSlot.Live X (pins p x y) qs)

lemma reads (i : Side) (b : SimpleFunc (Phase p) (TiltInt p)) (hn : ∀ᵐ q, b q ≠ 0) :
    Reads (TowerEnd.slot _ l (L.act i (b.map (WInt.teich p n))))
      (durationPin (i.axis x y) (Duration.valuationCut b)) :=
  slot_reads (l.subset i.sub) (L.A.duration _ b hn)

lemma reads_const (i : Side) (u : TiltInt p) (r : NNReal) (e : Tilt.v u.val = (r : ℝ)) :
    Reads (TowerEnd.slot _ l (L.scalar i (AInf.teich u)))
      (expPin p (i.axis x y) r) := by
  have hn := Cyc.ne_zero_of_v (x := u) e
  have h := L.reads l i (SimpleFunc.const _ u) (Eventually.of_forall fun _ => hn)
  have eq : (⟨Duration.exponentOf u.val, Duration.exponentOf_nonneg u⟩ : NNReal) = r := by
    apply NNReal.eq
    change Duration.exponentOf u.val = _
    rw [Duration.exponentOf,e]
    rfl
  rw [durationPin_valuationCut_const,eq] at h
  exact h

lemma reads_z (i : Side) (k : ℕ) :
    Reads (TowerEnd.slot _ l (L.scalar i (AInf.z p ^ k)))
      (expPin p (i.axis x y) k) := by
  rw [show AInf.z p = AInf.teich (pFlat p) from rfl, ← map_pow]
  apply L.reads_const
  rw [show (pFlat p ^ k).val = (pFlat p).val ^ k from rfl,AddValuation.map_pow, v_pFlat]
  simp

variable {s : Set (Pair p)} (ms : MeasurableSet s)

include ms

lemma change_act (i : Side) {a b : SimpleFunc (Phase p) (WInt p n)}
    {V : Set (Phase p)} (m : MeasurableSet V) (hv : s ≤ᵐ[volume] (i.proj ⁻¹' V))
    (e : ∀ᵐ z, z ∈ V → a z = b z) :
    L.act i a * L.proj s = L.act i b * L.proj s := by
  rw [← L.proj_mul ms (m.preimage i.measurable) hv, (L.proj.commute s _).eq, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [act,L.proj_side i m,RingHom.comp_apply,RingHom.comp_apply,← map_mul,← map_mul,L.A.act_on _ m e]

private lemma spend (i : Side) {u : TiltInt p} (hu : u ≠ 0)
    {R : Set ℝ} (m : MeasurableSet R)
    (h : ∀ᵐ z, z ∈ s → Duration.exponentOf u.val * (i.proj z).delta ∈ R)
    (hoff : ∃ u₀ : TiltInt p, u₀ ≠ 0 ∧
      ∀ᵐ q : Phase p, Duration.exponentOf u₀.val * q.delta ∈ R) :
    ∃ (d : Cut (Duration p)) (b : Ops X x y),
      (∀ᵐ q, d.val q ∈ R) ∧
      Reads (TowerEnd.slot _ l b) (durationPin (i.axis x y) d) ∧
      Commute (L.proj s) b ∧
      L.proj s * L.scalar i (AInf.teich u) = L.proj s * b := by
  obtain ⟨u₀,h₀,off⟩ := hoff
  let V := {q : Phase p | Duration.exponentOf u.val * q.delta ∈ R}
  have mv : MeasurableSet V := m.preimage (by fun_prop)
  let a := SimpleFunc.piecewise V mv (SimpleFunc.const _ u) (SimpleFunc.const _ u₀)
  have hn : ∀ᵐ q, a q ≠ 0 := .of_forall fun q => by
    rw [SimpleFunc.piecewise_apply]
    split
    · exact hu
    · exact h₀
  refine ⟨_,_,?_,L.reads l i a hn,L.commute_proj_act ..,?_⟩
  · filter_upwards [Duration.valuationCut_ae a, off] with q eq oq
    rw [eq, SimpleFunc.piecewise_apply]
    split
    · assumption
    · exact oq
  · rw [scalar_eq,(L.commute_proj_act ..).eq,(L.commute_proj_act ..).eq]
    refine L.change_act ms i mv h (.of_forall fun q hq => ?_)
    simp [a,hq]

lemma spend_upper (i : Side) {u : TiltInt p} {r : ℝ} (e : Cyc.v u = ↑r)
    (w : NNReal) (h : ∀ᵐ z, z ∈ s → r * (i.proj z).delta ≤ w * Phase.period p) :
    ∃ (d : Cut T) (b : Ops X x y),
      d ≤ window p (i.axis x y) w ∧
      Reads (TowerEnd.slot _ l b) d ∧
      Commute (L.proj s) b ∧
      L.proj s * L.scalar i (AInf.teich u) = L.proj s * b := by
  have hn := Cyc.ne_zero_of_v e
  change Tilt.v u.val = _ at e
  have eq : Duration.exponentOf u.val = r := by rw [Duration.exponentOf,e]; rfl
  rw [← eq] at h
  obtain ⟨d,b,hd,hr,he⟩ := L.spend l ms i hn
    (measurableSet_Iic (a := w * Phase.period p)) h ⟨1,one_ne_zero,.of_forall fun q => by
      rw [show (1 : TiltInt p).val = 1 from rfl, Duration.exponentOf_one,zero_mul]
      exact mul_nonneg w.coe_nonneg (Phase.period_pos p).le⟩
  refine ⟨_,_,?_,hr,he⟩
  rw [← durationPin_window,durationPin_le]
  change d.val ≤ Duration.const p _
  rw [Duration.le_iff]
  filter_upwards [hd] with q hq
  rwa [Duration.const_apply]

lemma spend_le (i : Side) {u : TiltInt p} {r : ℝ} (e : Cyc.v u = ↑r)
    (w : NNReal) (h : ∀ᵐ z, z ∈ s → r * (i.proj z).delta ≤ w * Phase.period p) :
    ∃ (d : Cut T) (b : Ops X x y),
      d ≤ window p (i.axis x y) w ∧
      Reads (TowerEnd.slot _ l b) d ∧
      L.proj s * L.scalar i (AInf.teich u) = L.proj s * b := by
  obtain ⟨d,b,hd,hr,_,he⟩ := L.spend_upper l ms i e w h
  exact ⟨d,b,hd,hr,he⟩

omit ms in
private lemma big (p : Nat.Primes) (r : ℝ) :
    ∃ u : TiltInt p, u ≠ 0 ∧ ∀ᵐ q : Phase p, r ≤ Duration.exponentOf u.val * q.delta := by
  obtain ⟨k,hk⟩ := Duration.exists_le_exponent_nat (Duration.const p r)
  have e : Tilt.v (pFlat p ^ k).val = ↑(k : ℝ) := by
    rw [show (pFlat p ^ k).val = (pFlat p).val ^ k from rfl, AddValuation.map_pow,v_pFlat]
    simp
  refine ⟨pFlat p ^ k,Cyc.ne_zero_of_v e,?_⟩
  rw [Duration.exponentOf,e]
  filter_upwards [Duration.le_iff.mp hk,Duration.exponent_ae p k] with q hq eq
  rw [Duration.const_apply,eq] at hq
  exact hq

lemma spend_lower (i : Side) {u : TiltInt p} {r : ℝ} (e : Cyc.v u = ↑r)
    (w : NNReal) (h : ∀ᵐ z, z ∈ s → w * Phase.period p ≤ r * (i.proj z).delta) :
    ∃ (d : Cut T) (b : Ops X x y),
      window p (i.axis x y) w ≤ d ∧
      Reads (TowerEnd.slot _ l b) d ∧
      Commute (L.proj s) b ∧
      L.proj s * L.scalar i (AInf.teich u) = L.proj s * b := by
  have hn := Cyc.ne_zero_of_v e
  change Tilt.v u.val = _ at e
  have eq : Duration.exponentOf u.val = r := by rw [Duration.exponentOf,e]; rfl
  rw [← eq] at h
  obtain ⟨d,b,hd,hr,he⟩ := L.spend l ms i hn
    (measurableSet_Ici (a := w * Phase.period p)) h (big _ _)
  refine ⟨_,_,?_,hr,he⟩
  rw [← durationPin_window,durationPin_le]
  change Duration.const p _ ≤ d.val
  rw [Duration.le_iff]
  filter_upwards [hd] with q hq
  rwa [Duration.const_apply]

lemma spends (i : Side) (w : NNReal) (k : Killed (QSlot X qs) (window p (i.axis x y) w))
    (u : TiltInt p)
    (h : ∀ᵐ z, z ∈ s → ↑(w * Phase.period p / (i.proj z).delta) ≤ Cyc.v u) :
    i.leg (AInf.teich u) ∈ L.relations l s := by
  by_cases hn : u = 0
  · rw [hn, _root_.map_zero, _root_.map_zero]
    exact Ideal.zero_mem _
  rw [L.mem_relations,crop_eq,← (L.proj_bi ..).eq,bi_leg]
  obtain ⟨r,er⟩ := Cyc.v_real hn
  rw [er] at h
  obtain ⟨d,b,hd,hr,_,he⟩ := L.spend_lower l ms i er w
    (h.mono fun z hz hs =>
      (div_le_iff₀ (i.proj z).delta_pos).mp (WithTop.coe_le_coe.mp (hz hs)))
  rw [he, map_mul, hr.zero (k.mono hd), mul_zero]

omit ms

lemma z_mem (i : Side) (m : ℕ) (k : Killed (QSlot X qs) (expPin p (i.axis x y) m))
    (s) : (i.leg (AInf.z p))^m ∈ L.relations l s := by
  rw [← map_pow,L.mem_relations,crop_eq,bi_leg,map_mul,(L.reads_z l i m).zero k,zero_mul]

end Layer

/-! ### Contact relations and ranks -/

open QSlot (Live Killed)

variable {qs : List (Cut (Twist I (RefinedPole p) Seam))}

omit [Finite I] [LinearOrder I] in
lemma live_windows {u v}
    (kx : Killed (QSlot X qs) (window p x u))
    (ky : Killed (QSlot X qs) (window p y v)) :
    Live X (pins p x y) qs := by
  rw [← durationPin_window] at kx ky
  intro d hd
  rcases List.mem_cons.mp hd with rfl|hd
  · exact live_expPin X x _ kx _ List.mem_cons_self
  · rcases List.mem_singleton.mp hd with rfl
    exact live_expPin X y _ ky _ List.mem_cons_self

@[no_expose] def cap (p : Nat.Primes) (w : NNReal) : ℕ :=
  (Duration.exists_le_exponent_nat (Duration.window p w).val).choose

omit [Finite I] [LinearOrder I] in
lemma le_cap (w : NNReal) : window p x w ≤ (expPin p x (cap p w) : Cut T) := by
  rw [← durationPin_window,durationPin_le_expPin,NNReal.coe_natCast]
  exact (Duration.exists_le_exponent_nat (Duration.window p w).val).choose_spec

variable {E : Cut Seam}

omit [Finite I] [LinearOrder I] in
lemma killed_x {w} : Killed (QSlot X (contactCuts p x y E w)) (window p x w) :=
  QSlot.killed _ (List.mem_cons_of_mem _ List.mem_cons_self)

namespace Layer

variable (L : Layer n Q c X x y)

include L in
lemma killed_y (hE : E.val.Compact) (w) :
    ∃ b, Killed (QSlot X (contactCuts p x y E w)) (window p y b) := by
  obtain ⟨b,hb⟩ := exists_rule_window (P := RefinedPole p) p w hE L.ne
  exact ⟨b,L.S.frame.killed_pair L.S.sheaf hb⟩

include L in
lemma live (hE : E.val.Compact) (w) :
    Live X (pins p x y) (contactCuts p x y E w) :=
  let ⟨_,k⟩ := L.killed_y hE w
  live_windows killed_x k

include L in
lemma regular (E : Cut Seam) (w) : QSlot.Regular X (contactCuts p x y E w) :=
  L.S.regular_contact _ L.ne _ _

open Cyc

abbrev contact (hE : E.val.Compact) (w : NNReal) (s : Set (Pair p)) : Ideal (Bi p) :=
  L.relations (L.live hE w) s

lemma cap_mem (hE : E.val.Compact) (w s) :
    (amb p).X ^ cap p w ∈ L.contact hE w s :=
  L.z_mem _ .fst _ (killed_x.mono (le_cap w)) s

abbrev echo (hE : E.val.Compact) (w) (t) :=
  L.S.listen _ (L.regular E w) t _ (L.live hE w)

def rank (hE : E.val.Compact) (w : NNReal) (t : T) (a : Ops X x y) :=
  rk (L.echo hE w t a).coeHom

lemma rank_nonneg (hE : E.val.Compact) (w t a) : 0 ≤ L.rank hE w t a :=
  rk_nonneg _

lemma rank_zero (hE : E.val.Compact) (w t a) :
    L.rank hE w t a = 0 ↔ L.echo hE w t a = 0 := rk_eq_zero _

lemma contact_iff (hE : E.val.Compact) (w s a) :
    a ∈ L.contact hE w s ↔ ∀ t, L.rank hE w t (L.crop s a) = 0 := by
  rw [contact,mem_relations,L.hear _ (L.regular E w)]
  exact forall_congr' fun t => (L.rank_zero ..).symm

lemma lower {hE : E.val.Compact} {w s} {a b : Bi p}
    (d : Ideal.Quotient.mk (L.contact hE w s) a ∣ Ideal.Quotient.mk (L.contact hE w s) b)
    (t) : L.rank hE w t (L.crop s b) ≤ L.rank hE w t (L.crop s a) := by
  obtain ⟨z,h⟩ := d
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_mul,Ideal.Quotient.eq,L.contact_iff] at h
  have ht := (L.rank_zero ..).mp (h t)
  rw [map_sub,map_sub,sub_eq_zero,map_mul,map_mul] at ht
  rw [rank,ht,End.coeHom_mul]
  exact rk_comp_le_right ..

end Layer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current
