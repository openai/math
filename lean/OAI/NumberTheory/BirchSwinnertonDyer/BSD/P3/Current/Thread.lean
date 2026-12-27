module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.Heavy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Edge.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.StripeSES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Unit

/-!
# Seam rules at tests

For the band congruence on a box, the band law gives vanishing
after multiplying by *both* complements. We therefore use
regularity to calculate the simultaneous-product kernel of the
complements; this avoids any rationalization for bare integral slots.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge _root_.MeasureTheory MeasureTheory Filter
open scoped SharedCat.Cut

attribute [local irreducible] QSlot


section Kernel
variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {F : T ⥤ C} {d : Cut T}

open QSlot

private lemma through {ps qs} {t u} (r : Restr F ps qs) (h : Step F t qs u ps) :
    (QSlot F ps).map (homOfLE h.le) = (res F ps qs r).app t ≫ h.hom := by
  rw [← ((Step.self (x := t)).mpr r).hom_eq_res, Step.hom_trans,Step.hom_eq_map]

private lemma folded {ps qs} (r : Restr F ps qs)
    (s : ∀ t u, t + d.val = u → Stripe t u qs ps qs) (reg : Regular F qs)
    {z : End (QSlot F ps)} (h : Reads z d) :
    ExactPair z.coeHom (res F ps qs r) ∧ ExactPair z.coeHom z.coeHom := by
  have w (t) : ExactPair (z.coeHom.app t) ((res F ps qs r).app t) := by
    obtain ⟨e,eq⟩ := h.factor t
    let b := s _ _ (sub_add_cancel t d.val)
    rw [eq,inc,through r b.fst.step,exactPair_epi_comp_iff,exactPair_epi_comp_iff,
      ← b.snd.step.hom_eq_res]
    exact (b.ses reg).toExactPair
  refine ⟨.of_app w, .of_app fun t => ?_⟩
  obtain ⟨g,hg,e⟩ := h
  have et : t + d.val + -d.val = t := by abel
  let b := s t _ rfl
  have := (b.ses reg).mono
  have := Sat.IsInvertible.app_eq hg et
  have f : z.coeHom.app t =
      (QSlot F ps).map (homOfLE b.fst.le) ≫ g.app _ _ et.le := by
    rw [← e,g.pre]
    rfl
  nth_rw 2 [f]
  rw [through r b.fst.step,exactPair_comp_mono_iff,exactPair_comp_mono_iff]
  exact w t

end Kernel

variable {p : Nat.Primes} {n : ℕ}
variable {I : Type} [Finite I] [LinearOrder I] {x y : I}
variable {M D : Type*} [Category* M] [Preadditive M] [Category* D] [Abelian D] [LengthInf D]
  {Q : Obj M ⥤ D} [Q.Additive] {c : ℝ}
variable {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)}

local notation "T" => Twist I (RefinedPole p) Seam

namespace Layer

open Cyc Patch Patch.Space

variable {qs qs' : List (Cut (Twist I (RefinedPole p) Seam))}
variable (r : Obj M ⥤ AddCommGrpCat) [PreservesFiniteLimits r] [PreservesFiniteColimits r]
  [r.Additive]

abbrev checkOn (l : QSlot.Live X (pins p x y) qs) :
    Ops X x y →+* Map (test (QSlot X qs) r) (test (QSlot X qs) r) :=
  (testEnd _ _).comp (TowerEnd.slot _ l)

abbrev shrink (h : QSlot.Restr X qs qs') := testNat (QSlot.res _ _ _ h) r

omit [Finite I] [LinearOrder I] [PreservesFiniteLimits r] [PreservesFiniteColimits r] in
lemma check_shrink (l : QSlot.Live X (pins p x y) qs) (h : QSlot.Restr X qs qs') (a v) :
    checkOn r (l.res h) a (shrink r h v) = shrink r h (checkOn r l a v) := by
  change testNat (TowerEnd.slot _ (l.res h) a) r (testNat _ _ v) = _
  rw [← Map.comp_apply, ← testNat_comp,TowerEnd.res_slot,testNat_comp]; rfl

variable (L : Layer n Q c X x y)

abbrev checkBi (l : QSlot.Live X (pins p x y) qs) := (checkOn r l).comp L.bi

omit [PreservesFiniteLimits r] [PreservesFiniteColimits r] in
lemma checkBi_shrink (l : QSlot.Live X (pins p x y) qs) (h : QSlot.Restr X qs qs') (a v) :
    L.checkBi r (l.res h) a (shrink r h v) = shrink r h (L.checkBi r l a v) :=
  check_shrink r l h _ v

private lemma snake (ls : QSlot.Live X (pins p x y) qs) (lb : QSlot.Live X (pins p x y) qs')
    {d : Cut T} (s : ∀ t u, t + d.val = u → QSlot.Stripe t u qs qs' qs)
    (reg : QSlot.Regular X qs)
    (f g : Bi p) (hr : Reads (TowerEnd.slot _ lb (L.bi (f*g))) d)
    (a b : Bi p) (z : L.checkBi r lb (a*b) = 0)
    {v} (h : L.checkBi r ls (g*a) v = 0) :
    ∃ w, L.checkBi r ls a v = L.checkBi r ls f w ∧ L.checkBi r ls b w = 0 := by
  have m := QSlot.Step.self.mp ((s 0 _ rfl).snd.step (F := X))
  obtain ⟨o,p⟩ := folded m s reg hr
  have k : Function.Exact (L.checkBi r lb (f*g)) (shrink r m) := exact_testNat _ o
  have t : ∀ u, L.checkBi r lb (f*g) u = 0 → shrink r m u = 0 :=
    fun u h => (k u).mpr ((exact_testNat r p u).mp h)
  obtain ⟨v,rfl⟩ := (show Function.Surjective (shrink r m) from surjective_testNat _ _) v
  rw [checkBi_shrink r L lb] at h
  obtain ⟨w,e⟩ := (k _).mp h
  refine ⟨shrink r m w, ?_, ?_⟩
  · rw [checkBi_shrink r L lb,checkBi_shrink r L lb, ← sub_eq_zero, ← map_sub]
    apply t
    rw [map_sub,sub_eq_zero, ← Map.mul_apply, ← Map.mul_apply,
      ← map_mul, ← map_mul,mul_assoc,mul_comm (f*g) f,
      map_mul,map_mul _ f (f*g),Map.mul_apply,Map.mul_apply,e]
  · rw [checkBi_shrink r L lb]
    apply t
    rw [← Map.mul_apply, ← map_mul,mul_comm,map_mul,Map.mul_apply,e,
      ← Map.mul_apply, ← map_mul,mul_comm b,mul_assoc,map_mul,z,mul_zero]
    rfl

abbrev loom (a b : ℕ) := L.checkBi r (expo_live a b)
local notation "tx" => Axes.x (amb p)
local notation "ty" => Axes.y (amb p)

variable {m : ℕ} {f g u v : AInf p}

private lemma pair_reads (i : Side) (pf : Partner f u n m) (l : QSlot.Live X (pins p x y) qs) :
    Reads (TowerEnd.slot _ l (L.bi (i.leg f * i.leg u))) (expPin p (i.axis x y) m) := by
  rw [map_mul,L.bi_leg,L.bi_leg,L.partner_eq i pf]
  exact L.reads_z ..

private lemma yin (pg : Partner g v n m)
    {w} (hw : L.loom r m m (ty v) w = 0) :
    ∃ z, w = L.loom r m m (ty g) z := by
  have s : ∀ t u : T, t + (expPin p y m : Cut T).val = u →
      QSlot.Stripe t u (expo p x y m m) (expo p x y m (m+m)) (expo p x y m m) :=
    fun _ _ e => .perm (.tail e (by rw [Nat.cast_add,map_add]))
      (.swap ..) (.swap ..) (.swap ..)
  obtain ⟨z,e,_⟩ := L.snake r (expo_live _ _) (expo_live _ _)
    s (L.expo_regular _ _) (ty g) (ty v) (L.pair_reads .snd pg _)
    1 0 (by rw [mul_zero,_root_.map_zero]) (by rw [mul_one]; exact hw)
  rw [map_one] at e
  exact ⟨_,e⟩

lemma thread (pf : Partner f u n m) (pg : Partner g v n m)
    {w} (hw : L.loom r m m (braid u v) w = 0) :
    ∃ i j, w = L.loom r m m (tx f) i + L.loom r m m (ty g) j := by
  have sym : Partner v g n m := by rwa [Partner,mul_comm]
  have z : L.checkBi r (expo_live (m+m) m) (ty v * ty g) = 0 := by
    unfold checkBi checkOn
    rw [RingHom.comp_apply,RingHom.comp_apply,
      (L.pair_reads .snd sym _).zero (QSlot.killed _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      _root_.map_zero]
  obtain ⟨k,e,hk⟩ := L.snake r (expo_live m m) (expo_live (m+m) m)
    (fun _ _ e => .tail e (by rw [Nat.cast_add,map_add])) (L.expo_regular _ _) (tx f) (tx u)
    (L.pair_reads .fst pf _) (ty v) (ty g) z hw
  obtain ⟨i,rfl⟩ := L.yin r sym hk
  have h : L.loom r m m (ty v) (w - L.loom r m m (tx f) i) = 0 := by
    rw [map_sub,e, ← Map.mul_apply, ← Map.mul_apply, ← map_mul, ← map_mul,mul_comm,sub_self]
  obtain ⟨j,hj⟩ := L.yin r pg h
  exact ⟨i,j,sub_eq_iff_eq_add'.mp hj⟩

omit [Finite I] [LinearOrder I] [PreservesFiniteLimits r] [PreservesFiniteColimits r] in
lemma Dark.check {l : QSlot.Live X (pins p x y) qs} {d z} (h : Dark l d z) :
    checkOn r l z * (test (QSlot X qs) r).shift d = 0 := by
  change (testNat (TowerEnd.slot _ l z).coeHom r).comp _ = 0
  rw [← testMap_inc, ← testMap_append,testMap_zero_iff]
  intro t u e i
  obtain rfl : t = u - d.val := eq_sub_iff_add_eq.mpr e
  change r.map ((QSlot.inc _ d u ≫ (TowerEnd.slot _ l z).coeHom.app u).app i) = 0
  rw [h]
  exact Functor.map_zero r _ _

omit [Finite I] [LinearOrder I] in
lemma expo_cofinal (l : QSlot.Live X (pins p x y) qs) :
    ∀ᶠ m in atTop, QSlot.Restr X (expo p x y m m) qs := by
  obtain ⟨i,hi⟩ := l.exists_level
  filter_upwards [eventually_ge_atTop i] with m hm
  have e (j : I) : m • expPin (S := Seam) p j 1 = expPin p j m := by
    rw [← map_nsmul,nsmul_eq_mul,mul_one]
  rw [expo, ← e, ← e]
  exact (QSlot.Restr.level X (pins p x y) hm).trans hi

lemma leg_rule (bandLaw : L.BandLaw) (l : QSlot.Live X (pins p x y) qs)
    (E : Cut Seam) (hE : E.val.Compact) (J F : Finset ℤ) (a b k : ℕ) (hk : a+b ≤ k+1)
    {s} (ms : MeasurableSet s) (hs : ∀ᵐ z : Pair p, z ∈ s → LegsCover E J F k z)
    (w : test (QSlot X qs) r) :
    ∃ i j, checkOn r l (L.proj s) ((test (QSlot X qs) r).shift (seamCut x y E) w) =
      L.checkBi r l (tx (band p J a)) i + L.checkBi r l (ty (band p F b)) j := by
  obtain ⟨m,h,⟨u,pu⟩,⟨v,pv⟩⟩ := ((expo_cofinal l).and ((partner (band_red p J a) n).and
    (partner (band_red p F b) n))).exists
  obtain ⟨w,rfl⟩ := (show Function.Surjective (shrink r h) from surjective_testNat _ _) w
  have dark := Dark.check r (bandLaw hE J F a b k hk ms hs pu pv)
  rw [crop_eq,map_mul,mul_assoc] at dark
  have e := congrArg (fun z : Map _ _ => z w) dark
  rw [Map.mul_apply,Map.mul_apply, Map.zero_apply] at e
  obtain ⟨i,j,eq⟩ := L.thread r pu pv e
  refine ⟨shrink r h i,shrink r h j,?_⟩
  let lb := expo_live (X := X) (x := x) (y := y) m m
  rw [← Map.map_shift,check_shrink r lb,eq,map_add,L.checkBi_shrink r lb,L.checkBi_shrink r lb]

def conv (p : Nat.Primes) (a : NNReal) : NNReal :=
  ⟨a / Phase.period p, div_nonneg a.coe_nonneg (Phase.period_pos p).le⟩

lemma conv_mul (a) : (conv p a : ℝ) * Phase.period p = a :=
  div_mul_cancel₀ _ (Phase.period_pos p).ne'

omit [Finite I] [LinearOrder I] in
lemma phys_eq (a) : physPin p x a = window p x (conv p a) := by
  rw [physPin_apply, ← durationPin_window]
  congr 1
  apply Subtype.ext
  change Duration.const p a = Duration.const p ((conv p a : ℝ) * Phase.period p)
  rw [conv_mul]

theorem boxRules [Length.Complete (LengthInf.Fin D)] (law : L.Buoyant) : Edge.BoxRules L.A L.ne r where
  heavy E hE a b s ms h := by
    apply Dark.check
    have e : Edge.box p x y a b = box p x y (conv p a) (conv p b) := by
      rw [Edge.box,phys_eq,phys_eq]
    suffices ∀ l : QSlot.Live X (pins p x y) (Edge.box p x y a b), Dark l (seamCut x y E) (L.proj s)
        from this _
    rw [e]
    intro _
    exact law.heavy hE _ _ ms (by rwa [conv_mul,conv_mul])
  legs E hE a b J H k i j hk _ ms h v := by
    obtain ⟨z,w,e⟩ := L.leg_rule r law.band (Edge.live_box X x y a b) E hE J H i j k hk ms h v
    refine ⟨z,w,?_⟩
    simp only [checkBi,RingHom.comp_apply] at e
    rw [L.bi_x,L.bi_y,band,band,map_pow (L.scalar .fst),map_pow (L.scalar .snd)] at e
    exact e

include L

lemma propagates' {i j : I} (ne : i ≠ j) (E : Cut Seam) (hE : E.val.Compact) :
    Edge.Propagates X i j (seamCut i j E) := by
  intro m
  rw [← map_nsmul,nsmul_eq_mul,mul_one]
  obtain ⟨w,rule⟩ := exists_rule_window (P := RefinedPole p) p m hE ne
  have k := L.S.frame.killed_pair L.S.sheaf rule
  rw [← durationPin_window p j] at k
  apply live_expPin X j _ (k.res _) _ List.mem_cons_self
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hz
  · exact QSlot.killed _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases List.mem_singleton.mp hz with rfl
    exact (QSlot.killed _ List.mem_cons_self).mono (expPin_le_window ..)

lemma propagates (E : Cut Seam) (hE : E.val.Compact) :
    Edge.Propagates X x y (seamCut x y E) ∧ Edge.Propagates X y x (seamCut x y E) := by
  refine ⟨L.propagates' L.ne E hE, ?_⟩
  rw [← seamCut_rev]
  exact L.propagates' (Ne.symm L.ne) _ hE.transpose

end Layer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current
