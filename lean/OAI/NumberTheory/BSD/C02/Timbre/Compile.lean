module

public import OAI.NumberTheory.BSD.C02.Timbre.Performance
public import OAI.NumberTheory.BSD.C02.Timbre.Resolver
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Compilation, testing, and the model

Compile terms postorder with projection routines. Obtain natural tests.
Deduce finite simultaneous realization and prescribed norms; apply
the performance theorem.

Throughout, terms are valid when their leaves are live on the given sheet.
Then the compiler gate realizes them on a conservative lift. In fact,
when that lift is performed, the realization holds simultaneously at any
center where the leaves were live. This gives transport.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Timbre

open RankCircuits Spectrum Momentum
open Set Filter MeasureTheory Bell
open scoped RealInnerProductSpace

variable {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]
variable {b : Bell p A} {x : Base} {F : Frame scene}


namespace Compiler

variable [Charges]

def projector (p : Nat.Primes) (F : Frame scene) {U : Set F.M} (hU : IsCell U) :=
  (Resolver.resolve p F hU).some

variable {α β : Type}

def run (p : Nat.Primes) : (w : Term scene α) →
    {A : Type} → [CommRing A] → [Algebra (Cp p) A] → (α → A) → Gate p A
| .leaf y, _, _, _, f => Gate.pure p (f y)
| .add v w, _, _, _, f =>
    let E := run p v f
    let D := run p w (E.f ∘ f)
    E.chain D (D.f E.out + D.out)
| .mul v w, _, _, _, f =>
    let E := run p v f
    let D := run p w (E.f ∘ f)
    E.chain D (D.f E.out * D.out)
| .cut F _ hU w, _, _, _, f =>
    let E := run p w f
    let D := (projector p F hU).run E.out
    E.chain D D.out

variable {B : Type} [CommRing B] [Algebra (Cp p) B]

lemma natural (h : α → β) (w : Term scene α)
    (f : α → A) (k : β → B) (g : A →ₐ[Cp p] B)
    (e : ∀ a, g (f a) = k (h a)) :
    (run p w f).Sim (run p (w.map h) k) g := by
  induction w generalizing A B with
  | leaf =>
    rw [run,Term.map,run, ← e]
    apply Gate.sim_pure
  | add v w ih jh | mul v w ih jh =>
    let E := run p v f
    let E' := run p (v.map h) k
    obtain ⟨i,hi⟩ := ih f k g e
    obtain ⟨j,hj⟩ := jh (E.f ∘ f) (E'.f ∘ k) i
      (fun a => (hi.comm _).trans (congrArg E'.f (e a)))
    rw [run,Term.map,run]
    apply hi.chain hj
    first | rw [map_add] | rw [map_mul]
    rw [hj.output,hj.comm,hi.output]
  | cut F U hU w ih =>
    obtain ⟨i,hi⟩ := ih f k g e
    have step := (projector p F hU).sim i (run p w f).out
    rw [hi.output] at step
    obtain ⟨_,hj⟩ := step
    rw [run,Term.map,run]
    exact hi.chain hj hj.output

lemma plays (root : Base) (w : Term scene α) (f : α → A)
    (hw : w.All (fun a => (sheet b x).Live (f a))) :
    let E := run p w f
    (sheet (E.lift root b) x).Plays (w.map (E.f ∘ f)) E.out := by
  induction w generalizing A with
  | leaf y =>
    rw [run]
    exact (show (sheet b x).Live (f y) from hw).plays
  | add v w ih jh | mul v w ih jh =>
    let E := run p v f
    let D := run p w (E.f ∘ f)
    have hv := (ih f hw.1).push (D.push root x _)
    rw [Term.map_map] at hv
    have ht := jh (b := E.lift root b) (E.f ∘ f)
      (hw.2.mono fun _ h => h.push (E.push root x b))
    rw [run]
    first | exact hv.add ht | exact hv.mul ht
  | cut F U hU w ih =>
    let E := run p w f
    let P := projector p F hU
    let D := P.run E.out
    have hv := (ih f hw).push (D.push root x _)
    rw [Term.map_map] at hv
    rw [run]
    exact ⟨_,hv,P.image root (ih f hw).live⟩

lemma free (w : Term scene α) (f : α → A)
    (hw : w.All (fun a => (sheet b x).Live (f a))) :
    (run p w f).Free x b := by
  induction w generalizing A with
  | leaf => rw [run]; apply Gate.free_pure
  | add v w ih jh | mul v w ih jh =>
    let E := run p v f
    have ht := jh (b := E.lift x b) (E.f ∘ f)
      (hw.2.mono fun _ h => h.push (E.push x x b))
    rw [run]
    exact (ih f hw.1).chain ht _
  | cut F U hU w ih =>
    rw [run]
    exact (ih f hw).chain ((projector p F hU).free (plays x w f hw).live) _

def compile (p : Nat.Primes) {A : Type} [CommRing A] [Algebra (Cp p) A]
    (w : Term scene A) : Gate p A :=
  run p w id

def test (p : Nat.Primes) {A : Type} [CommRing A] [Algebra (Cp p) A]
    (x : Base) (w : Term scene A) := (compile p w).ping x

lemma send_test (g : A →ₐ[Cp p] B) (x w r) :
    send g (test p x w r) = test p x (w.map g) r :=
  (natural g w id id g (fun _ => rfl)).send_ping x r

lemma test_leaf (y : A) (r) :
    test p x (.leaf y) r = tap p y (loc x) r := by
  rw [test,compile,run]; rfl

variable {w : Term scene A}

lemma simulates (root : Base) (hw : w.All (sheet b x).Live) :
    (sheet ((compile p w).lift root b) x).Plays (w.map (compile p w).f) (compile p w).out :=
  plays root w id hw

lemma cheap (hw : w.All (sheet b x).Live) :
    (compile p w).Free x b :=
  free w id hw

/-- If the term was already realized, its test has the same cost as the
request on the realization. -/
lemma key {y} (h : (sheet b x).Plays w y) (r) :
    b * test p x w r = b * tap p y (loc x) r := by
  let E := compile p w
  rw [← (cheap h.all).pay_send (tap p y (loc x) r),send_tap]
  apply E.descend_eq
  exact tap_eq ((simulates x h.all).near (h.push (E.push x x b)) (coherent _ _)) r

/-- Term norm prescription. -/
def target (b : Bell p A) (x : Base) (w : Term scene A) :=
  loudness (fun r => b.Absorbs (test p x w r))

variable {E : Gate p A} {root : Base}

lemma intercept {y} (he : E.Free root b)
    (hy : (sheet (E.lift root b) x).Plays (w.map E.f) y) (r) :
    (sheet (E.lift root b) x).Read y 0 r ↔ b.Absorbs (test p x w r) := by
  rw [center, ← he.absorbs_iff, send_test, Bell.Absorbs, Bell.Absorbs, key hy]

lemma prescribed {y} (he : E.Free root b)
    (hy : (sheet (E.lift root b) x).Plays (w.map E.f) y) :
    (sheet (E.lift root b) x).gain y = target b x w :=
  congrArg loudness (funext fun r => propext (intercept he hy r))

/-- Realize finitely many terms together. -/
lemma simultaneous {ι : Type*} (l : Finset ι) (t : ι → Term scene A)
    (valid : ∀ i, (t i).All (sheet b x).Live) :
    ∃ E : Gate p A, E.Free x b ∧ ∀ i ∈ l, ∃ y,
      (sheet (E.lift x b) x).Plays ((t i).map E.f) y := by
  classical
  induction l using Finset.induction_on with
  | empty => exact ⟨.pure p 0, Gate.free_pure _, by simp⟩
  | @insert i _ _ ih =>
    obtain ⟨E,h,k⟩ := ih
    let D := compile p ((t i).map E.f)
    have hi : ((t i).map E.f).All (sheet (E.lift x b) x).Live :=
      (valid i).map (fun _ hi => hi.push (E.push x x b))
    refine ⟨E.chain D D.out,h.chain (cheap hi) _, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with e|hj
    · subst j
      have s := simulates x hi
      rw [Term.map_map] at s
      exact ⟨_,s⟩
    · obtain ⟨_,h⟩ := k j hj
      have s := h.push (D.push x x _)
      rw [Term.map_map] at s
      exact ⟨_,s⟩

lemma available (b : Bell p A) (x : Base) :
    Nonempty (Sheet.Performance (sheet b x) (target b x)) := by
  apply Sheet.performance
  intro l
  obtain ⟨E,h,k⟩ := simultaneous l Subtype.val (fun i => i.property)
  exact ⟨{
    B := E.V
    t := sheet (E.lift x b) x
    f := E.f
    coherent := coherent _ _
    push := E.push _ _ _
    has := k
    norm := fun _ _ _ => prescribed h
  }⟩

def performance (b : Bell p A) (x : Base) := (available b x).some

abbrev play (b : Bell p A) (x : Base) :=
  Term.eval (performance b x).model (performance b x).val

lemma gain {y} (hw : w.All (sheet b x).Live) (he : E.Free root b)
    (hy : (sheet (E.lift root b) x).Plays (w.map E.f) y) :
    ‖play b x w‖ = (sheet (E.lift root b) x).gain y :=
  ((performance b x).norm hw).trans (prescribed he hy).symm

open Real (exp)

lemma test_sound (hw : w.All (sheet b x).Live) {r} (h : b.Absorbs (test p x w r)) :
    ‖play b x w‖ ≤ exp (-r) := by
  rw [gain hw (cheap hw) (simulates x hw)]
  exact Sheet.gain_le ((intercept (cheap hw) (simulates x hw) r).mpr h)

lemma test_of_lt (hw : w.All (sheet b x).Live) {r} (h : ‖play b x w‖ < exp (-r)) :
    b.Absorbs (test p x w r) := by
  rw [gain hw (cheap hw) (simulates x hw)] at h
  exact (intercept (cheap hw) (simulates x hw) r).mp ((simulates x hw).live.read h)

omit [Charges] in
private lemma twice {a c : Bell p A} (h : b * a = b * c) (hc : c.Stock) :
    b * (a * a) ≤ b * a := by
  rw [← mul_assoc,h,mul_right_comm,h,mul_assoc,hc.idem]

lemma test_twice (hw : w.All (sheet b x).Live) (r) :
    (b * test p x w r).Absorbs (test p x w r) := by
  rw [Bell.Absorbs,mul_assoc]
  apply (cheap hw).reflect
  rw [map_mul,send_test]
  exact twice (key (simulates x hw) r) (stock_tap ..)

abbrev proj (b : Bell p A) (x : Base) := (performance b x).model.act.e

lemma test_cost (hw : w.All (sheet b x).Live)
    (F : Frame scene) {U : Set F.M} (hU : IsCell U) (h0 : 0 ∉ U) {a}
    (h : ‖proj b x F U (play b x w)‖ ≤ exp (-a)) (r) :
    b * test p x (.cut F U hU w) r ≤ b * cash ((Λ F.M).real U * max (r-a) 0) := by
  let v := Term.cut F U hU w
  have hv : v.All (sheet b x).Live := hw
  apply (cheap hv).reflect
  have hs := simulates x hv
  rw [send_test,send_cash,key hs]
  change ‖play b x v‖ ≤ _ at h
  rw [gain hv (cheap hv) hs] at h
  obtain ⟨_,_,hp⟩ := hs
  exact cost_cell hU h0 hp h r

lemma transport {x' : Base}
    (hw : w.All (sheet b x).Live) (hw' : w.All (sheet b x').Live)
    (F : Frame scene) {U : Set F.M} (hU : IsCell U)
    (z : F.M) (hz : F.site z = loc (x' - x))
    {loss} (h : ∀ q ∈ U, ⟪z,q⟫ ≤ loss) :
    ‖proj b x' F U (play b x' w)‖ ≤ exp loss * ‖proj b x F U (play b x w)‖ := by
  let v := Term.cut F U hU w
  have hv : v.All (sheet b x).Live := hw
  have hv' : v.All (sheet b x').Live := hw'
  change ‖play b x' v‖ ≤ exp loss * ‖play b x v‖
  rw [gain hv (cheap hv) (simulates x hv), gain hv' (cheap hv) (simulates x hv')]
  obtain ⟨_,_,hp⟩ := simulates x hv
  exact hp.transport (move hz) (coherent _ _) (simulates x hv').live h

abbrev band (b : Bell p A) (x : Base) (y : A) (F : Frame scene) (U) :=
  ‖proj b x F U ((performance b x).val y)‖

variable {U : Set F.M} {y : A}

/-- Projection witness after realizing a single projection term. -/
lemma see (hy : (sheet b x).Live y) {hU : IsCell U}
    (he : E.Free root b) {z}
    (hz : (sheet (E.lift root b) x).Plays ((Term.cut F U hU (.leaf y)).map E.f) z) :
    (sheet (E.lift root b) x).Image F U (E.f y) z ∧
      band b x y F U = (sheet (E.lift root b) x).gain z := by
  refine ⟨?_, gain ?_ he hz⟩
  · obtain ⟨_,⟨_,rfl⟩,hp⟩ := hz
    exact hp
  · exact hy

lemma witness (hy : (sheet b x).Live y) (hU : IsCell U) :
    ∃ (E : Gate p A) (z : E.V),
      (sheet (E.lift x b) x).Image F U (E.f y) z ∧
      band b x y F U = (sheet (E.lift x b) x).gain z := by
  have hv : (Term.cut F U hU (.leaf y)).All (sheet b x).Live := hy
  exact ⟨_,_,see hy (cheap hv) (simulates x hv)⟩

lemma wall (hy : (sheet b x).Live y) (hU : IsCell U) {z a}
    (hz : b.Absorbs (tap p y (here x F z) a))
    {r} (hr : ∀ q ∈ U, r ≤ ⟪z,q⟫+a) :
    band b x y F U ≤ exp (-r) := by
  obtain ⟨E,_,hp,e⟩ := witness hy hU
  rw [e]
  exact hp.bound (coherent _ _) fun q hq _ ht =>
    .single (E.rise_tap x hz) (ht.trans_le (hr q hq))

lemma mask_sound (hy : (sheet b x).Live y) (hU : IsCell U)
    {v w : F.M} {a d} (gap : d < a)
    (h : b.Absorbs (mask p y ⟨here x F v,a⟩ ⟨here x F w,d⟩))
    {r} (hr : ∀ q ∈ U, r ≤ min (⟪v,q⟫ + a) (⟪w,q⟫ + d)) :
    band b x y F U ≤ exp (-r) := by
  obtain ⟨E,_,hp,e⟩ := witness hy hU
  rw [e]
  apply bound_mask hp gap _ hr
  rw [← send_mask]
  exact E.rise _ h

/-! ### Mask cost

We may pay by integrating over any *finite* family of band estimates:
on a lift realizing this family, we can read up to the corresponding
levels on those cells (ears eventually). Then allow pointwise choice by
the DCT lemma on continuous profiles.
-/

abbrev Cell (F : Frame scene) := {U : Set F.M // IsCell U}

def Supports (b : Bell p A) (x : Base) (y : A) (F : Frame scene)
    (l : ℝ) (s : Finset (Cell F)) (g : F.M → ℝ) : Prop :=
  ∀ q, g q ≤ l ∨
    ∃ c ∈ s, q ∈ c.val ∧ band b x y F c.val ≤ exp (-g q)

def Profile (b : Bell p A) (x : Base) (y : A) (F : Frame scene)
    (l : ℝ) (g : F.M → ℝ) : Prop :=
  Continuous g ∧ ∃ s, Supports b x y F l s g

variable {l : ℝ}

lemma profile_const : Profile b x y F l (fun _ => l) :=
  ⟨continuous_const, ∅, fun _ => Or.inl le_rfl⟩

lemma Profile.max {g k} (h : Profile b x y F l g) (i : Profile b x y F l k) :
    Profile b x y F l (fun q => max (g q) (k q)) := by
  classical
  obtain ⟨cg,s,h⟩ := h
  obtain ⟨ck,t,i⟩ := i
  refine ⟨cg.max ck,s ∪ t,fun q => ?_⟩
  dsimp only
  rcases le_total (g q) (k q) with le|le
  · rw [max_eq_right le]
    exact (i q).imp_right (Exists.imp fun _ h => ⟨Finset.mem_union_right _ h.1,h.2⟩)
  · rw [max_eq_left le]
    exact (h q).imp_right (Exists.imp fun _ h => ⟨Finset.mem_union_left _ h.1,h.2⟩)

lemma profile_at {q : F.M} {r} (h : r ≤ l ∨
    ∃ U, IsCell U ∧ q ∈ U ∧ band b x y F U ≤ exp (-r)) :
    ∃ g, Profile b x y F l g ∧ r ≤ g q := by
  rcases le_total r l with le|le
  · exact ⟨_,profile_const,le⟩
  rcases h with le|⟨U,hU,hq,hb⟩
  · exact ⟨_,profile_const,le⟩
  obtain ⟨d,hd,m⟩ := Metric.isOpen_iff.mp hU.isOpen q hq
  refine ⟨(fun t => r - dist t q / d * (r-l)),
    ⟨by fun_prop,{⟨U,hU⟩},fun t => ?_⟩,by simp⟩
  rcases lt_or_ge (dist t q) d with lt|ge
  · exact Or.inr ⟨_,Finset.mem_singleton_self _,m lt,
      hb.trans (Real.exp_le_exp.mpr (by cash [dist_nonneg (x := t) (y := q)]))⟩
  · left
    have : 1 ≤ dist t q / d := by cash
    cash

lemma Profile.audible {g} (h : Profile b x y F l g)
    (hy : (sheet b x).Read y 0 l) :
    ∃ E : Gate p A, E.Free x b ∧
      ∀ᶠ q in ears F.M, ∀ r < g q, (sheet (E.lift x b) x).Clear F q r (E.f y) := by
  obtain ⟨_,s,h⟩ := h
  let t (c : Cell F) := Term.cut F c.val c.property (.leaf y)
  have ly : (sheet b x).Live y := ⟨_,hy⟩
  obtain ⟨E,he,k⟩ := simultaneous (b := b) (x := x) s t (fun _ => ly)
  let S := sheet (E.lift x b) x
  have ok : ∀ᶠ q in ears F.M, ∀ c ∈ s,
      q ∈ c.val → ∀ r, band b x y F c.val < exp (-r) → S.Clear F q r (E.f y) := by
    rw [eventually_all_finset]
    intro c hc
    obtain ⟨z,hz⟩ := k c hc
    obtain ⟨hp,e⟩ := see ly he hz
    rw [e]
    filter_upwards [hp.projects] with q hq hx r hr
    rw [ite_eq_left hx] at hq
    exact Sheet.clear_of_note hq.symm (hp.live.clear hr F q)
  refine ⟨E,he,?_⟩
  filter_upwards [ok] with q k r hr
  rcases h q with le|⟨c,hc,hq,le⟩
  · refine .single (z := 0) (b := l) ?_ ?_
    · rw [Frame.site,Scene.Apt.site_zero]
      exact E.push x x b hy
    · simpa using hr.trans_le le
  · exact k c hc hq r (le.trans_lt (Real.exp_lt_exp.mpr (neg_lt_neg hr)))

lemma mask_cost (F : Frame scene) (v w : F.M) {a d} (gap : d < a)
    (hy : b.Absorbs (tap p y (loc x) l)) (loss : d < l)
    (bd : BddAbove (range fun q => min (⟪v,q⟫ + a) (⟪w,q⟫ + d)))
    {H} (hi : Integrable H (Λ F.M))
    (pay : ∀ᵐ q ∂Λ F.M, 0 ≤ H q ∧
      ∀ r < min (⟪v,q⟫ + a) (⟪w,q⟫ + d) - H q,
      r ≤ l ∨ ∃ U, IsCell U ∧ q ∈ U ∧ band b x y F U ≤ exp (-r)) :
    b * mask p y ⟨here x F v,a⟩ ⟨here x F w,d⟩ ≤ b * cash (∫ q, H q ∂Λ F.M) := by
  let f (q : F.M) := min (⟪v,q⟫ + a) (⟪w,q⟫ + d)
  have cf : Continuous f := by unfold f; fun_prop
  have z : f 0 < l := (min_le_right ..).trans_lt (by simpa)
  have cover : ∀ᵐ q ∂Λ F.M, 0 ≤ H q ∧
      ∀ r < f q - H q, ∃ g, Profile b x y F l g ∧ r < g q := by
    filter_upwards [pay] with q h
    refine ⟨h.1,fun r hr => ?_⟩
    obtain ⟨_,lt,h'⟩ := exists_between hr
    obtain ⟨g,hg,le⟩ := profile_at (h.2 _ h')
    exact ⟨g,hg,lt.trans_le le⟩
  apply relax_cash
  intro c hc
  obtain ⟨g,hg,hz,ig,le⟩ := exists_profile_lambda (Profile b x y F l) (fun _ h => h.1)
    (fun _ _ => Profile.max) ⟨_,profile_const⟩ cf bd ⟨_,profile_const,z⟩ hi cover hc
  obtain ⟨E,he,k⟩ := hg.audible (center.mpr hy)
  obtain ⟨kz,ka⟩ := ears_iff.mp k
  apply he.reflect
  rw [send_cash,send_mask]
  refine le_trans ?_ (mul_le_mul_right (cash_le le) _)
  apply (priced_mask _ v w gap).clear cf bd _ (kz _ hz) ig
  · filter_upwards [ka] with q kq
    exact ⟨le_max_right .., fun r hr => kq r (hr.trans_le
      (show f q - max (f q - g q) 0 ≤ g q from by cash))⟩
  · exact ⟨_,E.push x x b (center.mpr hy)⟩

end Compiler
end OAI.NumberTheory.BSD.C02.Timbre
