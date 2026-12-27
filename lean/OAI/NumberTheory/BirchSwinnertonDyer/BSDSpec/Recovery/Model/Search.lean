module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Coordinator
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Listening
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Pacing


@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model
open FP Filter
open scoped Classical

/-! ## Least not rejected (finite-stage selection) -/

private def cut (xs : List ℚ) (k : ℕ) : List ℚ :=
  (List.range k).map fun i => xs[i]?.getD 0

private theorem cut_prefix (s : ℕ → ℚ) {k m : ℕ} (h : k ≤ m) :
    cut (prefixList s m) k = prefixList s k := by
  unfold cut prefixList
  apply List.map_congr_left
  intro i hi
  simp [(List.mem_range.mp hi).trans_le h]

private theorem selected {reject : ℕ × ℕ × List ℚ → Prop} (hr : RE reject) :
    ∃ pick : ℕ × List ℚ → ℕ, F pick ∧
      ∀ x s r, IsLeast {u | ∀ k, ¬ reject (x,u,prefixList s k)} r →
        ∀ᶠ m in atTop, pick (x,prefixList s m) = r := by
  obtain ⟨fail,hf,iff⟩ := hr
  -- Keep if no rejection on shorter prefixes, witnesses bounded by length.
  let keep (x u : ℕ) (xs : List ℚ) : Prop :=
    AllLt xs.length fun k => AllLt xs.length fun w => ¬ fail ((x,u,cut xs k),w)
  refine ⟨fun v => firstLt v.2.length (fun u => keep v.1 u v.2), ?_, ?_⟩
  · unfold keep cut
    with_reducible_and_instances fun_prop
  intro x s r h
  have killed : ∀ᶠ m in atTop, ∀ u ∈ Set.Iio r, ¬ keep x u (prefixList s m) := by
    apply (eventually_all_finite (Set.finite_Iio r)).mpr
    intro u hu
    have : ∃ k, reject (x,u,prefixList s k) :=
      not_forall_not.mp fun hn => not_lt_of_ge (h.2 hn) hu
    obtain ⟨k,hk⟩ := this
    obtain ⟨w,hw⟩ := (iff _).mp hk
    filter_upwards [eventually_gt_atTop k, eventually_gt_atTop w] with m hk hw' kept
    unfold keep at kept
    rw [length_prefixList] at kept
    apply kept k hk w hw'
    rwa [cut_prefix s hk.le]
  filter_upwards [killed, eventually_gt_atTop r] with m dead hm
  let p (u) := keep x u (prefixList s m)
  have hr : p r := by
    intro k hk w _ hw
    rw [length_prefixList] at hk
    rw [cut_prefix s hk.le] at hw
    exact h.1 k ((iff _).mpr ⟨w,hw⟩)
  rw [length_prefixList]
  exact le_antisymm (firstLt_min m hr)
    (not_lt.mp fun hlt => dead _ hlt (firstLt_spec (hlt.trans hm)))

/-! ## Models on the ledger, with validation certificates -/

namespace Search

abbrev Slip := (ℕ × ℕ) × ℕ

def slip : ℕ → Slip := FP.enum _
def addr (x) := (slip x).1.1
def level (x) := (slip x).1.2
def model (x) := modelAt (addr x)

@[fun_prop] theorem fast_slip : F slip := by unfold slip; fun_prop

@[fun_prop] theorem fast_addr : F addr := by unfold addr; fun_prop

@[fun_prop] theorem fast_level : F level := by unfold level; fun_prop

@[fun_prop] theorem fast_model : F model := by unfold model; fun_prop

abbrev entry (x : ℕ) (T : Target) := (model x).Entry (level x) T

structure Catalog where
  valid : ℕ → Prop
  fast : F valid
  sound (x) : valid x → ∃ T, entry x T
  complete (T) : ∃ x, valid x ∧ entry x T

theorem nonempty_catalog (L : Ledger) : Nonempty Catalog := by
  obtain ⟨check,hc,h⟩ := L.accepts
  refine ⟨⟨fun x => check (slip x), hc.comp fast_slip,
    fun x hx => L.sound _ _ ((h _).mpr ⟨_,hx⟩), fun T => ?_⟩⟩
  obtain ⟨a,N,v,e⟩ := L.complete T
  obtain ⟨w,v⟩ := (h _).mp v
  obtain ⟨x,hx⟩ : ∃ x, slip x = ((a,N),w) := enum_surjective _ _
  exact ⟨x, by simpa [hx,entry,model,addr,level] using And.intro v e⟩

end Search

structure Search where
  catalog : Search.Catalog
  counter : Counter
  tester : Tester
  invariant (T U : Target) : T.A.Isogenous U.A → T.P = U.P
  detect (T U : Target) :
    (∀ᶠ p : ℕ in atTop, p.Prime → row (T.P p) = row (U.P p)) → T.A.Isogenous U.A

namespace Search
attribute [local fun_prop] Catalog.fast
variable (S : Search)

/-- A valid slip in the right class. -/
def Right (T : Target) (x : ℕ) : Prop :=
  S.catalog.valid x ∧ ∃ U, entry x U ∧ T.A.Isogenous U.A

theorem right (T : Target) : ∃ x, S.Right T x :=
  let ⟨x,v,e⟩ := S.catalog.complete T
  ⟨x,v,T,e,S.detect _ _ (Eventually.of_forall fun _ _ => rfl)⟩

theorem predicts {T x} (h : S.Right T x) {p : ℕ} (hp : p.Prime)
    (hn : ¬ p ∣ level x) : S.counter.predict (addr x,p) = row (T.P p) := by
  obtain ⟨U,e,iso⟩ := h.2
  rw [S.invariant T U iso, S.counter.predict_entry e hp hn]

/-! ## Listen and reject -/

def pair : ℕ → ℕ × ℕ := FP.enum _

@[fun_prop] theorem fast_pair : F pair := by unfold pair; fun_prop

section
variable {reads : Target → (ℕ → ℚ) → Prop} (L : Listener reads)

def hearsSlip (x : ℕ) (xs : List ℚ) : Prop :=
  listen L.ear (model x).g (level x) (fun p => S.counter.predict (addr x,p)) xs

def keeps (x t : ℕ) (xs : List ℚ) : Prop :=
  S.catalog.valid x ∧ Imp (t ≤ xs.length) (S.hearsSlip L x xs)

theorem keeps_iff {x T} (e : entry x T) {t s k} :
    S.keeps L x t (prefixList s k) ↔ S.catalog.valid x ∧
      (t ≤ k → hears L.ear T s (level x) k) := by
  unfold keeps Imp hearsSlip hears listen
  rw [length_prefixList, e.shows.2]
  apply Eq.to_iff
  congr 7
  funext p
  split
  · rename_i hp; exact S.counter.predict_entry e hp.1 hp.2
  · rfl

def reject : ℕ × ℕ × List ℚ → Prop := fun v =>
  ¬ S.keeps L (pair v.2.1).1 (pair v.2.1).2 v.2.2

theorem re_reject : RE (S.reject L) := by
  apply R.re
  unfold reject keeps hearsSlip listen
  set ear : ℕ × ℕ × List (List ℤ) × List ℚ → Prop := L.ear
  have : R ear := L.fast.r
  with_reducible_and_instances fun_prop

include L in
/-- Initial choice: first never rejected pair of slip and start. -/
theorem select : ∃ f : List ℚ → ℕ, F f ∧
    ∀ T s, reads T s → ∃ x, S.Right T x ∧ Decoder.Settles f s x := by
  obtain ⟨pick,hf,h⟩ := selected (S.re_reject L)
  refine ⟨fun xs => (pair (pick (0,xs))).1, by fun_prop, fun T s hs => ?_⟩
  have ex : ∃ r, ∀ k, ¬ S.reject L (0,r,prefixList s k) := by
    obtain ⟨x,v,e⟩ := S.catalog.complete T
    obtain ⟨t,ht⟩ := eventually_atTop.mp (L.agrees T s _ hs e.bound.1)
    obtain ⟨r,hr⟩ : ∃ r, pair r = (x,t) := enum_surjective _ _
    exact ⟨r,fun k => by simpa [reject,hr,S.keeps_iff L e,v] using ht k⟩
  let r := Nat.find ex
  have ok := Nat.find_spec ex
  refine ⟨_, ?_, (h 0 s r ⟨ok,fun _ => Nat.find_min' ex⟩).mono
    fun m hm => congrArg (fun i => (pair i).1) hm⟩
  have keep (k) : S.keeps L (pair r).1 (pair r).2 (prefixList s k) := not_not.mp (ok k)
  obtain ⟨U,e⟩ := S.catalog.sound _ (keep 0).1
  exact ⟨(keep 0).1,U,e,L.detects T U s _ hs e.bound.1 (eventually_atTop.mpr
    ⟨_,fun k => ((S.keeps_iff L e).mp (keep k)).2⟩)⟩
end

/-! ## Normalize to a stream-independent model -/

def canonical (T : Target) := Nat.find (S.right T)

def rejectComparison : ℕ × ℕ × List ℚ → Prop := fun v =>
  ¬ S.catalog.valid v.2.1 ∨ ∃ p : ℕ, p.Prime ∧ ¬ p ∣ level v.1 ∧ ¬ p ∣ level v.2.1 ∧
    S.counter.predict (addr v.1,p) ≠ S.counter.predict (addr v.2.1,p)

theorem re_comparison : RE S.rejectComparison := by
  unfold rejectComparison
  refine RE.or (.ofF ?_) (.ex (R.re ?_))
  all_goals with_reducible_and_instances fun_prop

theorem comparison {T x} (hx : S.Right T x) (s) (y) :
    (∀ k, ¬ S.rejectComparison (x,y,prefixList s k)) ↔ S.Right T y := by
  simp only [rejectComparison, not_or, not_not, not_exists, not_and, forall_const]
  constructor
  · rintro ⟨v,eq⟩
    obtain ⟨U,e⟩ := S.catalog.sound y v
    obtain ⟨_,e',_⟩ := hx.2
    refine ⟨v,U,e,S.detect _ _ ?_⟩
    filter_upwards [eventually_gt_atTop (level x), eventually_gt_atTop (level y)]
      with p px py hp
    have nx := Nat.not_dvd_of_pos_of_lt e'.bound.1 px
    have ny := Nat.not_dvd_of_pos_of_lt e.bound.1 py
    rw [← S.predicts hx hp nx, eq p hp nx ny, S.counter.predict_entry e hp ny]
  · exact fun hy => ⟨hy.1, fun p hp nx ny => by rw [S.predicts hx hp nx,S.predicts hy hp ny]⟩

theorem select_canonical {reads} (L : Listener reads) : ∃ f, F f ∧
    ∀ T s, reads T s → Decoder.Settles f s (S.canonical T) := by
  obtain ⟨g,hg,h⟩ := S.select L
  obtain ⟨pick,hf,norm⟩ := selected S.re_comparison
  refine ⟨fun xs => pick (g xs,xs), by fun_prop, fun T s hs => ?_⟩
  obtain ⟨x,hx,settles⟩ := h T s hs
  have evt := norm x s (S.canonical T)
    ⟨(S.comparison hx s _).mpr (Nat.find_spec (S.right T)),
      fun y hy => Nat.find_min' (S.right T) ((S.comparison hx s y).mp hy)⟩
  filter_upwards [settles,evt] with m hg' hp
  rwa [hg']

/-! ## Attach the remaining factors -/

abbrev Pack := ℕ × List (List ℤ)

def pack : ℕ → Pack := FP.enum _

def unpack (u : Pack) : ℕ := Nat.find (show ∃ r, pack r = u from enum_surjective _ _)

theorem pack_unpack (u) : pack (unpack u) = u :=
  Nat.find_spec (show ∃ r, pack r = u from enum_surjective _ _)

def code (mu : ℕ × Pack) : ℕ := firstLt mu.1 (fun r => pack r = mu.2)

@[fun_prop] theorem fast_pack : F pack := by unfold pack; fun_prop

@[fun_prop] theorem fast_code : F code := by unfold code; fun_prop

theorem code_unpacks (u) : ∀ᶠ m in atTop, code (m,u) = unpack u := by
  filter_upwards [eventually_gt_atTop (unpack u)] with m hm
  have le : code (m,u) ≤ unpack u := firstLt_min m (pack_unpack u)
  exact le_antisymm le (Nat.find_min' _ (firstLt_spec (le.trans_lt hm)))

/-- Attach rows for the exceptional primes only. -/
def withRows (x : ℕ) (rows : ℕ → List ℤ) : Pack :=
  (x,(List.range (level x + 1)).map fun p => if p.Prime ∧ p ∣ level x then rows p else [])

def evolve (v : ℕ × ℕ) : Pack :=
  withRows v.2 (fun p => S.tester.run (model v.2,p,v.1))

attribute [local fun_prop] Tester.fast_run in
@[fun_prop] theorem fast_evolve : F S.evolve := by
  unfold evolve withRows
  with_reducible_and_instances fun_prop

def finalPack (T : Target) : Pack :=
  withRows (S.canonical T) (fun p => row (T.P p))

theorem finalPack_eventually (T) :
    ∀ᶠ m in atTop, S.evolve (m,S.canonical T) = S.finalPack T := by
  let x := S.canonical T
  have : S.Right T x := Nat.find_spec (S.right T)
  obtain ⟨U,e,iso⟩ := this.2
  have evt : ∀ᶠ m in atTop, ∀ p ∈ Set.Iic (level x), p.Prime →
      S.tester.run (model x,p,m) = row (T.P p) := by
    rw [S.invariant T U iso]
    apply (eventually_all_finite (Set.finite_Iic _)).mpr
    intro p _
    by_cases hp : p.Prime
    · exact (S.tester.predicts _ _ e.shows p hp).mono fun m hm _ => hm
    · simp [hp]
  filter_upwards [evt] with m h
  refine Prod.ext rfl (List.map_congr_left ?_)
  intro p hp
  split
  · rename_i prime
    exact h p (Nat.lt_succ_iff.mp (List.mem_range.mp hp)) prime.1
  · rfl

theorem tokenize {reads} (L : Listener reads) : ∃ f, F f ∧
    ∀ T s, reads T s → Decoder.Settles f s (unpack (S.finalPack T)) := by
  obtain ⟨g,hg,h⟩ := S.select_canonical L
  refine ⟨fun xs => code (xs.length, S.evolve (xs.length,g xs)), by fun_prop, fun T s hs => ?_⟩
  filter_upwards [h T s hs, S.finalPack_eventually T, code_unpacks (S.finalPack T)]
    with m h₁ h₂ h₃
  rw [length_prefixList,h₁,h₂,h₃]

/-! ## Decode tokens -/

def order (u : Pack) := max 1 (S.counter.order (addr u.1))

def factor (v : Pack × ℕ × ℕ) : List ℤ :=
  let a := addr v.1.1
  let p := v.2.1
  if p.Prime then
    if p ∣ level v.1.1 then v.1.2[p]?.getD []
    else S.counter.run (a,p,capPow v.2.2 p (S.counter.order a))
  else row 1

attribute [local fun_prop] Counter.fast_run Counter.fast_order in
def decoder : Decoder where
  equations r := model (pack r).1
  order r := S.order (pack r)
  factor v := S.factor (pack v.1,v.2)
  fast_equations := by fun_prop
  fast_order := by unfold order; fun_prop
  fast_factor := by unfold factor; with_reducible_and_instances fun_prop
  positive r := show 1 ≤ S.order (pack r) from le_max_left ..

theorem good (T) : S.decoder.Good T (unpack (S.finalPack T)) := by
  have h : S.Right T (S.canonical T) := Nat.find_spec (S.right T)
  obtain ⟨U,e,iso⟩ := h.2
  constructor
  · refine ⟨U,iso,?_⟩
    simp only [decoder,pack_unpack]
    exact e.shows
  · intro p b
    simp only [decoder,pack_unpack,factor,order,finalPack,withRows]
    intro hb
    by_cases hp : p.Prime
    · rw [_root_.ite_eq_left hp]
      by_cases hn : p ∣ level (S.canonical T)
      · have := Nat.lt_succ_of_le (Nat.le_of_dvd e.bound.1 hn)
        simp [hp,hn,this]
      · rw [_root_.ite_eq_right hn, capPow,
          min_eq_right ((pow_le_pow_right₀ hp.one_lt.le (le_max_right ..)).trans hb)]
        exact S.predicts h hp hn
    · rw [_root_.ite_eq_right hp, T.outside p hp]

theorem settles (sep : Separation) (tr : Listener Decoder.ReadsTrace) :
    S.decoder.Stabilization := by
  obtain ⟨c,hc,hc'⟩ := S.tokenize (countListener sep)
  obtain ⟨t,ht,ht'⟩ := S.tokenize tr
  exact ⟨c,t,hc,ht, fun T => ⟨_, S.good T, hc' T, ht' T⟩⟩

end Search

namespace Decoder

/-- Query up through a smaller budget for probing. -/
def head (d : Decoder) (x : ℕ × ℕ) : ℕ × List (List ℤ) :=
  let k := Nat.nthRoot (d.order x.1) x.2
  (k, (List.range (k+1)).map fun p => d.factor (x.1,p,x.2))

theorem fast_head (d : Decoder) : F d.head := by
  have := d.fast_order
  have := d.fast_factor
  unfold head
  with_reducible_and_instances fun_prop

theorem head_correct {d : Decoder} {T : Target} {r : ℕ} (h : d.Good T r) (b) :
    d.head (r,b) = T.entry (Nat.nthRoot (d.order r) b) := by
  simp only [head, Target.entry, Prod.mk.injEq, true_and]
  exact List.map_congr_left fun p hp =>
    h.euler p b ((Nat.le_nthRoot_iff (d.positive r).ne').mp
      (Nat.le_of_lt_succ (List.mem_range.mp hp)))

/-- Preview on any decoder by budgeting via nth roots. -/
theorem preview (d : Decoder)
    (probe : ∀ D, ∃ g, F g ∧ ∀ T : Target, Accurate T D (g ∘ T.entry)) :
    d.Preview := by
  intro D
  obtain ⟨g,hg,h⟩ := probe D
  refine ⟨fun x => g (d.head x), hg.comp d.fast_head, ?_⟩
  intro T r hr
  have acc : Accurate T D (fun b => g (d.head (r,b))) := by
    simp only [head_correct hr]
    exact (h T).comp_nthRoot (d.positive r)
  exact ⟨acc, acc.within_ulp⟩

end Decoder
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model
