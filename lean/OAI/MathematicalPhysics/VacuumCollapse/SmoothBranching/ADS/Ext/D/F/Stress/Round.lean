module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress.Jump

/-!
# One round of the nonlinear calculation

Through a transaction ticket. For a proper subtransaction,
we have uniform price rules. At full leg multiplicity we extract the
returning pairs from the entire nonlinear forcing, then calculate
their opposite-wave contribution (as in Geons F4). Everything here
is pointwise in the wave algebra.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open Bare Finset

variable [Zoom] {r : Register} {σ : Type} {pin : σ}

/-! ## Leg degrees -/

@[simp] theorem singleton_proper (i : r.Legno) : ({i} : Finset r.Legno) ≠ univ :=
  (thin_singleton i).proper

@[simp] theorem co_ne (i : r.Legno) : ({i}ᶜ : Finset r.Legno) ≠ ∅ :=
  fun h => singleton_proper i (by rw [← compl_compl ({i} : Finset _), h]; simp)

@[simp] theorem co_proper (i : r.Legno) : ({i}ᶜ : Finset r.Legno) ≠ univ :=
  fun h => (by simp : i ∉ ({i}ᶜ : Finset r.Legno)) (h ▸ mem_univ _)

theorem co_not_thin (i : r.Legno) : ¬Thin {i}ᶜ :=
  fun h => (show ¬2 ≤ 1 by decide) (by simpa using h.compl)

theorem haul_ne (a : Bool) (τ : r.Txn) {s : Finset r.Legno}
    (hp : s ≠ univ) (hne : s ≠ ∅) :
    haul a τ s ≠ 0 :=
  fun h => hne (((paid_haul ..).zero_iff hp).mp h)

namespace Pattern
variable (e : Pattern r pin)

/-- Single leg. -/
def tick (i) := e.bill {i} 0

/-- Everything except that leg. -/
def tail (i) (n) := e.bill {i}ᶜ n

variable (i : r.Legno) (n : ℕ)

theorem tick_basis : e.tick i = MI.basis (e.tag i) := by simp [tick]

@[simp] theorem legs_tick : e.legs (e.tick i) = {i} := e.legs_bill ..
@[simp] theorem legs_tail : e.legs (e.tail i n) = {i}ᶜ := e.legs_bill ..
@[simp] theorem pin_tick : e.tick i pin = 0 := e.bill_pin ..
@[simp] theorem pin_tail : e.tail i n pin = n := e.bill_pin ..
@[simp] theorem tick_ne : e.tick i ≠ 0 := by rw [tick_basis]; exact MI.basis_ne_zero _

@[simp] theorem tail_ne : e.tail i n ≠ 0 :=
  fun h => co_ne i (by rw [← e.legs_tail i n, h, e.legs_zero])

theorem tick_inj : Function.Injective e.tick := fun _ _ h => by
  simpa using congrArg e.legs h

theorem tick_tail : e.tick i + e.tail i n = e.bill univ n := by
  funext a
  by_cases h : a = pin
  · simp [h]
  unfold tick tail
  rw [Pi.add_apply]
  by_cases h' : a ∈ Set.range e.tag
  · obtain ⟨j,rfl⟩ := h'
    by_cases ne : j = i <;> simp [bill_tag,ne]
  · rw [e.bill_off h h',e.bill_off h h',e.bill_off h h',add_zero]

namespace Fits
variable {e} {d : MI σ}

theorem tick_tail (hd : e.Fits d) (hu : e.legs d = univ) :
    e.tick i + e.tail i (d pin) = d := by rw [e.tick_tail, ← hu, hd.eq]

theorem tick_lt (hd : e.Fits d) (hu : e.legs d = univ) :
    e.tick i < d := by
  rw [← hd.tick_tail i hu]
  exact lt_add_of_pos_right _ (bot_lt_iff_ne_bot.mpr (e.tail_ne _ _))

theorem tail_lt (hd : e.Fits d) (hu : e.legs d = univ) :
    e.tail i (d pin) < d :=
  calc
    _ < e.tick i + e.tail i (d pin) := lt_add_of_pos_left _ (bot_lt_iff_ne_bot.mpr (e.tick_ne i))
    _ = d := hd.tick_tail i hu

end Fits
end Pattern

/-! ## Comb-shaped partitions -/

namespace Chop
variable {ι : Type} {s : ι → Finset r.Legno} {t : Finset r.Legno} {i : r.Legno} {j : ι}

theorem all (h : Chop s t) (hu : s j = univ) (k) (ne : k ≠ j) : s k = ∅ :=
  eq_empty_of_forall_notMem fun _ hk => ne (h.unique hk (hu ▸ mem_univ _))

theorem comb (h : Chop s univ) (hj : s j = {i}ᶜ) :
    ∃ k, k ≠ j ∧ s k = {i} ∧ ∀ w, w ≠ j → w ≠ k → s w = ∅ := by
  obtain ⟨k, hk⟩ := h.cover (mem_univ i)
  have ne : k ≠ j := by rintro rfl; simp [hj] at hk
  have step {x w} (hw : w ≠ j) (hx : x ∈ s w) : x = i :=
    by_contra fun n => hw (h.unique hx (by simp [hj,n]))
  refine ⟨k, ne, ?_, fun w hw hw' => eq_empty_of_forall_notMem fun x hx => ?_⟩
  · exact Subset.antisymm (fun _ hx => mem_singleton.mpr (step ne hx)) (singleton_subset_iff.mpr hk)
  exact hw' (h.unique hx (step hw hx ▸ hk))

theorem proper_of_many (h : Chop s univ)
    {a : Bool} {τ : r.Txn} (hm : Many (fun i => haul a τ (s i))) (j) :
    s j ≠ univ := by
  intro he
  obtain ⟨k, _, _, hk, _⟩ := hm
  by_cases ne : k = j
  · simp [ne,he] at hk
  · simp [h.all he k ne] at hk

end Chop

/-! ## Power rules -/

abbrev Drums (r : Register) := Bool → r.Leaf → Tree.V KC

def noteGain (h : ℝ) (n : ℕ) := if n = 0 then 0 else 0.20*h

namespace Brazier

/-- The price chart for squarefree returns, including the buildup
of the coatom. At singleton only at pin multiplicity zero may fuel
reach unit size. -/
structure Round (b : Brazier r pin) (h : ℝ)
    (e : Pattern r pin) (p : Drums r) (d : MI σ) : Prop where
  tender : e.legs d = ∅ → b.Tender h d
  full : e.legs d = univ → Count (dust h) (-3.09*h) (b.fuel 0 d)
  note {i} : e.legs d = {i} → ∀ a τ,
    b.Glazed h (p a (τ,i)) (noteGain h (d pin)) (b.fuel (haul a τ {i}) d)
  co {i} : e.legs d = {i}ᶜ → ∀ a τ,
    b.Glazed h (-p a (τ,i)) (-1.05*h) (b.fuel (haul a τ {i}ᶜ) d)
  middle {s} : e.legs d = s → Middle s → ∀ a τ, Count h 0 (b.fuel (haul a τ s) d)

variable {b : Brazier r pin} {h : ℝ} {d : MI σ} {e : Pattern r pin} {p : Drums r}

namespace Round
variable (hh : 0 < h) (g : b.Round h e p d)
include g

theorem empty (he : e.legs d = ∅) :
    Count (dust h) (0.99*h) (b.fuel 0 d) :=
  (g.tender he).all

include hh

theorem single {i} (he : e.legs d = {i}) (a τ) :
    b.Glazed h (p a (τ,i)) 0 (b.fuel (haul a τ {i}) d) :=
  (g.note he a τ).mono (by unfold noteGain; split <;> positivity)

theorem thin {s} (he : e.legs d = s) (ht : Thin s) (a τ) :
    Count h 0 (b.fuel (haul a τ s) d) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [haul_empty]
    exact (g.empty he).weaken (by positivity) (by unfold dust; linarith)
  rcases ht.cases hne with ⟨i,rfl⟩ | hm
  · exact (g.single hh he a τ).count
  · exact g.middle he hm a τ

end Round

/-- Induction inputs. -/
structure Parade (b : Brazier r pin) (h : ℝ)
    (e : Pattern r pin) (p : Drums r) (d : MI σ) : Prop where
  hearth : Hearth h b.Λ b.vol b.g
  warm : b.Warm
  has : b.Has e d
  prev : ∀ c < d, b.Round h e p c

namespace Parade
variable (g : b.Parade h e p d)
include g
variable {s : Finset r.Legno} {i : r.Legno}

theorem pos : 0 < h := g.hearth.pos

theorem solid : b.Solid h := g.hearth.ground

theorem kindled : b.Kindled h d := ⟨g.hearth, g.warm, g.has.stock⟩

theorem mono {c} (hc : c ≤ d) : b.Parade h e p c :=
  ⟨g.hearth, g.warm, g.has.mono hc, fun _ hk => g.prev _ (hk.trans_le hc)⟩

omit g in
theorem proper (hp : e.legs d ≠ univ) {c} (hc : c ≤ d) :
    e.legs c ≠ univ :=
  fun he => hp (Subset.antisymm (subset_univ _) (he ▸ e.legs_mono hc))

theorem tender_prev (c) (hc : c < d) (hp : e.legs c ≠ univ) : b.Tender h c := by
  by_cases he : e.legs c = ∅
  · exact (g.prev _ hc).tender he
  exact tender_nil ((g.has.mono hc.le).fuel (fun h => he ((h.zero_iff hp).mp rfl)))

theorem tender (hp : e.legs d ≠ univ) (c) (hc : c < d) : b.Tender h c :=
  g.tender_prev _ hc (proper hp hc.le)

theorem bind (he : e.legs d = s) (hp : s ≠ univ) (a τ)
    {P : Jet → Prop} (h0 : P 0)
    (hprev : ∀ c < d, e.legs c = s → P (b.fuel (haul a τ s) c)) (c) (hc : c < d) :
    P (b.fuel (haul a τ s) c) := by
  by_cases he' : e.legs c = s
  · exact hprev _ hc he'
  · rw [(g.has.mono hc.le).fuel]
    · exact h0
    exact fun h => he' (h.sub_haul (he ▸ e.legs_mono hc.le) hp)

theorem thin (he : e.legs d = s) (ht : Thin s) (a τ) :
    ∀ c < d, Count h 0 (b.fuel (haul a τ s) c) :=
  g.bind he ht.proper _ _ .nil (fun _ hc eq => (g.prev _ hc).thin g.pos eq ht _ _)

theorem single (he : e.legs d = {i}) (a τ) :
    ∀ c < d, b.Glazed h (p a (τ,i)) 0 (b.fuel (haul a τ {i}) c) :=
  g.bind he (singleton_proper _) _ _ .zero (fun _ hc eq => (g.prev _ hc).single g.pos eq _ _)

theorem co (he : e.legs d = {i}ᶜ) (a τ) :
    ∀ c < d, b.Glazed h (-p a (τ,i)) (-1.05*h) (b.fuel (haul a τ {i}ᶜ) c) :=
  g.bind he (co_proper _) _ _ .zero (fun _ hc eq => (g.prev _ hc).co eq _ _)

variable [Theory] [Finite σ]

theorem pays_vertex {n} (q : Fin n → Charge r) {c u}
    (hc : c ≤ d) (hu : u ∈ splits c n)
    (hv : b.V (fun i => b.fuel (q i) (u i)) ≠ 0) (i) :
    Paid (e.legs (u i)) (q i) :=
  by_contra fun hn => hv (g.warm.V_nil i ((g.has.mono ((split_le hu i).trans hc)).fuel hn))

variable [MotionTheory]

theorem empty (he : e.legs d = ∅) : Price (1.97*h) (b.fire 0 d) := by
  rw [soft_eq, g.has.many_empty g.warm he, zero_add]
  exact g.kindled.low_zero (g.tender (by rw [he]; exact univ_nonempty.ne_empty.symm))

theorem many_single (he : e.legs d = {i}) (a τ) : b.many (haul a τ {i}) d = 0 :=
  g.has.many_small g.warm he (by simp) _ _

theorem many (he : e.legs d = s) (hp : s ≠ univ) (a τ) :
    Price (-2*h) (b.many (haul a τ s) d) := by
  apply Price.sum
  intro n hn
  apply g.warm.price_manyN
  intro q hq c hc u hu
  by_cases hv : b.V (fun i => b.fuel (q i) (u i)) = 0
  · rw [hv]; exact Price.zero
  have pay := g.pays_vertex q hc.le hu hv
  have chop := (g.has.fit.mono hc.le).chop (mem_splits.mp hu).1
  rw [hc.legs, he] at chop
  obtain ⟨hq, hm⟩ := mem_big.mp hq
  have hf := (chop.fork_iff_many hp pay).mpr hm
  rw [show -2*h = n*0 - 2*h by ring]
  refine g.solid.flat fun i => ?_
  rw [chop.proper pay hp (mem_tuples.mp hq).2 i]
  exact (g.prev _ ((split_lt hu (mem_Icc.mp hn).1 i).trans_le hc.le)).thin g.pos
    rfl (thin_of_ssub hp (chop.ssub_of_fork hf i)) _ _

/-! ## Full return -/

theorem low_full : Price (-2.11*h) (b.low 0 d) := by
  have hd : b.Solid (dust h) := g.hearth.base
  apply Price.sum
  intro n hn
  have h2 := (mem_Icc.mp hn).1
  rw [g.warm.lowN_zero]
  apply Price.sum
  intro u hu
  have ht := split_lt hu h2
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast h2
  by_cases hfull : ∃ j, e.legs (u j) = univ
  · obtain ⟨j,hj⟩ := hfull
    have hall := (g.has.fit.chop (mem_splits.mp hu).1).all hj
    exact (hd.special j ((g.prev _ (ht j)).full hj)
      (fun k ne => (g.prev _ (ht k)).empty (hall k ne))).mono (by
        unfold dust; nlinarith only [g.pos,hn'])
  · exact (hd.flat (fun j => (g.tender_prev _ (ht j) (fun e => hfull ⟨j,e⟩)).all)).mono (by
      unfold dust; nlinarith only [g.pos,hn'])

omit [MotionTheory] in
private theorem high (he : e.legs d = univ)
    {n} (hn : 2 ≤ n) {q} (hq : q ∈ b.big 0 n) {c u} (hc : Under pin c d) (hu : u ∈ splits c n)
    {v : ℝ} (hv : v ≤ -2.85*h)
    (hok : v ≤ -3.05*h ∨ 3 ≤ n ∨ ∀ k i, u k ≠ e.tick i) :
    Price v (b.V (fun i => b.fuel (q i) (u i))) := by
  by_cases hz : b.V (fun i => b.fuel (q i) (u i)) = 0
  · rw [hz]; exact Price.zero
  have chop := (g.has.fit.mono hc.le).chop (mem_splits.mp hu).1
  rw [hc.legs, he] at chop
  obtain ⟨hq,hm⟩ := mem_big.mp hq
  obtain ⟨a,τ,hhaul⟩ := chop.full (g.pays_vertex q hc.le hu hz) (mem_tuples.mp hq).2
  have hp := chop.proper_of_many (funext hhaul ▸ hm)
  have lt i := (split_lt hu hn i).trans_le hc.le
  have hpv i := g.prev _ (lt i)
  rw [funext hhaul]
  by_cases hall : ∀ i, Thin (e.legs (u i))
  · exact (g.solid.flat (fun i => (hpv i).thin g.pos rfl (hall i) a τ)).mono (by
      linarith only [g.pos,hv])
  obtain ⟨j,hj⟩ := not_forall.mp hall
  obtain ⟨i,hj⟩ := not_thin (hp j) hj
  obtain ⟨k,ne,hk,others⟩ := chop.comb hj

  let x (w) := b.fuel (haul a τ (e.legs (u w))) (u w)
  have cj : Count h (-1.05*h) (x j) := by dsimp [x]; rw [hj]; exact ((hpv j).co hj a τ).count
  have rest w (wj : w ≠ j) (wk : w ≠ k) : Count h (0.99*h) (x w) := by
    dsimp [x]
    rw [others w wj wk, haul_empty]
    exact ((hpv w).empty (others w wj wk)).weaken le_rfl g.hearth.dusty
  have cw w (wj : w ≠ j) : Count h 0 (x w) := by
    by_cases wh : w = k
    · rw [wh]
      dsimp [x]; rw [hk]
      exact ((hpv k).single g.pos hk a τ).count
    · exact (rest w wj wh).mono (by linarith only [g.pos])
  change Price v (b.V x)
  rcases hok with hv' | hn' | ht
  · exact (g.solid.special j cj cw).mono (by linarith only [hv'])
  · obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card
      (by rw [card_pair ne,card_univ,Fintype.card_fin]; exact hn' :
        ({k,j} : Finset (Fin n)).card < (univ : Finset (Fin n)).card)
    simp only [mem_insert,mem_singleton,not_or] at hw
    exact (g.solid.pair hw.2 (rest w hw.2 hw.1) cj
      (fun _ _ => cw _)).mono (by linarith only [hv,g.pos])
  · have he : u k pin ≠ 0 := by
      intro e'
      apply ht k i
      simpa only [hk,e',Pattern.tick] using (g.has.fit.mono (lt k).le).eq.symm
    have ck : Count h (0.20*h) (x k) := by
      dsimp [x]; rw [hk]
      simpa [noteGain,he] using ((hpv k).note hk a τ).count
    exact (g.solid.pair ne ck cj (fun _ _ => cw _)).mono (by linarith only [hv])

theorem price_fire (he : e.legs d = univ) : Price (-3.05*h) (b.fire 0 d) := by
  rw [soft_eq]
  refine Price.add (Price.sum ?_) (g.low_full.mono (by linarith only [g.pos]))
  intro n hn
  apply g.warm.price_manyN
  intro q hq c hc u hu
  exact g.high he (mem_Icc.mp hn).1 hq hc hu (by linarith only [g.pos]) (.inl le_rfl)

theorem quadratic (he : e.legs d = univ) :
    Price (-2.85*h) (b.fire 0 d - b.manyN 0 2 d) := by
  rw [soft_eq, Brazier.many, ← add_sum_erase _ _ (show 2 ∈ b.range from mem_Icc.mpr ⟨le_rfl,g.warm.two⟩),
    add_assoc, add_sub_cancel_left]
  refine Price.add (Price.sum ?_) (g.low_full.mono (by linarith only [g.pos]))
  intro n hn
  obtain ⟨ne,hn⟩ := mem_erase.mp hn
  have nt := (mem_Icc.mp hn).1
  apply g.warm.price_manyN
  intro q hq c hc u hu
  exact g.high he nt hq hc hu le_rfl (.inr (.inl (by omega)))

end Parade

/-! ## Extracting all singleton pairs -/

/-- Sum of paired charges on an ordered split. -/
def pairPot (b : Brazier r pin) (c c' : MI σ) :=
  ∑ w ∈ b.duo, b.couple w (-w) c c'

theorem Warm.pairPot_symm [Theory] (h : b.Warm) (c c') :
    b.pairPot c c' = b.pairPot c' c :=
  sum_nbij' _ _ (fun _ hw => b.duo_neg hw) (fun _ hw => b.duo_neg hw)
    (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun w _ => by rw [neg_neg,h.couple_symm])

section Extraction

private def tailSum (b : Brazier r pin) (e : Pattern r pin) (n : ℕ) :=
  ∑ i, b.pairPot (e.tick i) (e.tail i n)

variable [Finite σ]

private theorem tailSum_eq (hd : e.Fits d) (he : e.legs d = univ)
    [DecidablePred (fun c => c ∈ Set.range e.tick)] :
    tailSum b e (d pin) =
      ∑ u ∈ splits d 2, if u 0 ∈ Set.range e.tick then b.pairPot (u 0) (u 1) else 0 := by
  rw [← sum_filter]
  apply sum_nbij (fun i => ![e.tick i, e.tail i (d pin)])
  · intro i _
    exact mem_filter.mpr ⟨splits_two.mpr ⟨hd.tick_tail i he,e.tick_ne _,e.tail_ne _ _⟩,i,rfl⟩
  · intro i _ j _ eqn
    exact e.tick_inj (congrFun eqn 0)
  · intro u hu
    obtain ⟨hu,i,eqn⟩ := mem_filter.mp hu
    refine ⟨i,mem_univ _,funext (Fin.forall_fin_two.mpr ⟨eqn,?_⟩)⟩
    exact add_left_cancel ((hd.tick_tail i he).trans (eqn ▸ (splits_two.mp hu).1.symm))
  · exact fun _ _ => rfl

variable [Theory] [MotionTheory]

private theorem Parade.extract (g : b.Parade h e p d) (he : e.legs d = univ) :
    Price (-2.85*h) (b.manyN 0 2 d - (2:KC) • tailSum b e (d pin)) := by
  classical
  rw [g.warm.many_two_zero]
  let f (x y : MI σ) := if x ∈ Set.range e.tick then b.pairPot x y else 0
  have hs : ∑ u ∈ splits d 2, f (u 0) (u 1) = _ := (tailSum_eq (b := b) g.has.fit he).symm
  have hs' := (sum_splits_swap f d).symm.trans hs
  rw [two_smul, ← congrArg₂ (·+·) hs hs', ← sum_add_distrib, ← sum_sub_distrib]
  refine Price.sum fun u hu => ?_
  change Price _ (b.pairPot (u 0) (u 1) - _)
  dsimp only [f]
  rw [g.warm.pairPot_symm (u 1)]
  split <;> split
  · rename_i h0 h1
    obtain ⟨i,hi⟩ := h0
    obtain ⟨j,hj⟩ := h1
    have tail : e.tail i (d pin) = u 1 :=
      add_left_cancel ((g.has.fit.tick_tail i he).trans (by rw [hi,(splits_two.mp hu).1]))
    exact (co_not_thin i (by rw [← e.legs_tail i (d pin), tail, ← hj, e.legs_tick]
                             exact thin_singleton j)).elim
  · simp
  · simp
  · rename_i h0 h1
    rw [add_zero,sub_zero]
    refine Price.sum fun w hw => ?_
    rw [show b.couple w (-w) (u 0) (u 1) =
      b.V (fun i => b.fuel (![w,-w] i) (u i)) from (b.couple_vec ![w,-w] u).symm]
    exact g.high (q := ![w,-w]) he le_rfl (b.big_zero_two.mpr ⟨hw,rfl⟩) .refl hu le_rfl
      (.inr (.inr (Fin.forall_fin_two.mpr
        ⟨fun i e => h0 ⟨i,e.symm⟩, fun i e => h1 ⟨i,e.symm⟩⟩)))

end Extraction

end Brazier

theorem Paid.single {i : r.Legno} {w} (h : Paid {i} w) : ∃ a τ, w = haul a τ {i} := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨a,τ,he⟩ := hu.one (mem_singleton_self i)
  have g : u = run a τ {i} := charge_ext fun j => by
    by_cases ne : j = i
    · rw [ne,col_run,ite_eq_left (mem_singleton_self _),he]
    · have nh : j ∉ ({i} : Finset _) := by simp [ne]
      rw [col_run,ite_eq_right nh,hu.nil nh]
  exact ⟨a,τ,by rw [g,haul]⟩

abbrev stick (a : Bool) (l : r.Leaf) := haul a l.1 {l.2}

theorem stick_ne (a : Bool) (l : r.Leaf) : stick a l ≠ 0 :=
  haul_ne _ _ (singleton_proper _) (singleton_ne_empty _)

def peg : (Bool × r.Leaf) ↪ (r.Legno × Charge r) where
  toFun x := (x.2.2, stick x.1 x.2)
  inj' := by
    rintro ⟨a,τ,i⟩ ⟨a',τ',j⟩ h
    obtain ⟨rfl,he⟩ := Prod.mk.inj h
    obtain ⟨rfl,rfl⟩ := haul_unique (singleton_proper _) (singleton_nonempty _) he
    rfl

namespace Brazier

def clap (b : Brazier r pin) (e : Pattern r pin) (n : ℕ) (a : Bool) (l : r.Leaf) :=
  b.couple (stick a l) (-stick a l) (e.tick l.2) (e.tail l.2 n)

def Heard (b : Brazier r pin) (t : Finset r.Leaf) : Prop :=
  ∀ a l, stick a l ∈ b.table → l ∈ t

variable {b : Brazier r pin} {h : ℝ} {d : MI σ} {e : Pattern r pin} {p : Drums r} {t : Finset r.Leaf}

private theorem Parade.tailSum [Theory] (g : b.Parade h e p d) (he : e.legs d = univ)
    (ht : b.Heard t) :
    tailSum b e (d pin) = ∑ a, ∑ l ∈ t, b.clap e (d pin) a l := by
  let f (x : r.Legno × Charge r) := b.couple x.2 (-x.2) (e.tick x.1) (e.tail x.1 (d pin))
  let u := (univ : Finset r.Legno) ×ˢ b.duo
  let v := ((univ : Finset Bool) ×ˢ t).map peg
  have cover (x) (hx : f x ≠ 0) : x ∈ u ∧ x ∈ v := by
    obtain ⟨i,w⟩ := x
    have h1 := g.has.mono (g.has.fit.tick_lt i he).le
    have h2 := g.has.mono (g.has.fit.tail_lt i he).le
    have hp : Paid {i} w := by
      rw [← e.legs_tick i]
      exact by_contra fun hn => hx (g.warm.V_nil 0 (h1.fuel hn))
    have hw : w ∈ b.table := by_contra fun hn => hx (g.warm.V_nil 0 (h1.stock.fuel hn))
    have hw' : -w ∈ b.table := by_contra fun hn => hx (g.warm.V_nil 1 (h2.stock.fuel hn))
    obtain ⟨a,τ,rfl⟩ := hp.single
    exact ⟨mem_product.mpr ⟨mem_univ _, b.mem_duo.mpr ⟨hw,stick_ne a (τ,i),hw'⟩⟩,
      mem_map.mpr ⟨(a,τ,i),mem_product.mpr ⟨mem_univ _,ht _ _ hw⟩,rfl⟩⟩
  calc
    _ = ∑ x ∈ u, f x := (sum_product ..).symm
    _ = ∑ᶠ x, f x := (finsum_eq_sum_of_support_subset f (fun x hx => (cover x hx).1)).symm
    _ = ∑ x ∈ v, f x := finsum_eq_sum_of_support_subset f (fun x hx => (cover x hx).2)
    _ = _ := by unfold v; rw [sum_map,sum_product]; rfl

theorem Parade.faces [Theory] [MotionTheory] [Finite σ] (g : b.Parade h e p d)
    (he : e.legs d = univ) (ht : b.Heard t) :
    Price (-2.85*h)
      (b.fire 0 d - ∑ a, ∑ l ∈ t, (2:KC) • b.clap e (d pin) a l) := by
  simp only [← smul_sum, ← g.tailSum he ht]
  rw [← sub_add_sub_cancel (b.fire _ _) (b.manyN 0 2 d)]
  exact (g.quadratic he).add (g.extract he)

end Brazier

/-! ## Opposite wave pressure -/

open scoped Matrix

section
variable {g : KM} {p : Tree.V KC}

theorem square_neg (g : KM) (p : Tree.V KC) : Tree.sq g (-p) = Tree.sq g p := by
  simp [Tree.sq, Tree.dot, Matrix.mulVec_neg]

theorem flip_polar {a} (ha : Tree.Polar g p a) : Tree.Polar g (-p) a where
  null := by rw [square_neg,ha.null]
  symm := ha.symm
  transverse := by rw [Matrix.mulVec_neg, Matrix.mulVec_neg, ha.transverse, neg_zero]
  trace := ha.trace

def shaft (g : KM) (p : Tree.V KC) :=
  Matrix.vecMulVec (g⁻¹ *ᵥ p) (g⁻¹ *ᵥ p)

theorem price_shaft (hi : Price 0 g⁻¹) {h : ℝ} (hp : Price (-h) p) :
    Price (-2*h) (shaft g p) := by
  have hk := hi.mulVec hp
  exact fun i j => ((hk.apply i).mul (hk.apply j)).mono (by linarith)

theorem price_energy_sub (hi : Price 0 g⁻¹) {x y x' y' : KM} {r s t : ℝ}
    (hy : Price s y) (hx' : Price r x')
    (hxx : Price (r+t) (x-x')) (hyy : Price (s+t) (y-y')) :
    Price (r+s+t) (energy g x y - energy g x' y') := by
  rw [← sub_add_sub_cancel _ (energy g x' y)]
  unfold energy
  rw [← EE.sub_pair,← EE.raise_sub,← EE.pair_sub]
  exact ((price_energy hi hxx hy).mono (by linarith)).add
    ((price_energy hi hx' hyy).mono (by linarith))

end

namespace Brazier

variable {b : Brazier r pin} {h : ℝ}

theorem opposite [MotionTheory] (hg : Hearth h b.Λ b.vol b.g)
    {p : Tree.V KC} (hp : Price (-h) p) (hn : Tree.sq b.g.1 p = 0)
    {x y : Jet} {u v : ℝ}
    (hx : b.Glazed h p u x) (hy : b.Glazed h (-p) v y) :
    Price (u+v-1.62*h)
      ((2:KC) • b.V ![x,y] - b.vol • ((-energy b.g.1 x.1 y.1) • shaft b.g.1 p)) := by
  obtain ⟨a, ha, ha', hxa⟩ := hx.choose hg.pos hp hn
  obtain ⟨c, hc, hc', hyc⟩ := hy.choose hg.pos hp.neg (by rw [square_neg,hn])
  have hc₁ : Tree.Polar b.g.1 p c := by simpa using flip_polar hc
  have he := hg.two (by linarith only [hg.pos]) hx.count hy.count
    (count_plane hp ha') (count_plane hp.neg hc') hxa hyc
  rw [← sub_add_sub_cancel _ (b.vol • ((-energy b.g.1 a c) • shaft b.g.1 p))]
  refine Price.add ?_ ?_
  · rw [shaft, ← flat_opposite hg.base.metric ha hc₁, smul_comm b.vol, ← smul_sub]
    exact price_twice (he.mono (by linarith))
  rw [← smul_sub, ← sub_smul, neg_sub_neg]
  exact (hg.vol.smul ((price_energy_sub hg.inv hy.count.zero ha' hxa.zero hyc.zero).smul
    (price_shaft hg.inv hp))).mono (by linarith)

/-- Full opposite pressure coefficient, before volume. -/
def pound (b : Brazier r pin) (e : Pattern r pin) (n : ℕ) (a : Bool) (l : r.Leaf) :=
  -energy b.g.1 (b.fuel (stick a l) (e.tick l.2)).1
    (b.fuel (-stick a l) (e.tail l.2 n)).1

variable {d : MI σ} {e : Pattern r pin} {p : Drums r} {t : Finset r.Leaf}

/-- Full-leg stress. -/
theorem Parade.pressure [Theory] [MotionTheory] [Finite σ] (g : b.Parade h e p d)
    (he : e.legs d = univ) (ht : b.Heard t)
    (hp : ∀ a, ∀ l ∈ t, Price (-h) (p a l))
    (hn : ∀ a, ∀ l ∈ t, Tree.sq b.g.1 (p a l) = 0) :
    Price (-2.85*h) (b.fire 0 d -
      b.vol • ∑ a, ∑ l ∈ t, b.pound e (d pin) a l • shaft b.g.1 (p a l)) := by
  rw [← sub_add_sub_cancel _ (∑ a, ∑ l ∈ t, (2:KC) • b.clap e (d pin) a l)]
  apply (g.faces he ht).add
  simp only [smul_sum,← sum_sub_distrib]
  refine Price.sum fun a _ => Price.sum fun (τ,i) hi => ?_
  have hx := (g.prev _ (g.has.fit.tick_lt i he)).single g.pos (e.legs_tick i) a τ
  have hy := (g.prev _ (g.has.fit.tail_lt i he)).co (e.legs_tail ..) a τ
  rw [haul_compl] at hy
  exact (opposite g.hearth (hp _ _ hi) (hn _ _ hi) hx hy).mono (by linarith only [g.pos])

end Brazier

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress
