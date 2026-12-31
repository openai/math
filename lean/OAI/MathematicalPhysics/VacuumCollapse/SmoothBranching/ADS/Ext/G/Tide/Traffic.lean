module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide.FlatCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Linear family bookkeeping

For the gauge construction it is useful to prove propositions not
about one input vector, but about a family indexed by all the inputs we
will want. To obtain linearity of the output we thread any given ternary
addition relations through; similarly we thread joint liftability
along paths in the indexing set.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Screen AxK
open Screen.SS hiding D
open scoped Matrix

variable {I : Type}

/-- Index protocol for linear families, including a reference price to
track uniform bounds along paths. -/
structure Traffic (I : Type) where
  rate : I → ℝ
  sum : I → I → I → Prop
  path {B R : Type} [Reps B R] : Set B → (B → I) → Prop
  bound {B R : Type} [Reps B R] {t : Set B} {b : B → I} :
    path t b → ∃ q, ∀ x ∈ t, q ≤ rate (b x)

section

variable {E E' : Type} [Reps E E']

/-- A family of values satisfies the protocol. -/
structure Sent [Add E] (τ : Traffic I) (x : I → E) : Prop where
  plus {i j l} : τ.sum i j l → x i = x j + x l
  lifts {B R : Type} [Reps B R] {t : Set B} {b : B → I} :
    τ.path t b → LiftsOn (fun y => x (b y)) t

variable [Zoom]

/-- A family of fields satisfies the protocol. -/
structure Travels [Add E] (τ : Traffic I) (s : Set X4) (f : I → X4 → E) : Prop where
  plus {i j l} : τ.sum i j l → Set.EqOn (f i) (f j + f l) s
  lifts {B R : Type} [Reps B R] {t : Set B} {b : B → I} :
    τ.path t b → LiftsOn (fun z : B × X4 => f (b z.1) z.2) (t ×ˢ s)

variable {τ : Traffic I} {s : Set X4} {f g : I → X4 → E}

section
variable [Add E]

lemma Travels.congr (hf : Travels τ s f) (h : ∀ i, Set.EqOn (f i) (g i) s) :
    Travels τ s g where
  plus ha x hx := by
    rw [Pi.add_apply, ← h _ hx, ← h _ hx, ← h _ hx]
    exact hf.plus ha hx
  lifts hb := (hf.lifts hb).congr fun _ hz => h _ hz.2

lemma Travels.mono (hf : Travels τ s f) {s' : Set X4} (h : s' ⊆ s) : Travels τ s' f where
  plus ha := (hf.plus ha).mono h
  lifts hb := (hf.lifts hb).mono fun _ hz => ⟨hz.1, h hz.2⟩

lemma Travels.value (hf : Travels τ s f) {x : X4} (hx : x ∈ s) :
    Sent τ (fun i => f i x) where
  plus ha := hf.plus ha hx
  lifts hb := (hf.lifts hb).comp (.pair .id (.const x)) fun _ hy => ⟨hy, hx⟩

lemma Sent.field {a : I → E} (ha : Sent τ a) :
    Travels τ s (fun i _ => a i) where
  plus h _ _ := ha.plus h
  lifts hb := (ha.lifts hb).comp (.fst .id) fun _ hz => hz.1

namespace Travels

variable {α β : Type}

lemma eval {f : I → X4 → α → E} (hf : Travels τ s f) (a : α) :
    Travels τ s (fun i x => f i x a) where
  plus ha _ hx := congrFun (hf.plus ha hx) a
  lifts hb := (hf.lifts hb).apply a

lemma pi {f : I → X4 → α → E} (h : ∀ a, Travels τ s (fun i x => f i x a)) :
    Travels τ s f where
  plus ha _ hx := funext fun a => (h a).plus ha hx
  lifts hb := .pi fun a => (h a).lifts hb

lemma entry {f : I → X4 → Matrix α β E} (hf : Travels τ s f) (a : α) (b : β) :
    Travels τ s (fun i x => f i x a b) where
  plus ha _ hx := Matrix.ext_iff.mpr (hf.plus ha hx) a b
  lifts hb := (hf.lifts hb).entry a b

lemma matrix {f : I → X4 → Matrix α β E} (h : ∀ a b, Travels τ s (fun i x => f i x a b)) :
    Travels τ s f where
  plus ha _ hx := Matrix.ext fun a b => (h a b).plus ha hx
  lifts hb := .matrix fun a b => (h a b).lifts hb

end Travels

end

variable [AddCommGroup E]

namespace Travels

lemma zero : Travels τ s (fun _ _ => (0 : E)) where
  plus _ _ _ := (add_zero _).symm
  lifts _ := .const _

section
variable [AddCommGroup E'] [RepsGroup E E']

lemma sub (hf : Travels τ s f) (hg : Travels τ s g) :
    Travels τ s (fun i x => f i x - g i x) where
  plus ha _ hx := (congrArg₂ (· - ·) (hf.plus ha hx) (hg.plus ha hx)).trans (add_sub_add_comm ..)
  lifts hb := (hf.lifts hb).sub (hg.lifts hb)

lemma add (hf : Travels τ s f) (hg : Travels τ s g) :
    Travels τ s (fun i x => f i x + g i x) where
  plus ha _ hx := (congrArg₂ (· + ·) (hf.plus ha hx) (hg.plus ha hx)).trans (add_add_add_comm ..)
  lifts hb := (hf.lifts hb).add (hg.lifts hb)

lemma sum {α : Type} {t : Finset α} {g : I → X4 → α → E}
    (hg : ∀ a ∈ t, Travels τ s (fun i x => g i x a)) :
    Travels τ s (fun i x => ∑ a ∈ t, g i x a) where
  plus ha x hx := by
    rw [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a ha' => (hg a ha').plus ha hx
  lifts hb := .sum fun a ha => (hg a ha).lifts hb

end

lemma smul [Module K E] [SMul ℝ E'] [RepsSMul K ℝ E E']
    {a : X4 → K} (hf : Travels τ s f) (ha : LiftsOn a s) :
    Travels τ s (fun i x => a x • f i x) where
  plus h x hx := (congrArg (a x • ·) (hf.plus h hx)).trans (smul_add ..)
  lifts hb := (ha.comp (.snd .id) fun _ hz => hz.2).smul (hf.lifts hb)

end Travels

end

/-! ## Annular differentiation -/

variable [Zoom] {τ : Traffic I}

lemma lift_srad : Lifts srad := by
  unfold srad dotProduct
  exact .sqrt (.sum fun i _ => .mul (.apply .id i.succ) (.apply .id i.succ))

section

open Cal

variable {w : ℝ} {s : Set X4}

private def step (w : ℝ) (x : X4) : K :=
  mon (w + 1) * min 1 (srad x)

private lemma step_ok {x : X4} (hw : 0 ≤ w) (hx : 0 < srad x) :
    ∃ d : ℝ, 0 < d ∧ ExactPrice d (step w x) ∧ disc d x ⊆ discAF w x := by
  obtain ⟨p, hp⟩ := exists_exact hx.ne'
  have hm : 0 < min 1 (srad x) := lt_min one_pos hx
  obtain ⟨q, hq⟩ := exists_exact hm.ne'
  have q0 : 0 ≤ q := hq.price_iff.mp (Price.one.of_le hm.le (min_le_left ..))
  have pq : p ≤ q := hq.price_iff.mp (hp.price.of_le hm.le (min_le_right ..))
  refine ⟨w + 1 + q, add_pos_of_pos_of_nonneg (by positivity) q0,
    (ExactPrice.mon _).mul hq, ?_⟩
  exact fun y hy => (hp.inv.price.smul_high hy).mono (by linarith)

lemma Travels.diff [Cal.ZoomTheory] [TransferTheory] [FilterTheory]
    {f : I → F4} (hf : Travels τ s f) (hw : 0 ≤ w)
    (hs : ∀ x ∈ s, 0 < srad x)
    (hdisc : ∀ x ∈ s, discAF w x ⊆ s)
    (hd : ∀ i, ∀ x ∈ s, Hol (f i) (discAF w x))
    (a : I4) : Travels τ s (fun i => D a (f i)) where
  plus {i j l} ha x hx := by
    obtain ⟨d, _, _, sub⟩ := step_ok hw (hs x hx)
    have hn i : nice (f i) x := ⟨d, (hd i x hx).mono sub⟩
    refine (D_congr (hn i) ?_ a).trans (D_add (hn j) (hn l) a)
    exact (disc_mem_nhdsZ d).mono fun _ hy => hf.plus ha (hdisc x hx (sub hy))
  lifts {B R} _ {t b} hb := by
    obtain ⟨g, hg⟩ := hf.lifts hb
    have hl : Lifts (step w) := (.mul (.const _) (.min (.const _) lift_srad))
    obtain ⟨σ, hσ⟩ := hl
    refine ⟨fun z => Render.difZ (σ z.2) (fun y => g (z.1,y)) z.2
      (rep (Pi.single a 1 : X4)), ?_⟩
    intro z hz z' hz'
    obtain ⟨d, d0, e, sub⟩ := step_ok hw (hs _ hz.2)
    have hm : ModelsOn (f (b z.1)) (fun y => g (z'.1,y)) (disc d z.2) :=
      fun y hy _ h => @hg (z.1,y) ⟨hz.1, hdisc _ hz.2 (sub hy)⟩ _ (hz'.1.pair h)
    exact hm.render_difZ ((hd _ _ hz.2).mono sub) (hσ trivial hz'.2)
      e d0 le_rfl hz'.2 (.rep _)

end

/-! ## Turning a family construction into a linear operation -/

/-- An additive map liftable on bounded sets is K-linear. -/
lemma cauchy [IntegrationTheory] {E E' : Type}
    [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    [Reps E E'] [AddCommGroup E'] [Module ℝ E'] [RepsCart E E']
    (f : K → E) (hf : ∀ p, LiftsOn f {t | Price p t})
    (ha : ∀ t u, f (t + u) = f t + f u)
    (c : K) : f c = c • f 1 := by
  let F (t) := integralZ (boxZ 0 t) f
  suffices h : ∀ a b, F (b + a) = F a + (F b + b • f a) by
    have e := h c 1
    rw [add_comm 1, h 1 c, add_left_comm, one_smul] at e
    exact (add_left_cancel (add_left_cancel e)).symm
  intro a b
  have lift : LiftsOn f (Set.uIcc 0 a ∪ Set.uIcc a (b + a)) := by
    obtain ⟨p, hp⟩ := exists_price (a, b + a)
    have seg {x y z : K} (hx : Price p x) (hy : Price p y) (hz : z ∈ Set.uIcc x y) :
        Price p z := by
      have ez : |z| ≤ max |x| |y| := by
        rcases Set.mem_uIcc.mp hz with h | h
        · exact abs_le_max_abs_abs h.1 h.2
        · rw [max_comm]; exact abs_le_max_abs_abs h.1 h.2
      rcases le_total |x| |y| with h | h
      · exact hy.of_abs_le (ez.trans (max_le h le_rfl))
      · exact hx.of_abs_le (ez.trans (max_le le_rfl h))
    exact (hf p).mono (Set.union_subset (fun _ => seg .zero hp.1) (fun _ => seg hp.1 hp.2))
  have lift' : LiftsOn f (boxZ (0 + a) (b + a)).set := by
    rw [zero_add, boxZ_set_k]
    exact lift.mono Set.subset_union_right
  have e := boxZ_translate lift'
  rw [zero_add] at e
  simp only [ha] at e
  unfold F
  rw [← boxZ_add_k lift, ← e, integralZ_add, integralZ_const, boxZ_mass_k, sub_zero]

/-- Conditions on the input domain for an operator on the second-order
fields. -/
structure Space (w : ℝ) (dom : Ten → Prop) : Prop where
  add {h h'} : dom h → dom h' → dom (h+h')
  smul {h} : dom h → ∀ c : K, dom (c • h)
  floor {h} : dom h → ∃ q, BoundAF w 0 (-2) q h
  lift {h} : dom h → LiftsOn h (extAF w)

/-- An operation respects addition and lifting. -/
structure Friendly (w : ℝ) (dom : Ten → Prop) (F : Ten → Vec) : Prop where
  add {h h' h''} : dom h → dom h' → dom h'' →
    Set.EqOn h (h' + h'') (extAF w) → Set.EqOn (F h) (F h' + F h'') (extAF w)
  lifts {B R : Type} [Reps B R] {t : Set B} {h : B → Ten} {q} :
    (∀ y ∈ t, dom (h y)) → (∀ y ∈ t, BoundAF w 0 (-2) q (h y)) →
    LiftsOn (Function.uncurry h) (t ×ˢ extAF w) →
    LiftsOn (Function.uncurry (fun y => F (h y))) (t ×ˢ extAF w)

variable {w : ℝ} {dom : Ten → Prop}

namespace Space

lemma zero (hs : Space w dom) {h} (hh : dom h) : dom 0 := zero_smul K h ▸ hs.smul hh 0

private structure Sample (w : ℝ) (dom : Ten → Prop) where
  f : Ten
  q : ℝ
  mem : dom f
  bound : BoundAF w 0 (-2) q f

private def all (w : ℝ) (dom : Ten → Prop) : Traffic (Sample w dom) where
  rate := Sample.q
  sum i j l := Set.EqOn i.f (j.f + l.f) (extAF w)
  path t b :=
    LiftsOn (fun z => (b z.1).f z.2) (t ×ˢ extAF w) ∧ ∃ q, ∀ y ∈ t, q ≤ (b y).q
  bound h := h.2

/-- Going from families to a single operator. The last clause expresses
that any price in the bound can be used, up to equality on the exterior. -/
theorem operator (hs : Space w dom) (Spec : Ten → ℝ → Vec → Prop)
    (solve : ∀ {I : Type} (τ : Traffic I) (h : I → Ten),
      (∀ i, dom (h i)) → (∀ i, BoundAF w 0 (-2) (τ.rate i) (h i)) →
      Travels τ (extAF w) h →
      ∃ X : I → Vec, Travels τ (extAF w) X ∧ ∀ i, Spec (h i) (τ.rate i) (X i)) :
    ∃ F, Friendly w dom F ∧
      (∀ h, dom h → ∃ q, Spec h q (F h)) ∧
      ∀ h q, dom h → BoundAF w 0 (-2) q h →
        ∃ X, Spec h q X ∧ Set.EqOn X (F h) (extAF w) := by
  classical
  obtain ⟨X, hx, hspec⟩ := solve (all w dom) Sample.f Sample.mem Sample.bound
    ⟨fun ha => ha, fun hb => hb.1⟩
  let sample (h : Ten) (hh : dom h) : Sample w dom :=
    ⟨h, _, hh, (hs.floor hh).choose_spec⟩
  let F (h : Ten) := if hh : dom h then X (sample h hh) else 0
  have pick {h} (hh : dom h) : F h = X (sample h hh) := dite_eq_left hh
  have uniq (i : Sample w dom) : Set.EqOn (X i) (F i.f) (extAF w) := by
    rw [pick i.mem]
    let z := sample 0 (hs.zero i.mem)
    have e : Set.EqOn i.f (i.f + 0) (extAF w) := by rw [add_zero]; intro; intros; rfl
    exact (hx.plus (i := i) (j := i) (l := z) e).trans
      (hx.plus (i := sample _ i.mem) (j := i) (l := z) e).symm
  refine ⟨F, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h h' h'' hh hh' hh'' he
    rw [pick hh, pick hh', pick hh'']
    exact hx.plus he
  · intro B R _ t h q hm hq hl
    rcases Set.eq_empty_or_nonempty t with e | ⟨y₀, hy₀⟩
    · subst t
      exact (LiftsOn.const (0 : X4)).congr fun _ hz => hz.1.elim
    let build (y) (hy : y ∈ t) : Sample w dom := ⟨h y, q, hm y hy, hq y hy⟩
    let b (y) := if hy : y ∈ t then build y hy else build y₀ hy₀
    have hp : (all w dom).path t b := by
      refine ⟨hl.congr ?_, q, ?_⟩
      · intro z hz; simp only [b, dite_eq_left hz.1]; rfl
      · intro y hy; simp only [b, dite_eq_left hy]; exact le_rfl
    apply (hx.lifts hp).congr
    intro z hz
    simp only [b, dite_eq_left hz.1]
    exact uniq _ hz.2
  · intro h hm; rw [pick hm]; exact ⟨_, hspec (sample h hm)⟩
  · exact fun h q hm hq => ⟨_, hspec ⟨_, _, hm, hq⟩, uniq _⟩

end Space

private structure Probe (w : ℝ) where
  x : X4
  s : ℝ
  ext : x ∈ extAF w
  price : ExactPrice (-s) (srad x)

private def Probe.read (z : Probe w) : Ten →ₗ[K] T4 where
  toFun h := mon (2 * z.s) • h z.x
  map_add' _ _ := smul_add ..
  map_smul' c h := smul_comm (mon _) c (h z.x)

private lemma all_probe {h : Ten} {p} :
    (∀ z : Probe w, Price p (z.read h)) ↔ BoundAF w 0 (-2) p h := by
  constructor
  · intro hz x hx s hs n hn v _
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
    have H : Price p (mon (2*s) • h x) := hz ⟨x, s, hx, hs⟩
    have H' := (ExactPrice.mon (2*s)).inv.price.smul H
    rw [inv_smul_smul₀ (ExactPrice.mon _).ne_zero] at H'
    rw [iterZ_zero]
    exact H'.mono (by push_cast; linarith)
  · intro hh z
    have H := hh z.x z.ext z.s z.price 0 le_rfl 0 Price.zero
    rw [iterZ_zero] at H
    change Price p (mon (2*z.s) • h z.x)
    exact ((Price.mon _).smul H).mono (by push_cast; linarith)

namespace Friendly

variable {F : Ten → Vec} {h g : Ten}

lemma map_add (hf : Friendly w dom F) (hs : Space w dom)
    (hh : dom h) (hg : dom g) :
    Set.EqOn (F (h + g)) (F h + F g) (extAF w) :=
  hf.add (hs.add hh hg) hh hg fun _ _ => rfl

lemma congr (hf : Friendly w dom F) (hs : Space w dom)
    (hh : dom h) (hg : dom g) (e : Set.EqOn h g (extAF w)) :
    Set.EqOn (F h) (F g) (extAF w) := by
  have E := hf.add hh hg (hs.zero hg) (by rwa [add_zero])
  have H := hf.map_add hs hg (hs.zero hg)
  rw [add_zero] at H
  exact E.trans H.symm

variable [IntegrationTheory]

lemma map_smul (hf : Friendly w dom F) (hs : Space w dom)
    (hh : dom h) (c : K) : Set.EqOn (F (c • h)) (c • F h) (extAF w) := by
  intro x hx
  rw [Pi.smul_apply]
  have plus (t u : K) := hf.map_add hs (hs.smul hh t) (hs.smul hh u) hx
  rw [show F (c • h) x = c • F ((1:K) • h) x from ?_, one_smul]
  apply cauchy (fun t : K => F (t • h) x) _ (fun t u => by rw [add_smul]; exact plus t u)
  intro p
  obtain ⟨q,hq⟩ := hs.floor hh
  have l := hf.lifts (t := {t | Price p t}) (q := p + q) (fun t _ => hs.smul hh t)
  refine (l ?_ ?_).comp (.pair .id (.const x)) fun _ hy => ⟨hy, hx⟩
  · intro t ht
    refine all_probe.mp fun z => ?_
    rw [_root_.map_smul]
    exact Price.smul ht (all_probe.mpr hq z)
  · exact (.smul (.fst .id) ((hs.lift hh).comp (.snd .id) fun _ hz => hz.2))

lemma subtract (hf : Friendly w dom F) (hs : Space w dom)
    (hh : dom h) (hg : dom g) (c : K) :
    dom (h - c • g) ∧ Set.EqOn (F (h - c • g)) (F h - c • F g) (extAF w) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, ← neg_smul]
  have hd := hs.smul hg (-c)
  refine ⟨hs.add hh hd, fun x hx => (hf.map_add hs hh hd hx).trans ?_⟩
  exact congrArg (F h x + ·) (hf.map_smul hs hg _ hx)

/-- Provided continuity with respect to the input's bound, paths of
arcs are preserved. No joint liftability on these paths is needed. -/
lemma arc [ArcTheory] (hf : Friendly w dom F) (hs : Space w dom)
    {x} (hx : x ∈ extAF w)
    (cont : ∀ p, ∃ q, ∀ h, dom h → BoundAF w 0 (-2) q h → Price p (F h x))
    (h : K → Ten) (hh : ∀ t ∈ delta, dom (h t))
    (ha : ∀ y ∈ extAF w, Arc (fun t => h t y)) :
    Arc (fun t => F (h t) x) := by
  apply arc_of_linear (f := fun z : Probe w => fun t => z.read (h t))
  · exact fun z => .smul (.const _) (ha _ z.ext)
  · intro t ht
    obtain ⟨q,hq⟩ := hs.floor (hh t ht)
    exact ⟨q, all_probe.mpr hq⟩
  intro p
  obtain ⟨q,hq⟩ := cont p
  refine ⟨q, fun n t u c ht hu _ hprice => ?_⟩
  have lin (s : Finset (Fin n)) :
      let v := h t - ∑ i ∈ s, c i • h (u i)
      dom v ∧ F v x = F (h t) x - ∑ i ∈ s, c i • F (h (u i)) x := by
    dsimp only
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, sub_zero]; exact ⟨hh t ht, trivial⟩
    | @insert i s hi ih =>
      obtain ⟨hd,e⟩ := hf.subtract hs ih.1 (hh _ (hu i)) (c i)
      simp only [Finset.sum_insert hi, ← sub_sub, sub_right_comm _ (c i • _)]
      exact ⟨hd, (e hx).trans (congrArg (· - _) ih.2)⟩
  rw [← (lin _).2]
  refine hq _ (lin _).1 (all_probe.mp fun z => ?_)
  simp only [map_sub, map_sum, _root_.map_smul]
  exact hprice z

end Friendly

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide
