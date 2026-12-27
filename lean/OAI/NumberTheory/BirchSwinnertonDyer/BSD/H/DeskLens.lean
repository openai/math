module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Stock.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Output
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.LensPrice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FactorPrice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Cap

/-!
# The desk lens

Using BN centers on Stocks. Local through-cost equals local increment.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I : Type}

/-- Indexing set for the low-temperature, large-scale limit. -/
abbrev DeskIx := Scales × Temp

def DeskZoom : Zoom DeskIx := uZoom.product Scales.lex

@[simp] lemma DeskZoom.t_eq (i : DeskIx) : DeskZoom.t i = i.2 := rfl

lemma DeskZoom.eventually {p : DeskIx → Prop} :
    (∀ᶠ i in DeskZoom.ul, p i) ↔
    ∀ᶠ s in (Scales.lex : Filter Scales), ∀ᶠ t in (uTemp : Filter Temp), p (s,t) :=
  Iff.rfl

lemma DeskZoom.tendsto_scales : Tendsto Prod.fst DeskZoom.ul Scales.lex :=
  fun _ h => DeskZoom.eventually.mpr ((eventually_mem_set.mpr h).mono fun _ h => .of_forall fun _ => h)

namespace Submean

variable (u : Submean F)

def ensemble (t : Temp) : Ensemble (CPlus u.place.p) t where
  Ω := (supply F).Ω u.place t
  mean := u.mean t
  p := (supply F).loc u.place t
  tf _ := ⟨(supply F).loc_realizes _ _ _, (supply F).loc_temp _ _ _,
    (supply F).loc_large _ _ _, (supply F).loc_invariant _ _ _⟩

def staticLens : Lens Temp (CPlus u.place.p) where
  toZoom := uZoom
  atStep := u.ensemble

@[instance_reducible]
def lens : Lens DeskIx (CPlus u.place.p) where
  toZoom := DeskZoom
  atStep i := u.ensemble i.2

@[simp] lemma lens_toZoom : u.lens.toZoom = DeskZoom := rfl

end Submean

namespace Config
variable (W V : Config F Λ)

def reel (v : FPlace F) : Reel DeskIx (CPlus v.p) Λ :=
  fun i => W.loc v i.2

lemma reel_apply (v : FPlace F) (i : DeskIx) : W.reel v i = W.loc v i.2 := rfl

@[simp] lemma reel_zero (v : FPlace F) : reel (0 : Config F Λ) v = 1 := by
  funext; simp [reel_apply, loc]

@[simp] lemma reel_add (v : FPlace F) :
    (W + V : Config F Λ).reel v = W.reel v * V.reel v := by
  funext; simp [reel_apply, loc]

lemma reel_cons (o : Obs F Λ) (v : FPlace F) :
    reel (o ::ₘ W) v = reel {o} v * W.reel v := by
  rw [← Multiset.singleton_add, reel_add]

@[simp] lemma reel_record (v : FPlace F) (x : Point) (f : Λ → A) :
    reel {Obs.record x f} v = Reel.record (fun _ => x) f := by
  funext; simp [reel_apply, loc]

@[simp] lemma reel_pull (v : FPlace F) (p : Λ' → Λ) :
    (W.pull p).reel v = Reel.pull p (W.reel v) :=
  funext fun _ => loc_pull ..

@[simp] lemma reel_shift (v : FPlace F) (x : Base) :
    (W.shift x).reel v = Reel.shift (fun _ => x) (W.reel v) :=
  funext fun _ => loc_shift ..

lemma reel_sum (s : Finset I) (w : I → Config F Λ) (v : FPlace F) :
    reel (∑ i ∈ s, w i) v = ∏ i ∈ s, (w i).reel v := by
  classical
  induction s using Finset.induction_on <;> simp [*]

lemma Holds.reel {W : Config F Λ} {x : Point} {f : Λ → A} (h : W.Holds x f)
    (v : FPlace F) : DeskZoom.Holds (W.reel v) (fun _ => x) f :=
  .of_forall fun _ => h.loc ..

variable [Finite Λ] [Nonempty Λ]

lemma good_static (u : Submean F) : u.staticLens.Good (W.loc u.place) ∧
    u.staticLens.press (W.loc u.place) = price (some u) W :=
  Lens.good_of_tendsto (.of_forall fun _ =>
    ⟨fun _ => W.bdd_loc .., W.dom_localCost ..⟩) (tendsto_price ..)

/-- Pricing with normalization at any scale-dependent baseline. -/
lemma good_family (w : Scales → Config F Λ) (u : Submean F)
    {b : Scales → ℝ} {a : ℝ} {r : Reel DeskIx (CPlus u.place.p) Λ}
    (e : ∀ s t, r (s,t) = (w s).loc u.place t * Factor.cash (-b s))
    (h : Tendsto (fun s => price (some u) (w s) - b s) Scales.lex (𝓝 a)) :
    u.lens.Good r ∧ u.lens.press r = a := by
  have ok s : u.staticLens.Good (fun t => r (s,t)) ∧
      u.staticLens.press (fun t => r (s,t)) = price (some u) (w s) - b s := by
    rw [show (fun t => r (s,t)) = (w s).loc u.place * Reel.cash (fun _ => -b s)
      from funext (e s)]
    obtain ⟨g,p⟩ := (w s).good_static u
    have c := g.cash (tendsto_const_nhds (x := -b s))
    refine ⟨c.good, ?_⟩
    have q := c.eq
    rw [Lens.inc, p] at q
    linarith
  exact Lens.good_product_of_limit (l := u.staticLens) (u := Scales.lex)
    (F := fun s t => r (s,t)) (.of_forall fun s => (ok s).1)
    (h.congr fun s => (ok s).2.symm)

lemma good_reel (u : Submean F) :
    u.lens.Good (W.reel u.place) ∧ u.lens.press (W.reel u.place) = price (some u) W := by
  refine good_family (fun _ => W) u (b := fun _ => 0) (by simp [reel_apply]) ?_
  simp

/-- Liveness regardless of scale choice and normalization. -/
lemma live_family (w : DeskIx → Config F Λ) (v : FPlace F)
    {a : DeskIx → ℝ} {r : Reel DeskIx (CPlus v.p) Λ}
    (e : ∀ i, r i = (w i).loc v i.2 * Factor.cash (a i)) :
    DeskZoom.Live r := by
  filter_upwards with i
  rw [e, DeskZoom.t_eq]
  obtain ⟨j⟩ : Nonempty ((supply F).Ω v i.2) := inferInstance
  refine ⟨_, ((Submean.full v).ensemble i.2).tf j, ?_⟩
  change Factor.Bdd _ ((supply F).loc v i.2 j)
  apply Factor.bdd_of_eq
  rw [Factor.price_mul_cash, ((w i).bdd_loc ..).price_eq, ← EReal.coe_add]

end Config

def PState.reel [Finite Λ] (S : PState F Λ) (v : FPlace F) :
    Reel DeskIx (CPlus v.p) Λ :=
  fun i => (S.eval i.1).loc v i.2 * Factor.cash (-price none (S.eval i.1))

namespace Stock
variable (X : Stock F A)

/-- Local stock realization by temperature factors, normalized by
the segmented global price at the instantaneous scales. -/
@[instance_reducible]
def reel (v : FPlace F) : Reel DeskIx (CPlus v.p) X.Label :=
  X.state.reel v

@[simp] lemma reel_map (f : A → B) (v : FPlace F) : (X.map f).reel v = X.reel v := rfl

lemma held (v : FPlace F) : DeskZoom.Holds (X.reel v) 0 X.sym :=
  .of_forall fun _ => ((X.holds _).loc ..).mul _

private lemma ok (u : Submean F) (W : Config F A) :
    u.lens.Good (X.reel u.place * Reel.pull X.sym (W.reel u.place)) ∧
    u.lens.press (X.reel u.place * Reel.pull X.sym (W.reel u.place)) =
      X.through (some u) W - X.state.gap u := by
  refine Config.good_family
    (fun s => X.state.eval s + W.pull X.sym) u
    (b := fun s => price none (X.state.eval s)) ?_ ?_
  · intro s t
    rw [← Config.reel_pull]
    simp [reel, PState.reel, Config.reel_apply, Config.loc, mul_right_comm, -Config.reel_pull]
  · refine ((X.tendsto_through (some u) W).sub (X.state.tendsto_gap u)).congr ?_
    intro
    unfold deficit
    ring

lemma good (u : Submean F) : u.lens.Good (X.reel u.place) := by
  simpa using (X.ok u 0).1

lemma press (u : Submean F) : u.lens.press (X.reel u.place) = -X.state.gap u := by
  simpa [through_zero] using (X.ok u 0).2

lemma live (v : FPlace F) : DeskZoom.Live (X.reel v) :=
  (X.good (.full v)).live

/-- The local increment for any static additions. -/
lemma range (u : Submean F) (W : Config F A) :
    u.lens.Range (X.reel u.place) (Reel.pull X.sym (W.reel u.place))
      (X.through (some u) W) (X.through (some u) W) := by
  obtain ⟨h,p⟩ := X.ok u W
  refine ⟨h,?_,?_⟩ <;> rw [Lens.inc, p, X.press] <;> linarith

lemma Ready.range_copy {X : Stock F A} {e : Axis} (h : X.Ready e)
    (u : Submean F) {t : ℝ} (ht : 0 ≤ t) :
    u.lens.Range (X.reel u.place)
      (Reel.record (locs (fun _ => t • e.val)) X.sym)
      (t * X.entropy e.val) (t * X.entropy e.val) := by
  have H := h.free_shift (some u) 0 ht
  rw [Config.shift, Multiset.map_zero, Multiset.cons_zero, through_zero, zero_add] at H
  unfold locs
  simpa only [H, Config.reel_record, Reel.pull_record, id_eq] using
    (X.range u {Obs.record (Base.place (t • e.val)) id})

/-- The algebra at the stock port (the origin). -/
abbrev alg (v : FPlace F) : BandAlg (CPlus v.p) := DeskZoom.alg (X.reel v) 0

@[simp] lemma alg_map (f : A → B) (v : FPlace F) :
    (X.map f).alg v = X.alg v := rfl

def mic (v : FPlace F) : Listener A (X.alg v) :=
  DeskZoom.mic (X.reel v) 0 X.sym

@[simp] lemma mic_map (f : A → B) (v : FPlace F) :
    (X.map f).mic v = (X.mic v).comp f := rfl

lemma mic_apply (v : FPlace F) (f) :
    X.mic v f = DeskZoom.eval (X.reel v) 0 (f ∘ X.sym) := rfl

lemma mic_congr (v : FPlace F) {f g} (h : X.values.EqOn f g) :
    X.mic v f = X.mic v g := by
  rw [mic_apply, mic_apply, show f ∘ X.sym = g ∘ X.sym from
    funext fun l => h (X.sym_mem l)]

lemma reel_at (v : FPlace F) (i : DeskIx) :
    X.reel v i = (X.state.eval i.1).reel v i *
      Factor.cash (-price none (X.state.eval i.1)) := rfl

lemma reel_prod (Y : Stock F B) (v : FPlace F) :
    (X.prod Y).reel v =
      Reel.pull Prod.fst (X.reel v) * Reel.pull Prod.snd (Y.reel v) := by
  funext i
  rw [Pi.mul_apply, Reel.pull_apply, Reel.pull_apply, reel_at, reel_at, reel_at]
  change
    let S := (X.state.pull Prod.fst + Y.state.pull Prod.snd :
      PState F (X.Label × Y.Label)).eval i.1
    S.reel v i * Factor.cash (-price none S) = _
  dsimp only
  rw [PState.eval_add, PState.eval_pull, PState.eval_pull,
    price_prod, Config.reel_add, Config.reel_pull, Config.reel_pull,
    neg_add, Factor.cash_add, Pi.mul_apply, Reel.pull_apply, Reel.pull_apply,
    map_mul, map_mul, Factor.pull_cash, Factor.pull_cash, mul_mul_mul_comm]

lemma reel_full (F : Type) [Field F] [NumberField F] [Places F] (A : Type)
    [Finite A] [Nonempty A] (v : FPlace F) :
    (full F A).reel v = Reel.record 0 (id : A → A) := by
  funext i
  have st : (full F A).state.eval i.1 = ({Obs.record 0 id} : Config F A) := by
    simp [full, PState.eval_singleton, DynObs.eval_record]
  have p : price none ({Obs.record 0 id} : Config F A) = 0 := by
    have h : Config.Holds ({Obs.record 0 id} : Config F A) 0 id :=
      Config.holds_record (by simp)
    rw [← h.price_record, price_wire, dist_self, zero_mul]
  rw [reel_at, st, Config.reel_record, p, neg_zero, Factor.cash_zero, mul_one]
  rfl

private lemma cash_sum (v : FPlace F) (s : Finset I) (f : I → ℝ) :
    (Factor.cash (-(∑ i ∈ s, f i)) : Factor Point (CPlus v.p) Λ) =
      ∏ i ∈ s, Factor.cash (-f i) := by
  classical
  induction s using Finset.induction_on <;> simp [*, mul_comm, Factor.cash_add]

lemma reel_pi [Fintype I] {D : I → Type} (Y : ∀ i, Stock F (D i)) (v : FPlace F) :
    (pi Y).reel v =
      ∏ i, Reel.pull (fun l : ∀ i, (Y i).Label => l i) ((Y i).reel v) := by
  funext k
  have st : (pi Y).state.eval k.1 =
      ∑ i, ((Y i).state.eval k.1).pull (fun l : ∀ i, (Y i).Label => l i) := by
    simp [pi, PState.eval_sum, PState.eval_pull]
  rw [reel_at, st, Config.reel_sum, price_pi, cash_sum v,
    Finset.prod_apply, ← Finset.prod_mul_distrib, Finset.prod_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Config.reel_pull, Reel.pull_apply, Reel.pull_apply, reel_at,
    map_mul, Factor.pull_cash]
  rfl

/-! ## Passing closed tests -/

private lemma cash_iff {v : FPlace F} (p : Standard (CPlus v.p) A)
    (t : Temp) (r : Factor Point (CPlus v.p) Λ) (c : Base) (sym : Λ → A) (a : ℝ) :
    p.accepts t (r * Factor.cash a) c sym ↔ p.accepts t r c sym := by
  refine ⟨fun h => p.dvd h ?_, fun h => p.dvd h (dvd_mul_right ..)⟩
  exact ⟨Factor.cash (-a), by simp [mul_assoc, ← Factor.cash_add]⟩

open Scales in
/-- Closed-test characterization on stock ports by a family of conditions
on temperature factors. The same standards apply for other contexts
(realized as reels). -/
lemma standards {v : FPlace F} {T : MicTest (CPlus v.p) A} (h : ClosedTest T) :
    ∃ S : Set (Standard (CPlus v.p) A),
      (∀ X : Stock F A, T (X.mic v) ↔
        ∀ p ∈ S, ∀ᶠ s in (Scales.lex : Filter Scales), ∀ᶠ t in (uTemp : Filter Temp),
          p.accepts t ((X.state.eval s).loc v t) 0 X.sym) ∧
      (∀ {Λ : Type} [Finite Λ] [Nonempty Λ] {r : Reel DeskIx (CPlus v.p) Λ}
        {c : Base} {sym : Λ → A},
        DeskZoom.Live r → DeskZoom.Holds r (fun _ => c.place) sym →
        (T (DeskZoom.mic r (fun _ => c) sym) ↔
         ∀ p ∈ S, ∀ᶠ s in (Scales.lex : Filter Scales), ∀ᶠ t in (uTemp : Filter Temp),
           p.accepts t (r (s,t)) c sym)) := by
  obtain ⟨S,g⟩ := h.standards

  refine ⟨S, fun X => ?_, fun live held => g live held⟩
  refine (g (X.live v) (c := 0) (X.held v)).trans ?_
  simp only [DeskZoom.eventually, DeskZoom.t_eq, Pi.zero_apply, reel, PState.reel, cash_iff]

lemma live_add (v : FPlace F) (W : Config F A) :
    DeskZoom.Live (X.reel v * Reel.pull X.sym (W.reel v)) :=
  (X.range (Submean.full v) W).good.live

/-- If a test holds after through-context extension by fixed observations
scaled by `r`, eventually in the scale, it holds on the stock adjoined at
the fresh scale. -/
lemma pass_adjoin (W : Config F A) {v : FPlace F} {T : MicTest (CPlus v.p) A}
    (closed : ClosedTest T)
    (h : ∀ᶠ r in (Scales.high : Filter ℝ≥0),
      T (DeskZoom.mic
        (X.reel v * Reel.pull X.sym ((W.dilate r).reel v))
        0 X.sym)) :
    T ((X.adjoin W).mic v) := by
  obtain ⟨S,g,f⟩ := standards closed
  refine (g _).mpr (fun p hp => ?_)
  apply (Scales.lex_splice X.bound _).mpr
  filter_upwards [(Scales.lex_proj X.bound).eventually h] with late ok
  have live := X.live_add v (W.dilate (late X.bound))
  have hh := (f (c := 0) live ((X.held v).mul _)).mp ok p hp
  filter_upwards [hh] with s hs
  filter_upwards [hs] with t ht
  rw [eval_adjoin, Scales.splice_left X.supp.dep, Scales.splice_here]
  rw [← Config.reel_pull, Pi.mul_apply, Config.reel_apply, reel_at,
    Config.reel_apply, mul_right_comm, cash_iff] at ht
  simp only [Config.loc, Config.factor_add, map_mul]
  exact ht

variable {X Y : Stock F A} {e : Axis} {v : FPlace F} {T : MicTest (CPlus v.p) A}

/-- A test that travels across any finite movement of the center along with
an auxiliary holding at the indicated side position (`d + a e`). -/
def Mobile (e : Axis) (T : MicTest (CPlus v.p) A) : Prop :=
  ∀ {Λ : Type} [Finite Λ] [Nonempty Λ] {r : Reel DeskIx (CPlus v.p) Λ}
    {sym : Λ → A} (d : Base) (a : ℝ),
    DeskZoom.Live r →
    DeskZoom.Holds r (locs (fun _ => -d)) sym →
    DeskZoom.Holds r (locs (fun _ => d + a • e.val)) sym →
    DeskZoom.Holds r (locs 0) sym →
    T (DeskZoom.mic r (fun _ => -d) sym) →
    T (DeskZoom.mic r 0 sym)

open Scales in
lemma Step.transfer (g : X.Step e Y)
    (test : ClosedTest T) (mobile : Mobile e T)
    (hx : T (X.mic v)) : T (Y.mic v) := by
  obtain ⟨S,testPort,testAt⟩ := standards test
  obtain ⟨k,f,d,a,-,sym,ds,as',h⟩ := g

  refine (testPort Y).mpr fun p hp => ?_
  let b := k + X.bound
  apply (lex_splice b _).mpr
  refine .of_forall fun late => ?_
  let W (s : Scales) := Y.state.eval (splice b s late)
  let R : Reel DeskIx (CPlus v.p) Y.Label := fun i => (W i.1).loc v i.2
  have live : DeskZoom.Live R :=
    Config.live_family (fun i => W i.1) v (a := fun _ => 0) (by simp [R])
  let D := d.eval late
  let E := D + a.eval late • e.val
  have part (s : Scales) :
      (((X.state.eval (drop k s)).pull f).shift (-D)) ≤ W s ∧
      (W s).Holds E.place Y.sym := by
    let t := splice b s late
    have ext : X.state.eval (drop k s) = X.state.eval (fun i => t (k+i)) :=
      X.supp.dep (fun i (hi : i < X.bound) => Eq.symm (_root_.ite_eq_left (Nat.add_lt_add_left hi k)))
    rw [ext]
    dsimp [E,D]
    rw [← splice_right ds.dep s late, ← splice_right as'.dep s late]
    exact h t
  have side : DeskZoom.Holds R (locs (fun _ => E)) Y.sym :=
    .of_forall fun i => (part i.1).2.loc ..
  have back : DeskZoom.Holds R (locs (fun _ => -D)) Y.sym := by
    refine .of_forall fun i => ?_
    rw [sym]
    apply Config.Holds.loc
    apply Config.Holds.mono _ (part i.1).1
    have place : Space.map (· + -D) (0 : Point) = (-D).place := by
      change (0 + -D).place = _; rw [zero_add]
    simpa only [place, locs_apply] using ((X.holds (drop k i.1)).pull f).shift (-D)
  have here : DeskZoom.Holds R (locs 0) Y.sym :=
    .of_forall fun _ => (Y.holds _).loc ..

  refine (testAt (c := 0) live here).mp (mobile _ _ live back side here ?_) p hp
  refine (testAt (c := -D) live back).mpr fun q hq => ?_
  let P (s : Scales) := ∀ᶠ t in (uTemp : Filter Temp),
    q.accepts t ((X.state.eval s).loc v t) 0 X.sym
  have qs : ∀ᶠ s in stream, P (drop k s) :=
    (eventual_drop (p := P) (b := X.bound)
      (fun _ _ g => by simp only [P, X.supp.dep g]) k).mpr
        ((testPort X).mp hx q hq)
  filter_upwards [qs] with s hs
  filter_upwards [hs] with t ht
  refine Standard.transport ht ⟨f,sym,?_⟩
  rw [sub_zero, ← Config.loc_pull, ← Config.loc_shift]
  exact Config.loc_dvd (part s).1 ..

/-- Closed tests that are mobile along fixed displacements only
already survive any continuation. -/
lemma Continues.transfer (g : X.Continues e Y)
    (test : ClosedTest T) (mobile : Mobile e T)
    (hx : T (X.mic v)) : T (Y.mic v) := by
  obtain ⟨steps,-⟩ := g
  induction steps with
  | refl => exact hx
  | tail _ s ih => exact Step.transfer s test mobile ih

/-! ## Vanishing from an actual witness -/

open scoped RealInnerProductSpace

lemma Witness.zero {P : Page} {d : Plane} {U : Cell}
    (h : X.Witness P d) {δ : ℝ} (hδ : 0 < δ)
    (margin : ∀ q ∈ U, δ ≤ ⟪d,q⟫)
    (f : A → CPlus v.p) :
    (X.alg v).pr.proj P U (X.mic v f) = 0 := by
  obtain ⟨i,h⟩ := h
  obtain ⟨b,hb⟩ : ∃ b, ∀ l, Deep b (f (X.sym l)) := by
    choose g hg using fun l => Deep.exists_deep (f (X.sym l))
    obtain ⟨b,hb⟩ := (Set.finite_range g).bddBelow
    exact ⟨b,fun l => (hg l).mono (hb (Set.mem_range_self l))⟩
  refine Deep.eq_zero (fun a => (X.live v).displaced (c := 0)
    (d := fun k => (k.1 i : ℝ) • d) ((X.held v).comp f) ?_ hb ?_)
  · simp only [Pi.zero_apply, map_zero, add_zero]
    exact Zoom.Holds.comp (.of_forall fun _ => ((h _).loc ..).mul _) f
  · have hi : Tendsto (fun k : DeskIx => (k.1 i : ℝ)) DeskZoom.ul atTop :=
      NNReal.tendsto_coe_atTop.mpr ((Scales.lex_atTop i).comp DeskZoom.tendsto_scales)
    filter_upwards [(hi.atTop_mul_const hδ).eventually (eventually_ge_atTop (a-b))] with k hk q hq
    rw [real_inner_smul_left]
    exact sub_le_iff_le_add'.mp (hk.trans (mul_le_mul_of_nonneg_left (margin _ hq) (by positivity)))

end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
