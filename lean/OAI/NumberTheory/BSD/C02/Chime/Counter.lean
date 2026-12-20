module

public import OAI.NumberTheory.BSD.C02.Chime.Core
public import OAI.NumberTheory.RankCircuits.Aero.Sector

/-!
# The fixed-temperature level: minting assets

We use `OAI.NumberTheory.RankCircuits.Aero.Asset` at a single price (sector market). This is the
contextual order testing against arbitrary readers, which turns out to be
equivalent even to testing against readers in finite format. `Counter`
bundles the price and metric hypothesis, and provides asset notation.

`Bell.Mints` is a relation between bells and families of assets they give
at finite temperature for all price samples. This lets us both prove and use
bell inequalities at finite temperature.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Bose OAI.NumberTheory.RankCircuits.Aero
  OAI.NumberTheory.ExtendedRiemannHypothesis Filter
open scoped Classical

variable {K A B : Type} [Field K]

namespace OAI.NumberTheory.BSD.C02.Chime

lemma le_of_nsmul_le {x y : EReal} {n : ℕ} (hn : n ≠ 0) (h : n • x ≤ n • y) : x ≤ y := by
  by_contra! e
  obtain ⟨a,ya,ax⟩ := EReal.exists_between_coe_real e
  obtain ⟨b,ab,bx⟩ := EReal.exists_between_coe_real ax
  refine (not_lt.mpr h) (lt_of_le_of_lt (nsmul_le_nsmul_right ya.le _)
    (lt_of_lt_of_le ?_ (nsmul_le_nsmul_right bx.le _)))
  rw [← EReal.coe_nsmul, ← EReal.coe_nsmul, EReal.coe_lt_coe_iff]
  exact nsmul_lt_nsmul_right hn (EReal.coe_lt_coe_iff.mp ab)

/-! ## Contexts with finite support are enough -/

open ScoreSector

variable {S : Type} {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (P : Price W v)

lemma sector_le_finite {X : Type} {L : Layout S X} {w : X → ℝ} (hw : L.IsScore w)
    {T : X → K} {z : EReal}
    (h : ∀ {Y : Type} [Finite Y] (M : Layout S Y) (f : Y → X), M.Local L f →
      P.sector M (w ∘ f) (T ∘ f) ≤ z) :
    P.sector L w T ≤ z := by
  refine P.sector_le fun t ht a ha => le_of_nsmul_le (n := t.len) Fintype.card_ne_zero ?_
  rw [← EReal.coe_nsmul, nsmul_eq_mul, Trial.payoff, mul_div_cancel₀ _ t.cast_len_pos.ne',
    ← P.sector_const_score _ _ (fun e => ha (congrFun e a))]
  calc
    _ ≤ ∑ i, P.sector t.M (w ∘ (t.word · i)) (T ∘ (t.word · i)) := by
      simp only [Function.comp_def]
      rw [← P.sector_tpi (fun i => hw.pull (t.loc i)) (fun i x => T (t.word x i))]
      exact P.sector_le_of_pull (f := fun x _ => x) (fun _ _ _ h _ => h)
        (fun _ => rfl) (fun _ => ht _ _)
    _ ≤ ∑ _ : t.I, z := Finset.sum_le_sum fun i _ => h _ _ (t.loc i)
    _ = t.len • z := by simp [Trial.len]

lemma device_le_finite [AddCommGroup A] [Module K A] {x y : Device S A}
    (h : ∀ r : Reader S K A, Finite r.X → Device.bill P r x ≤ Device.bill P r y) :
    Device.Le P x y := by
  refine ⟨fun r => sector_le_finite P (Device.read r x).isScore ?_⟩
  intro Y _ M f hf
  let g := Prod.fst ∘ f

  have hg : M.Local r.loc g := fun i _ _ h => (hf i h).1
  let v : Reader S K A := ⟨Y,M,r.w ∘ g,r.isScore.pull hg,r.val ∘ g⟩
  refine le_trans ?_ ((h v ‹Finite Y›).trans ?_)
  · unfold Device.bill Device.price
    exact P.sector_le_of_pull (f := fun i => (i,(f i).2))
      (fun i _ _ h => ⟨h,(hf i h).2⟩) (fun _ => rfl) (fun _ => rfl)
  · exact P.sector_le_of_pull (f := fun i => (g i.1,i.2))
      (fun i _ _ h => ⟨hg i h.1,h.2⟩) (fun _ => rfl) (fun _ => rfl)

/-! ## Counter -/

structure Counter (K : Type) [Field K] where
  W : Finset Site → ℝ
  v : AbsoluteValue K ℝ
  P : Price W v
  metric (x y) : P.d x y = rho x y

namespace Counter

variable (R : Counter K)

lemma pair (x y) : R.W {x,y} = rho x y := by
  rw [← R.metric, Price.d]
  congr 1
  ext; simp

abbrev mkt := sectorMarket R.P

abbrev Item (A : Type) [AddCommGroup A] [Module K A] := Asset R.mkt A

abbrev make [AddCommGroup A] [Module K A] (x : Device Site A) : R.Item A := mint R.mkt x

lemma run_make [AddCommGroup A] [Module K A] (r) (x : Device Site A) :
    run r (R.make x) = Device.bill R.P r x :=
  run_mint ..

theorem make_le [AddCommGroup A] [Module K A] {x y : Device Site A} :
    R.make x ≤ R.make y ↔ Device.Le R.P x y :=
  ⟨fun h => ⟨fun r => by rw [← R.run_make, ← R.run_make]; exact run_le_run _ h⟩, via⟩

theorem item_le [AddCommGroup A] [Module K A] {x y : R.Item A}
    (h : ∀ r : Reader Site K A, r.loc.supp.Finite → run r x ≤ run r y) : x ≤ y := by
  obtain ⟨_,rfl⟩ := mint_surj _ x
  obtain ⟨_,rfl⟩ := mint_surj _ y
  apply R.make_le.mpr
  apply device_le_finite
  intro r _
  rw [← R.run_make, ← R.run_make]
  exact h _ (Layout.finite_supp _)

lemma items_eq [AddCommGroup A] [Module K A] [Subsingleton A] (x y : R.Item A) :
    x = y := by
  have h (r) (x : R.Item A) : run r x = ⊥ := by
    obtain ⟨d,rfl⟩ := mint_surj _ x
    rw [run_mint]
    apply R.P.sector_eq_bot.mpr
    funext i
    change r.val i.1 (d.val i.2) = 0
    rw [Subsingleton.elim (d.val _) 0,map_zero]
  exact asset_ext fun _ => by rw [h,h]

lemma path_price {x y z : Bell.Dev K} {u} (h : Bell.Path u x y z)
    (hu : u ∈ Set.Icc 0 1) :
    z.price R.P ≤ ↑(1-u) * x.price R.P + u * y.price R.P := by
  cases h with | mk _ hl _ _ _ _ ha hb _ hw =>
  exact R.P.sector_between hl ha hb hu _ _ _
    (fun i => by simpa only [Bell.Mid, WireGeometry.Between, R.metric] using i.mid)
    (fun i _ => hw i)

lemma path_bill [AddCommGroup A] [Module K A]
    {x y z : Bell.Dev A} {u} (h : Bell.Path u x y z) (hu : u ∈ Set.Icc 0 1)
    {r : Reader Site K A} (hr : r.loc.supp.Finite) :
    run r (R.make z.toDevice) ≤
      ↑(1-u) * run r (R.make x.toDevice) + u * run r (R.make y.toDevice) := by
  rw [run_make, run_make, run_make]
  exact R.path_price ((Bell.Path.refl ⟨r,hr⟩).joins h (fun f x => f x)) hu

variable {α β : Type}

/-- Records at the fixed-temperature level are just stamps.
Allows records into arbitrary types. -/
lemma make_token [Finite α] (x) (f : α → β) :
    R.make (Bell.Token.dev K f x) = stamp R.mkt x f :=
  le_antisymm
    (via (Bell.Token.le _ _ (g := Set.rangeFactorization f)
      (fun _ _ h => congrArg Subtype.val h)))
    (via (Bell.Token.le _ _ (f := Set.rangeFactorization f)
      (fun _ _ h => Subtype.ext h)))

lemma qr_dist (x y) : R.mkt.q.dist x y = rho x y := by
  rw [QPrice.dist, sector_width _ (by simp), ← R.pair]; congr 1; ext; simp

lemma move_stamp [Finite α] (x y) (f : α → β) :
    stamp R.mkt y f ≤ stamp R.mkt x f +
      coin (rho x y * Real.log (Nat.card (Set.range f))) := by
  cases isEmpty_or_nonempty α
  · exact (R.items_eq ..).le
  rw [← R.qr_dist]
  exact stamp_move x y f

lemma cost_stamps_pair [Finite α] [Nonempty α] (x y) :
    cost (stamp R.mkt x (@id α) + stamp R.mkt y id) =
      ↑(rho x y * Real.log (Nat.card α)) := by
  have h := cost_stamps (α := α) (P := R.mkt) (fun b : Bool => if b then x else y)
  simpa [QPrice.dist, ← R.qr_dist] using h

lemma cost_single [Finite α] [Nonempty α] (x) :
    cost (stamp R.mkt x (@id α)) = 0 := by
  rw [cost_stamp,sector_width _ (by simp),R.P.width_singleton,zero_mul,EReal.coe_zero]


lemma cost_pi {ι : Type} [Fintype ι] {α : ι → Type} [∀ i, Finite (α i)]
    (f : ∀ i, R.Item (α i → K)) :
    cost (∑ i, pre (fun x : ∀ i, α i => x i) (f i)) = ∑ i, cost (f i) := by
  let : ∀ i, Fintype (α i) := fun _ => Fintype.ofFinite _
  choose d hd using fun i => mint_surj _ (f i)
  simp_rw [← hd, pre_mint, ← mint_pi, cost_mint']
  rw [← Aero.Market.worth_pi]
  exact R.mkt.iso (.refl _) (fun _ _ _ h => h)
    (by simp [Finset.prod_apply,Fintype.prod_sum]) (fun _ => rfl)

lemma cancel [Finite α] {ι : Type} [Fintype ι] [Nonempty ι]
    {x y : R.Item (α → K)}
    (h : repeatBy ι x ≤ repeatBy ι y) :
    x ≤ y := by
  refine cost_ext fun d => le_of_nsmul_le (Fintype.card_ne_zero (α:=ι)) ?_
  rw [← cost_repeatBy, ← cost_repeatBy, map_add, map_add (repeatBy ι)]
  exact cost_mono (add_le_add le_rfl h)

lemma cancel_fee [Finite α] {ι : Type} [Fintype ι] [Nonempty ι]
    {x y : R.Item (α → K)} {c} (hc : 0 ≤ c)
    (h : repeatBy ι x ≤ repeatBy ι y + coin c) :
    x ≤ y + coin c := by
  refine R.cancel (ι := ι) (h.trans ?_)
  rw [map_add]
  refine add_le_add le_rfl ?_
  rw [repeatBy_apply]
  simp_rw [pre_coin]
  exact Finset.single_le_sum (fun _ _ => (map_zero coin).ge.trans (coin_mono hc))
    (Finset.mem_univ (Classical.arbitrary ι))

end Counter
end OAI.NumberTheory.BSD.C02.Chime


namespace OAI.NumberTheory.BSD.C02.Bell

open Chime

variable {p : Nat.Primes}

abbrev Rate.counter {t} (P : Rate p t) : Counter (Cp p) :=
  ⟨_,_,P.P,P.metric⟩

abbrev Members (p : Nat.Primes) (A : Type) [CommRing A] [Algebra (Cp p) A] :=
  ∀ t, (P : Rate p t) → P.counter.Item A

variable [CommRing A] [Algebra (Cp p) A] [CommRing B] [Algebra (Cp p) B]

abbrev fromDev (p : Nat.Primes) [Algebra (Cp p) A] (x : ℕ+ → Dev A) : Members p A :=
  fun t P => P.counter.make (x t).toDevice

/-- These assets describe the bell, by minting a fixed representative
exactly at every temperature and price. -/
def Mints (x : Bell p A) (f : Members p A) : Prop :=
  ∃ d, x = mk p d ∧ ∀ t P, fromDev p d t P = f t P

namespace Mints

variable {x y : Bell p A} {f g : Members p A}

lemma byDev {d : ℕ+ → Dev A} (h : ∀ t P, fromDev p d t P = f t P) :
    Mints (mk p d) f := ⟨_,rfl,h⟩

lemma dev (p) [Algebra (Cp p) A] (d : ℕ+ → Dev A) :
    Mints (mk p d) (fromDev p d) := byDev (fun _ _ => rfl)

lemma any (x : Bell p A) : Mints x (fromDev p x.repr) :=
  ⟨_,(mk_repr _).symm,fun _ _ => rfl⟩

lemma congr (h : Mints x f) (e : ∀ t P, f t P = g t P) :
    Mints x g := (show f=g by funext t P; apply e) ▸ h

lemma le (hx : Mints x f) (hy : Mints y g)
    (h : ∀ᶠ t in divF, ∀ P, f t P ≤ g t P) : x ≤ y := by
  obtain ⟨_,rfl,hx⟩ := hx
  obtain ⟨_,rfl,hy⟩ := hy
  apply le_of_device
  filter_upwards [h] with t ht P
  exact P.counter.make_le.mp ((hx _ _).le.trans ((ht P).trans (hy _ _).ge))

lemma eq (hx : Mints x f) (hy : Mints y g)
    (h : ∀ᶠ t in divF, ∀ P, f t P = g t P) : x = y :=
  le_antisymm (hx.le hy (h.mono fun _ ht P => (ht P).le))
    (hy.le hx (h.mono fun _ ht P => (ht P).ge))

lemma eventually (hx : Mints x f) (hy : Mints y g) (h : x ≤ y)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in divF, ∀ P, f t P ≤ g t P + coin ε := by
  obtain ⟨_,rfl,hx⟩ := hx
  obtain ⟨_,rfl,hy⟩ := hy
  filter_upwards [mk_le.mp h _ he] with t ht P
  apply P.counter.item_le
  intro r hr
  rw [run_coin, ← hx, ← hy]
  unfold fromDev
  rw [Counter.run_make, Counter.run_make]
  exact ht P ⟨r,hr⟩

lemma one : Mints (1 : Bell p A) (fun _ _ => 0) := byDev (fun _ _ => rfl)

lemma cashes (a) : Mints (Bell.cashes a : Bell p A) (fun t _ => coin (a t)) :=
  byDev (fun _ _ => rfl)

lemma cash (a) : Mints (Bell.cash a : Bell p A) (fun _ _ => coin a) :=
  cashes _

lemma mul (hx : Mints x f) (hy : Mints y g) :
    Mints (x*y) (fun t P => f t P + g t P) := by
  obtain ⟨_,rfl,hx⟩ := hx
  obtain ⟨_,rfl,hy⟩ := hy
  rw [mul_mk]
  exact byDev fun t P => by rw [← hx, ← hy]; exact mint_prod ..

lemma prod {ι : Type*} {s : Finset ι} {x : ι → Bell p A} {f : ι → Members p A}
    (h : ∀ i ∈ s, Mints (x i) (f i)) :
    Mints (∏ i ∈ s, x i) (fun t P => ∑ i ∈ s, f i t P) := by
  induction s using Finset.induction_on with
  | empty => simpa using (one (p:=p) (A:=A))
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.mul (ih h.2)

lemma sends (hx : Mints x f) (φ : ℕ+ → A →ₐ[Cp p] B) :
    Mints (Bell.sends φ x) (fun t P => issue (φ t) (f t P)) := by
  obtain ⟨_,rfl,hx⟩ := hx
  rw [sends_mk]
  exact byDev fun t P => by rw [← hx]; exact (issue_mint ..).symm

lemma le_iff (hx : Mints x f) (hy : Mints y g) :
    x ≤ y ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ t in divF, ∀ P, f t P ≤ g t P + coin ε :=
  ⟨fun h _ => hx.eventually hy h, fun h => le_of_cash fun ε he =>
    hx.le (hy.mul (cash ε)) (h ε he)⟩

lemma eventually_fee (hx : Mints x f) (hy : Mints y g) {a b : ℝ}
    (h : x ≤ y * Bell.cash a) (hab : a < b) :
    ∀ᶠ t in divF, ∀ P, f t P ≤ g t P + coin b := by
  simpa [add_assoc, ← map_add] using hx.eventually (hy.mul (cash _)) h (sub_pos.mpr hab)

variable {α β : Type}

lemma pull {x : Bell p (α → Cp p)} {f} (h : Mints x f) (e : β → α) :
    Mints (Bell.pull p e x) (fun t P => pre e (f t P)) := h.sends _

lemma record (p) [Finite α] (f : α → β) (s) :
    Mints (Bell.record p f s) (fun _ P => stamp P.counter.mkt s f) :=
  byDev fun _ P => P.counter.make_token ..

lemma repeatBy {x : Bell p (α → Cp p)} {f} (h : Mints x f) (ι : Type) [Fintype ι] :
    Mints (∏ i, Bell.pull p (fun a : ι → α => a i) x) (fun t P => Aero.repeatBy ι (f t P)) := by
  simp only [repeatBy_apply]
  exact prod (fun i _ => h.pull (fun a : ι → α => a i))

end Mints
end OAI.NumberTheory.BSD.C02.Bell
