module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Fog
public import OAI.NumberTheory.RankCircuits.Aero.Inner

/-! # Dusk asset and ledger -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

open Filter Topology OAI.NumberTheory.RankCircuits OAI.NumberTheory.ExtendedRiemannHypothesis Bose

abbrev Tick (S : Scene) (p : Nat.Primes) :=
  PF.State S (NormedField.toAbsoluteValue (Cp p)) true 1

/-- Wire state with extra slowness index n. -/
structure State (S : Scene) (p : Nat.Primes) where
  n : ℕ
  pf : Tick S p

/-- The admissible dawn filters in the inner (temperature) coordinate.
We require the geometric limit and a convergence speed for each
fixed finite width. -/
structure Fast {S : Scene} {p : Nat.Primes} (u : Ultrafilter (Tick S p)) : Prop
    extends PF.Good u.toFilter where
  width (s : Finset S.Site) (hs : s.Nonempty) : ∃ d : ℝ,
    Tendsto (fun i => i.price.width s) u.toFilter (𝓝 d) ∧
    Tendsto (fun i => (i.price.width s - d) * Real.log i.t) u.toFilter (𝓝 0)

abbrev self (p : Nat.Primes) := Aero.Inner.fin (RingHom.id (Cp p) : FinEmb (Cp p) p)

variable {S : Scene} {p : Nat.Primes}

namespace State
variable (i : State S p)

abbrev t : ℕ := i.pf.t

abbrev q : QPrice S.Site (NormedField.toAbsoluteValue (Cp p)) true (1 / i.t) :=
  i.pf.price

lemma pos : 0 < i.t := i.pf.pos

lemma t_pos : (0:ℝ) < i.t := by exact_mod_cast i.pos

abbrev w : AbsoluteValue (Cp p) ℝ := (self p).w i.pf

abbrev price : Price i.q.width i.w := (self p).price i.pf

abbrev market : Aero.Market S.Site (Cp p) := Aero.sectorMarket i.price

lemma market_fin {K : Type} [Field K] (v : FinEmb K p) :
    i.market = (Aero.Inner.fin v).market i.pf := rfl

lemma log_w (x : Cp p) :
    Real.log (i.w x) = Real.log ‖x‖ / i.t :=
  ((self p).log_w i.pf x).trans (congrArg (· / _) (one_mul _))


lemma market_dist (x y : S.Site) : i.market.q.dist x y = i.q.dist x y :=
  (self p).dist_market i.pf x y

end State

variable (S p)

/-- Dawn: auxiliary cuts may use slopes n etc. chosen *first*.
Require estimates eventually in n, along each admissible inner filter.
In applications final observable devices can be chosen independent
of n; then dawn estimates force the same estimates along each admissible
filter without any dependence on the proof-only n.
-/
def dawn : Filter (State S p) := atTop.bind fun n =>
  ⨆ (u : Ultrafilter (Tick S p)) (_ : Fast u), u.toFilter.map (State.mk n)

lemma eventually_dawn {P : State S p → Prop} :
    (∀ᶠ i in dawn S p, P i) ↔
      ∀ᶠ n in atTop, ∀ (u : Ultrafilter (Tick S p)), Fast u → ∀ᶠ i in u, P ⟨n,i⟩ := by
  simp only [dawn, eventually_bind, eventually_iSup, eventually_map]

lemma tendsto_dawn {X : Type*} {f : State S p → X} {l : Filter X}
    (h : ∀ᶠ n in atTop, ∀ (u : Ultrafilter (Tick S p)), Fast u →
      Tendsto (fun i => f ⟨n,i⟩) u l) :
    Tendsto f (dawn S p) l := by
  refine tendsto_def.mpr fun s hs => ?_
  rw [← eventually_mem_set, eventually_dawn]
  exact h.mono fun n hn u hu => (hn u hu) hs

lemma tendsto_n : Tendsto State.n (dawn S p) atTop := by
  refine tendsto_def.mpr fun s hs => ?_
  rw [← eventually_mem_set, eventually_dawn]
  exact (eventually_mem_set.mpr hs).mono fun n hn _ _ => .of_forall fun _ => hn

lemma tendsto_t : Tendsto State.t (dawn S p) atTop :=
  tendsto_dawn S p (.of_forall fun _ _ hu => hu.temp)

lemma metric {x y : S.Site} {d} (h : Scene.Step x y d) :
    Tendsto (fun i => i.market.q.dist x y) (dawn S p) (𝓝 d) := by
  simp only [State.market_dist]
  exact tendsto_dawn S p (.of_forall fun _ _ hu => hu.step h)

lemma tendsto_t_real : Tendsto (fun i => (i.t:ℝ)) (dawn S p) atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_t S p)

/-- A dawn ultrafilter for evaluating costs. -/
structure Day where
  u : Ultrafilter (State S p)
  dawn : u.toFilter ≤ dawn S p

abbrev Day.f {S p} (d : Day S p) := d.u.toFilter


lemma eadd_real {ι : Type*} {l : Filter ι} {f : ι → EReal} {a : EReal}
    (hf : Tendsto f l (𝓝 a)) {g : ι → ℝ} {b : ℝ} (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => f i + ↑(g i)) l (𝓝 (a + b)) :=
  (EReal.continuousAt_add (p := (a, (b:EReal))) (by simp) (by simp)).tendsto.comp
    (hf.prodMk_nhds (EReal.tendsto_coe.mpr hg))

lemma eclose {x y : EReal} (h : ∀ ε : ℝ, 0 < ε → x ≤ y + ε) : x ≤ y := by
  have ht : Tendsto (fun ε : ℝ => y + ε) (𝓝[>] 0) (𝓝 (y + (0:ℝ))) :=
    eadd_real tendsto_const_nhds nhdsWithin_le_nhds
  simpa using ge_of_tendsto ht (mem_of_superset self_mem_nhdsWithin (fun ε => h ε))

section
variable {X K A : Type} [Field K] {P : Aero.Market X K}
  [CommSemiring A] [Algebra K A]

instance : Purse (Aero.Asset P A) where
  cash := Aero.coin
  mono := Aero.coin_mono
  closed h := Aero.asset_le fun r => eclose fun ε hε => by
    rw [← Aero.run_coin]; exact Aero.run_le_run _ (h _ hε)

lemma token_stock {x : Aero.Asset P A} (h : Aero.Stock x) : Token x :=
  ⟨h.pos, le_antisymm h.clone (le_add_of_nonneg_right h.pos)⟩

end

variable (A : Type) [CommRing A] [Algebra (Cp p) A]

abbrev Asset := Fog (dawn S p) (fun i => Aero.Asset i.market A)

abbrev Ledger (α : Type) := Asset S p (α → Cp p)

variable {S p A}

def pack (x : ∀ i : State S p, Aero.Asset i.market A) : Asset S p A :=
  Fog.of _ x

lemma pack_surj : Function.Surjective (pack (S:=S) (p:=p) (A:=A)) :=
  Fog.surj _

@[elab_as_elim] lemma pack_ind {motive : Asset S p A → Prop} (z : Asset S p A)
    (pack : ∀ x, motive (pack x)) : motive z :=
  Fog.ind z pack

section
variable {x y : ∀ i : State S p, Aero.Asset i.market A}

lemma pack_le : pack x ≤ pack y ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in dawn S p, x i ≤ y i + Aero.coin ε :=
  Fog.le_iff

lemma pack_mono (h : ∀ᶠ i in dawn S p, x i ≤ y i) : pack x ≤ pack y :=
  Fog.mk_mono h

lemma pack_congr (h : ∀ᶠ i in dawn S p, x i = y i) : pack x = pack y :=
  Fog.mk_congr h

@[simp] lemma pack_zero : pack (fun _ => 0) = (0 : Asset S p A) := rfl

@[simp] lemma pack_coin (r : ℝ) :
    pack (fun _ => Aero.coin r) = (cash r : Asset S p A) := rfl

variable (x y)

lemma pack_add : pack (fun i => x i + y i) = pack x + pack y :=
  Fog.of_add ..


lemma pack_sum {ι : Type*} (s : Finset ι)
    (f : ι → ∀ i : State S p, Aero.Asset i.market A) :
    pack (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, pack (f j) :=
  Fog.of_sum ..

variable {x y}

lemma pack_token (h : ∀ᶠ i in dawn S p, Token (x i)) : Token (pack x) :=
  Fog.token_of h

instance [∀ i, Token (x i)] : Token (pack x) :=
  pack_token (.of_forall fun _ => inferInstance)

lemma pack_coin_lim {r : State S p → ℝ} {c : ℝ}
    (h : Tendsto r (dawn S p) (𝓝 c)) :
    pack (fun i => Aero.coin (r i)) = (cash c : Asset S p A) := by
  rw [← pack_coin]
  apply le_antisymm
  · refine pack_le.mpr fun ε hε => ?_
    filter_upwards [h.eventually_le_const (lt_add_of_pos_right _ hε)] with i hi
    rw [← map_add]
    exact Aero.coin_mono hi
  · refine pack_le.mpr fun ε hε => ?_
    filter_upwards [h.eventually_const_le (sub_lt_self _ hε)] with i hi
    rw [← map_add]
    exact Aero.coin_mono (sub_le_iff_le_add.mp hi)

end

variable {B C : Type} [CommRing B] [Algebra (Cp p) B]
  [CommRing C] [Algebra (Cp p) C]

def issue (g : A →ₐ[Cp p] B) : Asset S p A →+o Asset S p B :=
  Fog.amap _ (fun i => Aero.issue (P:=i.market) g) (fun _ _ => Aero.issue_coin ..)

section
variable (g : A →ₐ[Cp p] B)

@[simp] lemma issue_pack (x) :
    issue (S:=S) g (pack x) = pack (fun i => Aero.issue g (x i)) := by
  simp only [issue, pack, Fog.amap_of]

@[simp] lemma issue_cash (r) : issue (S:=S) g (cash r) = cash r := by
  simp only [issue, Fog.amap_cash]

@[simp] lemma issue_id (x : Asset S p A) : issue (AlgHom.id _ _) x = x := by
  obtain ⟨x,rfl⟩ := pack_surj x
  rw [issue_pack]
  refine pack_congr (.of_forall fun i => ?_)
  obtain ⟨D,h⟩ := Aero.mint_surj _ (x i)
  rw [← h, Aero.issue_mint]
  rfl

lemma issue_issue (h : B →ₐ[Cp p] C) (x : Asset S p A) :
    issue h (issue g x) = issue (h.comp g) x := by
  obtain ⟨x,rfl⟩ := pack_surj x
  simp only [issue_pack, Aero.issue_issue]

instance (x : Asset S p A) [hx : Token x] : Token (issue g x) :=
  hx.map (issue g).toAddMonoidHom (issue g).monotone'

end


variable {α β γ : Type}

def pre (f : β → α) : Ledger S p α →+o Ledger S p β :=
  issue (Aero.along f)

@[simp] lemma pre_pack (f : β → α) (x) :
    pre (S:=S) (p:=p) f (pack x) = pack (fun i => Aero.pre f (x i)) :=
  issue_pack ..

@[simp] lemma pre_cash (f : β → α) (r) : pre (S:=S) (p:=p) f (cash r) = cash r :=
  issue_cash ..

@[simp] lemma pre_id (x : Ledger S p α) : pre id x = x :=
  issue_id _

lemma pre_pre (f : β → α) (g : γ → β) (x : Ledger S p α) :
    pre g (pre f x) = pre (f ∘ g) x :=
  issue_issue ..

@[gcongr] lemma pre_mono (f : β → α) {x y : Ledger S p α} (h : x ≤ y) :
    pre f x ≤ pre f y :=
  (pre f).monotone' h

instance (f : β → α) (x : Ledger S p α) [Token x] : Token (pre f x) := by
  unfold pre; infer_instance

variable [Finite α] (d : Day S p)


def rawCost (x : ∀ i : State S p, Aero.Ledger i.market α) : EReal :=
  (d.u.map fun i => Aero.cost (x i)).lim

lemma rawCost_spec (x : ∀ i : State S p, Aero.Ledger i.market α) :
    Tendsto (fun i => Aero.cost (x i)) d.f (𝓝 (rawCost d x)) :=
  (d.u.map _).le_nhds_lim

def cost : Ledger S p α →o EReal :=
  Fog.lift _ (rawCost d) fun x y h => eclose fun ε hε =>
    le_of_tendsto_of_tendsto (rawCost_spec d x)
      (eadd_real (rawCost_spec d y) tendsto_const_nhds)
      (((pack_le.mp h) ε hε).filter_mono d.dawn |>.mono fun i hi => by
        simpa only [Aero.cost_coin] using Aero.cost_mono hi)

lemma cost_pack (x : ∀ i : State S p, Aero.Ledger i.market α) :
    cost d (pack x) = rawCost d x := by simp only [cost, pack, Fog.lift_of]

lemma cost_spec (x : ∀ i : State S p, Aero.Ledger i.market α) :
    Tendsto (fun i => Aero.cost (x i)) d.f (𝓝 (cost d (pack x))) := by
  rw [cost_pack]; exact rawCost_spec ..


@[gcongr] lemma cost_mono {x y : Ledger S p α} (h : x ≤ y) : cost d x ≤ cost d y :=
  (cost d).monotone h

@[simp] lemma cost_cash (x : Ledger S p α) (c) :
    cost d (x + cash c) = cost d x + c := by
  obtain ⟨x,rfl⟩ := pack_surj x
  rw [← pack_coin, ← pack_add]
  apply tendsto_nhds_unique (cost_spec ..)
  simp only [Aero.cost_coin]
  exact eadd_real (cost_spec ..) tendsto_const_nhds

variable [Finite β]

@[simp] lemma cost_equiv (e : β ≃ α) (x : Ledger S p α) :
    cost d (pre e x) = cost d x := by
  obtain ⟨x,rfl⟩ := pack_surj x
  rw [pre_pack]
  apply tendsto_nhds_unique (cost_spec ..)
  simp only [Aero.cost_equiv]
  exact cost_spec ..

lemma cost_prod (x : Ledger S p α) (y : Ledger S p β)
    (h : cost d x ≠ ⊤ ∨ cost d y ≠ ⊥)
    (h' : cost d x ≠ ⊥ ∨ cost d y ≠ ⊤) :
    cost d (pre Prod.fst x + pre Prod.snd y) = cost d x + cost d y := by
  obtain ⟨x,rfl⟩ := pack_surj x
  obtain ⟨y,rfl⟩ := pack_surj y
  rw [pre_pack, pre_pack, ← pack_add]
  apply tendsto_nhds_unique (cost_spec ..)
  simp only [Aero.cost_prod]
  exact (EReal.continuousAt_add (p:=(_, _)) h h').tendsto.comp
    ((cost_spec d x).prodMk_nhds (cost_spec d y))


variable {u : Ultrafilter (Tick S p)} (hu : Fast u)

def Fast.day (hu : Fast u) : Day S p where
  u := (Ultrafilter.of (atTop (α:=ℕ))).bind fun n => u.map (State.mk n)
  dawn := by
    intro s hs
    change ∀ᶠ n in (Ultrafilter.of atTop).toFilter, ∀ᶠ i in u, State.mk n i ∈ s
    exact Ultrafilter.of_le _ (((eventually_dawn S p).mp (eventually_mem_set.mpr hs)).mono
      fun _ hn => hn _ hu)

lemma Fast.day_eventually (P : Tick S p → Prop) :
    (∀ᶠ i in hu.day.f, P i.pf) ↔ ∀ᶠ i in u, P i := by
  change (∀ᶠ _n : ℕ in (Ultrafilter.of atTop).toFilter, ∀ᶠ i in u, P i) ↔ _
  exact eventually_const

lemma Fast.day_map : hu.day.f.map State.pf = u.toFilter :=
  Filter.ext fun s => hu.day_eventually (· ∈ s)
