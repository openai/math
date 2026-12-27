module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mat.Label
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Carries
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.BasicShifts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Localize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.BoundOps

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter

namespace BSD.H.Mat

open P2 P2.H

universe u

def Speed.scale (σ : Speed) : Count.Scale where
  u := σ.u
  k n := n+1
  s n := ↑(n+1:ℕ)
  k_pos n := by omega
  s_pos n := by positivity
  k_top := σ.top
  s_top := tendsto_natCast_atTop_atTop.comp σ.top
  slow := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.comp σ.top)

lemma Rate.slow (r : Rate) (σ : Speed) :
    Count.Slow σ.scale (fun n => Fintype.card (Fin (r.dim n))) := by
  obtain ⟨C,k,h⟩ := r.poly
  have b (p : ℕ) : Count.Slow σ.scale (fun n => σ.scale.k n ^ p) := by
    induction p with
    | zero => simpa using Count.Slow.const σ.scale 1
    | succ p hp =>
      simp only [pow_succ]
      exact hp.mul σ.scale.slow_k
  exact ((Count.Slow.const _ C).mul (b k)).mono
    (Eventually.of_forall (by simpa [Speed.scale] using h))

variable {r : Rate} {F L : Level} {p q : Pole} {M N : Box r}

/-- A single budget valid for all ultrafilters. -/
def Budget (F : Level) (p : Pole) (M : Box r) : Prop :=
  ∀ σ : Speed, Count.MatBound σ.scale F p M

def Allowed (F : Level) (M : Box r) : Prop :=
  ∃ p : Pole, p.Valid F ∧ Budget F p M

namespace Budget

lemma allows (h : Budget F p M) (hp : p.Valid F) : Allowed F M := ⟨p,hp,h⟩

lemma zero : Budget F p (0 : Box r) := fun _ => .zero
lemma one : Budget F 0 (1 : Box r) := fun _ => .one

lemma congr (h : Budget F p M) (h' : ∀ᶠ n in atTop, M n = N n) :
    Budget F p N := fun σ => (h σ).congr (h'.filter_mono σ.cofinal)

lemma mono (h : Budget F p M) (h' : p ≤ q) : Budget F q M := fun σ => (h σ).mono h'

lemma extend (h : Budget F p M) (h' : F ≤ L) : Budget L p M :=
  fun σ => Count.Bound.extend (h σ) h'

lemma neg (h : Budget F p M) : Budget F p (-M) := fun σ => (h σ).neg

lemma add (h : Budget F p M) (h' : Budget F p N) : Budget F p (M+N) :=
  fun σ => (h σ).add (h' σ)

lemma mul (h : Budget F p M) (h' : Budget F q N) : Budget F (p+q) (M*N) :=
  fun σ => (h σ).mul (h' σ) (r.slow σ)

lemma inf (h : Budget F p M) (h' : Budget F q M) : Budget F (p ⊓ q) M :=
  fun σ => Count.Bound.inf (h σ) (h' σ)

end Budget

namespace Allowed

lemma extend (h : Allowed F M) (h' : F ≤ L) : Allowed L M :=
  let ⟨p,a,b⟩ := h
  ⟨p, a.mono h', b.extend h'⟩

lemma zero : Allowed F (0 : Box r) := Budget.zero.allows .zero
lemma one : Allowed F (1 : Box r) := Budget.one.allows .zero

lemma neg (h : Allowed F M) : Allowed F (-M) :=
  let ⟨_,a,b⟩ := h
  b.neg.allows a

lemma add (h : Allowed F M) (h' : Allowed F N) : Allowed F (M+N) :=
  let ⟨_,a,b⟩ := h
  let ⟨_,c,d⟩ := h'
  ((b.mono le_sup_left).add (d.mono le_sup_right)).allows (a.sup c)

lemma sub (h : Allowed F M) (h' : Allowed F N) : Allowed F (M-N) := by
  simpa [sub_eq_add_neg] using h.add h'.neg

lemma mul (h : Allowed F M) (h' : Allowed F N) : Allowed F (M*N) :=
  let ⟨_,a,b⟩ := h
  let ⟨_,c,d⟩ := h'
  (b.mul d).allows (a.add c)

lemma congr (h : Allowed F M) (h' : ∀ᶠ n in atTop, M n = N n) :
    Allowed F N :=
  let ⟨_,a,b⟩ := h
  (b.congr h').allows a

end Allowed

variable {A : Arith.{u}}

structure Effective (F : Level) (p : Pole) : Prop where
  valid : p.Valid F
  nonneg : 0 ≤ p

/-- A matrix box action of the given size at this level, with downward twists. -/
structure Action (depth : Pole → Depth A) (F : Level) (r : Rate) where
  obj : A.C
  [neutral : Neutral obj]
  rank : mass obj = 1
  act : Box r → GenHom obj obj
  one : act 1 = 𝟙 _
  zero : act 0 = 0
  add {M N : Box r} : Allowed F M → Allowed F N → act (M+N) = act M + act N
  mul {M N : Box r} : Allowed F M → Allowed F N → act (M*N) = act N ≫ act M
  congr {M N : Box r} : Allowed F M → (∀ᶠ n in atTop, M n = N n) → act M = act N
  carries {M : Box r} {p q : Pole} : Effective F p → Effective F q → Budget F (p-q) M →
    Carries (depth p) (depth q) (act M)

attribute [instance] Action.neutral
attribute [simp] Action.one Action.zero

structure Data (depth : Pole → Depth A) (F : Level) : Prop where
  zero : depth 0 = 0
  add {p q : Pole} : Effective F p → Effective F q → depth (p+q) = depth p + depth q
  cost {p : Pole} : Effective F p → (depth p).cost = p.width
  coprm {p q : Pole} : Effective F p → Effective F q → p ⊓ q = 0 → (depth p).Coprm (depth q)
  action : ∀ r, Nonempty (Action depth F r)

def World (A : Arith.{u}) [Shifts A] : Prop :=
  ∀ F r, Nonempty (Action A.depth F r)

namespace Effective

lemma zero : Effective F 0 := ⟨.zero, le_rfl⟩

lemma add (hp : Effective F p) (hq : Effective F q) : Effective F (p+q) :=
  ⟨hp.valid.add hq.valid, add_nonneg hp.nonneg hq.nonneg⟩

lemma inf (hp : Effective F p) (hq : Effective F q) : Effective F (p⊓q) :=
  ⟨hp.valid.inf hq.valid, le_inf hp.nonneg hq.nonneg⟩

lemma sup (hp : Effective F p) (hq : Effective F q) : Effective F (p⊔q) :=
  ⟨hp.valid.sup hq.valid, hp.nonneg.trans le_sup_left⟩

lemma sub (hp : Effective F p) (hq : Effective F q) (le : q ≤ p) : Effective F (p-q) :=
  ⟨hp.valid.sub hq.valid, sub_nonneg.mpr le⟩

lemma mono (hp : Effective F p) (le : F ≤ L) : Effective L p :=
  ⟨hp.valid.mono le, hp.nonneg⟩

lemma smul (hp : Effective F p) {s : ℝ} (hs : 0 ≤ s) : Effective F (s • p) :=
  ⟨hp.valid.smul s, smul_nonneg hs hp.nonneg⟩

lemma place (F : Level) (v : Place F) : Effective F (Cell.place F v).pole :=
  ⟨.place F v, by intro x; change 0 ≤ Set.indicator _ (1 : Label → ℝ) x; simp [Set.indicator]; split <;> simp⟩

lemma posPart (hp : p.Valid F) : Effective F p⁺ :=
  ⟨hp.sup .zero, le_sup_right⟩

end Effective

variable {d d' : Pole → Depth A}

namespace Action

lemma neg (a : Action d F r) (h : Allowed F M) :
    a.act (-M) = -(a.act M) := by
  rw [eq_neg_iff_add_eq_zero, ← a.add h.neg h, neg_add_cancel, a.zero]

lemma sub (a : Action d F r) (h : Allowed F M) (k : Allowed F N) :
    a.act (M-N) = a.act M - a.act N := by
  simp [sub_eq_add_neg, a.add h k.neg, a.neg k]

def restrict (a : Action d L r) (le : F ≤ L) (eq : ∀ p, Effective F p → d p = d' p) :
    Action d' F r where
  obj := a.obj
  rank := a.rank
  act := a.act
  one := a.one
  zero := a.zero
  add h k := a.add (h.extend le) (k.extend le)
  mul h k := a.mul (h.extend le) (k.extend le)
  congr h := a.congr (h.extend le)
  carries hp hq b := by
    rw [← eq _ hp, ← eq _ hq]
    exact a.carries (hp.mono le) (hq.mono le) (b.extend le)

end Action

namespace Data

lemma restrict (h : Data d L) (le : F ≤ L) : Data d F where
  zero := h.zero
  add hp hq := h.add (hp.mono le) (hq.mono le)
  cost hp := h.cost (hp.mono le)
  coprm hp hq := h.coprm (hp.mono le) (hq.mono le)
  action r := (h.action r).map fun a => a.restrict le fun _ _ => rfl

lemma congr (h : Data d F) (eq : ∀ p, Effective F p → d p = d' p) : Data d' F where
  zero := (eq _ .zero).symm.trans h.zero
  add hp hq := by rw [← eq _ (hp.add hq), ← eq _ hp, ← eq _ hq]; exact h.add hp hq
  cost hp := by rw [← eq _ hp]; exact h.cost hp
  coprm hp hq := by rw [← eq _ hp, ← eq _ hq]; exact h.coprm hp hq
  action r := (h.action r).map fun a => a.restrict le_rfl eq

lemma mono (h : Data d F) (hp : Effective F p) (hq : Effective F q) (le : p ≤ q) :
    d p ≤ d q := by
  have := h.add (hq.sub hp le) hp
  rw [sub_add_cancel] at this
  rw [this]
  exact le_add_of_nonneg_left (Depth.nonneg _)

lemma lattice (h : Data d F) (hp : Effective F p) (hq : Effective F q) :
    (d (p ⊓ q)).sub = (d p).sub ⊔ (d q).sub ∧
    (d (p ⊔ q)).sub = (d p).sub ⊓ (d q).sub := by
  let r := p ⊓ q
  have hr : Effective F r := hp.inf hq
  have h₁ := hp.sub hr inf_le_left
  have h₂ := hq.sub hr inf_le_right
  have a := h.add h₁ hr
  have b := h.add h₂ hr
  rw [sub_add_cancel] at a b
  have hc := h.coprm h₁ h₂ (by rw [← inf_sub, sub_self])
  rw [a,b,Depth.add_sub, Depth.add_sub, ← Depth.onSub_sup, ← Depth.onSub_inf]
  constructor
  · rw [hc, Depth.onSub_top, Depth.down_unit]
  · have he : p ⊔ q = p-r+(q-r)+r := by
      rw [← add_left_cancel_iff (a := r), inf_add_sup]; abel
    have hd := hc.down_inf (𝟙_ A.C)
    simp only [Depth.down_unit] at hd
    rw [he, h.add (h₁.add h₂) hr, h.add h₁ h₂, Depth.add_sub, hd]

end Data

lemma World.data [Shifts A] (h : World A) (F : Level) : Data A.depth F where
  zero := A.depth_zero
  add hp hq := A.depth_add hp.nonneg hp.valid.1 hq.nonneg hq.valid.1
  cost hp := A.depth_cost hp.nonneg hp.valid.1
  coprm hp hq he := by
    have k := A.depth_inf hp.nonneg hp.valid.1 hq.nonneg hq.valid.1
    rw [he,A.depth_zero] at k
    exact k.symm
  action := h F

end BSD.H.Mat

end OAI.NumberTheory.BirchSwinnertonDyer
