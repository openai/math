module

public import OAI.NumberTheory.BSD.C04.RLim.Basic

/-!
# Constructing the rank lattice ultralimit

Sequences modulo vanishing rank, equivalently the strictification of
a sequence lattice with limiting valuation. `Params.target` gives such
a limit as an abstract rank lattice (with `RLim`).
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

universe i u v

namespace OAI.NumberTheory.BSD

section

variable {L : Type*} [Lattice L] (w : Val L)

def dSetoid : Setoid L where
  r x y := w.d1 x y ≤ 0
  iseqv.refl x := (w.d1_self x).le
  iseqv.symm {x y} h := (w.d1_comm y x).le.trans h
  iseqv.trans {x y z} h k := (w.d1_triangle x y z).trans (add_nonpos h k)

/-- Strictification w.r.t. a valuation, i.e. quotienting distance-zero. -/
def Strictify := Quotient (dSetoid w)

namespace Strictify

def mk : L → Strictify w := Quotient.mk _

lemma surj : Function.Surjective (mk w) := Quotient.mk_surjective

@[elab_as_elim]
lemma induction {P : Strictify w → Prop} (x) (h : ∀ y, P (mk w y)) : P x :=
  Quotient.inductionOn x h

lemma mk_eq {x y} : mk w x = mk w y ↔ w.d1 x y ≤ 0 :=
  ⟨Quotient.exact, @Quotient.sound _ (dSetoid w) x y⟩

instance : Max (Strictify w) :=
  ⟨Quotient.map₂ (· ⊔ ·) fun _ _ h _ _ k => (w.d1_sup_le ..).trans (add_nonpos h k)⟩

instance : Min (Strictify w) :=
  ⟨Quotient.map₂ (· ⊓ ·) fun _ _ h _ _ k => (w.d1_inf_le ..).trans (add_nonpos h k)⟩

instance : Lattice (Strictify w) :=
  Lattice.mk'
    (fun a b => induction w a fun x => induction w b fun y => congrArg (mk w) (sup_comm x y))
    (fun a b c => induction w a fun x => induction w b fun y => induction w c fun z =>
      congrArg (mk w) (sup_assoc x y z))
    (fun a b => induction w a fun x => induction w b fun y => congrArg (mk w) (inf_comm x y))
    (fun a b c => induction w a fun x => induction w b fun y => induction w c fun z =>
      congrArg (mk w) (inf_assoc x y z))
    (fun a b => induction w a fun x => induction w b fun y => congrArg (mk w)
      (show x ⊔ x ⊓ y = x from sup_inf_self))
    (fun a b => induction w a fun x => induction w b fun y => congrArg (mk w)
      (show x ⊓ (x ⊔ y) = x from inf_sup_self))

lemma mk_inf (x y) : mk w (x ⊓ y) = mk w x ⊓ mk w y := rfl

lemma mk_sup (x y) : mk w (x ⊔ y) = mk w x ⊔ mk w y := rfl

lemma mono : Monotone (mk w) := fun _ _ h => inf_eq_left.mp (congrArg (mk w) (inf_eq_left.mpr h))

instance [BoundedOrder L] : BoundedOrder (Strictify w) where
  top := mk w ⊤
  le_top x := induction w x fun _ => mono w le_top
  bot := mk w ⊥
  bot_le x := induction w x fun _ => mono w bot_le

instance : Len (Strictify w) :=
  ⟨Quotient.lift w fun _ _ h => sub_eq_zero.mp <| abs_nonpos_iff.mp <|
    (w.abs_sub_le_d1 ..).trans h⟩

lemma len_mk (x) : len (mk w x) = w x := rfl

instance : ValLat (Strictify w) where
  len_val a b := induction w a fun x => induction w b fun y => w.add x y
  len_mono := by
    intro a b
    refine induction w a fun x => induction w b fun y h => ?_
    rw [← inf_eq_left.mpr h]
    exact w.mono inf_le_right

instance : Strict (Strictify w) where
  strictMono_len := by
    intro a b h
    by_contra! h'
    apply h.ne
    have k : d1 a b ≤ 0 := by rwa [d1_of_le h.le, sub_nonpos]
    revert k
    exact induction w a fun _ => induction w b fun _ => (mk_eq w).mpr

end Strictify

end

variable {ι : Type i} {U : Ultrafilter ι} {k : ι → ℝ} {L : ι → Type u}

/-- A bounded family converges along an ultrafilter. -/
lemma ultra_tendsto {α : Type*} [TopologicalSpace α] [Preorder α]
    [Nonempty α] [CompactIccSpace α] {f : ι → α}
    (hl : IsBoundedUnder (· ≥ ·) U f)
    (hr : IsBoundedUnder (· ≤ ·) U f) :
    Tendsto f U (𝓝 (limUnder U f)) := by
  obtain ⟨a, ha⟩ := hl
  obtain ⟨b, hb⟩ := hr
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := a) (b := b)).ultrafilter_le_nhds' (U.map f)
    (ha.and hb)
  exact tendsto_nhds_limUnder ⟨x, hx⟩

namespace RLim

/-- Parameters needed to build the limiting rank lattice (in addition to
countable incompleteness of the ultrafilter). -/
structure Params (U : Ultrafilter ι) (k : ι → ℝ) (L : ι → Type u)
    [∀ i, ValLat (L i)] [∀ i, BoundedOrder (L i)] : Prop where
  nonneg : ∀ᶠ i in (U : Filter ι), 0 ≤ k i
  bot : Tendsto (fun i => k i * len (⊥ : L i)) U (𝓝 0)
  top : IsBoundedUnder (· ≤ ·) U (fun i => k i * len (⊤ : L i))

/-- A limiting lattice and its limit witness. -/
structure Target (U : Ultrafilter ι) (k : ι → ℝ) (L : ι → Type u) [∀ i, ValLat (L i)] where
  K : Type v
  [lat : RankLat K]
  r : RLim U k L K

attribute [instance] Target.lat

lemma Params.rank [∀ i, RankLat (L i)]
    (h : ∀ᶠ i in (U : Filter ι), 0 ≤ k i)
    (ht : IsBoundedUnder (· ≤ ·) U (fun i => k i * total (L i))) :
    Params U k L :=
  ⟨h, by simp only [len_bot, mul_zero]; exact tendsto_const_nhds, ht⟩

variable [∀ i, ValLat (L i)] [∀ i, BoundedOrder (L i)]

lemma params {K : Type*} [RankLat K] (r : RLim U k L K) : Params U k L :=
  ⟨r.nonneg, by simpa only [lim_bot, len_bot] using r.tendsto_len fun _ => ⊥,
    r.tendsto_top.isBoundedUnder_le⟩

namespace Params

variable (p : Params U k L)
include p

lemma tendsto (x : ∀ i, L i) :
    Tendsto (fun i => k i * len (x i)) U (𝓝 (limUnder U fun i => k i * len (x i))) :=
  ultra_tendsto
    (p.bot.isBoundedUnder_ge.mono_ge (p.nonneg.mono fun _ hi =>
      mul_le_mul_of_nonneg_left (len_mono bot_le) hi))
    (p.top.mono_le (p.nonneg.mono fun _ hi => mul_le_mul_of_nonneg_left (len_mono le_top) hi))

def val : Val (∀ i, L i) where
  eval x := limUnder U fun i => k i * len (x i)
  mono _ _ h := le_of_tendsto_of_tendsto (p.tendsto _) (p.tendsto _) <|
    p.nonneg.mono fun i hi => mul_le_mul_of_nonneg_left (len_mono (h i)) hi
  add x y := by
    refine tendsto_nhds_unique ((p.tendsto _).add (p.tendsto _)) ?_
    apply ((p.tendsto x).add (p.tendsto y)).congr
    simp [← mul_add, len_val]

/-- Limit into a strict valuated lattice without the freeness assumption. -/
def strict : RLim U k L (Strictify p.val) where
  lim := Strictify.mk p.val
  surj := Strictify.surj _
  lim_inf := Strictify.mk_inf _
  lim_sup := Strictify.mk_sup _
  tendsto_len := p.tendsto
  nonneg := p.nonneg

lemma nonempty_target [UFree U] : Nonempty (Target.{i,u,max i u} U k L) := by
  let := rankMetric (Strictify p.val)
  let := p.strict.complete fun _ _ => rfl
  let := RankLat.of (Strictify p.val)
    (tendsto_nhds_unique (p.strict.tendsto_len fun _ => ⊥) p.bot)
    (fun _ _ => rfl)
  exact ⟨⟨_, p.strict⟩⟩

/-- Build a rank-lattice limit. -/
def target [UFree U] : Target.{i,u,max i u} U k L := Classical.choice p.nonempty_target

end Params
end RLim
end OAI.NumberTheory.BSD
