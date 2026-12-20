module

public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.RankCone
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.ValConeAPI
import OAI.NumberTheory.HeckeWeil.AR.Rank

/-!
# Existence of rank ultralimits

We separate a valuation on a bounded lattice, then build a complete length lattice
as a metric ultraproduct. The input valuations need not be strict or normalized.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology
universe u v

section Separation
variable {L : Type u} [Lattice L] (v : Val L)

namespace ValSep

def rel : Setoid L where
  r x y := v.d1 x y ≤ 0
  iseqv := {
    refl := fun x => (v.d1_self x).le
    symm := fun h => (v.d1_comm ..).le.trans h
    trans := fun h h' => (v.d1_triangle ..).trans (add_nonpos h h')
  }

def Q := Quotient (rel v)
def mk (x : L) : Q v := Quotient.mk _ x

theorem onto : Function.Surjective (mk v) := Quotient.mk_surjective

instance : Max (Q v) := ⟨Quotient.map₂ (· ⊔ ·)
  (fun {_ _} h {_ _} h' => (v.d1_sup_le ..).trans (add_nonpos h h'))⟩

instance : Min (Q v) := ⟨Quotient.map₂ (· ⊓ ·)
  (fun {_ _} h {_ _} h' => (v.d1_inf_le ..).trans (add_nonpos h h'))⟩

instance : Lattice (Q v) := Lattice.mk'
  (Quotient.ind₂ fun a b => congrArg (mk v) (sup_comm a b))
  (fun x y z => Quotient.inductionOn₃ x y z fun a b c => congrArg (mk v) (sup_assoc a b c))
  (Quotient.ind₂ fun a b => congrArg (mk v) (inf_comm a b))
  (fun x y z => Quotient.inductionOn₃ x y z fun a b c => congrArg (mk v) (inf_assoc a b c))
  (Quotient.ind₂ fun a b => congrArg (mk v) (@sup_inf_self _ _ a b))
  (Quotient.ind₂ fun a b => congrArg (mk v) (@inf_sup_self _ _ a b))

instance : Len (Q v) := ⟨Quotient.lift v fun x y h =>
  sub_eq_zero.mp <| abs_nonpos_iff.mp ((v.abs_sub_le_d1 x y).trans h)⟩

theorem mono_len : StrictMono (len : Q v → ℝ) := by
  intro x y h
  obtain ⟨x, rfl⟩ := onto v x
  obtain ⟨y, rfl⟩ := onto v y
  have e : mk v (x ⊓ y) = mk v x := inf_eq_left.mpr h.le
  rw [← e]
  change v (x ⊓ y) < v y
  by_contra! hle
  apply h.ne
  rw [← e]
  apply Quotient.sound
  change v.d1 (x ⊓ y) y ≤ 0
  rw [v.d1_of_le inf_le_right]
  exact sub_nonpos.mpr hle

instance : ValLat (Q v) where
  len_mono := (mono_len v).monotone
  len_val := Quotient.ind₂ (fun a b => v.add a b)

instance : Strict (Q v) := ⟨mono_len v⟩

variable [BoundedOrder L]

instance : BoundedOrder (Q v) where
  top := mk v ⊤
  bot := mk v ⊥
  le_top x := by
    obtain ⟨x, rfl⟩ := onto v x
    exact inf_eq_left.mp (congrArg (mk v) (inf_top_eq x))
  bot_le x := by
    obtain ⟨x, rfl⟩ := onto v x
    exact sup_eq_right.mp (congrArg (mk v) (bot_sup_eq x))

def map : BoundedLatticeHom L (Q v) where
  toFun := mk v
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

end ValSep

/-- Every bounded lattice with length maps onto one with strict length. -/
public theorem exists_separation [BoundedOrder L] :
    ∃ (M : Type u) (_ : ValLat M) (_ : BoundedOrder M)
      (f : BoundedLatticeHom L M),
      Strict M ∧ Function.Surjective f ∧ ∀ x, len (f x) = v x :=
  ⟨_, _, _, ValSep.map v, inferInstance, ValSep.onto v, fun _ => rfl⟩

end Separation

namespace RankCone
variable {ι : Type u} {U : Ultrafilter ι} {r : ι → ℝ}
variable {L : ι → Type v}

section Val
variable [∀ i, ValLat (L i)] [∀ i, BoundedOrder (L i)]

theorem limVal (hr : ∀ᶠ i in U, 0 ≤ r i)
    (hb : Tendsto (fun i => r i * len (⊥ : L i)) U (𝓝 0))
    (ht : ∃ C, ∀ᶠ i in U, r i * len (⊤ : L i) ≤ C) :
    ∃ v : Val (∀ i, L i), ∀ x, Tendsto (fun i => r i * len (x i)) U (𝓝 (v x)) := by
  obtain ⟨C, hC⟩ := ht
  have ex (x : ∀ i, L i) : ∃ z, Tendsto (fun i => r i * len (x i)) U (𝓝 z) := by
    have he : ∀ᶠ i in U, r i * len (x i) ∈ Set.Icc (-1) C := by
      filter_upwards [hr, hC, hb.eventually_const_lt (show (-1 : ℝ) < 0 by norm_num)] with i hr hi hb
      exact ⟨hb.le.trans (mul_le_mul_of_nonneg_left (len_mono bot_le) hr),
        (mul_le_mul_of_nonneg_left (len_mono le_top) hr).trans hi⟩
    obtain ⟨z, -, hz⟩ := isCompact_Icc.ultrafilter_le_nhds' (s := Set.Icc (-1) C)
      (U.map fun i => r i * len (x i)) he
    exact ⟨z, hz⟩
  choose f hf using ex
  refine ⟨⟨f, fun {x y} h => ?_, fun x y => ?_⟩, hf⟩
  · exact le_of_tendsto_of_tendsto (hf x) (hf y)
      (hr.mono fun i hi => mul_le_mul_of_nonneg_left (len_mono (h i)) hi)
  · apply tendsto_nhds_unique ((hf (x ⊓ y)).add (hf (x ⊔ y)))
    refine ((hf x).add (hf y)).congr (fun i => ?_)
    rw [← mul_add, ← mul_add, Pi.inf_apply, Pi.sup_apply, len_val]

/-- Existence of rank ultralimit, in the maximum of source universes.
Only needs weak component valuations; bottom ranks tend to 0, top ranks bounded. -/
public theorem exists_surjective [FreeUl U] (hr : ∀ᶠ i in U, 0 ≤ r i)
    (hb : Tendsto (fun i => r i * len (⊥ : L i)) U (𝓝 0))
    (ht : ∃ C, ∀ᶠ i in U, r i * len (⊤ : L i) ≤ C) :
    ∃ (M : Type (max u v)) (_ : RankLat M) (c : RankCone U L M r),
      Function.Surjective c.lim := by
  obtain ⟨v, hv⟩ := limVal hr hb ht
  obtain ⟨M, vl, bo, f, st, surj, hf⟩ := exists_separation v
  have hlen x : Tendsto (fun i => r i * len (x i)) U (𝓝 (len (f x))) := hf x ▸ hv x
  let : MetricSpace M := {
    dist := d1
    dist_self := d1_self
    dist_comm := d1_comm
    dist_triangle := d1_triangle
    eq_of_dist_eq_zero := d1_eq_zero.mp
  }
  have hd : ∀ x y : M, dist x y = d1 x y := fun _ _ => rfl
  have : CompleteSpace M := by
    have cone : ValCone U ⊤ ⊤ (fun x y => f x = y) r := {
      bot := map_bot f
      top := map_top f
      src := fun _ => .of_forall fun _ => le_top
      tgt := fun _ => le_top
      sup := by rintro x _ y _ rfl rfl; exact map_sup f x y
      inf := by rintro x _ y _ rfl rfl; exact map_inf f x y
      exists_rep := fun _ => ⟨_, rfl⟩
      nonneg := hr
      tendsto_len := by rintro x _ rfl; exact hlen x
    }
    rw [completeSpace_iff_isComplete_univ, ← Set.range_eq_univ.mpr surj]
    exact cone.isComplete hd
  have hb' : len (⊥ : M) = 0 := by
    rw [← map_bot f]
    exact tendsto_nhds_unique (hlen ⊥) hb
  let := RankLat.of M hb' hd
  exact ⟨M, inferInstance, {
    lim := f
    nonneg := hr
    tendsto_len := hlen
    lim_bot := map_bot f
    lim_top := map_top f
    lim_inf := map_inf f
    lim_sup := map_sup f
  }, surj⟩

end Val

variable [∀ i, RankLat (L i)] [FreeUl U]

public theorem exists_surjective_rank (hr : ∀ᶠ i in U, 0 ≤ r i)
    (ht : ∃ C, ∀ᶠ i in U, r i * total (L i) ≤ C) :
    ∃ (M : Type (max u v)) (_ : RankLat M) (c : RankCone U L M r),
      Function.Surjective c.lim :=
  exists_surjective hr (by simp only [len_bot, mul_zero]; exact tendsto_const_nhds) ht

public theorem exists_surjective' (ht : ∃ C, ∀ᶠ i in U, total (L i) ≤ C) :
    ∃ (M : Type (max u v)) (_ : RankLat M) (c : RankCone U L M),
      Function.Surjective c.lim :=
  exists_surjective_rank (.of_forall fun _ => zero_le_one) (by simpa only [one_mul] using ht)

end RankCone
end OAI.NumberTheory.BSD.RADCOM
