module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Envelope.Pool
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BatchPerm
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Price on a word type

The copy at one word can be replicated along a diagonal leg on all
sites, then placed into each word of the type. Wire permutations
controlled by this leg are price-free.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac IsoA
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C]

open Envelope

variable {H : Type} [Zero H] {p : Price C H} {good : C → Prop}
  {A B X Y : Ports C} {x : Job H A B} {y : Job H X Y}


namespace Envelope.Job

abbrev table (x : Job H A B) (w : Finset (H × ℝ)) (hw : w.Nonempty)
    (L : Type) [Finite L] : Job H A B where
  L := x.L × L
  F := x.F.prod (.diag w hw)
  s := fun i => x.s i.1
  f := fun i => x.f i.1

end Envelope.Job

namespace Price.Raw

variable (hp : p.Raw good)
include hp

private lemma table (hx : x.Ok good) (w) (hw) (L : Type) [Finite L] [Nonempty L] :
    (x.table w hw L).Ok good ∧
    (x.table w hw L).val p.score =
      x.val p.score + ↑(p.width w * Real.log (Nat.card L)) := by
  constructor
  · exact ⟨hx.source, hx.target, hx.scores.comp Prod.fst (fun _ => ⟨_, fun _ _ h => h.1⟩),
      fun _ => hx.runs _⟩
  let z : Job H (Ports.one (X := C)) .one :=
    ⟨L, .diag w hw, 0, fun _ => aid (tUnit C)⟩
  have hz : z.Ok good := ⟨.one, .one, .const _, fun _ => .id _⟩
  have eq : z.val p.score = _ := hp.score_diag (L := L) w hw
  rw [← eq, ← hp.score_tensor hx hz]
  simpa [Job.val, Job.tensor, z, tRUnit_nat] using hp.scored_base.rewire
    (hx.tensor hz) (Rewire.symm (.runit A)) (.runit B)

variable {r : Shape}

private lemma free_permute {K L : Type} (F : Format (H × ℝ) K)
    (w : Finset (H × ℝ)) (hw : w.Nonempty)
    [Finite L] (e : L → Equiv.Perm r.pos) (ha : A.On w) (a : A.Good good) :
    p.score.Free good (F.prod (.diag w hw)) (A.pow r) (A.pow r)
      (fun i => A.permute (e i.2)) := by
  induction A using Ports.induction with
  | one =>
    simp only [Ports.permute_one]
    exact hp.scored_base.free (.refl (Ports.one (X := C))) .one .one
  | leaf X t c =>
    have h := hp.base.good_pow a r
    exact hp.scored_base.free_control (F := F.prod (.diag w hw)) h h .leaf .leaf Prod.snd
      (fun _ _ hh => hh.2 (ha ()))
      (fun i => (Ports.leaf X t c).permute (e i)) (fun _ => Ports.permute_structural ..)
  | pair _ _ ih jh =>
    simp only [Ports.permute_pair]
    exact hp.scored_base.free_tensor (ih (fun i => ha (.inl i)) a.left)
      (jh (fun i => ha (.inr i)) a.right)

variable (d : Pool H good A B) (t : d.Types r)

omit hp in
private lemma index (j : d.Words t)
    (e : d.Words t → Equiv.Perm r.pos) (he : ∀ k i, k.val i = j.val (e k i)) :
    let g := fun u : (d.atWord j.val).L × (d.Words t) => d.stamp j.val (e u.2) u.1
    Set.range g = d.atType t ∧
      ∀ z u v, (d.total.pow r).F.eqAt z (g u) (g v) ↔
        ((d.atWord j.val).F.prod (.diag d.w d.pos)).eqAt z u v := by
  intro g
  have tag u : d.tag r (g u) = u.2.val := (funext (he u.2)).symm
  constructor
  · ext l
    constructor
    · rintro ⟨u, rfl⟩
      change d.sort _ = t
      rw [tag]
      exact u.2.property
    · intro h
      let k : d.Words t := ⟨_, h⟩
      obtain ⟨u, hu⟩ := (d.stamp_range _ (e k) l).mpr (funext (he k))
      exact ⟨(u, k), hu⟩
  rintro z ⟨u, k⟩ ⟨v, l⟩
  rw [Format.prod_eqAt, Format.diag_eqAt]
  by_cases hz : z ∈ d.w
  · constructor
    · intro h
      have ke : k = l := Subtype.ext <| (tag (u, k)).symm.trans <| Eq.trans
        (funext fun i => Format.direct_eqAt_tag _ d.pos _ d.onW _ _ _ hz (h i)) (tag (v, l))
      subst l
      exact ⟨(d.stamp_loc ..).mp h, fun _ => rfl⟩
    · rintro ⟨h, h'⟩
      have ke : k = l := h' hz
      subst l
      exact (d.stamp_loc ..).mpr h
  · exact iff_of_true (fun _ => Format.on_direct _ d.pos _ d.onW hz _ _)
      ⟨fun _ => d.onW _ hz _ _, fun h => (hz h).elim⟩

lemma price_type (j : d.Words t) :
    ((d.total.pow r).mask (d.atType t)).val p.score =
      (∑ᶠ i, (d.x (j.val i)).val p.score) + ↑(p.width d.w * Real.log (Nat.card (d.Words t))) := by
  let w := d.atWord j.val
  have hw : w.Ok good := hp.base.pack_ok d.source d.target (fun _ => d.ok _)
  have eq : w.val p.score = _ :=
    hp.scored_base.pack_val d.source d.target (fun _ => d.ok _)
  obtain ⟨hx, ex⟩ := hp.table hw d.w d.pos (d.Words t)
  rw [← eq, ← ex]
  choose e he using fun k : d.Words t => d.sort_eq.mp (k.property.trans j.property.symm)
  have a := hp.free_permute w.F _ d.pos e d.left d.source
  have b := (hp.free_permute w.F _ d.pos e d.right d.target).symm
  have : Finite (w.L × d.Words t) := (w.table d.w d.pos (d.Words t)).fin
  refine Eq.trans ?_ (hp.scored_base.transport (L := w.L × d.Words t) hx a b)
  let g := fun u : w.L × d.Words t => d.stamp j.val (e u.2) u.1
  obtain ⟨range, loc⟩ := index d t j e he
  have hm u : g u ∈ d.atType t := range ▸ Set.mem_range_self _
  refine hp.scored_base.pad (hp.scored_base.transport_le (L := w.L × d.Words t) hx a b).1
    (hp.base.pow_ok d.ok_total r).scores g loc ?_ ?_ ?_
  · intro u
    exact finsum_eq_of_bijective (e u.2) (e u.2).bijective fun _ => rfl
  · intro u
    refine (Set.indicator_of_mem (hm u) (d.total.pow r).f).trans ?_
    simpa using! congrArg (· ≫ₐ (B.permute (e u.2)).inv)
      (batch_permute A B (e u.2) (fun i => (d.x (j.val i)).f (u.1 i)))
  · exact fun _ h => Set.indicator_of_notMem (mt (Set.ext_iff.mp range _).mpr h) _

end Price.Raw

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
