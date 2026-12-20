module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Workbench
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Tone
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Coh
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.System
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.BoxQuotmodel
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-!
# Polynomial reading for arbitrary flat cut

Given X flat on the generic field pencil, the score uses its quotient,
with test extensions. Use these **raw** (not scaled) lengths to compute
colengths of cuts joining X with any plus kernels. This works with
positive-lattice palette events (clipped win readings), but also with
mask intersections used for signal.

* `music` is the polynomial system.
* `sample` is the colength.
* `sample_eq` is the general polynomial formula.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Pen Cones Eul
set_option linter.unusedSectionVars false

namespace Kit

variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
  {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
  {P : GoodSet} [W.RRegular P] {k : Kit T W P}
  {L : Arena T W P} {D : Finset Draw}
  [FrameLaw] [Coh.MarkerAPI] [Pen.Laws]

open OAI.NumberTheory.HeckeWeil.AR

abbrev fieldCut (L : Arena T W P) (D : Finset Draw) :=
  (L.fieldPen D).gen.FlatCut

abbrev basePen (L : Arena T W P) (D : Finset Draw) :=
  (L.fieldPen D).gen.quot

variable {X : HMat ℕ → W.G.Cut}

section
variable (k L D X)

def music : PSys := (basePen L D X).extSys k.Y.g Ob.rk

def backing : W.G.Cut := X (L.fieldPt D) * (W.η.ob (k.passive D)).full

def sample (J : Finset Probe) : ℝ :=
  (k.ghost L D).rk - len (J.sup (k.plus L D) ⊔ k.backing L D X)

/-- Cylinder extension, pencil with tests. -/
private abbrev cylinder := (k.bench L D).gen.cylR (L.fieldPen D).gen (k.testPen D).gen X

end

namespace Active
variable (h : k.Active L D)
include h

theorem support : (L.fieldPen D).supp = fieldAxes L.v.y D :=
  h.frame.slot.supp

variable (x : fieldCut L D X)
include x

theorem base_fine : (basePen L D X).Fine :=
  let g := h.workbench.gen.input
  ⟨x.quot g.ex, g.linear.quot x.toStable, g.nonempty⟩

theorem base_supp : (basePen L D X).supp = fieldAxes L.v.y D := h.support

theorem fresh : Fresh (basePen L D X).supp (edges D) :=
  h.base_supp x ▸ h.plays.fresh

theorem score : Score (fieldAxes L.v.y D) (L.fieldPt D) (k.music L D X) := by
  have t := k.tests.good_g.tuned
  have s := (h.base_fine x).sound_true
  have p := t.positive s (fun _ _ => Ob.rk_nonneg _) h.field_mem
  rw [← h.base_supp x]
  exact ⟨p.on, ⟨_, t.test, t.tensorial s⟩, _, p⟩

theorem music_empty {U} (hu : U ∈ L.fieldDom D) :
    k.music L D X ∅ U = ((basePen L D X).obj U).rk := by
  rw [music, k.tests.good_g.tuned.ext_empty (h.base_fine x).sound_true]
  exact (h.base_fine x).ex.ep_rank hu

private theorem bench_read {U} (hu : U ∈ (k.bench L D).gen.dom) :
    ((k.bench L D).gen.obj U).rk - len (k.cylinder L D X U) =
      k.music L D X (edges D) U := by
  have b := h.workbench.gen
  have f := h.fresh x
  have g := h.base_fine x
  have t := k.tests.good_g.tuned
  have p := (t.ready g f).product
  obtain ⟨z,iso,-⟩ := b.product.cylR_quot_iso p b.input.domain b.test.domain b.output.ex
    (t.prod_fine g f).ex x.toStable
  have ug : U ∈ ((basePen L D X).prod (k.Y.g (edges D))).dom := by
    rw [p.dom]; rw [b.product.dom] at hu; exact hu
  have eq := (iso.isIso hu).rk_eq
  rw [iso.src hu, iso.tgt hu] at eq
  rw [music, t.ext_eval g.sound_true f ug]
  exact (Ob.rk_quot ((b.extend x).le hu)).symm.trans eq

private theorem base_cylinder :
    k.backing L D X = k.cylinder L D X (L.anchor D) * (gspin W D).full := by
  change _ = k.cylinder L D X (L.fieldPt D + pinBase D) * _
  rw [backing, cylinder, (h.workbench.gen.extend x).split h.field_mem h.pin_mem,
    mul_assoc, passive, W.η.ob_mulT, Ob.full_mul]
  rfl

theorem sample_eq {J : Finset Probe} (s : J ⊆ probes D) :
    k.sample L D X J =
      k.music L D X (edges D) (L.anchor D + ∑ p ∈ J, p.d) *
        (∏ t ∈ D, spinRate t) / 2^J.card := by
  let Y U := k.cylinder L D X U * (gspin W D).full
  have c : (k.bench L D).gen.FlatCut (k.cylinder L D X) :=
    (h.workbench.gen.extend x).toFlatCut
  have y : (k.rig L D).gen.FlatCut Y := by
    rw [gen_rig]
    exact Palette.Laws.flat_right (Ob.flat _) c
  have t := h.gturns.sub s
  have eq := t.half h.gen_ex y (fun _ hp => h.gstable (s hp) c.toStable) (h.gpaid s)
  have o : (k.rig L D).gen.obj (L.anchor D) = k.ghost L D :=
    congrArg W.η.ob h.rig_obj
  rw [o] at eq
  rw [sample, h.base_cylinder x]
  refine eq.trans ?_
  have hu : L.anchor D + ∑ p ∈ J, p.d ∈ (k.bench L D).gen.dom :=
    h.gen_ex.upper h.rig_mem ((h.gen_ex.width h.rig_mem).add t.fee_width)
      (le_add_of_nonneg_right t.fee_nonneg)
  rw [gen_rig, tensR_obj, Ob.rk_mul]
  dsimp only [Y]
  rw [show fee J (k.gturn L D) = ∑ p ∈ J, p.d from rfl]
  rw [Cut.len_mul (c.le hu) le_rfl, Ob.len_full, ← sub_mul,
    h.bench_read x hu, ← h.compat.spin_rate W]

  rfl

private theorem prune {J : Finset Probe} (s : J ⊆ probes D) {S : Finset Edge}
    (hs : S ⊆ edges D) (jc : J.card = 2*D.card) (sc : S.card = D.card)
    {U : HMat ℕ} (hu : U.On (fieldAxes L.v.y D ∪ footprint S))
    (eu : L.fieldPt D + HMat.diagId (footprint S) + (∑ p ∈ J, p.d) = U) :
    k.sample L D X J = k.music L D X S U / ∏ t ∈ D, t.w.den := by
  let Z := edges D \ S
  have b : S ∪ Z = edges D := Finset.union_sdiff_of_subset hs
  have d : Disjoint S Z := Finset.disjoint_sdiff
  have f := b.symm ▸ h.plays.fresh
  have e : L.anchor D + (∑ p ∈ J, p.d) = U + HMat.diagId (footprint Z) := by
    change L.fieldPt D + HMat.diagId (footprint (edges D)) + _ = _
    rw [← b, footprint_union, HMat.diagId_union (f.batch.disjoint_footprint d), ← eu]
    abel
  obtain ⟨_,j,m⟩ := (h.score x).system
  rw [h.sample_eq x s, e, ← b,
    m.split (h.plays.fresh.subset hs) (f.tail d) hu (HMat.on_diagId _),
    test_unit j (f.tail d).batch]
  have zc : Z.card = 3 * D.card := by
    rw [Finset.card_sdiff_of_subset hs, sc, h.compat.card_edges]; omega

  rw [show Z.card = D.card + J.card by omega, pow_add, ← mul_assoc,
    mul_right_comm _ (2 ^ J.card), mul_div_cancel_right₀ _ (by positivity),
    mul_assoc, ← Finset.prod_const, ← Finset.prod_mul_distrib, div_eq_mul_inv,
    ← Finset.prod_inv_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro t _
  unfold spinRate Width.den
  ring

end Active
end Kit

namespace Draw

def keys (t : Draw) (i : Fin 4) (b : Bool) : Finset Probe :=
  {t.yProbe i b, t.zProbe i}

variable {t u : Draw} {D : Finset Draw}

theorem keys_sub (ht : t ∈ D) (i b) : t.keys i b ⊆ probes D := by
  simp [keys, Finset.insert_subset_iff, Probe.t, yProbe, zProbe, ht]

theorem of_keys {p i b} (hp : p ∈ t.keys i b) : p.t = t := by
  simp [keys] at hp; rcases hp with rfl | rfl <;> rfl

theorem keys_disjoint (hne : t ≠ u) (i b c) :
    Disjoint (t.keys i b) (u.keys i c) :=
  Finset.disjoint_left.mpr fun _ hp hp' => hne ((of_keys hp).symm.trans (of_keys hp'))

theorem probes_ne (t : Draw) (i b) : t.yProbe i b ≠ t.zProbe i := by
  simp [yProbe, zProbe]

theorem keys_card (t : Draw) (i b) : (t.keys i b).card = 2 := by
  simp [keys, probes_ne]

theorem keys_note (t : Draw) (i b) :
    HMat.diagId (t.edge i).supp + (∑ p ∈ t.keys i b, p.d) = t.note i b := by
  rw [keys, Finset.sum_pair (t.probes_ne i b), ← add_assoc]
  rfl

theorem keys_sup {B : Type*} [SemilatticeSup B] [OrderBot B] (f : Probe → B) (t : Draw) (i b) :
    (t.keys i b).sup f = f (t.yProbe i b) ⊔ f (t.zProbe i) := by simp [keys]

end Draw

namespace Kit

variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
  {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
  {P : GoodSet} [W.RRegular P] {k : Kit T W P}
  {L : Arena T W P} {D : Finset Draw}
  [FrameLaw] [Coh.MarkerAPI] [Pen.Laws]

open OAI.NumberTheory.HeckeWeil.AR

namespace Active

variable {X : HMat ℕ → W.G.Cut} {t u : Draw}

theorem tone (h : k.Active L {t}) (x : fieldCut L {t} X) (i b) :
    k.sample L {t} X (t.keys i b) = t.tone (k.music L {t} X) (L.fieldPt {t}) i b := by
  have m := Finset.mem_singleton_self t
  have g := h.plays.tuned m
  rw [Draw.tone, ← Finset.prod_singleton (f := fun t : Draw => t.w.den) t]
  refine h.prune x (Draw.keys_sub m i b) (Finset.singleton_subset_iff.mpr
    (in_edges m (t.edge_mem i))) (by simp [Draw.keys_card]) (by simp) ?_ ?_
  · rw [footprint_singleton]
    exact ((h.score x).supported.mono Finset.subset_union_left).add (g.note i b)
  · rw [footprint_singleton, add_assoc, t.keys_note]

theorem duet (h : k.Active L {t,u}) (x : fieldCut L {t,u} X) (hne : t ≠ u) (i b c) :
    k.sample L {t,u} X (t.keys i b ∪ u.keys i c) =
      t.duet u (k.music L {t,u} X) (L.fieldPt {t,u}) i b c := by
  have mt : t ∈ ({t,u} : Finset Draw) := by simp
  have mu : u ∈ ({t,u} : Finset Draw) := by simp
  have d := h.compat.harmony mt mu hne i i
  have ne : t.edge i ≠ u.edge i := by
    intro e; rw [e] at d
    exact Finset.disjoint_left.mp d (u.edge i).a_mem (u.edge i).a_mem
  have dj := Draw.keys_disjoint hne i b c
  rw [Draw.duet, div_div, mul_comm u.w.den,
    ← Finset.prod_pair (f := fun t : Draw => t.w.den) hne]
  refine h.prune x (Finset.union_subset (Draw.keys_sub mt i b) (Draw.keys_sub mu i c))
    (Finset.insert_subset (in_edges mt (t.edge_mem i)) (Finset.singleton_subset_iff.mpr
      (in_edges mu (u.edge_mem i)))) (by simp [Finset.card_union_of_disjoint dj, Draw.keys_card, hne])
    (by simp [ne, hne]) ?_ ?_
  · rw [footprint_insert, footprint_singleton]
    refine (((h.score x).supported.mono Finset.subset_union_left).add
      (((h.plays.tuned mt).note i b).mono ?_)).add (((h.plays.tuned mu).note i c).mono ?_) <;>
      gcongr <;> simp
  · rw [footprint_insert, footprint_singleton, HMat.diagId_union d, Finset.sum_union dj,
      ← t.keys_note, ← u.keys_note]
    abel

end Active
end Kit
end OAI.NumberTheory.BSD.RADCOM.Trials
