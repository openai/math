module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Plant
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Paste
import OAI.NumberTheory.HeckeWeil.AR.AreaCat
import OAI.NumberTheory.HeckeWeil.AR.Escape

/-!
# From wins and fixed families to seeds

The Hall points are fixed families, metric taken in any one sample.
The BT structure follows from the inherited area formula and completeness.
No extra convexity claim needed.

Interpret the witness displacement after undoing fusion. The asymptotic
literal tests are padded Cues.
-/
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge
open OAI.NumberTheory.HeckeWeil G AR C02 Mark Web Lat Loose
open scoped Classical

namespace Garden

variable {F : Frame} [Copies F] {S : Signals F}
  {τ : Type} {σ : Type 1} {r : σ → Meter S τ}

lemma tiny_unit (F : Frame) [Copies F] [Full F] : Tiny F.unit := by
  let I := Slots.of Unit
  obtain ⟨g,-⟩ := Full.realize (F.copy I) F.unit (fun ω => (F.write I ω).symm.trans
    ⟨fun _ => F.dot ω, fun _ => (), fun _ => rfl, fun _ => Subsingleton.elim ..⟩)
  exact ⟨I,⟨g⟩⟩

structure Zone (r : σ → Meter S τ) where
  k : Fixed r
  L : Layout τ
  here : σ
  tight : AllTight (r here).W
  win : LooseWindow (r here).W
  unit : Tiny F.unit

variable (d : Zone r)

abbrev root := F.unit ⌢ₘ d.L

@[ext] structure Pt (I : Slots) where
  ev : Family r (I ▤ root d)
  fixed : d.k.has ev

variable {d} {I : Slots}

lemma ev_injective (a : σ) : Function.Injective (fun x : Pt d I => x.ev a) := by
  intro x y h
  change x.ev a = y.ev a at h
  refine Pt.ext (funext fun b => dist_eq_zero.mp ?_)
  rw [d.k.dist_eq x.fixed y.fixed b a, h, dist_self]

instance : MetricSpace (Pt d I) :=
  MetricSpace.induced _ (ev_injective d.here) inferInstance

lemma iso (a : σ) : Isometry (fun x : Pt d I => x.ev a) :=
  Isometry.of_dist_eq (fun x y => d.k.dist_eq x.fixed y.fixed a d.here)

instance : CompleteSpace (Pt d I) := by
  refine Metric.complete_of_cauchySeq_tendsto fun x h => ?_
  choose y hy using fun a => cauchySeq_tendsto_of_complete ((iso a).uniformContinuous.comp_cauchySeq h)
  exact ⟨⟨y, d.k.closed (fun n => (x n).fixed) hy⟩, (iso d.here).tendsto_nhds_iff.mpr (hy _)⟩

instance : Zero (Pt d I) :=
  ⟨⟨0, d.k.origin _ ⟨I, ⟨(F.unitor _)⁻¹ᵍ⟩⟩⟩⟩

instance : LE (Pt d I) := ⟨fun x y => x.ev ≤ y.ev⟩
instance : LT (Pt d I) := ⟨fun x y => x.ev < y.ev⟩
instance : Max (Pt d I) := ⟨fun x y => ⟨_, d.k.sup x.fixed y.fixed⟩⟩
instance : Min (Pt d I) := ⟨fun x y => ⟨_, d.k.inf x.fixed y.fixed⟩⟩

instance : Lattice (Pt d I) :=
  Function.Injective.lattice Pt.ev (fun _ _ => Pt.ext) .rfl .rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : ShiftLat (Pt d I) where
  len x := len (x.ev d.here)
  len_mono _ _ h := len_mono (h d.here)
  len_val x y := len_val (x.ev d.here) (y.ev d.here)
  shift x s := ⟨_, d.k.shift s x.fixed⟩
  rate := rate ((r d.here).W (I ▤ root d))
  rate_nonneg := rate_nonneg
  shift_zero x := Pt.ext (funext fun a => shift_zero (x.ev a))
  shift_shift x s t := Pt.ext (funext fun a => shift_shift (x.ev a) s t)
  len_zero := len_zero (X := (r d.here).W (I ▤ root d))
  len_shift x s := len_shift (x.ev d.here) s
  shift_mono s _ _ h a := shift_mono s (h a)
  monotone_shift x _ _ h a := monotone_shift (x.ev a) h

lemma area : AreaMetric (Pt d I) := by
  let X := (r d.here).W (I ▤ root d)
  let _ := d.tight
  exact ⟨fun x y => (BT.areaMetric X).integrable (x.ev d.here) (y.ev d.here),
    fun x y => (BT.areaMetric X).dist_sq (x.ev d.here) (y.ev d.here)⟩

instance : BT (Pt d I) := area.bt

variable (d)

def rows : Cell (Pt d) where
  stack K I x := ⟨_, d.k.act (arrayFuse K I _) (d.k.stack K (fun j => (x j).fixed))⟩
  perm I J e x := ⟨_, d.k.act (arrayPerm I J _ e) x.fixed⟩
  mix I g x := ⟨_, d.k.mix I d.unit g x.fixed⟩

lemma win {s t : ℝ} (h : s < t) :
    (rows d).Win (fun _ => anchor s) (fun _ => anchor t) := by
  have w := d.win (root d) (anchor s) (anchor t) (monotone_shift _ h.le)
  simp only [lstk_anchor] at w
  obtain ⟨V, _, _, c⟩ := w
  obtain ⟨c⟩ := c
  exact ⟨V, _, _, ⟨{
    rel x B := c.rel (x.ev d.here) B
    total x h k := c.total _ (h d.here) (k d.here)
    uniq h k := ev_injective d.here (c.uniq h k)
    bot := c.bot
    top := c.top
    inf h k := c.inf h k
    sup h k := c.sup h k
    stack K I {x} _ hx := c.stack K I (x := fun j => (x j).ev d.here) hx
    perm I J e _ _ h := c.perm I J e h
    mix I g _ _ h := c.mix I g h
  }⟩⟩

@[instance_reducible] def hall : Sep.Hall where
  Pt := Pt d
  rate_one I := rate_one (W := (r d.here).W) (I ▤ root d)
  rows := rows d
  win := win d
  dist_perm I J e x y := dist_act _ (arrayPerm I J _ e) (x.ev d.here) (y.ev d.here)
  dist_mix I g x y := dist_lmix I g (x.ev d.here) (y.ev d.here)
  dist_stack K I x y := by
    change dist (arrayFuse K I _ ▷ᵍ lstk K (fun i => (x i).ev d.here))
      (arrayFuse K I _ ▷ᵍ lstk K (fun i => (y i).ev d.here)) ^ 2 = _
    rw [dist_act, dist_lstk]; rfl
  perm_shift I J e x s := Pt.ext (funext fun a => act_shift (arrayPerm I J _ e) (x.ev a) s)
  mix_shift I g x s := Pt.ext (funext fun a => lmix_shift I g (x.ev a) s)
  stack_shift K I x s := by
    refine Pt.ext (funext fun a => ?_)
    change arrayFuse K I _ ▷ᵍ lstk K (fun i => shift ((x i).ev a) s) = _
    rw [lstk_shift, act_shift]; rfl

lemma witness {q : Sep.Request} {α : τ → Type} [∀ t, Fintype (α t)]
    {pt : ∀ a, Paint (r a).W α}
    (h : d.k.Supports pt) (b : ∀ a, BoxLaws (pt a))
    (w : Sep.Wins q (fun I x y => dist (pt d.here d.L I x) (pt d.here d.L I y))) :
    Nonempty ((hall d).Witness q) := by
  let p (I : Slots) (x : QBox I (d.L.Letters α)) : Pt d I :=
    if hx : x.Good then ⟨_, d.k.act (cancel F I d.L)⁻¹ᵍ (h d.L I x hx)⟩ else 0
  have ev {I : Slots} {x : QBox I (d.L.Letters α)} (hx : x.Good) (a) :
      (p I x).ev a = (cancel F I d.L)⁻¹ᵍ ▷ᵍ pt a d.L I x := by
    simp only [p, dite_eq_left hx]
  refine w (hall d) p ?laws ?dist
  case dist =>
    intro I x y hx hy
    change dist ((p I x).ev d.here) ((p I y).ev d.here) = _
    rw [ev hx, ev hy, dist_act]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I x y hx hy hxy a
    rw [ev hx, ev hy]
    exact act_mono _ _ ((b a).mono _ _ _ _ hx hy hxy)
  · intro I
    refine Pt.ext (funext fun a => ?_)
    rw [ev (QBox.good_units ..), (b a).units, act_zero]
    rfl
  · intro I J e x hx
    refine Pt.ext (funext fun a => ?_)
    change _ = arrayPerm I J _ e ▷ᵍ (p I x).ev a
    rw [ev (hx.perm e), (b a).perm _ _ _ e x hx, ev hx]
    rw [← act_seq, ← act_seq]
    congr 1
    mark_chase [cancel]
  · intro I g x hx
    refine Pt.ext (funext fun a => ?_)
    change _ = lmix I g ((p I x).ev a)
    rw [ev (hx.mix g), (b a).mix _ _ g x hx, ev hx]
  · intro K I x hx
    refine Pt.ext (funext fun a => ?_)
    change _ = arrayFuse K I _ ▷ᵍ lstk K (fun i => (p I (x i)).ev a)
    rw [ev (QBox.good_stack hx), (b a).stack _ _ _ x hx,
      funext (fun i => ev (hx i) a), ← act_lstk]
    rw [← act_seq, ← act_seq]
    congr 1
    mark_chase [cancel]
  · intro I s x hx
    refine Pt.ext (funext fun a => ?_)
    change _ = shift ((p I x).ev a) s
    rw [ev (hx.shift s), (b a).shift _ _ s x hx, ev hx, act_shift]

variable {d} {J : Slots}

def peel (x : Pt d (I.prod J)) : Family r (I ▤ J ▤ root d) :=
  fun a => (arrayFuse I J _)⁻¹ᵍ ▷ᵍ x.ev a

lemma peel_iso (a : σ) : Isometry (fun x : Pt d (I.prod J) => peel x a) :=
  Isometry.of_dist_eq fun x y => (dist_act _ _ _ _).trans ((iso a).dist_eq x y)

lemma peel_fixed (x : Pt d (I.prod J)) : d.k.has (peel x) :=
  d.k.act _ x.fixed

lemma peel_literal {z : ℝ → Pt d (I.prod J)} (h : (hall d).Literal _ z) :
    Literal d.k (fun t => peel (z t)) := by
  let P := I.prod J
  let U := Slots.of Unit
  let fuse := arrayFuse P U (root d)
  let perm := arrayPerm (P.prod U) P (root d) (Equiv.prodPUnit P)
  let inv := (arrayFuse I J (root d))⁻¹ᵍ
  obtain ⟨-,u,g,C,h⟩ := h
  let x (t : ℝ) : Pt d P :=
    (rows d).mix P g ((hall d).diag P fun j => t * u j)
  let m := Cue.act inv.1 (.mix P g
    (.act perm.1 (.act fuse.1 (.stack P fun j => .anchor _ (u j)))))
  have run (t) (a) : pad d.L (m.run (base (r a).W) t) = peel (x t) a := by
    simp only [m, Cue.run]
    rw [← pad_act _ (.refl _), pad_mix, ← pad_act _ (.refl _), ← pad_act _ (.refl _), pad_stack]
    simp only [anchor, pad_shift, pad_zero]
    rfl
  refine ⟨m, fun t _ => ?_, fun a => ⟨C, fun t ht => ?_⟩⟩
  · rw [funext (run t)]
    exact peel_fixed _
  · rw [run]
    exact ((peel_iso a).dist_eq ..).trans_le (h t ht)

lemma peel_perm (K : Slots) (x : Pt d (I.prod J)) (a : σ) :
    let e := (Equiv.prodAssoc K I J).symm
    let v := (rows d).perm (K.prod (I.prod J)) ((K.prod I).prod J) e
      ((hall d).rep K x)
    arrayFuse (K.prod I) J _ ▷ᵍ
      ((looseCell (r a).W (J ▤ root d)).stack K I (fun _ => peel x a)) = v.ev a := by
  intro e v
  change arrayFuse (K.prod I) J _ ▷ᵍ arrayFuse K I _ ▷ᵍ lstk K (fun _ => peel x a) =
    arrayPerm _ ((K.prod I).prod J) (root d) e ▷ᵍ arrayFuse K (I.prod J) _ ▷ᵍ lstk K (fun _ => x.ev a)
  unfold peel
  rw [← act_lstk K _ (fun _ => x.ev a), ← act_seq, ← act_seq, ← act_seq]
  congr 1
  mark_chase [e]
  intro ω k i j
  rw [Frame.eval_inv F (F.fuse I J)]
  conv_lhs => rw [← Copies.eval_fuse I J, Equiv.symm_apply_apply]
  rw [Frame.eval_assoc, Frame.eval_inv_assoc, Frame.eval_par, Frame.eval_id, Copies.eval_fuse,
    Frame.eval_inv_assoc, Frame.eval_par, Frame.eval_id, Copies.eval_fuse, Copies.eval_fuse,
    Copies.eval_perm]
  rfl

lemma peel_dp {m : ℕ} [NeZero m] (x : Pt d ((Sep.slots m).prod J)) (a : σ)
    (hf : FuseMix (r a).W) (n : ℕ) [NeZero n] (g : Sep.Mixer n m) :
    looseDispl (peel x a) n g = (hall d).dp (Sep.slots n) (Sep.slots m) J g x := by
  let P := (Sep.slots n).prod (Sep.slots m)
  unfold looseDispl; dsimp only
  rw [← dist_act _ (arrayFuse P J (root d)), hf P J _ g, peel_perm]
  exact (iso a).dist_eq _ ((rows d).mix (P.prod J) (extendGL P J g) _)

def sprout {q : Sep.Request} (w : (hall d).Witness q) (hf : ∀ a, FuseMix (r a).W) :
    Sprout d.k q (Pt.ev w.y) where
  names := w.rays
  z i t := peel (w.z i t)
  zero i a := by
    rw [w.zero]
    exact inv_act ..
  fixed i t := peel_fixed _
  literal i := peel_literal (w.literal i)
  ray i a _ _ h j := by
    rw [(peel_iso a).dist_eq, (peel_iso a).dist_eq]
    exact (w.literal i).1 h j
  bound i a t ht := by
    obtain ⟨h,j⟩ := w.bound i t ht
    unfold peel
    rw [← act_shift, ← act_shift]
    exact ⟨act_mono _ _ (h a), act_mono _ _ (j a)⟩
  separates a t ht ht' := by
    intro x
    let v := Finset.univ.sup' Finset.univ_nonempty (fun i => w.z i t)
    have hx : peel v a = x :=
      Finset.apply_sup'_eq_sup'_comp _ (fun p => peel p a)
        (fun p q => act_sup _ (p.ev a) (q.ev a))
    rw [← hx]
    simp only [peel_dp _ _ (hf a)]
    exact w.separates t ht ht'

end Garden
open Garden

public theorem providePlanting : Planting where
  plant := by
    intro F _ _ S τ α _ σ _ D₀ req r pt k j hk
    let ok (t : τ) := D₀ (req t).p ≤ (req t).D
    have each (t) : ∃ (I : Slots) (y : Family r (I ▤ (F.unit ⌢ₘ Layout.one t))),
        k.has y ∧ (∀ a, Capped (y a)) ∧ (ok t → Nonempty (Sprout k (req t) y)) := by
      by_cases ht : ok t
      · obtain ⟨a,ha⟩ := j.wins t ht
        let d : Zone r := ⟨k, .one t, a, j.tight a, j.win a, tiny_unit F⟩
        obtain ⟨w⟩ := witness (q := req t) d hk j.box (by convert ha using 1)
        refine ⟨w.i, Pt.ev w.y, Pt.fixed w.y, fun b => ?_, fun _ => ⟨sprout w j.fuse⟩⟩
        obtain ⟨_,_,lo,hi⟩ := w.capped
        exact ⟨_,_,lo b, hi b⟩
      · exact ⟨Slots.of Unit, 0, k.origin _ ⟨_,⟨(F.unitor _)⁻¹ᵍ⟩⟩, fun _ => capped_zero,
          fun h => (ht h).elim⟩
    choose D y f c s using each
    exact ⟨⟨D,y,f,c,fun t h => (s t h).some⟩⟩

end OAI.NumberTheory.BSD.RADCOM.Enlarge
