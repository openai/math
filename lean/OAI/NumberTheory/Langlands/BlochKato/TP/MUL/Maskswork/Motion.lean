module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork.Powered
public import OAI.NumberTheory.Langlands.BlochKato.TP.SpinRaw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stroke
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Wand.WandSlot
import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork.Transform

/-!
# Mask motion laws

The raw criteria give intertwining of the masked action with the
individual strokes and row mixes here.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork

open DC Filter Studio Scale
open scoped ENNReal
open Pixel Studio.Fabric

private lemma comm_of_diag
    {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
    {F : Fabric R D} {c : Set D} {r : D}
    (p : Op F F c r) (q : Op F F c 0)
    (h : ∀ {d e} (l : d + r ≤ e) (x),
      (p.map l).f ((q.diag d).f x) = (q.diag e).f ((p.map l).f x)) :
    p.comp q = (q.comp p).pay (add_comm ..).le := by
  apply Op.ext
  intro d e k
  have de : d + r ≤ e := (congrArg (d + ·) (zero_add r)).ge.trans k
  rw [Op.pay_map, Op.comp_map p q (add_zero d).le de, Op.comp_map q p de (add_zero e).le]
  exact Hom.ext_apply (h de)

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
  {P : Packets K} {β : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}
  (U : Raw P β T)
variable {U}

section

variable {I : ℕ → Type}
variable {v : HR → Grid.Gauge U.system} {φ : Zrows I →+* (U.F I).A.End}
  (w : Powered v φ)
include w

theorem Powered.inter
    {x} {t : Toll K x} {m : U.Pen} (h : U.Stroke t m)
    (g : (U.dust I v).Wand (U.strokeRaw I m)) :
    w.masks.Inter ((g.carriesX (h.carriesRaw I w.br.ok)).op ∅) := by
  intro p z
  rw [Op.cut, Carries.restrict_op]
  apply comm_of_diag
  intro d e de
  let c := h.carriesRaw I w.br.ok
  exact (w.selects p).inter (w.selects p)
    (((c.op p.cuts).map de).f) _ Den.one
    (fun _ _ _ => (g.promotes (w.good_pair p) c).rep de)
    (Round.floor_round z) (Round.floor_round z)
    (w.ready.inter c t.stamp (t.draw I) (U.strokeBase m)
      (h.carriesBase w.br.ok) (row_map U I (fun n _ => m n))
      (lr p) (color p (Round.floor z)) de)

end

variable {I : Batch}
variable {v : HR → Grid.Gauge U.system} {φ : Zrows I →+* (U.F I).A.End}
  (w : Powered v φ)

private lemma flat (α : TimeGroup K → ℝ) (p : Duo I K)
    (fa : p.a.Flat) (fb : p.b.Flat)
    (z : Aqp p.cells) {n : ℕ} (hz : ∀ j, z.val n j = α (p.ζ j))
    (i j : I n) (d) :
    Sees (space U n) d ((pairL p).pieces n i) ((pairR p).pieces n i)
      (color p (Round.floor z) n i) =
    Sees (space U n) d ((pairL p).pieces n j) ((pairR p).pieces n j)
      (color p (Round.floor z) n j) := by
  let f (a b : Light.Lace K) (r : a.I) (s : b.I) :=
    ⌊(q n : ℝ) * α (a.tag r * (b.tag s)⁻¹)⌋
  let chart (a b : Light.Lace K) :=
    Sees (space U n) d ((clasp a).cuts (mark p.x)) ((clasp b).cuts (mark p.y)) (f a b)
  have e (l : I n) : color p (Round.floor z) n l =
      f (p.a.lace p.u n l) (p.b.lace p.u n l) := by
    funext r s
    change ⌊(q n : ℝ) * z.val n ⟨l, r, s⟩⌋ = _
    rw [hz]; rfl
  rw [e i, e j]
  exact congrArg₂ chart (fa.lace _ n i j) (fb.lace _ n i j)

theorem Powered.stirs
    (st : (U.dust I v).Stir (U.spin I w.br.ok))
    (α : TimeGroup K → ℝ) (p : Duo I K) (fa : p.a.Flat) (fb : p.b.Flat)
    (z : Aqp p.cells) (hz : ∀ᶠ n in uf.f, ∀ j, z.val n j = α (p.ζ j)) (u : I.Mix) :
    (w.masks.map p z).Stirs st.spinX st.spinX u := by
  apply (w.promotes p (Round.floor_round z)).stirs st st
  refine w.ready.stirs (color p (Round.floor z)) _ _ ?_ ?_ (lr p)
  · intro x
    unfold row
    rw [U.migrate_spin]
    exact T.rep_fleetSpin I U.base u _
  · filter_upwards [hz] with n hz i j _ d x y
    rw [flat α p fa fb z hz i j]
    exact id

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork
