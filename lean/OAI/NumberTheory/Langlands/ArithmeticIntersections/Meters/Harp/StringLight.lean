module

import OAI.NumberTheory.Langlands.BLine.HarmBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp.HarpLens

/-! # Lift old motions to marked chart choices

In the recovered price lattice, movements via strumming canonical
crates are light if they are equicontinuous in evaluations and
uniformly bounded in shift sandwiches, with constant evaluation rank.
This works even allowing any crates whose evaluation distance tends to zero
(from the specified lattice for any sequence of parameters). -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Patchwork Reel BLine CameraEye
open Filter
open scoped Ac PF.PrimeCentral Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] [Full B.R]
variable {p : Nat.Primes} {N D : Type}
variable (h : Harp B p N) (L : LabelCat B.R.Bs (Meters.Shelf D)) [L.Law]

open BTMetric Charts Price

variable {A : Row B.R.Bs} [LMS.RevalueAPI.{0}]

abbrev note (s : ℕ) (x : (B.prime p).Lat A.asB.bdl) := (h.sample s).pt (A := A.asB) x

variable (y : Ground p → (B.prime p).Lat A.asB.bdl)

/-- Motion criteria. -/
structure Even (V : Region p) (M r : ℝ) : Prop where
  bound {z} : pt z ∈ V → y z ∈ Set.Icc (shift 0 (-M)) (shift 0 M)
  rank {z} : pt z ∈ V → ∀ s, rk (h.note s (y z)) = r
  equi {z} : pt z ∈ V → ∀ δ > 0, ∀ᶠ z' in 𝓝 z,
    ∀ s, dist (h.note s (y z')) (h.note s (y z)) ≤ δ

def overString (M : ℝ) (v : ℕ → Ground p) : Set (Chord p A) :=
  {c | h.Tight M c ∧ Tendsto (fun s => dist (h.note s (c s).x) (h.note s (y (v s)))) haze.f (𝓝 0)}

abbrev stringLight (M : ℝ) : Fleck ℕ (Ground p) (h.film L).charts (L.inclR.row A) where
  x z := h.strum L (fun _ => Crate.canonical (y z))
  over v := h.strum L '' h.overString y M v

variable {h L y} {k : (h.film L).price.Recovery} (l : h.OldLens L k) {M : ℝ}

omit [LMS.RevalueAPI] in
private lemma abs_rk {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A : Row C} (x y : S A) :
    |rk x - rk y| ≤ dist x y := by
  simpa using abs_rk_sub_le_dist x y

omit [LMS.RevalueAPI] in
private lemma rk_join {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A : Row C}
    {x y : S A} {δ} (hx : dist x y ≤ δ) : rk (x ⊔ y) ≤ rk y + δ := by
  refine sub_le_iff_le_add'.mp ((le_abs_self _).trans ((abs_rk _ _).trans ?_))
  simpa only [sup_idem] using (dist_sup_right_le x y y).trans hx

include l

lemma OldLens.rank_note {c : Chord p A} (hc : h.Tight M c) :
    Tendsto (fun s => rk (h.note s (c s).x)) haze.f (𝓝 (k.r (h.strum L c))) := by
  simp_rw [note, Arith.Place.Eval.rank_pt]
  exact l.rank ⟨M,hc⟩

lemma OldLens.joint {c d : Chord p A} (hc : h.Tight M c) (hd : h.Tight M d) {δ : ℝ}
    (dist_le : ∀ᶠ s in haze.f, dist (h.note s (c s).x) (h.note s (d s).x) ≤ δ) :
    k.Joint (fun J => Real.exp (M/J)) δ (h.strum L c) (h.strum L d) := by
  let e : Chord p A := fun s => Crate.canonical ((c s).x ⊔ (d s).x)
  have he : h.Tight M e := by
    filter_upwards [hc,hd] with s a b
    exact ⟨l.canonical _, le_sup_of_le_left a.2.1, sup_le a.2.2 b.2.2⟩
  refine ⟨h.strum L e, l.mild he,
    l.left ⟨_,hc⟩ ⟨_,he⟩ (.of_forall fun _ => le_sup_left),
    l.left ⟨_,hd⟩ ⟨_,he⟩ (.of_forall fun _ => le_sup_right), ?_, ?_⟩
  · apply le_of_tendsto_of_tendsto (l.rank_note he) ((l.rank_note hc).add_const δ)
    filter_upwards [dist_le] with s hs
    change rk ((h.sample s).pt (A := A.asB) ((c s).x ⊔ _)) ≤ rk (h.note s (c s).x) + δ
    rw [Arith.Place.Eval.pt_sup, sup_comm]
    exact rk_join ((dist_comm ..).trans_le hs)
  · apply le_of_tendsto_of_tendsto (l.rank_note he) ((l.rank_note hd).add_const δ)
    filter_upwards [dist_le] with s hs
    change rk ((h.sample s).pt (A := A.asB) ((c s).x ⊔ _)) ≤ rk (h.note s (d s).x) + δ
    rw [Arith.Place.Eval.pt_sup]
    exact rk_join hs

variable {V : Region p} {r : ℝ}

lemma Even.light (hv : IsOpen V) (ey : h.Even y V M r) :
    (h.stringLight L y M).Light k haze.ultra V := by
  have tight {z} (hz : pt z ∈ V) : h.Tight M (A := A) (fun _ => Crate.canonical (y z)) :=
    .of_forall fun _ => ⟨l.canonical _, ey.bound hz⟩
  have rank {z} (hz : pt z ∈ V) : k.r ((h.stringLight L y M).x z) = r := by
    refine tendsto_nhds_unique (l.rank_note (tight hz)) ?_
    exact tendsto_const_nhds.congr fun s => (ey.rank hz s).symm
  refine ⟨(harmOn_const r).congr (fun x hx => (tendsto_comap.eventually (hv.eventually_mem hx)).mono
    fun _ hz => (rank hz).symm), ?_,
    _, fun hz => l.mild (tight hz), ?_, ?_⟩
  · rintro v hv _ ⟨c, ⟨hc, d⟩, rfl⟩
    refine (l.rank_note hc).congr_dist ?_
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ d
    filter_upwards [hv] with s hz
    rw [rank hz, ←ey.rank hz s, Real.dist_eq]
    exact abs_rk _ _
  · rintro v _ _ ⟨c,hc,rfl⟩
    exact l.mild hc.1
  · intro z hz δ hδ
    refine ⟨_, ey.equi hz (δ/2) (half_pos hδ), ?_⟩
    rintro v hv _ ⟨c,⟨hc,d⟩,rfl⟩
    apply l.joint (tight hz) hc
    filter_upwards [hv, d.eventually (ge_mem_nhds (half_pos hδ))] with s hs hle
    rw [dist_comm]
    exact (dist_triangle ..).trans ((add_le_add hle (hs.1 s)).trans_eq (add_halves δ))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp
