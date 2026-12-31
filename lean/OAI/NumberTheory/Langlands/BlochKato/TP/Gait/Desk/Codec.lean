module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Geo
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Pair
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.OpBasic

/-!
# Neat hyper stamp codec

Singleton port prefixes, replacement intermediate model
(compare LAU and AV).
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

open Scale Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

open Function Wing
open scoped Classical

variable {I : Batch} {R : Type} [Ring R] (d : Desk K) (F : Fabric R (HD I K))
  {x : ℕ} {u v : HP I K}

/-- Pulse → leaf code, intended for a neat stamp. -/
@[no_expose] def codec (x : ℕ) (u : HP I K) :
    F.W (d.Pad x u) →ₗ[R] (F.slot ∅ (d.leaf x u)).H 1 :=
  if h : Light F (d.leaf x u) (d.start I x) (d.Pad x u) then h.decode else 0

/-- The fabric admits the unary inertia tests with background widths
of this valid Desk. -/
structure Framed : Prop extends d.Valid where
  aligned : ∃ P : Packets K, F.Aligned (P.hbed I d.b)

variable {d F}

namespace Framed

lemma pos (h : d.Framed F) : F.Pos :=
  h.aligned.choose_spec.pos

lemma crt (h : d.Framed F) (x : ℕ) (hu : d.Neat u) (hv : 0 ≤ v) :
    F.CRT (d.start I x - d.leaf x u) (d.Pad x v - d.start I x) := by
  rw [leaf_fee, Pad_fee]
  exact h.aligned.choose_spec.covered x ((inf_comm ..).trans (d.spool_inf hv hu))

/-- Width-zero witness on a rectangular high twist. -/
lemma acyclic {P : Packets K} {b : ℕ → ℝ} (h : F.Aligned (P.hbed I b)) {a : HD I K}
    (ha : (P.hbar I b).High a) (r : a.2 = 0) (z : (P.hbed I b).w a x = 0)
    (i : ℤ) :
    (F.slot ∅ a).Van i := by
  apply ((DC.Hom.quasi_of_bijective _ (F.rf_empty_bij a)).van_iff _).mp
  have pays (U : Set ℕ) : (P.hbed I b).Pays U a.2 0 := by
    rw [r]
    exact ⟨le_rfl, fun _ _ => h.ok.free⟩
  rcases lt_or_ge i 1 with hi|hi
  · have cold : (P.hbed I b).Cold (↑({x} : Finset ℕ)) a := by
      refine ⟨0, pays _, ?_⟩
      simp [z]
    exact h.lower {x} cold i (by simpa)
  · have hot : (P.hbed I b).Hot ((∅ : Finset ℕ) : Set ℕ)ᶜ a :=
      ⟨0, pays _, fun j _ => by simpa using ha.2 j⟩
    exact h.upper ∅ hot i (by simpa using (show (0 : ℤ) < 1 by decide).trans_le hi)

lemma van_start (h : d.Framed F) (x : ℕ) (i : ℤ) :
    (F.slot ∅ (d.start I x)).Van i := by
  obtain ⟨P,hP⟩ := h.aligned
  exact acyclic (x := x) hP (h.start_high I P x) (start_rect ..) (by simp [start_width]) i

lemma van_Chamber (h : d.Framed F) (x : ℕ) (u : HP I K) (i : ℤ) :
    (F.slot ∅ (d.Chamber x u u)).Van i := by
  obtain ⟨P,hP⟩ := h.aligned
  exact acyclic (x := x) hP (h.Chamber_high P x le_rfl) (Chamber_rect ..)
    (by simp [Chamber_width]) i

lemma light (h : d.Framed F) (x : ℕ) (hu : d.Neat u) :
    Light F (d.leaf x u) (d.start I x) (d.Pad x u) := by
  refine ⟨h.pos, h.crt x hu hu.1, h.van_start .., ?_, h.van_start .., ?_⟩
  all_goals rw [leaf_fee]; exact h.van_Chamber ..

lemma codec_eq_decode (h : d.Framed F) (x : ℕ) (hu : d.Neat u) :
    d.codec F x u = (h.light x hu).decode :=
  dite_eq_left (h.light x hu)

lemma codec_bij (h : d.Framed F) (x : ℕ) (hu : d.Neat u) :
    Bijective (d.codec F x u) := by
  rw [h.codec_eq_decode x hu]
  exact Light.bijective _

lemma pairs (h : d.Framed F) (hu : d.Neat u) (p : F.W (d.Pad x u)) :
    Pairs F (d.leaf x u) (d.start I x) (d.Pad x u) (d.codec F x u p) p := by
  rw [h.codec_eq_decode x hu]
  exact Light.decode_spec _ _

lemma codec_eq_iff (h : d.Framed F) (hu : d.Neat u) (p : F.W (d.Pad x u)) (z) :
    d.codec F x u p = z ↔ Pairs F (d.leaf x u) (d.start I x) (d.Pad x u) z p :=
  ⟨fun e => e ▸ h.pairs hu p, fun k => (h.pairs hu p).unique k (h.light x hu).crt⟩

/-- Prefix criterion. -/
lemma codec_lower_iff (h : d.Framed F) (hu : d.Neat u) (hv : d.Neat v) (le : u ≤ v)
    (p : F.W (d.Pad x u)) (q : F.W (d.Pad x v)) :
    (F.up ∅ (d.leaf_anti x le)).H 1 (d.codec F x v q) = d.codec F x u p ↔
      (q : F.A) - p ∈ F.W (d.Chamber x u v) := by
  rw [(h.pairs hv q).compare (h.pairs hu p) _ (d.Pad_mono x le)
    (h.crt x hu hv.1) h.pos (h.van_start x 0), leaf_fee]
  rfl

end Framed

namespace Shared

variable {e : Desk K}

lemma framed (s : d.Shared x e) (h : d.Framed F) : e.Framed F where
  toValid := s.valid h.toValid
  aligned := by rw [← s.basis]; exact h.aligned

lemma codec_up (s : d.Shared x e) (h : d.Framed F) (hu : d.Neat u)
    (p : F.W (d.Pad x u)) :
    (F.up ∅ (s.leaf u)).H 1 (d.codec F x u p) =
      e.codec F x u (Submodule.inclusion (F.W_mono (s.Pad u)) p) := by
  apply Eq.symm
  apply ((s.framed h).codec_eq_iff (s.neat hu) _ _).mpr
  refine (h.pairs hu p).up (e.leaf_le_start x hu.1) (e.start_le_Pad x hu.1)
    (s.leaf u) (s.start I) ?_ (s.Pad u)
  rw [leaf_fee, leaf_fee]
  exact s.Chamber u u

/-- Cast-free form for sharing pages: use `s.stripe I k`, `s.bill`, `s.Page`. -/
lemma codec_up_of_eq (s : d.Shared x e) (h : d.Framed F) (hu : d.Neat u)
    (eq : u = v) (l : d.leaf x u ≤ e.leaf x v) (r : d.Pad x u ≤ e.Pad x v)
    (p : F.W (d.Pad x u)) :
    (F.up ∅ l).H 1 (d.codec F x u p) =
      e.codec F x v (Submodule.inclusion (F.W_mono r) p) := by
  subst v
  exact s.codec_up h hu p

end Shared

/-! ### Naturality under zero-fee operations -/

lemma Framed.codec_op {G : Fabric R (HD I K)} (h : d.Framed F) (g : d.Framed G)
    (op : F.Op G ∅ 0) (hu : d.Neat u)
    (p : F.W (d.Pad x u)) (q : G.W (d.Pad x u))
    (act : (op.diag _).f (res F ∅ _ p) = res G ∅ _ q) :
    (op.diag _).H 1 (d.codec F x u p) = d.codec G x u q := by
  apply Eq.symm
  apply (g.codec_eq_iff hu _ _).mpr
  obtain ⟨box,k⟩ := h.pairs hu p
  refine ⟨box, ?_⟩
  rw [← act]
  have commute {a b} (le : a ≤ b) (z : F.slot ∅ a) :
      (op.diag b).f ((F.up ∅ le).f z) = (G.up ∅ le).f ((op.diag a).f z) := by
    simp [Fabric.Op.diag, op.pre_apply, op.post_apply]
  exact k.map _ _ (op.diag _) (op.diag _) _ (commute box.xa) (commute box.xb)
    (commute box.az) (commute box.bz)

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
