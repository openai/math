module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Tangent
public import OAI.NumberTheory.Langlands.BlochKato.TP.Desk
public import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.Paired
import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Limits

/-!
# Lifting marker operations to candidate solution columns

Fix flying operations on pro lattices. Use their homogenization
to build real columns that have the prescribed shape and growth.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner

open Studio Gait
open Filter Amp
open scoped NNReal ENNReal
attribute [local instance] ACloud.real

set_option autoImplicit false

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {D : Cadre K} {dye : D.Pigment}
variable {B : Braid D dye} {desk : Desk K} {d : Type}

variable (B desk d) in
/-- Flying operators, one family for each axis and marker label. -/
structure Flight where
  op (s : ℕ) (l : d) (k a : ℕ) :
    (D.piano 0).Full →ₗ[D.E.R] (D.tower (desk.page s k)).Full
  flies (s : ℕ) (l : d) :
    Flies (B.alto 0) (fun k => B.bass (desk.page s k)) (op s l)

/-- Reference scalar cloud: our domain for testing. -/
abbrev lamp (B : Braid D dye) (T : TanShift D.E) := B.keys.cloud T 0

namespace Flight

variable (f : Flight B desk d) (T : TanShift D.E) (act : Finset ℕ)

def tone (s : ℕ) (l : d) (k : ℕ) :
    (lamp B T).tame →ₗ[T.target.R] (B.cloud T (desk.page s k)).tame :=
  if s ∈ act then note (B.alto 0) T (fun k => B.bass (desk.page s k)) (f.op s l) k else 0

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma tone_grows (s : ℕ) (hs : s ∈ act) (l : d) (x : (lamp B T).tame) :
    (fun k => (f.tone T act s l k x).val) ∈
      (ACloud.pi fun k => (B.cloud T (desk.page s k)).reweight _ (w_pos k)).tame := by
  simp only [tone, ite_eq_left hs]
  refine (f.flies s l).note_tame T (fun k => by rw [B.bass_C, B.alto_C]) ?_ _ x
  intro C
  filter_upwards [g_beats 1 C, eventually_gt_atTop 0] with k a b
  exact (by simpa using a : _ ≤ Amp.g k).trans (g_le_w b.ne')

variable {J : Type} [Fintype J] (r : Echo.Radar K J) (y : Bard K d J)

def column : (lamp B T).tame →ₗ[T.target.R] (desk.concerto B T r).Score :=
  LinearMap.pi fun s => LinearMap.pi fun k => LinearMap.pi fun j =>
    ∑ i : Fin y.wide, (B.cloud T (desk.page s k)).tame.subtype ∘ₗ
      f.tone T act s (y.mark i) k ∘ₗ (lamp B T).action (y.ins j i)

private lemma column_def (x : (lamp B T).tame) (s k j) :
    f.column T act r y x s k j =
      ∑ i, (f.tone T act s (y.mark i) k ((lamp B T).act (y.ins j i) x)).val :=
  LinearMap.sum_apply _ (fun i => (B.cloud T (desk.page s k)).tame.subtype ∘ₗ
    f.tone T act s (y.mark i) k ∘ₗ (lamp B T).action (y.ins j i)) x

lemma column_apply (x : (lamp B T).tame) (s k j) :
    f.column T act r y x s k j =
      ∑ i, (y.ins j i • (f.tone T act s (y.mark i) k x)).val := by
  rw [column_def]
  exact Finset.sum_congr rfl (fun i _ => congrArg Subtype.val
    ((lamp B T).map_act _ _ _ _))

lemma column_off (x : (lamp B T).tame) {s} (hs : s ∉ act) :
    f.column T act r y x s = 0 := by
  funext k j
  rw [column_def]
  simp [tone, hs]
  rfl

lemma column_growth (x : (lamp B T).tame) :
    f.column T act r y x ∈ (ACloud.pi (desk.concerto B T r).line).tame := by
  refine ACloud.pi_tame_finite _ act _ (fun s hs => ?_)
    (fun s => f.column_off T act r y x)
  let seq := ACloud.pi fun k => (B.cloud T (desk.page s k)).reweight _ (w_pos k)
  have mem (j : J) : (fun k => f.column T act r y x s k j) ∈ seq.tame := by
    let fn (i) (k) := (f.tone T act s (y.mark i) k ((lamp B T).act (y.ins j i) x)).val
    have eq : (fun k => f.column T act r y x s k j) = ∑ i, fn i := by
      funext k
      rw [column_def, Finset.sum_apply]
    exact eq.symm ▸ seq.tame.sum_mem (fun i _ => f.tone_grows T act s hs _ _)
  intro c hc
  obtain ⟨m,u⟩ := ACloud.pi_few (fun _ : J => seq) .univ _ (fun j _ => mem j) c hc
  refine ⟨m, le_trans (T.target.valid.anti ?_) u⟩
  exact fun a ha k j => ha j (Finset.mem_univ _) k

end Flight
end OAI.NumberTheory.Langlands.BlochKato.TP.Banner
