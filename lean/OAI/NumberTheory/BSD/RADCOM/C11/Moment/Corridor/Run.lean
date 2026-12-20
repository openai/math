module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.Free

/-!
# Running modifications over a passage

Fix a valid trial, passage and joint chart. Here we record the
per-stage modifications and braces, for each choice of parameter.
Also collect ingredients of the analytic Assay.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor
open Sheet Energy Filter
open scoped Topology

variable {B : Blocks} {v : Dims B} {u : Ultrafilter ℕ} [UPTheory]
  {C D : Sheet} [C.Length] [C.Complete] {F : (UP u (fun _ => C)).Map D}
  {r : Corridor F v} [D.Length] [D.Complete] [F.PP]
  {α : Type} [MeasurableSpace α] {T : Trial v α}

structure Run (r : Corridor F v) (T : Trial v α) where
  w : r.Limit
  p : Passage r
  ht : T.Valid
  hp : p.Valid T

namespace Run
open OAI.NumberTheory.HeckeWeil.AR

def δ (i : ℕ) : ℝ := (Trial.K i)⁻¹

section number
omit [UPTheory]

theorem K_one (i) : 1 ≤ Trial.K i := by simp [Trial.K]

theorem K_pos (i) : 0 < Trial.K i := zero_lt_one.trans_le (K_one i)

theorem δ_le (i k) : δ i ≤ Trial.K k :=
  (inv_le_one_of_one_le₀ (K_one i)).trans (K_one k)

theorem invKlim : Tendsto (fun i => (Trial.K i)⁻¹) atTop (𝓝 0) := by
  apply Tendsto.inv_tendsto_atTop
  exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

theorem δlim [FreeUl u] : Tendsto δ u (𝓝 0) := invKlim.mono_left (FreeUl.le_atTop u)

end number

variable (z : Run r T)

def P (j : Bool) : r.Joint := z.w.h.cols (z.p.Ip j)

def N (j : Bool) : r.Joint := z.w.h.cols (z.p.In j)

theorem colP (i j) : ((z.P j).A i).col = (z.p.stage i).P j := (z.hp.stageP i j).symm

theorem colN (i j) : ((z.N j).A i).col = (z.p.stage i).N j := (z.hp.stageN i j).symm

theorem strict (i) : Ribbon.Strict (r.s i) (z.p.stage i) := z.hp.stage i

abbrev raw (i) := ((r.s i).raw.lat (z.p.stage i).Y).test T.a

theorem raw_rk (i) : (z.p.stage i).Y.total.rk = T.rank :=
  ((z.w.h.stage i).rk_ribbon _).trans (z.hp.count i)

theorem raw_total (i) : (z.raw i).deg ⊤ = 0 :=
  (z.w.h.stage i).zero _ _

theorem raw_fin (i) : (z.raw i).EFin :=
  (z.w.h.stage i).rawFin _ z.ht.pd.nonneg

theorem tight : Deg.ENet u z.raw ∧ Deg.ETight u z.raw :=
  z.w.h.tight _ (Nat.card (z.p.stage 0).Y.I)
    (fun i => Nat.cast_injective ((z.hp.count i).trans (z.hp.count 0).symm)) _ z.ht.pd.nonneg

structure Mod (i k : ℕ) (H : (r.s i).Frame) : Prop where
  col : H.col = (z.p.stage i).Y
  brace : Ribbon.Bracing (z.p.stage i) false ((z.P false).A i) H T.a (Trial.K k) (δ i)

theorem mod_exists [C.Ab] (i k : ℕ) : ∃ H, z.Mod i k H :=
  let ⟨H, hc, hb⟩ := (z.strict i).brace (z.colP i false) z.ht.pd.nonneg
    (inv_pos.mpr (K_pos i)) (δ_le i k)
  ⟨H, hc, hb⟩

namespace Mod
variable {z} {i k : ℕ} {H : (r.s i).Frame} (h : z.Mod i k H)
include h

theorem rk : H.gr.rk = T.rank := by
  rw [H.rk, h.col, z.hp.count]

theorem ei [GradedEI.{1}] : H.lat.EI (T.rank • (r.s i).e) := by
  rw [← h.rk]
  have hs := Brace.small h.brace (δ_le _ _) (K_pos k).le
    (H.test_base _ z.ht.pd.nonneg) (H.test_total T.a) (z.raw_fin i)
  exact H.ei z.ht.pd hs

theorem tail (t : ℝ) (ht : Trial.K k < t) :
    (H.lat.test T.a).H t ≤ (z.raw i).H t ∧
      (H.lat.test T.a).put (-t) ≤ (z.raw i).put (-t) :=
  Brace.tail h.brace (δ_le _ _) (K_pos k).le H.full (H.test_total _) _ ht.le

end Mod

/-- Joint limit of modifications along a schedule. -/
def Batch (k : ℕ → ℕ) (X : r.Joint) : Prop :=
  ∀ i, z.Mod i (k i) (X.A i)

variable [F.LengthPreserving]

theorem Batch.rk {z : Run r T} {k} {X : r.Joint} (h : z.Batch k X) :
    X.obj.rk = T.rank :=
  tendsto_nhds_unique (X.tendsto_rk.congr fun i => (h i).rk) tendsto_const_nhds

omit [F.LengthPreserving] in
theorem batch [F.Total] {k : ℕ → ℕ} {A : ∀ i, (r.s i).Frame}
    (ha : ∀ i, z.Mod i (k i) (A i)) (hn : Deg.ENet u (fun i => (A i).lat)) :
    ∃ X : r.Joint, z.Batch k X ∧ A = X.A := by
  have hf : UP.Fits u (fun i => (A i).gr) :=
    UP.Fits.of_tendsto (tendsto_const_nhds.congr fun i => (ha i).rk.symm)
  exact ⟨⟨A, F.upLink hf, _, ⟨.of_forall fun _ => rfl, rfl⟩, netCost hn⟩, ha, rfl⟩

end Run
end OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor
