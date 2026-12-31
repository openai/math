module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Fabric
public import OAI.NumberTheory.Langlands.BlochKato.TP.MigrationFleet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Insert
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HyperTransfer

/-!
# The migration map

Ambient map and strict w-comparison.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw

open Lens Filter Scale DC Function
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}


variable (U : Raw P b T) (I : ℕ → Type)

/-- Constant row family of the base fabrics on the batch. -/
abbrev strand (n : ℕ) (_ : I n) := U.base n

abbrev pool := T.fleet (U.strand I)

def migrate : (U.F I).A ⟶d (U.pool I).A :=
  T.insertLens (fun n _ => U.M n) insertDepth

lemma migrate_injective : Injective (U.migrate I).f :=
  T.insertLens_injective (fun n _ => U.M n) insertDepth

lemma migrate_eta (x : U.ambient I) :
    (U.migrate I).f (eta T.target.R _ x) =
      T.flock (fun n _ => eta (E n).R (U.M n)) x :=
  T.insertLens_eta _ _ x

lemma rep_migrate (m) (x : Dot m → U.ambient I) :
    ∀ᶠ ω in T.env, ∀ i, T.rep ((U.migrate I).f (burst T.target.R _ m x)) ω i =
      burst (E (T.idx ω)).R (U.M (T.idx ω)) _
        ((pad (insertDepth (T.idx ω)) (E (T.idx ω)).R _ m).f (fun k => T.rep (x k) ω i)) :=
  T.rep_insertLens _ _ m x

lemma migrate_map (V : Raw P b T)
    (f : ∀ n, I n → U.M n →ₗ[(E n).R] V.M n) (x) :
    (V.migrate I).f ((Lens.map (T.flock f)).f x) =
      (T.dcMap (fun n i => Lens.map (f n i))).f ((U.migrate I).f x) :=
  T.insertLens_map _ f x

variable {U}

lemma OK.reveals_base (h : U.OK) (n : ℕ) :
    (U.base n).Reveals (baseScore K) ((P.bar b).sat (U.X n)) (U.base n).A.id :=
  (P.dye_paint b (U.X n)).reveals (h.source n).toSeed

private lemma OK.reveal (h : U.OK) :
    (U.F I).Reveals (hyperScore I K) ((P.hbar I b).sat U.w) (U.F I).A.id :=
  (U.dye I).reveals h.w_source.toSeed

namespace OK

variable {I}

lemma migrate_w (h : U.OK) (d : HD I K) (x) :
    (U.migrate I).f x ∈ ((U.pool I).w d).space ↔ x ∈ ((U.F I).w d).space := by
  obtain ⟨m,z,rfl⟩ := burst_exists (show Lens.T T.target.R (U.ambient I) from x)
  rw [T.fleet_w _ (draw d), T.mem_lane]
  refine Iff.trans ?_ ((h.reveal I).burst_w d m z).symm
  simp_rw [fun j : Dot m => h.sat_w_eq _ _ ((draw d).add (draw_bill I K j)), take, T.mem_lane]
  rw [← eventually_all]
  apply eventually_congr
  have em : ∀ᶠ ω in T.env, m ≤ T.idx ω :=
    T.eventually (show ∀ᶠ n in uf.f, m ≤ n from uf_le (eventually_ge_atTop m))
  filter_upwards [U.rep_migrate I m z, em] with ω eq hm
  rw [@forall_comm (Dot m)]
  refine forall_congr' fun i => ?_
  rw [eq]
  exact (h.reveals_base _).pad_w _ (rowScore K _) m
    (fun k hk => row_block K _ k (lt_of_lt_of_le hk hm)) _ _

lemma comap_w (h : U.OK) (d : HD I K) :
    ((U.pool I).w d).comap (U.migrate I) = (U.F I).w d := by
  ext x
  exact h.migrate_w d x

lemma migrate_goes (h : U.OK) (I : ℕ → Type) :
    (U.F I).Goes (U.pool I) (U.migrate I) :=
  fun d => (h.comap_w d).ge

lemma map_W (h : U.OK) (d : HD I K) :
    ((U.F I).W d).map (U.migrate I).f = (U.pool I).W d := by
  let e n (_ : I n) := eta (E n).R (U.M n)
  have comp : (U.migrate I).f.comp (eta T.target.R (U.ambient I)) = T.flock e :=
    LinearMap.ext (U.migrate_eta I)
  have ww : (U.F I).W d =
      ((P.hbar I b).sat U.w d).map (eta T.target.R (U.ambient I)) :=
    (h.reveal I).W d
  rw [ww, ← Submodule.map_comp, comp, h.sat_w, take, ← T.lane_map, T.fleet_W _ (draw d)]
  apply congrArg
  funext n i
  exact ((h.reveals_base n).W _).symm

variable {c : Set (HD I K)} {c' : RowSeq I (Set (Paint K))}

lemma burst_images (h : U.OK) (hc : Cart c c') (d : HD I K) (m)
    (x : Dot m → U.ambient I)
    (hden : (U.migrate I).f (burst T.target.R _ m x) ∈ ((U.pool I).den c d).space)
    (j : Dot m) :
    (U.migrate I).f (eta T.target.R _ (x j)) ∈
      ((U.pool I).den c (d + (hyperScore I K).bill j)).space := by
  let e n (_ : I n) := eta (E n).R (U.M n)
  rw [T.fleet_den _ hc (draw d), T.mem_lane] at hden
  rw [U.migrate_eta, T.fleet_den _ hc ((draw d).add (draw_bill I K j)), T.mem_lane]
  have em : ∀ᶠ ω in T.env, m ≤ T.idx ω :=
    T.eventually (show ∀ᶠ n in uf.f, m ≤ n from uf_le (eventually_ge_atTop m))
  filter_upwards [U.rep_migrate I m x, T.rep_flock e (x j), hden, em] with ω bx ex hden hm i
  specialize hden i
  rw [bx] at hden
  rw [ex]
  exact ((h.reveals_base _).pad_den _ (rowScore K _) m
    (fun k hk => row_block K _ k (lt_of_lt_of_le hk hm))
    (c' _ i) (reps d _ i) (fun k => T.rep (x k) ω i)).mp hden j

lemma reflect_den (h : U.OK) (hc : Cart c c')
    (on_W : ∀ (e : HD I K) z, z ∈ (U.F I).W e →
      (U.migrate I).f z ∈ ((U.pool I).den c e).space → z ∈ ((U.F I).den c e).space)
    (d : HD I K) (x : (U.F I).A) (hx : x ∈ ((U.F I).w d).space)
    (hden : (U.migrate I).f x ∈ ((U.pool I).den c d).space) :
    x ∈ ((U.F I).den c d).space := by
  obtain ⟨m,y,rfl⟩ := burst_exists (show Lens.T T.target.R (U.ambient I) from x)
  have r := h.reveal I
  apply (r.burst_den c d m y).mpr
  intro j
  exact on_W _ _
    ((r.eta_W _ _).mpr ((r.burst_w d m y).mp hx j))
    (h.burst_images hc d m y hden j)

end OK
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw
