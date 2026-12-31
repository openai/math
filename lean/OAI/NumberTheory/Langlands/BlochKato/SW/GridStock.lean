module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Profile
public import OAI.NumberTheory.Langlands.BlochKato.SW.Stock

/-!
# Grid stock

The aligned age condition requires actual matching on identical cells,
zero intersection on others, endpoints included according to half-open
convention. This follows directly for the profiles; no limit is needed.
Then drum facts through kernel compatibility and elementary moments.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Analysis.Langlands

open _root_.MeasureTheory Filter
open scoped Classical Topology
open Test

namespace GridSeat

variable {Δ : ℝ} {ρ : ℝ → ℝ}

private lemma agree {y} {e f : Side} {i j : ℕ} (d : 0 < Δ)
    (ip : 0 < i) (jp : 0 < j)
    (u : e.pitch y - i*Δ ∈ Set.Ico 0 Δ)
    (v : f.pitch y - j*Δ ∈ Set.Ico 0 Δ) :
    e = f ∧ i = j := by
  obtain ⟨ul,uu⟩ := u
  obtain ⟨vl,vu⟩ := v
  have ep : 0 < e.pitch y := (by positivity : 0 < i*Δ).trans_le (sub_nonneg.mp ul)
  have fp : 0 < f.pitch y := (by positivity : 0 < j*Δ).trans_le (sub_nonneg.mp vl)
  obtain rfl : e = f := by cases e <;> cases f <;> simp_all only [Side.pitch,id_eq] <;> linarith
  refine ⟨rfl,?_⟩
  have l : (i:ℝ) < j+1 := lt_of_mul_lt_mul_right (by linarith) d.le
  have r : (j:ℝ) < i+1 := lt_of_mul_lt_mul_right (by linarith) d.le
  exact le_antisymm (Nat.le_of_lt_succ (by exact_mod_cast l))
    (Nat.le_of_lt_succ (by exact_mod_cast r))

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {C : Reel K} {k : ℕ}

set_option backward.isDefEq.respectTransparency.types false in
lemma aligned {D s t} (d : 0 < Δ) (gs : GridSeat ρ Δ s) (gt : GridSeat ρ Δ t)
    (ns : s.Nice D) (nt : t.Nice D) {f g : Age (C.G k)}
    (ef : ∀ z : Patch.rel.X C k, f z = s.depth .rel z)
    (eg : ∀ z : Patch.rel.X C k, g z = t.depth .rel z) :
    Stencil.Aligned f g := by
  by_cases share : ∃ z : Patch.rel.X C k, z ∈ s.life .rel ∧ z ∈ t.life .rel
  · obtain ⟨z,u,v⟩ := share
    obtain ⟨i,ip,a,ap,e,σ,rfl⟩ := gs u.1.symm
    obtain ⟨j,jp,b,bp,e',σ',rfl⟩ := gt v.1.symm
    obtain ⟨rfl,rfl⟩ := agree d ip jp (e:=e) (f:=e') (y:=Patch.rel.y z)
      u.2.1 v.2.1
    right
    refine ⟨a/b, div_pos ap.1 bp.1, ?_⟩
    ext w
    rw [Age.smul_apply,ef,eg]
    simp only [Seat.depth,cell,Seat.life,Seat.h,Set.indicator]
    split
    · have := bp.1.ne'
      field_simp
    · rw [mul_zero]
  · left
    ext z
    rw [Age.inf_apply, Age.zero_apply,ef,eg]
    by_cases p : z ∈ s.life .rel
    · have q : z ∉ t.life .rel := fun q => share ⟨z,p,q⟩
      rw [Seat.depth_off q,min_eq_right (ns.nonneg ..)]
    · rw [Seat.depth_off p,min_eq_left (nt.nonneg ..)]

lemma playable {r : Roll K} {tax s}
    (p : Profiled C r ρ Δ tax) (g : GridSeat ρ Δ s) :
    Playable C r tax s := by
  by_cases e : s.patch = .rel
  · obtain ⟨_,_,_,h,_,_,rfl⟩ := g e
    exact p _ _ _ _ h
  · refine ⟨0, ⟨fun _ => 0, continuous_const, ⟨0,by simp⟩, by simp⟩,
      fun k z => ?_, fun _ ep => (e ep).elim⟩
    rw [map_zero, Age.zero_apply, Seat.depth_off (fun hz => e hz.1.symm)]

end GridSeat

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type}
  {H : Hall B T} {r : Roll K}

private lemma moments (h : H.Sound) (s : T) (f : Age B.C.base.G)
    (e : ∀ k (z : Patch.rel.X B.C k), B.C.pull k f z = (H.seat s).depth .rel z)
    (j : Bool) :
    ∃ v, ∀ k, H.total (fun a (z : a.X B.C k) =>
      a.fee j (a.y z) * (H.seat s).depth a z) = v := by
  have (a : Patch) : ∃ v, ∀ k, (∫ z, a.fee j (a.y z) * (H.seat s).depth a z
      ∂a.μ B.C k) = v := by
    cases a with
    | rel =>
      cases j
      · refine ⟨Age.H f, fun k => ?_⟩
        simp only [Patch.fee, Bool.false_eq_true, ↓reduceIte, one_mul, ← e]
        exact Age.H_pull (hq:=B.C.tr_surjective k) ..
      · refine ⟨Age.V f, fun k => ?_⟩
        simp only [← e]
        exact Age.V_pull (hq:=B.C.tr_surjective k) ..
    | axis i p =>
      simp only [(h.seat s).axis_depth,Patch.y,integral_const,Patch.μ]
      refine ⟨logPrime p * ((Patch.axis i p).fee j 0 * (H.seat s).axisDepth i p), fun k => ?_⟩
      exact congrArg (· * _) (phaseMeasure_real_univ ..)
  choose v hv using this
  exact ⟨∑ a ∈ H.patches, v a, fun k => Finset.sum_congr rfl fun a _ => hv a k⟩

lemma grid_drum {Δ : ℝ} {ρ : ℝ → ℝ}
    (h : H.Sound) (d : 0 < Δ) (p : Profiled B.C r ρ Δ H.tax)
    (g : ∀ s, GridSeat ρ Δ (H.seat s)) :
    ∃ drum : Drum T, ∃ f, drum.Fits H r f ∧ ∀ k s t, Stencil.Aligned (f k s) (f k t) := by
  choose f test rel tax using fun s => (g s).playable p
  choose mom v using fun s => moments h s (f s) (rel s)
  have ker k s z :
      (B.C.score r k).K (B.C.pull k (f s)) z =
      (B.C.baseScore r).K (f s) (B.C.blur k z) :=
    (B.C.compatible r k).K (test s) z
  refine ⟨⟨mom,fun s => (B.C.baseScore r).Q (f s)⟩,
    fun k s => B.C.pull k (f s),
    ⟨fun k s => rel s k, fun k s j => v s j k,fun k s => B.C.Q_pull r k (f s),
      fun k s => (B.C.compatible r k).test (test s),?_,?_⟩,
    fun k s t => GridSeat.aligned d (g s) (g t) (h.seat s) (h.seat t) (rel s k) (rel t k)⟩
  · intro k s z hz
    rw [ker]
    exact tax s (B.C.blur k z) hz.1.symm hz.2.1
  · intro s
    obtain ⟨C,b⟩ := (test s).choose_spec.bounded
    refine ⟨C,fun k z => ?_⟩
    rw [ker, Age.Score.K,dite_eq_left (test s)]
    exact b _

end OAI.NumberTheory.Langlands.BlochKato.SW
