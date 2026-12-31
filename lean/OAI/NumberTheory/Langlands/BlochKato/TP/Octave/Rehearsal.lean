module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Octave.Fee

/-! # Rehearse arch splitting -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {D : Cadre K} {R : Rates K}

namespace Octave

variable {u : Cadre.Chords} (A : Octave D u)

namespace Rehearsal

variable {A} (h : A.Rehearsal R) (T : TanShift D.E)
variable {i : ℕ} {a p : Pole K} {v d w : ℕ →₀ Pole K}
include h

lemma rise_proj (hd : BoxHigh D.b d) (l : d ≤ v) (x) :
    A.rise T d v ((A.lattice d).proj T x) =
    (A.lattice v).proj T (T.extend (D.boost u d v) x) :=
  (h.boost_lip hd l).map_proj T x

lemma cut_proj (s : BoxSplit D.b i a p v d w) (x) :
    A.cut T v d w ((A.lattice v).proj T x) =
    (A.lattice d).proj T (T.extend (D.shear u v d w) x) :=
  (h.shear_lip s).map_proj T x

lemma rise_refl (hd : BoxHigh D.b d) (x) : A.rise T d d x = x := by
  obtain ⟨x,rfl⟩ := (A.lattice d).proj_surjective T x
  rw [h.rise_proj T hd le_rfl]
  exact congrArg _ ((T.extend_eq_iff ..).mpr (Eventually.of_forall fun _ => h.eqp.boost_refl u _))

lemma rise_trans (hd : BoxHigh D.b d) (l : d ≤ v) (k : v ≤ w) (x) :
    A.rise T v w (A.rise T d v x) = A.rise T d w x := by
  obtain ⟨x,rfl⟩ := (A.lattice d).proj_surjective T x
  rw [h.rise_proj T hd l,h.rise_proj T (hd.mono l) k,h.rise_proj T hd (l.trans k)]
  congr 1
  rw [T.extend_eq_iff]
  filter_upwards [T.rep_extend (D.boost u d v) x,T.rep_extend (D.boost u d w) x] with ω e f
  rw [e,f,h.eqp.boost_trans u l k]

lemma cut_add (s : BoxSplit D.b i a p v d w) (x) :
    A.rise T d v (A.cut T v d w x) + A.rise T w v (A.cut T v w d x) = x := by
  obtain ⟨x,rfl⟩ := (A.lattice v).proj_surjective T x
  rw [h.cut_proj T s,h.cut_proj T s.symm,h.rise_proj T s.high s.le,
    h.rise_proj T s.symm.high s.symm.le, ← map_add]
  congr 1
  let y := T.extend (D.shear u v d w) x
  let z := T.extend (D.shear u v w d) x
  refine T.eq_of_eventually ?_
  filter_upwards [T.rep_extend (D.shear u v d w) x,T.rep_extend (D.shear u v w d) x,
    T.rep_extend (D.boost u d v) y,T.rep_extend (D.boost u w v) z,
    T.rep_add (T.extend (D.boost u d v) y) (T.extend (D.boost u w v) z)]
    with ω e f g k l
  rw [l,g,k,e,f,h.eqp.shear_add u s]

lemma cut_pair (s : BoxSplit D.b i a p v d w) (x y) :
    A.cut T v d w (A.rise T d v x + A.rise T w v y) = x := by
  obtain ⟨x,rfl⟩ := (A.lattice d).proj_surjective T x
  obtain ⟨y,rfl⟩ := (A.lattice w).proj_surjective T y
  rw [h.rise_proj T s.high s.le,h.rise_proj T s.symm.high s.symm.le, ← map_add,h.cut_proj T s]
  congr 1
  rw [T.extend_eq_iff]
  filter_upwards [T.rep_extend (D.boost u d v) x,T.rep_extend (D.boost u w v) y,
    T.rep_add (T.extend (D.boost u d v) x) (T.extend (D.boost u w v) y)] with ω e f g
  rw [g,e,f,h.eqp.shear_pair u s]

lemma cut_iff (s : BoxSplit D.b i a p v d w) (x y) :
    A.cut T v d w x = y ↔ x - A.rise T d v y ∈ LinearMap.range (A.rise T w v) := by
  constructor
  · rintro rfl
    exact ⟨_,(sub_eq_iff_eq_add'.mpr (h.cut_add T s x).symm).symm⟩
  · rintro ⟨z,hz⟩
    rw [sub_eq_iff_eq_add'.mp hz.symm]
    exact h.cut_pair T s y z

lemma rise_injective (hd : BoxHigh D.b d) (l : d ≤ v) :
    Function.Injective (A.rise T d v) := by
  refine hd.induct (fun e => Function.Injective (A.rise T d e)) ?_ ?_ l
  · intro x y hyp
    simpa only [h.rise_refl T hd] using hyp
  intro i a p r e w s k ih x y hyp
  rw [← h.rise_trans T hd k s.le, ← h.rise_trans T hd k s.le] at hyp
  have inj : Function.LeftInverse (A.cut T r e w) (A.rise T e r) := fun z => by
    simpa using h.cut_pair T s z 0
  exact ih (inj.injective hyp)

lemma thin (z : boxWidth D.b d i = 0) : Subsingleton (A.Plot T d) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨x,rfl⟩ := (A.lattice d).proj_surjective T x
  obtain ⟨y,rfl⟩ := (A.lattice d).proj_surjective T y
  congr 1
  exact T.eq_of_eventually (Eventually.of_forall fun _ =>
    BellTower.ext _ fun m _ => (h.eqp.box_thin (u.atM m) z).elim _ _)

theorem sounds : A.Sounds T where
  rise_refl := h.rise_refl T
  rise_trans := h.rise_trans T
  rise_injective := h.rise_injective T
  cut_iff := h.cut_iff T
  cut_add := h.cut_add T
  thin := h.thin T
  rise_ball hd l r hr x hx := by
    have b := (ACloud.bound_iff ..).mp (h.rise_bound T hd l) r hr x hx
    rw [ENNReal.ofReal_zero,nonpos_iff_eq_zero,ACloud.fee_zero_iff] at b
    exact b
  rise_bound := h.rise_bound T
  cut_bound s := h.cut_bound T s
  rise_tame hd l := (h.boost_lip hd l).tame T
  cut_tame s := (h.shear_lip s).tame T
  rise_lat hd l := (h.boost_lip hd l).map_lat T
  cut_lat s := (h.shear_lip s).map_lat T
  rise_proj := h.rise_proj T
  cut_proj := h.cut_proj T
  proj_boost := h.eqp.boost_val u
  proj_shear := h.eqp.shear_mem u

end Rehearsal
end Octave
end OAI.NumberTheory.Langlands.BlochKato.TP
