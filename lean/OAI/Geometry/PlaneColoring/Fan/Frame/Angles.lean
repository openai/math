module

public import OAI.Geometry.PlaneColoring.Fan.RawAngle
public import OAI.Geometry.PlaneColoring.Fan.Directions
public import OAI.Geometry.PlaneColoring.Fan.Model

/-!
# Fan bins are cyclically ordered and cover

The angles run through a full turn in six sectors. Within each sector,
the angles come in strictly increasing order of the low-bit phase index.
-/

open OAI.Tactic

public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Fan.Frame

open Set FiniteModel

variable {H : Cover} {l : Lot} (f : Frame H l)
variable {d e : D} {a b : Bin} {θ φ : ℝ}

lemma ray_angle_opp (hd : d.ok l) : ray (f.angle d.opp) = -ray (f.angle d) := by
  rw [← ray_add_three, ray_eq_ray_iff_coe, AddCircle.coe_add]
  exact RawAngle.opp (fun j => (f.phase j).α) hd.1

lemma ray_angle_rot (hd : d.ok l) : ray (f.angle d.rot) = ray (f.angle d + 1) := by
  rw [ray_eq_ray_iff_coe, AddCircle.coe_add]
  exact RawAngle.rot (fun j => (f.phase j).α) hd.1

lemma ray_angle_rotBack (hd : d.ok l) : ray (f.angle d.rotBack) = ray (f.angle d - 1) := by
  rw [ray_eq_ray_iff_coe, AddCircle.coe_sub]
  exact RawAngle.rotBack (fun j => (f.phase j).α) hd.1

lemma angle_opp (hd : d.ok l) :
    f.angle d.opp = f.angle d + if d < 24 then 3 else -3 := by
  have h := hd.k_opp
  rw [angle, angle, D.j_opp]
  split <;> split at h <;> try contradiction
  all_goals rw [h]; push_cast; ring

lemma nextAngle_opp (hd : d.ok l) :
    f.nextAngle d.opp = f.nextAngle d + if d < 24 then 3 else -3 := by
  have h := hd.k_opp
  rw [nextAngle, nextAngle, hd.next_opp, D.j_opp, D.j_opp]
  split at h
  · rename_i a; rw [ite_eq_left a, h]; push_cast; ring
  · rename_i a; rw [ite_eq_right a, h]; push_cast; ring

lemma mono {i j : J} (hij : i ≤ j) (hj : j < h l) : (f.phase i).α ≤ (f.phase j).α := by
  rcases (BitVec.le_def.mp hij).eq_or_lt with eq | lt
  · rw [BitVec.toNat_inj.mp eq]
  exact (f.lt lt hj).le

lemma angle_zero : f.angle 0 = (f.phase 0).α := by rw [angle, D.zero_j, D.zero_k]; simp

lemma angle_lower (hd : d.ok l) : f.angle 0 + d.k.toNat ≤ f.angle d := by
  rw [angle_zero, angle]
  gcongr
  exact f.mono (Nat.zero_le _) hd.2

lemma lt_nextAngle (hd : d.ok l) : f.angle d < f.nextAngle d := by
  rw [angle, nextAngle]
  split
  next h =>
    rw [add_zero]
    gcongr
    apply f.lt _ hd.next.2
    rw [BitVec.lt_def, (hd.next_same h).2]; omega
  next h =>
    rw [(hd.next_other h).1]
    linarith [f.span hd.2]

lemma next_upper (hd : d.ok l) :
    f.nextAngle d ≤ f.angle 0 + d.k.toNat + 1 := by
  rw [angle_zero, nextAngle]
  split
  · linarith [f.span hd.next.2]
  next h => rw [(hd.next_other h).1]

lemma angle_mem (hd : d.ok l) : f.angle d ∈ Ico (f.angle 0) (f.angle 0 + 6) := by
  have hk : (d.k.toNat : ℝ) ≤ 5 := by exact_mod_cast (Nat.le_of_lt_succ hd.k : d.k.toNat ≤ 5)
  constructor
  · linarith [f.angle_lower hd]
  · linarith [f.lt_nextAngle hd, f.next_upper hd]

lemma nextAngle_le (hd : d.ok l) (he : e.ok l) (hde : d < e) :
    f.nextAngle d ≤ f.angle e := by
  rw [BitVec.lt_def, d.toNat_parts, e.toNat_parts] at hde
  by_cases hkl : d.k.toNat < e.k.toNat
  · have : (d.k.toNat : ℝ) + 1 ≤ e.k.toNat := by exact_mod_cast hkl
    linarith [f.next_upper hd, f.angle_lower he]
  have hj := e.j.isLt
  have hk : d.k.toNat = e.k.toNat := by omega
  have hlt : d.j.toNat < e.j.toNat := by omega
  rw [nextAngle, angle, hk]
  split
  next h =>
    rw [add_zero]; gcongr
    apply f.mono _ he.2
    rw [BitVec.le_def, (hd.next_same h).2]; omega
  next h =>
    have := BitVec.lt_def.mp he.2
    have := (hd.next_other h).2.1
    omega

lemma angle_lt (hd : d.ok l) (he : e.ok l) (hde : d < e) : f.angle d < f.angle e :=
  (f.lt_nextAngle hd).trans_le (f.nextAngle_le hd he hde)

lemma nextAngle_eq (hd : d.ok l) :
    f.nextAngle d = f.angle (d.next l) ∨
      (f.nextAngle d = f.angle 0 + 6 ∧ f.angle (d.next l) = f.angle 0) := by
  rw [angle_zero, angle, nextAngle]
  split
  next h =>
    left
    rw [(hd.next_same h).1, add_zero]
  next h =>
    obtain ⟨hj,-, hk|⟨hk,h5⟩⟩ := hd.next_other h
    · left; rw [hk]; push_cast; ring
    · right; rw [hk,hj,h5]; norm_num; ring

lemma ray_nextAngle (hd : d.ok l) : ray (f.nextAngle d) = ray (f.angle (d.next l)) := by
  rcases f.nextAngle_eq hd with eq | ⟨eq,eq'⟩
  · rw [eq]
  · rw [eq,eq',ray_add_six]

@[simp] lemma bin_even (d : D) : f.bin d.even = {f.angle d + 3/2} := by simp [bin]

@[simp] lemma bin_gap (d : D) :
    f.bin d.gap = Ioo (f.angle d + 3/2) (f.nextAngle d + 3/2) := by simp [bin]

lemma bin_nonempty (hb : b.ok l) : (f.bin b).Nonempty := by
  unfold bin; split
  · exact nonempty_Ioo.mpr (by linarith [f.lt_nextAngle hb.dir])
  · exact singleton_nonempty _

lemma bin_preconnected (b : Bin) : IsPreconnected (f.bin b) := by
  unfold bin; split
  · exact isPreconnected_Ioo
  · exact isPreconnected_singleton

lemma bin_bounds (hb : b.ok l) (hθ : θ ∈ f.bin b) :
    f.angle b.dir + 3/2 ≤ θ ∧ θ < f.nextAngle b.dir + 3/2 := by
  rw [bin] at hθ
  split at hθ
  · exact ⟨hθ.1.le,hθ.2⟩
  · rw [mem_singleton_iff.mp hθ]; exact ⟨le_rfl, by gcongr; exact f.lt_nextAngle hb.dir⟩

lemma bin_mem (hb : b.ok l) (hθ : θ ∈ f.bin b) :
    θ ∈ Ico (f.angle 0 + 3/2) (f.angle 0 + 3/2 + 6) := by
  obtain ⟨lo,hi⟩ := f.bin_bounds hb hθ
  constructor
  · linarith [(f.angle_mem hb.dir).1]
  rcases f.nextAngle_eq hb.dir with e | ⟨e,-⟩
  · linarith [(f.angle_mem hb.dir.next).2]
  · linarith

lemma bin_lt (ha : a.ok l) (hb : b.ok l) (hab : a < b)
    (hθ : θ ∈ f.bin a) (hφ : φ ∈ f.bin b) : θ < φ := by
  rw [BitVec.lt_def, a.toNat_parts, b.toNat_parts] at hab
  by_cases h : a.dir.toNat < b.dir.toNat
  · linarith [(f.bin_bounds ha hθ).2, (f.bin_bounds hb hφ).1, f.nextAngle_le ha.dir hb.dir h]
  rw [bin] at hθ hφ
  split at hab <;> split at hab <;> try omega
  next ga gb =>
    have eq : a.dir = b.dir := BitVec.toNat_inj.mp (by omega)
    rw [ite_eq_right ga, mem_singleton_iff, eq] at hθ
    rw [ite_eq_left gb] at hφ
    rw [hθ]; exact hφ.1

lemma bin_opp (ha : a.ok l) (hθ : θ ∈ f.bin a) :
    θ + (if a < 48 then 3 else -3) ∈ f.bin a.opp := by
  rw [bin] at hθ
  rw [bin, Bin.opp_gap, Bin.opp_dir, f.angle_opp ha.dir, f.nextAngle_opp ha.dir]
  simp only [a.lt_iff_half]
  split at hθ
  next h =>
    rw [ite_eq_left h]
    constructor <;> linarith [hθ.1,hθ.2]
  next h =>
    rw [ite_eq_right h, mem_singleton_iff, mem_singleton_iff.mp hθ]; ring

lemma bin_unique (ha : a.ok l) (hb : b.ok l)
    (hθ : θ ∈ f.bin a) (hφ : φ ∈ f.bin b) (e : ray θ = ray φ) : a = b ∧ θ = φ := by
  obtain rfl := ray_injOn_Ico _ (f.bin_mem ha hθ) (f.bin_mem hb hφ) e
  refine ⟨BitVec.toNat_inj.mp ?_,rfl⟩
  rcases lt_trichotomy a.toNat b.toNat with h|h|h
  · exact False.elim ((lt_irrefl _) (f.bin_lt ha hb h hθ hφ))
  · exact h
  · exact False.elim ((lt_irrefl _) (f.bin_lt hb ha h hφ hθ))

lemma bins_cover (hp : 1 ≤ h l) (hθ : θ ∈ Ico (f.angle 0 + 3/2) (f.angle 0 + 3/2 + 6)) :
    ∃ b : Bin, b.ok l ∧ θ ∈ f.bin b := by
  have : Finite D := Finite.of_injective (fun d : D => d.toFin) (by
    rintro ⟨_⟩ ⟨_⟩ e
    exact congrArg BitVec.ofFin e)
  let S := {d : D | d.ok l ∧ f.angle d + 3/2 ≤ θ}
  obtain ⟨d, ⟨hd,lo⟩, max⟩ := exists_max_image S f.angle S.toFinite ⟨0,zero_ok hp,hθ.1⟩
  rcases lo.eq_or_lt with eq | lt
  · exact ⟨_,hd.even,by rw [bin_even, mem_singleton_iff, eq]⟩
  refine ⟨_, hd.gap, ?_⟩
  rw [bin_gap]
  refine ⟨lt, ?_⟩
  rcases f.nextAngle_eq hd with e|⟨e,-⟩
  · by_contra! bad
    rw [e] at bad
    linarith [max _ ⟨hd.next, bad⟩, f.lt_nextAngle hd]
  · linarith [hθ.2]

lemma exists_bin (hp : 1 ≤ h l) (θ : ℝ) :
    ∃ b : Bin, b.ok l ∧ ∃ φ ∈ f.bin b, ray φ = ray θ := by
  obtain ⟨φ,hφ,e⟩ := exists_ray_eq_Ico (f.angle 0 + 3/2) (norm_ray θ)
  obtain ⟨b,hb,hφ⟩ := f.bins_cover hp hφ
  exact ⟨b,hb,φ,hφ,e⟩

end OAI.Geometry.PlaneColoring.Fan.Frame
