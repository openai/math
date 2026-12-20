module

public import OAI.NumberTheory.EllipticRank.Housing.Cell

@[expose] public section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

open OAI.NumberTheory.EllipticRank.Wind Set Filter

/-- Uniformly forward cone, defined by a box in a tilted frame. -/
theorem tilted {ι : Type} [Fintype ι] (f : Face ι) (c w : Mom ι)
    (hc : f c = 1) (hw : ∀ i, 0 < w i) (h : w none < c none) :
    ∃ K : Sector ι, ∀ p, p ∈ K.cone ↔
      0 ≤ f p ∧ ∀ i, |p i - f p * c i| ≤ f p * w i := by
  let P (p : Mom ι) := 0 ≤ f p ∧ ∀ i, |p i - f p * c i| ≤ f p * w i
  let S := {s | P (dir s)}
  have pol : Poly S := by
    have heq : S = side (-f) ∩ ⋂ i,
        side ((c i - w i) • f - coord i) ∩ side (coord i - (c i + w i) • f) := by
      ext s
      simp [S, P, side, abs_le]
      exact fun _ => forall_congr' fun i => by
        constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
    rw [heq]
    exact .inter (.side _) (.iInter fun _ => .inter (.side _) (.side _))
  have cmp : IsCompact S := by
    let R : Slope ι := fun i =>
      (|c (some i)| + w (some i)) / (c none - w none)
    apply (isCompact_Icc (a := -R) (b := R)).of_isClosed_subset pol.isClosed
    intro s hs
    have hb (i) : |s i| ≤ R i := by
      have hi := hs.2 (some i)
      have hn := hs.2 none
      rw [dir_some] at hi
      rw [dir_none] at hn
      dsimp [R]
      have : f (dir s) ≤ (c none - w none)⁻¹ := by cash
      cash [hs.1, hw (some i)]
    exact ⟨fun i => (abs_le.mp (hb i)).1, fun i => (abs_le.mp (hb i)).2⟩
  have normalize (p : Mom ι) (hp : 0 < p none) :
      dir (slope p) = (p none)⁻¹ • p := by
    rw [eq_inv_smul_iff₀ hp.ne', smul_dir_slope hp.ne']
  have sol : (interior S).Nonempty := by
    have hp := (hw none).trans h
    let U := {s | 0 < f (dir s)} ∩
      ⋂ i, {s | |dir s i - f (dir s) * c i| < f (dir s) * w i}
    have ho : IsOpen U := (isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) (by fun_prop))
    have sub : U ⊆ S := fun s hs =>
      ⟨le_of_lt hs.1, fun i => le_of_lt (mem_iInter.mp hs.2 i)⟩
    refine ⟨slope c, interior_maximal sub ho ?_⟩
    simp [U, normalize c hp, hc, hp, hw]
  have hom (p : Mom ι) (hp : P p) (a : ℝ) (ha : 0 ≤ a) : P (a • p) := by
    simp only [P, map_smul, Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg ha hp.1, fun i => by
      rw [mul_assoc, mul_assoc, ←mul_sub, abs_mul, abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left (hp.2 i) ha⟩
  refine ⟨⟨S,pol,cmp,sol⟩, fun p => ?_⟩
  constructor
  · rintro ⟨a,ha,s,hs,rfl⟩
    exact hom _ hs _ ha
  · intro hp
    rcases hp.1.eq_or_lt with hf | hf
    · have : p = 0 := by
        ext i
        simpa [←hf] using hp.2 i
      rw [this]
      exact Sector.zero_mem_cone _
    have hn : 0 < p none := by cash only [hp.2 none, h, hf]
    rw [Sector.cone_iff hn]
    change P (dir (slope p))
    rw [normalize p hn]
    exact hom _ hp _ (inv_nonneg.mpr hn.le)

def Brick.chi {d} (b : Brick d) : Face (Axis d) :=
  b.shift b.active • coord (some (.inr b.active))

theorem Brick.chi_apply {d} (b : Brick d) (p : Momentum d) :
    b.chi p = b.travel p := by simp [chi, travel, mul_comm]

variable {e : Env} {b : Brick e.d} {p : Momentum e.d}

theorem GoodBrick.cone (hb : GoodBrick e b) (v : e.Valid) :
    p ∈ (brickSector e b).cone ↔ BrickCone e b p := by
  let c : Momentum e.d
    | none => e.delta
    | some (.inr i) => b.shift i
    | some (.inl i) => b.box.c i
  let w : Momentum e.d
    | none => e.delta * e.s^10
    | some (.inr _) => e.eps * e.s^10
    | some (.inl i) => b.box.w i / 2
  have hc : b.chi c = 1 := by
    rw [Brick.chi_apply]
    change b.shift b.active * b.shift b.active = 1
    cash only [hb.step]
  have hw : ∀ i, 0 < w i
    | none => mul_pos v.delta_pos (pow_pos v.s_pos _)
    | some (.inr _) => mul_pos v.eps_pos (pow_pos v.s_pos _)
    | some (.inl i) => half_pos (hb.solid v i)
  obtain ⟨K,hK⟩ := tilted b.chi c w hc hw
    (show e.delta * e.s^10 < e.delta by housing v)
  have h (q) : q ∈ K.cone ↔ BrickCone e b q := by
    rw [hK, Brick.chi_apply]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨h₁, by rw [mul_assoc]; exact h₂ none,
        fun i => by rw [mul_assoc]; exact h₂ (some (.inr i)),
        fun i => h₂ (some (.inl i))⟩
    · intro hq
      refine ⟨hq.travel_nonneg, fun
        | none => by simpa only [c,w, mul_assoc] using hq.vertical
        | some (.inr i) => by simpa only [c,w, mul_assoc] using hq.tags i
        | some (.inl i) => hq.ball i⟩
  rw [brickSector, zoneOf_eq h]
  exact h p

theorem BrickCone.vertical_hi (hp : BrickCone e b p) (v : e.Valid) :
    p none ≤ 2 * e.delta * b.travel p := by
  have : e.s^10 ≤ 1 := by housing v
  cash only [hp.vertical, hp.travel_nonneg, this, v.delta_pos]

theorem GoodBrick.far_slope (hb : GoodBrick e b) (v : e.Valid)
    {q : Slope (Axis e.d)} (hq : q ∈ brickSector e b) :
    4 * (e.d : ℝ) < |q (.inr b.active)| := by
  rw [← Sector.dir_mem_cone, hb.cone v] at hq
  have hn := hq.vertical_hi v
  rw [dir_none, Brick.travel, dir_some] at hn
  housing v [hn,hb.step]

theorem GoodBrick.disjoint (hb : GoodBrick e b) (v : e.Valid)
    {x : Cell e.d} (hx : GoodCell e x) :
    Disjoint (brickSector e b : Set (Slope (Axis e.d)))
      (cellSector e x : Set (Slope (Axis e.d))) := by
  rw [Set.disjoint_left]
  intro q hq hq'
  cash only [hb.far_slope v hq, hx.slope_tag v hq' b.active]

end OAI.NumberTheory.EllipticRank.Housing
