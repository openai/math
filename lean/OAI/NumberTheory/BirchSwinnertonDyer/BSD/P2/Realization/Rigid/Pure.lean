module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid.Intersection
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid.Mesh

/-!
# Rigidity via successive intersections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Mask P3.Vol
open scoped ENNReal
variable (R : Realization)

open P3.Support
variable {R}

local notation "π" => R.archAction.spacePerm
local notation "θ" => R.archAction.toAction.partPerm
local notation "B" => R.W.arch.ball

private theorem invariant_price (g : R.Γ) (S T) :
    h (θ g S) (θ g T) = h S T := by
  change h ((R.archAction.act g).part _) ((R.archAction.act g).part _) = _
  rw [Relabel.Iso.h_part, R.ρUp_scale]
  simp

private theorem part (g : R.Γ) (Z : R.W.arch.Space) :
    (π g Z).part = θ g Z.part :=
  (R.archAction.reiso g).part_space Z

local notation "F" => R.slight

private theorem pullback {t S} (s : Fragment R t S)
    (Z : R.W.arch.Space) (g : R.Γ) :
    h S (π g (core F Z)).part = h S (core F Z).part := by
  obtain ⟨k,hk,e⟩ := s.orbit g⁻¹
  rw [part, ← invariant_price g⁻¹, e, ← Equiv.Perm.mul_apply, ← map_mul,
    inv_mul_cancel,map_one, Equiv.Perm.one_apply]
  conv_lhs => rhs; rw [← core_fixed F Z hk, part]
  exact invariant_price k _ _

private theorem exceptions (J : Finset F) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ g ∈ J, ∀ i ∈ Eᶜ, R.axis g.1 i = i := by
  let m (g : F) := {i | R.axis g i ≠ i}
  refine ⟨⋃ g ∈ J, m g, J.finite_toSet.biUnion (fun g _ => R.affected_none g.property),?_⟩
  exact fun g hg i hi => not_not.mp fun ne =>
    hi (Set.mem_iUnion₂.mpr ⟨g,hg,ne⟩)

private theorem same_price {E P} (p : Fresh R E P)
    {g} (fix : ∀ i ∈ Eᶜ, R.axis g i = i) (Z : R.W.arch.Space) (r) :
    h P ((π g Z).part + B r) = h P (Z.part + B r) := by
  have e : θ g (Z.part + B r) = (π g Z).part + B r := by
    rw [part]
    exact ((R.archAction.act g).part_add _ _).trans (congrArg _ (R.archAction.part_ball g r))
  nth_rw 1 [← p.2 g fix]
  rw [← e, invariant_price]

private theorem combine (x y d c q k n m a b f g s t r : ℝ≥0∞)
    (hx : x ≤ y + s)
    (hy : y ≤ k*d)
    (hd : d ≤ n*c + a*t + f)
    (hc : c ≤ m*(q+s) + b*t + g)
    (ha : a*k ≤ r/2) (hb : b*(k*n) ≤ r/2) :
    x ≤ r*t + k*n*m*q + (k*(n*(m*s+g)+f)+s) := calc
  _ ≤ y+s := hx
  _ ≤ k*(n*(m*(q+s)+b*t+g)+a*t+f)+s := by
    refine add_le_add (hy.trans ?_) le_rfl
    refine mul_le_mul_right (hd.trans ?_) _
    gcongr
  _ = (a*k+b*(k*n))*t + k*n*m*q + (k*(n*(m*s+g)+f)+s) := by ring
  _ ≤ _ := by
    have h : a*k+b*(k*n) ≤ r := (add_le_add ha hb).trans_eq (ENNReal.add_halves _)
    gcongr

theorem rigid [R.World] {Z : R.W.arch.Space} (hz : Z ≠ ⊤)
    (z : PathStable Z) {r : ℝ} (hr : 0 < r) :
    ∃ E : Set ℝ, E.Finite ∧ ∃ k c : ℝ≥0∞, k ≠ ∞ ∧ c ≠ ∞ ∧
      ∀ {t : ℝ}, 0 ≤ t → ∀ {P}, Fresh R E P →
        h P (B (Real.exp (-t))) ≤
          ENNReal.ofReal (r*t) + k * h P (Z.part + B (Real.exp (-t))) + c := by
  let C := core F Z
  let D := core ⊤ C
  have ne : D ≠ ⊤ := lt_top_iff_ne_top.mp
    ((core_le ..).trans_lt ((core_le ..).trans_lt (lt_top_iff_ne_top.mpr hz)))
  have s := core_path F z
  obtain ⟨k,kf,v⟩ := visible R (core_path ⊤ s) ne (fun _ _ => core_fixed _ _ trivial)
  have pos : ENNReal.ofReal r / 2 ≠ 0 := (ENNReal.div_pos (by positivity) (by norm_num)).ne'
  obtain ⟨a,pa,ha⟩ := ENNReal.exists_pos_mul_lt kf pos
  obtain ⟨I,f,ff,out⟩ := core_price ⊤ s pa.ne'
  obtain ⟨b,pb,hb⟩ := ENNReal.exists_pos_mul_lt (a:=k*I.card) (by finiteness) pos
  obtain ⟨J,g,gf,mid⟩ := core_price F z pb.ne'
  obtain ⟨E,ef,fix⟩ := exceptions J
  obtain ⟨w,wf,app⟩ := mesh R
  refine ⟨E,ef,k*I.card*J.card,k*(I.card*(J.card*w+g)+f)+w,
    by finiteness,by finiteness,?_⟩
  intro t ht P p
  obtain ⟨S,frag,l,u⟩ := app ht p.1
  rw [ENNReal.ofReal_mul hr.le]
  refine combine _ _ _ (h S C.part) _ _ _ _ _ _ _ _ _ _ _ l (v frag)
    (out ht frag _ (fun _ _ => (pullback frag _ _).le))
    (mid ht frag _ (fun h hh => ?_)) ha.le hb.le
  exact (u _ (turn _ z)).trans_eq
    (congrArg (· + w) (same_price p (fix h hh) Z _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid
