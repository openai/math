module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Time

/-!
# Sharp implies Fast: pass to the mod p quotient
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open SharedCat FM Marker Common.Hodge Set
open scoped RankMetric
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes}

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X : C} {u : Pitch}

namespace Actor
open Phase
open AInf (θ xi teich)

variable (A : Actor p X) {k : Console (Cp p) (End X) u} {j : ℤ} {B : Set ℝ}

/-- A generator of the untilt relation. -/
lemma generator {z : TiltInt p} (hz : TiltInt.sharp z = p) :
    Mark z 1 ∧ teich z - p ∣ xi p 0 := by
  have hv : Mark z 1 := by
    rw [Mark, ← Tilt.valp_sharp, ← TiltInt.coe_sharp, hz]
    simp
  exact ⟨hv, (AInf.θ_eq_zero_iff (by rw [map_sub,AInf.θ_teich,hz,map_natCast,sub_self])
    (by rw [map_sub,AInf.red_teich,map_natCast,CharP.cast_eq_zero,sub_zero,hv.val];rfl)
    _).mp (AInf.θ_xi p)⟩

lemma ash_lift {z : TiltInt p} (hz : TiltInt.sharp z = p)
    {f} (hf : f ∈ A.space B) (ha : f ∈ A.ash j) :
    ∃ g ∈ A.space B, f = A.twist j (teich z - p) ❯ g := by
  obtain ⟨b,hb⟩ := (generator hz).2
  obtain ⟨g,rfl⟩ := mem_reach.mp ha
  refine ⟨_, A.twist_space B j b (act_mem_reach (A.time B) g), ?_⟩
  rw [← mul_act,← map_mul,← hb]
  have hc : Commute (A.time B) (A.twist j (xi p 0)) := A.comm ..
  rw [← hc.acts,mem_space.mp hf]

variable {A} {D : ℝ}

namespace Vanishes
variable (h : A.Vanishes D) {n : ℕ}
include h

lemma powered {z : TiltInt p} (hz : TiltInt.sharp z = p)
    (hd : ∀ x ∈ B, D ≤ n * wave p j x) :
    A.twist j (teich z) ^ n * A.time B = 0 := by
  change A.scalar ((AInf.phi^j) (teich z)) ^ n * _ = _
  rw [AInf.phi_zpow_teich, ← map_pow, ← map_pow]
  refine h _ _ (fun x hx => ?_)
  rw [show TiltInt.phi^j = phi (p := p) j from rfl,
    (((generator hz).1.rotate j).pow n).val,WithTop.coe_le_coe]
  calc
    _ ≤ n * wave p j x * Real.exp x := by gcongr; exact hd x hx
    _ = _ := by rw [wave,mul_assoc,mul_assoc,← Real.exp_add]; simp

lemma ash_residue {f} (hf : f ∈ A.space B) (ha : f ∈ A.ash j)
    (hd : ∀ x ∈ B, D ≤ wave p j x) : f ∈ residue p X := by
  obtain ⟨z,hz⟩ := TiltInt.sharp_surjective (p : CpInt p)
  obtain ⟨g,hg,rfl⟩ := A.ash_lift hz hf ha
  have he := h.powered hz (j := j) (B := B) (n := 1) (by simpa)
  rw [pow_one] at he
  have ez : A.twist j (teich z) ❯ g = 0 := by
    rw [← mem_space.mp hg, ← mul_act, he, zero_act]
  rw [map_sub, map_natCast, sub_act, ez, zero_sub]
  exact Subobject.neg_mem _ (act_mem_reach ..)

lemma factor {z : TiltInt p} (hz : TiltInt.sharp z = p)
    (hd : ∀ x ∈ B, D ≤ n * wave p j x) (hp : (p : End X)^n = 0)
    {f} (hf : f ∈ A.space B) (ha : f ∈ A.ash j) :
    A.scalar (jumpFactor n j z) ❯ f = 0 := by
  obtain ⟨g,hg,rfl⟩ := A.ash_lift hz hf ha
  rw [← mul_act]
  change A.scalar _ * A.scalar ((AInf.phi^j) _) ❯ _ = _
  rw [← map_mul,map_sub,map_natCast,jumpFactor_mul,map_sub,map_pow,map_pow,map_natCast,
    hp,sub_zero, ← mem_space.mp hg, ← mul_act]
  change A.twist j (teich z) ^ n * _ ❯ _ = _
  rw [h.powered hz hd,zero_act]

end Vanishes

variable {I J : NonemptyInterval ℝ} {r : ℝ}

omit [Length C] in
lemma stable_residue : k.Stable (residue p X) :=
  k.central_of (a := p) (fun _ _ => Nat.cast_commute ..) |>.reach

namespace Sharp
variable (h : A.Sharp k)
include h

lemma fast (van : A.Vanishes D) (hi : I ≤ u.span) (hj : J ≤ u.span)
    (hB : ∀ x ∈ B, Flight I J r (wave p j x))
    (hd : ∀ x ∈ B, D ≤ wave p j x) (b : TiltInt p) :
    Sends (k.shift J - A.twist j (teich b)) (A.space B ⊓ k.band I)
      (k.van (TiltInt.sharp b) r ⊔ residue p X) := by
  intro f hf
  have hit := (h.leap hi hj hB (teich b)).1 hf
  rw [AInf.θ_teich, (h.toCentered.ash j).van_sup] at hit
  rw [stable_residue.van_sup]
  have stable := h.toCentered.space B
  exact van.ash_residue
    (stable.tay _ _ (((stable.shift J).sub (A.twist_space _ _ _)) (FM.mem_inf.mp hf).1)) hit hd

lemma resonates (van : A.Vanishes D) (hd : 0 ≤ D) : A.Resonates k D where
  toCentered := h.toCentered
  near {x j lo hi w} hl hr hw := by
    have ev : ∀ᶠ y in 𝓝 x, lo < wave p j y ∧ wave p j y < hi ∧ w + D < wave p j y :=
      ((continuous_wave ..).tendsto x).eventually
        ((lt_mem_nhds hl).and ((gt_mem_nhds hr).and (lt_mem_nhds (by linarith))))
    refine ⟨_, ev, fun B _ hs b I J hi' hj hw hl hr => ?_⟩
    have bounds : ∀ y ∈ B, lo < wave p j y ∧ wave p j y < hi ∧ w + D < wave p j y :=
      fun _ hy => hs hy
    refine h.fast van hi' hj (fun y hy => ?_) (fun y hy => ?_) b
    · have ⟨hl',hr',hw'⟩ := bounds y hy
      exact ⟨hw, by linarith, hl.trans (add_le_add le_rfl hl'.le),
        le_trans (add_le_add le_rfl hr'.le) hr⟩
    · linarith [(bounds y hy).2.2,J.length_nonneg]

lemma on_factor (flip : A.Centered k.flip) (van : A.Vanishes D)
    {n} (hp : (p : End X)^n = 0)
    {b z : TiltInt p} (hz : TiltInt.sharp z = p)
    (hi : I ≤ u.span) (hj : J ≤ u.span)
    (hB : ∀ x ∈ B, Leap n D I J r (wave p j x)) (f) :
    let g := k.P I ❯ ((A.scalar (jumpFactor n j z) * A.time B) ❯ f)
    let t := A.twist j (teich b)
    let a := (TiltInt.sharp b : Cp p)
    let y := k.shift J ❯ g
    k.tay a r ❯ (y - t ❯ g) = 0 ∧
      k.flip.tay a r ❯ (t ❯ y - g) = 0 := by
  let t := A.twist j (teich b)
  let a := (TiltInt.sharp b : Cp p)
  let c := jumpFactor n j z
  let g := k.P I ❯ A.time B ❯ f
  have hs : g ∈ A.space B := (h.toCentered.space B).P _ (act_mem_reach ..)
  have gb : g ∈ A.space B ⊓ k.band I := FM.mem_inf.mpr ⟨hs,k.apply_P ..⟩
  obtain ⟨fw,bw⟩ := h.leap hi hj (fun x hx => ⟨(hB x hx).width,(hB x hx).step,(hB x hx).shift⟩) (teich b)
  rw [AInf.θ_teich] at fw bw
  have ct : Commute (A.scalar c) t := (Commute.all ..).map A.scalar
  have key {l : Console _ _ u} (hl : A.Centered l)
      {y} (co : Commute (A.scalar c) y) (pres : Pres y (A.space B))
      (hy : y ❯ g ∈ l.van a r ⊔ A.ash j) :
      l.tay a r ❯ y ❯ A.scalar c ❯ g = 0 := by
    rw [← co.acts, ← ((hl.scalar c).tay ..).acts]
    exact van.factor hz (fun x hx => (hB x hx).depth) hp
      ((hl.space B).tay _ _ (pres hs)) ((hl.ash j).van_sup .. |>.mp hy)
  have co := (h.scalar c).shift J
  have pres := (h.toCentered.space B).shift J
  have x := key h.toCentered (co.sub_right ct) (pres.sub (A.twist_space ..)) (fw gb)
  have y := key flip ((ct.mul_right co).sub_right (Commute.one_right _))
    (((A.twist_space ..).mul pres).sub (Sends.le le_rfl)) (bw gb)
  rw [sub_act] at x
  rw [sub_act,mul_act,one_act] at y
  rw [mul_act,← ((h.scalar c).P _).acts]
  exact ⟨x,y⟩

end Sharp
end Actor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
