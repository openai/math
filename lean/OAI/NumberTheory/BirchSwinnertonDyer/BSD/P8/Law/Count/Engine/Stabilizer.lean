module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count.Engine.Plane

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count
open BSDSpec.P8.Law Function Finset
open Module (finrank)
open scoped BigOperators

namespace Engine
variable (q : ℕ) [Fact q.Prime]

/-! ### Nullity recurrence in the stabilizer -/

variable {q} {V : Type*} [AddCommGroup V] [Module (ZMod q) V]
  {e : V →ₗ[ZMod q] V →ₗ[ZMod q] ZMod q}

def move (m : Sp e) := m.val.toLinearMap - LinearMap.id

lemma dim_move [Finite V] (m : Sp e) :
    finrank (ZMod q) (move m).range + nullity m = finrank (ZMod q) V :=
  (move m).finrank_range_add_finrank_ker

/-- Pair with the fixed space. -/
def pair (m : Sp e) : V →ₗ[ZMod q] Module.Dual (ZMod q) (fixed m) :=
  (fixed m).subtype.dualMap.comp e

lemma pair_zero [Finite V] (nd : e.Nondegenerate) (m : Sp e) (v : V) :
    pair m v = 0 ↔ v ∈ (move m).range := by
  change v ∈ (pair m).ker ↔ _
  suffices (move m).range = (pair m).ker by rw [this]
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x,rfl⟩
    refine LinearMap.mem_ker.mpr (LinearMap.ext fun y => ?_)
    have h := m.prop x y.val
    rw [(mem_fixed _ _).mp y.prop] at h
    change e (m.val x - x) y.val = 0
    simp [h]
  · have k : Surjective e := by
      apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        Subspace.dual_finrank_eq.symm).mp
      exact (injective_iff_map_eq_zero _).mpr fun _ h => nd.1 _ (by rw [h]; exact fun _ => rfl)
    have h : Surjective (pair m) :=
      (LinearMap.dualMap_surjective_of_injective (fixed m).injective_subtype).comp k
    have hr := (pair m).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr h, finrank_top, Subspace.dual_finrank_eq] at hr
    have hm := dim_move m
    unfold nullity at hm
    omega

/-- Last (partner vector) coefficient restricted to the fixed space. -/
def last (n : Sp (plus e)) : Module.Dual (ZMod q) (fixed n) :=
  (LinearMap.fst _ _ _).comp ((LinearMap.snd _ _ _).comp (fixed n).subtype)

section Block

variable {m : Sp e} {v : V} {c : ZMod q} {n : Sp (plus e)}
  (h : ∀ x, n.val x = act m v c x)
include h

lemma layer_zero (a : ZMod q) (w : V) :
    (a,0,w) ∈ fixed n ↔ w ∈ fixed m ∧ e v w = 0 := by
  rw [mem_fixed, mem_fixed, h]
  by_cases k : m.val w = w <;> simp [act,k]

lemma layer_one (a : ZMod q) (w : V) :
    (a, -1, w) ∈ fixed n ↔ move m w = v ∧ c = e v (m.val w) := by
  rw [mem_fixed, h]
  simp [act,move]
  rw [and_comm]
  refine and_congr ?_ ?_
  · rw [← sub_eq_add_neg, sub_eq_iff_eq_add, sub_eq_iff_eq_add, add_comm w]
  · constructor
    · intro he; linear_combination -he
    · intro he; linear_combination -he

lemma layer_dim [Finite V] :
    finrank (ZMod q) (last n).ker = 1 + finrank (ZMod q) (pair m v).ker := by
  let W := ZMod q × (pair m v).ker
  let send (p : W) : (last n).ker :=
    ⟨⟨(p.1,0,p.2.val.val), (layer_zero h _ _).mpr ⟨p.2.val.prop,p.2.prop⟩⟩,
      LinearMap.mem_ker.mpr rfl⟩
  let L : W →ₗ[ZMod q] (last n).ker := {
    toFun := send
    map_add' := by intros; apply Subtype.ext; apply Subtype.ext; simp [send,W]
    map_smul' := by intros; apply Subtype.ext; apply Subtype.ext; simp [send,W]
  }
  have k : Bijective L := by
    constructor
    · intro p r hp
      have eqn : (p.1,(0 : ZMod q),p.2.val.val) = (r.1,0,r.2.val.val) :=
        congrArg (fun x : (last n).ker => x.val.val) hp
      exact Prod.ext (congrArg (fun x : Big q V => x.1) eqn)
        (Subtype.ext (Subtype.ext (congrArg (·.2.2) eqn)))
    · rintro ⟨⟨⟨a,b,w⟩,hw⟩,hl⟩
      change b = 0 at hl
      subst b
      obtain ⟨k,l⟩ := (layer_zero h _ _).mp hw
      exact ⟨(a,⟨⟨w,k⟩,l⟩),rfl⟩
  rw [← (LinearEquiv.ofBijective L k).finrank_eq, Module.finrank_prod,
    Module.finrank_self]

lemma layer_up :
    last n ≠ 0 ↔ ∃ w, move m w = v ∧ c = e v (m.val w) := by
  constructor
  · intro he
    obtain ⟨⟨⟨a,b,w⟩,hw⟩,hl⟩ := LinearMap.surjective he (-1)
    change b = -1 at hl
    subst b
    exact ⟨w, (layer_one h _ _).mp hw⟩
  · rintro ⟨w,hw⟩ hz
    have hh : (-1 : ZMod q) = last n ⟨(0,-1,w), (layer_one h _ _).mpr hw⟩ := rfl
    rw [hz] at hh
    simp at hh

variable [Finite V] (nd : e.Nondegenerate)
include nd

lemma nullity_out (hv : v ∉ (move m).range) : nullity n = nullity m := by
  have np := mt (pair_zero nd m v).mp hv
  have hz : last n = 0 := by
    by_contra he
    obtain ⟨w,hw,_⟩ := (layer_up h).mp he
    exact hv ⟨w,hw⟩
  have k := layer_dim h
  rw [hz, LinearMap.ker_zero, finrank_top, add_comm,
    Module.Dual.finrank_ker_add_one_of_ne_zero np] at k
  exact k

lemma nullity_in (z : V) (hz : move m z = v) :
    nullity n = if c = e v (m.val z) then nullity m + 2 else nullity m + 1 := by
  have p := (pair_zero nd m v).mpr ⟨z,hz⟩
  have k := layer_dim h
  rw [p, LinearMap.ker_zero, finrank_top, add_comm] at k
  split
  next hc =>
    have hl := (layer_up h).mpr ⟨z,hz,hc⟩
    rw [nullity, ← Module.Dual.finrank_ker_add_one_of_ne_zero hl, k]
    rfl
  next hc =>
    have hl : last n = 0 := by
      by_contra he
      obtain ⟨w,hw,hc'⟩ := (layer_up h).mp he
      have hfixed : w-z ∈ fixed m := by
        change move m (w-z) = 0
        rw [map_sub,hw,hz,sub_self]
      apply hc
      rw [hc', ← sub_eq_zero, ← map_sub, ← map_sub, (mem_fixed _ _).mp hfixed]
      change pair m v ⟨_,hfixed⟩ = 0
      rw [p]; rfl
    rw [hl, LinearMap.ker_zero, finrank_top] at k
    exact k

end Block

variable [Finite V]

lemma move_mass (m : Sp e) :
    av (fun v => yes (v ∈ (move m).range)) = ((q : ℝ)^nullity m)⁻¹ := by
  rw [av_yes]
  change (Nat.card (move m).range : ℝ) / _ = _
  rw [spaceCard q, spaceCard q, ← dim_move m, pow_add]
  field_simp [qnz q]

/-- One-step distribution for the nullity, via uniform parameters
`v` and `c` in the stabilizer. -/
lemma step (nd : e.Nondegenerate) (m : Sp e) (n : V → ZMod q → Sp (plus e))
    (h : ∀ v c x, (n v c).val x = act m v c x) (f : ℕ → ℝ) :
    av (fun v => av (fun c => f (nullity (n v c)))) = branch q f (nullity m) := by
  refine av_mix _ _ (move_mass m) _ _ _ ?_ ?_
  · intro v hv
    simp [fun c => nullity_out (h v c) nd hv]
  · rintro v ⟨z,hz⟩
    have k := av_hit (e v (m.val z))
    rw [Nat.card_zmod] at k
    refine av_mix _ _ k _ _ _ ?_ ?_
    · intro c hc
      rw [nullity_in (h v c) nd z hz, _root_.ite_eq_right hc]
    · intro c hc
      rw [nullity_in (h v c) nd z hz, _root_.ite_eq_left hc]

lemma law_bias (alt : e.IsAlt) (nd : e.Nondegenerate) (f) :
    law (plus e) (bias q f) = law e (branch q f) := by
  obtain ⟨E,hE⟩ := stabilizer alt nd
  have nz : ((1,0,0) : Big q V) ≠ 0 :=
    fun k => one_ne_zero (congrArg Prod.fst k)
  rw [incidence (plus_alt alt) (plus_nd alt nd) nz, ← av_comp E, av_prod]
  refine av_congr fun m => ?_
  rw [av_prod]
  exact step nd m (fun v c => (E (m,v,c)).val) (hE m) f

lemma law_start (dim : finrank (ZMod q) V = 0) (f) :
    law e f = f 0 := by
  have h (m : Sp e) : nullity m = 0 :=
    Nat.eq_zero_of_le_zero ((fixed m).finrank_le.trans_eq dim)
  simp [law, h]

/-- Characterization by the branch recurrence and total mass. -/
lemma law_unique (D : ℕ → (ℕ → ℝ) → ℝ)
    (start : ∀ f, D 0 f = f 0)
    (shift : ∀ g k f, D g (fun i => k + f i) = k + D g f)
    (rule : ∀ g f, D (g+1) (bias q f) = D g (branch q f))
    (alt : e.IsAlt) (nd : e.Nondegenerate) (g : ℕ) (dim : finrank (ZMod q) V = 2*g)
    (f : ℕ → ℝ) : law e f = D g f := by
  induction g generalizing V f with
  | zero => rw [start, law_start dim]
  | succ g ih =>
    obtain ⟨W,d,a,n,h,k⟩ := split_law alt nd g dim
    obtain ⟨c,hf,rfl⟩ := via_bias q f
    rw [shift, rule, ← ih a n h, k, ← law_bias a n]
    unfold law
    rw [av_add, av_const]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count.Engine
