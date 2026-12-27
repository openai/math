module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count.Engine.Linear

/-!
# Transvections and their axes
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale

open Function Law.Count

variable {p : ℕ} [Fact p.Prime]
  {V : Type} [AddCommGroup V] [Module (ZMod p) V]

local notation "k" => ZMod p
local notation "LinearAut" => (V ≃ₗ[k] V)

variable (b : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
         (H : Subgroup (V ≃ₗ[ZMod p] V))

/-- Zero or axis of an element. Formulated to be intrinsic:
doesn't need a choice of pairing to transport it. -/
@[expose] def Ray (v : V) : Prop :=
  v = 0 ∨ ∃ g ∈ H, g ≠ 1 ∧ ∀ x, ∃ c : k, g x = x + c • v

structure Tight : Prop where
  alt : b.IsAlt
  nd : b.Nondegenerate
  iso : ∀ g ∈ H, ∀ x y, b (g x) (g y) = b x y

variable {b H}

lemma Ray.transport {V' : Type} [AddCommGroup V'] [Module k V']
    {H' : Subgroup (V' ≃ₗ[k] V')} {v : V} (r : Ray H v)
    (L : V ≃ₗ[k] V') (compat : ∀ g ∈ H, ∃ g' ∈ H', ∀ x, L (g x) = g' (L x)) :
    Ray H' (L v) := by
  rcases r with e | ⟨g,hg,ne,shift⟩
  · left; rw [e,map_zero]
  obtain ⟨g',hg',e⟩ := compat g hg
  right
  refine ⟨g',hg',?_,fun y => ?_⟩
  · rintro rfl
    exact ne (LinearEquiv.ext fun x => L.injective (e x))
  obtain ⟨x,rfl⟩ := L.surjective y
  obtain ⟨c,hc⟩ := shift x
  exact ⟨c,by rw [← e,hc,map_add,map_smul]⟩

lemma Ray.smul {v : V} (r : Ray H v) (c : k) : Ray H (c • v) := by
  by_cases e : c = 0
  · left; rw [e,zero_smul]
  rcases r with h | ⟨g,hg,ne,s⟩
  · left; rw [h,smul_zero]
  right
  refine ⟨g,hg,ne,fun x => ?_⟩
  obtain ⟨d,h⟩ := s x
  exact ⟨d/c,by rw [smul_smul,div_mul_cancel₀ _ e,← h]⟩

lemma Ray.act {v : V} (r : Ray H v) {L : LinearAut} (hL : L ∈ H) : Ray H (L v) :=
  r.transport L fun g hg => ⟨_,mul_mem (mul_mem hL hg) (inv_mem hL),fun x => by simp⟩

namespace Tight

variable (h : Tight b H)
include h

lemma shear {v : V} (r : Ray H v) (c : k) :
    ∃ g ∈ H, ∀ x, g x = x + (c * b v x) • v := by
  by_cases hv : v = 0
  · exact ⟨1,one_mem H,fun _ => by simp [hv]⟩
  obtain ⟨g,hg,ne,s⟩ := r.resolve_left hv
  obtain ⟨y,hy⟩ := Engine.partner h.nd hv
  obtain ⟨a,ha⟩ := s y
  have sh (x) : g x = x + (a * b v x) • v := by
    obtain ⟨d,hd⟩ := s x
    suffices d = a * b v x by rwa [← this]
    have e := h.iso g hg x y
    simp [hd,ha,h.alt v,hy,← h.alt.neg v x] at e
    linear_combination e
  have an : a ≠ 0 := by
    rintro rfl
    exact ne (LinearEquiv.ext fun x => by simp [sh])
  have pow (x) (n : ℕ) : (g ^ n) x = x + (n * a * b v x) • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',LinearEquiv.mul_apply,ih,sh,add_assoc,← add_smul]
      simp [h.alt v,add_mul]
  refine ⟨_,pow_mem hg (c/a).val, fun x => ?_⟩
  rw [pow,ZMod.natCast_zmod_val,div_mul_cancel₀ _ an]

lemma add_ray {v w : V} (r : Ray H v) (s : Ray H w) (hw : b v w ≠ 0) :
    Ray H (v+w) := by
  obtain ⟨g,hg,sh⟩ := h.shear r (b v w)⁻¹
  have := s.act hg
  rwa [sh,inv_mul_cancel₀ hw,one_smul,add_comm] at this

lemma ray_of_full (full : ∀ g : LinearAut, (∀ x y, b (g x) (g y) = b x y) → g ∈ H)
    (v : V) : Ray H v := by
  by_cases hv : v = 0
  · exact Or.inl hv
  obtain ⟨⟨g,hg⟩,s⟩ := Engine.shears h.alt v 1
  refine Or.inr ⟨g,full g hg,?_,fun x => ⟨_,s x⟩⟩
  rintro rfl
  obtain ⟨x,hx⟩ := Engine.partner h.nd hv
  simpa [hx,hv] using s x

variable (all : ∀ v, Ray H v)
include all

open Engine (fixed mem_fixed)

private lemma tilt (L : Sp b) (x : V) (c : k) :
    ∃ M : Sp b, M.val * L.val⁻¹ ∈ H ∧ fixed L ≤ fixed M ∧
      ∀ z, M.val z = L.val z + (c * b (x - L.val x) (L.val z)) • (x - L.val x) := by
  obtain ⟨g,hg,s⟩ := h.shear (all (x - L.val x)) c
  refine ⟨⟨g * L.val,fun z w => (h.iso g hg _ _).trans (L.prop z w)⟩,
    by simpa,?_,fun z => s _⟩
  intro z hz
  rw [mem_fixed] at hz ⊢
  change g (L.val z) = z
  rw [s,map_sub,LinearMap.sub_apply,L.prop,hz,sub_self,mul_zero,zero_smul,add_zero]

private lemma stuck (L : Sp b)
    (mx : ∀ M : Sp b, M.val * L.val⁻¹ ∈ H → fixed L ≤ fixed M → fixed M ≤ fixed L)
    (x : V) : b x (L.val x) = 0 := by
  by_contra nx
  obtain ⟨M,m,le,s⟩ := h.tilt all L x (b x (L.val x))⁻¹
  have : x ∈ fixed M := by
    rw [mem_fixed,s,map_sub,LinearMap.sub_apply,h.alt,sub_zero,inv_mul_cancel₀ nx]
    simp
  have eq := (mem_fixed ..).mp (mx M m le this)
  rw [eq,h.alt] at nx
  contradiction

open scoped Engine in
lemma full [Finite V] (g : LinearAut) (hg : ∀ x y, b (g x) (g y) = b x y) : g ∈ H := by
  let S := {L : Sp b | L.val * g⁻¹ ∈ H}
  obtain ⟨L,hl,mx⟩ := (Set.toFinite S).exists_maximalFor fixed S
    ⟨⟨g,hg⟩,by simp [S]⟩
  have rel (N M : Sp b) (m : M ∈ S) (n : N.val * M.val⁻¹ ∈ H) : N ∈ S := by
    rw [_root_.Set.mem_ofPred] at m ⊢
    simpa [← mul_assoc] using mul_mem n m
  have stuck' (M : Sp b) (m : M ∈ S) (le : fixed L ≤ fixed M) :=
    h.stuck all M fun N n e => (mx (rel N M m n) (le.trans e)).trans le
  have kL := stuck' L hl le_rfl
  suffices L.val = 1 by simpa [S,this] using hl
  ext x
  change L.val x = x
  apply Eq.symm
  apply sub_eq_zero.mp
  apply h.nd.1
  intro z
  have adj : b x (L.val z) = b (L.val x) z := by
    have e := kL (x+z)
    simp [kL] at e
    rw [← h.alt.neg (L.val x) z] at e
    linear_combination e
  have neg : b (x-L.val x) (L.val z) = -b (x-L.val x) z := by
    simp [adj,L.prop]
  obtain ⟨M,m,le,s⟩ := h.tilt all L x 1
  have e := stuck' M (rel M L hl m) le z
  rw [s,map_add,kL,zero_add,map_smul,smul_eq_mul,one_mul,neg,← h.alt.neg _ z] at e
  simpa only [mul_eq_zero,neg_eq_zero,or_self] using e

end Tight

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale
