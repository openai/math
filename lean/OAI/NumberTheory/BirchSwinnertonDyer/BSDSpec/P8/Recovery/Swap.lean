module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Frame

/-!
# Where a swap can act

Two descriptions by embedding coordinates of a common representation.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery

open scoped Classical

variable {m : Mark}
variable {k : Type} [Field k]
  {W : Type} [AddCommGroup W] [Module k W] {ρ : G →* Module.End k W}
variable {K L : Base} {M N : Type} [Field M] [Algebra K M] [Field N] [Algebra L N]
  {A B : Type} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]

local notation "H" => K.fixingSubgroup
local notation "H'" => L.fixingSubgroup
local notation "letter" => M →ₐ[K] Ω
local notation "index" => N →ₐ[L] Ω

variable (ρ K M A) in
structure Scene where
  coeff : H →* Module.End k A
  proj (i : letter) : W →ₗ[k] A
  ins (i : letter) : A →ₗ[k] W
  equiv (g : H) (i : letter) (x : W) : proj (move g i) (ρ g x) = coeff g (proj i x)
  detect (x : W) : (∀ i g, proj i (ρ g x) = 0) → x = 0
  support (i u g) : g ∉ H → ∀ x, proj i (ρ g (ins u x)) = 0
  read (i u x) : proj i (ins u x) = if i = u then x else 0

namespace Scene

def forget : Module.End k W →* AddMonoid.End W :=
  ⟨⟨LinearMap.toAddMonoidHom, rfl⟩, fun _ _ => rfl⟩

variable (S : Scene ρ K M A)

def frame : Frame K M W A where
  act := forget.comp ρ
  coeff := forget.comp S.coeff
  proj i := (S.proj i).toAddMonoidHom
  equiv i g := S.equiv g i
  detect := S.detect
  anti i u := (S.ins i - S.ins u).toAddMonoidHom
  proj_l {i u} ne x := by
    change S.proj i (S.ins i x - S.ins u x) = _
    simp [S.read, ne]
  proj_r {i u} ne x := by
    change S.proj u (S.ins i x - S.ins u x) = _
    simp [S.read, ne.symm]
  proj_z {i u v} a b x := by
    change S.proj v (S.ins i x - S.ins u x) = _
    simp [S.read, a, b]
  support i u v g hg x := by
    change S.proj v (ρ g (S.ins i x - S.ins u x)) = 0
    rw [map_sub, map_sub, S.support _ _ _ hg, S.support _ _ _ hg, sub_self]

lemma trivial (t : S.frame.Calm m) (g : H) (h : (g : G) ∈ m.J) (x) :
    S.coeff g x = x :=
  DFunLike.congr_fun (t.trivial g h) x

section Array
variable [FiniteDimensional K M]
def block : ((M →ₐ[K] Ω) → A) →ₗ[k] W :=
  ∑ i, S.ins i ∘ₗ LinearMap.proj i

lemma proj_block (x) (i) : S.proj i (S.block x) = x i := by
  simp [block, LinearMap.sum_apply, S.read]

lemma block_inj : Function.Injective S.block :=
  fun x y h => funext fun i => by rw [← S.proj_block x i, ← S.proj_block y i, h]

lemma supported (x) : S.frame.Supported (S.block x) := by
  intro i g hg
  change S.proj i (ρ g (S.block x)) = _
  simp only [block, LinearMap.sum_apply, map_sum]
  exact Finset.sum_eq_zero fun j _ => S.support i j g hg _

lemma block_action (x y) (t : H) (e : ∀ i, S.coeff t (x i) = y (move t i)) :
    ρ t (S.block x) = S.block y := by
  refine S.frame.localize (S.frame.supported_act t (S.supported x)) (S.supported y) fun v => ?_
  obtain ⟨i, rfl⟩ : ∃ i, move t i = v := ⟨_, move_right t v⟩
  change S.proj _ (ρ t _) = S.proj _ _
  rw [S.equiv, S.proj_block, S.proj_block, e]

def diag : A →ₗ[k] W := S.block.comp (LinearMap.pi fun _ => LinearMap.id)

lemma diag_inj : Function.Injective S.diag := by
  let i : letter := IsAlgClosed.lift
  intro x y h
  change S.block (fun _ => x) = S.block (fun _ => y) at h
  have he := S.block_inj h
  exact congrFun he i

lemma diag_action (t : H) (x) : ρ t (S.diag x) = S.diag (S.coeff t x) :=
  S.block_action _ _ t (fun _ => rfl)

end Array
end Scene

lemma conj_step (g τ : G) (x) : ρ g (ρ (g⁻¹ * τ * g) x) = ρ τ (ρ g x) := by
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

lemma mul_inj (g : G) : Function.Injective (ρ g) := by
  refine Function.LeftInverse.injective (g := ρ g⁻¹) (fun x => ?_)
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

abbrev minus (f : Module.End k W) := LinearMap.range (1 - f)

variable (m ρ A) in
structure Constraint (τ : G) : Prop where
  sq (x) : ρ τ (ρ τ x) = x
  bound : ∃ P : W →ₗ[k] A, ∀ x ∈ minus (ρ τ), P x = 0 → x = 0
  tilt : ∃ s ∈ m.J, ∀ x ∈ minus (ρ τ), ∀ y ∈ minus (ρ τ), ρ τ (ρ s x) = ρ s y → x = 0

lemma minus_conj (τ g : G) (x : W) (hx : x ∈ minus (ρ (g⁻¹ * τ * g))) :
    ρ g x ∈ minus (ρ τ) := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨ρ g y, show _ - _ = ρ g (_ - _) from (by rw [map_sub, conj_step]; rfl)⟩

lemma Constraint.conj {τ : G} (c : Constraint m ρ A τ) (g : G) :
    Constraint m ρ A (g⁻¹ * τ * g) where
  sq x := mul_inj (ρ := ρ) g (by rw [conj_step, conj_step, c.sq])
  bound := by
    obtain ⟨P, h⟩ := c.bound
    exact ⟨P ∘ₗ ρ g, fun x hx hp => mul_inj (ρ := ρ) g (by
      rw [map_zero]
      exact h _ (minus_conj _ _ x hx) hp)⟩
  tilt := by
    obtain ⟨s, hs, h⟩ := c.tilt
    refine ⟨g⁻¹ * s * g, by simpa using (inferInstance : m.J.Normal).conj_mem s hs g⁻¹,
      fun x hx y hy he => mul_inj (ρ := ρ) g ?_⟩
    rw [map_zero]
    apply h _ (minus_conj _ _ x hx) _ (minus_conj _ _ y hy)
    rw [← conj_step g, ← conj_step, he, conj_step]

namespace Scene

variable (S : Scene ρ K M A) (t : S.frame.Marked m) {τ : G} (e : Edge m K M τ)
include t

lemma anti (x : W) (hx : x ∈ minus (ρ τ)) :
    x ∈ Set.range (S.frame.sectionMap e) := (t.range_delta e).le hx

include e in
lemma edge_constraint : Constraint m ρ A τ where
  sq x := by
    let n := m.iRoot (g := e.t) e.inertia
    have eq := t.act_eq ((m.root K).mul_mem n n) (m.root K).one_mem (by
      rw [map_mul, map_one, e.t_swap]
      simp)
    rw [Subgroup.coe_mul, map_mul, Subgroup.coe_one, map_one] at eq
    exact DFunLike.congr_fun eq x
  bound := by
    refine ⟨S.proj e.a, fun x hx hz => ?_⟩
    obtain ⟨v,rfl⟩ := S.anti t e x hx
    have : v = 0 := (S.frame.proj_section e v).symm.trans hz
    rw [this, map_zero]
  tilt := by
    obtain ⟨i, ha, hb⟩ := t.sym.third e.ne
    obtain ⟨g, hg, hm⟩ := t.sym.fill (Equiv.swap i e.b)
    -- read at b; lhs at a before t (fixed by g), rhs at i

    have ma : move g e.a = e.a := by
      rw [← play_apply, hm, Equiv.swap_apply_of_ne_of_ne ha.symm e.ne]
    have mi : move g i = e.b := by rw [← play_apply, hm, Equiv.swap_apply_left]
    refine ⟨g, hg, fun x hx y hy he => ?_⟩
    have eq : S.proj e.a x = S.proj i y := by
      have hh := S.equiv e.t e.a (ρ g x)
      rw [S.trivial t.toCalm e.t (m.iJ e.inertia),
        show (e.t : G) = τ from rfl, he, e.left, ← mi, S.equiv, ← ma,
        S.equiv, S.trivial t.toCalm g hg, S.trivial t.toCalm g hg] at hh
      exact hh.symm
    obtain ⟨v, rfl⟩ := S.anti t e x hx
    obtain ⟨w, rfl⟩ := S.anti t e y hy
    have : v = 0 :=
      ((S.frame.proj_section e v).symm.trans eq).trans (S.frame.proj_z ha hb w)
    rw [this, map_zero]

lemma constraint (h : m.I τ) : Constraint m ρ A τ := by
  rcases t.edge_or_zero h with ⟨⟨e⟩⟩|hz
  · exact S.edge_constraint t e
  · have eq (x) : x = ρ τ x := sub_eq_zero.mp (DFunLike.congr_fun hz x)
    have kill (x) (hx : x ∈ minus (ρ τ)) : x = 0 := by
      obtain ⟨y,rfl⟩ := hx
      exact sub_eq_zero.mpr (eq y)
    exact ⟨fun x => by rw [← eq, ← eq],
      ⟨0, fun x hx _ => kill x hx⟩, 1, m.J.one_mem, fun x hx _ _ _ => kill x hx⟩
end Scene

open Module

lemma invol_det [FiniteDimensional k W] (f : End k W) (sq : ∀ x, f (f x) = x) :
    LinearMap.det f = (-1) ^ finrank k (minus f) := by
  let D := minus f
  have neg (x : W) (hx : x ∈ D) : f x = -x := by
    obtain ⟨y, rfl⟩ := hx
    change f (y - f y) = -(_ - _)
    rw [map_sub, sq, neg_sub]; rfl
  have h : D ≤ D.comap f := fun x hx => Submodule.mem_comap.mpr (by
    rw [neg x hx]; exact D.neg_mem hx)
  have r : (f.restrict h : End k D) = (-1 : k) • 1 := LinearMap.ext fun x => Subtype.ext (by
    change f x.val = (-1 : k) • x.val
    rw [neg_smul, one_smul]
    exact neg x x.prop)
  have q : D.mapQ D f h = 1 := by
    apply LinearMap.ext
    rintro ⟨x⟩
    exact ((Submodule.Quotient.eq D (x := x) (y := f x)).mpr ⟨x,rfl⟩).symm
  rw [LinearMap.det_eq_det_mul_det D f h, r, q, LinearMap.det_smul, map_one, map_one,
    mul_one, mul_one]

namespace Constraint

variable {τ : G} [FiniteDimensional k A] [FiniteDimensional L N]

lemma test (c : Constraint m ρ A τ)
    {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (f : ((N →ₐ[L] Ω) → V) →ₗ[k] W) (inj : ∀ x, f x = ρ τ (f x) → x = 0) :
    finrank k V * finrank L N ≤ finrank k A := by
  obtain ⟨P, hp⟩ := c.bound
  have h := (P ∘ₗ (1 - ρ τ) ∘ₗ f).finrank_le_finrank_of_injective
    ((injective_iff_map_eq_zero _).mpr (fun x hx =>
      inj x (sub_eq_zero.mp (hp _ ⟨f x,rfl⟩ hx))))
  rwa [finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    AlgHom.card, smul_eq_mul, mul_comm] at h

variable [FiniteDimensional k B] (U : Scene ρ L N B)
  (gap : finrank k A < 2 * finrank L N)

include U gap in
lemma no_exchange (c : Constraint m ρ A τ) (hb : 2 ≤ finrank k B) : τ ∈ H' := by
  by_contra outside
  refine gap.not_ge ((Nat.mul_le_mul_right _ hb).trans (c.test U.block (fun x hx => ?_)))
  funext i
  rw [← U.proj_block x i, hx]
  exact U.supported x i τ outside

variable {t : L.fixingSubgroup} (c : Constraint m ρ A t) (le : m.J ≤ L.fixingSubgroup)
include c le

/-- Take independent copies under t in each coefficient, hence in this block.
Works in all characteristics. -/
lemma count : finrank k (minus (U.coeff t)) * finrank L N ≤ finrank k A := by
  obtain ⟨g,hg,hs⟩ := c.tilt

  let s : H' := ⟨g, le hg⟩
  let D := minus (U.coeff t)
  have diag (x : D) : U.diag x ∈ minus (ρ t) := by
    obtain ⟨x, v, rfl⟩ := x
    exact ⟨U.diag v, show U.diag v - ρ t (U.diag v) = U.diag (v - U.coeff t v)
      from (by rw [map_sub, U.diag_action])⟩

  let f : ((N →ₐ[L] Ω) → D) →ₗ[k] ((N →ₐ[L] Ω) → B) :=
    LinearMap.pi fun i => U.coeff s ∘ₗ D.subtype ∘ₗ LinearMap.proj i
  refine c.test (U.block ∘ₗ f) fun x hx => ?_
  change U.block (f x) = ρ t (U.block (f x)) at hx
  funext i
  have h : U.coeff t (U.coeff s (x i)) = U.coeff s (x (move t i)) := by
    change U.coeff t (f x i) = f x (move t i)
    rw [← U.proj_block (f x) i, ← U.equiv, ← hx, U.proj_block]
  refine Subtype.ext (U.diag_inj ?_)
  change U.diag (x i) = U.diag 0
  rw [map_zero]
  apply hs _ (diag (x i)) _ (diag (x (move t i)))
  rw [show g = (s : G) from rfl, U.diag_action, U.diag_action, U.diag_action, h]

include gap in
lemma coeff_fixed (sharp : (2 : k) = 0 → finrank k A < finrank L N)
    (det : LinearMap.det (U.coeff t) = 1) (x) : U.coeff t x = x := by
  let d := finrank k (minus (U.coeff t))
  have bound : d * finrank L N ≤ finrank k A := c.count U le
  have small : d < 2 := lt_of_not_ge fun h =>
    gap.not_ge ((Nat.mul_le_mul_right _ h).trans bound)
  have parity : (-1 : k) ^ d = 1 := (invol_det _ (fun x => U.diag_inj (by
    rw [← U.diag_action, ← U.diag_action, c.sq]))).symm.trans det
  have nr : d ≠ 1 := by
    intro r
    rw [r,pow_one] at parity
    rw [r,one_mul] at bound
    exact (sharp (by rw [← one_add_one_eq_two]; exact eq_neg_iff_add_eq_zero.mp parity.symm)).not_ge bound
  have e : minus (U.coeff t) = ⊥ :=
    Submodule.finrank_eq_zero.mp (show d = 0 by omega)
  exact (sub_eq_zero.mp (Submodule.mem_bot k |>.mp (e.le ⟨x,rfl⟩))).symm

end Constraint

/-- Where a swap can act: the competitor too is calm. -/
lemma Scene.calm [FiniteDimensional k A] [FiniteDimensional k B]
    [FiniteDimensional L N]
    (S : Scene ρ K M A) (t : S.frame.Marked m) (U : Scene ρ L N B)
    (gap : finrank k A < 2 * finrank L N) (hb : 2 ≤ finrank k B)
    (sharp : (2 : k) = 0 → finrank k A < finrank L N)
    (det : ∀ (g τ : G), m.I τ → ∀ d : H', (d : G) = g⁻¹ * τ * g →
      LinearMap.det (U.coeff d) = 1) :
    U.frame.Calm m := by
  have each (g τ : G) (h : m.I τ) : g⁻¹ * τ * g ∈ H' :=
    ((S.constraint t h).conj g).no_exchange U gap hb
  have le := m.le _ each
  have finer : m.J ≤ U.frame.coeff.ker.map (H').subtype := by
    refine m.le _ fun g τ h => ?_
    let d : H' := ⟨_, each g τ h⟩
    have c : Constraint m ρ A d := (S.constraint t h).conj g
    exact ⟨d, MonoidHom.mem_ker.mpr (AddMonoidHom.ext
      (c.coeff_fixed U gap le sharp (det g τ h d rfl))), rfl⟩
  refine ⟨le, fun d hd => ?_⟩
  obtain ⟨x, hx, e⟩ := finer hd
  rw [← show x = d from Subtype.ext e]
  exact hx

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery
