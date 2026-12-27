module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Words
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Equations
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Slice

/-!
# Monomialization of clear functions and generation by plaque dLog's

Over a good base, a function with invertible restriction to the interior
is a monomial in boundary equations up to a unit.
Accordingly in generators for weight we can restrict to logarithmic
factors of active equations.


-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : QP R}


namespace Boundary

variable {D : Boundary X} {v : View R}

namespace Plaque

variable (p : D.Plaque)

/-- Equations in plaque chart for intersection of given cuts. -/
lemma cutEquations {I : Type} {u : Y ⟶ X} (i : I → D.I)
    (h : Cut.CutBy (D.cut ∘ i) u.hom) :
    p.c.CutEquations u.hom (p.param ∘ i) := by
  intro S _ a r hr
  rw [h.range]
  refine forall_congr' fun j => ?_
  have hx := p.c.contains_map_pt r hr
  rw [Function.comp_apply, p.zero_param hx, p.c.coord_of_contains hx, p.c.lift_map_pt]
  exact Iff.rfl

lemma cutEquations_stratum (s : Set D.I) :
    p.c.CutEquations (D.stratumι s).hom (fun i : s => p.param i) :=
  p.cutEquations Subtype.val (D.sub s).cutBy

section
variable {x : X.space.All} (hx : x ∈ p.c.region)
include hx

lemma often_ne (i : D.I) : ∃ᶠ z in 𝓝 x, p.eqn i z ≠ 0 :=
  ((D.frequently_punct .alg (p.clears hx i).nonzero)).filter_mono (X.thread_le .alg x)

variable [GoodBase R]

lemma razor (i : D.I) : Sch.Razor x (p.eqn i) := by
  let j : Unit → D.I := fun _ => i
  let B := D.select j (Function.injective_of_subsingleton _)
  exact (p.cutEquations j B.cutBy).razor hx (p.often_ne hx i)

/-- Divisibility by a plaque equation. -/
lemma dvd (i : D.I) {f : X.space.All → ℂ} (hf : Sch.AlgAt f x)
    (he : ∀ᶠ z in 𝓝 x, (D.cut i).Zero z.pt → f z = 0) :
    ∃ g, Sch.AlgAt g x ∧ f =ᶠ[𝓝 x] g * p.eqn i := by
  apply or_self_iff.mp
  apply (p.razor hx i).split f f hf hf
  filter_upwards [p.c.region_mem hx, he] with z hz h e
  rw [h ((p.zero_eqn hz i).mpr e), mul_zero]

/-- Two plaque equations for a cut differ by a regular unit. -/
lemma associate (q : D.Plaque) (kx : x ∈ q.c.region) (i : D.I) :
    ∃ f, Sch.AlgAt f x ∧ f x ≠ 0 ∧ p.eqn i =ᶠ[𝓝 x] f * q.eqn i := by
  obtain ⟨f,hf,e⟩ := q.dvd kx i (p.clears hx i).algAt
    ((p.c.region_mem hx).mono fun _ hz => (p.zero_eqn hz i).mp)
  obtain ⟨g,hg,d⟩ := p.dvd hx i (q.clears kx i).algAt
    ((q.c.region_mem kx).mono fun _ hz => (q.zero_eqn hz i).mp)
  have h : f*g =ᶠ[𝓝 x] 1 := by
    apply (hf.mul hg).cancel .one (p.eqn i) (p.clears hx i).algAt (p.often_ne hx i)
    rw [mul_assoc, one_mul]
    exact (e.trans (EventuallyEq.rfl.mul d)).symm
  exact ⟨f,hf,left_ne_zero_of_mul_eq_one h.eq_of_nhds,e⟩

/-- Monomialization using only active equation functions. -/
lemma monomial {f : X.space.All → ℂ} (hf : D.Clears f x) :
    ∃ (n : p.active → ℕ) (g : X.space.All → ℂ), Sch.AlgAt g x ∧ g x ≠ 0 ∧
      f =ᶠ[𝓝 x] g * (∏ i : p.active, p.eqn i ^ n i) := by
  apply Sch.AlgAt.monomial (z := fun i : p.active => p.eqn i)
    (fun i => p.razor hx i) hf.algAt
  filter_upwards [p.c.region_mem hx, (D.eventually_punct .alg).mp hf.nonzero]
    with z hz k h
  exact k ((p.mem_inner_iff hz).mpr (fun i => by rw [← p.eqn_slot]; exact h i))

/-- Induction on a clear function by units, equations and multiplication. -/
lemma induct_clears (P : (X.space.All → ℂ) → Prop)
    (unit : ∀ {f}, Sch.AlgAt f x → f x ≠ 0 → P f)
    (eqn : ∀ i : p.active, P (p.eqn i))
    (mul : ∀ {f g}, D.Clears f x → D.Clears g x → P f → P g → P (f*g))
    (congr : ∀ {f g}, P f → g =ᶠ[𝓝 x] f → P g)
    {f : X.space.All → ℂ} (hf : D.Clears f x) : P f := by
  let M : Submonoid (X.space.All → ℂ) := {
    carrier := {f | D.Clears f x ∧ P f}
    one_mem' := ⟨.one, unit .one one_ne_zero⟩
    mul_mem' := fun h k => ⟨h.1.mul k.1, mul h.1 k.1 h.2 k.2⟩
  }
  obtain ⟨n,g,hg,h,e⟩ := p.monomial hx hf
  have hm : ∏ i : p.active, p.eqn i ^ n i ∈ M :=
    M.prod_mem fun i _ => M.pow_mem ⟨p.clears hx i, eqn i⟩ _
  exact congr (mul (.of_ne hg h) hm.1 (unit hg h) hm.2) e

end
end Plaque

section

variable {x : v.site X} {f g : X.space.All → ℂ}

/-- Congruence of differentials, before puncturing. -/
lemma df_nh (he : f =ᶠ[v.nh x] g) : X.Match (v.nh x) (X.df f) (X.df g) := by
  rw [← punct_none]
  rw [← punct_none] at he
  exact d_match (.fn he)

lemma dLog_match (he : f =ᶠ[D.punct v x] g) : X.Match (D.punct v x) (X.dLog f) (X.dLog g) :=
  (d_match (.fn he)).smul he.inv

lemma dLog_nh (he : f =ᶠ[v.nh x] g) : X.Match (v.nh x) (X.dLog f) (X.dLog g) :=
  (df_nh he).smul he.inv

lemma Clears.dLog_mul (hf : D.Clears f (v.atPt x)) (hg : D.Clears g (v.atPt x)) :
    X.Match (D.punct v x) (X.dLog (f*g)) (X.dLog f + X.dLog g) := by
  filter_upwards [hf.nz,hg.nz,
    hf.reg.eventually_fiber.filter_mono (D.punct_le_nh v x),
    hg.reg.eventually_fiber.filter_mono (D.punct_le_nh v x)]
    with _ a b h k using h.dLog_mul k a b

lemma Clears.smul_dLog (hf : D.Clears f (v.atPt x)) :
    X.Match (D.punct v x) (f • X.dLog f) (X.df f) :=
  hf.nz.mono fun _ hn => X.smul_dLog hn

lemma Valid.dLog_of_ne (hf : v.Reg f x) (hx : f (v.atPt x) ≠ 0) :
    D.Valid v (X.dLog f) x :=
  (Valid.df hf).smul (hf.inv hx)

namespace Plaque

variable [GoodBase R] (p : D.Plaque) (hx : v.atPt x ∈ p.c.region)
include hx

/-- Changing equation changes the logarithmic differential by an ordinary form. -/
lemma dLog_change (q : D.Plaque) (kx : v.atPt x ∈ q.c.region) (i : D.I) :
    ∃ α, (none X).Valid v α x ∧
      X.Match (D.punct v x) (X.dLog (p.eqn i)) (α + X.dLog (q.eqn i)) := by
  obtain ⟨f,hf,h,e⟩ := p.associate hx q kx i
  have c := Clears.of_ne (D := D) hf h
  exact ⟨_, .dLog_of_ne (.of_algAt hf) h,
    (dLog_match (e.filter_mono (D.punct_le v x))).trans
      (c.dLog_mul (q.clears kx i))⟩

/-- Weight generation by active logarithmic differentials on the plaque. -/
lemma induct_weighs (P : ℤ → X.Raw → Prop)
    (zero : ∀ {m}, P m 0)
    (fn : ∀ {m f}, v.Reg f x → 0 ≤ m → P m (X.fn f))
    (add : ∀ {m α β}, P m α → P m β → P m (α+β))
    (df : ∀ {m f α}, v.Reg f x → P m α → P m (X.df f * α))
    (slot : ∀ {m α} (i : p.active), P (m-1) α → P m (X.dLog (p.eqn i) * α))
    (congr : ∀ {m α β}, P m α → X.Match (D.punct v x) β α → P m β)
    {m : ℤ} {α : X.Raw} (h : D.Weighs v x m α) : P m α := by
  suffices ∀ {n} (_ : m ≤ n) {f}, v.Reg f x → P n (X.fn f * α) by
    simpa using this le_rfl .one
  have commute (f : X.space.All → ℂ) (β γ : X.Raw) :
      X.fn f * (β * γ) = β * (X.fn f * γ) := by
    rw [← mul_assoc, X.fn_mul, ← X.mul_fn, mul_assoc]
  induction h with
  | zero => intros; rw [mul_zero]; exact zero
  | fn hf hm =>
    intro _ le _ hg; rw [← map_mul]; exact fn (hg.mul hf) (hm.trans le)
  | add _ _ ih ik =>
    intro _ le _ hg; rw [mul_add]; exact add (ih le hg) (ik le hg)
  | left_df hf _ ih =>
    intro _ le _ hg; rw [commute]; exact df hf (ih le hg)
  | congr _ e ih =>
    intro _ le _ hg; exact congr (ih le hg) ((QP.Match.refl _).mul e)
  | @left_dLog m f α hf _ ih =>
    intro n le g hg
    rw [commute]
    refine p.induct_clears hx (fun f => P n (X.dLog f * (X.fn g * α))) ?_ ?_ ?_ ?_ hf
    · intro f a b
      rw [QP.dLog_eq, mul_assoc, commute _ (X.df f), ← mul_assoc (X.fn _), ← map_mul]
      have hr : v.Reg f x := .of_algAt a
      exact df hr (ih (by omega) ((hr.inv b).mul hg))
    · intro i
      exact slot i (ih (by omega) hg)
    · intro f f' a b ha hb
      refine congr ?_ ((a.dLog_mul b).mul (QP.Match.refl _))
      rw [add_mul]
      exact add ha hb
    · intro _ _ ha e
      exact congr ha ((dLog_match (e.filter_mono (D.punct_le v x))).mul .rfl)

lemma induct_valid (P : X.Raw → Prop)
    (fn : ∀ {f}, v.Reg f x → P (X.fn f))
    (add : ∀ {α β}, P α → P β → P (α+β))
    (df : ∀ {f α}, v.Reg f x → P α → P (X.df f * α))
    (slot : ∀ {α} (i : p.active), P α → P (X.dLog (p.eqn i) * α))
    (congr : ∀ {α β}, P α → X.Match (D.punct v x) β α → P β)
    {α : X.Raw} (h : D.Valid v α x) : P α :=
  let ⟨_,hw⟩ := h
  p.induct_weighs hx (fun _ => P)
    (by simpa using fn .zero) (fun hf _ => fn hf) add df slot congr hw

end Plaque
end
end Boundary

/-! ## Word identities for working with the generators -/

namespace QP

variable (X)
variable {α : X.Raw}

lemma odd_odd (α : X.Raw) : X.odd (X.odd α) = α :=
  funext fun _ => Blade.odd_odd _

lemma deg_one_eq (h : X.Deg 1 α) (x : X.space.All) :
    α x = Blade.of (Blade.read (α x)) :=
  (congrFun h x).symm.trans (Blade.part_one_read _)

lemma deg_one_mul (h : X.Deg 1 α) (β : X.Raw) :
    α * β = X.odd β * α := by
  funext x
  rw [Pi.mul_apply, Pi.mul_apply, X.deg_one_eq h x]
  exact Blade.of_mul ..

lemma mul_deg_one (h : X.Deg 1 α) (β : X.Raw) :
    β * α = α * X.odd β := by rw [X.deg_one_mul h, odd_odd]

variable {ι : Type*} [LinearOrder ι] {a : ι → X.Raw} (ha : ∀ i, X.Deg 1 (a i))
  {i : ι} {s : Finset ι}
include ha

lemma word_mono (s : Finset ι) (x : X.space.All) :
    pword a s x = Blade.mono (fun i => Blade.read (a i x)) s :=
  (pword_apply ..).trans (pword_congr fun i _ => X.deg_one_eq (ha i) x)

lemma mul_word_zero (hi : i ∈ s) : a i * pword a s = 0 := by
  funext x
  rw [Pi.mul_apply, X.deg_one_eq (ha i) x, X.word_mono ha]
  exact Blade.of_mul_mono_zero (fun i => Blade.read (a i x)) hi

lemma mul_word (hi : i ∉ s) :
    a i * pword a s = (-1:ℂ)^(Blade.crossings i s : ℤ) • pword a (insert i s) := by
  funext x
  rw [Pi.mul_apply, Pi.smul_apply, zpow_natCast,
    X.deg_one_eq (ha i) x, X.word_mono ha, X.word_mono ha]
  exact Blade.of_mul_mono (fun i => Blade.read (a i x)) hi

lemma word_erase (hi : i ∈ s) :
    pword a s = (-1:ℂ)^(Blade.crossings i (s.erase i) : ℤ) •
      (a i * pword a (s.erase i)) := by
  rw [X.mul_word ha (Finset.notMem_erase _ _), Finset.insert_erase hi, smul_smul]
  rw [neg_one_zpow_eq_ite]
  split <;> simp

end QP

lemma neg_one_stable {A : Type*} [AddCommGroup A] [Module ℂ A] (P : A → Prop)
    (neg : ∀ {x}, P x → P (-x)) (n : ℤ) {x} (h : P x) :
    P ((-1:ℂ)^n • x) := by
  rw [neg_one_zpow_eq_ite]
  split
  · rwa [one_smul]
  · rw [neg_smul, one_smul]; exact neg h

variable {D : Boundary X} {v : View R} {x : v.site X} {m : ℤ} {α : X.Raw}

lemma View.Reg.sign {f : X.space.All → ℂ} (h : v.Reg f x) (n : ℤ) :
    v.Reg ((-1:ℂ)^n • f) x :=
  neg_one_stable (v.Reg · x) View.Reg.neg n h

namespace Boundary

lemma Weighs.sign (h : D.Weighs v x m α) (n : ℤ) :
    D.Weighs v x m ((-1:ℂ)^n • α) :=
  neg_one_stable _ Weighs.neg n h

lemma Valid.sign (h : D.Valid v α x) (n : ℤ) :
    D.Valid v ((-1:ℂ)^n • α) x :=
  neg_one_stable (D.Valid v · x) Valid.neg n h

namespace Plaque

variable (p : D.Plaque)

section
variable {s : Finset p.ι} {i : p.ι}

lemma atom_mul_mono_zero (hi : i ∈ s) : p.atom i * p.mono s = 0 :=
  X.mul_word_zero p.deg_atom hi

lemma atom_mul_mono (hi : i ∉ s) :
    p.atom i * p.mono s = (-1:ℂ)^(Blade.crossings i s : ℤ) • p.mono (insert i s) :=
  X.mul_word p.deg_atom hi

lemma mono_erase (hi : i ∈ s) :
    p.mono s = (-1:ℂ)^(Blade.crossings i (s.erase i) : ℤ) •
      (p.atom i * p.mono (s.erase i)) :=
  X.word_erase p.deg_atom hi

end

section
variable [LinearOrder D.I] {s : Finset D.I} {i : D.I}

lemma dLog_mul_log_zero (hi : i ∈ s) : X.dLog (p.eqn i) * p.log s = 0 :=
  X.mul_word_zero (fun i => X.deg_dLog (p.eqn i)) hi

lemma dLog_mul_log (hi : i ∉ s) :
    X.dLog (p.eqn i) * p.log s = (-1:ℂ)^(Blade.crossings i s : ℤ) • p.log (insert i s) :=
  X.mul_word (fun i => X.deg_dLog (p.eqn i)) hi

lemma log_erase (hi : i ∈ s) :
    p.log s = (-1:ℂ)^(Blade.crossings i (s.erase i) : ℤ) •
      (X.dLog (p.eqn i) * p.log (s.erase i)) :=
  X.word_erase (fun i => X.deg_dLog (p.eqn i)) hi

end

end Plaque
end Boundary
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
