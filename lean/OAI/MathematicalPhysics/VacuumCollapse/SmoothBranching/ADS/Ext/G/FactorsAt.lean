module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits

/-!
# Passing variations through a jet representation

A local differential expression `f`, evaluated at any particular point of spacetime,
typically factors through a finite jet `j`. We don't want to prescribe any one representation
of jets or make the *definitions* of our equations depend on such a choice, so we use
variations as in `var1` etc. Here we record that to evaluate the variations it suffices to
pass to jets by *any* such factorization.

No regularity assumptions are needed apart from stability of a class of admissible inputs in
the directions being used; along each such direction `v` the representation `j` should be
affine with slope `j v`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open Filter

variable [Zoom] {X Y Z : Type} [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y]

/-- On some set of inputs stable in directions from `V`, a jet representation of `f`. -/
def FactorsAt (f : X → Z) (x : X) (V : Set X) (g : Y → Z) (j : X → Y) : Prop :=
  ∃ S : Set X, x ∈ S ∧ (∀ a ∈ S, f a = g (j a)) ∧
    ∀ a ∈ S, ∀ v ∈ V, ∀ᶠ t : K in nhdsZ 0, a + t • v ∈ S ∧ j (a + t • v) = j a + t • j v

namespace FactorsAt

variable {f : X → Z} {x : X} {V : Set X} {g : Y → Z} {j : X → Y}

theorem global (hx : x ∈ V)
    (lin : ∀ a ∈ V, ∀ v ∈ V, ∀ t : K,
      a + t • v ∈ V ∧ j (a + t • v) = j a + t • j v)
    (eqn : ∀ a ∈ V, f a = g (j a)) : FactorsAt f x V g j :=
  ⟨V, hx, eqn, fun a ha v hv => .of_forall (lin a ha v hv)⟩

theorem localize [Prices Y] [PriceGroup Y] [PriceSMul K Y] [PriceFinite Y]
    (hx : x ∈ V)
    (lin : ∀ a ∈ V, ∀ v ∈ V, ∀ t : K,
      a + t • v ∈ V ∧ j (a + t • v) = j a + t • j v)
    {p : ℝ} (eqn : ∀ a ∈ V, j a ∈ disc p (j x) → f a = g (j a)) :
    FactorsAt f x V g j := by
  refine ⟨V ∩ j ⁻¹' disc p (j x), ⟨hx, mem_disc_self⟩,
    fun a ha => eqn a ha.1 ha.2, fun a ha v hv => ?_⟩
  have hd : j a ∈ disc p (j x) := ha.2
  have ha' : disc p (j x) ∈ nhdsZ (j a) := ⟨p, disc_subset hd⟩
  filter_upwards [(limZ_line (j a) (j v)).tendsto.eventually ha'] with t ht
  obtain ⟨h₁,h₂⟩ := lin a ha.1 v hv t
  exact ⟨⟨h₁,Set.mem_preimage.mpr (h₂.symm ▸ ht)⟩,h₂⟩

theorem value (h : FactorsAt f x V g j) : f x = g (j x) := by
  obtain ⟨_,hx,e,_⟩ := h
  exact e _ hx

variable [AddCommGroup Z] [SMul K Z] [Prices Z] [PriceGroup Z]

theorem direction (h : FactorsAt f x V g j) {v : X} (hv : v ∈ V) :
    FactorsAt (fun a => difZ f a v) x V (fun b => difZ g b (j v)) j := by
  obtain ⟨S,hx,e,s⟩ := h
  refine ⟨S,hx, fun a ha => difZ_congr_line ?_,s⟩
  filter_upwards [s a ha v hv] with t ⟨ht,et⟩
  rw [e _ ht,et]

theorem iterZ (h : FactorsAt f x V g j) {n : ℕ}
    {v : Fin n → X} (hv : ∀ i, v i ∈ V) :
    iterZ n f x v = iterZ n g (j x) (j ∘ v) := by
  induction n generalizing x with
  | zero => simpa using h.value
  | succ n ih =>
    rw [iterZ_succ,iterZ_succ]
    obtain ⟨S,hx,e,s⟩ := h
    apply difZ_congr_line
    filter_upwards [s x hx _ (hv 0)] with t ⟨ht,et⟩
    dsimp
    rw [← et]
    exact ih ⟨S,ht,e,s⟩ fun i => hv i.succ

theorem difZ₃ (h : FactorsAt f x V g j) {u v w : X}
    (hu : u ∈ V) (hv : v ∈ V) (hw : w ∈ V) :
    difZ (fun a => difZ (fun b => difZ f b w) a v) x u =
      difZ (fun a => difZ (fun b => difZ g b (j w)) a (j v)) (j x) (j u) :=
  (((h.direction hw).direction hv).direction hu).value

theorem difZ₂ (h : FactorsAt f x V g j) {u v : X}
    (hu : u ∈ V) (hv : v ∈ V) :
    difZ (fun a => difZ f a v) x u = difZ (fun a => difZ g a (j v)) (j x) (j u) :=
  ((h.direction hv).direction hu).value

theorem difZ (h : FactorsAt f x V g j) {u : X} (hu : u ∈ V) :
    difZ f x u = difZ g (j x) (j u) :=
  (h.direction hu).value

open Tint (re im)

variable {A B C : Type} [Hue X A] [Hue Y B] [Hue Z C]
  [Tint A X] [Tint B Y] [Tint C Z]

theorem var1 (h : FactorsAt f x V g j) {u : A}
    (hu : re u ∈ V ∧ im u ∈ V) :
    var1 f x u = var1 g (j x) (tint j u) := by
  simp only [G.var1, tint, Tint.re_pack, Tint.im_pack, h.difZ hu.1, h.difZ hu.2]

theorem var2 (h : FactorsAt f x V g j) {u v : A}
    (hu : re u ∈ V ∧ im u ∈ V) (hv : re v ∈ V ∧ im v ∈ V) :
    var2 f x u v = var2 g (j x) (tint j u) (tint j v) := by
  simp only [G.var2, tint2, tint, Tint.re_pack, Tint.im_pack, h.difZ₂, hu, hv]

theorem var3 (h : FactorsAt f x V g j) {u v w : A}
    (hu : re u ∈ V ∧ im u ∈ V) (hv : re v ∈ V ∧ im v ∈ V)
    (hw : re w ∈ V ∧ im w ∈ V) :
    var3 f x u v w = var3 g (j x) (tint j u) (tint j v) (tint j w) := by
  simp only [G.var3, tint3, tint, Tint.re_pack, Tint.im_pack, h.difZ₃, hu, hv, hw]

end FactorsAt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
