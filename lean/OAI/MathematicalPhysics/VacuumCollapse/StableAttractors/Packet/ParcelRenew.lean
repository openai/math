module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelEst

-- internal

/-!
# Renewal principle for packet profiles
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open Set Filter Topology

open Ep (K H)

variable [Epoch] [Ladder]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : ℋ Parcel} {f : ℋ (X 3 → E)} {A B : ℋ ℝ}

open Gauge Parcel
open PO -- internal

/-- An amplitude improvement on values improves the whole packet if the
ratio is moderate. -/
theorem Packed.renew (hf : Packed p f A) (hp : Shape p)
    (h : ∃ m : ℝ, K.g.Dom A (B * K.val ^ m))
    (hval : ∀ x : ℋ (X 3), Ev (x ∈ p.box) → K.g.Dom (f x) B) :
    Packed p f B := /-impl-/ by
  obtain ⟨m, hm⟩ := h
  have hs : Ready p.box p.caps := Ready.cube
    (by evt [hp.wide_pos] with hw; positivity)
    (fun i => by dust [hp.caps_lo i, hp.wide_mag])
  exact ⟨fun x hx => hs.renew ⟨m, fun y hy => (hf.env y hy).mono hm⟩
      (fun y hy => dom_peel.mpr (hval y hy)) hx,
    fun x hx ht => by dust [hf.tail x hx ht, hm],
    fun k hk ht => by dust [hf.narrow k hk ht, hm]⟩

-- begin internal

private theorem cost_prod (hp : Shape p) (w : List (Fin 3)) :
    K.Lo 0 (w.map p.caps).prod := by
  induction w with
  | nil => simp only [List.map_nil, List.prod_nil]; dust []
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons]
    dust [hp.caps_lo i, ih]

-- end internal

/-- A rough profile is packed at amplitude A if

* its **values** are dominated by A;
* to every power accuracy its **values** are approximated by a packed profile,
  of amplitude allowed a power loss depending on accuracy.

Proof on the peeled side: interpolate on the error, so the approximation
transfers even the anisotropic derivative bounds. -/
theorem Packed.of_approx (hp : Shape p) {s m : ℝ}
    (hr : ∀ x : ℋ (X 3), Ev (x ∈ p.box) →
      K.g.Sym ⊤ f x (fun _ => K.val ^ s) (A * K.val ^ m))
    (hv : ∀ x : ℋ (X 3), Ev (x ∈ p.box) → K.g.Dom (f x) A)
    (ha : ∀ r : ℝ, ∃ e : ℝ, ∃ g : ℋ (X 3 → E),
      Packed p g (A * K.val ^ e) ∧
      ∀ x : ℋ (X 3), Ev (x ∈ p.box) → K.g.Dom (f x - g x) (A * K.val ^ r)) :
    Packed p f A := /-impl-/ by
  -- Can renew the approximant g directly to A.
  have app (r : ℝ) : ∃ g : ℋ (X 3 → E), Packed p g A ∧
      ∀ x : ℋ (X 3), Ev (x ∈ p.box) → K.g.Dom (f x - g x) (A * K.val ^ r) := by
    obtain ⟨e, g, hg, he⟩ := ha (min r 0)
    exact ⟨g, hg.renew hp ⟨e, Dom.refl⟩ (fun x hx => by dust [he x hx, hv x hx]),
      fun x hx => by dust [he x hx]⟩
  -- Put rough caps K^d on the peeled profiles.
  let d : ℝ := max 1 s
  have hd : 1 ≤ d := le_max_left _ _
  have htone : K.g.Dom p.tone (K.val ^ d) := by dust [hp.tone_hi, hd]
  have hrs (y : ℋ (X 3)) (hy : Ev (y ∈ p.box)) :
      K.g.Sym ⊤ (p.peel f) y (fun _ => K.val ^ d) (A * K.val ^ m) :=
    (((sym_cis (hp.phase_drift y).neg).cost (fun _ => htone)).smul
      ((hr y hy).cost (fun _ => by dust [show s ≤ d from le_max_right _ _]))).mono (by dust [])
  constructor
  · intro x hx
    refine ⟨(hrs x hx).uc, fun w _ _ => ?_⟩
    -- Choose accuracy K^r paying for the rough caps through this order.
    let r : ℝ := -(w.length * d)
    obtain ⟨g, hg, he⟩ := app r
    have hs : Ready p.box (fun _ => K.val ^ d) := Ready.cube
      (by evt [hp.wide_pos] with hw; positivity) (fun i => by dust [hp.wide_mag, hd])
    have hw : K.g.Sym ⊤ (fun y => p.peel f y - p.peel g y) x (fun _ => K.val ^ d)
        (A * K.val ^ r) := by
      refine hs.renew ⟨max 0 m - r, fun y hy => ?_⟩ (fun y hy => ?_) hx
      · exact ((hrs y hy).mono (by dust [])).sub
          (((hg.env y hy).cost fun i => (hp.cap i).trans htone).mono (by dust []))
      · exact (dom_peel (f := fun y => f y - g y) (p := p) |>.mpr (he y hy)).congr
          (Ev.all (smul_sub _ _ _))
    have hdif : K.g.Dom (pds w (p.peel f) x - pds w (p.peel g) x) A := by
      refine ((hw.bound w le_top).trans ?_).congr ?_
      · simp only [List.map_const', List.prod_replicate]
        unfold r
        dust []
      · evt [(hrs x hx).uc w.length le_top, (hg.env x hx).uc w.length le_top] with h1 h2
        exact pds_sub _ h1 h2
    dust +defeq [hdif, (hg.env x hx).bound w le_top, cost_prod hp w]
  · intro x hx ht r
    obtain ⟨g, hg, he⟩ := app r
    dust [he x hx, hg.tail x hx ht]
  · intro k hk ht r
    obtain ⟨g, hg, he⟩ := app r
    dust [hp.hear_sub he k, hg.narrow k hk ht]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
