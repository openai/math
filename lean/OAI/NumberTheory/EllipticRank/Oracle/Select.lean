module
public import OAI.NumberTheory.EllipticRank.Oracle.Realize

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

namespace Oracle

/-!
## Selecting a winner

A general menu selection lemma underlying the exact residue maximum.
-/

variable {S : Site} {G : Scale}

@[trop_trigger precision] theorem precision_ge : 2 ≤ precision :=
  le_max_left ..

@[trop_trigger ceiling] theorem ceiling_ge : 2 * precision ≤ ceiling := by
  have e (x : ℝˢ) (hx : 0 ≤ x) : 2*x ≤ hexp x := by
    standardize with hx
    calc
      2*x ≤ (x/2 + 1)^2 := by nlinarith [sq_nonneg (x/2 - 1)]
      _ ≤ (Real.exp (x/2))^2 :=
        pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp _) _
      _ = _ := by rw [sq,← Real.exp_add, add_halves]
  exact e _ (by trop)

theorem Low.thin {x : ℝˢ} (h : Low G) (m : G.Mod x) : Thin x := by trop

theorem Wins.res {x y : ℝˢ} (w : Wins x y) (h : Low G) (m : G.Mod y) :
    y ≤ₐ[G.v] x := by
  have d : y - x ≤ 1/precision^2 * (precision - y) := by unfold Wins at w; linarith
  trop

/-- A menu with safe leaves, bounded-above values at the scale,
and some moderate value. Moderation may be pointwise. -/
structure Viable (S : Site) (G : Scale) (m : Menu) : Prop where
  safe : ∀ f ∈ m, Safe S G f
  upper : ∀ f ∈ m, G.Mod (max (master.eval f) 0)
  has : ∃ f ∈ m, G.Mod (master.eval f)

structure Winner (G : Scale) (m : Menu) (f : Read) : Prop where
  mem : f ∈ m
  mod : G.Mod (master.eval f)
  beats : ∀ g ∈ m, master.eval g ≤ₐ[G.v] master.eval f

variable {m : Menu} {x : G.R} {f : Read}

theorem Offers.viable (o : Offers S m x) : Viable S G m where
  safe := o.safe
  upper g hg := by trop only [o.le g hg]
  has :=
    let ⟨g,hg,e⟩ := o.attain
    ⟨g,hg,by trop only [e]⟩

theorem Winner.attains (w : Winner G m f) (o : Offers S m x) :
    master.eval f =ₐ[G.v] x.val := by
  obtain ⟨g,hg,e⟩ := o.attain
  trop only [o.le _ w.mem, w.beats g hg, e]

theorem Viable.winner (v : Viable S G m) (mem : f ∈ m)
    (b : ∀ g ∈ m, G.Mod (master.eval g) → master.eval g ≤ₐ[G.v] master.eval f) :
    Winner G m f := by
  have mf : G.Mod (master.eval f) := by
    obtain ⟨g,hg,mg⟩ := v.has
    trop only [b g hg mg, mg, v.upper _ mem]
  refine ⟨mem,mf,fun g hg => ?_⟩
  by_cases mg : G.Mod (master.eval g)
  · exact b g hg mg
  trop only [mg,mf,v.upper g hg]

theorem Low.guarded {z : ℝˢ} (h : Low G) (mz : G.Mod z) : Guarded z := by trop

theorem Guarded.box {z : ℝˢ} (h : Guarded z) : Box z := by
  constructor
  · trop
  · have t : |z| < ceiling / 2 := by trop
    linarith [ceiling_ge, (abs_lt.mp t).1]

theorem Viable.nonempty (v : Viable S G m) : ∃ f, f ∈ m :=
  let ⟨g,hg,_⟩ := v.has
  ⟨g,hg⟩

/-- A single internal selector wins any viable menu whose leaves
are evaluated as on blank. At high scales, that's every viable menu. -/
theorem select_blank :
    ∃ p : Menu ⟶ᵢ Read, ∀ (G : Scale) (m : Menu) {S : Site},
      Viable S G m → (∀ g ∈ m, master.eval g = g blank) → Winner G m (p m) := by
  obtain ⟨p,hp⟩ := optimizeBlank (1 / horizonH) (by trop)
  refine ⟨p,fun G m _ v e => ?_⟩
  have b (g) (hg : g ∈ m) : g blank ≤ horizonH := by
    rw [← e _ hg]
    trop only [v.upper g hg, G.below]
  obtain ⟨mem,win⟩ := hp m v.nonempty ⟨_,b⟩
  refine v.winner mem (fun g hg _ => ?_)
  rw [e g hg,e _ mem]
  trop only [win g hg, G.below]

variable {I : Obj}

/-- Internal selection across Testable viable menus. -/
theorem select [Testable I] (m : I ⟶ᵢ Menu) (v : ∀ i, Viable S G (m i)) :
    ∃ p : Menu ⟶ᵢ Read, ∀ i, Winner G (m i) (p (m i)) := by
  by_cases l : Low G
  swap
  · obtain ⟨p,hp⟩ := select_blank
    exact ⟨p,fun i => hp G _ (v i) (fun g hg => ((v i).safe g hg).const l _)⟩
  obtain ⟨s,hs,h⟩ := fits_range (★(m) : I ⟶ᵢ fixed (Reader → Prop))
  have h' (m' : Menu) : ★(m' ∈ s) ↔ ∃ i, m i = m' := by
    standardize with h
    exact h m'
  obtain ⟨p,hp⟩ := spec.opt s hs (S.often.mono (fun t ht m' hm => by
    obtain ⟨i,rfl⟩ := (h' m').mp hm
    exact ⟨(v i).nonempty,fun r hr => (((v i).safe r hr).guard l t ht).box⟩))
  refine ⟨p,fun i => ?_⟩
  obtain ⟨mem,win⟩ := hp _ ((h' _).mpr ⟨i,rfl⟩)
  exact (v i).winner mem (fun g hg mg => (win g hg).res l mg)

/-- Simultaneous internal attainment. -/
theorem attain [Testable I] {m : I ⟶ᵢ Menu} {x : I → G.R}
    (o : ∀ i, Offers S (m i) (x i)) :
    ∃ p : I ⟶ᵢ Read, ∀ i, p i ∈ m i ∧ master.eval (p i) =ₐ[G.v] (x i).val := by
  obtain ⟨p,hp⟩ := select m (fun i => (o i).viable)
  exact ⟨icomp p m,fun i => by rw [icomp_apply]; exact ⟨(hp i).mem, (hp i).attains (o i)⟩⟩

end Oracle
end OAI.NumberTheory.RankCircuits.NSA
