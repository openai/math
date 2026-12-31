module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Steady
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Site
import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Chart

/-!
Refinement for the game site: restriction descends along a stretch
by the order sandwich property.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites


variable {k : Type} [Field k]

section
variable {A : Type} [TopologicalSpace A] {D : Display k}
variable {M : Marks A D} {X Y : D.Test}

lemma regular (f : X ⟶ Y) (s : Stable (baseMap f)) (r : M.Regular Y) :
    M.Regular X := by
  intro b
  obtain ⟨d,m,e⟩ := r b
  exact ⟨_,by rw [← (M.ord b).map f]; exact Ideal.mem_map_of_mem _ m,s _ e⟩

lemma downward (h : M.Law) (f : X ⟶ Y) (s : Stretch (baseMap f))
    (r : M.Regular X) : M.Regular Y := by
  intro b
  obtain ⟨u,t,_⟩ := h.envelope ((M.ord b).on Y).zero_mem
  obtain ⟨d,m,e⟩ := h.sandwich Y t
  obtain ⟨z,a,w⟩ := r u
  let p := coeff (baseMap f)
  have l : (M.ord u).on Y ≤ Ideal.span {d} :=
    fun _ x => Ideal.mem_span_singleton.mpr (e _ x)
  have l' := Ideal.map_mono (f := coeff (baseMap f)) l
  rw [(M.ord u).map f,Ideal.map_span,Set.image_singleton] at l'
  obtain ⟨c,hc⟩ : p d ∣ z := Ideal.mem_span_singleton.mp (l' a)
  refine ⟨d,m,(Commute.isRegular_iff (fun _ => mul_comm _ _)).mpr ?_⟩
  intro x y g
  apply s.injective
  apply w.1
  change z * p x = z * p y
  change d * x = d * y at g
  rw [hc,mul_comm (p d),mul_assoc,mul_assoc,← map_mul,← map_mul,g]

end

variable {s : Size} {G : Ground} {g : Game G k}

structure Enough (s : Size) (g : Game G k) : Prop where
  field : s.fits k
  chart (c) : s.fits (g.Chart c)

theorem steady (e : Enough s g) (h : (g.double ⊥).Law) (res : Bool) :
    Steady s (g.curve res) where
  field := e.field
  refines c := Chart.refines (X := (g.stage c).recordChart) e.field (e.chart c)
  stable f st y := by
    cases res
    · trivial
    intro p σ m
    exact regular ((g.diagram.map σ).map f)
      ((congrArg Stable ((g.diagram.map σ).base_map f)).mpr st) (y p σ m)
  down f st x := by
    cases res
    · trivial
    intro p σ m
    exact downward h ((g.diagram.map σ).map f)
      ((congrArg Stretch ((g.diagram.map σ).base_map f)).mpr st) (x p σ m)
