module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.Hasse
public import OAI.NumberTheory.Langlands.FRep.FRepSimple
public import OAI.NumberTheory.Langlands.SubrepLattice

/-! # Hasse: matching smooth representations -/

@[expose] public section
noncomputable section
open Function
namespace OAI.NumberTheory.Langlands.BlochKato.Poly

namespace Hasse

open Langlands

open Filter Topology _root_.Representation Langlands.Representation
variable {G k : Type} [Group G] [Field k]

section
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]


lemma finite_factor {χ : FRep k G} (h : χ.OpenKer) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (π : G →* H) (W : FRep k H),
      Surjective π ∧ χ = W.comp π := by
  refine ⟨_, inferInstance, Subgroup.quotient_finite_of_isOpen χ.ρ.ker h,
    QuotientGroup.mk' _, .of (QuotientGroup.lift _ χ.ρ le_rfl),
    QuotientGroup.mk'_surjective _, ?_⟩
  rfl

lemma semisimple [CharZero k] {χ : FRep k G} (h : χ.OpenKer) : χ.Semisimple := by
  obtain ⟨H, _, _, π, W, hp, rfl⟩ := finite_factor h
  exact W.semisimple_of_finite.comp_of_surjective hp

lemma cyclic {X : Model k G} (h : X.ρ.Smooth) (x : X) :
    ∃ (χ : FRep k G), χ.OpenKer ∧ ∃ f : χ.ρ.IntertwiningMap X.ρ, x ∈ Set.range f := by
  let O := Set.range fun g => X.ρ g x
  have ho : O.Finite := by
    let : TopologicalSpace X := ⊥
    have : DiscreteTopology X := ⟨rfl⟩
    apply IsCompact.finite_of_discrete
    apply isCompact_range
    refine (continuous_iff_continuousAt.mpr fun g => ?_)
    have he : Tendsto (g⁻¹ * ·) (𝓝 g) (𝓝 1) := by
      simpa using (show Continuous (g⁻¹ * ·) by fun_prop).tendsto g
    have hc : (fun a => X.ρ a x) =ᶠ[𝓝 g] fun _ => X.ρ g x :=
      (he.eventually (h x)).mono fun a ha => by
        simpa [← Module.End.mul_apply, ← map_mul] using congrArg (X.ρ g) ha
    exact continuousAt_const.congr hc.symm
  let V := Submodule.span k O
  have : FiniteDimensional k V := .span_of_finite _ ho
  let χ := FRep.of (X.ρ.subrepresentation V <| fun g =>
    show V ≤ V.comap (X.ρ g) from Submodule.span_le.mpr (by
      rintro _ ⟨a, rfl⟩
      exact Submodule.subset_span (s := O) ⟨g * a, by simp⟩))
  refine ⟨χ, FRep.openKer_iff_eventually.mpr ?_, ⟨V.subtype, fun _ => rfl⟩,
    ⟨x, Submodule.subset_span (s := O) ⟨1, by simp⟩⟩, rfl⟩
  let b := Module.finBasis k V
  exact (eventually_all.mpr (fun i => h (b i))).mono fun g hg =>
    b.ext (fun i => Subtype.ext (hg i))

lemma covers [CharZero k] {X : Model k G} (h : X.ρ.Smooth) (S : Submodule k X)
    (hS : ∀ χ : FRep k G, χ.OpenKer → χ.Simple →
      ∀ f : χ.ρ.IntertwiningMap X.ρ, ∀ t, f t ∈ S) (x : X) : x ∈ S := by
  let P (χ : FRep k G) := χ.OpenKer → ∀ f : χ.ρ.IntertwiningMap X.ρ, ∀ t, f t ∈ S
  obtain ⟨χ, hc, f, t, rfl⟩ := cyclic h x
  refine (semisimple hc).induction (P := P) ?_ ?_ ?_ hc f t
  · rintro A B ⟨e⟩ ih hB g u
    obtain ⟨a, rfl⟩ := e.surjective u
    exact ih ((FRep.Iso.openKer ⟨e⟩).mpr hB) (g.comp e.toIntertwiningMap) a
  · intro _ g u
    rw [Subsingleton.elim u 0, map_zero]
    exact S.zero_mem
  · rintro A B hA _ ih ho g ⟨u,v⟩
    have hu := hS A (ho.of_injective (A.inl B) (fun _ _ => congrArg Prod.fst)) hA
      (g.comp (A.inl B)) u
    have hv := ih (ho.of_injective (A.inr B) (fun _ _ => congrArg Prod.snd))
      (g.comp (A.inr B)) v
    have e : (⟨u,v⟩ : A.prod B) = A.inl B u + A.inr B v :=
      Prod.ext (add_zero _).symm (zero_add _).symm
    rw [e, map_add]
    exact S.add_mem hu hv

end

def FinHom (X : Model k G) (χ : FRep k G) : Prop :=
  FiniteDimensional k (χ.ρ.IntertwiningMap X.ρ)

variable {M X Y : Model k G} {χ : FRep k G}

def Saturates (χ : FRep k G) (p : M.ρ.IntertwiningMap X.ρ) : Prop :=
  ∀ f : χ.ρ.IntertwiningMap X.ρ, ∀ t, f t ∈ Set.range p

lemma sat_iff (hf : FinHom X χ) {p : M.ρ.IntertwiningMap X.ρ} (hi : Injective p) :
    Saturates χ p ↔ M.mult χ = X.mult χ := by
  let L := IntertwiningMap.llcomp χ.ρ _ _ p
  unfold FinHom at hf
  have hl : Injective L := fun a b h =>
    DFunLike.ext _ _ fun t => hi (DFunLike.congr_fun h t)
  have := FiniteDimensional.of_injective _ hl
  refine ⟨fun h => (homIntoEquiv p hi h).finrank_eq, fun h => ?_⟩
  have hs : Surjective L := (L.injective_iff_surjective_of_finrank_eq_finrank h).mp hl
  intro f t
  obtain ⟨g,rfl⟩ := hs f
  exact ⟨g t, rfl⟩

lemma grows (hc : χ.Simple) {p : M.ρ.IntertwiningMap X.ρ} (h : ¬ Saturates χ p) :
    ∃ f : χ.ρ.IntertwiningMap X.ρ, ∀ t, f t ∈ Set.range p → t = 0 := by
  unfold Saturates at h
  push Not at h
  obtain ⟨f,u,h⟩ := h
  refine ⟨f, fun t ht => ?_⟩
  change t ∈ (p.range _ _).comap f at ht
  change u ∉ (p.range _ _).comap f at h
  rcases hc.eq_bot_or_top ((p.range _ _).comap f) with hb|htop
  · rw [hb] at ht
    exact ht
  · rw [htop] at h
    exact (h trivial).elim

variable (X Y) in
def Graph (S : Submodule k (X × Y)) : Prop :=
  ∀ z ∈ S, (∀ g, X.ρ.prod Y.ρ g z ∈ S) ∧ (z.1 = 0 ∨ z.2 = 0 → z = 0)

lemma maximal_graph (X Y : Model k G) : ∃ S, Maximal (Graph X Y) S := by
  have bot : Graph X Y ⊥ := by simp [Graph]
  refine (zorn_le_nonempty₀ {S | Graph X Y S} ?_ ⊥ bot).imp (fun _ => And.right)
  intro c hc HD A hA
  refine ⟨sSup c, fun z hz => ?_, fun _ => le_sSup⟩
  obtain ⟨B,hB,hz⟩ := Submodule.mem_sSup_of_directed ⟨A,hA⟩ HD.directedOn |>.mp hz
  obtain ⟨hs,hi⟩ := hc hB z hz
  exact ⟨fun g => (show B ≤ sSup c from le_sSup hB) (hs g), hi⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [CharZero k]

lemma total (h : X.ρ.Smooth) (p : M.ρ.IntertwiningMap X.ρ) (hi : Injective p)
    (hs : ∀ χ : FRep k G, χ.OpenKer → χ.Simple → Saturates χ p) : M.Iso X :=
  ⟨.mk (LinearEquiv.ofBijective p.toLinearMap
    ⟨hi, covers h p.toLinearMap.range hs⟩) p.isIntertwining'⟩

theorem match_iso (hx : X.ρ.Smooth) (hy : Y.ρ.Smooth)
    (h : ∀ χ : FRep k G, χ.OpenKer → χ.Simple →
      FinHom X χ ∧ FinHom Y χ ∧ X.mult χ = Y.mult χ) : X.Iso Y := by
  obtain ⟨S,hs,max⟩ := maximal_graph X Y
  let Z := Model.of ((X.ρ.prod Y.ρ).subrepresentation S (fun g z hz => (hs z hz).1 g))
  let p : Z.ρ.IntertwiningMap X.ρ := ⟨LinearMap.fst k X Y ∘ₗ S.subtype, fun _ => rfl⟩
  let q : Z.ρ.IntertwiningMap Y.ρ := ⟨LinearMap.snd k X Y ∘ₗ S.subtype, fun _ => rfl⟩
  have hi : Injective p := (injective_iff_map_eq_zero p).mpr fun z hz =>
    Subtype.ext ((hs _ z.property).2 (.inl hz))
  have hj : Injective q := (injective_iff_map_eq_zero q).mpr fun z hz =>
    Subtype.ext ((hs _ z.property).2 (.inr hz))
  suffices ∀ χ : FRep k G, χ.OpenKer → χ.Simple → Saturates χ p ∧ Saturates χ q from
    (total hx p hi fun χ a b => (this χ a b).1).symm.trans
      (total hy q hj fun χ a b => (this χ a b).2)
  intro χ ho hc
  obtain ⟨xf, yf, e⟩ := h χ ho hc
  have iff' : Saturates χ p ↔ Saturates χ q := by rw [sat_iff xf hi, sat_iff yf hj, e]
  by_cases hp : Saturates χ p
  · exact ⟨hp, iff'.mp hp⟩
  obtain ⟨f,hf⟩ := grows hc hp
  obtain ⟨g,hg⟩ := grows hc (iff'.not.mp hp)
  let j := f.prod g
  let T := S ⊔ j.toLinearMap.range
  have ht : Graph X Y T := by
    intro z hz'
    obtain ⟨s,hz,_,⟨u,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz'
    change (∀ a, X.ρ.prod Y.ρ a (s + j u) ∈ T) ∧ _
    constructor
    · intro a
      rw [map_add, ← j.isIntertwining]
      exact Submodule.add_mem_sup ((hs s hz).1 a) ⟨_, rfl⟩
    · change ((s + j u).1 = 0 ∨ (s + j u).2 = 0) → s + j u = 0
      intro hh
      have : u = 0 := hh.elim
        (fun e => hf u ⟨⟨-s, S.neg_mem hz⟩, neg_eq_of_add_eq_zero_right e⟩)
        (fun e => hg u ⟨⟨-s, S.neg_mem hz⟩, neg_eq_of_add_eq_zero_right e⟩)
      rw [this, map_zero, add_zero] at hh ⊢
      exact (hs s hz).2 hh
  have := hc.nontrivial
  obtain ⟨u,hu⟩ := exists_ne (0 : χ)
  have hu' : j u ∈ S := max ht le_sup_left (Submodule.mem_sup_right ⟨_,rfl⟩)
  exact (hu (hf u ⟨⟨_,hu'⟩,rfl⟩)).elim

lemma iso_of_map (hx : X.Sound) (hy : Y.Sound) {l : Type} [Field l] {i : k →+* l}
    (e : (X.map i).Iso (Y.map i)) : X.Iso Y :=
  match_iso hx.smooth hy.smooth fun χ ho _ =>
    ⟨ho.intertwining_finite hx.admissible, ho.intertwining_finite hy.admissible,
    by rw [← X.mult_map i, ← Y.mult_map i]; exact e.mult _⟩

end Hasse
end OAI.NumberTheory.Langlands.BlochKato.Poly
