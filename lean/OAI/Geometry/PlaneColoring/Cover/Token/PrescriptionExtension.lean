module

public import OAI.Geometry.PlaneColoring.Cover.Joint.Synchronization
import Mathlib.Topology.Separation.Profinite

/-!
# Extension of prescriptions

A prescription on token pairs is always to use the `nu` bit, on some domain.
When both classes are closed we call it valid. A finite union of valid prescriptions
is valid; and any valid prescription extends to a symmetric locally constant bit.
-/

@[expose] public section

noncomputable section

open Filter Function Set _root_.Topology TopologicalSpace

open OAI.Topology
namespace OAI.Geometry.PlaneColoring.Cover

namespace Token

variable {H : Cover} {A B : Set (H.Token × H.Token)}

def bitClass (H : Cover) (β : Bool) := {p : H.Token × H.Token | p.1.nu p.2 = β}

def Valid (A : Set (H.Token × H.Token)) :=
  ∀ β, IsClosed (A ∩ bitClass H β)

theorem Valid.union (h : Valid A) (h' : Valid B) : Valid (A ∪ B) := by
  intro β
  rw [union_inter_distrib_right]
  exact (h β).union (h' β)

theorem Valid.iUnion {ι : Sort*} [Finite ι] {f : ι → Set (H.Token × H.Token)}
    (h : ∀ i, Valid (f i)) : Valid (⋃ i, f i) := by
  intro β
  rw [iUnion_inter]
  exact isClosed_iUnion_of_finite fun _ => h _ β

theorem Valid.swap (h : Valid A) : Valid (Prod.swap ⁻¹' A) := by
  intro β
  have e : Prod.swap ⁻¹' (A ∩ bitClass H β) = Prod.swap ⁻¹' A ∩ bitClass H β := by
    ext p
    change p.swap ∈ A ∧ p.2.nu p.1 = β ↔ p.swap ∈ A ∧ p.1.nu p.2 = β
    rw [nu_symm]
  rw [← e]
  exact (h β).preimage continuous_swap

private theorem select {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] [SecondCountableTopology X] [Nonempty X]
    {Y : Type*} (P : X → Y → Prop) (h : ∀ x, ∃ y, ∀ᶠ z in 𝓝 x, P z y) :
    ∃ f, IsLocallyConstant f ∧ ∀ x, P x (f x) := by
  classical
  choose y hy using h
  have : ∀ x, ∃ U, IsClopen U ∧ x ∈ U ∧ U ⊆ {z | P z (y x)} := fun x =>
    loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.mp (hy x)
  choose U c m s using this
  obtain ⟨T,t,cov⟩ := TopologicalSpace.countable_cover_nhds fun x => (c x).isOpen.mem_nhds (m x)
  have hT (x : X) : ∃ z ∈ T, x ∈ U z := by
    obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp (cov.symm ▸ mem_univ x)
    exact ⟨z,hz,h⟩
  obtain ⟨e,rfl⟩ := t.exists_eq_range ((hT Classical.ofNonempty).imp fun _ => And.left)
  have g (x) : ∃ n, x ∈ U (e n) := by obtain ⟨_,⟨n,rfl⟩,h⟩ := hT x; exact ⟨_,h⟩
  let idx (x) := Nat.find (g x)
  have lc : IsLocallyConstant idx := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    obtain ⟨m,n⟩ := (Nat.find_eq_iff (g x) (m := idx x)).mp rfl
    have hn : ∀ᶠ z in 𝓝 x, ∀ i ∈ Iio (idx x), z ∉ U (e i) :=
      (finite_Iio _).eventually_all.mpr fun i hi => (c _).compl.isOpen.mem_nhds (n i hi)
    filter_upwards [hn,(c _).isOpen.mem_nhds m] with z hn hm
    exact (Nat.find_eq_iff (g z)).mpr ⟨hm,hn⟩
  exact ⟨_,lc.comp (y ∘ e),fun x => s _ (Nat.find_spec (g x))⟩

theorem Valid.extend (h : Valid A) :
    ∃ g : H.Token → H.Token → Bool,
      IsLocallyConstant (uncurry g) ∧ (∀ s t, g s t = g t s) ∧
      (∀ ⦃s t⦄, (s,t) ∈ A → g s t = s.nu t) := by
  let D := A ∪ Prod.swap ⁻¹' A
  have patch (p : H.Token × H.Token) :
      ∃ β, ∀ᶠ q in 𝓝 p, q ∈ D → β = q.1.nu q.2 := by
    refine ⟨p.1.nu p.2,?_⟩
    have hp : p ∉ D ∩ bitClass H (!(p.1.nu p.2)) :=
      fun hp => (by simp : p.1.nu p.2 ≠ (!(p.1.nu p.2))) hp.2
    filter_upwards [(h.union h.swap _).isOpen_compl.eventually_mem hp] with q hq m
    have ne : q.1.nu q.2 ≠ (!(p.1.nu p.2)) := fun e => hq ⟨m,e⟩
    simpa using Ne.symm ne
  obtain ⟨f,lc,hf⟩ := select _ patch
  refine ⟨fun s t => f (s,t) && f (t,s),
    (lc.prodMk (lc.comp_continuous continuous_swap)).comp (fun p => p.1 && p.2),
    fun _ _ => Bool.and_comm .., ?_⟩
  intro s t m
  simp only [hf _ (.inl m), hf (t,s) (.inr m), nu_symm t s, Bool.and_self]

/-- Prescribe comparisons between occurrences of color a whose pair of locations
lies in X. -/
def capture (H : Cover) (a : Color) (X : Set (ℂ × ℂ)) :=
  {p : H.Token × H.Token | ∃ z ∈ X, p.1.At z.1 a ∧ p.2.At z.2 a}

/-- Valid if locally the prescription is a fixed bit. -/
theorem valid_capture {a : Color} {X : Set (ℂ × ℂ)} (hc : IsClosed X)
    (h : ∀ z ∈ X, ∃ β, ∀ᶠ w in 𝓝 z, w ∈ X →
      ∀ s u : H.Token, s.At w.1 a → u.At w.2 a → s.nu u = β) :
    Valid (capture H a X) := by
  intro β
  have ca : IsClosed {v : H.Token × ℂ | v.1.At v.2 a} := by
    convert isClosed_locus.inter
      (isClosed_eq (lc_color.continuous.comp continuous_fst) (continuous_const (y := a))) using 1
    ext
    exact ⟨fun h => ⟨h.loc,h.col⟩, fun h => ⟨h.1,h.2⟩⟩
  let R (p : H.Token × H.Token) (z : ℂ × ℂ) :=
    z ∈ X ∧ p.1.At z.1 a ∧ p.2.At z.2 a ∧ p.1.nu p.2 = β
  have b : HasCompactBounds R := by
    intro p
    obtain ⟨K,hK,m⟩ := bounds p.1
    obtain ⟨L,hL,n⟩ := bounds p.2
    refine ⟨_,hK.prod hL,?_⟩
    filter_upwards [continuous_fst.continuousAt.eventually m,
      continuous_snd.continuousAt.eventually n] with q m n z hz
    exact ⟨m _ hz.2.1.loc,n _ hz.2.2.1.loc⟩
  have eq : capture H a X ∩ bitClass H β = {p | ∃ z, R p z} := by
    ext
    constructor
    · rintro ⟨⟨_,m,hs,hu⟩,e⟩; exact ⟨_,m,hs,hu,e⟩
    · rintro ⟨_,m,hs,hu,e⟩; exact ⟨⟨_,m,hs,hu⟩,e⟩
  rw [eq]
  apply b.isClosed_exists
  refine isClosed_iff_frequently.mpr fun p f => ?_
  have m := hc.mem_of_frequently_of_tendsto (f.mono fun _ h => h.1)
    continuous_snd.continuousAt
  have hs := ca.mem_of_frequently_of_tendsto (f.mono fun _ h => h.2.1)
    (continuous_fst.fst.prodMk continuous_snd.fst).continuousAt
  have hu := ca.mem_of_frequently_of_tendsto (f.mono fun _ h => h.2.2.1)
    (continuous_fst.snd.prodMk continuous_snd.snd).continuousAt
  obtain ⟨_,ev⟩ := h _ m
  obtain ⟨q,⟨n,l,r,e⟩,g⟩ := (f.and_eventually (continuous_snd.continuousAt.eventually ev)).exists
  exact ⟨m,hs,hu,(ev.self_of_nhds m _ _ hs hu).trans ((g n _ _ l r).symm.trans e)⟩

theorem valid_cross : Valid {p : H.Token × H.Token | p.1.color ≠ p.2.color} := by
  intro β
  refine isClosed_iff_frequently.mpr fun p f => ?_
  obtain ⟨q,⟨n,e⟩,l,r⟩ := (f.and_eventually
    ((continuous_fst.continuousAt.eventually (lc_color.eventually_eq p.1)).and
      (continuous_snd.continuousAt.eventually (lc_color.eventually_eq p.2)))).exists
  have ne : p.1.color ≠ p.2.color := fun h => n (l.trans (h.trans r.symm))
  have h {s u : H.Token} (n : s.color ≠ u.color) : s.nu u = false :=
    Bool.eq_false_iff.mpr fun e => n (nu_color e)
  exact ⟨ne,(h ne).trans ((h n).symm.trans e)⟩

theorem valid_firm [H.Good] [H.HasParity] :
    Valid {p : H.Token × H.Token | p.1.Firm} := by
  intro β
  refine isClosed_iff_frequently.mpr fun p f => ?_
  obtain ⟨K,hK,m⟩ := exists_compact_mem_nhds p.1
  have ev : ∀ᶠ s in 𝓝 p.1, s.Firm → s = p.1 := by
    filter_upwards [m, ((finite_firm hK).sdiff (t := {p.1})).isClosed.isOpen_compl.mem_nhds
        (fun h => h.2 rfl)]
      with s m h f
    exact not_not.mp fun n => h ⟨⟨m,f⟩,n⟩
  obtain ⟨q,⟨n,e⟩,l,r⟩ := (f.and_eventually
    ((continuous_fst.continuousAt.eventually ev).and
      (continuous_snd.continuousAt.eventually (lc_row.eventually_eq p.2)))).exists
  refine ⟨show p.1.Firm from l n ▸ n, show p.1.nu p.2 = β from ?_⟩
  rw [← l n, nu_symm]
  exact (congrFun r.symm ⟨_,n⟩).trans ((nu_symm ..).trans e)

end Token
end OAI.Geometry.PlaneColoring.Cover
