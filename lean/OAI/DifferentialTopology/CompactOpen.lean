module

public import OAI.DifferentialTopology.Embeddings

/-! Neighborhoods of a map for the compact-open topology on a subset. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
 {S : Type*} {m : Filter S}
 {K L : Set X} {p : S → X → Prop}

/-- Uniform validity on a compact set for parameters in an arbitrary filter. -/
lemma _root_.OAI.DifferentialTopology.eventually_forall_of_prod_nhdsWithin
    (k : IsCompact K)
    (a:∀x∈K, ∀ᶠ z in m ×ˢ (𝓝[K] x), p z.1 z.2) :
    ∀ᶠ t in m, ∀x∈K, p t x:=by
 choose P i Q h v using fun x u => eventually_prod_iff.mp (a x u)
 obtain ⟨A, d⟩ := k.elim_nhdsWithin_subcover' (fun x u => {y|Q x u y}) h
 filter_upwards[(eventually_all_finset A (p := fun b => P b.val b.prop)).2 (fun b _ => i b.val b.prop)]
      with t e
 intro x w
 obtain ⟨b, r, m⟩ := mem_iUnion₂.mp (d w)
 exact v b.val b.prop (e b r) m

variable {q : Y → X → Prop} {y : Y}

/-- Slice consequence of compactness. -/
lemma _root_.OAI.DifferentialTopology.eventually_uniform_on_nhdsSet
    (k:IsCompact K)(a:∀ x∈K, ∀ᶠ z in 𝓝 (y,x), q z.1 z.2) :
    ∀ᶠ v in 𝓝 y, ∀ᶠ z in 𝓝ˢ K,q v z:=by
 have d : ∀ᶠ z in 𝓝 y ×ˢ 𝓝ˢ K,q z.1 z.2:=by
    rw[←nhdsSet_singleton, ←isCompact_singleton.nhdsSet_prod_eq k]
    apply eventually_nhdsSet_iff_forall.mpr
    rintro ⟨v, x⟩ e
    obtain ⟨rfl, i⟩ := e
    exact a x i
 exact d.curry

lemma _root_.OAI.DifferentialTopology.eventually_uniform_on_compact
    (k:IsCompact K)(a:∀ x∈K, ∀ᶠ z in 𝓝 (y,x), q z.1 z.2) :
    ∀ᶠ v in 𝓝 y, ∀x∈K, q v x:=
 (eventually_uniform_on_nhdsSet k a).mono fun _ h => h.self_of_nhdsSet

lemma _root_.OAI.DifferentialTopology.exists_compact_nhdsSet_forall [LocallyCompactSpace X] [RegularSpace X]
    {p:X→Prop} (k:IsCompact K)(a:∀x∈K,∀ᶠ y in 𝓝 x, p y) :
    ∃L, IsCompact L ∧ L∈𝓝ˢ K ∧ ∀x∈L, p x:=by
 obtain ⟨L, ⟨h, w, _⟩, u⟩ := k.nhdsSet_basis_isCompact_isClosed.mem_iff.mp (eventually_nhdsSet_iff_forall.mpr a)
 exact ⟨L, w, h, u⟩

omit [TopologicalSpace Y] in
/-- Compatibility of two continuous maps near a common compact subset. -/
lemma glue_germs [T2Space X] {f g : X → Y} (k : IsCompact K) (l : IsCompact L)
    (e:∀x∈K∩L,f=ᶠ[𝓝 x]g) :
    ∃h:X→Y,h=ᶠ[𝓝ˢ K]f ∧ h=ᶠ[𝓝ˢ L]g:=by
 classical
 have d:f=ᶠ[𝓝ˢ K ⊓ 𝓝ˢ L] g := k.nhdsSet_inter_eq l ▸ eventually_nhdsSet_iff_forall.mpr e
 obtain ⟨A, u, B, v, r⟩ := mem_inf_iff.mp d
 refine ⟨fun x => if x ∈ A then f x else g x, ?_, ?_⟩
 · filter_upwards[u] with _ p; exact ite_eq_left p
 filter_upwards[v] with x h
 by_cases c : x ∈ A
 · exact (ite_eq_left c).trans (show x ∈ {x|f x = g x} from r.symm ▸ show x ∈ A ∩ B from ⟨c, h⟩)
 exact ite_eq_right c

def compactOpenSubbasis (K : Set X) (Y : Type*) [TopologicalSpace Y] : Set (Set (X → Y)) :=
 {A| ∃ C ⊆ K, ∃ V, IsCompact C ∧ IsOpen V ∧ A = {f : X → Y|MapsTo f C V}}

def compactOpenNhds (K : Set X) (f : X → Y) : Filter (X → Y) :=
 @nhds _ (generateFrom (compactOpenSubbasis K Y)) f

variable {f : X → Y}

instance compactOpenNhds_neBot (K : Set X) (f : X → Y) : NeBot (compactOpenNhds K f) :=
 @nhds_neBot _ (generateFrom (compactOpenSubbasis K Y)) f

lemma eventually_eventually_compactOpen {P:(X→Y)→Prop}(a:∀ᶠ h in compactOpenNhds K f, P h) :
    ∀ᶠ g in compactOpenNhds K f, ∀ᶠ h in compactOpenNhds K g, P h:= by
 let _ := generateFrom (compactOpenSubbasis K Y)
 unfold compactOpenNhds at *; exact eventually_eventually_nhds.mpr a

lemma of_eventually_compactOpen {P:(X→Y)→Prop} (a:∀ᶠh in compactOpenNhds K f,P h) : P f:= by
 let _ := generateFrom (compactOpenSubbasis K Y)
 unfold compactOpenNhds at *; exact a.self_of_nhds

lemma compactOpenNhds_open {C : Set X} {V : Set Y}
    (k : IsCompact C) (q : C ⊆ K) (o : IsOpen V) (m : MapsTo f C V) :
    ∀ᶠ g in compactOpenNhds K f, MapsTo g C V:=
 let _ := generateFrom (compactOpenSubbasis K Y)
 (isOpen_generateFrom_of_mem (g := compactOpenSubbasis K Y) (s := {f|MapsTo f C V}) ⟨C, q, V, k, o, rfl⟩).mem_nhds m

lemma reach_compactOpenNhds {g : S → X → Y}
    (a :∀ x ∈ K, Tendsto (fun z : S×X => g z.1 z.2) (m ×ˢ 𝓝[K] x) (𝓝 (f x))) :
    Tendsto g m (compactOpenNhds K f) := by
 unfold compactOpenNhds; rw[nhds_generateFrom]
 simp_rw[tendsto_iInf]
 rintro _ ⟨d, C, c, V, w, o, rfl⟩
 apply tendsto_principal.2
 have h := eventually_forall_of_prod_nhdsWithin w (m := m) (p := fun z y => g z y ∈ V) (fun x b =>
     ((a x (c b)).mono_left (Filter.prod_mono le_rfl (nhdsWithin_mono x c))).eventually
        (o.eventually_mem (d b)))
 exact h.mono fun _ n _ y => n _ y

lemma tendsto_evaluation [RegularSpace X]
    {x : X} (k : IsCompact K)
    (a : ContinuousWithinAt f K x) :
    Tendsto (fun z => z.1 z.2) (compactOpenNhds K f ×ˢ 𝓝[K] x) (𝓝 (f x)) := by
 intro u h
 obtain ⟨V, q, o, d⟩ := _root_.mem_nhds_iff.mp h
 obtain ⟨W, e, g⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (a (o.mem_nhds d))
 obtain ⟨B, b, r, c⟩ := exists_mem_nhds_isClosed_subset e
 have m := compactOpenNhds_open (f := f) (K := K) (k.inter_right r) inter_subset_left o
            (fun _ h => g ⟨c h.2, h.1⟩)
 refine mem_prod_iff.mpr ⟨_, m, K ∩ B, inter_mem_nhdsWithin _ b, fun z p =>?_⟩
 exact q (p.1 p.2)

lemma compactOpenNhds_frequent {A B : (X → Y) → Prop}
    (a:∃ᶠg in compactOpenNhds K f,A g)
    (b:∀g, A g→∃ᶠh in compactOpenNhds K g,B h):
    ∃ᶠh in compactOpenNhds K f,B h:=by
 intro e
 obtain ⟨g, t, y⟩ := (a.and_eventually (eventually_eventually_compactOpen e)).exists
 exact b g t y

lemma at_frequent {A : (X → Y) → Prop}
    (a:A f) : ∃ᶠg in compactOpenNhds K f,A g :=fun d=>of_eventually_compactOpen d a

lemma compactOpenNhds_pair [RegularSpace X] {x : X}
    (k : IsCompact K) (a : ContinuousWithinAt f K x) {u : X×Y → Prop}
    (e:∀ᶠz in 𝓝 (x,f x),u z):
    ∀ᶠz in compactOpenNhds K f ×ˢ 𝓝[K] x,u (z.2,z.1 z.2):=
 ((tendsto_snd.mono_right nhdsWithin_le_nhds).prodMk_nhds (tendsto_evaluation k a)).eventually e

lemma compactOpenNhds_uniform [RegularSpace X]
    (k : IsCompact K) (a : ContinuousOn f K) {u : X×Y → Prop}
    (e:∀x∈K, ∀ᶠz in 𝓝 (x,f x),u z):
    ∀ᶠg in compactOpenNhds K f,∀x∈K,u (x,g x):=
 eventually_forall_of_prod_nhdsWithin k (fun x t => compactOpenNhds_pair k (a x t) (e x t))

end DifferentialTopology

end

end

end OAI

namespace IsCompact

export OAI.DifferentialTopology (eventually_forall_of_prod_nhdsWithin eventually_uniform_on_nhdsSet eventually_uniform_on_compact exists_compact_nhdsSet_forall)

end IsCompact
