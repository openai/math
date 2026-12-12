module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure.HeckePairs
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace.Extend
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure.DeckGroup

/-!
# The finite arithmetic criterion

For an appropriately arithmetic venue, there exists a finite test
of Hecke elements. If at some arithmetization the test lifts as
matching forks, we obtain an extension of geometric monodromy
after sufficiently shrinking the base field's Galois group.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure

open PurePeriod Trace OAI.NumberTheory.Transcendence Groups Matrix Set Filter _root_.Topology

variable {s : PureDomain} {D : Type} [Group D] [TopologicalSpace D]
variable (V : PeriodQuotient s) (i : s.H →* D) (K : Subgroup D)

@[expose] public section

/-- An arithmetic extension at a vessel. -/
def Extends (v : GeometricSystem V) : Prop :=
  ∃ r : v.loopMarking.A →* D, Continuous r ∧
    (∀ g, r (v.gap g).val = i (deck V g)) ∧ ∀ a, r a ∈ K

/-- Extension upon shrinking the colors. -/
def Potential (v : GeometricSystem V) : Prop :=
  ∃ C ∈ 𝓝 (1 : Route.Color), ∀ (w : GeometricSystem V) (f : LoopMarking.Map w.loopMarking v.loopMarking),
    (∀ x, f.lift x = x) → (∀ a, w.loopMarking.χ a ∈ C) → Extends V i K w

def Forks (S : Set s.H) (v : GeometricSystem V) : Prop :=
  ∀ t ∈ S, ∃ (U : PeriodQuotient s) (u : GeometricSystem U) (f : Fork u v t), f.Matching

def elliptic (s : PureDomain) : Set s.H := {t | ∃ x ∈ s.cm, t.val • x = x}

structure DyadicCriterion : Prop where
  full : Full (i.comp (deck V))
  test : ∃ S ⊆ elliptic s, S.Finite ∧ ∀ v, Forks V S v → Potential V i K v

end

variable {V i K}

lemma potent (op : IsOpen (K : Set D)) (v : GeometricSystem V)
    (U : Subgroup v.loopMarking.A) (hU : IsOpen (U : Set v.loopMarking.A))
    (m : U →* D) (cm : Continuous m)
    (sub : v.loopMarking.N ≤ U)
    (mem : ∀ a : v.loopMarking.N, m ⟨a.val,sub a.property⟩ ∈ K)
    (eq : ∀ g, m ⟨(v.gap g).val,sub (v.gap g).property⟩ = i (deck V g)) :
    Potential V i K v := by
  let T := Subtype.val '' (m ⁻¹' (K : Set D))
  have openT : IsOpen T := hU.isOpenMap_subtype_val _ (op.preimage cm)
  have hC := (openT.isClosed_compl.isCompact.image (Route.continuous_color
    (x := v.loopMarking.mark v.loopMarking.o) (y := v.loopMarking.mark v.loopMarking.o) v.loopMarking.base)).isClosed
  refine ⟨_, hC.isOpen_compl.mem_nhds ?_, ?_⟩
  · rintro ⟨a,ha,e⟩
    exact ha ⟨_,mem ⟨a,e⟩,rfl⟩
  intro w f lift χ
  have ok (a) : f.hom a ∈ T := by
    by_contra h
    exact χ a ⟨_,h,f.color a⟩
  let g := f.hom.codRestrict U (by intro a; obtain ⟨b,-,hb⟩ := ok a; exact hb ▸ b.property)
  have cg : Continuous g := f.continuous.subtype_mk _
  refine ⟨m.comp g,cm.comp cg,fun a => (congrArg m (Subtype.ext
    (w.gap_map v f a a (by intro; rw [lift,lift])))).trans (eq a), fun a => ?_⟩
  obtain ⟨b,hb,e⟩ := ok a
  obtain rfl : b = g a := Subtype.ext e
  exact hb

variable [T2Space D] [IsTopologicalGroup D]
variable {P : Subgroup (GL s.n ℂ)}

lemma test_ok (r : s.H →* P) (j : D →* P) (je : ∀ t, j (i t) = r t)
    (S : Set s.H) (v : GeometricSystem V) (forks : Forks V S v)
    (m : v.loopMarking.N →* D) (cm : Continuous m)
    (gap : ∀ g, m (v.gap g) = i (deck V g))
    (a : v.loopMarking.A) (ρ : V.Γ →* P)
    (eq : ∀ g, ρ g = j (m (MulAut.conjNormal a (v.gap g)))) :
    Test ((mat P).comp r) (deck V) (mat P) S ρ := by
  intro t ht
  obtain ⟨U,u,f,hf⟩ := forks t ht
  let b := (m.comp (MulAut.conjNormal a).toMonoidHom).comp v.gap
  obtain ⟨d,Δ,index,inter⟩ := f.inter i m cm gap hf a b (fun _ => rfl)
  refine ⟨j (d * i t * d⁻¹), ⟨Δ,index,fun g hg => ?_⟩,?_⟩
  · obtain ⟨c,e,h⟩ := inter g hg
    exact ⟨c,e,by rw [eq,eq,← map_inv,← map_mul,← map_mul]; exact congrArg j h⟩
  · rw [map_mul j,map_mul j,map_inv j,je,map_mul,map_mul,trace_mul_cycle,← map_mul,inv_mul_cancel,
      map_one,one_mul]; rfl

variable [SigmaCompactSpace D] [TotallyDisconnectedSpace D]

/-- Finite-test criterion. -/
public theorem crate (cl : ZClosed (P : Set (GL s.n ℂ))) (center : Subgroup.center P = ⊥)
    (red : Reductive P) (conn : ZConnected (P : Set (GL s.n ℂ)))
    (r : s.G →* P) (cont : Continuous r) (mat_eq : (mat P).comp r = s.r)
    (zd : (P : Set _) ⊆ zClosure ((P.subtype.comp r) '' connectedComponent 1))
    (mono : (P : Set _) ⊆ zClosure ((P.subtype.comp r) '' (V.Γ : Set s.G)))
    (ell : ∃ t, elliptic s ∈ 𝓝 t)
    (j : D →* P) (d : Adelic j) (je : ∀ t, j (i t) = r t)
    (op : IsOpen (K : Set D)) (cmp : IsCompact (K : Set D))
    (int : ∀ g, i (deck V g) ∈ K) :
    DyadicCriterion V i K := by
  let ref_ := r.comp V.Γ.subtype
  have mono' : (P : Set _) ⊆ zClosure (range (P.subtype.comp ref_)) := by
    refine mono.trans (zClosure_mono ?_)
    rintro _ ⟨g,hg,rfl⟩; exact ⟨⟨_,hg⟩,rfl⟩
  refine ⟨?_,?_⟩
  · intro Δ index a ha
    apply d.inj
    rw [map_one]
    refine full_of_dense conn center ref_ mono' Δ index _ fun g hg =>
      show Commute (j a) (r (deck V g)) by
        rw [← je]
        exact (ha g hg).map j
  obtain ⟨t,ht⟩ := ell
  have ti : t⁻¹ ∈ elliptic s := by
    obtain ⟨x,hx,fix⟩ := mem_of_mem_nhds ht
    exact ⟨x,hx,inv_smul_eq_iff.mpr fix.symm⟩
  obtain ⟨S,sub,fin,rigid⟩ := choose_frame r _ (deck V) cl center cont mem_connectedComponent
    isPreconnected_connectedComponent s.dense (mat_eq.symm ▸ s.span) zd
    (Subgroup.inclusion_injective _) (fg V) ⟨t,ht,ti⟩
  refine ⟨S,sub,fin,fun v forks => ?_⟩
  have := isCompact_iff_compactSpace.mp cmp
  obtain ⟨m,cm,gap⟩ := v.gap_extend ((i.comp (deck V)).codRestrict K int)
  let mD := K.subtype.comp m
  have cmD := continuous_subtype_val.comp cm
  have gapD (g) : mD (v.gap g) = i (deck V g) := congrArg Subtype.val (gap g)
  obtain ⟨U,hU,M,cM,hM⟩ := open_extension cl red conn center d mD cmD _ v.gap_dense ref_
    (fun g => by rw [gapD,je];rfl) mono'
    (fun a ρ eq full => rigid ρ full
      (test_ok (r.comp s.H.subtype) j je S v forks mD cmD gapD a ρ eq))
  choose mem hm using hM
  exact potent op v U hU M cM (fun a ha => mem ⟨a,ha⟩)
    (fun n => by rw [hm]; exact (m n).property)
    (fun g => (hm _).trans (gapD g))

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure
