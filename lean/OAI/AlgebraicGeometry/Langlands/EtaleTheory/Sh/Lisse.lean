module

public import Mathlib.Order.Filter.Finite
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Topology

/-!
# Finite locally constant sheaves

We use a criterion by finite stalk cardinalities. Besides their local
constancy it is essential that sections are apart on an open (as always
they agree on an open). In this file we also give the more geometric
criterion by charts carrying finite frames.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh

set_option autoImplicit false

open CategoryTheory Site Filter Topology Function

variable {S : Site} {X U V : Spc} {I : Type*}

variable (F : Sh S X)

/-- Cardinality of the stalk as a natural number. -/
def mass (p : S.Pt X) : ℕ := Nat.card (F.pt p)

/-- Inequality of sections is open. -/
def Apart : Prop :=
  ∀ ⦃U⦄ ⦃u : U ⟶ X⦄ ⦃s⦄, F.Mem u s →
    ∀ p, s p ≠ 0 → ∀ᶠ q in 𝓝 p, s q ≠ 0

/-- Finite locally constant. -/
structure FinLisse : Prop where
  finite (p : S.Pt X) : Finite (F.pt p)
  card (p : S.Pt X) : ∀ᶠ q in 𝓝 p, F.mass q = F.mass p
  apart : F.Apart

variable {F} {u : U ⟶ X}

theorem Apart.ne (a : F.Apart) {s t} (hs : F.Mem u s) (ht : F.Mem u t)
    {p} (e : s p ≠ t p) : ∀ᶠ q in 𝓝 p, s q ≠ t q := by
  simpa [sub_eq_zero] using a (F.sub_mem hs ht) p (by simpa [sub_eq_zero])

theorem Apart.pull (a : F.Apart) (u : U ⟶ X) : (F.pull u).Apart := by
  intro _ _ _ h
  exact a h

theorem FinLisse.pull (h : F.FinLisse) (u : U ⟶ X) : (F.pull u).FinLisse :=
  ⟨fun _ => h.finite _, fun q => (Pt.continuous u).continuousAt.eventually
    (h.card (q.map u)), h.apart.pull _⟩

variable [Finite I]

theorem Apart.injective (h : F.Apart) {s : I → ∀ q, F.pt (Pt.map q u)}
    (hs : ∀ i, F.Mem u (s i)) {p} (hi : Injective fun i => s i p) :
    ∀ᶠ q in 𝓝 p, Injective fun i => s i q := by
  have all (i j) : ∀ᶠ q in 𝓝 p, s i q = s j q → i = j := by
    by_cases e : i = j
    · exact Eventually.of_forall fun _ _ => e
    · filter_upwards [h.ne (hs i) (hs j) (hi.ne e)] with q hq e'
      exact (hq e').elim
  exact eventually_all.mpr (fun i => eventually_all.mpr (all i))

theorem FinLisse.persist (h : F.FinLisse) {s : I → ∀ q, F.pt (Pt.map q u)}
    (hs : ∀ i, F.Mem u (s i)) {p} (hi : Bijective fun i => s i p) :
    ∀ᶠ q in 𝓝 p, Bijective fun i => s i q := by
  filter_upwards [h.apart.injective hs hi.1, (h.pull u).card p] with q hq hc
  have := h.finite (q.map u)
  exact hq.bijective_of_nat_card_le (hc.trans (Nat.card_eq_of_bijective _ hi).symm).le

theorem Apart.le_mass (h : F.Apart) (hf : ∀ p, Finite (F.pt p)) :
    ∀ p, ∀ᶠ q in 𝓝 p, F.mass p ≤ F.mass q := by
  have aux (I : Type 1) [Finite I] :
      ∀ p (x : I → F.pt p), Bijective x → ∀ᶠ q in 𝓝 p, F.mass p ≤ F.mass q := by
    refine repr_family (fun _ => F) (𝟙 X) _ (fun _f hh _s hs p e => ?_)
    refine Pt.eventually_of_chart hh ?_
    filter_upwards [h.injective hs e.1] with q hq
    exact (Nat.card_eq_of_bijective _ e).symm.le.trans (Nat.card_le_card_of_injective _ hq)
  exact fun p => aux (F.pt p) p _ bijective_id

/-- Existence of finitely many sections giving a global frame on U. -/
def Framed (F : Sh S X) (u : U ⟶ X) : Prop :=
  ∃ I : Type 1, Finite I ∧ ∃ s : I → ∀ q, F.pt (Pt.map q u),
    (∀ i, F.Mem u (s i)) ∧ ∀ q, Bijective (fun i => s i q)

theorem Framed.base (h : F.Framed u) (f : V ⟶ U) : F.Framed (f ≫ u) := by
  obtain ⟨J,hJ,s,hs,e⟩ := h
  exact ⟨J,hJ,fun i q => s i (q.map f),fun i => F.mem_pull (hs i) _, fun q => e _⟩

private theorem frame_of_persist (hfin : ∀ p, Finite (F.pt p))
    (h : ∀ (I : Type 1) [Finite I] {V} (v : V ⟶ X), S.Chart v →
      ∀ s : I → ∀ q, F.pt (Site.Pt.map q v), (∀ i, F.Mem v (s i)) →
        ∀ p, Bijective (fun i => s i p) → ∀ᶠ q in 𝓝 p, Bijective fun i => s i q) :
    ∀ p : S.Pt X, Pt.Near p (fun u => F.Framed u) := by
  have aux (J : Type 1) [Finite J] :
      ∀ p (x : J → F.pt p), Bijective x → Pt.Near p (fun u => F.Framed u) := by
    refine repr_family (fun _ => F) (𝟙 X) _ (fun f hf s hs p e => ?_)
    obtain ⟨V,g,hg,hsg,q,rfl⟩ := Pt.eventually_iff.mp (h J _ hf _ hs _ e)
    exact ⟨_,_,S.comp hg hf,⟨J,inferInstance,_,fun i => F.mem_pull (hs i) g,hsg⟩,q,rfl⟩
  exact fun p => aux (F.pt p) p _ bijective_id

theorem FinLisse.frame (h : F.FinLisse) :
    ∀ p : S.Pt X, Pt.Near p (fun u => F.Framed u) :=
  frame_of_persist h.finite fun _ _ _ _ _ _ hs _ => h.persist hs

theorem Framed.lisse (h : F.Framed u) : (F.pull u).FinLisse := by
  obtain ⟨J,hJ,s,hs,e⟩ := h
  refine ⟨fun q => Finite.of_surjective _ (e q).2, fun p =>
    Eventually.of_forall (fun q =>
      (Nat.card_eq_of_bijective _ (e q)).symm.trans (Nat.card_eq_of_bijective _ (e p))), ?_⟩
  intro V f t ht p hp
  obtain ⟨i,hi⟩ := (e (p.map f)).2 (t p)
  obtain ⟨j,hj⟩ := (e (p.map f)).2 0
  have ne : i ≠ j := by rintro rfl; exact hp (hi.symm.trans hj)
  filter_upwards [eventually_eq (F.mem_pull (hs i) f) ht hi,
    eventually_zero (F.mem_pull (hs j) f) hj] with q a b
  exact fun c => ne ((e _).1 (a.trans (c.trans b.symm)))

open NumberTheory.Langlands.AG.Space

private theorem base_lisse {u : U ⟶ X} (h : (F.pull u).FinLisse) (v : V ⟶ X) :
    (F.pull (pb.fst v u ≫ v)).FinLisse := by
  rw [pb.condition]
  exact h.pull (pb.snd v u)

theorem FinLisse.local_chart
    (h : ∀ p : S.Pt X, Pt.Near p fun u => (F.pull u).FinLisse) : F.FinLisse := by
  constructor
  · intro p
    obtain ⟨_,_,_,hu,q,rfl⟩ := h p
    exact hu.finite q
  · intro p
    obtain ⟨_,_,hc,hu,q,rfl⟩ := h p
    exact Pt.eventually_of_chart hc (hu.card q)
  · intro V v s hs p hp
    obtain ⟨U,u,hc,hu,q,e⟩ := h (p.map v)
    obtain ⟨r,rfl,_⟩ := Pt.through e.symm
    refine Pt.eventually_of_chart (S.fst v hc) ?_
    exact (base_lisse hu v).apart (u := 𝟙 _) (F.mem_pull hs (pb.fst v u)) r hp

theorem finLisse_iff : F.FinLisse ↔ ∀ p : S.Pt X, Pt.Near p (fun u => F.Framed u) := by
  refine ⟨FinLisse.frame, fun h => FinLisse.local_chart fun p => ?_⟩
  obtain ⟨_,_,hc,hu,e⟩ := h p
  exact ⟨_,_,hc,hu.lisse,e⟩

/-- Descent along a morphism inducing quotient maps on probe points after every chart. -/
theorem FinLisse.descend {u : U ⟶ X}
    (he : ∀ {V} (v : V ⟶ X), S.Chart v →
      IsQuotientMap (fun r : S.Pt (pb v u) => r.map (pb.fst v u)))
    (h : (F.pull u).FinLisse) : F.FinLisse := by
  refine finLisse_iff.mpr (frame_of_persist ?_ ?_)
  · intro p
    obtain ⟨r,rfl⟩ := (he _ (S.id _)).surjective p
    exact (base_lisse h (𝟙 _)).finite r
  · intro J _ V v hv s hs
    suffices IsOpen {q | Bijective fun i => s i q} from fun _ hp => this.mem_nhds hp
    refine (he v hv).isOpen_preimage.mp (isOpen_iff_mem_nhds.mpr (fun r hr => ?_))
    exact (base_lisse h v).persist (u := 𝟙 _) (fun i => F.mem_pull (hs i) (pb.fst v u))
      (p := r) hr

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh
