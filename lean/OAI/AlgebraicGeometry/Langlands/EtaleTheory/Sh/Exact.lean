module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Lisse

/-!
# Local finite generation, images and extensions
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh

set_option autoImplicit false

open CategoryTheory Site Filter Topology Function

variable {S : Site} {X U V : Spc} {I : Type*}

/-- Generated as a set by finitely many sections over U. -/
def CoveredBy (F : Sh S X) (u : U ⟶ X) : Prop :=
  ∃ I : Type 1, Finite I ∧ ∃ s : I → ∀ q, F.pt (Pt.map q u),
    (∀ i, F.Mem u (s i)) ∧ ∀ q, Surjective (fun i => s i q)

/-- Locally, finitely many sections exhaust the stalks. -/
def LocBounded (F : Sh S X) : Prop :=
  ∀ p : S.Pt X, p.Near fun u => F.CoveredBy u

variable {F G H : Sh S X}

theorem FinLisse.locBounded (h : F.FinLisse) : F.LocBounded := by
  intro p
  obtain ⟨_,_,hc,⟨_,hi,s,hs,e⟩,hp⟩ := h.frame p
  exact ⟨_,_,hc,⟨_,hi,s,hs,fun q => (e q).2⟩,hp⟩

theorem LocBounded.quotient (h : F.LocBounded) (f : F.Hom G) (hf : f.Surjective) :
    G.LocBounded := by
  intro p
  obtain ⟨_,_,hc,⟨_,hi,s,hs,e⟩,hp⟩ := h p
  refine ⟨_,_,hc,⟨_,hi,_,fun i => f.mem (hs i),fun q => ?_⟩,hp⟩
  exact (hf _).comp (e q)

theorem LocBounded.finite (h : F.LocBounded) (p : S.Pt X) : Finite (F.pt p) := by
  obtain ⟨_,_,_,⟨_,_,_,_,e⟩,q,rfl⟩ := h p
  exact Finite.of_surjective _ (e q)

/-- Refine locally to exactly as many sections as the cardinal at the point. -/
theorem LocBounded.exactly (h : F.LocBounded) (p : S.Pt X) :
    p.Near fun u => ∃ s : F.pt p → ∀ q, F.pt (Pt.map q u),
      (∀ i, F.Mem u (s i)) ∧ ∀ q, Surjective (fun i => s i q) := by
  obtain ⟨U,u,hc,⟨J,_,s,hs,e⟩,p,rfl⟩ := h p
  choose j hj using e p
  have a (i) : ∀ᶠ q in 𝓝 p, s (j (s i p)) q = s i q := eventually_eq (hs _) (hs i) (hj _)
  have b : ∀ᶠ q in 𝓝 p, Surjective fun x => s (j x) q := by
    filter_upwards [eventually_all.mpr a] with q hq x
    obtain ⟨i,rfl⟩ := e q x
    exact ⟨_,hq i⟩
  obtain ⟨V,v,hv,t,r,rfl⟩ := Pt.eventually_iff.mp b
  exact ⟨_,_,S.comp hv hc,⟨_,fun x => F.mem_pull (hs (j x)) v,t⟩,r,rfl⟩

theorem LocBounded.mass_le (h : F.LocBounded) (p : S.Pt X) :
    ∀ᶠ q in 𝓝 p, F.mass q ≤ F.mass p := by
  have := h.finite p
  obtain ⟨_,_,hc,⟨_,_,e⟩,hp⟩ := h.exactly p
  exact Pt.eventually_iff.mpr ⟨_,_,hc,fun q => Nat.card_le_card_of_surjective _ (e q),hp⟩

theorem LocBounded.lisse (h : F.LocBounded)
    (hc : ∀ p, ∀ᶠ q in 𝓝 p, F.mass p ≤ F.mass q) : F.FinLisse := by
  refine finLisse_iff.mpr fun p => ?_
  obtain ⟨U,u,hu,⟨s,hs,e⟩,p,rfl⟩ := h.exactly p
  have a : ∀ᶠ q in 𝓝 p, F.mass (p.map u) ≤ F.mass (q.map u) :=
    (Pt.continuous u).continuousAt.eventually (hc (p.map u))
  obtain ⟨V,v,hv,t,q,rfl⟩ := Pt.eventually_iff.mp a
  have := h.finite ((q.map v).map u)
  exact ⟨_,_,S.comp hv hu,⟨_,this,_,fun i => F.mem_pull (hs i) v,
    fun r => (e _).bijective_of_nat_card_le (t r)⟩,q,rfl⟩

theorem finLisse_iff_bounded : F.FinLisse ↔ F.LocBounded ∧ F.Apart :=
  ⟨fun h => ⟨h.locBounded,h.apart⟩, fun h => h.1.lisse (h.2.le_mass h.1.finite)⟩

theorem Apart.sub (a : G.Apart) (f : F.Hom G) (hf : f.Injective) : F.Apart := by
  intro U u s hs p hp
  filter_upwards [a (f.mem hs) p ((map_ne_zero_iff _ (hf _)).mpr hp)] with q e
  exact (map_ne_zero_iff _ (hf _)).mp e

theorem finLisse_image (h : F.FinLisse) (k : H.FinLisse) (f : F.Hom G) (g : G.Hom H)
    (hf : f.Surjective) (hg : g.Injective) : G.FinLisse :=
  finLisse_iff_bounded.mpr ⟨h.locBounded.quotient f hf, k.apart.sub g hg⟩

theorem FinLisse.of_bijective (h : G.FinLisse) (f : F.Hom G) (e : f.Bijective) :
    F.FinLisse := by
  have m (p) : F.mass p = G.mass p := Nat.card_eq_of_bijective _ (e p)
  have := h.finite
  refine ⟨fun p => Finite.of_injective _ (e p).1, ?_, h.apart.sub f (fun p => (e p).1)⟩
  simpa only [m] using h.card

theorem finLisse_bijective (f : F.Hom G) (e : f.Bijective) : F.FinLisse ↔ G.FinLisse := by
  refine ⟨fun h => (h.locBounded.quotient f (fun p => (e p).2)).lisse (fun p => ?_),
    fun h => h.of_bijective f e⟩
  have m (q) : F.mass q = G.mass q := Nat.card_eq_of_bijective _ (e q)
  simp_rw [← m]
  exact (h.card p).mono fun _ t => t.ge

namespace SES

variable {f : F.Hom G} {g : G.Hom H} (h : SES f g)
include h

theorem apart (a : F.Apart) (c : H.Apart) : G.Apart := by
  intro V v s hs p hp
  by_cases e : g.pt (p.map v) (s p) = 0
  · obtain ⟨x,hx⟩ := (h _).exact _ |>.mp e
    clear e
    revert hx hp
    revert p x
    refine F.repr_pull v _ (fun u hu t ht p hb ha => ?_)
    have tx : t p ≠ 0 := fun e => hb (by rw [← ha,e]; exact map_zero (f.pt _))
    refine Pt.eventually_of_chart hu ?_
    filter_upwards [a ht p tx, eventually_eq (f.mem ht) (G.mem_pull hs u) ha] with q hq eqn
    exact eqn.symm ▸ (map_ne_zero_iff _ (h _).inj).mpr hq
  · filter_upwards [c (g.mem hs) p e] with q hq
    exact fun eqn => hq (by rw [eqn,map_zero])

theorem mass (p : S.Pt X) : G.mass p = F.mass p * H.mass p := by
  choose s hs using (h p).surj
  let b (z : F.pt p × H.pt p) := f.pt p z.1 + s z.2
  have prop z : g.pt p (b z) = z.2 := by
    unfold b
    rw [map_add, ((h p).exact _).mpr ⟨_,rfl⟩, zero_add, hs]
  have bij : Bijective b := by
    constructor
    · intro x y e
      have eq : x.2 = y.2 := by rw [← prop x, ← prop y, e]
      refine Prod.ext ((h p).inj ?_) eq
      unfold b at e
      rwa [eq, add_left_inj] at e
    · intro y
      obtain ⟨x,e⟩ := ((h p).exact (y - s (g.pt p y))).mp (by rw [map_sub,hs,sub_self])
      exact ⟨(x, g.pt p y), eq_sub_iff_add_eq.mp e⟩
  exact (Nat.card_eq_of_bijective _ bij).symm.trans (Nat.card_prod ..)

omit h in
theorem pos (a : F.FinLisse) (p) : 0 < F.mass p := by
  have := a.finite p
  exact Nat.card_pos

theorem lisse (a : F.FinLisse) (c : H.FinLisse) : G.FinLisse := by
  refine ⟨fun p => (Nat.card_pos_iff.mp ?_).2, fun p => ?_, h.apart a.apart c.apart⟩
  · change 0 < G.mass p
    rw [h.mass]
    exact Nat.mul_pos (pos a _) (pos c _)
  · filter_upwards [a.card p,c.card p] with q hq hc
    rw [h.mass,h.mass,hq,hc]

theorem lisse_left (b : G.FinLisse) (c : H.FinLisse) : F.FinLisse := by
  have := b.finite
  refine ⟨fun p => Finite.of_injective _ (h p).inj,
    fun p => ?_, b.apart.sub f (fun p => (h p).inj)⟩
  filter_upwards [b.card p,c.card p] with q hq hc
  rwa [h.mass,h.mass,hc,mul_left_inj' (pos c p).ne'] at hq

theorem lisse_right (a : F.FinLisse) (b : G.FinLisse) : H.FinLisse := by
  refine (b.locBounded.quotient g (fun p => (h p).surj)).lisse fun p => ?_
  filter_upwards [b.card p,a.card p] with q hq ha
  rw [h.mass,h.mass,ha,mul_right_inj' (pos a p).ne'] at hq
  exact hq.ge

end SES

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh
