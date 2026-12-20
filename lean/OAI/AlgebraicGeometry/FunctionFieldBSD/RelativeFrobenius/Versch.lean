module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Points
import OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Path
import OAI.AlgebraicGeometry.FunctionFieldBSD.LieAlgebras.Tan

/-!
# Verschiebung

Multiplication by p kills the kernel of Frobenius since its
derivative is zero: we apply the path lemma. This gives the same
for iterates. Then descend through relative Frobenius.
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory
open _root_.AlgebraicGeometry.Scheme (powMapChar)

namespace OAI.NumberTheory.Transcendence.AGp

variable {R R' : Type} [CommRing R] [CommRing R'] {S : Scheme.{0}}
  (G : AGp S) (p : ℕ) [Fact p.Prime]

private lemma alg_pt_nsmul (m : ℕ) {s : S.pt R} (x : G.pt s) :
    (m • 𝟙 G : G ⟶ G).alg.hom.pt x.val = (m • x).val := by
  rw [alg_val]
  rfl

open DualNumber OAI.AlgebraicGeometry.FunctionFieldBSD.FrobPath

omit [Fact p.Prime] in
private lemma nsmul_dual :
    ConstantDual p G.alg.π (p • 𝟙 G : G ⟶ G).alg.hom := by
  intro A _ _ _ s a b ha hab he
  let x : G.pt (thick s) := G.mkPt a ha
  let y : G.pt (thick s) := G.mkPt b (hab.symm.trans ha)
  let v : G.Tan s := .mk (x - y) (by rw [map_sub]; exact sub_eq_zero.mpr (pt.ext he))
  have hv : p • v = 0 := by rw [← Nat.cast_smul_eq_nsmul A, CharP.cast_eq_zero A p, zero_smul]
  have hh : p • (x - y) = 0 := congrArg Tan.pt hv
  rw [smul_sub] at hh
  exact (alg_pt_nsmul G p x).trans (((congrArg pt.val (sub_eq_zero.mp hh))).trans
    (alg_pt_nsmul G p y).symm)


variable [Smooth G.alg.π] (n : ℕ)

private lemma ker_local [IsLocalRing R] [CharP R p] {s : S.pt R}
    (x y : G.pt s)
    (h : x.val.map (iterateFrobenius R p n) = y.val.map (iterateFrobenius R p n)) :
    p^n • x = p^n • y := by
  induction n generalizing x y with
  | zero =>
    rw [iterateFrobenius_zero, Scheme.pt.map_id, Scheme.pt.map_id] at h
    rw [pt.ext h]
  | succ n ih =>
    let φ := iterateFrobenius R p n
    rw [pow_succ, mul_smul, mul_smul]
    apply ih
    change (p • x).val.map φ = (p • y).val.map φ
    rw [← alg_pt_nsmul, ← alg_pt_nsmul, ← Scheme.pt.pt_map, ← Scheme.pt.pt_map]
    apply on_path G.alg.π _ (G.nsmul_dual p)
    · rw [Scheme.pt.pt_map, Scheme.pt.pt_map, x.property, y.property]
    rw [Scheme.pt.map_map, Scheme.pt.map_map]
    rw [add_comm n 1, iterateFrobenius_add, iterateFrobenius_one] at h
    exact h


private lemma inv_nsmul :
    G.alg.π.FrInvariant p n (p^n • 𝟙 G : G ⟶ G).alg.hom := by
  intro R _ h a b hab he
  apply Scheme.pt.ext_local
  intro A _ _ φ
  have h' : (p : A) = 0 := by rw [← map_natCast φ, h, map_zero]
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr h'
  let s := G.alg.π.pt (a.map φ)
  let x : G.pt s := G.mkPt (a.map φ) rfl
  let y : G.pt s := G.mkPt (b.map φ) (by
    unfold s; rw [Scheme.pt.pt_map, Scheme.pt.pt_map, hab])
  rw [← Scheme.pt.pt_map, ← Scheme.pt.pt_map]
  change Scheme.Hom.pt _ x.val = Scheme.Hom.pt _ y.val
  rw [alg_pt_nsmul, alg_pt_nsmul, G.ker_local p n x y]
  change (a.map φ).map (powMapChar A p h' n) = (b.map φ).map (powMapChar A p h' n)
  rw [Scheme.pt.map_powMapChar p n h, Scheme.pt.map_powMapChar p n h, he]


variable {s t : S.pt R}

private lemma desc_v (h : (p : R) = 0) (e : s.map (powMapChar R p h n) = t)
    (y : G.pt t) :
    ∃ z : G.pt s, ∀ {A : Type} [CommRing A] (h' : (p : A) = 0)
      {s' t' : S.pt A} (e' : s'.map (powMapChar A p h' n) = t')
      (φ : R →+* A) (hs : s.map φ = s') (ht : t.map φ = t') (x : G.pt s'),
      G.map _ e' x = G.map φ ht y → G.map φ hs z = p^n • x := by
  obtain ⟨z, hz⟩ := G.alg.π.frob_desc p n _ (G.inv_nsmul p n)
    h s y.val (y.property.trans e.symm)
  have he : G.alg.π.pt z = s := by
    obtain ⟨B, _, _, _, h', x, hx⟩ := G.fr_lift p n h e y
    apply Scheme.pt.faithfullyFlat_injective R B
    change (G.alg.π.pt z).map _ = s.map _
    rw [← Scheme.pt.pt_map, hz h' _ x.val x.property (congrArg pt.val hx),
      alg_pt_nsmul, pt.property]
  refine ⟨G.mkPt z he, ?_⟩
  intro A _ h' s' t' e' φ hs ht x hx
  refine pt.ext ?_
  change z.map φ = _
  rw [hz h' φ x.val (x.property.trans hs.symm) (congrArg pt.val hx), alg_pt_nsmul]


private lemma valid : (G.verschFamily p n).Valid := by
  choose V hv using (fun {R : Type} [CommRing R] (h : (p : R) = 0)
    {s t : S.pt R} (e : s.map (powMapChar R p h n) = t) (y : G.pt t) => G.desc_v p n h e y)
  have vf {R : Type} [CommRing R] (h : (p : R) = 0)
      {s t : S.pt R} (e : s.map (powMapChar R p h n) = t) (x : G.pt s) :
      V h e (G.map _ e x) = p^n • x :=
    (G.map_id _).symm.trans (hv h e _ h e _ s.map_id t.map_id x (G.map_id _).symm)
  have nat {R A : Type} [CommRing R] [CommRing A] (h : (p : R) = 0) (h' : (p : A) = 0)
      {s t : S.pt R} {s' t' : S.pt A} (e : s.map (powMapChar R p h n) = t)
      (e' : s'.map (powMapChar A p h' n) = t')
      (φ : R →+* A) (hs : s.map φ = s') (ht : t.map φ = t') (y : G.pt t) :
      V h' e' (G.map φ ht y) = G.map φ hs (V h e y) := by
    obtain ⟨B, _, _, _, k, x, hx⟩ := G.fr_lift p n h' e' (G.map φ ht y)
    apply G.ff_inj A B rfl
    rw [hv h' e' _ k _ _ rfl rfl x hx, map_map]
    rw [map_map] at hx
    exact (hv _ _ _ k _ _ _ _ x hx).symm

  have trans {R : Type} [CommRing R] (h : (p : R) = 0)
      {s t : S.pt R} (e : s.map (powMapChar R p h n) = t) (x : G.pt s) (y : G.pt t) :
      V h e (G.map _ e x + y) = V h e (G.map _ e x) + V h e y := by
    obtain ⟨A, _, _, _, k, u, hu⟩ := G.fr_lift p n h e y
    apply G.ff_inj R A rfl
    have e' := fr_eq_map p n h k e (algebraMap R A)
    rw [map_add]
    simp only [← nat h k e e' _ rfl rfl]
    rw [map_add, ← hu, ← G.fr_map p n h k e e' _ rfl rfl, ← map_add, vf, vf, vf, smul_add]
  have add {R : Type} [CommRing R] (h : (p : R) = 0)
      {s t : S.pt R} (e : s.map (powMapChar R p h n) = t) (x y : G.pt t) :
      V h e (x + y) = V h e x + V h e y := by
    obtain ⟨A, _, _, _, k, u, hu⟩ := G.fr_lift p n h e x
    apply G.ff_inj R A rfl
    have e' := fr_eq_map p n h k e (algebraMap R A)
    rw [map_add]
    simp only [← nat h k e e' _ rfl rfl]
    rw [map_add, ← hu, trans]
  apply Classical.epsilon_spec
  exact ⟨⟨fun {_} _ h {_ _} e => .mk' (V h e) (add h e), @nat⟩, @vf⟩


lemma versch_fr (h : (p : R) = 0) (e : s.map (powMapChar R p h n) = t) (x : G.pt s) :
    G.versch p h n e (G.map _ e x) = p^n • x :=
  G.valid p n h e x

lemma fr_versch (h : (p : R) = 0) (e : s.map (powMapChar R p h n) = t) (x : G.pt t) :
    G.map _ e (G.versch p h n e x) = p^n • x := by
  rw [← G.versch_natural p n h h e rfl _ e rfl, versch_fr]

namespace Cart

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {h : (p : Γ(S, ⊤)) = 0}
  {G H : AGp S} [Smooth G.alg.π]
  (c : Cart (S.iterateFrobenius p h n) H G)

lemma fr_comp_versch : c.fr ≫ c.versch = p^n • 𝟙 G := by
  apply Hom.ext
  intro R _ s x
  change c.versch.pt _ (c.fr.pt _ x) = p^n • x
  rw [c.versch_pt rfl, c.fr_pt, versch_fr]

lemma versch_comp_fr : c.versch ≫ c.fr = p^n • 𝟙 H := by
  apply Hom.ext
  intro R _ s x
  change c.fr.pt _ (c.versch.pt _ x) = p^n • x
  apply (c.pt rfl).injective
  rw [c.fr_pt, c.versch_pt rfl, fr_versch, map_nsmul]

end Cart

end OAI.NumberTheory.Transcendence.AGp
