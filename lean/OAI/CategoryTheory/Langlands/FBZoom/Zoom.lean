module

public import Mathlib.Order.Filter.Basic

public import OAI.NumberTheory.Langlands.BF.BFBound

/-!
# Passing bounded formal maps at a scale

Suppose we are passing from formal bundles over `C i` to formal bundles over
`D`, with a functorial way of passing integral arrows, that respects the
depth transitions up to automorphisms. This yields also a functorial way of
passing bounded arrows at the same scale.

We allow a general set of objects (e.g. bridge data, including the chosen
identification); no biproduct structure or zero needed on this set.
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac
open Filter BF

variable {I : Type*} {C : I → Ac} {D : Ac} [∀ i, Abel (C i)] [∀ i, Tau (C i)]
  [Abel D] [Tau D]
  {O : Type*} {X : O → ∀ i, FB (C i)} {Y : O → FB D}

variable (X Y) in
/-- An integral-arrow limit operation. `s i t` is the corresponding depth to
use at stage i for target depth t. -/
structure FBZoom (l : Filter I) (s : I → ℝ → ℝ) where
  add : ∀ i t u, s i (t + u) = s i t + s i u
  nonneg : ∀ i {t}, 0 ≤ t → 0 ≤ s i t
  lim (a b : O) : (∀ i, Mor (X a i) (X b i)) → Mor (Y a) (Y b)
  congr (a b) {f g} : (∀ᶠ i in l, f i = g i) → lim a b f = lim a b g
  lim_add (a b f g) : lim a b (fun i => f i + g i) = lim a b f + lim a b g
  lim_aid (a) : lim a a (fun _ => aid _) = aid _
  lim_seq (a b c f g) :
    lim a c (fun i => f i ≫ₐ g i) = lim a b f ≫ₐ lim b c g
  lim_tau (a) {t} : 0 ≤ t → ∃ e : IsoA (Y a) (Y a),
    lim a a (fun i => tau (s i t) _) = e.hom ≫ₐ tau t _

namespace FBZoom

variable {l : Filter I} {s : I → ℝ → ℝ} (z : FBZoom X Y l s)
  {a b c : O} {t u : ℝ}

variable (X Y)
abbrev BMs (a b) := ∀ i, Mor (bd _ (X a i)) (bd _ (X b i))
abbrev BM (a b) := Mor (bd _ (Y a)) (bd _ (Y b))
abbrev IMs (a b) := ∀ i, Mor (X a i) (X b i)
variable {X Y}

include z in
theorem zero (i : I) : s i 0 = 0 :=
  add_left_cancel (a := s i 0) (by rw [← z.add, zero_add, add_zero])

theorem lim_zero (a b) : z.lim a b (fun _ => 0) = 0 := by
  have h := z.lim_add a b (fun _ => 0) (fun _ => 0)
  simp only [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

def den (a) (t : ℝ) : BM Y a a :=
  (bd D).map (z.lim a a (fun i => tau (s i t) _))

theorem den_isIso (a) (ht : 0 ≤ t) : (z.den a t).IsIso := by
  obtain ⟨e,h⟩ := z.lim_tau a ht
  rw [den,h,AF.map_seq,bd_tau,← tauIso_hom ht]
  exact (((bd D).iso e).trans (tauIso t _)).hom_isIso

theorem den_add (a) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    z.den a (t+u) = z.den a t ≫ₐ z.den a u := by
  unfold den
  rw [← AF.map_seq, ← z.lim_seq]; congr 2
  funext i
  rw [z.add,tau_add (z.nonneg i ht) (z.nonneg i hu)]

theorem den_nat (p : IMs X a b) (t) :
    z.den a t ≫ₐ (bd D).map (z.lim a b p) =
      (bd D).map (z.lim a b p) ≫ₐ z.den b t := by
  unfold den
  rw [← AF.map_seq, ← AF.map_seq, ← z.lim_seq, ← z.lim_seq]
  simp only [tau_nat _ (p _)]

/-- The limit relation for uniformly bounded arrows. -/
def Maps (a b : O) (f : BMs X a b) (F : BM Y a b) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ ∃ p : IMs X a b,
    (∀ᶠ i in l, tau (s i t) _ ≫ₐ f i = (bd _).map (p i)) ∧
    z.den a t ≫ₐ F = (bd D).map (z.lim a b p)

theorem maps_lim (a b : O) (p : IMs X a b) :
    z.Maps a b (fun i => (bd _).map (p i)) ((bd D).map (z.lim a b p)) :=
  ⟨0, le_rfl, p, .of_forall (by simp [z.zero]),
   by simp [den, z.zero, z.lim_aid]⟩

theorem maps_aid (a) : z.Maps a a (fun _ => aid _) (aid _) := by
  simpa [z.lim_aid] using z.maps_lim a a (fun _ => aid _)

theorem maps_zero (a b) : z.Maps a b (fun _ => 0) 0 := by
  simpa [z.lim_zero] using z.maps_lim a b (fun _ => 0)

variable {f : BMs X a b} {F : BM Y a b}

include z in
theorem clear (ht : 0 ≤ t) (h : ∀ᶠ i in l, Bound (f i) (s i t)) :
    ∃ p : IMs X a b, ∀ᶠ i in l, tau (s i t) _ ≫ₐ f i = (bd _).map (p i) := by
  classical
  refine ⟨fun i => if hi : Bound (f i) (s i t) then hi.lift else 0, h.mono ?_⟩
  intro i hi
  dsimp only
  rw [dite_eq_left hi, hi.bd_lift, tauIso_hom (z.nonneg i ht), tau_nat]

include z in
theorem mono (i : I) (h : t ≤ u) : s i t ≤ s i u := by
  have h' := z.nonneg i (sub_nonneg.mpr h)
  exact (le_add_of_nonneg_right h').trans (by rw [← z.add, add_sub_cancel])

theorem exists_maps (h : ∀ᶠ i in l, Bound (f i) (s i t)) : ∃ F, z.Maps a b f F := by
  have ht : 0 ≤ max 0 t := le_max_left ..
  obtain ⟨p,hp⟩ := z.clear ht (h.mono fun _ hi => hi.mono (z.mono _ (le_max_right ..)))
  obtain ⟨g,hg,_⟩ := z.den_isIso a ht
  exact ⟨g ≫ₐ (bd D).map (z.lim a b p), _, ht,p,hp, by rw [← Mor.seq_assoc,hg,Mor.aid_seq]⟩

namespace Maps

variable {z}

theorem congr {g : BMs X a b} (h : z.Maps a b f F) (h' : ∀ᶠ i in l, f i = g i) :
    z.Maps a b g F := by
  obtain ⟨t,ht,p,hp,hF⟩ := h
  exact ⟨t,ht,p,(hp.and h').mono (fun i hi => by rw [←hi.2]; exact hi.1),hF⟩

theorem bounded (h : z.Maps a b f F) : ∃ t, ∀ᶠ i in l, Bound (f i) (s i t) := by
  obtain ⟨t,ht,p,hp,_⟩ := h
  refine ⟨t, hp.mono (fun i hi => ⟨p i, ?_⟩)⟩
  rw [tauIso_hom (z.nonneg i ht), ←tau_nat, hi]

theorem test (h : z.Maps a b f F)
    (q : IMs X a b) (hq : ∀ᶠ i in l, tau (s i t) _ ≫ₐ f i = (bd _).map (q i)) :
    z.den a t ≫ₐ F = (bd D).map (z.lim a b q) := by
  obtain ⟨u,hu,p,hp,hF⟩ := h
  apply (z.den_isIso a hu).cancel_left.mp
  rw [← Mor.seq_assoc, show z.den a u ≫ₐ z.den a t = z.den a t ≫ₐ z.den a u from
      z.den_nat (a:=a) (b:=a) (fun i => tau (s i t) _) u, Mor.seq_assoc, hF]
  unfold den
  rw [← AF.map_seq, ← AF.map_seq, ← z.lim_seq, ← z.lim_seq]
  congr 1
  refine z.congr _ _ ((hp.and hq).mono fun i hi => bd_faithful ?_)
  rw [AF.map_seq, AF.map_seq, bd_tau, bd_tau, ←hi.1, ←hi.2, ← Mor.seq_assoc,
    tau_nat, Mor.seq_assoc]

theorem unique {G} (h : z.Maps a b f F) (h' : z.Maps a b f G) : F = G := by
  obtain ⟨u,hu,p,hp,hF⟩ := h
  exact (z.den_isIso a hu).cancel_left.mp (hF.trans (h'.test p hp).symm)

theorem seq {g G} (h : z.Maps a b f F) (h' : z.Maps b c g G) :
    z.Maps a c (fun i => f i ≫ₐ g i) (F ≫ₐ G) := by
  obtain ⟨t,ht,p,hp,hF⟩ := h
  obtain ⟨u,hu,q,hq,hG⟩ := h'
  refine ⟨u+t, add_nonneg hu ht, (fun i => p i ≫ₐ q i), ?_, ?_⟩
  · refine (hp.and hq).mono fun i hi => ?_
    rw [z.add, tau_add (z.nonneg i hu) (z.nonneg i ht), Mor.seq_assoc, ← Mor.seq_assoc _ (f i),
      hi.1, ← Mor.seq_assoc, tau_nat, Mor.seq_assoc, hi.2, AF.map_seq]
  · rw [z.den_add _ hu ht, Mor.seq_assoc, ← Mor.seq_assoc _ F,
      hF, ← Mor.seq_assoc, z.den_nat, Mor.seq_assoc, hG, z.lim_seq, AF.map_seq]

theorem add {g G} (h : z.Maps a b f F) (h' : z.Maps a b g G) :
    z.Maps a b (fun i => f i + g i) (F+G) := by
  obtain ⟨t,ht⟩ := h.bounded
  obtain ⟨u,hu⟩ := h'.bounded
  have hv : 0 ≤ max 0 (max t u) := le_max_left ..
  obtain ⟨p,hp⟩ := z.clear hv (ht.mono fun _ hi =>
    hi.mono (z.mono _ (le_max_of_le_right (le_max_left ..))))
  obtain ⟨q,hq⟩ := z.clear hv (hu.mono fun _ hi =>
    hi.mono (z.mono _ (le_max_of_le_right (le_max_right ..))))
  refine ⟨_,hv,(fun i => p i + q i),?_,?_⟩
  · refine (hp.and hq).mono fun i hi => ?_
    rw [Mor.seq_add, hi.1, hi.2, AF.map_add]
  · rw [Mor.seq_add, h.test p hp, h'.test q hq, z.lim_add, AF.map_add]

theorem neg (h : z.Maps a b f F) : z.Maps a b (fun i => -f i) (-F) := by
  obtain ⟨t,ht⟩ := h.bounded
  obtain ⟨G,hG⟩ := z.exists_maps (f := fun i => -f i) (ht.mono fun _ hi => hi.neg)
  have e := (hG.add h).unique (by simpa using z.maps_zero a b : z.Maps _ _ _ 0)
  rwa [← eq_neg_of_add_eq_zero_left e]

theorem lift_eq (h : z.Maps a b f F)
    (p : IMs X a b) (hp : ∀ᶠ i in l, (bd _).map (p i) = f i ≫ₐ (tauIso (s i t) _).hom) :
    ∃ e : IsoA (Y a) (Y a),
      (bd D).map (e.hom ≫ₐ z.lim a b p) = F ≫ₐ (tauIso t _).hom := by
  rcases le_total 0 t with ht|ht
  · have w : ∀ᶠ i in l, tau (s i t) _ ≫ₐ f i = (bd _).map (p i) := hp.mono fun i hi => by
      rw [hi,tauIso_hom (z.nonneg i ht),tau_nat]
    obtain ⟨e,he⟩ := z.lim_tau a ht
    refine ⟨e.symm,?_⟩
    rw [AF.map_seq, ← h.test p w, den, he, ← Mor.seq_assoc, ← AF.map_seq,
      IsoA.symm_hom, ← Mor.seq_assoc e.inv, IsoA.inv_hom, Mor.aid_seq, bd_tau,
      tauIso_hom ht, tau_nat]
  · have hu := neg_nonneg.mpr ht
    have g := z.maps_lim a b (fun i => tau (s i (-t)) _ ≫ₐ p i)
    have k : (bd D).map (z.lim a a (fun i => tau (s i (-t)) _) ≫ₐ z.lim a b p) = F := by
      rw [← z.lim_seq]
      refine Maps.unique (g.congr (hp.mono fun i hi => ?_)) h
      rw [AF.map_seq, bd_tau, hi, ← Mor.seq_assoc, tau_nat, Mor.seq_assoc,
        ← tauIso_hom (z.nonneg i hu), ← IsoA.trans_hom, ←tauIso_add, ←z.add]
      simp [z.zero]
    obtain ⟨e,he⟩ := z.lim_tau a hu
    rw [he,Mor.seq_assoc,tau_nat,← Mor.seq_assoc, AF.map_seq, bd_tau] at k
    refine ⟨e, ?_⟩
    rw [← k,Mor.seq_assoc, ← tauIso_hom hu, ← IsoA.trans_hom, ← tauIso_add]
    simp

theorem bound (h : z.Maps a b f F) (hb : ∀ᶠ i in l, Bound (f i) (s i t)) : Bound F t := by
  classical
  let p : IMs X a b := fun i => if h : Bound (f i) (s i t) then h.lift else 0
  obtain ⟨_,e⟩ := h.lift_eq (t := t) p (hb.mono fun i hi => by simp [p,hi,hi.bd_lift])
  exact ⟨_,e⟩

end Maps
end FBZoom
end OAI.CategoryTheory.Langlands
