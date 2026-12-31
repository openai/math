module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Pay
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Short
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom

/-!
# Change of index group

Pullback along additive order embeddings; then along the constant-stage inclusion.
For restricting the synchronized bridge to ordinary (non-hyper) paint.
Part of P9 TP IPC.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio
open Function DC

/-- An additive order embedding. -/
structure Lath (D E : Type) [AddCommGroup D] [PartialOrder D]
    [AddCommGroup E] [PartialOrder E] where
  f : D →+ E
  le {a b} : f a ≤ f b ↔ a ≤ b

namespace Lath

variable {D E R : Type} [Ring R]
    [AddCommGroup D] [PartialOrder D] [AddCommGroup E] [PartialOrder E]
    (l : Lath D E) (F : Fabric R E)

theorem mono : Monotone l.f := fun _ _ => l.le.mpr

theorem nonneg {d} : 0 ≤ l.f d ↔ 0 ≤ d := (map_zero l.f ▸ @l.le 0 d)

theorem inj : Injective l.f := fun _ _ h => le_antisymm (l.le.mp h.le) (l.le.mp h.ge)

/-- Reindex. -/
@[instance_reducible] def base : Fabric R D where
  A := F.A
  w d := F.w (l.f d)
  mono := F.mono.comp l.mono

theorem den (K d) : (l.base F).den K d = F.den (l.f '' K) (l.f d) := by
  apply le_antisymm
  · refine (l.base F).den_le fun c hc hn => ?_
    simpa only [base, map_sub] using F.le_den (Set.mem_image_of_mem _ hc) (l.nonneg.mpr hn) (l.f d)
  · refine F.den_le ?_
    rintro - ⟨c, hc, rfl⟩ hn
    rw [← map_sub]
    exact (l.base F).le_den hc (l.nonneg.mp hn) _

/-- Slot indices matching across the pullback. -/
structure Fits (K d L e) : Prop where
  set : l.f '' K = L
  twist : l.f d = e

theorem fits (K d) : l.Fits K d (l.f '' K) (l.f d) := ⟨rfl, rfl⟩

namespace Fits

variable {l} {K K' : Set D} {d d' : D} {L L' : Set E} {e e' : E}

theorem w (h : l.Fits K d L e) : (l.base F).w d = F.w e := congrArg F.w h.twist

theorem den (h : l.Fits K d L e) : (l.base F).den K d = F.den L e := by
  rw [l.den, h.twist, h.set]

/-- Comparison of matching slots; induced by the identity, bijective. -/
def map (h : l.Fits K d L e) : (l.base F).slot K d ⟶d F.slot L e :=
  DC.Sub.push (h.den F).le (h.w F).le

theorem map_rf (h : l.Fits K d L e) (x : ((l.base F).w d).space) :
    (h.map F).f (((l.base F).rf K d).f x) =
      (F.rf L e).f ⟨x, (h.w F).le x.2⟩ :=
  DC.Sub.push_cut ..

theorem bij (h : l.Fits K d L e) : Bijective (h.map F).f := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr ?_
    intro x
    obtain ⟨x, rfl⟩ := (l.base F).rf_surj _ _ x
    rw [h.map_rf, F.rf_zero, (l.base F).rf_zero]
    exact fun hx => (h.den F).ge hx
  · intro x
    obtain ⟨x, rfl⟩ := F.rf_surj _ _ x
    exact ⟨_, h.map_rf F ⟨x, (h.w F).ge x.2⟩⟩

theorem to_iff (h : l.Fits K d L e) (h' : l.Fits K' d' L' e') :
    (l.base F).To K d K' d' ↔ F.To L e L' e' := by
  constructor
  · exact fun s => ⟨(h.w F).ge.trans (s.w.trans (h'.w F).le),
      (h.den F).ge.trans (s.den.trans (h'.den F).le)⟩
  · exact fun s => ⟨(h.w F).le.trans (s.w.trans (h'.w F).ge),
      (h.den F).le.trans (s.den.trans (h'.den F).ge)⟩

theorem comm (h : l.Fits K d L e) (h' : l.Fits K' d' L' e')
    (s : (l.base F).To K d K' d') (t : F.To L e L' e') (x) :
    (h'.map F).f (s.map.f x) = t.map.f ((h.map F).f x) := by
  obtain ⟨x, rfl⟩ := (l.base F).rf_surj _ _ x
  rw [s.map_rf, h'.map_rf, h.map_rf, t.map_rf]

theorem res (h : l.Fits K d L e) (h' : l.Fits K' d L' e)
    (s : K ⊆ K') (t : L ⊆ L') (x) :
    (h'.map F).f (((l.base F).res s _).f x) = (F.res t _).f ((h.map F).f x) :=
  h.comm _ h' _ _ x

theorem up [IsOrderedAddMonoid D] [IsOrderedAddMonoid E]
    (h : l.Fits K d L e) (h' : l.Fits K d' L e')
    (s : d ≤ d') (t : e ≤ e') (x) :
    (h'.map F).f (((l.base F).up _ s).f x) = (F.up _ t).f ((h.map F).f x) :=
  h.comm _ h' _ _ x

end Fits

variable {F} {K : Set D} {a b : D}

theorem guard (h : F.Guard (l.f '' K) (l.f a)) : (l.base F).Guard K a where
  nonneg := l.nonneg.mp h.nonneg
  le d := by rw [l.den, map_add]; exact h.le _

theorem crt (h : F.CRT (l.f a) (l.f b)) : (l.base F).CRT a b where
  left := l.nonneg.mp h.left
  right := l.nonneg.mp h.right
  inf d := by simpa only [base, map_add] using h.inf (l.f d)
  sup d := by simpa only [base, map_sub] using h.sup (l.f d)

variable [IsOrderedAddMonoid D] [IsOrderedAddMonoid E]

theorem monic (h : F.Monic (l.f '' K) (l.f a)) : (l.base F).Monic K a where
  nonneg := l.nonneg.mp h.nonneg
  inj d := by
    have s : l.Fits K (d - a) (l.f '' K) (l.f d - l.f a) := ⟨rfl, map_sub ..⟩
    intro x y he
    apply (s.bij F).injective
    apply h.inj (l.f d)
    have hn := l.nonneg.mp h.nonneg
    rw [← s.up F (l.fits ..) (sub_le_self _ hn), ← s.up F (l.fits ..) (sub_le_self _ hn), he]

theorem reg (h : F.Reg (l.f '' K)) : (l.base F).Reg K := by
  intro c hc L hL hn
  exact l.monic (h (Set.mem_image_of_mem _ hc) (Set.image_mono hL)
    (fun h' => hn (l.inj.mem_set_image.mp h')))

end Lath
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio

/-! ## Pullback along constant-twist inclusion -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio
open Filter Scale DC
open scoped Slices

variable (I : ℕ → Type) {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]


namespace Lath

def rail [∀ n, Nonempty (I n)] : Lath (Paint K) (HD I K) where
  f := HD.const I
  le {a b} := by
    rw [(HD.draw_const a).le (HD.draw_const b)]
    simp

lemma const_mark (j) (x : Pole K) : HD.const I (mark j x) = mark j (HP.const I x) := by
  ultra with n i; rfl

lemma const_seam (j k) (x : Seam K) : HD.const I (seam j k x) = seam j k (HS.const I x) := by
  ultra with n i; rfl

lemma const_nn_p {x : Pole K} (hx : 0 ≤ x) : 0 ≤ HP.const I x := by ultra with n i; exact hx

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
lemma const_nn_s {x : Seam K} (hx : 0 ≤ x) : 0 ≤ HS.const I x := by ultra with n i; exact hx

private theorem job {c : Job (Pole K) (Seam K)} (hc : c.Legal (shortRoad K)) :
    ∃ e : Job (HP I K) (HS I K), e.Legal (hRoad I K) ∧
      e.payer = c.payer ∧ e.used = c.used ∧ HD.const I c.val = e.val := by
  cases c with
  | tag j x => exact ⟨.tag j _, const_nn_p I hc, rfl, rfl, const_mark ..⟩
  | edge j k s =>
    exact ⟨.edge j k _, ⟨hc.1, const_nn_s I hc.2.1, HS.short_const hc.2.2⟩,
      rfl, rfl, const_seam ..⟩

theorem route {l : Route (Pole K) (Seam K)} (hl : l.Legal (shortRoad K)) :
    ∃ m : Route (HP I K) (HS I K), m.Legal (hRoad I K) ∧
      m.pay = l.pay ∧ m.used = l.used ∧ HD.const I '' l.cuts = m.cuts := by
  induction l with
  | nil => exact ⟨.nil, trivial, rfl, rfl, Set.image_empty _⟩
  | cons c l ih =>
    obtain ⟨m, hm, hp, hu, hv⟩ := ih hl.2.2
    obtain ⟨e, he, hp', hu', hv'⟩ := job I hl.1
    refine ⟨.cons e m, ⟨he, by rw [hp', hu]; exact hl.2.1, hm⟩, ?_⟩
    simp [Route.used, Route.pay, Route.cuts, Set.image_insert_eq, hp, hu, hv, hp', hu', hv']

theorem forest {L} (h : Forest (shortRoad K) (P := Pole K) L) :
    Forest (hRoad I K) (HD.const I '' L) := by
  obtain ⟨l, hl, rfl⟩ := h
  obtain ⟨m, hm, -, -, e⟩ := route I hl
  exact ⟨m, hm, e.symm⟩

variable {I} [∀ n, Nonempty (I n)] {R : Type} [Ring R]
    {F : Fabric R (HD I K)} {P : Packets K} {b : ℕ → ℝ}

theorem aligned (h : F.Aligned (P.hbed I b)) (ok : (P.bed b).OK) :
    ((rail I).base F).Aligned (P.bed b) where
  ok := ok
  pos := h.pos
  covered i x y hxy := by
    apply crt
    simp only [rail, const_mark]
    apply h.covered
    ultra with n j
    exact hxy
  lower s k := h.lower _ (Packets.lift_cold k)
  upper s k := h.upper _ (Packets.lift_hot k)

theorem boost (h : F.Boost (P.hbed I b) (hRoad I K)) :
    ((rail I).base F).Boost (P.bed b) (shortRoad K) where
  lower {l} hl {d} s hs k := by
    obtain ⟨m, hm, -, hu, hv⟩ := route I hl
    have e : (rail I).Fits l.cuts d m.cuts (HD.const I d) := ⟨hv, rfl⟩
    apply ((e.map F).quasi_of_bijective (e.bij F)).atLeast_iff.mpr
    exact h.lower hm s (hu.symm ▸ hs) (Packets.lift_cold k)
  upper {l} hl {d} s hs k := by
    obtain ⟨m, hm, hp, hu, hv⟩ := route I hl
    have e : (rail I).Fits l.cuts d m.cuts (HD.const I d) := ⟨hv, rfl⟩
    apply ((e.map F).quasi_of_bijective (e.bij F)).atMost_iff.mpr
    exact h.upper hm s (by rwa [hp, hu]) (hp.symm ▸ Packets.lift_hot k)

theorem loom (h : F.Loom (P.hbed I b) (hRoad I K)) (ok : (P.bed b).OK)
    (ps : ((rail I).base F).Passes (P.bed b) (shortRoad K)) :
    ((rail I).base F).Loom (P.bed b) (shortRoad K) where
  toAligned := aligned h.toAligned ok
  passes := ps
  reg f := reg _ (h.reg (forest _ f))

end Lath
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
