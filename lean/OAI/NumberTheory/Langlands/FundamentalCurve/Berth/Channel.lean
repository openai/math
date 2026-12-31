module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Berth.Net
public import OAI.NumberTheory.Langlands.Toll

/-!
Coupled predicates in a payload and a family of far readings,
with matching lengths. No choice of representatives in either direction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Berth

open Filter

variable {G : Ground} [G.Places] {C : Ac}

abbrev Fam (T : G.Z → G.Far → RankPP C) (X : C) :=
  ∀ a i, (T a i).pred X

structure Channel (γ : Ultrafilter G.Far) (S : RankPP C)
    (T : G.Z → G.Far → RankPP C) where
  rel {X} : S.pred X → Fam T X → Prop
  top (X) : rel (⊤ : S.pred X) (fun _ _ => ⊤)
  bot (X) : rel (⊥ : S.pred X) (fun _ _ => ⊥)
  map {X Y} (f : Mor X Y) {p p'} :
    rel p p' → rel (S.map f p) (fun a i => (T a i).map f (p' a i))
  pre {X Y} (f : Mor X Y) {p p'} :
    rel p p' → rel (S.pre f p) (fun a i => (T a i).pre f (p' a i))
  inf {X} {p q : S.pred X} {p' q'} :
    rel p p' → rel q q' → rel (p ⊓ q) (fun a i => p' a i ⊓ q' a i)
  sup {X} {p q : S.pred X} {p' q'} :
    rel p p' → rel q q' → rel (p ⊔ q) (fun a i => p' a i ⊔ q' a i)
  net {X} {p : S.pred X} {p'} :
    rel p p' → Net γ (rk p) (fun a i => rk (p' a i))

namespace Channel

variable {γ : Ultrafilter G.Far} {S : RankPP C} {T : G.Z → G.Far → RankPP C}
  (c : Channel γ S T) {X Y Z : C}

theorem gap_net {p q : S.pred X} {p' q'} (hp : c.rel p p') (hq : c.rel q q') :
    Net γ (gap p q) (fun a i => gap (p' a i) (q' a i)) :=
  (c.net hp).sub (c.net (c.inf hp hq))

theorem reflect_le {p q : S.pred X} {p' q'} (hp : c.rel p p') (hq : c.rel q q')
    (h : ∀ a, ∀ᶠ i in γ, p' a i ≤ q' a i) : p ≤ q :=
  gap_nonpos.mp ((c.gap_net hp hq).le .zero <| fun a => (h a).mono fun _ => gap_nonpos.mpr)

theorem reflect_eq {p q : S.pred X} {p' q'} (hp : c.rel p p') (hq : c.rel q q')
    (h : ∀ a, ∀ᶠ i in γ, p' a i = q' a i) : p = q :=
  le_antisymm (c.reflect_le hp hq <| fun a => (h a).mono fun _ => le_of_eq)
    (c.reflect_le hq hp <| fun a => (h a).mono fun _ => ge_of_eq)

theorem graph (f : Mor X Y) :
    c.rel (S.graph f) (fun a i => (T a i).graph f) :=
  c.map _ (c.top _)

section

variable {R : S.pred (bip X Y)} {R'} (h : c.rel R R')
include h

theorem dom : c.rel (S.dom R) (fun a i => (T a i).dom (R' a i)) :=
  c.map _ h

theorem ran : c.rel (S.ran R) (fun a i => (T a i).ran (R' a i)) :=
  c.map _ h

theorem ker : c.rel (S.ker R) (fun a i => (T a i).ker (R' a i)) :=
  c.pre _ h

theorem mulVal : c.rel (S.mulVal R) (fun a i => (T a i).mulVal (R' a i)) :=
  c.pre _ h

theorem rev : c.rel (S.rev R) (fun a i => (T a i).rev (R' a i)) :=
  c.pre _ h

theorem image {p : S.pred X} {p'} (hp : c.rel p p') :
    c.rel (S.image R p) (fun a i => (T a i).image (R' a i) (p' a i)) :=
  c.map _ (c.inf h (c.pre _ hp))

theorem fat {p : S.pred Y} {p'} (hp : c.rel p p') :
    c.rel (S.fat R p) (fun a i => (T a i).fat (R' a i) (p' a i)) :=
  c.sup h (c.map _ hp)

theorem seq {p : S.pred (bip Y Z)} {p'} (hp : c.rel p p') :
    c.rel (S.seq R p) (fun a i => (T a i).seq (R' a i) (p' a i)) :=
  c.map _ (c.inf (c.pre _ h) (c.pre _ hp))

theorem plus {p : S.pred (bip X Y)} {p'} (hp : c.rel p p') :
    c.rel (S.plus R p) (fun a i => (T a i).plus (R' a i) (p' a i)) :=
  c.map _ (c.inf (c.pre _ h) (c.pre _ hp))

theorem toll_net {F : S.pred (bip X Y)} {F'} (hF : c.rel F F')
    {b b' v v'} (hb : c.rel b b') (hv : c.rel v v') :
    Net γ (S.toll R F b v) (fun a i => (T a i).toll (R' a i) (F' a i) (b' a i) (v' a i)) :=
  (c.gap_net h (c.inf (c.pre _ hb) (c.fat hF hv))).sub (c.gap_net (c.top _) hb)

theorem isFn (k : ∀ a i, (T a i).IsFn (R' a i)) : S.IsFn R :=
  ⟨c.reflect_eq (c.dom h) (c.top _) (fun a => .of_forall fun i => (k a i).1),
    c.reflect_eq (c.mulVal h) (c.bot _) (fun a => .of_forall fun i => (k a i).2)⟩

end

/-- Modeling a target approximately. The generic predicate is coupled to a family
within budget of the target. -/
def Approx (p : S.pred X) (f : Fam T X) (ε : ℝ) : Prop :=
  ∃ p', c.rel p p' ∧ Paid γ (fun a i => dist (p' a i) (f a i)) ε

theorem approx {p : S.pred X} {f} (h : c.rel p f) : c.Approx p f 0 :=
  ⟨f, h, Net.zero.paid.of_le (fun _ => .of_forall fun _ => (dist_self _).le)⟩

namespace Approx

variable {c} {ε δ : ℝ}

theorem mono {p : S.pred X} {f} (h : c.Approx p f ε) (he : ε ≤ δ) :
    c.Approx p f δ := by
  obtain ⟨_, hr, hd⟩ := h
  exact ⟨_, hr, hd.mono he⟩

theorem near {p : S.pred X} {f g : Fam T X} (h : c.Approx p f ε)
    (k : Paid γ (fun a i => dist (f a i) (g a i)) δ) :
    c.Approx p g (ε + δ) := by
  obtain ⟨_, hr, hd⟩ := h
  exact ⟨_, hr, (hd.add k).of_le (fun _ => .of_forall fun _ => dist_triangle ..)⟩

theorem congr {p : S.pred X} {f g : Fam T X} (h : c.Approx p f ε)
    (k : ∀ a, ∀ᶠ i in γ, f a i = g a i) :
    c.Approx p g ε := by
  obtain ⟨_, hr, hd⟩ := h
  exact ⟨_, hr, hd.of_le (fun a => (k a).mono fun i e => by rw [e])⟩

theorem gap_bound {p q : S.pred X} {f g} (h : c.Approx p f ε) (k : c.rel q g)
    (he : Paid γ (fun a i => gap (f a i) (g a i)) δ) :
    gap p q ≤ ε + δ := by
  obtain ⟨_, hr, hd⟩ := h
  exact (c.gap_net hr k).paid_le <| (hd.add he).of_le fun a => .of_forall fun i =>
    (gap_triangle ..).trans (add_le_add ((T a i).gap_le_dist ..) le_rfl)

theorem gap_of_le {p q : S.pred X} {f g} (h : c.Approx p f ε) (k : c.rel q g)
    (he : ∀ a, ∀ᶠ i in γ, f a i ≤ g a i) :
    gap p q ≤ ε := by
  simpa using h.gap_bound k (Net.zero.paid.of_le (fun a => (he a).mono fun _ => gap_nonpos.mpr))

theorem gap_of_ge {p q : S.pred X} {f g} (h : c.Approx p f ε) (k : c.rel q g)
    (he : ∀ a, ∀ᶠ i in γ, g a i ≤ f a i) :
    gap q p ≤ ε := by
  obtain ⟨_, hr, hd⟩ := h
  refine (c.gap_net k hr).paid_le <| hd.of_le fun a => (he a).mono fun i hle => ?_
  rw [dist_comm]
  exact (gap_mono_left hle _).trans ((T a i).gap_le_dist ..)

variable {R : S.pred (bip X Y)} {f} (h : c.Approx R f ε)
include h

theorem toll_bound {F F' b b' v v'} (hF : c.rel F F') (hb : c.rel b b') (hv : c.rel v v')
    (he : Paid γ (fun a i => (T a i).toll (f a i) (F' a i) (b' a i) (v' a i)) δ) :
    S.toll R F b v ≤ ε + δ := by
  obtain ⟨_, hr, hd⟩ := h
  exact (c.toll_net hr hF hb hv).paid_le <| (hd.add he).of_le
    (fun a => .of_forall fun i => (T a i).toll_le ..)

theorem ran : c.Approx (S.ran R) (fun a i => (T a i).ran (f a i)) ε := by
  obtain ⟨_, hr, hd⟩ := h
  exact ⟨_, c.ran hr, hd.of_le fun a => .of_forall fun i => (T a i).dist_map ..⟩

theorem mulVal : c.Approx (S.mulVal R) (fun a i => (T a i).mulVal (f a i)) ε := by
  obtain ⟨_, hr, hd⟩ := h
  exact ⟨_, c.mulVal hr, hd.of_le fun a => .of_forall fun i => (T a i).dist_pre ..⟩

theorem rev : c.Approx (S.rev R) (fun a i => (T a i).rev (f a i)) ε := by
  obtain ⟨_, hr, hd⟩ := h
  exact ⟨_, c.rev hr, hd.of_le fun a => .of_forall fun i => ((T a i).dist_rev ..).le⟩

theorem seq {p : S.pred (bip Y Z)} {g} (k : c.Approx p g δ) :
    c.Approx (S.seq R p) (fun a i => (T a i).seq (f a i) (g a i)) (ε + δ) := by
  obtain ⟨_, hr, hd⟩ := h
  obtain ⟨_, kr, kd⟩ := k
  exact ⟨_, c.seq hr kr, (hd.add kd).of_le fun a => .of_forall fun i => (T a i).dist_seq ..⟩

theorem plus {p : S.pred (bip X Y)} {g} (k : c.Approx p g δ) :
    c.Approx (S.plus R p) (fun a i => (T a i).plus (f a i) (g a i)) (ε + δ) := by
  obtain ⟨_, hr, hd⟩ := h
  obtain ⟨_, kr, kd⟩ := k
  exact ⟨_, c.plus hr kr, (hd.add kd).of_le fun a => .of_forall fun i => (T a i).dist_plus ..⟩

theorem fat {p : S.pred Y} {g} (k : c.Approx p g δ) :
    c.Approx (S.fat R p) (fun a i => (T a i).fat (f a i) (g a i)) (ε + δ) := by
  obtain ⟨_, hr, hd⟩ := h
  obtain ⟨_, kr, kd⟩ := k
  exact ⟨_, c.fat hr kr, (hd.add kd).of_le fun a => .of_forall fun i => (T a i).dist_fat ..⟩

end Approx
end Channel

end OAI.NumberTheory.Langlands.FundamentalCurve.Berth
