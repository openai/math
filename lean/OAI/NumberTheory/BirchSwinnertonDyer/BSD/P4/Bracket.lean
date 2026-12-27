module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Archway
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Swing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpMatch

/-!
# Cutoff arpeggio on dressings

`D.ratchet` on cuff, rational. Construct via point-window recipe.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory SharedCat P2 Rect Log

variable {C : Context}
variable {D : Backdrop C} {Y : Primary} {p : Packet}


/-- Rule on anchors. -/
abbrev RecordAnchor (D : Backdrop C) (n : ℕ) (p : Packet) (R : Sort*) :=
  ∀ ⦃W : WX C⦄ ⦃i : W.α⦄ ⦃ps x⦄, W.Anchor i D n p ps x → R

namespace RecordAnchor

variable {n : ℕ}
variable {R : Sort*} (r : RecordAnchor D n p R)

def Consistent : Prop :=
  ∀ ⦃W V : WX C⦄ (s : W.Step V) (j : V.α) ⦃ps qs x y⦄
    (h : W.Anchor (s.r j) D n p ps x) (k : V.Anchor j D n p qs y), r h = r k

variable {r} {W V : WX C}

theorem Consistent.eq (c : r.Consistent) {i j ps qs x y}
    (h : W.Anchor i D n p ps x) (k : V.Anchor j D n p qs y) :
    r h = r k := by
  obtain ⟨v,e,e'⟩ := ((W.large_extends i).and (V.large_extends j)).exists
  obtain ⟨_,_,l⟩ := (show v.w.Covers (D.foot p.face) v.i from
    ⟨e.covers.one,h.covers.subset.trans e.covers.subset⟩).anchor n
  exact (c e.step v.i h l).trans (c e'.step v.i k l).symm


theorem Consistent.exists (c : r.Consistent) (hp : Here C p.face) :
    ∃ a, ∀ ⦃W : WX C⦄ ⦃i : W.α⦄ ⦃ps x⦄ (h : W.Anchor i D n p ps x), r h = a :=
  let ⟨_,_,_,_,_,k⟩ := D.exists_anchor n hp
  ⟨r k,fun {_ _ _ _} h => c.eq h k⟩

def Consistent.value (c : r.Consistent) (hp : Here C p.face) : R :=
  (c.exists hp).choose

theorem Consistent.compute (c : r.Consistent) {i ps x} (h : W.Anchor i D n p ps x) :
    r h = c.value h.here :=
  (c.exists h.here).choose_spec h

end RecordAnchor


variable (Y)


namespace WX

variable {W V : WX C}
variable {ps : List (Cut W.T)} {qs : List (Cut V.T)}

section
variable {A B : W.α → Wrd W.I} {X Z : Dress C}
variable {J L : V.α → Wrd V.I}


theorem Step.send_eval0_glob (s : W.Step V) {j : V.α} (one : Subsingleton V.α)
    {a : W.T} {b : V.T}
    (u : ((W.shelf ps A).box a).Sees (s.r j) X)
    (v : ((W.shelf ps B).box a).Sees (s.r j) Z)
    (w : ((V.shelf qs J).box b).Sees j X)
    (z : ((V.shelf qs L).box b).Sees j Z)
    {f : ∀ i, WOp (A i) (B i)} {g : ∀ i, WOp (J i) (L i)}
    (ff : W.station.Works .glob 0 f) (gg : V.station.Works .glob 0 g)
    (h : W.station.Has ps 0 f) (k : V.station.Has qs 0 g)
    (eq : ∀ i p ℓ, (g i).mat p ℓ ≍ (f (s.r i)).mat p (ℓ ∘ s.e)) :
    u.send v ((Γmap (W.station.eval0 ps f)).app a) =
    w.send z ((Γmap (V.station.eval0 qs g)).app b) :=
  have m := s.matchBox_of_addr j one (u.addr.trans w.addr.symm)
  have n := s.matchBox_of_addr j one (v.addr.trans z.addr.symm)
  have t : s.Matches ps qs f g := (Step.Matches.of_glob ff.single gg.single eq).restrict
    W.station.restr_nil V.station.restr_nil
  Box.SeesG.send_stepNat s u v w z m.toMatchTray n.toMatchTray m.d (t.natRel h k _ _)

end
end WX



namespace Rect.Backdrop

variable (D) (p)

/-- Local recipe over ℤ. -/
def recordRatchet (a : Rect.Caps) (c d : ℝ) (τ : ℕ := Y.height) : RecordAnchor D τ p
    ((D.cuff Y p c a τ).rawG (.clear _) ⟶ (D.cuff Y p d a τ).rawG (.clear _)) :=
  fun {W} {_} {ps} {x} h =>
    (h.cuff (.clear _) (h.deck a) Y c).send (h.cuff (.clear _) (h.deck a) Y d)
      (W.flexAt (.clear _) ps Y x c d (h.level a))


theorem ratchetConsistent (a : Rect.Caps) {c d} (e : c ≤ d) (τ : ℕ := Y.height) :
    (D.recordRatchet Y p a c d τ).Consistent := by
  intro W V s j ps qs x y h k
  unfold recordRatchet WX.flexAt WX.flex WX.evalG0
  rw [WX.evalG_clear, WX.evalG_clear]
  exact s.send_eval0_glob k.one (a := h.level a) (b := k.level a) (j := j)
    (h.cuff (.clear _) (h.deck a) Y c) (h.cuff (.clear _) (h.deck a) Y d)
    (k.cuff (.clear _) (k.deck a) Y c) (k.cuff (.clear _) (k.deck a) Y d)
    (W.flex_works Y h.light e) (V.flex_works Y k.light e)
    (W.flex_has Y h.light h.orderly e) (V.flex_has Y k.light k.orderly e)
    (fun _ _ _ => by rfl)



variable {p}

def ratchetZ (hp : Here C p.face) (a : Rect.Caps) {c d} (e : c ≤ d) (τ : ℕ := Y.height) :
    (D.cuff Y p c a τ).raw ⟶ (D.cuff Y p d a τ).raw :=
  (D.ratchetConsistent Y p a e τ).value hp

abbrev uq (p : Packet) (c a) (τ : ℕ := Y.height) :=
  C.Q.obj (D.cuff Y p c a τ).raw

def ratchet (hp : Here C p.face) (a : Rect.Caps) {c d} (e : c ≤ d) (τ : ℕ := Y.height) :
    D.uq Y p c a τ ⟶ D.uq Y p d a τ :=
  C.Q.map (D.ratchetZ Y hp a e τ)

end Rect.Backdrop

variable {c d : ℝ} {a : Rect.Caps}

namespace WX.Anchor

variable {W : WX C} {i : W.α} {τ : ℕ} {ps x} (h : W.Anchor i D τ p ps x) {s : W.T}


theorem clear_flex (hs : W.Deck i D p a s) (e : c ≤ d) :
    (h.cuff (.clear _) hs Y c).send (h.cuff _ hs Y d) (W.flexAt _ ps Y x c d s) =
      D.ratchetZ Y h.here a e τ := by
  obtain rfl := h.of_deck hs
  exact (D.ratchetConsistent Y p a e τ).compute h

theorem more_flex (g : Glass C.R) (k : g.Over) (hs : W.Deck i D p a s) (c d) :
    k.push.map
      ((h.cuff g hs Y c).send (h.cuff _ hs Y d) (W.flexAt g ps Y x c d s)) =
    (h.cuff (g.trans k) hs Y c).send (h.cuff _ hs Y d) (W.flexAt _ ps Y x c d s) :=
  Box.SeesG.send_natRel _ _ _ (castEval0_rel _ _ (f := W.flexOp Y x c d))

theorem send_flex (g : Glass C.R) (hs : W.Deck i D p a s) (e : c ≤ d) :
    (h.cuff g hs Y c).send (h.cuff g hs Y d) (W.flexAt g ps Y x c d s) =
      g.push.map (D.ratchetZ Y h.here a e τ) :=
  (h.more_flex Y (.clear _) g hs c d).symm.trans
    (congrArg g.push.map (h.clear_flex Y hs e))


theorem ratchet_eq (hs : W.Deck i D p a s) (e : c ≤ d) :
    D.ratchet Y h.here a e τ =
    (h.cuff (.rat _) hs Y c).send (h.cuff _ hs Y d) (W.flexAt _ ps Y x c d s) :=
  (h.send_flex Y (.rat _) hs e).symm

end WX.Anchor

namespace WX

variable {W : WX C} {i : W.α} {ps : List (Cut W.T)}
variable {A B : W.α → Wrd W.I}

theorem send_ratchetZ (hp : Here C p.face) {s : W.T} {τ : ℕ} (e : c ≤ d)
    (u : ((W.shelf ps A).box s).Sees i (D.cuff Y p c a τ))
    (v : ((W.shelf ps B).box s).Sees i (D.cuff Y p d a τ))
    {f : ∀ j, WOp (A j) (B j)}
    (hf : W.station.Works .glob 0 f) (k : W.station.Has ps 0 f)
    (m : ∀ j (ℓ : Nat.Primes) t, (1 : Matrix Y.obj.ι Y.obj.ι ℤ_[ℓ]) ≍ (f j).mat ℓ t) :
    u.send v ((Γmap (W.station.eval0 ps f)).app s) =
    D.ratchetZ Y hp a e τ := by
  obtain ⟨⟨V,j⟩,e',h⟩ := ((W.large_extends i).and (D.foot_block p hp).covers).exists
  obtain ⟨qs,x,h⟩ := h.anchor τ
  rw [← h.clear_flex Y (h.deck a)]
  unfold flexAt flex evalG0
  rw [evalG_clear]
  exact e'.step.send_eval0_glob h.one (a := s) (b := h.level a) (j := j) u v _ _
    hf (V.flex_works Y h.light e) k (V.flex_has Y h.light h.orderly e)
    (fun _ _ _ => by erw [flexOp,WOp.mat_cutoff]; exact m _ _ _)

end WX


namespace Rect.Backdrop

variable (D) (hp : Here C p.face) {b : Rect.Caps}

theorem ratchet_over (a) (e : c ≤ d) (τ : ℕ := Y.height) :
    (D.ratchet Y hp a e τ).over (C.inBlockQ (D.foot p.face)) := by
  obtain ⟨W,i,w,ps,x,h⟩ := D.exists_anchor τ hp
  rw [h.ratchet_eq Y (h.deck a), Context.inBlockQ, ← w]
  exact WX.Box.SeesG.send_over _ _ _

theorem iso_ratchet (a) (g : p.slab.hi ≤ c) (e : c ≤ d) (τ : ℕ := Y.height) :
    IsoOver (D.ratchet Y hp a e τ) (C.inBlockQ (D.foot p.face)) := by
  obtain ⟨W,i,w,ps,x,h⟩ := D.exists_anchor τ hp
  rw [h.ratchet_eq Y (h.deck a), Context.inBlockQ, ← w]
  exact WX.Box.SeesG.isoOver_send _ _ (h.iso_flex Y g e _)

@[reassoc] theorem ratchet_ratchet (a) {d'} (e : c ≤ d) (f : d ≤ d') (τ : ℕ := Y.height) :
    D.ratchet Y hp a e τ ≫ D.ratchet Y hp a f τ = D.ratchet Y hp a (e.trans f) τ := by
  obtain ⟨W,i,w,ps,x,h⟩ := D.exists_anchor τ hp
  simp only [h.ratchet_eq Y (h.deck a)]
  rw [← WX.Box.SeesG.send_comp, WX.flexAt_comp Y x _ h.light h.orderly e f]


def hoist (p : Packet) (c) (a b) (τ : ℕ := Y.height) :
    D.uq Y p c a τ ⟶ D.uq Y p c b τ :=
  C.Q.map ((D.cuff Y p c a τ).res (D.cuff Y p c b τ))

include hp

theorem iso_hoist (c) (e : a ≤ b) (τ : ℕ := Y.height) :
    IsoOver (D.hoist Y p c a b τ) (C.inBlockQ (D.foot p.face)) :=
  D.isoOver_cuff Y hp c e τ

theorem hoist_self (c a) (τ : ℕ := Y.height) : D.hoist Y p c a a τ = 𝟙 _ := by
  rw [hoist, (D.valid_cuff Y hp c a τ).res_id]
  exact C.Q.map_id _

@[reassoc] theorem hoist_hoist (c) {b'} (e : a ≤ b) (e' : b ≤ b') (τ : ℕ := Y.height) :
    D.hoist Y p c a b τ ≫ D.hoist Y p c b b' τ = D.hoist Y p c a b' τ :=
  let v z := D.valid_cuff Y hp c z τ
  (C.Q.map_comp ..).symm.trans (congrArg C.Q.map
    ((v a).res_comp (v b) (v b') (D.cuff_refines Y p c e τ) (D.cuff_refines Y p c e' τ)))

end Rect.Backdrop

theorem WX.Anchor.hoist_eq {W : WX C} {i : W.α} {ps x} {τ : ℕ}
    (h : W.Anchor i D τ p ps x)
    (c) {b s t} (hs : W.Deck i D p a s) (ht : W.Deck i D p b t) (e : s ≤ t) :
    D.hoist Y p c a b τ = (h.cuff (.rat _) hs Y c).send (h.cuff _ ht Y c)
      ((Γ (W.stage (.rat _) ps (W.voice Y x c))).map (homOfLE e)) :=
  ((h.cuff (.rat _) hs Y c).send_raise (h.cuff _ ht Y c) e).symm


@[reassoc] theorem Rect.Backdrop.ratchet_hoist (D : Backdrop C) (Y : Primary)
    (hp : Here C p.face) {b} (e : c ≤ d) (g : a ≤ b) (τ : ℕ := Y.height) :
    D.ratchet Y hp a e τ ≫ D.hoist Y p d a b τ =
      D.hoist Y p c a b τ ≫ D.ratchet Y hp b e τ := by
  obtain ⟨W,i,w,ps,x,h⟩ := D.exists_anchor τ hp
  rw [h.ratchet_eq Y (h.deck a), h.ratchet_eq Y (h.deck b),
    h.hoist_eq Y d (h.deck _) (h.deck _) (h.level_mono g),
    h.hoist_eq Y c (h.deck _) (h.deck _) (h.level_mono g),
    ← WX.Box.SeesG.send_comp, ← WX.Box.SeesG.send_comp]
  exact congrArg _ ((Γmap (W.flex ..)).naturality (homOfLE (h.level_mono g))).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
