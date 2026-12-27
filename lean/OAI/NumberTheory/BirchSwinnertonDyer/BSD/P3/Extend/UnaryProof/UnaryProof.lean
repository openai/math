module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Arc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Arc

/-! Proof of the unary extension from sections to arcs. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category

namespace BSD.P3.Extend.UnaryProof

open BSD.P2 Rect Arc

-- Keep a uniform context on private helper lemmas.

variable {C : Type*} [Category* C] [Preadditive C]
  {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W] [Flexible P]
  {o o' : W} {F G : Arc P ⥤ C} {r : P → P → Prop}

/-- A matched pair of endpoints. -/
structure Pairing (r : P → P → Prop) where
  l : P
  r₁ : P
  rel : r l r₁

instance : Preorder (Pairing r) := .lift fun a => (a.l, a.r₁)

/-- A matched pair of intervals. -/
structure Window (r : P → P → Prop) where
  lo : Pairing r
  hi : Pairing r
  le : lo ≤ hi

namespace Window

abbrev L (x : Window r) := slot x.lo.l x.hi.l x.le.1
abbrev R (x : Window r) := slot x.lo.r₁ x.hi.r₁ x.le.2

instance : Preorder (Window r) := .lift fun x => (x.lo, x.hi)

theorem left {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    {r : P → P → Prop}
    {x y : Window r} (h : x ≤ y) : x.L ≤ y.L := ⟨h.1.1, h.2.1⟩
theorem right {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    {r : P → P → Prop}
    {x y : Window r} (h : x ≤ y) : x.R ≤ y.R := ⟨h.1.2, h.2.2⟩

abbrev High (x : Window r) (o : W) := 0 ≤ mass x.lo.l + o


theorem High.mono {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W] [Flexible P]
    {o : W}
    {r : P → P → Prop}
    {x y : Window r} (hx : x.High o) (h : x ≤ y) : y.High o :=
  width_mp hx h.1.1

end Window

/-- A simultaneous increase preserving matching. -/
structure Pad (r : P → P → Prop) where
  p : P
  q : P
  p0 : 0 ≤ p
  q0 : 0 ≤ q
  good : ∀ a b, r a b → r (a + p) (b + q)

namespace Pad

variable (u : Pad r)

abbrev step (a : Pairing r) : Pairing r :=
  ⟨_, _, u.good _ _ a.rel⟩

theorem mono_step : Monotone u.step :=
  fun _ _ h => ⟨add_le_add_left h.1 _, add_le_add_left h.2 _⟩

theorem le_step (a : Pairing r) : a ≤ u.step a :=
  ⟨le_add_of_nonneg_right u.p0, le_add_of_nonneg_right u.q0⟩

abbrev push (x : Window r) : Window r := ⟨_, _, u.mono_step x.le⟩

theorem mono : Monotone u.push := fun _ _ h => ⟨u.mono_step h.1, u.mono_step h.2⟩

theorem le_push (x : Window r) : x ≤ u.push x := ⟨u.le_step _, u.le_step _⟩

abbrev OffWindow (x : Window r) := Off (x.hi.r₁ - x.lo.r₁) u.q

theorem off_push (v : Pad r) (x : Window r) : u.OffWindow x → u.OffWindow (v.push x) := by
  simp only [OffWindow, add_sub_add_right_eq_sub, imp_self]

theorem iso {C : Type*} [Category* C] [Preadditive C]
    {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W] [Flexible P]
    {o' : W} {G : Arc P ⥤ C}
    {r : P → P → Prop} (u : Pad r)
    (g : Arced o' G) (x : Window r) (h : u.OffWindow x) :
    IsIso (G.go (Window.right (u.le_push x))) :=
  g.excision h.tile_add

end Pad

theorem cap {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W] [Flexible P]
    {r : P → P → Prop}
    (hr : Abundant r) (o : W) (a : Pairing r) {t : P} (ht : 0 ≤ t) :
    ∃ u : Pad r, Off t u.q ∧ mass ((u.step a).l - a.l) = (mass a.l + o)⁻ ∧
      0 ≤ mass (u.step a).l + o := by
  obtain ⟨p, q, p0, q0, w, b, c⟩ := hr.fresh ht (negPart_nonneg (mass a.l + o))
  let u : Pad r := ⟨p, q, p0, q0, c⟩
  have f : mass ((u.step a).l - a.l) = (mass a.l + o)⁻ := by simp only [u, add_sub_cancel_left, w]
  refine ⟨u, b, f, ?_⟩
  rw [cap_iff.mp f]
  exact posPart_nonneg _

theorem pad_high (hr : Abundant r) (o : W) (x y : Window r) :
    ∃ u : Pad r, (u.push x).High o ∧ u.OffWindow y := by
  obtain ⟨u, b, _, e⟩ := cap hr o x.lo (sub_nonneg.mpr y.le.2)
  exact ⟨u, e, b⟩

/-! ## Slot maps -/

variable (h : Arced o F) (g : Arced o' G) (hr : Abundant r)
variable (s : Cross (secs P ⋙ F) (secs P ⋙ G) r)

/-- The cross on sections, at one pairing. -/
def E (a : Pairing r) : F.obj (sec a.l) ⟶ G.obj (sec a.r₁) :=
  s.app _ _ a.rel


@[reassoc]
theorem E_nat {C : Type*} [Category* C] [Preadditive C]
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    {F G : Arc P ⥤ C}
    {r : P → P → Prop}
    (s : Cross (secs P ⋙ F) (secs P ⋙ G) r)
    {a b : Pairing r} (p : a ≤ b) :
    F.go (secLE p.1) ≫ E s b = E s a ≫ G.go (secLE p.2) :=
  s.naturality p.1 p.2 _ _

/-- Compatibility with section evaluation. -/
def Eval (x : Window r) (v : F.obj x.L ⟶ G.obj x.R) : Prop :=
  ∀ a : Pairing r, ∀ p : a ≤ x.hi,
    F.go (show sec a.l ≤ x.L from p.1) ≫ v =
    E s a ≫ G.go (show sec a.r₁ ≤ x.R from p.2)

include h g in
theorem high_exists (x : Window r) (hx : x.High o) : ∃ v, Eval s x v := by
  obtain ⟨v, hv⟩ := (h.ses_eval x.le.1 hx).desc
    (E s x.hi ≫ G.go (evalLE x.le.2)) (by
      rw [E_nat_assoc s x.le, G.go_go, g.eval_zero x.le.2, Limits.comp_zero])
  refine ⟨v, fun a p => ?_⟩
  rw [F.go_via _ (secLE p.1) (evalLE x.le.1), assoc, hv, E_nat_assoc s p, G.go_go]

include h in
theorem eval_nat {x y : Window r} (p : x ≤ y) (hx : x.High o)
    {v w} (hv : Eval s x v) (hw : Eval s y w) :
    F.go (Window.left p) ≫ w = v ≫ G.go (Window.right p) := by
  have := (h.ses_eval x.le.1 hx).epi
  rw [← cancel_epi (F.go (evalLE x.le.1)), F.go_go_assoc, hw _ p.2,
    reassoc_of% (hv x.hi le_rfl), G.go_go]

include h g hr

/-- Descend the high comparison at any window, independently of the pad. -/
theorem all_exists (x : Window r) :
    ∃ v : F.obj x.L ⟶ G.obj x.R, Eval s x v ∧
      ∀ u : Pad r, (u.push x).High o → ∀ w, Eval s (u.push x) w →
        v ≫ G.go (Window.right (u.le_push x)) =
          F.go (Window.left (u.le_push x)) ≫ w := by
  obtain ⟨t, ht, d⟩ := pad_high hr o x x
  obtain ⟨z, hz⟩ := high_exists h g s _ ht
  have := t.iso g x d
  let v := F.go (Window.left (t.le_push x)) ≫ z ≫ inv (G.go (Window.right (t.le_push x)))
  have e : v ≫ G.go (Window.right (t.le_push x)) =
          F.go (Window.left (t.le_push x)) ≫ z := by simp [v]
  refine ⟨v, fun a p => ?_, fun u hu w hw => ?_⟩
  · rw [← cancel_mono (G.go (Window.right (t.le_push x))), assoc, e,
      F.go_go_assoc, hz _ (p.trans (t.le_push x).2), assoc, G.go_go]
  · -- compare both high slots with one further up
    let y := t.push (u.push x)
    have ly : u.push x ≤ y := t.le_push _
    have ry : t.push x ≤ y := t.mono (u.le_push x)
    have := t.iso g (u.push x) (t.off_push u x d)
    obtain ⟨k, hk⟩ := high_exists h g s y (hu.mono ly)
    rw [← cancel_mono (G.go (Window.right ly)), assoc, G.go_go,
      G.go_via _ (Window.right (t.le_push x)) (Window.right ry), ← assoc, e]
    rw [assoc, assoc, ← eval_nat h s ly hu hw hk, ← eval_nat h s ry ht hz hk,
      F.go_go_assoc, F.go_go_assoc]

theorem slots_exists :
    ∃ v : ∀ x : Window r, F.obj x.L ⟶ G.obj x.R, (∀ x, Eval s x (v x)) ∧
      ∀ x y, ∀ p : x ≤ y, F.go (Window.left p) ≫ v y = v x ≫ G.go (Window.right p) := by
  choose v hv sq using all_exists h g hr s
  refine ⟨v, hv, ?_⟩
  intro x y p
  obtain ⟨u, hx, d⟩ := pad_high hr o x y
  have q := u.mono p
  have := u.iso g y d
  rw [← cancel_mono (G.go (Window.right (u.le_push y))), assoc, assoc,
    sq y u (hx.mono q) _ (hv _), G.go_go,
    G.go_via _ (Window.right (u.le_push x)) (Window.right q), ← assoc (v x),
    sq x u hx _ (hv _), assoc, ← eval_nat h s q hx (hv _) (hv _),
    F.go_go_assoc, F.go_go_assoc]

omit h g hr

/-! ## Obstructions -/

include h in
/-- For testing equality on a long slot it suffices to restrict along
the inclusion of a shorter slot and along evaluation at the top, if the
width at the midpoint is nonnegative. -/
theorem test {a b c : P} (p : a ≤ b) (q : b ≤ c) (hb : 0 ≤ mass b + o)
    {Y : C} (f g : F.obj (slot a c (p.trans q)) ⟶ Y)
    (hi : F.go (incLE p q) ≫ f = F.go (incLE p q) ≫ g)
    (he : F.go (evalLE (p.trans q)) ≫ f = F.go (evalLE (p.trans q)) ≫ g) : f = g := by
  obtain ⟨d, hd⟩ := (h.ses_slot p q).desc (f - g) (by rw [Preadditive.comp_sub, hi, sub_self])
  have := (h.ses_eval q hb).epi
  have : d = 0 := by
    rw [← cancel_epi (F.go (evalLE q)), Limits.comp_zero,
      F.go_via _ (evalLE (p.trans q)) (dropLE p q),
      assoc, hd, Preadditive.comp_sub, he, sub_self]
  rw [← sub_eq_zero, ← hd, this, Limits.comp_zero]

theorem directed {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W] [Flexible P]
    {r : P → P → Prop}
    (hr : Abundant r) (a b : Pairing r) :
    ∃ c, a ≤ c ∧ b ≤ c :=
  ⟨⟨_, _, hr.sup a.rel b.rel⟩, ⟨le_sup_left, le_sup_left⟩, ⟨le_sup_right, le_sup_right⟩⟩

include h hr in
theorem critical (a : Pairing r) :
    ∃ (b : Pairing r) (p : a ≤ b), IsIso (F.go (connLE p.1)) ∧ 0 ≤ mass b.l + o := by
  obtain ⟨u, _, w, d⟩ := cap hr o a le_rfl
  exact ⟨_, u.le_step a, h.crit_conn _ w, d⟩

include h g hr

theorem obs_exists (v : ∀ x : Window r, F.obj x.L ⟶ G.obj x.R)
    (hv : ∀ x, Eval s x (v x))
    (nat : ∀ x y, ∀ p : x ≤ y, F.go (Window.left p) ≫ v y = v x ≫ G.go (Window.right p))
    (a : Pairing r) :
    ∃ w : F.obj (obs a.l) ⟶ G.obj (obs a.r₁), ∀ x : Window r, ∀ p : x.lo ≤ a,
      F.go (show x.L ≤ obs a.l from p.1) ≫ w =
      v x ≫ G.go (show x.R ≤ obs a.r₁ from p.2) := by
  obtain ⟨b, p, is, hb⟩ := critical h hr a
  let k : Window r := ⟨a, b, p⟩
  let w := inv (F.go (connLE p.1)) ≫ v k ≫ G.go (connLE p.2)
  have e : F.go (connLE p.1) ≫ w = v k ≫ G.go (connLE p.2) := by
    dsimp only [w]
    rw [IsIso.hom_inv_id_assoc]
  refine ⟨w, fun x xa => ?_⟩
  obtain ⟨c, q, xc⟩ := directed hr b x.hi
  let y : Window r := ⟨a, c, p.trans q⟩
  have ky : k ≤ y := ⟨le_rfl, q⟩
  have xy : x ≤ y := ⟨xa, xc⟩
  have ey : F.go (connLE y.le.1) ≫ w = v y ≫ G.go (connLE y.le.2) := by
    apply test h p.1 q.1 hb
    · rw [F.go_go_assoc, e, reassoc_of% (nat _ _ ky), G.go_go]
    · rw [F.go_go_assoc, h.null, reassoc_of% (hv y y.hi le_rfl),
        G.go_go, g.null, Limits.zero_comp, Limits.comp_zero]
  rw [F.go_via _ (Window.left xy) (connLE y.le.1), assoc, ey, reassoc_of% (nat _ _ xy), G.go_go]

abbrev mkWindow {a b c d : P} {h : a ≤ b} {g : c ≤ d}
    (p : Arc.Rel r (slot a b h) (slot c d g)) : Window r :=
  ⟨⟨_, _, p.1⟩, ⟨_, _, p.2⟩, h, g⟩

def assemble (v : ∀ x : Window r, F.obj x.L ⟶ G.obj x.R)
    (w : ∀ a : Pairing r, F.obj (obs a.l) ⟶ G.obj (obs a.r₁)) :
    ∀ x y : Arc P, Arc.Rel r x y → (F.obj x ⟶ G.obj y)
  | sec a, sec b, p => s.app a b p
  | slot _ _ l, slot _ _ m, p =>
      v ⟨⟨_, _, p.1⟩, ⟨_, _, p.2⟩, l, m⟩
  | obs _, obs _, p => w ⟨_, _, p⟩

theorem exists_extension : ∃ t : Cross F G (Arc.Rel r), t.toSecs = s := by
  obtain ⟨v, hv, nv⟩ := slots_exists h g hr s
  choose w hw using obs_exists h g hr s v hv nv
  have ow {a b : Pairing r} (p : a ≤ b) :
      F.go (obsLE p.1) ≫ w b = w a ≫ G.go (obsLE p.2) := by
    obtain ⟨d, q, is, _⟩ := critical h hr a
    let x : Window r := ⟨a, d, q⟩
    rw [← cancel_epi (F.go (connLE q.1)), F.go_go_assoc, hw b x p,
      reassoc_of% (hw a x le_rfl), G.go_go]
  refine ⟨⟨assemble s v w, ?_⟩, Cross.ext fun _ _ _ => rfl⟩
  intro x x' y y' px py p q
  cases x <;> cases y <;> try exact False.elim p
  all_goals cases x' <;> cases y' <;> first | exact False.elim q | exact False.elim px | skip
  · exact E_nat s (a := ⟨_, _, p⟩) (b := ⟨_, _, q⟩) ⟨px, py⟩
  · exact hv (mkWindow q) ⟨_, _, p⟩ ⟨px, py⟩
  · change F.go px ≫ _ = _ ≫ G.go py
    rw [h.null, g.null, Limits.zero_comp, Limits.comp_zero]
  · exact nv (mkWindow p) (mkWindow q) ⟨⟨px.1, py.1⟩, px.2, py.2⟩
  · exact hw ⟨_, _, q⟩ (mkWindow p) ⟨px, py⟩
  · exact ow (a := ⟨_, _, p⟩) (b := ⟨_, _, q⟩) ⟨px, py⟩

omit h g hr

theorem Window.matched {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    {r : P → P → Prop}
    (x : Window r) : Arc.Rel r x.L x.R := ⟨x.lo.rel, x.hi.rel⟩

theorem naturality {C : Type*} [Category* C] [Preadditive C]
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    {F G : Arc P ⥤ C}
    {r : P → P → Prop}
    (s : Cross F G (Arc.Rel r)) {a b c d : Arc P}
    (ha : a ≤ c) (hb : b ≤ d) (h : Arc.Rel r a b) (h' : Arc.Rel r c d) :
    F.go ha ≫ s.app _ _ h' = s.app _ _ h ≫ G.go hb := s.naturality ha hb h h'

include h g hr

public theorem toSecs_bijective :
    Function.Bijective (Cross.toSecs (F := F) (G := G) (r := r)) := by
  refine ⟨?_, exists_extension h g hr⟩
  intro s t e
  have e₀ (a b : P) (p : r a b) : s.app (sec a) (sec b) p = t.app (sec a) (sec b) p :=
    congrArg (fun z => z.app a b p) e
  have e₁ (x : Window r) (hx : x.High o) :
      s.app _ _ x.matched = t.app _ _ x.matched := by
    have := (h.ses_eval x.le.1 hx).epi
    rw [← cancel_epi (F.go (evalLE x.le.1)),
      naturality s (evalLE _) (evalLE x.le.2) x.hi.rel,
      naturality t (evalLE _) (evalLE x.le.2) x.hi.rel, e₀]
  have e₂ (x : Window r) : s.app _ _ x.matched = t.app _ _ x.matched := by
    obtain ⟨u, hu, d⟩ := pad_high hr o x x
    have := u.iso g x d
    rw [← cancel_mono (G.go (Window.right (u.le_push x))),
      ← naturality s (Window.left (u.le_push x)) _ _ (u.push x).matched,
      ← naturality t (Window.left (u.le_push x)) _ _ (u.push x).matched, e₁ _ hu]
  apply Cross.ext
  intro a b p
  cases a <;> cases b <;> try exact False.elim p
  · exact e₀ _ _ p
  · exact e₂ (mkWindow p)
  · let a : Pairing r := ⟨_, _, p⟩
    obtain ⟨b, q, is, _⟩ := critical h hr a
    let x : Window r := ⟨a, b, q⟩
    rw [← cancel_epi (F.go (connLE q.1)),
      naturality s _ (connLE q.2) x.matched,
      naturality t _ (connLE q.2) x.matched, e₂ x]

end BSD.P3.Extend.UnaryProof

end OAI.NumberTheory.BirchSwinnertonDyer
