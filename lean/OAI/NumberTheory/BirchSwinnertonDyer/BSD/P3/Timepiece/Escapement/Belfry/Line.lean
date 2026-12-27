module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Belfry.Pack


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Belfry
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat
open QSlot RefinesPole
open scoped Cut

variable {I : Type} [Fintype I] [LinearOrder I]
variable {P : Type} [AddCommGroup P] [Lattice P]
  [IsOrderedAddMonoid P] [Mass P ℝ] [Apart P] [Controls P]
  [HasOrdinary P] [RefinesPole P] [PoleSite P]
variable {C : Type*} [Category* C] [Abelian C]
  [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]

local notation "T" => Twist I P Seam
variable {X : Sh I (Twist I P Seam) C} {ps qs : List (Cut (Twist I P Seam))}

-- uniform frame and geometry assumptions

/-- In addition to the ordinary frame axioms, we ask for sharpness at
the exact line threshold. -/
structure Tuned (X : Sh I T C) : Prop where
  deck : Grid.Deck X
  critical : ∀ {vs ps}, Rack vs ps → ∀ {i}, Hole vs i →
    ∀ {D : T} {p : Cut P}, D.width i = mass p.val → IsIso (pluck X D ps i p)

structure Line (X : Sh I T C) (i : I) (G : Set (Place ℚ)) (b : Cut ℝ) (U : Type*) (V : C) where
  vs : List I
  ps : List (Cut T)
  rack : Rack vs ps
  hole : Hole vs i
  d : U → T
  ear : ∀ (u : U) (v : G), Sec X (d u) (pin i (pinCut P v b) ps) ≅ V
  coax : ∀ {u u'} (l : d u ≤ d u') (v : G),
    turn X _ l ≫ (ear u' v).hom = (ear u v).hom

variable {i : I} {G : Set (Place ℚ)} {b : Cut ℝ} {U : Type*} {V : C}

variable {D E : Twist I P Seam}

lemma turn_eq {I : Type} [Fintype I] [LinearOrder I]
    {P : Type} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Mass P ℝ] [Apart P] [Controls P]
    [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {C : Type*} [Category* C] [Abelian C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {D E : Twist I P Seam}
    (X : Sh I (Twist I P Seam) C) (ps) (l : D ≤ E) :
    turn X ps l = (Γ (QSlot X ps)).map (homOfLE l) :=
  Folio.Sends.res_of_deg _

lemma pluck_eq (X : Sh I T C) (D ps i p) :
    pluck X D ps i p = (Γmap (π (QSlot X ps) [unaryCut i p])).app D := by
  unfold pluck pin
  rw [post_grid, gridRes_cons]

@[reassoc]
lemma turn_pluck (X : Sh I T C) (ps) (l : D ≤ E) (i p) :
    turn X ps l ≫ pluck X E ps i p = pluck X D ps i p ≫ turn X _ l := by
  simp only [turn, pluck, post, flow]

namespace Line
variable (L : Line X i G b U V)

abbrev loose (u) := Sec X (L.d u) L.ps
abbrev width (u) := (L.d u).width i

def hear (u) (v : G) : L.loose u ⟶ V :=
  pluck X (L.d u) L.ps i (pinCut P v b) ≫ (L.ear u v).hom

@[reassoc]
lemma turn_hear {u u'} (l : L.d u ≤ L.d u') (v : G) :
    turn X _ l ≫ L.hear u' v = L.hear u v := by
  rw [hear, hear, turn_pluck_assoc, L.coax]

lemma hear_iso {C : Type*} [Category* C] [Abelian C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I T C}
    {i : I} {G : Set (Place ℚ)} {b : Cut ℝ} {U : Type*} {V : C}
    (L : Line X i G b U V)
    (A : Tuned X) {u} (h : L.width u = b.val) (v : G) :
    IsIso (L.hear u v) := by
  have := A.critical L.rack L.hole (h.trans (mass_pinCut P v b).symm)
  unfold hear; infer_instance

lemma ext_hear (A : Grid.Deck X) (g : G.Infinite) (bpos : 0 < b.val)
    {M : C} {u} {x y : M ⟶ L.loose u} (e : ∀ v, x ≫ L.hear u v = y ≫ L.hear u v) :
    x = y := by
  refine L.rack.hear A L.hole.free g bpos fun v => ?_
  rw [← cancel_mono (L.ear u v).hom, Category.assoc, Category.assoc]
  exact e v

/-- Transfer test. -/
def play (A : Tuned X) {u} (h : L.width u = b.val) (v w : G) : End V :=
  have := L.hear_iso A h v
  inv (L.hear u v) ≫ L.hear u w

@[reassoc]
lemma hear_play (A : Tuned X) {u} (h : L.width u = b.val) (v w : G) :
    L.hear u v ≫ L.play A h v w = L.hear u w :=
  have := L.hear_iso A h v
  IsIso.hom_inv_id_assoc _ _

/-- Freedom to vary on a dry place. -/
def Varied (a : Place ℚ) : Prop :=
  ∀ u (x : ℝ), 0 ≤ L.width u + x →
    ∃ v, L.d v = L.d u + Twist.unary i (ordinary P (x • Pole.atBase a))

end Line

variable {p q : Cut P} {vs : List I}

def Step (i : I) (p : Cut P) (D E : T) : Prop :=
  D + (unaryCut i p).val = E

namespace Step
variable (h : Step i p D E)
include h

omit h in
lemma le {I : Type} [Fintype I] [LinearOrder I]
    {P : Type} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Mass P ℝ] [Apart P] [Controls P]
    [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {i : I}
    {D E : Twist I P Seam}
    {p : Cut P}
    (h : Step i p D E)
    : D ≤ E := by
  rw [← h]
  exact le_add_of_nonneg_right (unaryCut i p).property

omit h in
lemma width {I : Type} [Fintype I] [LinearOrder I]
    {P : Type} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Mass P ℝ] [Apart P] [Controls P]
    [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {i : I}
    {D E : Twist I P Seam}
    {p : Cut P}
    (h : Step i p D E)
    : E.width i = D.width i + mass p.val := by
  rw [← h]; simp

lemma invert (A : Grid.Deck X) (a : apart p.val q.val) (ps) :
    IsIso (turn X (pin i q ps) h.le) := by
  have u : UnitCut (QSlot X (pin i q ps)) (unaryCut i p) :=
    A.unit_apart a (killed X List.mem_cons_self)
  rw [turn_eq]
  exact (u.map (sections I C)).map_iso _ h

variable (A : Grid.Deck X) (R : Rack vs ps) (hi : i ∉ vs)
include hi R A

lemma exact_turn :
    ExactPair (turn X ps h.le) (pluck X E ps i p) ∧ Mono (turn X ps h.le) := by
  have e : D = E - (unaryCut i p).val := eq_sub_iff_add_eq.mpr h
  subst D
  rw [turn_eq, pluck_eq]
  have r := ((R.add hi p).regular A).head
  exact ⟨r.exact_sections E, r.sections E⟩

lemma lift {M : C} (x : M ⟶ Sec X E ps) (hx : x ≫ pluck X E ps i p = 0) :
    ∃ y, y ≫ turn X ps h.le = x :=
  have := (h.exact_turn A R hi).2
  ⟨_, (h.exact_turn A R hi).1.lift_f x hx⟩

end Step

namespace Line

variable (L : Line X i G b U V)

/-- Image of sections in gate coordinates (on generalized elements). -/
def image (u : U) (M : C) : AddSubgroup (G → (M ⟶ V)) where
  carrier := {x | ∃ z, ∀ v, z ≫ L.hear u v = x v}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨a, e⟩ ⟨b, f⟩
    exact ⟨a + b, by simp [e, f]⟩
  neg_mem' := by
    rintro x ⟨a, e⟩
    exact ⟨-a, by simp [e]⟩

variable {M : C} {s u t r : U}

lemma image_mono (l : L.d u ≤ L.d t) : L.image u M ≤ L.image t M := by
  rintro x ⟨z, e⟩
  exact ⟨z ≫ turn X _ l, fun v => by rw [Category.assoc, L.turn_hear, e]⟩

lemma image_crit (A : Tuned X) (h : L.width u = b.val)
    (v : G) (x : G → (M ⟶ V)) :
    x ∈ L.image u M ↔ ∀ w, x v ≫ L.play A h v w = x w := by
  constructor
  · rintro ⟨z, e⟩ w; rw [← e, Category.assoc, L.hear_play, e]
  · have := L.hear_iso A h v
    exact fun e => ⟨x v ≫ inv (L.hear u v), fun w => (Category.assoc ..).trans (e w)⟩

lemma image_inf (A : Grid.Deck X) (g : G.Infinite) (bpos : 0 < b.val)
    (ls : Step i p (L.d u) (L.d s)) (lt : Step i q (L.d u) (L.d t))
    (lr : Step i q (L.d s) (L.d r)) (a : apart q.val p.val) :
    L.image u M = L.image s M ⊓ L.image t M := by
  refine le_antisymm (le_inf (L.image_mono ls.le) (L.image_mono lt.le)) ?_
  rintro x ⟨⟨y, e⟩, ⟨z, f⟩⟩
  have lr' : Step i p (L.d t) (L.d r) := by
    unfold Step; rw [← lr, ← ls, ← lt, add_right_comm]
  have h : y ≫ turn X _ lr.le = z ≫ turn X _ lr'.le := by
    apply L.ext_hear A g bpos
    intro v
    rw [Category.assoc, Category.assoc, L.turn_hear, L.turn_hear, e, f]
  have := lr.invert A a L.ps
  have w : y ≫ pluck X _ _ i p = 0 := by
    rw [← cancel_mono (turn X _ lr.le), zero_comp, Category.assoc,
      ← turn_pluck, ← Category.assoc, h, Category.assoc,
      (lr'.exact_turn A L.rack L.hole.free).1.zero, comp_zero]
  obtain ⟨y', e'⟩ := ls.lift A L.rack L.hole.free y w
  exact ⟨y', fun v => by rw [← L.turn_hear ls.le, ← Category.assoc, e', e]⟩

lemma image_sup (A : Tuned X)
    (ls : Step i q (L.d s) (L.d u)) (lt : Step i p (L.d t) (L.d u))
    (a : apart q.val p.val) (h : L.width s = mass p.val) :
    L.image u M = L.image s M ⊔ L.image t M := by
  refine le_antisymm ?_ (sup_le (L.image_mono ls.le) (L.image_mono lt.le))
  rintro x ⟨z, e⟩
  let f := pluck X (L.d u) L.ps i p
  have : IsIso (turn X _ ls.le ≫ f) := by
    unfold f; rw [turn_pluck]
    have := ls.invert A.deck a L.ps
    have := A.critical L.rack L.hole h
    infer_instance
  let y := z ≫ f ≫ inv (turn X _ ls.le ≫ f)
  have w : (z - y ≫ turn X _ ls.le) ≫ f = 0 := by
    unfold y
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id, sub_self]
  obtain ⟨y', e'⟩ := lt.lift A.deck L.rack L.hole.free _ w
  refine AddSubgroup.mem_sup.mpr ⟨_, ⟨y, fun _ => rfl⟩, _, ⟨y', fun _ => rfl⟩, ?_⟩
  funext v
  change y ≫ L.hear s v + y' ≫ L.hear t v = _
  rw [← L.turn_hear lt.le, ← Category.assoc, e', Preadditive.sub_comp, e,
    Category.assoc y, L.turn_hear, add_sub_cancel]

variable {L} {a c : Place ℚ}

lemma Varied.up {C : Type*} [Category* C] [Abelian C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I T C}
    {i : I} {G : Set (Place ℚ)} {b : Cut ℝ} {U : Type*} {V : C}
    {L : Line X i G b U V} {a : Place ℚ}
    (ha : L.Varied a) (u : U) (d : Cut ℝ) (h : 0 ≤ L.width u + d.val) :
    ∃ v, Step i (pinCut P a d) (L.d u) (L.d v) ∧ L.width v = L.width u + d.val := by
  obtain ⟨v, e⟩ := ha u _ h
  have s : Step i (pinCut P a d) (L.d u) (L.d v) := e.symm
  exact ⟨v, s, s.width.trans (by rw [mass_pinCut])⟩

lemma Varied.down {C : Type*} [Category* C] [Abelian C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I T C}
    {i : I} {G : Set (Place ℚ)} {b : Cut ℝ} {U : Type*} {V : C}
    {L : Line X i G b U V} {a : Place ℚ}
    (ha : L.Varied a) (u : U) (d : Cut ℝ) (h : d.val ≤ L.width u) :
    ∃ v, Step i (pinCut P a d) (L.d v) (L.d u) ∧ L.width v = L.width u - d.val := by
  obtain ⟨v, e⟩ := ha u (-d.val) (by linarith)
  have s : Step i (pinCut P a d) (L.d v) (L.d u) := by
    rw [neg_smul, map_neg, Twist.unary_neg] at e
    exact (congrArg (· + _) e).trans (neg_add_cancel_right ..)
  exact ⟨v, s, eq_sub_iff_add_eq.mpr (by simpa using s.width.symm)⟩

variable (L)
variable {Y : Sh I (Twist I P Seam) C} {V' : C} (R : Line Y i G b U V')

/-- Extension by line tests. The two lines use the same parameter set and
must have aligned widths and steps, as happens when one is obtained
from the other by a fixed shift on a spectator axis. -/
theorem extend (A : Tuned X) (B : Tuned Y) (g : G.Infinite) (bpos : 0 < b.val)
    (ha : L.Varied a) (hc : L.Varied c) (ne : c ≠ a)
    (eq : ∀ u, R.width u = L.width u)
    (step : ∀ {s u p}, Step i p (L.d s) (L.d u) → Step i p (R.d s) (R.d u))
    (f : V ⟶ V') (comm : ∀ u (h : L.width u = b.val) v w,
      L.play A h v w ≫ f = f ≫ R.play B ((eq u).trans h) v w)
    (u : U) :
    ∃ z : L.loose u ⟶ R.loose u, ∀ v, z ≫ R.hear u v = L.hear u v ≫ f := by
  suffices ∀ (M : C) s (x : G → (M ⟶ V)), x ∈ L.image s M →
      (fun v => x v ≫ f) ∈ R.image s M from this _ u _ ⟨𝟙 _, fun _ => Category.id_comp _⟩
  intro M
  let Good s := ∀ x, x ∈ L.image s M → (fun v => x v ≫ f) ∈ R.image s M
  have crit s (h : L.width s = b.val) : Good s := by
    intro x hx
    obtain ⟨v⟩ := g.nonempty.to_subtype
    rw [L.image_crit A h v] at hx
    rw [R.image_crit B ((eq s).trans h) v]
    intro w
    rw [Category.assoc, ← comm _ h, ← Category.assoc, hx]
  have low u (h : L.width u ≤ b.val) : Good u := by
    let d : Cut ℝ := ⟨b.val - L.width u, sub_nonneg.mpr h⟩
    have d' : L.width u + d.val = b.val := add_sub_cancel ..
    obtain ⟨s, ls, ws⟩ := ha.up u d (bpos.le.trans d'.ge)
    obtain ⟨t, lt, wt⟩ := hc.up u d (by rw [d']; exact bpos.le)
    obtain ⟨r, lr, -⟩ := hc.up s d (by rw [ws, d']; exact add_nonneg bpos.le d.2)
    intro x hx
    rw [R.image_inf B.deck g bpos (step ls) (step lt) (step lr) (apart_pinCut P ne d d)]
    exact ⟨crit _ (ws.trans d') _ (L.image_mono ls.le hx),
      crit _ (wt.trans d') _ (L.image_mono lt.le hx)⟩
  intro u
  obtain ⟨n, ln⟩ : ∃ n : ℕ, L.width u ≤ n * (b.val / 2) :=
    ⟨_, (div_le_iff₀ (half_pos bpos)).mp (Nat.le_ceil _)⟩
  change Good u
  induction n generalizing u with
  | zero => exact low u (by push_cast at ln; linarith)
  | succ n ih =>
    rcases le_or_gt (L.width u) b.val with h | h
    · exact low u h
    let d : Cut ℝ := ⟨L.width u / 2, by linarith⟩
    have d' : L.width u - d.val = d.val := by rw [show d.val = L.width u / 2 from rfl]; ring
    have l : d.val ≤ L.width u := by linarith
    have l' : L.width u - d.val ≤ n * (b.val / 2) := by
      push_cast at ln; linarith
    obtain ⟨s, ls, ws⟩ := hc.down u d l
    obtain ⟨t, lt, wt⟩ := ha.down u d l
    intro x hx
    rw [L.image_sup A ls lt (apart_pinCut P ne d d) (by rw [ws, d', mass_pinCut])] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp hx
    have e := (R.image u M).add_mem
      (R.image_mono (step ls).le (ih s (ws.le.trans l') y hy))
      (R.image_mono (step lt).le (ih t (wt.le.trans l') z hz))
    simpa [Pi.add_def] using e

end Line

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Belfry
