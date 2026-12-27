module
public import OAI.NumberTheory.BirchSwinnertonDyer.ABasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.TFKind

/-! Convenience API for costs of moving some legs, for both
prices and geometric tensor functionals. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.H BSD.Flat

variable {E Q I J K L : Type}

namespace BSD.Flat.Box

@[expose] def indexEquivOn (b : Box Q) [Nonempty b.I] {s : Finset Q} (hs : b.On s) :
    b.I ≃ (∀ q : s, b.alphabet q) :=
  Equiv.ofBijective (fun i q => b.coord q i) ⟨Format.On.inject hs, b.fmt.surject s.finite_toSet⟩

@[simp] theorem indexEquivOn_apply (b : Box Q) [Nonempty b.I] {s : Finset Q}
    (hs : b.On s) (i q) :
    b.indexEquivOn hs i q = b.coord q i := rfl

theorem card_on (b : Box Q) [Nonempty b.I] {s : Finset Q} (hs : b.On s) :
    Nat.card b.I = ∏ q : s, Nat.card (b.alphabet q) := by
  rw [Nat.card_congr (b.indexEquivOn hs), Nat.card_pi]

theorem sum_rate (b : Box Q) {s : Finset Q} (hs : b.On s) :
    ∑ q ∈ s, b.rate q = Real.log (Nat.card b.I) := by
  cases isEmpty_or_nonempty b.I
  · have inst q : IsEmpty (b.alphabet q) := ⟨fun x => isEmptyElim (b.fmt.coord_surjective q x).choose⟩
    simp [rate]
  have inst q : Nonempty (b.alphabet q) := ⟨b.coord q (Classical.ofNonempty)⟩
  rw [← Finset.sum_attach, Finset.attach_eq_univ, b.card_on hs, Nat.cast_prod, Real.log_prod]
  · rfl
  · intro q _; exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'

end BSD.Flat.Box

namespace BSD.Ad

variable [PseudoMetricSpace E]

/-- Data witnessing a bound on the cost to move from f to g, via a
family of labels readable locally, charged distance times log-size.
Compose with `prod` or `pi` to get composite travel plans. -/
structure Travel (f g : Format E I) (r : ℝ) where
  L : Type
  [finite : Finite L]
  x : L → E
  y : L → E
  A : L → Type
  [finiteA : ∀ l, Finite (A l)]
  a : I → ∀ l, A l
  inj : Function.Injective a
  fx : f.Morph (Format.legs x) a
  gy : g.Morph (Format.legs y) a
  le : ∑ᶠ l, dist (x l) (y l) * Real.log (Nat.card (A l)) ≤ r

namespace Travel

attribute [instance] finite finiteA

variable {f g : Format E I} {r s : ℝ}

def mono (u : Travel f g r) (h : r ≤ s) : Travel f g s :=
  { u with le := u.le.trans h }

def symm (u : Travel f g r) : Travel g f r where
  L := u.L
  x := u.y
  y := u.x
  A := u.A
  a := u.a
  inj := u.inj
  fx := u.gy
  gy := u.fx
  le := by simpa only [fun l => dist_comm (u.x l) (u.y l)] using u.le

def prod {h k : Format E J} (u : Travel f g r) (v : Travel h k s) :
    Travel (f.prod h) (g.prod k) (r + s) where
  L := u.L ⊕ v.L
  x := Sum.elim u.x v.x
  y := Sum.elim u.y v.y
  A := Sum.elim u.A v.A
  finiteA := by
    rintro (l|l)
    · exact u.finiteA l
    · exact v.finiteA l
  a z := Sum.rec (u.a z.1) (v.a z.2)
  inj _ _ e := Prod.ext (u.inj (funext fun l => congrFun e (.inl l)))
    (v.inj (funext fun l => congrFun e (.inr l)))
  fx _ _ _ h := Sum.rec (u.fx h.1) (v.fx h.2)
  gy _ _ _ h := Sum.rec (u.gy h.1) (v.gy h.2)
  le := by
    let := Fintype.ofFinite u.L
    let := Fintype.ofFinite v.L
    rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
    simpa only [finsum_eq_sum_of_fintype] using! add_le_add u.le v.le

def pi [Finite L] {B : L → Type} {h k : ∀ l, Format E (B l)} {t : L → ℝ}
    (u : ∀ l, Travel (h l) (k l) (t l)) :
    Travel (Format.pi h) (Format.pi k) (∑ᶠ l, t l) where
  L := Σ l, (u l).L
  x l := (u l.1).x l.2
  y l := (u l.1).y l.2
  A l := (u l.1).A l.2
  a z l := (u l.1).a (z l.1) l.2
  inj _ _ e := funext fun l => (u l).inj (funext fun i => congrFun e ⟨l,i⟩)
  fx _ _ _ h l := (u l.1).fx (h l.1) l.2
  gy _ _ _ h l := (u l.1).gy (h l.1) l.2
  le := by
    let := Fintype.ofFinite L
    let : ∀ l, Fintype (u l).L := fun _ => Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype, Fintype.sum_sigma, finsum_eq_sum_of_fintype]
    exact Finset.sum_le_sum fun l _ => by simpa [finsum_eq_sum_of_fintype] using (u l).le

def leg (p q : E) (I : Type) [Finite I] :
    Travel (Format.leg p I) (Format.leg q I) (dist p q * Real.log (Nat.card I)) where
  L := Unit
  x _ := p
  y _ := q
  A _ := I
  a i _ := i
  inj _ _ e := congrFun e ()
  fx _ _ _ h _ := h
  gy _ _ _ h _ := h
  le := by simp [finsum_eq_sum_of_fintype]

def push (b : Box Q) {s : Finset Q} (hs : b.On s) (x y : Q → E) :
    Travel (b.fmt.map x) (b.fmt.map y)
      (∑ q ∈ s, dist (x q) (y q) * b.rate q) where
  L := s
  x q := x q
  y q := y q
  A q := b.alphabet q
  a i q := b.coord q i
  inj := Format.On.inject hs
  fx := b.coord_morph s x
  gy := b.coord_morph s y
  le := by
    rw [← Finset.sum_attach, Finset.attach_eq_univ, finsum_eq_sum_of_fintype]
    exact le_rfl

def push_le (b : Box Q) {s : Finset Q} (hs : b.On s) {x y : Q → E}
    (h : ∀ q ∈ s, dist (x q) (y q) ≤ r) :
    Travel (b.fmt.map x) (b.fmt.map y) (r * Real.log (Nat.card b.I)) :=
  (push b hs x y).mono (by
    rw [← b.sum_rate hs, Finset.mul_sum]
    exact Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (h q hq) (b.rate_nonneg q))

def refl [Finite I] (f : Format E I) : Travel f f 0 := by
  have u := push (Box.of f) (Box.on_support _) id id
  simpa only [Format.map_id, dist_self, zero_mul, Finset.sum_const_zero] using! u

def prodRight [Finite J] (u : Travel f g r) (h : Format E J) :
    Travel (f.prod h) (g.prod h) r :=
  (u.prod (refl h)).mono (add_zero _).le

def prodLeft [Finite J] (u : Travel f g r) (h : Format E J) :
    Travel (h.prod f) (h.prod g) r :=
  ((refl h).prod u).mono (zero_add _).le

theorem nonneg (u : Travel f g r) : 0 ≤ r := by
  let := Fintype.ofFinite u.L
  apply le_trans _ u.le
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg dist_nonneg (log_card_nonneg _)

end Travel
end BSD.Ad

open BSD.Ad

variable [PseudoMetricSpace E] [Finite I] {f g : Format E I} {r lam : ℝ}

namespace BSD.Ad.Price

variable (P : Price E lam)

theorem travel (u : Travel f g r) (x : I → ℂ) :
    P (Ten.of g x) ≤ P (Ten.of f x) + r :=
  (P.teleport u.a u.inj u.fx u.gy x).trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr u.le))

theorem real_travel (u : Travel f g r) (x : I → ℂ) :
    P.real (Ten.of g x) ≤ P.real (Ten.of f x) + r :=
  (P.real_teleport u.a u.inj u.fx u.gy x).trans (add_le_add le_rfl u.le)

theorem real_move_leg (b : Box E) (p q : E) (x : I × b.I → ℂ) :
    P.real (((Box.leg q I).prod b).tensor x) ≤
    P.real (((Box.leg p I).prod b).tensor x) + dist p q * Real.log (Nat.card I) :=
  P.real_travel ((Travel.leg p q I).prodRight b.fmt) x

end BSD.Ad.Price

namespace BSD.Flat.TF.Realizes

variable [Field K] {P : TF E K} (h : P.Realizes)

include h

theorem travel (u : Travel f g r) (x : I → K) :
    P (Ten.of g x) ≤ P (Ten.of f x) + r := by
  have := P.teleport u.a u.inj u.fx u.gy x
  simp only [h _ _] at this
  exact this.trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr u.le))

theorem real_travel (u : Travel f g r) (x : I → K) :
    P.real (Ten.of g x) ≤ P.real (Ten.of f x) + r := by
  have := P.real_teleport u.a u.inj u.fx u.gy x
  simp only [h _ _] at this
  exact this.trans (add_le_add le_rfl u.le)

theorem real_move_leg (b : Box E) (p q : E) (x : I × b.I → K) :
    P.real (((Box.leg q I).prod b).tensor x) ≤
    P.real (((Box.leg p I).prod b).tensor x) + Dist.dist p q * Real.log (Nat.card I) :=
  h.real_travel ((Travel.leg p q I).prodRight b.fmt) x

end BSD.Flat.TF.Realizes

end OAI.NumberTheory.BirchSwinnertonDyer
