module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Init.Geometry

/-!
# Device for the input

With the grid in place we set local factors based on a small range of
local keys: require coherence along colors; match anchors and pins;
evaluate ternary gate across the corresponding word of the SIMD lanes.
This gives a device with the desired tensor semantics.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical

namespace Init

abbrev Role (p : Params) := Gate3 p.Lanes ⊕ Option Bool
abbrev Tag (p : Params) := Role p × p.Hi
abbrev Key (p : Params) := Tag p × p.Low

namespace Seed
variable {p : Params} {P : Type} (s : Seed p P)

def role : s.Base → Role p
  | .inl t => .inl (s.n.gate t)
  | .inr (.inl _) => .inr none
  | .inr (.inr x) => .inr (some x.1.isSome)

def side (out : Fin s.d → Msg) (pin : Msg) : Role p → Prop
  | .inl _ => True
  | .inr none => out (s.color 0) = pin
  | .inr (some true) => ∀ c c', out c = out c'
  | .inr (some false) => ∀ c, out c = ⟨p.w,0⟩

def sign (out : Fin s.d → Msg) (l : Lane p) : Role p → ℚ
  | .inl g =>
    ∏ o, g.table (g.mask (splice l o)) (fun i =>
      p.pack.symm (bitsAt _ (out (s.color i))) (o + (g.shift i).2.2))
  | .inr _ => 1

lemma sign_dig (out l r) : Dig (s.sign out l r) := by
  cases r with
  | inl g => exact Dig.prod fun _ => g.small ..
  | inr => exact .one

variable [Fintype P]

def code : ISA s.shape.Slot Unit where
  Key := Key p
  width _ _ := p.w
  gate k x y :=
    if (∀ c, x (false,c) = x (true,c)) ∧ s.side (fun c => x (false,c)) (y ()) k.1.1 then
      s.sign (fun c => x (false,c)) (k.1.2,k.2) k.1.1
    else 0
  dig _ _ _ := by split; exact s.sign_dig ..; exact .zero

def tag (x : s.shape.Cell) : Tag p := (s.role x.1,x.2.1)

def network : Device s.shape (P × p.Hi) s.code where
  g := s.grid
  w _ := p.w
  key x := (s.tag x,x.2.2)
  width _ _ := rfl
  dock i := ((), s.socket i.1.1 (i.1.2,i.2))
  dock_inj := by
    rintro ⟨⟨q,h⟩,l⟩ ⟨⟨q',h'⟩,l'⟩
    simp [socket,and_assoc]
    exact fun he a b => ⟨Sum.inl.inj (Sum.inr.inj he),a,b⟩
  dock_shift _ _ := rfl

def matchesPins (z : s.Wires) (pins : (P × p.Hi) × p.Low → Msg) :=
  ∀ q l, z.get (s.color 0,s.socket q l) = pins ((q,l.1),l.2)

variable (z : s.Wires) (pins : (P × p.Hi) × p.Low → Msg)

def passes (x : s.shape.Cell) :=
  (∀ c, z.get (c,x) = z.get (c,(s.grid.step c).symm x)) ∧
  s.side (fun c => z.get (c,x)) (s.network.ports pins x ()) (s.role x.1)

lemma ports (q l) :
    s.network.ports pins (s.socket q l) () = pins ((q,l.1),l.2) :=
  s.network.ports_dock pins ((q,l.1),l.2)

lemma passes_iff :
    (∀ x, s.passes z pins x) ↔ s.Coherent z ∧ s.matchesPins z pins := by
  constructor
  · intro h
    refine ⟨⟨fun c x => ?_,fun v b l => ?_,fun b l => ?_⟩,fun q l => ?_⟩
    · simpa using (h (s.grid.step c x)).1 c
    · exact (h (.inr (.inr (some v,b)),l)).2
    · exact (h (.inr (.inr (none,b)),l)).2
    · rw [← s.ports pins q l]
      exact (h (s.socket q l)).2
  · rintro ⟨h,m⟩ x
    refine ⟨fun c => by simpa using h.chase c ((s.grid.step c).symm x),?_⟩
    rcases x with ⟨t|(q|⟨_|v,b⟩),l⟩
    · trivial
    · exact (m q l).trans (s.ports pins q l).symm
    · exact h.idle b l
    · exact h.anchor v b l

def factor (x : s.shape.Cell) :=
  s.sign (fun c => z.get (c,x)) x.2 (s.role x.1)

lemma score (x) :
    s.network.score pins (fun i => z.get i.2) x =
      if s.passes z pins x then s.factor z x else 0 := by
  apply @ite_congr
  · rfl
  all_goals intro; rfl

lemma weight :
    s.network.weight pins z =
      if s.Coherent z ∧ s.matchesPins z pins then ∏ x, s.factor z x else 0 := by
  rw [Device.weight]
  simp_rw [s.score z]
  simp [Finset.prod_ite_zero,← s.passes_iff]

lemma factors :
    ∏ x, s.factor z x = ∏ t, ∏ l, s.factor z (s.site t l) := by
  rw [Fintype.prod_prod_type]
  change (∏ b : s.n.T ⊕ P ⊕ _, ∏ l, s.factor z (b,l)) = _
  rw [Fintype.prod_sum_type]
  refine (congrArg (_ * ·) ?_).trans (mul_one _)
  refine Finset.prod_eq_one fun b _ => Finset.prod_eq_one fun l _ => ?_
  cases b <;> rfl

variable (x : s.n.Vars)

lemma factor_site (t l) :
    s.factor (s.lift x) (s.site t l) =
      ∏ o, (s.n.gate t).atLane (fun i => x (s.n.read t i)) (splice l o) := by
  unfold factor
  rw [show s.role _ = .inl (s.n.gate t) from rfl,sign]
  simp_rw [s.lift_site]
  rfl

lemma sign_lift :
    ∏ v, s.factor (s.lift x) v = s.n.sign x := by
  rw [s.factors]
  simp_rw [s.factor_site]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Gate3.eval,← Fintype.prod_prod_type']
  exact (Equiv.prodAssoc p.Hi p.Low p.Offset).prod_comp _

def wordPins (y : p.Lanes → P → Bool) (q : (P × p.Hi) × p.Low) : Msg :=
  ⟨_,p.pins y q.1 q.2⟩

lemma matches_iff (y : p.Lanes → P → Bool) :
    s.matchesPins (s.lift x) (wordPins y) ↔ s.n.pins x = y := by
  simp only [matchesPins,wordPins,s.lift_pin]
  constructor
  · intro h
    funext ⟨i,l,o⟩ q
    have g : p.pins (s.n.pins x) (q,i) l = p.pins y (q,i) l :=
      Sigma.mk.inj_iff.mp (h q (i,l)) |>.2 |> eq_of_heq
    exact congrFun (p.pack.injective g) o
  · intro e; simp [e]

/-- Correctness for the signed tensor. -/
theorem eval (y) : s.network.eval (wordPins y) = s.n.val y := by
  rw [Device.eval,Net3.val]
  symm
  refine @Fintype.sum_of_injective ℚ _ _ ?_ _ _ s.lift s.lift_inj _ _ ?_ ?_
  · intro z hz
    rw [s.weight z]
    exact _root_.ite_eq_right (fun h => hz (s.lift_range _ h.1))
  · intro x
    rw [s.weight (s.lift x),s.sign_lift]
    simp only [matches_iff,s.lift_coherent,true_and]
    congr

end Seed

/-! ## Alphabet of SIMD gates -/

namespace Alphabet
variable (p : Params)

abbrev Mask := Option (Fin p.rHi ⊕ (Fin p.rLo ⊕ Fin p.rW))
abbrev Table := Bool → (Fin 3 → Bool) → Option Bool
abbrev RecordType := Table × (Fin 3 → p.Lanes) × Mask p

def digit : Option Bool → ℚ
  | none => 0
  | some false => 1
  | some true => -1

lemma digit_ok (i) : Dig (digit i) := by
  rcases i with _|(_|_) <;> simp [digit]

def decode (x : RecordType p) : Gate3 p.Lanes where
  table b v := digit (x.1 b v)
  small _ _ := digit_ok _
  shift := x.2.1
  mask := Lanes3.mask x.2.2
  allowed := ⟨_,rfl⟩

set_option synthInstance.maxSize 200
lemma surj : Function.Surjective (decode p) := by
  rintro ⟨t,h,s,m,allowed⟩
  obtain ⟨i,rfl⟩ := allowed
  have encode (b v) : ∃ x, digit x = t b v := by
    rcases h b v with g|g|g
    · exact ⟨none,g.symm⟩
    · exact ⟨some false,g.symm⟩
    · exact ⟨some true,g.symm⟩
  choose table ht using encode
  exact ⟨(table,s,i), Gate3.mk.injEq .. |>.mpr ⟨funext fun b => funext (ht b),rfl,rfl⟩⟩

lemma finite : Finite (Gate3 p.Lanes) :=
  Finite.of_surjective _ (surj p)

lemma card : Nat.card (Gate3 p.Lanes) ≤
    3^16 * (p.H^3 * (p.rHi + (p.rLo + p.rW) + 1)) := by
  refine (Nat.card_le_card_of_surjective _ (surj p)).trans ?_
  have l : Nat.card p.Lanes = p.H :=
    (Nat.card_eq_fintype_card).trans p.card_lanes
  have t : Nat.card Table = 3^16 := by
    simp [Table,Nat.card_eq_fintype_card]
  have m : Nat.card (Mask p) = p.rHi + (p.rLo + p.rW) + 1 := by
    simp [Mask,Nat.card_eq_fintype_card]
  rw [Nat.card_prod, Nat.card_prod,t,m,Nat.card_fun,Nat.card_fin,l]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Init.Alphabet
