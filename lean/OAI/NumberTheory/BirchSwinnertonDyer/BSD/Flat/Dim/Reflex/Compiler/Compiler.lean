module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Relay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Identity

/-!
Compiler choices.

Input plate, old rail assignment. Profile each task (descriptor and marks),
then balance via round-robin per profile. Park tasks (hence descriptors)
in slots, relocate active rail pins to workers needing them and set new
assignment. Paint spots on packets carrying shared data, then patch cables.

This file the definitions + some direct consequences of allocation specs.
Separate:
* Capacity proof
* Execution correctness (exact contraction identity)
* Planner costs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Compiler

open Plate Fintype Function
open scoped Classical
set_option synthInstance.maxSize 8192

abbrev BoardPlate (p : Params) (A V : Type) := Plate p A V p.StaticQ
abbrev Target (p : Params) (V : Type) := V ⊕ p.StaticQ
abbrev Ref (p : Params) (V : Type) := Option (Target p V)
abbrev Use (p : Params) (A : Type) := A × p.Port

/-- Colors/classes of port references: `none` for all-zero;
`some none` for low volume; `some (some e)` for an active rail. -/
abbrev Kind (p : Params) := Option (Option p.EndPt)

abbrev Profile (p : Params) := Desc p × (p.Port → Kind p)

variable {p : Params} {A V : Type}

def width (m : BoardPlate p A V) : Ref p V → ℕ
  | none => 0
  | some (.inl v) => m.width v
  | some (.inr _) => p.Q

def pin : Ref p V → Option p.StaticQ
  | some (.inr i) => some i
  | _ => none

def rail : p.StaticQ → Option p.EndPt
  | (.inl (e,_,_),_) => some e
  | _ => none


def high : Target p V → Option p.EndPt
  | .inl _ => none
  | .inr i => rail i

def label (y : p.Assign) : p.StaticQ → p.Label
  | (.inl (e,u,s),h) => p.assignLabel y e (u,s,h)
  | _ => fun _ ↦ true

def live (y : p.Assign) : Ref p V → Ref p V
  | some (.inr i) => if label y i none then some (.inr i) else none
  | r => r

def kind (y : p.Assign) (r : Ref p V) : Kind p := (live y r).map high

def cut (n a : ℕ) : Fin (2^n) := ⟨a % _, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

variable (m : BoardPlate p A V) (y : p.Assign)

def desc (a : A) : Desc p :=
  (true,cut _ (m.header a),fun i ↦
    ((pin (m.ref a i)).isSome, cut _ (width m (m.ref a i)), cut _ (m.total a i), p.lane (m.shift a i)))

def profile (a : A) : Profile p := (desc m a,fun i ↦ kind y (m.ref a i))

/-- Number of payload pages. -/
def data (d : Desc p) := ∑ i, d.space i

/-- Any level (from descriptor alone) with adequate but not excessive capacity. -/
def Scope (d : Desc p) (l : Level p) : Prop :=
  data d ≤ capacity p l ∧ capacity p l ≤ reserve p + 2*data d

def select (d : Desc p) : Level p :=
  if h : ∃ l, Scope d l then h.choose else ⟨0,Nat.zero_lt_succ _⟩


variable [Fintype A]

def home := rota (Relay.tpos p) (profile m y)

def desire (a : A) : Option (p.Worker × Level p) :=
  some (home m y a,select (desc m a))

def region (s : Place p) := (s.1,s.2.1)

/-- Instructions parked in slots. -/
def install := Alloc.get (desire m y) region

def layout : Layout p := fun s ↦ (install m y s).elim (Desc.idle p) (desc m)

def refAt (s : Place p) (i : p.Port) : Ref p V := (install m y s).bind fun a ↦ m.ref a i

abbrev Door (p : Params) := p.EndPt × p.RailQ

def group (d : Door p) := (d.1,d.2.1)

def request (w : Use p A) : Option (p.EndPt × p.Worker) :=
  (kind y (m.ref w.1 w.2)).join.map (fun e ↦ (e,home m y w.1))

def route := Alloc.get (request m y) group

/-- Rail socket gets this (old) pin. -/
def feeder (d : Door p) : Option p.StaticQ :=
  (route m y d).bind (fun w ↦ pin (m.ref w.1 w.2))

def source (u : p.Worker) : Jack p → Option p.StaticQ
  | .inl (e,s) => feeder m y (e,u,s)
  | .inr j => some (jackPin u (.inr j))

def issued (d : Door p) := (feeder m y d).elim (fun _ ↦ false) (label y)

def reroute : p.Assign := fun (e,j,b) ↦ issued m y (e,j) b

/-! ### Painting and patching -/

/-- Record field in a name: metadata or payload index. -/
abbrev Loc (p : Params) := MetaBit p ⊕ Fin (p.wordMax+1)


abbrev Name (p : Params) (V : Type) := Target p V × Loc p

def part (j : ℕ) : Loc p := .inr ⟨min j _, Nat.lt_succ_of_le (min_le_right ..)⟩

def entryData (d : Desc p) (j : ℕ) : Option (p.Port × Loc p) :=
  (locate d.space j).map fun i ↦ (i,part (j - start d.space i))

def entry (d : Desc p) {b} : Page p b → Option (p.Port × Loc p)
  | .inl (i,k) => if d.fixed i then none else some (i,.inl k)
  | .inr j => entryData d j

def name : Here p → Option (Name p V)
  | (u,.inl (j,w)) => (source m y u j).map fun i ↦ (.inr i,part w)
  | (u,.inr ⟨s,r⟩) =>
    (entry (layout m y (u,s)) r).bind fun a ↦
      (live y (refAt m y (u,s) a.1)).map fun t ↦ (t,a.2)

def mark (o : Option (Name p V)) :=
  if o.any (fun t ↦ (high t.1).isSome) then none else o

def key (i : Here p) := mark (name m y i)

def paint (pal : Palette p (Name p V)) : Paint p :=
  fun i ↦ (name m y i).elim 0 pal.val

def patch (pal : Palette p (Name p V)) : Patch p :=
  Relay.patch (key m y) pal.val


/-! ### Consequences of capacity and allocation -/

structure Fields (p : Params) : Prop where
  pin : p.w ≤ p.wordMax
  bits : p.q * p.wordMax < 2 ^ p.sbits
  stat : p.q * p.statMax < 2 ^ p.sbits

/-- Capacity conditions for correctness. -/
structure Sound : Prop where
  park : Alloc.Fits (desire m y) region
  send : Alloc.Fits (request m y) group
  feasible : Feasible (layout m y)
  light : Relay.Light (key m y)

variable {m y}

lemma Fields.word (g : Fields p) : p.wordMax < 2 ^ p.sbits :=
  (Nat.le_mul_of_pos_left _ (q_pos p)).trans_lt g.bits

lemma Fields.wide (g : Fields p) (h : m.Valid) (r) : width m r ≤ p.q * p.wordMax := by
  rcases r with _ | (v|i)
  · exact Nat.zero_le _
  · exact h.width _
  · exact Nat.mul_le_mul_left _ g.pin

lemma Fields.width_eq (g : Fields p) (h : m.Valid) (a i) :
    (desc m a).width i = width m (m.ref a i) :=
  Nat.mod_eq_of_lt ((g.wide h _).trans_lt g.bits)

lemma Fields.layoutW (g : Fields p) (h : m.Valid) (y) (s i) :
    (layout m y s).width i = width m (refAt m y s i) := by
  unfold layout refAt
  cases install m y s
  · rfl
  · exact g.width_eq h _ _

lemma layoutF (m : BoardPlate p A V) (y) (s i) :
    (layout m y s).fixed i = (pin (refAt m y s i)).isSome := by
  unfold layout refAt
  cases install m y s <;> rfl


lemma Sound.cover (h : Sound m y) (a) : ∃ s, install m y s = some a :=
  h.park.cover rfl

lemma installed {s a} (e : install m y s = some a) :
    (home m y a,select (desc m a)) = region s :=
  Option.some.inj (Alloc.get_bin (desire m y) _ e)

lemma Sound.ref_v (h : Sound m y) (ok : m.Valid) (v) :
    ∃ s i, refAt m y s i = some (.inl v) := by
  obtain ⟨a,i,e⟩ := ok.has_var v
  obtain ⟨s,t⟩ := h.cover a
  exact ⟨s,i,by rw [refAt,t]; exact e⟩

lemma Sound.reliable (h : Sound m y) (pal) :
    Reliable (key m y) (paint m y pal) (patch m y pal) := by
  apply Relay.reliable _ _ _ _ h.light
  intro i k e
  unfold key mark at e
  split at e
  · cases e
  · rw [paint,e]
    rfl

/-! ### Routed rails -/

lemma pin_eq (r : Ref p V) (i) : pin r = some i ↔ r = some (.inr i) := by
  rcases r with _|(_|_) <;> simp [pin]

lemma feeder_spec {d i} (e : feeder m y d = some i) :
    rail i = some d.1 ∧ label y i none = true ∧
    ∃ w, route m y d = some w ∧ m.ref w.1 w.2 = some (.inr i) := by
  obtain ⟨w,h,b⟩ := Option.bind_eq_some_iff.mp e
  have j : m.ref w.1 w.2 = some (.inr i) := (pin_eq ..).mp b
  have g := Alloc.get_bin _ _ h
  rw [request,j] at g
  cases a : label y i none
  · simp [kind,live,a] at g
  cases r : rail i <;> simp [kind,live,a,high,r,group] at g
  exact ⟨by rw [g.1],rfl,w,h,j⟩


lemma feeder_unique (ok : m.Valid) {d d' i}
    (e : feeder m y d = some i) (e' : feeder m y d' = some i) : d = d' := by
  obtain ⟨_,_,w,t,r⟩ := feeder_spec e
  obtain ⟨_,_,v,u,s⟩ := feeder_spec e'
  obtain rfl : w = v := (ok.has_pin i).unique r s
  exact Alloc.get_unique _ _ t u

lemma Sound.mate (h : Sound m y) {s i j} (e : refAt m y s i = some (.inr j))
    (b : label y j none = true) :
    ∃ u k, source m y u k = some j ∧ (rail j = none ∨ u = s.1) := by
  cases r : rail j with
  | none =>
    obtain ⟨⟨u,k⟩,rfl⟩ := (jackEqv p).surjective j
    cases k with
    | inl => cases r
    | inr k => exact ⟨u,.inr k,rfl,.inl rfl⟩
  | some f =>
    obtain ⟨a,t,mr⟩ := Option.bind_eq_some_iff.mp e
    have g : request m y (a,i) = some (f,s.1) := by
      have := congrArg Prod.fst (installed t)
      simpa [request,mr,kind,live,b,high,r,region] using this
    obtain ⟨⟨d,u,k⟩,l⟩ := h.send.cover g
    change route _ _ _ = _ at l
    have rl := Alloc.get_bin _ _ l
    rw [g] at rl
    simp [group] at rl
    exact ⟨u,.inl (d,k),by simp [source,feeder,l,mr,pin],.inr rl.2.symm⟩


lemma sum_le_partial {I J : Type} [Fintype I] [Fintype J] (f : I → Option J)
    (inj : ∀ {i i' j}, f i = some j → f i' = some j → i = i')
    (w : J → ℕ) :
    (∑ i, (f i).elim 0 w) ≤ ∑ j, w j := by
  have e i : (f i).elim 0 w = ∑ j, if f i = some j then w j else 0 := by
    cases f i <;> simp
  simp_rw [e]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  by_cases h : ∃ i, f i = some j
  · obtain ⟨i,hi⟩ := h
    rw [Fintype.sum_eq_single i,_root_.ite_eq_left hi]
    exact fun k ne ↦ _root_.ite_eq_right (fun t ↦ ne (inj t hi))
  · simp [not_exists.mp h]

lemma sum_pin_le (ok : m.Valid) (w : p.StaticQ → ℕ) :
    (∑ a, ∑ i, (pin (m.ref a i)).elim 0 w) ≤ ∑ j, w j := by
  have := sum_le_partial (fun z : Use p A ↦ pin (m.ref z.1 z.2))
    (fun {_ _ j} x y ↦ (ok.has_pin j).unique ((pin_eq _ _).mp x) ((pin_eq _ _).mp y)) w
  rwa [Fintype.sum_prod_type] at this

def active (y : p.Assign) (e : p.EndPt) (i : p.StaticQ) : ℕ :=
  if rail i = some e then (label y i none).toNat else 0


lemma sum_active (y : p.Assign) (e) : (∑ i, active y e i) ≤ p.extCount := by
  let f : p.RailQ → p.StaticQ := fun i ↦ jackPin i.1 (.inl (e,i.2))
  have inj : Injective f := by
    rintro ⟨u,s,h⟩ ⟨v,t,k⟩
    simp [f,jackPin]
    grind
  rw [← Fintype.sum_of_injective f inj (fun j ↦ (p.assignLabel y e j none).toNat)]
  · unfold Params.assignLabel
    split
    next h => exact h
    · simp
  · rintro ⟨⟨d,u,s⟩|_,h⟩ ni
    · have ne : d ≠ e := by rintro rfl; exact ni ⟨(u,s,h),rfl⟩
      simp [active,rail,ne]
    · rfl
  · intro i; simp [active,rail,label,f,jackPin]

lemma reroute_assign (ok : m.Valid) (y) (e j) :
    p.assignLabel (reroute m y) e j = issued m y (e,j) := by
  unfold Params.assignLabel
  suffices (∑ i, (issued m y (e,i) none).toNat) ≤ p.extCount from _root_.ite_eq_left this
  have t := (sum_le_partial (fun i ↦ feeder m y (e,i))
    (fun a b ↦ congrArg Prod.snd (feeder_unique ok a b)) (active y e)).trans (sum_active y e)
  apply le_trans _ t
  apply Finset.sum_le_sum
  intro i _
  unfold issued
  cases h : feeder m y (e,i)
  · exact le_rfl
  · simp [active, (feeder_spec h).1]


lemma reroute_jacks (ok : m.Valid) (y : p.Assign) (l t x u j) :
    jacks (reroute m y) l t x u j =
      (source m y u j).elim 0 (p.pins (p.staticVal y l t x)) := by
  rcases j with ⟨e,s⟩ | j
  · rw [rail_jack,reroute_assign ok,issued,source]
    cases h : feeder m y (e,u,s) with
    | none => exact fromLabel_zero _ _ _ rfl
    | some i =>
      have b := (feeder_spec h).1
      rcases i with ⟨⟨d,v,r⟩|_,h⟩
      · cases b
        rfl
      · cases b
  · exact spool_jack _ y ..

lemma pin_zero (y : p.Assign) (l t x) {i} (h : label y i none = false) :
    p.pins (p.staticVal y l t x) i = 0 := by
  rcases i with ⟨⟨e,u,s⟩|_,k⟩
  · exact fromLabel_zero _ _ _ h
  · cases h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Compiler
