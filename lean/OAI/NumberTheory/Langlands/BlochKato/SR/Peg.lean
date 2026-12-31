module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Thermal
public import OAI.NumberTheory.Langlands.BlochKato.SR.Price

/-!
# Thermometers pegged to markers

A hidden reading with marker pivot, to supply a horizontal split port.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

open Function

section
variable {F H I R : Type} [AddCommGroup R]

/-- Extend by zero along marker indices. -/
def peg (e : F ↪ H) (v : F → R) : H → R :=
  Function.extend e v 0

@[simp] lemma peg_on (e : F ↪ H) (v : F → R) (i : F) : peg e v (e i) = v i :=
  e.injective.extend_apply ..

lemma peg_off (e : F ↪ H) (v : F → R) (j : H) (hj : j ∉ Set.range e) : peg e v j = 0 :=
  Function.extend_apply' (hb := hj) .. |>.trans (by rfl)

lemma peg_inj (e : F ↪ H) : Injective (peg e (R := R)) := by
  intro u v h
  funext i
  simpa using congrFun h (e i)

@[simp] lemma peg_zero (e : F ↪ H) : peg e (R := R) 0 = 0 := by
  funext j
  unfold peg Function.extend
  split <;> rfl

lemma peg_add (e : F ↪ H) (u v : F → R) : peg e (u+v) = peg e u + peg e v := by
  funext j
  simp only [Pi.add_apply, peg, Function.extend]
  split
  · rfl
  · exact (add_zero _).symm

lemma peg_comp (e : F ↪ H) (f : H ↪ I) (v : F → R) :
    peg (e.trans f) v = peg f (peg e v) := by
  funext i
  by_cases h : i ∈ Set.range (e.trans f)
  · obtain ⟨j,rfl⟩ := h
    rw [peg_on]; change v j = peg f (peg e v) (f (e j)); rw [peg_on,peg_on]
  rw [peg_off _ _ _ h]
  by_cases g : i ∈ Set.range f
  · obtain ⟨k,rfl⟩ := g
    rw [peg_on,peg_off]
    rintro ⟨j,rfl⟩; exact h ⟨j,rfl⟩
  rw [peg_off _ _ _ g]

end

variable {F H : Type}

namespace Screen

abbrev Trace (T : Screen B S) (i : T.I) (F : Type) :=
  T.Y i → F → T.Letter i

variable (T : Screen B S) (i : T.I) {a : T.R} (e : F ↪ a.ι) (d : T.Trace i F)

@[instance_reducible] def socket : Port (T.reg i a) F (T.Letter i) where
  read x := d x.1 + x.2 ∘ e
  shift x v := x + (0,peg e v)
  shift_zero _ := by rw [peg_zero]; exact add_zero ..
  shift_add _ _ _ := by rw [peg_add,add_assoc]; congr 1; exact Prod.ext (add_zero 0).symm rfl
  read_shift x v := by
    funext j
    change d (x.1 + 0) j + (x.2 (e j) + peg e v (e j)) = _
    rw [add_zero,peg_on,←add_assoc]; rfl

lemma socket_onto : Surjective (T.socket i e d).read := by
  intro y; let p := T.socket i e d
  exact ⟨p.shift 0 (y-p.read 0), (p.read_shift ..).trans (by abel)⟩

lemma socket_add (hd : ∀ x y, d (x+y) = d x + d y) (x y) :
    (T.socket i e d).read (x+y) = (T.socket i e d).read x + (T.socket i e d).read y := by
  change d (x.1+y.1) + (x.2 ∘ e + y.2 ∘ e) = _
  rw [hd,add_add_add_comm]; rfl

/-- Heating a trace. -/
def fire (s : ℝ) : Tone (T.reg i a).lab :=
  Tone.single (T.socket i e d).read s

open scoped Classical in
/-- Cooling a column of markers. -/
def ice (s : ℝ) : Tone (T.reg i a).lab :=
  fun (x y : T.reg i a) => if x ≠ y ∧ ∃ v, y = x + (0, peg e v) then -s else 0

/-- Signed probe, positive heating. -/
def bulb (s : ℝ) : Tone (T.reg i a).lab :=
  if 0 ≤ s then T.fire i e d s else T.ice i e (-s)

lemma bulb_pos {s} (hs : 0 ≤ s) : T.bulb i e d s = T.fire i e d s :=
  ite_eq_left hs

lemma bulb_neg {s} (hs : 0 ≤ s) : T.bulb i e d (-s) = T.ice i e s := by
  rcases hs.eq_or_lt with rfl|h
  · rw [neg_zero,T.bulb_pos _ _ _ le_rfl]
    funext x y; simp [fire,ice,Tone.single]
  · rw [bulb,ite_eq_right (by linarith), neg_neg]

lemma fire_heat [Fintype F] [DecidableEq F] (s) :
    T.fire i e d s = Cal.heat (n := F) (A := (T.reg i a).lab) (T.socket i e d) 1 s := by
  simp [fire,Cal.heat]

lemma ice_cool [Fintype F] [DecidableEq F] (s) :
    T.ice i e s = cool (n := F) (A := (T.reg i a).lab) (T.socket i e d) 1 s := by
  funext x y
  unfold ice cool
  split_ifs with h h' h' <;> try rfl
  · exfalso; apply h'; simp only [Matrix.one_mulVec]; exact h
  · simp only [Matrix.one_mulVec] at h'; exact (h h').elim

end Screen

def grain (n : ℕ) (F : Type) [Fintype F] := speed n * Fintype.card F

namespace Screen
variable {T : Screen B S} (h : T.Running) (i : T.I) [Fintype F]
    {a : T.R} (e : F ↪ a.ι) (d : T.Trace i F)

include h

lemma Running.bulb (s t) :
    Cal.Beam (T.E i).X (T.bulb i e d s) (T.bulb i e d t) (s*t*grain n F) := by
  classical
  obtain ⟨X,f,k,l⟩ := Port.hidden (L := (T.reg i a).lab) (T.socket i e d)
  have b (s : ℝ) : T.bulb i e d s = blend f 0 (Tone.full (Cal.reg F _) s) := by
    rcases le_total 0 s with g|g
    · rw [T.bulb_pos _ _ _ g, fire_heat]; exact heat_as _ f g (by simpa)
    · nth_rw 1 [← neg_neg s]
      rw [T.bulb_neg _ _ _ (by linarith), T.ice_cool _ _ d,
        cool_as _ f (by linarith) (by simpa),neg_neg]
  have a : grain n F = (T.E i).X.rate (Cal.reg F (T.Letter i)) := by
    rw [grain, rate_reg, h.rate, mul_comm]
  rw [b,b,a]
  exact .pad _ .total

lemma Running.bulb_self (s) :
    dist ((T.bulb i e d s).state (T.E i).X) 0 ^ 2 = s^2 * grain n F := by
  rw [sq s]; exact (h.bulb ..).self

lemma Running.bulb_dist (s t) :
    dist ((T.bulb i e d s).state (T.E i).X) ((T.bulb i e d t).state (T.E i).X)^2 =
      (s-t)^2 * grain n F := by
  rw [(h.bulb ..).eq,h.bulb_self,h.bulb_self]; ring

end Screen

namespace Screen
variable (T : Screen B S) {a : T.R} (e : F ↪ a.ι)

def chandelier (d : ∀ i, T.Label i → T.Trace i F) (s : ℝ) :
    Brush T (T.reg · a) := fun i g => T.fire i e (d i g) s

def coolerBox (s : ℝ) : Brush T (T.reg · a) := fun i _ => T.ice i e s

variable [Fintype F]

lemma chandelierWarm (d) (h : ∀ i g x y, d i g (x+y) = d i g x + d i g y)
    {s} (hs : 0 ≤ s) :
    (T.chandelier e d s).Warm (s^2 * grain n F) :=
  ⟨F,_,s,hs,rfl,fun i g => ⟨_,T.socket_onto i e (d i g),T.socket_add i e _ (h i g),rfl⟩⟩

lemma coolerCool {s} (hs : 0 ≤ s) :
    (T.coolerBox e s).Cool (s^2 * grain n F) :=
  ⟨F,_,s,hs,rfl,fun _ => ⟨_,peg_inj e,peg_add e,fun _ _ _ => by unfold coolerBox ice; split_ifs <;> rfl⟩⟩

include T in
lemma entries_grain : grain n (Entries n) = 1 := by
  have := T.cast.n_pos
  simp [grain,Entries,speed,← pow_two,show (n:ℝ) ≠ 0 by positivity]

end Screen

namespace Venue
variable (A : Venue T) (o : Bool)

abbrev pipe (i) (g : T.Label i) : T.Trace i (Entries n) :=
  blockRead (B := B) (A.read o i g)

abbrev piped (e : Entries n ↪ a.ι) := T.chandelier e (A.pipe o)

lemma pipedWarm (e : Entries n ↪ a.ι) {s} (hs : 0 ≤ s) :
    (A.piped o e s).Warm (s^2) := by
  simpa only [T.entries_grain,mul_one] using T.chandelierWarm e (A.pipe o)
    (fun _ _ _ _ => Matrix.mulVec_add ..) hs

end Venue

end OAI.NumberTheory.Langlands.BlochKato.SR
