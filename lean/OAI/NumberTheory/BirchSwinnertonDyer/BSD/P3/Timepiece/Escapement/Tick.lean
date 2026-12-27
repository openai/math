module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.FrostLens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Wax
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Lease
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Carrier.Lease.Index
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Drama.Annals


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement

open Filter _root_.CategoryTheory CategoryTheory SharedCat P2 Refinement BSDSpec.Timepiece.Comb Ramp

variable {p : Nat.Primes} {R : Realization} [R.World] {z : ℝ} {c : Nat.Primes} {n : ℕ}

namespace Drama

variable (A : Drama R z c p n)
variable {K : Type} (charts : K → Fob p) (e : Bool ↪ Axis z) (k : Bool → K)

lemma ink_splice {m m' : ℕ → Prof p} {w w' M E : ℝ}
    (hm : Tight m w) (hm' : Tight m' w') (hM : 1 ≤ M) (h : Spare m m' M E) :
    (A.stage e (charts ∘ k)).Splice (density len (A.frame charts e k))
      (A.ink e (charts ∘ k) m) (A.ink e (charts ∘ k) m')
      (A.ink e (charts ∘ k) (m + m')) w w' M E := by
  rw [A.frame_density, ← pairBoard_factor]
  exact A.ice_splice _ _ _ (pairBoard R _) (pairState_live R _) hm hm' hM h

variable {I : Type}

def roster (b : I → ℕ → Prof p) (r : I → ℝ) (E : I → I → ℝ) :
    (A.stage e (charts ∘ k)).Roster I where
  ink s := A.ink e (charts ∘ k) (∑ i ∈ s, b i)
  rate := r
  energy := E

variable {b : I → ℕ → Prof p} {r : I → ℝ} {M : ℝ} {E : I → I → ℝ}

theorem roster_law [DecidableEq I] (f : Flurry b r M E) :
    (A.roster charts e k b r E).Law (density len (A.frame charts e k)) M where
  margin := f.margin
  symm := f.symm
  strong s := A.ink_regular charts e k (Tight.sum (fun i _ => f.tight i) (s := s))
  splice {i s} hi := by
    simp only [roster, Finset.sum_singleton, Finset.sum_insert hi]
    exact A.ink_splice charts e k (f.tight i)
      (Tight.sum (s := s) fun j _ => f.tight j) f.margin
      (Spare.sum_right fun _ hj => f.spare (fun eq => hi (eq ▸ hj)))

/-- Split a slot into separated branches.
Apply to a Flurry, e.g. made by `Flurry.of_disjoint`.
This accesses all lease conclusions: see `Ramp.Lease` and
`Ramp/Carrier/Lease/Index.lean`. -/
theorem lease [Fintype I] [DecidableEq I] {m : ℕ → Prof p} {w : ℝ}
    (hm : Tight m w) (f : Flurry b r M E) (eq : (∑ i, b i) =ᶠ[atTop] m) :
    (A.carrier charts e k).Lease
      (A.slot charts e k m w hm)
      (fun i => A.slot charts e k (b i) (r i) (f.tight i))
      (A.roster charts e k b r E) M where
  rates _ := rfl
  total := by
    obtain ⟨_, h₁, h₂⟩ :=
      (((Tight.sum fun i _ => f.tight i).congr eq).tail.and hm.tail).exists
    exact h₁.2.1.symm.trans h₂.2.1
  law := A.roster_law charts e k f
  front := by
    simp only [roster, A.ink_congr _ _ eq]
    exact A.slot_match charts e k hm
  branch i := by
    simp only [roster, Finset.sum_singleton]
    exact A.slot_match charts e k (f.tight i)

end Drama

/-- A nonempty chart index with deck shifts. -/
structure Carousel (p : Nat.Primes) where
  K : Type
  nonempty : Nonempty K
  fob : K → Fob p
  shift : K → WeilGroup p → K
  shift_one (k) : shift k 1 = k
  shift_mul (k g h) : shift k (g * h) = shift (shift k g) h
  fob_shift (k g) : fob (shift k g) = (fob k).shift g

namespace Carousel

def classic (p : Nat.Primes) : Carousel p where
  K := WeilGroup p
  nonempty := ⟨1⟩
  fob g := ⟨0, g⟩
  shift g h := g * h
  shift_one := mul_one
  shift_mul k g h := (mul_assoc k g h).symm
  fob_shift _ _ := rfl

def world (p : Nat.Primes) : Carousel p where
  K := Fob p
  nonempty := ⟨default⟩
  fob := id
  shift := Fob.shift
  shift_one := Fob.shift_one
  shift_mul k g h := (k.shift_shift g h).symm
  fob_shift _ _ := rfl

end Carousel

open Cyc Hub

lemma Glaze.switch {m m' : Glaze p} (α : ℝ)
    {g : Bool → WeilGroup p} (h : (g false)⁻¹ * g true ∈ J p)
    (eq : ∀ σ τ : J p, τ.val = (g false)⁻¹ * σ.val * g true →
      m' τ = stride α g * m σ) :
    Switch α g m.pack m'.pack where
  prof := Glaze.relabel h _ eq
  deg := by
    have h' : ((g false)⁻¹ * g true).deg = 0 := (lap ⟨_, h⟩).2
    rw [WeilGroup.deg_mul, WeilGroup.deg_inv] at h'
    omega

namespace Drama
variable (A : Drama R z c p n) (P : Carousel p)

def slit (q : (A.grid P.fob).Pair) (m : Glaze p) : Slot q m.vol :=
  A.slot P.fob q.axis q.kind m.pack m.vol m.tight

theorem slit_split {I : Type} [Fintype I] (q : (A.grid P.fob).Pair)
    (m : Glaze p) (b : I → Glaze p) (h : m.Branches b) :
    Nonempty (Split (A.slit P q m) (fun i => A.slit P q (b i))) := by
  classical
  obtain ⟨_, _, f⟩ := Glaze.flurry h
  exact ⟨(A.lease P.fob q.axis q.kind m.tight f (Glaze.sum_pack (fun σ => (h σ).1))).split
    (A.grid_caged _ q)⟩

open scoped Classical in
theorem slit_pigment (q : (A.grid P.fob).Pair) (H K) (ψ) (B)
    (w : (enamel p).Wild H K ψ B) (r : ℝ) (hr : 0 < r)
    (m : Glaze p) (b : ZMod p → Glaze p)
    (hm : m.Spot H (r * H.toSubgroup.index))
    (hb : ∀ i τ, b i τ = if ψ τ = i then m τ else 0) :
    ∃ U : Slot q r, U.write = (A.slit P q m).write ∧
      ∃ D : Paint p U, (∀ i, (D.slot i).write = (A.slit P q (b i)).write) ∧
        D.split.Cost (B * r) ∧ D.Strong len B := by
  obtain ⟨hr, hv, eq, f⟩ := Glaze.pigment w hr hm hb
  rw [add_comm _ (1 : ℝ)] at f
  exact (A.lease P.fob q.axis q.kind m.tight f eq).pigment (A.grid_caged _ q) hr hv (by intros; rfl)

theorem slit_relabel (q q' : (A.grid P.fob).Pair) (m m' : Glaze p)
    (g g' : WeilGroup p) (ax : q'.axis = q.axis)
    (e : q'.kind false = P.shift (q.kind false) g)
    (e' : q'.kind true = P.shift (q.kind true) g')
    (h : g⁻¹ * g' ∈ J p)
    (f : ∀ τ σ : J p, σ.val = g⁻¹ * τ.val * g' → m' σ = (p : ℝ) ^ g.deg * m τ) :
    (A.slit P q m).Restricts (A.slit P q' m') ∧
      (A.slit P q' m').Restricts (A.slit P q m) := by
  rcases q with ⟨i, k⟩
  rcases q' with ⟨i', k'⟩
  dsimp only at ax e e'
  subst i'
  let s : Bool → WeilGroup p := fun b => if b then g' else g
  have eq (b) : P.fob (k' b) = (P.fob (k b)).shift (s b) := by
    cases b
    · rw [e, P.fob_shift]; rfl
    · rw [e', P.fob_shift]; rfl
  have r : (A.slit P ⟨i, k⟩ m).rep = (A.slit P ⟨i, k'⟩ m').rep :=
    A.slot_switch _ _ _ _ _ eq _ _
      (Glaze.switch 0 (g := s) h (by simpa [stride, s] using f)) (mul_zero _).symm false
  unfold Slot.Restricts
  rw [r]
  exact ⟨Slot.common .., Slot.common ..⟩

theorem slit_reverse (q : (A.grid P.fob).Pair) (m m' : Glaze p)
    (h : ∀ τ, m' τ = m τ⁻¹) :
    (A.slit P q m).Flip (A.slit P (q.along yx) m') := by
  exact A.slot_flip P.fob q.axis q.kind m.tight m'.tight (Glaze.reverse h)

theorem slit_leaf (q q' : (A.grid P.fob).Pair) (m m' : Glaze p) (g : WeilGroup p)
    (ha : q'.axis false = q.axis true) (hk : q'.kind false = P.shift (q.kind true) g)
    (ne : q.axis false ≠ q'.axis true) :
    Leaf (A.slit P q m) (A.slit P q' m') := by
  have e : (P.fob (q'.kind false)).wet R = (P.fob (q.kind true)).wet R := by
    rw [hk, P.fob_shift, Fob.wet_shift]
  exact A.slot_leaf P.fob q.axis q'.axis q.kind q'.kind m.tight m'.tight ha e ne

theorem slit_triangle (q : (A.grid P.fob).Frame Tri) (m₁ m₂ m : Glaze p)
    (h : m.Covers m₁ m₂) :
    Triangle (A.slit P (q.along xy) m₁) (A.slit P (q.along yz) m₂)
      (A.slit P (q.along xz) m) := by
  exact A.slot_triangle P.fob q.axis q.kind m₁.tight m₂.tight m.tight (Glaze.covers h)

/-- Thickness seams from freezing, satisfying the Ratchet hypotheses. -/
def tick : BSDSpec.Timepiece.Comb.Tick (enamel p) len (A.grid P.fob) where
  inhabited := P.nonempty
  move := P.shift
  move_one := P.shift_one
  move_mul := P.shift_mul
  size k g := by
    change (P.fob (P.shift k g)).kappa R = _
    rw [P.fob_shift]
    exact Fob.kappa_shift ..
  cells k g i n a := by
    change A.high i ((P.fob (P.shift k g)).wet R) n
      ((p : ℝ) ^ (WeilGroup.deg g) * a / (P.fob (P.shift k g)).kappa R) = _
    rw [P.fob_shift, Fob.wet_shift, Fob.kappa_shift,
      mul_div_mul_left _ _ (zpow_pos (by exact_mod_cast p.2.pos) _).ne']
    rfl
  width := Glaze.vol
  coset m H τ d := ww_coset (Glaze.wool m) H τ d
  slot := A.slit P
  shrink q _ _ h := A.slot_shrink P.fob q.axis q.kind _ _ (Glaze.mono h)
  reverse := A.slit_reverse P
  relabel := A.slit_relabel P
  leaf := A.slit_leaf P
  triangle := A.slit_triangle P
  split := A.slit_split P
  pigment := A.slit_pigment P

theorem tick_slot (q : (A.grid P.fob).Pair) (m : Glaze p) :
    (A.tick P).slot q m =
      A.slot P.fob q.axis q.kind m.pack m.vol m.tight := rfl

theorem tick_turn (q : (A.grid P.fob).Chart) (g : WeilGroup p) :
    (A.tick P).turn q g = (q.1, P.shift q.2 g) := rfl

end Drama
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
