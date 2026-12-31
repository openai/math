module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Cabinet
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.Price.Display

/-! # Redeeming a last-differential payment -/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Step

open LatticeModifications

open CategoryTheory Limits Filter

section
variable {C : TriCat.{0}} {P : Price C} {y : C → ℝ} {d : ℝ}
  {x x' z z' a : C}

/-- Pull back budget along exact agreement on the cutting interval. -/
lemma via {v w : C} (h : Bracket P y d v)
    (f : ∀ b, 67 / 100 ≤ b → b ≤ 99 / 100 → y (P.lower b v) = y (P.lower b w)) :
    Bracket P y d w :=
  ⟨by obtain ⟨b, l, u, t⟩ := h.1; exact ⟨b, l, u, f b l u ▸ t⟩,
   by obtain ⟨b, l, u, t⟩ := h.2; exact ⟨b, l, u, f b l u ▸ t⟩⟩

/-- Remove extra source (think epimorphism).
Extra term in cone is high, so lower reading is unchanged. -/
lemma source (c : IsCharge y)
    {u : a ⟶ x'} {i : x' ⟶ x} {f : x ⟶ z}
    (t : C.tri u i) (h : P.High (-1 / 100) a) (g : Safe P y d (i ≫ f)) :
    Safe P y d f := by
  intro w _ r
  obtain ⟨k, s⟩ := C.exists_susp a
  obtain ⟨_, e⟩ := t.rot s
  obtain ⟨v, _, m⟩ := C.cone (i ≫ f)
  apply via (g m)
  intro b _ l
  obtain ⟨j, lw, hj⟩ := (e.oct_ext r m).assoc' (P.cut b w).ext
  have hk : P.High b k := P.high_shift s h (by linarith)
  have cw := P.cut b w
  have cv : P.IsCut b j v (P.lower b w) :=
    ⟨P.high_ext hj hk cw.high, cw.low, lw⟩
  exact c.iso cv.lower.some

/-- Remove extra target (think monomorphism). Extra term is low:
the high piece stays unchanged, and if extra target has reading zero,
this also preserves lower reading. -/
lemma target (c : IsCharge y)
    {f : x ⟶ z} {i : z ⟶ z'} {u : z' ⟶ a}
    (t : C.tri i u) (l : P.Low (67 / 100) a) (zero : y a = 0)
    (g : Safe P y d (f ≫ i)) : Safe P y d f := by
  intro w _ r
  obtain ⟨v, _, m⟩ := C.cone (f ≫ i)
  apply via (g m)
  intro b h _
  have cw := P.cut b w
  obtain ⟨j, hj, lj⟩ := cw.ext.assoc (r.oct_ext t m)
  have cv : P.IsCut b (P.upper b w) v j :=
    ⟨cw.high, P.low_ext lj cw.low (P.low_mono l h), hj⟩
  rw [c.iso cv.lower.some, c lj, zero, add_zero]

open scoped ZeroObject in
lemma at_zero (c : IsCharge y)
    (hx : P.High (-1 / 100) x) (hz : P.Low (67 / 100) z)
    (g : Safe P y d (0 : x ⟶ z)) : |y z| ≤ d := by
  have g' : Safe P y d (0 : 0 ⟶ z) :=
    source c (C.id₁ x) hx (by simpa using g)
  have eqn {b} (l : 67 / 100 ≤ b) :=
    c.iso (P.lower_low_iso (P.low_mono hz l)).some
  obtain ⟨⟨_, l, _, le⟩, ⟨_, l', _, ge⟩⟩ := g' (C.id₂ z)
  exact abs_le.mpr ⟨(eqn l') ▸ ge, (eqn l) ▸ le⟩

end

variable {p : Plan} {n : ℕ} {A Z B Z' B' : Shelf}

@[expose] public def Insured (s : Step p n A Z B)
    (N : ℕ → Z.X.Coef) (u : ℕ → A.Act) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in p.mesh.along,
    ∀ (q : N j ⟶ (Z.X.Γ (p.G.label n)).obj (s.θ.obj (u j))),
      Safe B.P B.y (ε * (p.mesh.d j : ℝ)) (s.L.map q ≫ s.β.app _)

/-- To pay the last record on cells, it's enough to pay on
prototypes (all coefficient differentials). Compose our arrow with a
surjection on source and injection on target to get an insured one.
The zero prototype differential, which we can test just as well,
forces exact zero discrepancy on the extra target. This gives
exact transfer on the cut interval, no further loss.

We can think of this as preserving the image (in a heart) when changing
to prototypes, and thus the charge of cokernel when target values match.
Here we work directly on cones and cut charges. -/
public lemma redeem {s : Step p 1 A Z B} {t : Step p 0 B Z' B'}
    {N N'} (h : s.Backing N) (h' : t.Backing N')
    {η k} (e : t.Ready η k) (b : MassBounded B'.P B'.y)
    (f : t.Insured N' (s.L.obj ∘ N)) :
    Late s t := by
  let F := s.L ⋙ t.θ ⋙ t.S
  have ex : TriCat.Exact F :=
    h.exact.comp (e.widen.display.exact.comp e.transfer.exact)
  have narrow : SendsNarrow Z.X.Q B'.P F (5 / 512) := by
    intro M m
    obtain ⟨hi, lo⟩ := h.narrow m
    have ht : Z'.P.Ge (-(1 / 128)) (t.θ.obj (s.L.obj M)) :=
      fun _ j => e.widen.display.high (hi j)
    have hi' := e.transfer.sends.ge ht
    have lo' := e.transfer.sends.low (e.widen.display.low lo)
    norm_num [Sweep.sway] at hi' lo' ⊢
    exact ⟨hi', lo'⟩
  have high {M} (m : Z'.X.Q.Icc 0 0 M) :
      B'.P.High (-1 / 100) (t.L.obj M) :=
    (h'.narrow m).1 (by norm_num)
  have low {M} (m : Z.X.Q.Icc 0 0 M) :
      B'.P.Low (67 / 100) (F.obj M) :=
    B'.P.low_mono (narrow m).2 (by norm_num)
  -- Zero differential on prototypes calibrates the target.
  have zero {M} (m : Z.X.Q.Icc 0 0 M) : B'.y (F.obj M) = 0 := by
    refine h.proto.silent B'.charge b ex narrow (by norm_num) ?_ m
    intro ε pos
    filter_upwards [f ε pos] with j safe
    apply at_zero B'.charge (high (h'.proto.pure j)) (low (h.proto.pure j))
    have g := safe 0
    rw [h'.exact.map_zero, Limits.zero_comp] at g
    exact g
  intro ε pos
  filter_upwards [f ε pos] with j safe
  intro M m M' m' q
  obtain ⟨_, k, _, i, ti⟩ := (h'.fits m').quotient
  obtain ⟨_, u, a, _, ta⟩ := (h.fits m).subobject
  apply source B'.charge (h'.exact ti) (high k)
  apply target B'.charge (ex ta) (low u) (zero u)
  -- The composite arrow is insured by naturality of β.
  have sq := t.β.naturality (t.θ.map (s.L.map a))
  dsimp only [Functor.comp_map, Functor.comp_obj] at sq
  change Safe _ _ _ ((t.L.map i ≫ (t.L.map q ≫ _)) ≫ t.S.map (t.θ.map (s.L.map a)))
  erw [Category.assoc, Category.assoc, ← sq, ← Category.assoc (t.L.map q),
    ← Category.assoc, ← t.L.map_comp, ← t.L.map_comp]
  exact safe _
