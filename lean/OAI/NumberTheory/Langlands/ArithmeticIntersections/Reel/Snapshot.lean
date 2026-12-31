module

public import OAI.NumberTheory.Langlands.Jensen.MarkOn
public import OAI.NumberTheory.Langlands.LMS.Convolution
public import OAI.NumberTheory.Langlands.Study
public import OAI.NumberTheory.Langlands.BLine.Avg

/-!
# Snapshot tickets

Certificates composing the §65 tensor inequality. Use probability units
(divide lengths by row dimension).

At a center `x`, a ticket (possibly targeted to traps in
`W`) is good for a sample `e` plus real payment `q`,
in a context: reference `r` and complementary displacement law `μ`.
The sample can differ from the value of the family `u` there. The payment
can differ from the value of the bill `m` there.

It certifies existence of a positive approximation on traps. At
the center it costs at most the **mean bill** minus the payment,
to pass from the sample to this approximation. "Cost" measures
loss in the call against the reference, computed in context.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open BLine MeasureTheory Set Filter Topology

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {C : Ac} [Tensor C] [Rows C] {S : LMS C}
variable {A B : Row C}

/-- A Study and a system of joint generators on subdomains.
The local version is essential as some literal tests require overconvergence. -/
structure Theater (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (S : LMS C) where
  study : Study K
  U : Set (BLine K)
  gens : Set (BLine K) → Rack.Gens S K

namespace Theater

variable (T : Theater K S)

structure Valid : Prop where
  conv : S.Convolution
  adm : T.study.Admissible
  isOpen : IsOpen T.U
  sub : T.U ⊆ T.study.region
  anti : Antitone T.gens
  joint (V) : IsOpen V → V ⊆ T.U → Jensen.On S V (T.gens V)

abbrev Pos (u : K → S A) := Jensen.SignedOn S T.U (T.gens T.U) .pos u
abbrev Neg (u : K → S A) := Jensen.SignedOn S T.U (T.gens T.U) .neg u

def Between (u : S A) (d : ℝ) : Prop := shift 0 (-d) ≤ u ∧ u ≤ shift 0 d

/-- Regular with locally uniform scalar bounds. -/
structure Lit (u : K → S A) : Prop where
  reg : Jensen.RegOn T.U u
  bounds : ∀ y ∈ T.U, ∃ d : ℝ, ∀ᶠ z in y.cn, Between (u z) d

/-- Charged pair, allowing local uniform `d₁` limits of actual croppings. -/
def Charge (u : K → S A) (m : K → ℝ) : Prop :=
  ∀ y ∈ T.U, ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ T.U ∧
    ∀ ε : ℝ, 0 < ε → ∃ P N F,
      Jensen.SignedOn S V (T.gens V) .pos P ∧
      Jensen.SignedOn S V (T.gens V) .neg N ∧
      Jensen.SignedOn S V (T.gens V) .pos F ∧
      ∀ z, pt z ∈ V →
        let w := (P z ⊓ N z) ⊔ F z
        gap w (u z) ≤ ε ∧ gap (u z) w ≤ ε ∧ |m z - gap (P z) (N z)| ≤ ε

lemma charge {T : Theater K S} (h : IsOpen T.U)
    {u P N F : K → S A} {m : K → ℝ} (p : T.Pos P) (n : T.Neg N) (f : T.Pos F)
    (e : ∀ z, pt z ∈ T.U → u z = (P z ⊓ N z) ⊔ F z ∧ m z = gap (P z) (N z)) :
    T.Charge u m := by
  refine fun y hy => ⟨_, h, hy, subset_rfl, fun ε hε => ⟨_, _, _, p, n, f, fun z hz => ?_⟩⟩
  simpa only [(e z hz).1, (e z hz).2, gap_self, sub_self, abs_zero, and_self] using hε.le

/-- Charged input.
`W` permits asking for local constancy only at designated trap
points, e.g. on particular hanging branches. The bill itself needn't be locally constant
on classical points. -/
structure CropOn (W : Set K) (u : K → S A) (m : K → ℝ) : Prop extends T.Lit u where
  locally_const : ∀ z ∈ W, pt z ∈ T.U → ∀ᶠ w in 𝓝 z, u w = u z
  charge : T.Charge u m

/-- Contextual cost of replacing `e` by its meet with `s`, against the
reference shifted by the negative complementary displacement. -/
def tab (μ : Measure ℝ) (r e s : S A) : ℝ :=
  ∫ t, gap e (shift r (-t)) - gap (e ⊓ s) (shift r (-t)) ∂μ

variable [IsAlgClosed K]

/-- A ticket at a center. No context conditions included; typically one
constructs for arbitrary `μ r`, then consumes one specific such. -/
structure TicketOn (W : Set K) (x : K) (μ : Measure ℝ) (r e : S A) (q : ℝ)
    (u : K → S A) (m : K → ℝ) : Prop where
  lit : T.Lit u
  bill : WPSHOn T.U m
  approx (hμ : IsProbabilityMeasure μ)
    (b : Box K) (hb : T.study.Expandable b) (hbU : b.set ⊆ T.U)
    (hx : pt x ∈ b.set)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ V, IsOpen V ∧ b.set ⊆ V ∧ V ⊆ T.U ∧
    ∃ d : ℝ, ∀ H : Set K, H ⊆ W → IsCompact H → x ∉ H → pt '' H ⊆ V →
    ∃ (J : Row C) (f : K → S (A * J)),
      Jensen.SignedOn S V (T.gens V) .pos f ∧
      (∀ z, pt z ∈ V → Between (f z) d) ∧
      (∀ z ∈ H, gap (f z) (S.mul (u z) 0) ≤ ε) ∧
      tab μ (S.mul r 0) (S.mul e 0) (f x) + q ≤ b.avg (extend m) (pt x) + ε

abbrev Crop (u : K → S A) (m : K → ℝ) := T.CropOn univ u m

abbrev Ticket (x : K) (μ : Measure ℝ) (r e : S A) (q : ℝ) (u : K → S A) (m : K → ℝ) :=
  T.TicketOn univ x μ r e q u m

/-- Provision of §65 sections on classical traps, for each charged factor.
Here we include exactly the context-dependent consequence needed: the
strict-tail ticket. -/
def Filmed : Prop :=
  ∀ {A : Row C} {u : K → S A} {m} {r e : S A} {h c : ℝ} {μ : Measure ℝ} {x} {W},
    T.CropOn W u m →
    e ≤ shift r h → μ.real (Ioi (-h)) ≤ c →
    T.TicketOn W x μ r e (c * (m x - gap e (u x))) u (fun z => c * m z)

end Theater

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

/-!
# Snapshot comparison and tensor theorem

For charged leaves, use `Theater.Filmed`, with a coefficient at least
the contextual probability of strictly clearing the strike budget
even after allowing the bound on this one displacement. For a product
estimate it suffices to separately bound each factor's probability
of beating its own individual strike. For passive leaves use `pass`.

For the joint-loss extension with image maps (also moving) in FB
environments, there will separately be an image ticket rule.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open BLine MeasureTheory Set Theater Filter

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [IsAlgClosed K]
variable {C : Ac} [Tensor C] [Rows C] {S : LMS C}

/-- Rules available in every valid theater. -/
structure Theater.Pass (T : Theater K S) : Prop where
  pass {A : Row C} {u : K → S A} {W x μ r e} :
    T.Lit u → T.Pos u → T.TicketOn W x μ r e (-gap e (u x)) u 0

  tensor {A B : Row C} {W x} {μ : Measure ℝ}
      {r e : S A} {s f : S B} {p q u v m n} :
    T.TicketOn W x (μ.conv (displacement s f)) r e p u m →
    T.TicketOn W x (μ.conv (displacement r e)) s f q v n →
    T.TicketOn W x μ (S.mul r s) (S.mul e f) (p + q) (fun z => S.mul (u z) (v z)) (m + n)

  sup {A : Row C} {W x μ} {r e f : S A} {p q u v m n} :
    T.TicketOn W x μ r e p u m → T.TicketOn W x μ r f q v n →
    T.TicketOn W x μ r (e ⊔ f) (p + q) (u ⊔ v) (m + n)

  act {A B : Row C} {W x μ} {r e : S A} {p u m} (i : Row.Iso A B) :
    T.TicketOn W x μ r e p u m →
    T.TicketOn W x μ (S.act i r) (S.act i e) p (S.act i ∘ u) m

  shiftBy {A : Row C} {W x μ} {r e : S A} {p u m} {h : K → ℝ} :
    T.TicketOn W x μ r e p u m → HarmOn T.U h →
    T.TicketOn W x μ (shift r (h x)) (shift e (h x)) p (fun z => shift (u z) (h z)) m

  raise {A : Row C} {W x μ} {r s e : S A} {p u m} :
    T.TicketOn W x μ r e p u m → r ≤ s → T.TicketOn W x μ s e p u m

  /-- Use at any strike `g`, with a context law charging only the
  negative strike (set this at the root of the recursion). The gap
  modification on the left allows a perturbation of even the background,
  while the strike only uses the original. -/
  snapshot {A : Row C} {x b} {g : ℝ} {r e F : S A} {p u m} {G : K → S A} :
    T.study.Expandable b → b.set ⊆ T.U → pt x ∈ b.set →
    T.Ticket x (Measure.dirac (-g)) r e p u m →
    shift r g ≤ F → T.Pos G →
    rk (e ⊔ F) + p - gap F (G x) ≤
      b.avg (extend (fun z => rk (u z ⊔ G z) + m z)) (pt x)

  /-- Also works with chosen hanging branches for terminal estimates and traps. -/
  directional {A : Row C} {W x b} {g : ℝ} {r e F : S A} {p u m} {G : K → S A}
      {s : BLine K → ℝ} :
    T.study.Expandable b → b.set ⊆ T.U → pt x ∈ b.set →
    T.TicketOn W x (Measure.dirac (-g)) r e p u m →
    shift r g ≤ F → T.Pos G →
    (∀ v ∈ b.bd, ∃ d : Disk K, d.g = v ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ z in v.cn, pt z ∈ d.opened → z ∈ W ∧ rk (u z ⊔ G z) + m z ≤ s v + ε) →
    rk (e ⊔ F) + p - gap F (G x) ≤ b.avg s (pt x)

  /-- Consequently a billed joint tensor valuation with positive background
  is weakly subharmonic under strike conditions on classical points.
  Subtract the background valuation if harmonic to get a gap. -/
  tensor_wpsh {A : Row C} {u G : K → S A} {m : K → ℝ} :
    T.Pos G →
    (∀ x, pt x ∈ T.U → ∃ (g : ℝ) (r : S A), shift r g ≤ G x ∧
      T.Ticket x (Measure.dirac (-g)) r (u x) (m x) u m) →
    WPSHOn T.U (fun z => rk (u z ⊔ G z) + m z)

class SnapshotAPI : Prop where
  rules {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [IsAlgClosed K] [CompleteSpace K]
    {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {T : Theater K S} :
    T.Valid → T.Pass

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
