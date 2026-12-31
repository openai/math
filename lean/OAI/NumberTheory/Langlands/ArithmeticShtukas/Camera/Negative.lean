module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Photo

/-!
# The negative

For one page, prepare finitely many slide demands. Any bursts covering
these, with the exceptional mask having low cash-rank, suffice to
capture that page no matter what sensors are used if the contours of
the corresponding kernels are correct. Uses the rank screen lemma.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open _root_.Filter LatticeModifications Replay Anchor UV Origin
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
    {o : Origin l a} {Ω : Plaque S}
    {K : Ac.{0}} [Tensor K] {Store' : Store} {W : Stock K Store'} {x y : K}
    {A : Type} {G : Sweep.Grid}

variable [W.Sound] [LengthComplete W.C]
variable {P : Page W x (Plaque S)} {X : Foil o W x} {Y : Foil o W P.y}
variable {D : Finset (Slide o Ω)} {b : Set (Plaque S)} {c : Plaque S} (B : Strip D b c)

omit [W.Sound] [LengthComplete W.C] in
lemma Backed.le (g : Backed P X Y Ω) {v f h} (le : v ≤ Ω) (ok : o.Offer v f h) :
    (P.cash v).ker ≤ W.rect (X.cut f) (Y.cut h) :=
  (g v le).1 ⟨⟨f,h,ok⟩, rfl⟩

omit [LengthComplete W.C] in
private lemma lower (g : Backed P X Y Ω) (s : D)
    (z : Sb (W.F (x ⊗ₒ P.y)))
    (h : ∀ (i j) w, B.win (i,j) = some w → w ≤ s.val.m →
      z ≤ W.rect (X.cut (B.f i)) (Y.cut (B.g j))) :
    z ⊓ (P.cash c).ker ≤ W.rect (X.cut s.val.t.f) (Y.cut s.val.t.g) := by
  have vl := s.val.t.ok.left
  have vr := s.val.t.ok.right
  let r := B.atSlide s
  refine W.rect_glue_left _ _ _ _ (X.free vl) ?_ (X.glue vl r.rows) _ ?_
  · exact fun _ hv => X.free (vl.shrink (r.rows.le hv))
  intro v hv
  refine W.rect_glue_right _ _ _ _ (Y.free vr) ?_ (Y.glue vr r.cols) _ ?_
  · exact fun _ hv => Y.free (vr.shrink (r.cols.le hv))
  intro v' hv'
  rcases r.pair _ hv _ hv' with hc|hw
  · exact inf_le_right.trans (g.le B.shrink hc)
  · let i : B.L := ⟨s, v, hv⟩
    let j : B.R := ⟨s, v', hv'⟩
    have yes : ∃ w, B.Definite (i,j) w := hw
    exact inf_le_left.trans (h i j yes.choose (dite_eq_left yes) yes.choose_spec.1)

/-- Static demands fit the budget, giving a screen after the bursts
for the specified slides. -/
def Negative (P : Page W x (Plaque S)) (X : Foil o W x) (Y : Foil o W P.y)
    (D : Finset (Slide o Ω)) (ε δ : ℝ) : Prop :=
  ∀ {D' : Finset (Slide o Ω)}, D ⊆ D' → ∀ {b c} (B : Strip D' b c),
    len _ (P.cash c).ker.quot ≤ δ →
    ∀ {N : B.L × B.R → K} (f : ∀ k, W.arr (x ⊗ₒ P.y) (N k)),
    (∀ i j, (f (i,j)).ker = W.rect (X.cut (B.f i)) (Y.cut (B.g j))) →
    ∃ u : ∀ k, W.arr P.z (N k),
      Small u ε ∧ ∀ m ∈ b, ∀ i j, P.cash m ≫ₐ u (i,j) =
        if B.sel i j m then f (i,j) else 0

theorem negative (bill : Bill P Ω) (g : Backed P X Y Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (D : Finset (Slide o Ω)) (δ : ℝ), 0 < δ ∧ Negative P X Y D ε δ := by
  classical
  obtain ⟨π,hπ⟩ := bill.budget (ε/2) (by positivity)
  let r m (t : Ticket o m) := W.rect (X.cut t.f) (Y.cut t.g)
  obtain ⟨δ,μ,l,pos,paid,pre⟩ := prepare π.parts (fun m => (P.cash m).ker) r
    (fun m hm z low => (g m (π.le hm)).2 (by rintro _ ⟨t,rfl⟩; exact low t)) _ _ hε hπ
  let place (m : π.parts) (t : Ticket o m.val) : Slide o Ω := ⟨m.val,π.le m.property,t⟩
  refine ⟨Finset.univ.biUnion (fun m : π.parts => (l m.val).image (place m)), δ, pos, ?_⟩
  intro D' sub b c B cheap N f ker
  refine (screen (fun _ => Stock.Sound.split _) P.cash bill.bot bill.res
    B.win f ?_ π.parts π.disjoint μ ε ((W.len_eq _).trans_le paid) ?_).elim
      fun u h => ⟨u,h.1,fun m hm i j => h.2 _ _ _ (B.decided i j hm)⟩
  · rintro ⟨i,j⟩ w ew
    rw [ker]
    have yes := B.win_yes ew
    exact g.le (yes.1.trans i.1.val.le) yes.2.2
  · intro m hm z lo
    refine pre m hm z _ cheap fun t ht => ?_
    let s : D' := ⟨place ⟨m,hm⟩ t, sub (Finset.mem_biUnion.mpr
      ⟨_,Finset.mem_univ (⟨m,hm⟩ : π.parts),Finset.mem_image_of_mem _ ht⟩)⟩
    refine lower B g s z fun i j w ew le => ?_
    rw [← ker]
    exact lo _ _ ew le
