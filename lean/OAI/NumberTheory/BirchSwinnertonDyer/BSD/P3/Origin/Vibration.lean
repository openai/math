module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin.Chart

/-!
# An edge test on one row

Under the triple test, a row operation followed by the block projection
lands in the sum of window and edge decreases. We need this in the row
sections, not just on the double-pin quotient.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat Track QSlot Refinement Common.Hodge
open scoped Cut RootOrder

variable {p : Nat.Primes}


private theorem shed {C : Type*} [Category* C] [Abelian C]
    {I : Type} [Finite I] [LinearOrder I]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {X : Sh I T C} {q : Cut T} {d}
    (h : ∀ x, IsIso (inc X q x)) (k : Concentrated X (d + q.val)) :
    Concentrated X d := by
  let e := d + q.val
  have : Concentrated X (e - q.val) := by
    have : ((RΓ X).obj e).IsLE 0 := k.2
    rw [concentrated_iff]
    apply CochainComplex.isLE_of_iso (K := (RΓ X).obj e)
    exact ((cech I).cochainFunctor.mapIso (asIso (inc X q e))).symm
  simpa [e] using this

theorem ses_go {C : Type*} [Category* C] [Abelian C]
    {I : Type} [Finite I] [LinearOrder I]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {X : Sh I T C} {q : Cut T} {ps} {d}
    (h : Regular X (q::ps)) (a : Restr X ps (q::ps))
    (k : Concentrated (QSlot X ps) (d-q.val)) :
    IsSES (inc (Γ (QSlot X ps)) q d) (go X a d) := by
  have e : res X ps (q::ps) a = π (QSlot X ps) [q] := by
    rw [← cancel_epi (π X ps), π_res, π_cons, π_cons]
    exact congrArg (_ ≫ ·) (Category.id_comp _).symm
  rw [go,e]
  exact h.head.ses_sections k

attribute [local irreducible] QSlot

variable (R : Realization) [R.World] (p : Nat.Primes) (n : ℕ)
    (B : AxBlock ℝ (Option Unit)) (b : ℝ)

local notation "W" => R.framem (p.val ^ n)
local notation "X" => wall R p n B
local notation "V" => film R p p n B
local notation "Z" => seat p R.b
local notation "out" => enter R p n B b

variable {D : Root Unit} {U : Plain Unit}

theorem row_conc (h : Warm D) : Concentrated (QSlot X [Z]) D := by
  have hs := (W).isSheaf B
  have hf := (W).frame B
  obtain ⟨q,hq,g,f⟩ := h.bilateral p R.b
  refine shed (q := unaryCut none q) ?_ ((hf.reg hs _).concentrated
    (hf.toInertia.concentrated g) (hf.toInertia.concentrated f))
  rw [seat_wet]
  exact (hf.regular_single hs _).iso_of_mem hs List.mem_cons_self (@hf.cr none (wet p R.b) q (Apart.symm hq))

theorem enter_ses (h : Warm (D - (W₂ p b).val)) :
    IsSES (inc (V) (W₂ p b) D) (out D) :=
  ses_go (box_regular R p n B b) (fromZ R p n B b) (row_conc R p n B h)

theorem projective_row (u : U.Green) :
    Projective ((V).obj (hang R.ref U)) := by
  -- slot projection iso; alternatively general reps
  have l : Located R.ref B (hang R.ref U) ((hang R.ref U).inflate R.ref B.k) :=
    ⟨((Firm.of_green _ u).inflate free R.ref_nn).wide,rfl⟩
  have : IsIso ((filmπ R p p n B).app (hang R.ref U)) :=
    (plays R _ p B).passive (fits_of_green u)
  exact Obj.projective ⟨_,⟨((W).atIso l).symm ≪≫ asIso ((filmπ R p p n B).app _)⟩⟩

variable {b}
omit [R.World] in
theorem warm_cut (h : Room b U) (x : Stamp) (a : weight x ≤ b) :
    Warm (hang R.ref U - (stamp () x).val - (W₂ p b).val) := by
  have g := warm_hang R.ref U (fits_of_green h.green)
  rw [sub_sub, W₂,wet_window, ← stamp_pin, ← Nonneg.coe_add, ← map_add]
  have k : weight (x + Track.pin (wet p b)) < (shapeZ (hang R.ref U)).1 () := by
    rw [map_add, weight_pin, mass_wet _ h.nn, shapeZ_hang]
    exact lt_of_le_of_lt (add_le_add a le_rfl) h.wide
  exact g.downStamp _ _ (g.fits.sub_bar k.le) k

private theorem two_decreases {C : Type*} [Category* C] [Abelian C]
    {x y z y' z' k : C}
    {f : x ⟶ y} {g : y ⟶ z} {g' : y' ⟶ z'} {e : z ⟶ k}
    {i : y' ⟶ y} {j : z' ⟶ z}
    (h : IsSES f g) (p : Projective y)
    (t : Epi g') (v : i ≫ g = g' ≫ j)
    (u : Pass j e) (s : y ⟶ y)
    (w : s ≫ g ≫ e = 0) :
    ∃ a b, s = a ≫ f + b ≫ i := by
  obtain ⟨k,hk⟩ := u (s ≫ g) (by rw [Category.assoc,w])
  obtain ⟨b,hb⟩ := Projective.factors k g'
  have : (s - b ≫ i) ≫ g = 0 := by
    rw [Preadditive.sub_comp,Category.assoc,v,← Category.assoc,hb,hk,sub_self]
  obtain ⟨a,ha⟩ := pass_exact h.toExactPair _ this
  exact ⟨a,b,(eq_sub_iff_add_eq.mp ha).symm⟩

theorem across_edge (E : Cut Seam) (h : Room b U) (a : mass E.val ≤ b)
    (s : (V).obj D ⟶ (V).obj D) (u : D = hang R.ref U)
    (w : s ≫ enter R p n B b D ≫ go X (finish R p n B b E) D = 0) :
    ∃ a c, s = a ≫ inc (V) (W₂ p b) D + c ≫ inc (V) (edge E) D := by
  subst D
  refine two_decreases (enter_ses R p n B b ?_)
    (projective_row R p n B h.green)
    ((enter_ses R p n B b (D := hang R.ref U - (edge E).val) ?_).epi)
    ((Γmap (res _ _ _ (fromZ R p n B b))).naturality _) (pass_box R p n B b E _) s w
  · simpa using warm_cut R p h 0 (by simpa using h.nn)
  · rw [edge, ← stamp_tab]
    exact warm_cut R p h _ (by simpa [weight_tab] using a)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin
