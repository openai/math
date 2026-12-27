module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.Move
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Blades

/-!
# Moving divisors for the bridge

Assemble a configured collection of divisor tables, in the scene formalism.
All table centers move with tracking, all sections likewise. Used for the
disk estimates under collision (and in the static case).

-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter BSD.Common

namespace BSD.P4.Slicing

open Interp

local notation "Ω" => AlgebraicClosure ℚ

attribute [local instance] Site.j_open

variable {I : Type} {S : Scene I} {W : Site}

/-- A moving divisor. -/
structure Sheet (S : Scene I) (P : Pen W) (J : Type) where
  d : Option I → Divisor P J
  mult : J → ℕ
  mult_eq (i) : (d i).mult = mult
  vec : S.scalar.Vec (d none).U (fun i => (d (some i)).U)
  tracks (j) : S.scalar.Tracks W.U ((d none).pt j) (fun i => (d (some i)).pt j)

variable {P : Pen W} {J : Type}

namespace Sheet

/-- The moving divisor is away from branch. -/
def Clean (D : Sheet S P J) : Prop :=
  ∀ i j, P.S.app ((D.d i).center j) ≠ 0

/-- A constant sheet. -/
def fixed (S : Scene I) (d : Divisor P J) : Sheet S P J where
  d _ := d
  mult := d.mult
  mult_eq _ := rfl
  vec := Control.vec_const _
  tracks _ := S.scalar.tracks_fixed _ _

end Sheet

/-- Static branch divisor. -/
structure Stock (W : Site) where
  pen : Pen W
  Branch : Type
  [finite_branch : Finite Branch]
  refDiv : Divisor pen Branch
  isBranch (j) : pen.S.app (refDiv.center j) = 0

attribute [instance] Stock.finite_branch

variable {B : Stock W}

/-- Four sheets. -/
structure Folio (S : Scene I) (B : Stock W) where
  J : Entry → Type
  [finite (e) : Finite (J e)]
  table (e) : Sheet S B.pen (J e)
  clean (e) : (table e).Clean
  ok (a) : J (.first a) → Prop
  select : J .middle → Bool
  lastNonempty : Nonempty (J .last)

  active (a) : ∃ j, ok a j
  mass : ℕ
  first_mult (a j) : ok a j → (table (.first a)).mult j = mass
  heavier (k) : mass < (table .last).mult k

attribute [instance] Folio.finite

/-- Combinatorial conditions at a snapshot. -/
structure Folio.Fits (F : Folio S B) (i : Option I) (x z : W.U.pts Ω) : Prop where
  first (a j) : F.ok a j → ((F.table (.first a)).d i).pt j = x
  last (j) : ((F.table .last).d i).pt j = z
  kill (a j) : ¬ F.ok a j →
    ∃ k, ((F.table .middle).d i).pt k = ((F.table (.first a)).d i).pt j ∧
      (F.table .middle).mult k = (F.table (.first a)).mult j ∧ F.select k ≠ a


open Sch LineBundle.Section

private def clear (P : Pen W) (x : W.U.pts Ω) : Prop :=
  P.R.app (W.j.onPts Ω x) ≠ 0 ∧ P.S.app (W.j.onPts Ω x) ≠ 0

private lemma clear_sheet (D : Sheet S P J) (h : D.Clean) (i j) :
    clear P ((D.d i).pt j) :=
  ⟨(D.d i).nonzero j, h i j⟩

private lemma eventually_clear {x : W.U.pts Ω} {y : I → W.U.pts Ω}
    (hx : clear P x) (h : S.scalar.Tracks W.U x y) :
    ∀ᶠ i in S.base, clear P (y i) := by
  unfold clear at *
  simp_rw [← mem_basicOpen_field] at *
  exact ((h.map W.j).eventually_open _ hx.1).and
    ((h.map W.j).eventually_open _ hx.2)


private def mkDivisor {s : P.L.Section} {x : J → W.U.pts Ω} {m : J → ℕ}
    (pos : ∀ j, 0 < m j) (hr : s.Realizes (W.j.onPts Ω ∘ x) m)
    (hc : ∀ j, P.R.app (W.j.onPts Ω (x j)) ≠ 0) :
    Divisor P J where
  U := s
  pt := x
  inj := hr.inj
  mult := m
  pos := pos
  order := hr.order
  all := hr.all
  nonzero := hc

/-- Anchor and eventually moving. -/
private def both (S : Scene I) : Filter (Option I) :=
  pure none ⊔ map some S.base


private structure Seed (W : Site) (x z : W.U.pts Ω) (d : ℕ) where
  P : Pen W
  degree : P.L.degree = 3 * d
  initial : clear P x
  refDiv : Divisor P (Fin (3*d))
  branch (j) : P.S.app (refDiv.center j) = 0
  last : Divisor P Unit
  terminal (j) : last.pt j = z
  weight (j) : last.mult j = 3*d
  clean (j) : P.S.app (last.center j) ≠ 0

private lemma seed (x z : W.U.pts Ω) {d : ℕ} (hd : 2 * W.B.genus < d) :
    Nonempty (Seed W x z d) := by
  obtain ⟨L,s,hs⟩ := exists_realizes
    (Function.injective_of_subsingleton (W.j.onPts Ω ∘ fun _ : Unit => z))
    (fun _ => 3*d)
  have he : L.degree = 3 * d := by simpa using hs.degree
  have hl : 2 * (W.B.genus : ℤ) < L.degree := by omega
  let D := insert (W.j.onPts Ω x) (insert (W.j.onPts Ω z) (Set.range (W.j.onPts Ω))ᶜ)
  have hD : D.Finite := ((finite_compl_range W.j x).insert _).insert _
  obtain ⟨r,hr,hr',hra⟩ := exists_simple_avoiding L hl hD
  obtain ⟨t,ht,ht',hta⟩ := exists_simple_avoiding L hl (hD.union (finite_vanish hr))
  let P : Pen W := {
    L := L
    R := r
    S := t
    positive := by omega
    simple_R := hr'
    simple_S := ht'
    zeros_R := fun y hy =>
      of_not_not (fun h => hra y (.inr (.inr h)) hy)
    zeros_S := fun y hy =>
      of_not_not (fun h => hta y (.inl (.inr (.inr h))) hy)
    disjoint := fun y hy => hta y (.inr hy) }
  have hc (y) (hy : W.j.onPts Ω y ∈ D) : clear P y :=
    ⟨hra _ hy,hta _ (.inl hy)⟩
  have hz := hc z (.inr (.inl rfl))
  obtain ⟨v,hv⟩ := realizes_simple (s := P.S) ht (3*d) (by exact_mod_cast he) ht'
  choose w hw using fun j => P.zeros_S _ (hv.vanish j Nat.zero_lt_one)
  rw [← show W.j.onPts Ω ∘ w = v from funext hw] at hv
  exact ⟨{
    P := P
    degree := he
    initial := hc x (.inl rfl)
    refDiv := mkDivisor (fun _ => Nat.zero_lt_one) hv
      (fun j h => P.disjoint _ h (hv.vanish j Nat.zero_lt_one))
    branch := fun j => hv.vanish j Nat.zero_lt_one
    last := mkDivisor (fun _ => by omega) hs (fun _ => hz.1)
    terminal := fun _ => rfl
    weight := fun _ => rfl
    clean := fun _ => hz.2 }⟩

private lemma extend [Fintype J] (x : Option I → J → W.U.pts Ω)
    (hx : Function.Injective (x none))
    (hc : ∀ j, clear P (x none j))
    (ht : ∀ j, S.scalar.Tracks W.U (x none j) (fun i => x (some i) j))
    (m : J → ℕ) (hm : ∀ j, 0 < m j) {d : ℕ}
    (he : P.L.degree = ↑(∑ j, m j) + d) (hd : 2 * W.B.genus < d)
    {A : Set (W.B.pts Ω)} (ha : A.Finite) (x₀ : W.U.pts Ω) :
    ∃ D : Sheet S P (J ⊕ Fin d), D.Clean ∧
      D.mult = Sum.elim m (fun _ => 1) ∧
      (∀ j, (D.d none).center (.inr j) ∉ A) ∧
      ∀ᶠ i in both S, ∀ j, (D.d i).pt (.inl j) = x i j := by
  have hr : P.R ≠ 0 := by
    intro h
    have := P.simple_R (W.j.onPts Ω x₀)
    rw [h, order_zero] at this
    exact (by decide : ¬ (⊤ : ℕ∞) ≤ 1) this
  have hs : P.S ≠ 0 := by
    intro h
    have := P.simple_S (W.j.onPts Ω x₀)
    rw [h, order_zero] at this
    exact (by decide : ¬ (⊤ : ℕ∞) ≤ 1) this
  obtain ⟨u,v,hu,hv⟩ := extend_realizes P.L
    ((W.j.app_injective_of_mono _).comp hx) m d he hd
    (((ha.union (finite_vanish hr)).union (finite_vanish hs)).union (finite_compl_range W.j x₀))
  choose z hz using fun j => (show v j ∈ Set.range (W.j.onPts Ω) from
    of_not_not fun h => hv j (.inr h))
  obtain rfl : v = W.j.onPts Ω ∘ z := (funext hz).symm
  have hclear (j) : clear P (Sum.elim (x none) z j) := by
    rcases j with j | j
    · exact hc j
    exact ⟨fun h => hv j (.inl (.inl (.inr h))), fun h => hv j (.inl (.inr h))⟩
  rw [← Sum.comp_elim] at hu
  obtain ⟨g,w,hg,hw,hmove⟩ := Scene.lift_realizes_open W.j P.R
    (fun j => (hclear j).1) (by omega) hu (y := fun i => x (some i)) ht
  let pt i := Sum.elim (x (some i)) (w i)
  have hpt (j) : S.scalar.Tracks W.U (Sum.elim (x none) z j) (fun i => pt i j) := by
    rcases j with j | j
    · exact ht j
    · exact hw j
  let n := Sum.elim m (fun _ : Fin d => 1)
  let valid (a : P.L.Section × (J ⊕ Fin d → W.U.pts Ω)) :=
    a.1.Realizes (W.j.onPts Ω ∘ a.2) n ∧ ∀ j, clear P (a.2 j)
  obtain ⟨a,ha₀,hvalid,haye⟩ := patch_valid
    (show valid (u,Sum.elim (x none) z) from ⟨hu,hclear⟩)
    (show ∀ᶠ i in S.base, valid (g i,pt i) from hmove.and
      (eventually_all.mpr (fun j => eventually_clear (hclear j) (hpt j))))
  have pos : ∀ j, 0 < n j := by rintro (j | j); exact hm j; exact Nat.zero_lt_one
  let D : Sheet S P (J ⊕ Fin d) := {
    d i := mkDivisor pos (hvalid i).1 (fun j => ((hvalid i).2 j).1)
    mult := n
    mult_eq _ := rfl
    vec := by
      change S.scalar.Vec (a none).1 (fun i => (a (some i)).1)
      rw [ha₀]
      exact hg.congr (haye.mono fun _ h => congrArg Prod.fst h.symm)
    tracks j := by
      change S.scalar.Tracks W.U ((a none).2 j) (fun i => (a (some i)).2 j)
      rw [ha₀]
      exact (hpt j).congr (haye.mono fun _ h => congrArg (fun v => v.2 j) h.symm) }
  refine ⟨D,fun i j => ((hvalid i).2 j).2,rfl,?_,?_⟩
  · intro j
    change W.j.onPts Ω ((a none).2 (.inr j)) ∉ A
    rw [ha₀]
    exact fun h => hv j (.inl (.inl (.inl h)))
  · change ∀ᶠ i in both S, ∀ j, (a i).2 (.inl j) = _
    rw [both, eventually_sup, eventually_pure, eventually_map]
    exact ⟨by rw [ha₀]; intro; rfl, haye.mono fun _ h => by rw [h]; intro; rfl⟩

private def Seed.stock {x z : W.U.pts Ω} {d : ℕ} (s : Seed W x z d) : Stock W where
  pen := s.P
  Branch := Fin (3*d)
  refDiv := s.refDiv
  isBranch := s.branch

private abbrev rows (r u : ℕ) : Entry → Type
  | .first _ => Unit ⊕ Fin r
  | .middle => (Fin r ⊕ Fin r) ⊕ Fin u
  | .last => Unit

private lemma make_folio {x : Option I → W.U.pts Ω} (z : W.U.pts Ω)
    (ht : S.scalar.Tracks W.U (x none) (fun i => x (some i))) {d : ℕ}
    (s : Seed W (x none) z d)
    (m r u : ℕ) (hr : 2 * W.B.genus < r) (hu : 2 * W.B.genus < u)
    (h₁ : m + r = 3 * d) (h₂ : 2 * r + u = 3 * d) :
    ∃ F : Folio S s.stock, F.mass = m ∧ ∀ᶠ i in both S, F.Fits i (x i) z := by
  have he := s.degree
  have main := fun {A} (ha : Set.Finite A) => extend (fun i (_ : Unit) => x i)
    (Function.injective_of_subsingleton _) (fun _ => s.initial) (fun _ => ht)
    (fun _ => m) (fun _ => by omega) (by simp [he]; omega) hr ha z
  obtain ⟨L,cL,mL,-,eL⟩ := main Set.finite_empty
  obtain ⟨R,cR,mR,apart,eR⟩ := main (Set.finite_range (L.d none).center)
  let pair i := Sum.elim (fun j => (L.d i).pt (.inr j)) (fun j => (R.d i).pt (.inr j))
  have inj : Function.Injective (pair none) := by
    rw [show pair none = Sum.elim _ _ from rfl, Sum.elim_injective]
    refine ⟨?_, ?_, ?_⟩
    · exact fun _ _ h => Sum.inr.inj ((L.d _).inj (congrArg _ h))
    · exact fun _ _ h => Sum.inr.inj ((R.d _).inj (congrArg _ h))
    exact fun j k h => apart k ⟨.inr j, congrArg _ h⟩
  have clear0 (j) : clear s.P (pair none j) := by
    rcases j with j | j
    · exact clear_sheet _ cL _ _
    · exact clear_sheet _ cR _ _
  have track (j) : S.scalar.Tracks W.U (pair none j) (fun i => pair (some i) j) := by
    rcases j with j | j
    · exact L.tracks _
    · exact R.tracks _
  obtain ⟨M,cM,mM,-,eM⟩ := extend pair inj clear0 track (fun _ => 1) (fun _ => by decide)
    (by simp [he]; omega) hu Set.finite_empty z
  let table (e : Entry) : Sheet S s.P (rows r u e) :=
    match e with
    | .first false => L
    | .first true => R
    | .last => .fixed S s.last
    | .middle => M
  let F : Folio S s.stock := {
    J := rows r u
    finite e := by cases e <;> unfold rows <;> infer_instance
    table := table
    clean := by
      rintro ((_ | _) | _ | _)
      · exact cL
      · exact cR
      · exact fun _ => s.clean
      · exact cM
    ok _ := Sum.elim (fun _ => True) (fun _ => False)
    select := Sum.elim (Sum.elim (fun _ => true) (fun _ => false)) (fun _ => true)
    lastNonempty := ⟨()⟩
    active _ := ⟨Sum.inl (), trivial⟩
    mass := m
    first_mult := by
      rintro a (j | j) h
      · cases a
        · change L.mult _ = m; rw [mL]; rfl
        · change R.mult _ = m; rw [mR]; rfl
      · exact False.elim h
    heavier k := by change m < s.last.mult k; rw [s.weight]; omega }
  refine ⟨F,rfl,?_⟩
  filter_upwards [eL,eR,eM] with i hL hR hM
  constructor
  · rintro a (j | j) h
    · cases a
      · exact hL j
      · exact hR j
    · exact False.elim h
  · exact s.terminal
  · rintro a (j | j) h
    · exact (h trivial).elim
    cases a
    · refine ⟨Sum.inl (.inl j), hM (.inl j), ?_, Bool.noConfusion⟩
      change M.mult _ = L.mult _
      rw [mM,mL]
      rfl
    · refine ⟨Sum.inl (.inr j), hM (.inr j), ?_, Bool.noConfusion⟩
      change M.mult _ = R.mult _
      rw [mM,mR]
      rfl

theorem exists_pair (W : Site) (x z : W.U.pts Ω) {y : I → W.U.pts Ω}
    (ht : S.scalar.Tracks W.U x y) :
    ∃ (B : Stock W) (F : Bool → Folio S B), (F false).mass < (F true).mass ∧
      ∀ a, (F a).Fits none x z ∧ ∀ᶠ i in S.base, (F a).Fits (some i) (y i) z := by
  let d := 2 * W.B.genus + 2
  obtain ⟨s⟩ := seed x z (d := d) (by omega)
  let x' : Option I → W.U.pts Ω
    | none => x
    | some i => y i
  obtain ⟨F,hF,fit⟩ := make_folio (x := x') z ht s (2*d) d d
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨F',hF',fit'⟩ := make_folio (x := x') z ht s (2*d+1) (d-1) (d+2)
    (by omega) (by omega) (by omega) (by omega)
  refine ⟨s.stock, fun a => if a then F' else F, ?_, ?_⟩
  · change F.mass < F'.mass; omega
  · rw [both,eventually_sup,eventually_pure,eventually_map] at fit fit'
    rintro (_ | _)
    · exact fit
    · exact fit'

theorem exists_folio (W : Site) (x z : W.U.pts Ω) {y : I → W.U.pts Ω}
    (ht : S.scalar.Tracks W.U x y) :
    ∃ (B : Stock W) (F : Folio S B), F.Fits none x z ∧
      ∀ᶠ i in S.base, F.Fits (some i) (y i) z := by
  obtain ⟨B,F,-,fit⟩ := exists_pair W x z ht
  exact ⟨B,F false,fit false⟩

end BSD.P4.Slicing

end OAI.NumberTheory.BirchSwinnertonDyer
