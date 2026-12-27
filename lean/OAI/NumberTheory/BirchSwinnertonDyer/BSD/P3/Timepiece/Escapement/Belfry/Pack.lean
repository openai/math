module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RawFolio
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Folio.Sends.Two

/-!
# Grids of restrictions: many small pins

In this file we get the building blocks of the gate grid: detection using
infinitely many small gates, and the two-axis pullback property. First the
binary Chinese remainder rule. Then iteratively *pack* pins without losing
compatibility with any other data (`Agree`). This reduces the statements
to their finite analogues with large pins
(`OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/FrameGrid.lean`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Belfry
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat
open QSlot RefinesPole
open scoped Cut

variable {I : Type} [Fintype I] [LinearOrder I]
variable {P : Type} [AddCommGroup P] [Lattice P]
  [IsOrderedAddMonoid P] [Mass P ℝ] [Apart P] [Controls P]
  [HasOrdinary P] [RefinesPole P] [PoleSite P]
variable {C : Type*} [Category* C] [Abelian C]
  [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]

local notation "T" => Twist I P Seam
variable {X : Sh I (Twist I P Seam) C} {ps qs : List (Cut (Twist I P Seam))}

-- uniform frame and geometry assumptions

section
variable (X)

/-- Sections at a folio. -/
abbrev Sec (D : T) (ps) := Folio.val ⟨ps, D⟩ X

/-- Change the degree. -/
abbrev turn (ps) {D E : T} (l : D ≤ E) : Sec X D ps ⟶ Sec X E ps :=
  Folio.restrict X (Folio.le_of_subset l fun _ => id)

/-- Impose more pins. -/
abbrev post (D : T) (h : ps ⊆ qs) : Sec X D ps ⟶ Sec X D qs :=
  Folio.restrict X (Folio.le_of_subset le_rfl h)

abbrev pin (i : I) (p : Cut P) (ps : List (Cut T)) :=
  unaryCut i p :: ps

lemma sub_pin {I : Type} [Fintype I] [LinearOrder I]
    {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {ps : List (Cut (Twist I P Seam))}
    {i : I} {p : Cut P} : ps ⊆ pin i p ps := List.subset_cons_of_subset _ (.refl _)

lemma pin_mono {I : Type} [Fintype I] [LinearOrder I]
    {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {ps qs : List (Cut (Twist I P Seam))}
    {i : I} {p : Cut P} (h : ps ⊆ qs) : pin i p ps ⊆ pin i p qs :=
  List.cons_subset_cons _ h

abbrev pluck (D : T) (ps) (i : I) (p : Cut P) : Sec X D ps ⟶ Sec X D (pin i p ps) :=
  post X D sub_pin

@[reassoc]
lemma flow {I : Type} [Fintype I] [LinearOrder I]
    {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {C : Type*} [Category* C] [Abelian C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    (X : Sh I (Twist I P Seam) C)
    {a b c : Folio (Twist I P Seam)} (h : a ≤ b) (k : b ≤ c) :
    Folio.restrict X h ≫ Folio.restrict X k = Folio.restrict X (h.trans k) :=
  Folio.Sends.res_comp _ _

lemma post_grid {I : Type} [Fintype I] [LinearOrder I]
    {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {C : Type*} [Category* C] [Abelian C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    (X : Sh I (Twist I P Seam) C)
    {ps qs : List (Cut (Twist I P Seam))}
    (D) (h : ps ⊆ qs) : post X D h = gridRes X D ps qs h :=
  Folio.Sends.res_of_nat _ _ (π_res _ _ _ _)

end

variable {D : Twist I P Seam} {M : C} {i : I} {p q : Cut P}

/-- Two sections agree after imposing both sets of pins. -/
def Agree (x : M ⟶ Sec X D ps) (y : M ⟶ Sec X D qs) : Prop :=
  ∀ rs (f : ps ⊆ rs) (g : qs ⊆ rs), x ≫ post X D f = y ≫ post X D g

lemma Agree.symm {I : Type} [Fintype I] [LinearOrder I]
    {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {C : Type*} [Category* C] [Abelian C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I (Twist I P Seam) C}
    {ps qs : List (Cut (Twist I P Seam))} {D : Twist I P Seam} {M : C}
    {x : M ⟶ Sec X D ps} {y : M ⟶ Sec X D qs} (h : Agree x y) :
    Agree y x :=
  fun rs f g => (h rs g f).symm

lemma still {I : Type} [Fintype I] [LinearOrder I]
    {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {C : Type*} [Category* C] [Abelian C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I (Twist I P Seam) C}
    {x : Folio (Twist I P Seam)} (h : x ≤ x) : Folio.restrict X h = 𝟙 _ :=
  Folio.Sends.res_self _

lemma Agree.iff_of_sub {x : M ⟶ Sec X D ps} {y : M ⟶ Sec X D qs} (h : ps ⊆ qs) :
    Agree x y ↔ x ≫ post X D h = y := by
  constructor
  · intro e
    rw [e _ h (.refl _), post, still, Category.comp_id]
  · rintro rfl rs f g
    rw [Category.assoc, flow]

abbrev shed (X : Sh I T C) (D ps i) (h : p ≤ q) :
    Sec X D (pin i q ps) ⟶ Sec X D (pin i p ps) :=
  Folio.restrict X (Folio.le_of_part le_rfl (by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | h'
    · exact ⟨_, List.mem_cons_self, (Twist.unary_le_unary ..).mpr h⟩
    · exact ⟨_, List.mem_cons_of_mem _ h', le_rfl⟩))

lemma divide (A : Grid.Deck X) (D ps i) (h : apart p.val q.val) :
    IsIso (prod.lift (shed X D ps i (show p ≤ p + q from le_self_add))
      (shed X D ps i (show q ≤ p + q from le_add_self))) := by
  have u : UnitCut (QSlot X (pin i p ps)) (unaryCut i q) :=
    A.unit_apart (apart_comm.mp h) (killed X List.mem_cons_self)
  exact Folio.Sends.split _ _ (Subtype.ext (Twist.unary_add ..).symm)
    (fun _ => u.map_iso _ (sub_add_cancel ..))

private lemma Agree.add (A : Grid.Deck X) (h : apart p.val q.val)
    {x : M ⟶ Sec X D (pin i (p + q) ps)} {y : M ⟶ Sec X D qs}
    (hp : Agree (x ≫ shed X D ps i (show p ≤ p + q from le_self_add)) y)
    (hq : Agree (x ≫ shed X D ps i (show q ≤ p + q from le_add_self)) y) :
    Agree x y := by
  intro rs f g
  have : Mono (pluck X D rs i (p + q)) := by
    have l : pin i (p + q) rs ⊆ rs :=
      List.cons_subset.mpr ⟨f List.mem_cons_self, .refl _⟩
    have : IsIso (pluck X D rs i (p + q)) :=
      Folio.Sends.res_iso _ (Folio.sends X (Folio.le_of_subset le_rfl l))
    infer_instance
  rw [← cancel_mono (pluck X D rs i (p + q))]
  have := divide A D rs i h
  rw [← cancel_mono (prod.lift (shed X D rs i (show p ≤ p + q from le_self_add))
    (shed X D rs i (show q ≤ p + q from le_add_self))), prod.comp_lift, prod.comp_lift]
  congr 1
  · have e := hp (pin i p rs) (pin_mono (List.Subset.trans sub_pin f)) (List.Subset.trans g sub_pin)
    simpa only [Category.assoc, pluck, post, shed, flow] using e
  · have e := hq (pin i q rs) (pin_mono (List.Subset.trans sub_pin f)) (List.Subset.trans g sub_pin)
    simpa only [Category.assoc, pluck, post, shed, flow] using e

private lemma combine (A : Grid.Deck X) (h : apart p.val q.val)
    (x : M ⟶ Sec X D (pin i p ps)) (y : M ⟶ Sec X D (pin i q ps)) :
    ∃ z : M ⟶ Sec X D (pin i (p + q) ps),
      ∀ {rs} (w : M ⟶ Sec X D rs), Agree x w → Agree y w → Agree z w := by
  let f := shed X D ps i (show p ≤ p + q from le_self_add)
  let g := shed X D ps i (show q ≤ p + q from le_add_self)
  have : IsIso (prod.lift f g) := divide A D ps i h
  let z := prod.lift x y ≫ inv (prod.lift f g)
  have e : z ≫ prod.lift f g = prod.lift x y := by
    dsimp only [z]; rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨z, fun w a b => Agree.add A h ?_ ?_⟩
  · have ef : z ≫ f = x := by simpa only [Category.assoc, prod.lift_fst] using e =≫ prod.fst
    rwa [ef]
  · have eg : z ≫ g = y := by simpa only [Category.assoc, prod.lift_snd] using e =≫ prod.snd
    rwa [eg]

variable {G H : Set (Place ℚ)} {b : Cut ℝ}

private lemma pack (A : Grid.Deck X) (g : G.Infinite) (bpos : 0 < b.val)
    (x : (v : G) → M ⟶ Sec X D (pin i (pinCut P v b) ps)) (d : ℝ) :
    ∃ p : Cut P, d ≤ mass p.val ∧ ∃ z : M ⟶ Sec X D (pin i p ps),
      ∀ {rs} (w : M ⟶ Sec X D rs), (∀ v, Agree (x v) w) → Agree z w := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, d ≤ n * b.val :=
    ⟨_, (div_le_iff₀ bpos).mp (Nat.le_ceil _)⟩
  induction n generalizing d with
  | zero =>
    obtain ⟨v, hv⟩ := g.nonempty
    exact ⟨_, by rw [mass_pinCut]; push_cast at hn; linarith, x ⟨v, hv⟩, fun _ h => h _⟩
  | succ n ih =>
    obtain ⟨p, l, z, a⟩ := ih _ le_rfl
    obtain ⟨v, hv, h⟩ := ((Set.infinite_iff_frequently_cofinite.mp g).and_eventually
      (eventually_apart p.val)).exists
    obtain ⟨z', a'⟩ := combine A (h b.val) z (x ⟨v, hv⟩)
    refine ⟨_, ?_, z', fun w e => a' w (a w e) (e _)⟩
    simp
    push_cast at hn
    exact hn.trans ((le_of_eq (by rw [add_mul, one_mul])).trans (add_le_add_left l b.val))

/-- A partial grid of pins, at most one per axis. -/
structure Rack (vs : List I) (ps : List (Cut T)) : Prop where
  gates : Gates Twist.rectangleHom vs ps
  nodup : vs.Nodup

namespace Rack

variable {vs : List I} (R : Rack vs ps) (A : Grid.Deck X)

lemma add {I : Type} [Fintype I] [LinearOrder I]
    {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {ps : List (Cut (Twist I P Seam))} {i : I} {vs : List I} (R : Rack vs ps)
    (hi : i ∉ vs) (p) : Rack (i :: vs) (pin i p ps) :=
  ⟨.cons ⟨p, rfl⟩ R.gates, .cons hi R.nodup⟩

lemma regular {I : Type} [Fintype I] [LinearOrder I]
    {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {C : Type*} [Category* C] [Abelian C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I (Twist I P Seam) C}
    {ps : List (Cut (Twist I P Seam))} {vs : List I} (R : Rack vs ps)
    (A : Grid.Deck X) :
    Regular X ps := A.1.gates_regular A.2.choose_spec R.gates R.nodup

include R A

lemma mono (hi : i ∉ vs) {a} (ha : D.seam.Fits Set.univ a)
    (m : a i + D.width i ≤ mass p.val) :
    Mono (pluck X D ps i p) := by
  unfold pluck pin
  rw [post_grid, gridRes_cons]
  exact A.1.detect A.2.choose_spec R.gates R.nodup ha hi p (by simpa)

/-- Detection by an infinite set of small gates in one direction. -/
lemma hear (hi : i ∉ vs) (g : G.Infinite) (bpos : 0 < b.val)
    {x y : M ⟶ Sec X D ps}
    (h : ∀ v : G, x ≫ pluck X D ps i (pinCut P v b) = y ≫ pluck X D ps i (pinCut P v b)) :
    x = y := by
  obtain ⟨a, ha⟩ := D.seam.exists_fits
  obtain ⟨p, m, z, hz⟩ := pack A g bpos (fun v => y ≫ pluck X D ps i _) (a i + D.width i)
  have := R.mono A hi ha m
  have e := hz x (fun v => ((Agree.iff_of_sub sub_pin).mpr (h v)).symm)
  have f := hz y (fun _ => ((Agree.iff_of_sub sub_pin).mpr rfl).symm)
  exact (cancel_mono (pluck X D ps i p)).mp
    (((Agree.iff_of_sub sub_pin).mp e.symm).trans ((Agree.iff_of_sub sub_pin).mp f.symm).symm)

variable {j : I}

lemma pb (hi : i ∉ vs) (hj : j ∉ vs) (ne : i ≠ j)
    {a} (ha : D.seam.Fits Set.univ a)
    (m : a i + D.width i ≤ mass p.val) (n : a j + D.width j ≤ mass q.val) :
    IsPullback (pluck X D ps i p) (pluck X D ps j q)
      (post X D (pin_mono sub_pin)) (pluck X D (pin j q ps) i p) := by
  have r := (R.add hj q).add (i := i) (by simp [ne, hi]) p
  unfold pluck
  rw [post_grid, post_grid, post_grid, post_grid]
  exact (R.gates.lowerBand A.1.freePoles (A.1.toInertia.lowerBand ha) (by simp)).pullback
    ⟨trivial, p, rfl, by simpa⟩ ⟨trivial, q, rfl, by simpa⟩ r.nodup (r.regular A)

/-- Two-axis pullback principle, with infinitely many small gates.
Here we only need that the first of the two compatible families lifts. -/
lemma chime (hi : i ∉ vs) (hj : j ∉ vs) (ne : i ≠ j)
    (g : G.Infinite) (h : H.Infinite) (bpos : 0 < b.val)
    (x : (v : G) → M ⟶ Sec X D (pin i (pinCut P v b) ps))
    (y : (v : H) → M ⟶ Sec X D (pin j (pinCut P v b) ps))
    (e : ∀ u v, Agree (x u) (y v)) :
    ∃ z : M ⟶ Sec X D ps,
      ∀ u : G, z ≫ pluck X D ps i (pinCut P u b) = x u := by
  obtain ⟨a, ha⟩ := D.seam.exists_fits
  obtain ⟨p, m, x', ex⟩ := pack A g bpos x (a i + D.width i)
  obtain ⟨q, n, y', ey⟩ := pack A h bpos y (a j + D.width j)
  have f (u) : Agree (x u) y' := (ey _ fun v => (e u v).symm).symm
  obtain ⟨z, -, hz⟩ := (R.pb A hi hj ne ha m n).exists_lift _ _ (ex _ f _ _ _)
  refine ⟨z, fun u => ?_⟩
  let l := pinCut P u b
  have := (R.add hi l).mono A (by simp [Ne.symm ne, hj]) ha n
  rw [← cancel_mono (pluck X D (pin i l ps) j q),
    show x u ≫ _ = _ from f u _ sub_pin (pin_mono sub_pin), ← hz]
  simp only [Category.assoc, pluck, post, flow]

end Rack

/-! ## The grid array -/

/-- There is just one loose axis. -/
structure Hole (vs : List I) (i : I) : Prop where
  free : i ∉ vs
  other : ∀ j, i ≠ j → j ∈ vs

abbrev Hand (I : Type) := List (I × Place ℚ)

variable {S : I → Set (Place ℚ)} {vs : List I} {h k : Hand I}

def axes (vs : List I) (h : Hand I) := h.map Prod.fst ++ vs
def pins (b : Cut ℝ) (ps : List (Cut T)) (h : Hand I) : List (Cut T) :=
  h.map (fun a => unaryCut a.1 (pinCut P a.2 b)) ++ ps

lemma pins_cons {I : Type} [Fintype I] [LinearOrder I]
    {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {ps : List (Cut (Twist I P Seam))} {b : Cut ℝ} {h : Hand I}
    (i v) : pins b ps ((i, v) :: h) = pin i (pinCut P v b) (pins b ps h) :=
  rfl

lemma pins_mono {I : Type} [Fintype I] [LinearOrder I]
    {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {ps : List (Cut (Twist I P Seam))} {b : Cut ℝ} {h k : Hand I}
    (e : h ⊆ k) : pins b ps h ⊆ pins b ps k := by
  unfold pins
  exact List.append_subset.mpr ⟨List.Subset.trans (List.map_subset _ e) (by simp), by simp⟩

structure Fits (S : I → Set (Place ℚ)) (vs : List I) (h : Hand I) : Prop where
  nd : (axes vs h).Nodup
  loc : ∀ i v, (i, v) ∈ h → v ∈ S i

structure Full (S : I → Set (Place ℚ)) (vs : List I) (h : Hand I) : Prop
    extends Fits S vs h where
  all : ∀ i, i ∈ axes vs h

lemma Fits.add {I : Type} [Fintype I] [LinearOrder I]
    {i : I} {S : I → Set (Place ℚ)} {vs : List I} {h : Hand I}
    (r : Fits S vs h) (hi : i ∉ axes vs h) (v : S i) :
    Fits S vs ((i, v.val) :: h) :=
  ⟨.cons hi r.nd, fun j w e => by
    rcases List.mem_cons.mp e with e | e
    · injection e; subst_vars; exact v.2
    · exact r.loc j w e⟩

lemma Fits.fill (r : Fits S vs h) (hi : Hole (axes vs h) i) (v : S i) :
    Full S vs ((i, v.val) :: h) :=
  ⟨r.add hi.free v, fun j => if e : i = j then List.mem_cons.mpr (.inl e.symm)
    else List.mem_cons.mpr (.inr (hi.other j e))⟩

lemma Fits.rack {I : Type} [Fintype I] [LinearOrder I]
    {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {ps : List (Cut (Twist I P Seam))} {S : I → Set (Place ℚ)} {vs : List I} {h : Hand I}
    (r : Fits S vs h) (R : Rack vs ps) (b) :
    Rack (axes vs h) (pins b ps h) := by
  refine ⟨?_, r.nd⟩
  clear r
  induction h with
  | nil => exact R.gates
  | cons a h ih => exact .cons ⟨pinCut P a.2 b, rfl⟩ ih

lemma Full.find {I : Type} [Fintype I] [LinearOrder I]
    {i : I} {S : I → Set (Place ℚ)} {vs : List I} {h k : Hand I}
    (r : Full S vs k) (hi : i ∉ axes vs h) (e : h ⊆ k) :
    ∃ v : S i, (i, v.val) :: h ⊆ k := by
  rcases List.mem_append.mp (r.all i) with l | l
  · obtain ⟨⟨_, v⟩, m, rfl⟩ := List.mem_map.mp l
    exact ⟨⟨v, r.loc _ _ m⟩, List.cons_subset.mpr ⟨m, e⟩⟩
  · exact (hi (List.mem_append.mpr (.inr l))).elim

@[elab_as_elim]
private lemma Hands {motive : Hand I → Prop} (S : I → Set (Place ℚ)) (vs : List I)
    (full : ∀ h, Full S vs h → motive h)
    (step : ∀ h, Fits S vs h → (i : I) → i ∉ axes vs h →
      (∀ j, j ∉ axes vs h → ∀ v : S j, motive ((j, v.val) :: h)) → motive h)
    (h) (r : Fits S vs h) : motive h := by
  suffices ∀ n, Fintype.card I ≤ (axes vs h).length + n → motive h
    from this _ (Nat.le_add_left _ _)
  intro n
  induction n using Nat.strong_induction_on generalizing h with
  | h n ih =>
    intro l
    by_cases f : ∀ i, i ∈ axes vs h
    · exact full _ ⟨r, f⟩
    push Not at f
    obtain ⟨i, hi⟩ := f
    refine step h r i hi fun j hj v => ?_
    have l' := (r.add hj v).nd.length_le_card
    change (axes vs h).length + 1 ≤ _ at l'
    exact ih (n - 1) (by omega) _ (r.add hj v)
      (show _ ≤ (axes vs h).length + 1 + (n - 1) by omega)

namespace Rack
variable (R : Rack vs ps) (A : Grid.Deck X) (s : ∀ i, (S i).Infinite) (bpos : 0 < b.val)
include R A s bpos

private lemma hear_full_aux (r : Fits S vs h) :
    ∀ (x y : M ⟶ Sec X D (pins b ps h)),
      (∀ k (_ : Full S vs k) (e : h ⊆ k),
        x ≫ post X D (pins_mono e) = y ≫ post X D (pins_mono e)) → x = y := by
  refine Hands S vs ?_ ?_ h r
  · intro h f x y m
    simpa only [post, still, Category.comp_id] using m _ f (.refl _)
  · intro h r i hi ih x y m
    refine (r.rack R b).hear A hi (s i) bpos fun v => ih _ hi v _ _ fun k f e => ?_
    simpa only [Category.assoc, pluck, post, pins_cons, flow] using m _ f (List.cons_subset.mp e).2

lemma hear_full {x y : M ⟶ Sec X D ps}
    (m : ∀ k, Full S vs k →
      x ≫ post X D (pins_mono (b := b) (List.nil_subset k)) =
      y ≫ post X D (pins_mono (List.nil_subset k))) :
    x = y :=
  R.hear_full_aux A s bpos (h := []) ⟨R.nodup, by simp⟩ x y (fun _ f _ => m _ f)

lemma chorus
    (x : (h : Hand I) → Full S vs h → (M ⟶ Sec X D (pins b ps h)))
    (perm : ∀ {h k} (e : h ⊆ k) (f g),
      x h f ≫ post X D (pins_mono e) = x k g)
    (line : ∀ h (r : Fits S vs h) i (hi : Hole (axes vs h) i),
      ∃ z : M ⟶ Sec X D (pins b ps h), ∀ v : S i,
        z ≫ pluck X D _ i (pinCut P v b) = x _ (r.fill hi v)) :
    ∃ z : M ⟶ Sec X D ps, ∀ h f,
      z ≫ post X D (pins_mono (List.nil_subset h)) = x h f := by
  let L h (z : M ⟶ Sec X D (pins b ps h)) :=
    ∀ k f (e : h ⊆ k), z ≫ post X D (pins_mono e) = x k f
  suffices ∃ z, L [] z from this.imp (fun _ l k f => l k f (List.nil_subset _))
  refine Hands S vs ?_ ?_ [] ⟨R.nodup, by simp⟩
  · exact fun h f => ⟨x h f, fun _ _ e => perm e _ _⟩
  intro h r i hi ih
  suffices ∃ z : M ⟶ Sec X D (pins b ps h), ∀ v : S i,
      L ((i, v.val) :: h) (z ≫ pluck X D _ i _) by
    obtain ⟨z, l⟩ := this
    refine ⟨z, fun k f e => ?_⟩
    obtain ⟨v, e'⟩ := f.find hi e
    simpa only [Category.assoc, pluck, post, pins_cons, flow] using l v k f e'
  by_cases alone : ∀ j, i ≠ j → j ∈ axes vs h
  · obtain ⟨z, e⟩ := line h r i ⟨hi, alone⟩
    refine ⟨z, fun v => ?_⟩
    erw [e v]
    exact fun _ _ e => perm e _ _
  push Not at alone
  obtain ⟨j, ne, hj⟩ := alone
  choose u hu using ih i hi
  choose y hy using ih j hj
  suffices e : ∀ v w, Agree (u v) (y w) by
    obtain ⟨z, l⟩ := (r.rack R b).chime A hi hj ne (s i) (s j) bpos u y e
    exact ⟨z, fun v => by erw [l v]; exact hu v⟩
  intro v w
  let k := (j, w.val) :: (i, v.val) :: h
  have rk : Fits S vs k := (r.add hi v).add
    (show j ∉ i :: axes vs h by simp [Ne.symm ne, hj]) w
  have a : _ ⊆ k := List.subset_cons_of_subset _ (.refl _)
  have c : (j, w.val) :: h ⊆ k := by simp [k]
  have e : u v ≫ post X D (pins_mono a) = y w ≫ post X D (pins_mono c) := by
    refine R.hear_full_aux A s bpos rk _ _ fun l f d => ?_
    simpa only [Category.assoc, post, flow] using
      (hu v l f (List.Subset.trans a d)).trans (hy w l f (List.Subset.trans c d)).symm
  intro rs l m
  have e' : pins b ps k ⊆ rs := List.cons_subset.mpr ⟨m List.mem_cons_self, l⟩
  simpa only [Category.assoc, post, flow] using e =≫ post X D e'

end Rack

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Belfry
