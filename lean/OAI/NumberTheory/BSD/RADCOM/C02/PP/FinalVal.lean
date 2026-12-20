module
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.First

/-! # Revaluation by catalytic fixed point -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PP

open Obj Set


open Layout Filter
open scoped Topology

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}
variable {E : Env X} [E.Laws]


/-! ## Orbit closure -/

/-- Catalytic orbit. -/
def orbit (E : Env X) [E.Laws] : Set (Value E) :=
  {v | ∃ A L, ∃ P : Obj E A L, v = spin P (firstVal E)}

/-- Membership in the orbit closure. -/
def Reach (v : Value E) := v ∈ closure (orbit E)

lemma reach_spin_first (P : Obj E A L) : Reach (spin P (firstVal E)) :=
  subset_closure (s := orbit E) ⟨_, _, P, rfl⟩

lemma reach_first (E : Env X) [E.Laws] : Reach (firstVal E) := by
  rw [← (regular_first E).spin_atom (Env.Laws.gen_o (Rows.unit ι) .empty)]
  exact reach_spin_first _

namespace Reach

variable {v : Value E}

lemma elim_closed (h : Reach v) {R : Value E → Prop} (hc : IsClosed {w | R w})
    (k : ∀ ⦃A L⦄ (P : Obj E A L), R (spin P (firstVal E))) :
    R v :=
  (closure_minimal (s := orbit E)
    (by rintro _ ⟨_,_,P,rfl⟩; exact k P) hc) h

lemma spin_reach (h : Reach v) (P : Obj E A L) : Reach (spin P v) := by
  refine h.elim_closed (R := fun w => Reach (spin P w))
    (isClosed_closure.preimage (continuous_spin P)) ?_
  intro _ _ Q
  rw [(regular_first E).spin_spin]
  exact reach_spin_first _

lemma regular (h : Reach v) : Regular v :=
  h.elim_closed closed_regular fun _ _ P => (regular_first E).regular_spin P

lemma spin_first_spot {P : Obj E A L} {Q : Obj E B M} (s : Spot P) (t : Spot Q) :
    spin P (firstVal E) Q = firstVal E Q := by
  rw [spin_apply, first_ten s t, add_sub_cancel_left]

lemma spot_le (h : Reach v) {Q : Obj E B M} (t : Spot Q) :
    v Q ≤ firstVal E Q := by
  refine h.elim_closed (R := fun w => w Q ≤ firstVal E Q)
    (isClosed_le (continuous_value Q) continuous_const) ?_
  intro A L P
  obtain ⟨_, b, Y, s, rfl⟩ := P.restrict
  have k := (regular_first E).spin_ge (.std b) Y t
  rw [spin_first_spot s t, spin_first_spot (s.project _) t, mass_sum, add_mul] at k
  exact (mul_le_mul_iff_right₀ (mass_pos A)).mp (le_of_add_le_add_left k)

lemma δ_atom (h : Reach v) {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) :
    δ v (atom hx) (atom hy) ≤ δ (firstVal E) (atom hx) (atom hy) := by
  rw [δ, δ, h.regular.atom_eq, first_atom]
  exact sub_le_sub (h.spot_le (spot_sup ..)) le_rfl

end Reach

lemma reach_bound_δ (P : Obj E A L) :
    ∃ K : ℝ, ∀ ⦃v : Value E⦄, Reach v →
      mass A * δ v 0 P ≤ K ∧ mass A * δ v P 0 ≤ K := by
  refine generate (fun A P => ∃ K : ℝ, ∀ ⦃v : Value E⦄, Reach v →
    mass A * δ v 0 P ≤ K ∧ mass A * δ v P 0 ≤ K) ?_ ?_ P
  · intro A x hx
    rw [← origin]
    exact ⟨_, fun _ h =>
      ⟨le_max_of_le_left (mul_le_mul_of_nonneg_left (h.δ_atom ..) (mass_pos A).le),
       le_max_of_le_right (mul_le_mul_of_nonneg_left (h.δ_atom ..) (mass_pos A).le)⟩⟩
  · rintro A B b P ⟨K,hK⟩
    constructor
    · refine ⟨K, fun _ h => ?_⟩
      rw [← proj_zero (.std b)]
      exact ⟨(h.regular.δ_proj ..).trans (hK h).1, (h.regular.δ_proj ..).trans (hK h).2⟩
    · refine ⟨K, fun _ h => ?_⟩
      rw [← ker_zero (.std b)]
      exact ⟨(h.regular.δ_ker ..).trans (hK h).1, (h.regular.δ_ker ..).trans (hK h).2⟩

lemma reach_bounded (P : Obj E A L) :
    ∃ K : ℝ, ∀ ⦃v : Value E⦄, Reach v → v P ∈ Icc (-K) K := by
  obtain ⟨K,hK⟩ := reach_bound_δ P
  refine ⟨K / mass A, fun v h => ?_⟩
  have r := h.regular
  constructor
  · rw [neg_le, ← zero_sub, ← r.zero A L]
    exact (r.le_δ ..).trans ((le_div_iff₀' (mass_pos A)).mpr (hK h).2)
  · rw [← sub_zero (v P), ← r.zero A L]
    exact (r.le_δ ..).trans ((le_div_iff₀' (mass_pos A)).mpr (hK h).1)

lemma reach_compact (E : Env X) [E.Laws] : IsCompact (closure (orbit E)) := by
  let K {A L} (P : Obj E A L) := (reach_bounded P).choose
  have h : IsCompact {v : Value E | ∀ A L (P : Obj E A L), v P ∈ Icc (-K P) (K P)} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ =>
      isCompact_pi_infinite fun _ => isCompact_Icc
  exact h.of_isClosed_subset isClosed_closure fun _ hv _ _ P =>
    (reach_bounded P).choose_spec hv

/-! ## Minimal invariant set -/

/-- Nonempty compact invariant subset of the orbit closure. -/
structure Face (S : Set (Value E)) : Prop where
  reach : ∀ ⦃v⦄, v ∈ S → Reach v
  closed : IsClosed S
  ne : S.Nonempty
  stable : ∀ ⦃A L⦄ (P : Obj E A L) ⦃v⦄, v ∈ S → spin P v ∈ S

lemma Face.compact {S : Set (Value E)} (h : Face S) : IsCompact S :=
  (reach_compact E).of_isClosed_subset h.closed h.reach

lemma face_all (E : Env X) [E.Laws] : Face (closure (orbit E)) where
  reach _ h := h
  closed := isClosed_closure
  ne := ⟨_, reach_first E⟩
  stable _ _ P _ h := Reach.spin_reach h P

lemma minimal_face (E : Env X) [E.Laws] : ∃ S : Set (Value E), Minimal Face S := by
  refine (zorn_superset_nonempty {S | Face S} ?_ _ (face_all E)).imp (fun _ h => h.2)
  intro c hc chain hne
  have : Nonempty c := hne.to_subtype
  let sets := fun i : c => i.1
  have good (i : c) : Face (sets i) := hc i.2
  have d : Directed (· ⊇ ·) sets := by
    intro i j
    rcases chain.total i.2 j.2 with h|h
    · exact ⟨i, Subset.rfl, h⟩
    · exact ⟨j, h, Subset.rfl⟩
  refine ⟨⋂ i, sets i, ?_, fun s hs => iInter_subset sets ⟨s,hs⟩⟩
  exact
    { reach := fun _ h => (good (Classical.arbitrary c)).reach (mem_iInter.mp h _)
      closed := isClosed_iInter fun i => (good i).closed
      ne := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed sets d
        (fun i => (good i).ne) (fun i => (good i).compact) (fun i => (good i).closed)
      stable := fun _ _ P _ h =>
        mem_iInter.mpr fun i => (good i).stable P (mem_iInter.mp h i) }

private lemma both_eq {a b x y m : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : m ≤ x) (hy : m ≤ y) (h : a * x + b * y ≤ (a + b) * m) :
    x = m ∧ y = m := by
  rw [add_mul] at h
  have hx' := mul_le_mul_of_nonneg_left hx ha.le
  have hy' := mul_le_mul_of_nonneg_left hy hb.le
  constructor
  · refine le_antisymm ((mul_le_mul_iff_right₀ ha).mp ?_) hx
    exact le_of_add_le_add_right ((add_le_add le_rfl hy').trans h)
  · refine le_antisymm ((mul_le_mul_iff_right₀ hb).mp ?_) hy
    exact le_of_add_le_add_left ((add_le_add hx' le_rfl).trans h)

lemma Face.spin_min {K : Set (Value E)} (h : Face K) {v : Value E} (hv : v ∈ K)
    {Q : Obj E B M} (s : Spot Q) (m : ∀ w ∈ K, v Q ≤ w Q) (P : Obj E A L) :
    spin P v Q = v Q := by
  have r := (h.reach hv).regular
  refine generate (fun _ P => spin P v Q = v Q) ?_ ?_ P
  · intro _ _ hx
    rw [r.spin_atom]
  · intro A B b P e
    refine both_eq (mass_pos A) (mass_pos B)
      (m _ (h.stable _ hv)) (m _ (h.stable _ hv)) ?_
    rw [← mass_sum, ← e]
    exact r.spin_ge (.std b) P s

lemma minimal_unique {K : Set (Value E)} (h : Minimal Face K) : K.Subsingleton := by
  intro v hv w hw
  have k := h.1
  refine (k.reach hv).regular.unique (k.reach hw).regular ?_
  intro A L P s
  obtain ⟨u,hu,m⟩ := k.compact.exists_isMinOn k.ne (continuous_value P).continuousOn
  let H := K ∩ {v | v P = u P}
  have f : Face H :=
    { reach := fun _ hv => k.reach hv.1
      closed := k.closed.inter (isClosed_eq (continuous_value P) continuous_const)
      ne := ⟨u, hu, rfl⟩
      stable := by
        rintro _ _ Q v ⟨hv,e : v P = u P⟩
        exact ⟨k.stable Q hv, (k.spin_min hv s
          (fun _ hw => e.trans_le (m hw)) Q).trans e⟩ }
  have incl : K ⊆ H := h.2 f inter_subset_left
  exact Eq.trans (incl hv).2 (Eq.symm (incl hw).2)

/-! ## Fixed valuation -/

def Fixed (v : Value E) : Prop :=
  ∀ ⦃A L⦄ (P : Obj E A L), spin P v = v

lemma fixed_exists (E : Env X) [E.Laws] : ∃ v : Value E, Reach v ∧ Fixed v := by
  obtain ⟨K,h⟩ := minimal_face E
  obtain ⟨v,hv⟩ := h.1.ne
  exact ⟨v, h.1.reach hv, fun _ _ P => minimal_unique h (h.1.stable P hv) hv⟩

def finalVal (E : Env X) [E.Laws] : Value E := (fixed_exists E).choose

lemma reach_final (E : Env X) [E.Laws] : Reach (finalVal E) :=
  (fixed_exists E).choose_spec.1

lemma fixed_final (E : Env X) [E.Laws] : Fixed (finalVal E) :=
  (fixed_exists E).choose_spec.2

lemma regular_final (E : Env X) [E.Laws] : Regular (finalVal E) :=
  (reach_final E).regular

lemma final_ten (P : Obj E A L) (Q : Obj E B M) :
    finalVal E (ten P Q) = finalVal E P + finalVal E Q :=
  sub_eq_iff_eq_add'.mp (congrArg (fun v : Value E => v Q) (fixed_final E P))

lemma final_δ_ten (P : Obj E A L) (Q Q' : Obj E B M) :
    δ (finalVal E) (ten P Q) (ten P Q') = δ (finalVal E) Q Q' := by
  rw [← δ_spin, fixed_final E P]

/-! ## Symmetry via simultaneous upper bound -/

namespace Obj

variable {p : Mat S A} {i : Mat B S} {q : Mat T C} {j : Mat D T}

lemma move_mono (e : Iso A B) (r : L.Hom M) :
    Monotone (move (E := E) e r) :=
  fun _ _ h => Form.rel_mono _ (Form.im_mono _ h)

lemma gate_mono (g : A.Gate B) (r : L.Hom M) :
    Monotone (gate (E := E) g r) := move_mono (.gate g) r

lemma swap_spot {P : Obj E A L} {Q : Obj E C M} (s : Spot P) (t : Spot Q) :
    gate (.swap A C) (.swap L M) (ten P Q) = ten Q P := by
  obtain ⟨S, _, _, x, _, rfl⟩ := s
  obtain ⟨T, _, _, y, _, rfl⟩ := t
  rw [ten_proj_atom, ten_proj_atom]
  refine ext ?_
  rw [gate_val, proj_val, ← Form.im_comp, Mat.swap_natural, Form.im_comp, Form.rel_im,
    proj_val, atom_val, ← Iso.gate_hom, Form.im_iso_atom, Form.rel_atom, Iso.gate_hom, X.swap]
  rfl

/-- Simultaneous restriction in both row factors. -/
def bothCut (g : Grade p i) (h : Grade q j) (Y : Obj E (S.prod T) N) :
    Obj E (B.prod D) N :=
  ker (h.prod_left B) (ker (g.prod_right T) Y)

omit [E.Laws] in
lemma bothCut_val (g : Grade p i) (h : Grade q j) (Y : Obj E (S.prod T) N) :
    (bothCut g h Y).val = Form.pre (i ⊡ j) Y.val := by
  simp [bothCut, ← Form.pre_comp]

lemma swap_bothCut (g : Grade p i) (h : Grade q j) (Y : Obj E (S.prod T) L) (r : L.Hom M) :
    gate (.swap B D) r (bothCut g h Y) = bothCut h g (gate (.swap S T) r Y) := by
  refine ext ?_
  simp only [gate_val, bothCut_val, ← Iso.gate_hom, Form.im_iso_eq_pre, Form.rel_pre,
    ← Form.pre_comp]
  congr 1
  exact (Mat.swap_natural j i).symm

lemma ten_le_both (g : Grade p i) (h : Grade q j) (P : Obj E S L) (Q : Obj E T M) :
    ten (ker g P) (ker h Q) ≤ bothCut g h (ten P Q) := by
  rw [ten_ker]
  exact ker_mono _ (ker_ten_le g P Q)

lemma ker_val_eq (g : Grade p i) {P Q : Obj E S L} (h : P ≤ Q)
    (e : finalVal E P = finalVal E Q) :
    finalVal E (ker g P) = finalVal E (ker g Q) := by
  have r := regular_final E
  apply le_antisymm (r.mono (ker_mono g h))
  apply (mul_le_mul_iff_right₀ (mass_pos B)).mp
  have k := r.grade g Q
  rw [← e, r.grade g P] at k
  exact le_of_add_le_add_left ((add_le_add
    (mul_le_mul_of_nonneg_left (r.mono (proj_mono g.proj h)) (mass_pos A).le)
    le_rfl).trans k.ge)

lemma ker_ten_eq_val (g : Grade p i) (P : Obj E S L) {Q : Obj E T M} (t : Spot Q) :
    finalVal E (ten (ker g P) Q) = finalVal E (ker (g.prod_right T) (ten P Q)) := by
  have r := regular_final E
  have k := r.grade_right g T (ten P Q)
  rw [← proj_ten_spot g.proj _ t, final_ten, final_ten, mul_add, r.grade g P,
    g.mass_eq, add_mul, add_add_add_comm, ← mul_add, ← mul_add, ← final_ten (ker g P)] at k
  exact mul_left_cancel₀ (mass_ne B) (add_left_cancel k)

lemma ten_both_eq_val (g : Grade p i) (h : Grade q j) (P : Obj E S L) {Q : Obj E T M}
    (t : Spot Q) :
    finalVal E (ten (ker g P) (ker h Q)) = finalVal E (bothCut g h (ten P Q)) := by
  rw [ten_ker]
  exact ker_val_eq _ (ker_ten_le g P Q) (ker_ten_eq_val g P t)

lemma swap_bound (P : Obj E A L) (Q : Obj E B M) :
    ∃ R, gate (.swap A B) (.swap L M) (ten P Q) ≤ R ∧ ten Q P ≤ R ∧
      finalVal E (ten Q P) = finalVal E R := by
  obtain ⟨_, b, Y, s, rfl⟩ := P.restrict
  obtain ⟨_, c, Z, t, rfl⟩ := Q.restrict
  refine ⟨_, ?_, ten_le_both .., ten_both_eq_val _ _ _ s⟩
  refine (gate_mono _ _ (ten_le_both ..)).trans ?_
  rw [swap_bothCut, swap_spot s t]

end Obj
end OAI.NumberTheory.BSD.RADCOM.PP
