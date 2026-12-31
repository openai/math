module

public import OAI.Geometry.PlaneColoring.Influence.FrontierGraph

/-!
# Increments

We fix cyclic signs, define increments on the graph and verify the AA sign rule
via active witnesses.
-/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Influence.Game

open Set Filter _root_.Topology

section
variable (G : Game)

def index (i : Color) : Fin 3 :=
  if h : i ∈ G.U then
    Fintype.equivFinOfCardEq ((Fintype.card_coe G.U).trans G.req.card) ⟨i,h⟩
  else 0

def s (i j : Color) : ℤ :=
  if (G.index j).val = ((G.index i).val + 1)%3 then 1 else -1

theorem s_cases (i j) : G.s i j = 1 ∨ G.s i j = -1 := by
  unfold s; split <;> simp

/-- Sign of a color change to the unique color satisfying `p`, if any. -/
def vote (i : Color) (p : Color → Prop) : ℤ := by
  classical exact if ∃ j, p j ∧ G.s i j = 1 then 1 else -1

lemma vote_cases (i p) : G.vote i p = 1 ∨ G.vote i p = -1 := by
  unfold vote; split <;> simp

variable {G} {i j k : Color}

private theorem idx (hi : i ∈ G.U) (hj : j ∈ G.U) (h : i ≠ j) : G.index i ≠ G.index j := by
  rw [index, index, dite_eq_left hi, dite_eq_left hj]
  exact fun e => h (congrArg Subtype.val ((Fintype.equivFinOfCardEq _).injective e))

lemma s_rev (hi : i ∈ G.U) (hj : j ∈ G.U) (h : i ≠ j) : G.s i j = -G.s j i := by
  have := idx hi hj h
  unfold s
  split_ifs <;> omega

lemma s_other (hi : i ∈ G.U) (hj : j ∈ G.U) (hk : k ∈ G.U)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : G.s i j = -G.s i k := by
  have := idx hi hj ij
  have := idx hi hk ik
  have := idx hj hk jk
  unfold s
  split_ifs <;> omega

lemma vote_eq {p} (h : p j) (un : ∀ k, p k → k = j) : G.vote i p = G.s i j := by
  unfold vote
  split
  next e =>
    obtain ⟨k,hk,e⟩ := e
    rw [← un k hk]
    exact e.symm
  next n => exact ((G.s_cases i j).resolve_left fun e => n ⟨_,h,e⟩).symm

end

variable {G : Game} {x y z u v : G.V}

/-- Sign of an outgoing spoke. -/
def sign (x : G.V) : ℤ :=
  G.vote x.i fun j => j ∈ G.U ∧ ∃ t, G.P.Edge x.t t ∧ G.P.color t = j

lemma sign_ne (x : G.V) : sign x ≠ 0 := by
  unfold sign
  intro h
  rcases G.vote_cases x.i _ with e|e <;> exact absurd (h.symm.trans e) (by decide)

lemma sign_near (hx : Mark x) (h : Near x y) : sign x = sign y := by
  unfold sign V.i
  rw [hx.token h]

lemma sign_eq (hx : Mark x) (e : Switch x y) : sign x = G.s x.i y.i := by
  apply vote_eq ⟨y.mem, _, e.edge, rfl⟩
  rintro _ ⟨hk,t,ht,rfl⟩
  exact hx.poor _ _ ht e.edge hk y.mem

/-- A candidate color for orienting an AA step. -/
def Target (x y : G.V) (j : Color) : Prop :=
  j ∈ G.U ∧ x.i ≠ j ∧ ∀ J, G.P.AA x.t y.t J → j ∉ J ∧ J ≠ G.Uᶜ

def coef (x y : G.V) : ℤ := G.vote x.i (Target x y)

lemma target_unique (e : Switch x y) (h : x.i = y.i) {j k} (hj : Target x y j)
    (hk : Target x y k) : j = k := by
  obtain ⟨J,aa⟩ := G.P.edge_aa e.edge h
  by_contra n
  have U : ({x.i, j, k} : Finset Color) = G.U :=
    Finset.eq_of_subset_of_card_le
      (Finset.insert_subset x.mem (Finset.insert_subset hj.1 (Finset.singleton_subset_iff.mpr hk.1)))
      (by simp [G.req.card, hj.2.1, hk.2.1, n])
  apply (hj.2.2 J aa).2
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    rw [← U]
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl|rfl|rfl)
    · exact G.P.aa_notMem aa hi
    · exact (hj.2.2 J aa).1 hi
    · exact (hk.2.2 J aa).1 hi
  · rw [Finset.card_compl, G.req.card, G.P.aa_card aa]
    decide

open Classical in
def bit (x y : G.V) : ℤ := if Near x y then 1 else 0

open Classical in
lemma bit_congr (h : Near x y ↔ Near u v) : bit x y = bit u v :=
  if_congr h rfl rfl

lemma bit_symm (x y : G.V) : bit x y = bit y x := bit_congr ⟨Near.symm,Near.symm⟩

lemma bit_one (h : Near x y) : bit x y = 1 := ite_eq_left h

lemma bit_zero (h : ¬Near x y) : bit x y = 0 := ite_eq_right h

lemma bit_distinct (h : x.i ≠ y.i) : bit x y = 0 := bit_zero fun n => h n.color

lemma Ride.bit (h : Ride x y) (z : G.V) : bit x z = bit y z := by
  rw [bit_symm x z, bit_symm y z]
  exact bit_congr (h z)

lemma witness (e : Switch x y) (d : bit x u ≠ bit y u)
    {J} (aa : G.P.AA x.t y.t J) : G.P.Witness u.t J := by
  apply G.B.witness aa
  rw [G.B.symm u.t x.t, G.B.symm u.t y.t]
  intro h
  apply d
  exact bit_congr (by unfold Near; rw [h, e.a])

/-- AA sign rule: a change has to use the sign toward the other color
of any mixed step. -/
lemma coef_eq (e : Switch x y) (f : Switch u v) (h : x.i = y.i) (k : u.i ≠ v.i)
    (d : bit x u ≠ bit y u) : coef x y = G.s u.i v.i := by
  have eq : x.i = u.i := by
    by_contra n
    exact d ((bit_distinct n).trans (bit_distinct (h ▸ n)).symm)

  have tv : Target x y v.i := by
    refine ⟨v.mem, by rw [eq]; exact k, fun J aa => ?_⟩
    have w := witness e d aa
    exact ⟨w.edge f.edge, fun he => u.act.2.2 (he ▸ w)⟩
  rw [← eq]
  exact vote_eq tv fun _ t => target_unique e h t tv

lemma aa_static (e : Switch x y) (f : Switch u v) (h : x.i = y.i) (k : u.i = v.i) :
    bit x u = bit y u := by
  obtain ⟨_,a⟩ := G.P.edge_aa e.edge h
  obtain ⟨_,b⟩ := G.P.edge_aa f.edge k
  by_contra d
  exact G.P.aa_not_light b ⟨_,witness e d a⟩

/-- Increment along edge `x → y`, tested against `u`. -/
def I (u x y : G.V) : ℤ :=
  if x.i = y.i then coef x y * (bit y u - bit x u)
  else G.s x.i y.i * (bit x u + bit y u)

lemma I_eq (u : G.V) (h : x.i = y.i) : I u x y = coef x y * (bit y u - bit x u) :=
  ite_eq_left h

lemma I_ne (u : G.V) (h : x.i ≠ y.i) : I u x y = G.s x.i y.i * (bit x u + bit y u) :=
  ite_eq_right h

lemma I_congr (h : bit x u = bit x v) (k : bit y u = bit y v) : I u x y = I v x y := by
  unfold I
  rw [h,k]

lemma Ride.zero (h : Ride x y) (u : G.V) : I u x y = 0 := by
  rw [I_eq _ h.near.color, h.bit u, sub_self, mul_zero]

lemma support (h : ¬Near x u) (k : ¬Near y u) : I u x y = 0 := by
  simp [I, bit_zero h, bit_zero k]

lemma parity (u x y : G.V) : I u x y % 2 = 0 ↔ (Near x u ↔ Near y u) := by
  unfold I
  split
  · have h : coef x y = 1 ∨ coef x y = -1 := G.vote_cases ..
    rcases h with h|h <;> rw [h] <;> unfold bit <;> split_ifs <;> simp_all
  · rcases G.s_cases x.i y.i with h|h <;> rw [h] <;> unfold bit <;> split_ifs <;> simp_all

lemma I_deck (u x y : G.V) : I (deck u) (deck x) (deck y) = I u x y := by
  unfold I
  rw [bit_congr Near.deck_iff, bit_congr Near.deck_iff]
  rfl

lemma I_sign (hu : Mark u) (n : Near x u) (e : Edge x y) (ny : ¬Mark y) :
    I u x y = sign u := by
  have hx := hu.near n.symm
  replace e := hx.switch e ny
  have d : x.i ≠ y.i := G.P.spoke_color hx.1 e.edge
  rw [sign_near hu n.symm, sign_eq hx e, I_ne _ d, bit_one n,
    bit_distinct (n.color ▸ d.symm), add_zero, mul_one]

end OAI.Geometry.PlaneColoring.Influence.Game
