module

public import OAI.Geometry.PlaneColoring.Barrier.FrontierBarrier
public import OAI.Geometry.PlaneColoring.Influence.Game.FrontierIncrement

/-!
# Product square and the barrier

We verify the product square condition for our increments, and deduce
properties of the hot locus via the abstract barrier argument.
-/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Influence.Game

open Set Filter _root_.Topology

variable {G : Game} {x y u v : G.V}

private def Balanced (x y u v : G.V) :=
  I v x y - I u x y = I x u v - I y u v

private lemma Balanced.symm (h : Balanced x y u v) : Balanced u v x y := by
  unfold Balanced at *
  omega

private lemma ride_bal (e : Ride x y) : Balanced x y u v := by
  unfold Balanced
  rw [e.zero, e.zero, I_congr (bit_congr (e u)) (bit_congr (e v)), sub_self, sub_self]

private lemma aa_zero (e : Switch x y) (f : Switch u v)
    (h : x.i = y.i) (k : u.i = v.i) : I u x y = 0 := by
  rw [I_eq _ h, aa_static e f h k, sub_self, mul_zero]

private lemma aa_mixed (e : Switch x y) (f : Switch u v)
    (h : x.i = y.i) (k : u.i ≠ v.i) : I u x y = G.s u.i v.i * (bit y u - bit x u) := by
  rw [I_eq _ h]
  by_cases d : bit x u = bit y u
  · rw [d, sub_self, mul_zero, mul_zero]
  · rw [coef_eq e f h k d]

private lemma aa_bal (e : Switch x y) (f : Switch u v) (h : x.i = y.i) :
    Balanced x y u v := by
  unfold Balanced
  by_cases k : u.i = v.i
  · rw [aa_zero e f h k, aa_zero e f.symm h k.symm, aa_zero f e k h, aa_zero f e.symm k h.symm]
  · rw [aa_mixed e f h k, aa_mixed e f.symm h (Ne.symm k), I_ne _ k, I_ne _ k,
      s_rev v.mem u.mem (Ne.symm k), bit_symm u x, bit_symm u y, bit_symm v x, bit_symm v y]
    ring

private def Break (x y u v : G.V) := Mark x ∧ Near x u ∧ ¬Near y v

/-- If a mixed square diagonal changes, signs are opposite unless spokes break. -/
private lemma diagonal_change (e : Switch x y) (f : Switch u v) (hx : Prot x)
    (h : x.i ≠ y.i) (k : u.i ≠ v.i) (n : Near x u) (m : ¬Near y v)
    (no : ¬Break x y u v) : G.s x.i y.i = -G.s u.i v.i := by
  rw [← n.color]
  apply s_other x.mem y.mem v.mem h (by rwa [n.color])
  intro eq
  have far : G.B.b y.t v.t ≠ true :=
    fun b => m ⟨b, by rw [← e.a, ← f.a]; exact n.2⟩
  have d : G.B.b x.t u.t ≠ G.B.b y.t v.t := by rw [n.1]; exact Ne.symm far
  rcases G.controls.edge x.act.1 e.act.1 h f.edge n.color eq d with bad|sh
  · exact bad hx.mem
  · rcases sh with sh|sh
    · exact no ⟨hx.mark sh.1, n, m⟩
    · exact far (by rw [sh.2]; exact G.B.diag _)

private lemma diagonal (e : Switch x y) (f : Switch u v) (hx : Prot x) (hy : Prot y)
    (plain : ¬Mark y) (h : x.i ≠ y.i) (k : u.i ≠ v.i) (no : ¬Break x y u v) :
    (G.s x.i y.i + G.s u.i v.i) * (bit x u - bit y v) = 0 := by
  by_cases agree : Near x u ↔ Near y v
  · rw [bit_congr agree, sub_self, mul_zero]
  suffices G.s x.i y.i + G.s u.i v.i = 0 by rw [this, zero_mul]
  by_cases n : Near x u
  · have m : ¬Near y v := fun m => agree (iff_of_true n m)
    rw [diagonal_change e f hx h k n m no, neg_add_cancel]
  · have m : Near y v := of_not_not fun m => agree (iff_of_false n m)
    rw [s_rev x.mem y.mem h, s_rev u.mem v.mem k,
      diagonal_change e.symm f.symm hy h.symm k.symm m n (fun p => plain p.1),
      neg_neg, add_neg_cancel]

private lemma mixed_bal (e : Switch x y) (f : Switch u v) (hx : Prot x) (hy : Prot y)
    (ny : ¬Mark y) (nv : ¬Mark v) (h : x.i ≠ y.i) (k : u.i ≠ v.i)
    (no : ¬Break x y u v) : Balanced x y u v := by
  have a := diagonal e f hx hy ny h k no
  have b := diagonal e f.symm hx hy ny h k.symm fun p => nv (p.1.near p.2.1)
  rw [s_rev v.mem u.mem k.symm] at b
  unfold Balanced
  rw [I_ne _ h, I_ne _ h, I_ne _ k, I_ne _ k, bit_symm u x, bit_symm u y, bit_symm v x, bit_symm v y]
  linear_combination b - a

private lemma square (e : Edge x y) (hx : Prot x) (hy : Prot y) (ny : ¬Mark y)
    (f : Edge u v) (nv : ¬Mark v) : Balanced x y u v ∨ Break x y u v := by
  apply or_iff_not_imp_right.mpr
  intro n
  rcases e with e|e
  · exact ride_bal e
  rcases f with f|f
  · exact (ride_bal f).symm
  by_cases h : x.i = y.i
  · exact aa_bal e f h
  by_cases k : u.i = v.i
  · exact (aa_bal f e k).symm
  exact mixed_bal e f hx hy ny nv h k n

def board (G : Game) : Barrier.Board G.V where
  edge := Edge
  P := Prot
  near := Near
  central := Mark
  sign := sign
  deck := deck
  I := I
  edge_symm := Edge.symm
  connected := connected
  near_refl := Near.refl
  near_symm := Near.symm
  central_near h n := ⟨h.near n,h.row n,sign_near h n⟩
  sign_ne _ := sign_ne _
  central_edge := Mark.central_edge
  has_protected h := h.2
  involutive := deck_deck
  edge_deck := Edge.deck
  P_deck := Prot.deck
  near_deck := Near.deck_iff.mpr
  far_deck := Near.far_deck
  central_deck h := ⟨h.deck,rfl⟩
  I_deck := I_deck
  parity := fun _ {_ _} _ => parity ..
  support _ := support
  I_sign := I_sign
  square := by exact square
  two_spokes := Mark.two_spokes

/-- Hot lifted sites. -/
def hot (G : Game) := V.site '' {x | G.board.Hot x}

lemma hot_sub (G : Game) : G.hot ⊆ G.lifted := by
  rintro _ ⟨x,-,rfl⟩
  exact x.lifted

lemma hot_obs (G : Game) : G.observer ⊆ G.hot := by
  intro p hp
  obtain ⟨x,rfl⟩ := site_surj (G.obs_sub hp)
  exact ⟨x,Barrier.Board.barrier hp,rfl⟩

private lemma inv (e : Edge x y) : G.board.Hot x ↔ G.board.Hot y :=
  Barrier.Board.invariant e

lemma hot_iff : x.site ∈ G.hot ↔ G.board.Hot x :=
  ⟨fun ⟨_,h,e⟩ => (inv (edge_of_site e)).mp h, fun h => ⟨_,h,rfl⟩⟩

private lemma closed_image (A : G.V → Prop) (h : ∀ {x y}, Edge x y → A x → A y) :
    IsClosed (V.site '' {x | A x}) := by
  apply closed_site
  simpa only [true_and] using closed_invariant (S := fun _ => True) isClosed_univ A fun _ _ => h

lemma hot_compl (G : Game) : IsClosed (G.lifted \ G.hot) := by
  have : G.lifted \ G.hot = V.site '' {x | ¬G.board.Hot x} := by
    ext p
    constructor
    · rintro ⟨hp,h⟩
      obtain ⟨x,rfl⟩ := site_surj hp
      exact ⟨_,mt hot_iff.mpr h,rfl⟩
    · rintro ⟨x,h,rfl⟩
      exact ⟨x.lifted,mt hot_iff.mp h⟩
  rw [this]
  exact closed_image _ fun e => mt (inv e).mpr

lemma hot_compact (G : Game) : IsCompact G.hot := by
  let R := max (1+3*G.δ) (1/2)
  have hc := G.observer_properties.2.cthickening (r := R)
  apply hc.of_isClosed_subset (closed_image _ fun e => (inv e).mp)
  rintro _ ⟨x,h,rfl⟩
  obtain ⟨y,hy,n⟩ := Barrier.Board.Hot.near h
  apply Metric.mem_cthickening_of_dist_le _ y.site _ _ hy
  rw [dist_comm, Prod.dist_eq]
  exact max_le_max (b_dist n.1) ((dist_le_gap ..).trans n.2.le)

end OAI.Geometry.PlaneColoring.Influence.Game
