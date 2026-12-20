module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Slice
import Mathlib.Logic.Equiv.Fintype

/-!
# Raw pieces

A piece of a row, on a subset of slots, is meant to be as in the slice
criterion in a subspace model. However the following sandwich test for
pieces uses just equal-width layouts on raw rows, so it is independent
of the scalar window chosen. It's also readily transported in tensor
products.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR G

variable {F : Frame} [Copies F] {A B C : F} {W : Web F} [Lat W] [Blocks W]
  {I J K : Slots}

namespace Row

/-- After amplifying (stacking repetitions of y), lay out x on exactly
its prescribed slots within one of the y's. Fill out to an equal-width
layout (other blocks are filler blocks sized as x). Require that there
are choices of fillers giving lower and upper bounds on the amplified y. -/
def Piece (e : I → J) (x : Row W A I) (y : Row W A J) : Prop :=
  ∃ (K L M : Slots) (f : K × I ≃ M) (g : L × J ≃ M) (k : K) (l : L),
    (∀ i, f (k,i) = g (l,e i)) ∧
    ∃ a b : K → Row W A I, a k = x ∧ b k = x ∧
      lay f a ≤ lay g (fun _ => y) ∧ lay g (fun _ => y) ≤ lay f b

namespace Piece
variable {e : I → J} {x : Row W A I} {y : Row W A J}

lemma inj (p : Piece e x y) : Function.Injective e := by
  obtain ⟨_,_,_,f,_,k,_,h,_⟩ := p
  intro i j w
  exact congrArg Prod.snd (f.injective (show f (k,i) = f (k,j) by rw [h, h, w]))

lemma cap (p : Piece e x y) {r s} (h : InCap r s y) : InCap r s x := by
  obtain ⟨_,_,_,f,g,k,_,_,a,b,ea,eb,u,v⟩ := p
  have w := (inCap_lay g _ _ _).mpr (fun _ => h)
  have wa := u.trans w.2
  have wb := w.1.trans v
  rw [← lay_anchor (A := A) f, lay_le] at wa wb
  exact ⟨eb ▸ wb k, ea ▸ wa k⟩

lemma shift_by (p : Piece e x y) (s : ℝ) : Piece e (shift x s) (shift y s) := by
  obtain ⟨_,_,_,f,g,k,l,h,a,b,ea,eb,u,v⟩ := p
  refine ⟨_,_,_, f,g,k,l,h, fun i => shift (a i) s, fun i => shift (b i) s,
    by simp only [ea], by simp only [eb], ?_, ?_⟩ <;>
    rwa [lay_shift, lay_shift, shift_le_shift_iff]

lemma tensor_right (p : Piece e x y) (z : A ▣ B ⟶ᵍ C) (t : Row W B K) :
    Piece (Prod.map e id) (tensor z x t) (tensor z y t) := by
  obtain ⟨_,_,M,f,g,k,l,h,a,b,ea,eb,u,v⟩ := p
  refine ⟨_,_, M.prod K, append f K, append g K,k,l,
    fun ⟨i,j⟩ => Prod.ext (h i) rfl,
    fun i => tensor z (a i) t, fun i => tensor z (b i) t,
    by simp only [ea], by simp only [eb], ?_, ?_⟩ <;>
    rw [← tensor_lay, ← tensor_lay]
  · exact mono z u le_rfl
  · exact mono z v le_rfl

lemma tensor_left (p : Piece e x y) (z : B ▣ A ⟶ᵍ C) (t : Row W B K) :
    Piece (Prod.map id e) (tensor z t x) (tensor z t y) := by
  obtain ⟨_,_,M,f,g,k,l,h,a,b,ea,eb,u,v⟩ := p
  refine ⟨_,_, K.prod M, prepend K f, prepend K g,k,l,
    fun ⟨i,j⟩ => Prod.ext rfl (h j),
    fun i => tensor z t (a i), fun i => tensor z t (b i),
    by simp only [ea], by simp only [eb], ?_, ?_⟩ <;>
    rw [← tensor_lay_right, ← tensor_lay_right]
  · exact mono z le_rfl u
  · exact mono z le_rfl v

end Piece

/-! ## Concrete criterion -/

variable {d : Band}

/-- We can clamp the sandwich to the band containing the middle point. -/
def clamp (d : Band) (x : W A) : Pane (W A) d :=
  ⟨anchor d.lo ⊔ (x ⊓ anchor d.hi), le_sup_left,
    sup_le (anchor_mono d.le) inf_le_right⟩

omit [Copies F] [Blocks W] in
lemma clamp_mono : Monotone (clamp d (A := A) (W := W)) :=
  fun _ _ h => sup_le_sup le_rfl (inf_le_inf h le_rfl)

omit [Copies F] [Blocks W] in
lemma clamp_val (x : Pane (W A) d) : clamp d x.val = x :=
  Pane.ext (show anchor d.lo ⊔ (x.val ⊓ anchor d.hi) = _ by
    rw [inf_eq_left.mpr x.cap.2, sup_eq_right.mpr x.cap.1])

lemma clamp_lay (d : Band) (e : K × I ≃ J) (x : K → Row W A I) :
    clamp d (lay e x) = layPane e (fun k => clamp d (x k)) := by
  apply Pane.ext
  rw [val_layPane]
  simp only [clamp, lay_sup, lay_inf, lay_anchor]

lemma slice_of_piece (m : Glass W A d) {e : I → J}
    {x : SlotPane W A d I} {y : SlotPane W A d J}
    (p : Piece e x.val y.val) :
    m.Slice e (m.read x) (m.read y) := by
  obtain ⟨_,_,_,f,g,k,l,h,a,b,ea,eb,u,v⟩ := p
  replace u := clamp_mono (d := d) u
  replace v := clamp_mono (d := d) v
  rw [clamp_lay, clamp_lay, clamp_val] at u v
  have ha := m.slice_lay f (fun i => clamp d (a i)) k
  have hb := m.slice_lay f (fun i => clamp d (b i)) k
  rw [ea, clamp_val] at ha
  rw [eb, clamp_val] at hb
  apply (m.slice_cancel (m.slice_lay g (fun _ => y) l)).mp
  rw [← funext h]
  exact m.slice_sandwich ha hb ((m.read_le ..).mpr u) ((m.read_le ..).mpr v)

lemma piece_of_slice (m : Glass W A d) {e : I → J}
    {x : SlotPane W A d I} {y : SlotPane W A d J}
    (h : m.Slice e (m.read x) (m.read y)) :
    Piece e x.val y.val := by
  obtain ⟨k⟩ := J.ne
  obtain ⟨l⟩ := I.ne
  obtain ⟨f,hf⟩ := Equiv.Perm.exists_extending_pair
    (fun i : I => (k,i)) (fun i => (e i, l))
    (fun _ _ w => congrArg Prod.snd w) (fun _ _ w => h.inj (congrArg Prod.fst w))
  refine ⟨J,I,J.prod I,f,Equiv.prodComm ..,k,l,hf,
    fun i => (J.only k x ⊥ i).val, fun i => (J.only k x ⊤ i).val,
    by simp [Slots.only], by simp [Slots.only], ?_⟩
  have s := h.trans (m.slice_lay (J := J.prod I) (Equiv.prodComm I J) (fun _ => y) l)
  change m.Slice (fun i => (e i,l)) _ _ at s
  rw [← funext hf] at s
  obtain ⟨a,b⟩ := m.lay_sandwich (J := J.prod I) f k x s
  rw [← Pane.val_le, val_layPane, val_layPane] at a b
  exact ⟨a,b⟩

lemma piece_iff (m : Glass W A d) (e : I → J) (x : SlotPane W A d I)
    (y : SlotPane W A d J) :
    Piece e x.val y.val ↔ m.Slice e (m.read x) (m.read y) :=
  ⟨slice_of_piece m, piece_of_slice m⟩

end Row

/-! ## Piece calculus -/

class Polished (W : Web F) [Lat W] [Blocks W] : Prop where
  has (A : F) (d : Band) : Nonempty (Glass W A d)

theorem polished_of [Cell.ExactTheory] (w : W.Windows) (k : W.Corner) :
    Polished W := ⟨has_glass w k⟩

def mirror (W : Web F) [Lat W] [Blocks W] [Polished W]
    (A : F) (d : Band) : Glass W A d := (Polished.has A d).some

namespace Band

abbrev Holds (d : Band) {X : Type*} [ShiftLat X] (x : X) := InCap d.lo d.hi x

lemma common {P : Type*} [Finite P] {X : P → Type*} [∀ p, ShiftLat (X p)]
    (x : ∀ p, X p) (h : ∀ p, Capped (x p)) :
    ∃ d : Band, ∀ p, d.Holds (x p) := by
  choose a b h₁ h₂ using h
  obtain ⟨s, hs⟩ := (Set.finite_range a).bddBelow
  obtain ⟨t, ht⟩ := (Set.finite_range b).bddAbove
  exact ⟨⟨s, max s t, le_max_left ..⟩, fun p =>
    ⟨(anchor_mono (hs (Set.mem_range_self p))).trans (h₁ p),
      (h₂ p).trans (anchor_mono (le_max_of_le_right (ht (Set.mem_range_self p))))⟩⟩

variable {X : Type*} [ShiftLat X] {x y : X}

lemma common_pair (h : Capped x) (k : Capped y) : ∃ d : Band, d.Holds x ∧ d.Holds y := by
  obtain ⟨d,t⟩ := common (fun b => cond b y x)
    (by rintro (_|_); exact h; exact k)
  exact ⟨d, t false, t true⟩

lemma exists_holds (h : Capped x) : ∃ d : Band, d.Holds x := by
  obtain ⟨d,t,_⟩ := common_pair h h
  exact ⟨d,t⟩

def bind (d : Band) (x : X) (h : d.Holds x) : Pane X d := ⟨x,h⟩

end Band

namespace Row

variable [Polished W]

lemma Piece.trans {e : I → J} {f : J → K}
    {x : Row W A I} {y z} (h : Piece e x y) (k : Piece f y z)
    (hz : Capped z) : Piece (fun i => f (e i)) x z := by
  obtain ⟨d,u⟩ := Band.exists_holds hz
  let m := mirror W A d
  have s := (piece_iff m e (d.bind x (h.cap (k.cap u))) (d.bind y (k.cap u))).mp h
  have t := (piece_iff m f (d.bind y (k.cap u)) (d.bind z u)).mp k
  exact piece_of_slice m (s.trans t)

lemma piece_refl (x : Row W A I) (hx : Capped x) : Piece id x x := by
  obtain ⟨d,u⟩ := Band.exists_holds hx
  let m := mirror W A d
  exact piece_of_slice m (m.slice_refl (m.read (d.bind x u)))

lemma piece_anchor (e : I → J) (he : Function.Injective e) (r : ℝ) :
    Piece e (anchor r : Row W A I) (anchor r) := by
  let m := mirror W A ⟨r,r,le_rfl⟩
  apply (piece_iff m e ⊥ ⊥).mpr
  rw [m.read_bot, m.read_bot]
  exact m.slice_bot e he

lemma piece_lay (e : K × I ≃ J) (x : K → Row W A I)
    (h : ∀ k, Capped (x k)) (k : K) :
    Piece (fun i => e (k,i)) (x k) (lay e x) := by
  obtain ⟨d,u⟩ := Band.common x h
  let m := mirror W A d
  have p := piece_of_slice m (m.slice_lay e (fun k => d.bind _ (u k)) k)
  rw [val_layPane] at p
  exact p

lemma piece_perm (e : I ≃ J) (x : Row W A I) (hx : Capped x) :
    Piece e x (F.rowsPerm A I J e ▷ᵍ x) := by
  obtain ⟨d,u⟩ := Band.exists_holds hx
  let m := mirror W A d
  apply (piece_iff m e (d.bind x u)
    ((bandCell W A d).perm I J e (d.bind x u))).mpr
  rw [m.read_perm, ← m.play_relabel]
  exact m.slice_basic _ e.injective _

omit [Polished W] in
lemma push_line_val {d} (m : Glass W A d) (σ : I ≃ J)
    (g : I → (A ⟶ᵍ A)) (x) :
    (m.push (Wire.line σ g) x).val = deco σ g ▷ᵍ x.val := by
  rw [Wire.line_eq, m.push_mul, m.push_beads, m.push_relabel, deco, Web.act_seq]
  rfl

lemma Piece.act {L : Slots} {e : I → J} {x : Row W A I} {y}
    (p : Piece e x y) (hy : Capped y)
    (σ : I ≃ K) (τ : J ≃ L) (g : I → (A ⟶ᵍ A)) (h : J → (A ⟶ᵍ A))
    (f : K → L) (hf : Function.Injective f)
    (ht : ∀ i, τ (e i) = f (σ i)) (hg : ∀ i, h (e i) = g i) :
    Piece f (deco σ g ▷ᵍ x) (deco τ h ▷ᵍ y) := by
  obtain ⟨d,u⟩ := Band.exists_holds hy
  let m := mirror W A d
  have r := ((piece_iff m e (d.bind x (p.cap u)) (d.bind y u)).mp p).map hf
    (Wire.section_line σ τ g h ht hg)
  rw [← m.read_push, ← m.read_push] at r
  replace r := piece_of_slice m r
  rw [push_line_val, push_line_val] at r
  exact r

lemma test {y z : Row W A J} (hy : Capped y) (hz : Capped z)
    (h : ∀ j, ∃ (I : Slots) (e : I → J) (x x' : Row W A I),
      j ∈ Set.range e ∧ Piece e x y ∧ Piece e x' z ∧ x ≤ x') :
    y ≤ z := by
  obtain ⟨d,u,v⟩ := Band.common_pair hy hz
  let m := mirror W A d
  apply (m.read_le (d.bind y u) (d.bind z v)).mp
  apply m.test
  intro j
  obtain ⟨I,e,x,x',hj,p,q,le⟩ := h j
  exact ⟨I, inferInstance, e, _, _, hj,
    (piece_iff m e (d.bind x (p.cap u)) (d.bind y u)).mp p,
    (piece_iff m e (d.bind x' (q.cap v)) (d.bind z v)).mp q, (m.read_le ..).mpr le⟩

lemma test_eq {y z : Row W A J} (hy : Capped y) (hz : Capped z)
    (h : ∀ j, ∃ (I : Slots) (e : I → J) (x : Row W A I),
      j ∈ Set.range e ∧ Piece e x y ∧ Piece e x z) :
    y = z := by
  apply le_antisymm
  · refine test hy hz (fun j => ?_)
    obtain ⟨_,_,_,hj,p,q⟩ := h j
    exact ⟨_,_,_,_,hj,p,q,le_rfl⟩
  · refine test hz hy (fun j => ?_)
    obtain ⟨_,_,_,hj,p,q⟩ := h j
    exact ⟨_,_,_,_,hj,q,p,le_rfl⟩

lemma exists_pack {P : Type*} [Finite P] {T : P → Slots} {e : ∀ p, T p → J}
    (he : Divides e) (x : ∀ p, Row W A (T p)) (hx : ∀ p, Capped (x p)) :
    ∃ y, Capped y ∧ ∀ p, Piece (e p) (x p) y := by
  obtain ⟨d,u⟩ := Band.common x hx
  let m := mirror W A d
  let x' := fun p => d.bind _ (u p)
  let y := he.live.sup (fun p => m.push (Wire.fwd A (e p)) (x' p))
  refine ⟨y.val, ⟨_,_,y.cap⟩, fun p => (piece_iff m (e p) (x' p) y).mpr ?_⟩
  have hread (s : Finset P) :
      m.read (s.sup fun p => m.push (Wire.fwd A (e p)) (x' p)) =
        s.sup (fun p => (m.read (x' p)).map (m.play (Wire.fwd A (e p)))) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [m.read_bot]
    | insert _ _ _ ih => rw [Finset.sup_insert, Finset.sup_insert, m.read_sup, m.read_push, ih]
  rw [show m.read y = _ from hread _]
  exact m.slice_pack he (fun p => m.read (x' p)) p

end Row
end OAI.NumberTheory.BSD.RADCOM.C02
