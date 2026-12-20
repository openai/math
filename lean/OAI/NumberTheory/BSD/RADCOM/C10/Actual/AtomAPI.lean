module
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.ExitSlot
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.BoardProducts
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Kit
open Sheet Ob Arr
open scoped Classical

variable (s : Kit) {I I' : Type} [Fintype I] [Fintype I']

/-! ## Passive diagonals -/

lemma passiveWindow_eq {v : Ind I} (hv : v.Passive) (k : ℕ) :
    s.passiveWindow k v.b = s.full v k := by
  rw [full, window, Fees.indPlug, Fees.indWidth_passive _ hv.ask, hv.length]
  rfl

lemma tray_two [s.PlugLaw] (A : Atom I) {i j : A.K} (h : i ≠ j) :
    s.tray A =
      (s.full (A.ind i) (A.ink i) * s.full (A.ind j) (A.ink j)) *
      s.trayOn A (Finset.univ.filter fun k => k ≠ i ∧ k ≠ j) := by
  rw [s.tray_slot A i, mul_assoc, trayErase, trayOn,
    Finset.ten_slot j (by simpa using h.symm) (s.commuteTrayFull A), Finset.filter_filter]
  rfl

variable [s.AtomLaw]

lemma passivePanel_le (A : Atom I) {i j : A.K}
    (h : i ≠ j) (hi : (A.ind i).Passive) (hj : (A.ind j).Passive) (p) :
    s.passivePanel A i j p ≤ (s.panel A).full := by
  rw [passivePanel, panel, s.tray_two A h, ← s.passiveWindow_eq hi, ← s.passiveWindow_eq hj]
  apply Cut.mul_le_full le_rfl
  apply Cut.mul_le_full _ le_rfl
  rw [full_mul]
  exact (s.passive_grille ..).le

/-! ## Recoloring -/

lemma atom_recolor (t t' : I ↪ ℕ) (A : Atom I) (c d) :
    s.atom t' (A.recolor c d) =
      (s.boardRetag t t' A c d).map (s.atom t A) := by
  let r := AtomEmb.refl A
  let e : AtomEmb (.refl I) A (A.recolor c d) := ⟨r.spr, r.ind, r.cols, r.verts, r.edges⟩
  exact s.atom_iso (e := e) t t' (fun i => ⟨i,rfl⟩)
    ⟨fun i => ⟨i,rfl⟩, fun i => ⟨i,rfl⟩⟩

variable {A : Atom I} {B : Atom I'} {f : I ↪ I'} {e : AtomEmb f A B}

lemma atom_preserving (t' : I' ↪ ℕ) (hf : Function.Surjective f)
    (h : e.Full) (p : e.Preserving) :
    s.atom t' B = s.atom (f.trans t') A := by
  rw [s.atom_iso (f.trans t') t' hf h, s.boardMap_preserving t' p,
    map_id, inf_of_le_left (s.atom_le ..)]

omit [Fintype I'] in
lemma atom_colored (t t') (e : AtomEmb f A B) :
    s.atom (f.trans t') e.colored = (s.boardMap t t' e).map (s.atom t A) :=
  s.atom_recolor ..

lemma atom_le_map (t t') (e : AtomEmb f A B) :
    s.atom t' B ≤ (s.boardMap t t' e).map (s.atom t A) * (s.boardRest t' e).full := by
  rw [← s.atom_colored t t' e]
  exact s.atom_emb (e := e.coloredEmb) t' e.colored_preserving

/-! ## Unused anchors -/

lemma atom_no_aux (t) (A : Atom I) [IsEmpty A.spr.J] [IsEmpty A.K] :
    s.atom t A = (s.anc t).full := by
  have hm : A.spr.mat = 0 := by ext i j : 1; exact isEmptyElim j
  have hb : A.bg = 0 := by ext i j : 1; exact isEmptyElim i
  rw [s.atom_free t A hm (fun k => isEmptyElim k) hb, board, panel,
    plate_empty, tray_empty, mul_one, mul_one]

lemma atom_slot_free (t' : I' ↪ ℕ) (h : e.Full) (p : e.Preserving)
    {J : Type} [Fintype J] {g : J ↪ I'} (sp : Split f g) :
    s.atom t' B = s.atom (f.trans t') A * (s.anc (g.trans t')).full := by
  have : IsEmpty (Pins.empty J).J := inferInstanceAs (IsEmpty Empty)
  let Z := (Pins.empty J).atom (.ofIsEmpty)
  have : IsEmpty Z.K := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty Z.spr.J := inferInstanceAs (IsEmpty Empty)
  let z : AtomEmb g Z B := ⟨.ofIsEmpty, .ofIsEmpty,
    by ext i j : 1; exact isEmptyElim j, fun k => isEmptyElim k, fun k => isEmptyElim k⟩
  have hx : AtomSplit e z :=
    { spr := ⟨fun _ j => isEmptyElim j, fun i => .inl (h.spr i)⟩
      ind := ⟨fun _ j => isEmptyElim j, fun i => .inl (h.ind i)⟩
      anc := sp
      cross := fun _ j => isEmptyElim j }
  have pz : z.Preserving := ⟨fun j => isEmptyElim j, fun j => isEmptyElim j⟩
  rw [s.atom_split t' hx p pz, s.atom_no_aux _ Z]

lemma atom_full (t' : I' ↪ ℕ) (h : e.Full) (p : e.Preserving) :
    s.atom t' B = s.atom (f.trans t') A * (s.ancOn t' (offRange f)).full := by
  let g := Function.Embedding.subtype (· ∉ Set.range f)
  have sp : Split f g :=
    { disj := fun i j he => j.property ⟨i,he⟩
      cover := fun i => or_iff_not_imp_left.mpr fun hn => ⟨⟨i,hn⟩,rfl⟩ }
  rw [s.atom_slot_free t' h p sp, s.ancOn_split t' sp]

lemma atom_full_map (t t') (h : e.Full) :
    s.atom t' B =
      (s.boardMap t t' e).map (s.atom t A) * (s.ancOn t' (offRange f)).full := by
  rw [s.atom_full t' h.colored e.colored_preserving, s.atom_colored t t' e]

end OAI.NumberTheory.BSD.RADCOM.C10.Kit
