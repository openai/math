module
public import OAI.Geometry.PlaneColoring.Pipes.Layer.Bits
public import OAI.Geometry.PlaneColoring.Book.Decode
public import OAI.Geometry.PlaneColoring.Fan.Palette

/-! Meaning of a layer; computing it on indexed pipes. -/

public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Pipes.Layer

open Book Sound
open Fan (C color codeC palette)
open scoped Classical

@[expose] section

def bitmap (f : Mask → Prop) : BitVec 64 :=
  BitVec.ofBoolListLE (List.ofFn fun i : Fin 64 => decide (f (BitVec.ofNat 6 i.val)))

def succFlag (s : Sig) (a b : C) : Prop :=
  (a < 6 ∧ b < 6) ∧ s.next (color a) (color b)

def matrix (s : Sig) : BitVec 64 :=
  bitmap fun i => succFlag s (i.extractLsb' 3 3) (i.extractLsb' 0 3)

def bool (P : Prop) : Bool := decide P

/-- Semantic encoding. -/
def see (p : Pipe) : Layer :=
  let h := p.here
  pack (matrix h.sig) (bitmap fun q => h.recv (palette q)) h.sig.pal.mask h.sig.mark.mask
    (h.letter false).mask (h.letter true).mask p.near.mask
    (BitVec.ofBool (bool (h.hot true)) ++ BitVec.ofBool (bool (h.hot false)))
    (bool p.On)

def monoPal (p : Pipe) (k : C) : Palette :=
  let h := p.here
  monoVal h.sig.pal h.sig.mark (h.letter false) (h.letter true) p.near k

end

@[simp] lemma bool_spec (P : Prop) : bool P = true ↔ P := by simp [bool]

@[simp] lemma bool_true : bool True = true := (bool_spec _).mpr trivial

lemma get_bitmap (f : Mask → Prop) (i : Mask) : (bitmap f).getLsbD i.toNat ↔ f i := by
  have hi : i.toNat < 64 := i.isLt
  change (BitVec.ofBoolListLE (List.ofFn fun j : Fin 64 => decide (f (BitVec.ofNat 6 j.val)))).getLsbD _ ↔ _
  rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hi]

lemma get_matrix (s : Sig) (a b : C) :
    (matrix s).getLsbD (a ++ b).toNat ↔ succFlag s a b := by
  rw [matrix, get_bitmap]
  have : (a ++ b).extractLsb' 3 3 = a ∧ (a ++ b).extractLsb' 0 3 = b := by revert a b; decide
  rw [this.1, this.2]

lemma see_next (p : Pipe) (a b : C) :
    (see p).bit (next a b) ↔ succFlag p.here.sig a b := by
  unfold see
  rw [bit_next, get_matrix]

lemma see_recv (p : Pipe) (m : Mask) :
    (see p).bit (recv m) ↔ p.here.recv (palette m) := by
  unfold see
  rw [bit_recv, get_bitmap]

lemma see_on (p : Pipe) : (see p).bit on ↔ p.On := by
  unfold see
  rw [bit_on, bool_spec]

lemma see_hot (p : Pipe) (t : Bool) :
    (see p).bit (hot t) ↔ p.here.hot t := by
  unfold see
  rw [bit_hot, BitVec.getLsbD_append]
  cases t <;> simp

lemma get_mask (p : Palette) (a : C) :
    p.mask.getLsbD a.toNat ↔ a < 6 ∧ color a ∈ p := by
  by_cases h : a < 6
  · rw [and_iff_right h]
    have e : a.toNat = (color a).val := by revert a; decide
    rw [e, Palette.getLsbD_mask, decide_eq_true_eq]
  · have : p.mask.getLsbD a.toNat = false := by
      generalize p.mask = m
      revert a m
      decide
    rw [this, eq_false h]; simp

lemma see_mono (p : Pipe) (k : C) (hk : k < 5) (a : C) :
    (see p).bit (mono k a) ↔ a < 6 ∧ color a ∈ monoPal p k := by
  unfold see
  rw [bit_mono (hk := hk)]
  unfold monoPal monoVal
  split_ifs <;> exact get_mask _ _

lemma ext_endpoint {p q : Pipe} (h : see p = see q) :
    p.here = q.here ∧ p.near = q.near ∧ (p.On ↔ q.On) := by
  have mono (k : C) (hk : k < 5) : monoPal p k = monoPal q k := by
    ext a
    have hh := (see_mono p k hk (codeC a)).symm
    rw [h, see_mono q k hk] at hh
    simpa only [Fan.codeC_lt, Fan.color_codeC, true_and] using hh
  refine ⟨?_, mono 4 (by decide), by rw [← see_on, h, see_on]⟩
  refine Half.ext (Sig.ext (mono 0 (by decide)) ?_ (mono 1 (by decide))) ?_ ?_ ?_
  · funext a b
    have hh := (see_next p (codeC a) (codeC b)).symm
    rw [h, see_next] at hh
    simpa only [succFlag, Fan.codeC_lt, Fan.color_codeC, true_and] using propext hh
  · funext b; cases b
    · exact mono 2 (by decide)
    · exact mono 3 (by decide)
  · funext m
    apply propext
    rw [← Fan.palette_mask m, ← see_recv, h, see_recv]
  · funext b
    apply propext
    rw [← see_hot, h, see_hot]

lemma ext_pipe {p q : Pipe} (h : see p = see q)
    (e : p.On → see p.spin = see q.spin) : p = q := by
  obtain ⟨hh, hn, ho⟩ := ext_endpoint h
  refine Pipe.ext hh hn ?_
  by_cases hp : p.On
  · have hf := (ext_endpoint (e hp)).1
    obtain ⟨x, tx⟩ := Option.ne_none_iff_exists'.mp hp
    obtain ⟨y, ty⟩ := Option.ne_none_iff_exists'.mp (ho.mp hp)
    simp only [Pipe.spin, tx, ty] at hf
    rw [tx, ty, hf]
  · have hq := mt ho.mpr hp
    unfold Pipe.On at hp hq
    rw [not_ne_iff.mp hp, not_ne_iff.mp hq]

private theorem mask_ext {x y : BitVec 64}
    (h : ∀ i : Mask, x.getLsbD i.toNat ↔ y.getLsbD i.toNat) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  apply Bool.eq_iff_iff.mpr
  simpa [Nat.mod_eq_of_lt hi] using h (BitVec.ofNat 6 i)

variable [Sound]

lemma pc_eq (g : GI) (c : C) (hc : c < 6) :
    pc g c = codeC (g.frame.perm (color c)) := by
  have h : g.color (Fan.single c) = Fan.single (codeC (g.frame.perm (color c))) := by
    apply paletteOf_injective
    rw [frame_color]
    change _ = palette _
    rw [Fan.palette_single (Fan.codeC_lt _), Fan.color_codeC]
    change g.frame.pal (palette _) = _
    rw [Fan.palette_single hc, Frame.pal_singleton]
  have back (i : C) : i < 6 → code (Fan.single i) = i := by revert i; decide
  rw [pc, h, back _ (Fan.codeC_lt _)]

private def preimage (g : GI) (a : C) : C :=
  if a < 6 then codeC (g.frame.perm.symm (color a)) else a

omit [Sound] in
private lemma preimage_lt (g : GI) (a : C) : preimage g a < 6 ↔ a < 6 := by
  unfold preimage
  split
  · exact iff_of_true (Fan.codeC_lt _) ‹_›
  · rfl

private lemma preimage_eq (g : GI) (a i : C) (hi : i < 6) :
    a = pc g i ↔ preimage g a = i := by
  rw [pc_eq g i hi]
  constructor
  · rintro rfl
    rw [preimage, ite_eq_left (Fan.codeC_lt _), Fan.color_codeC,
      Equiv.symm_apply_apply, Fan.codeC_color hi]
  · rintro rfl
    rw [preimage_lt] at hi
    rw [preimage, ite_eq_left hi, Fan.color_codeC, Equiv.apply_symm_apply, Fan.codeC_color hi]

private lemma edge_bit (g : GI) (a b i j : C) (hi : i < 6) (hj : j < 6) :
    (edge g i j).getLsbD (a ++ b).toNat ↔ preimage g a = i ∧ preimage g b = j := by
  rw [← preimage_eq g _ _ hi, ← preimage_eq g _ _ hj, edge]
  generalize pc g i = k
  generalize pc g j = l
  change (BitVec.twoPow 64 (k ++ l).toNat).getLsbD _ ↔ _
  have ht : (k ++ l).toNat < 64 := (k ++ l).isLt
  rw [BitVec.getLsbD_twoPow, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    and_iff_right ht, eq_comm]
  constructor
  · intro h
    have h := BitVec.eq_of_toNat_eq h
    have ha := congrArg (BitVec.extractLsb' 3 3) h
    rw [BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_left] at ha
    subst k
    exact ⟨rfl, BitVec.append_right_inj _ |>.mp h⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma neck_bit (g : GI) (t : Ty) (a b : C) :
    (necklace g t).getLsbD (a ++ b).toNat ↔
      succFlag t.sig (preimage g a) (preimage g b) := by
  unfold necklace
  split_ifs
  all_goals
    simp (disch := decide) only [BitVec.getLsbD_or, Bool.or_eq_true, edge_bit,
      show ∀ i, (0 : BitVec 64).getLsbD i = false from fun _ => BitVec.getLsbD_zero]
    generalize preimage g a = x
    generalize preimage g b = y
    revert t x y
    unfold succFlag Ty.sig
    decide

lemma necklace_eq (g : GI) (t : Ty) (hg : g.rev = false) :
    necklace g t = matrix (t.sig.turn g.frame) := by
  apply mask_ext
  intro m
  obtain ⟨a, b, rfl⟩ : ∃ a b : C, a ++ b = m := by
    exact ⟨m.extractLsb' 3 3, m.extractLsb' 0 3, by revert m; decide⟩
  rw [get_matrix, neck_bit, succFlag, succFlag, preimage_lt, preimage_lt]
  apply and_congr_right
  rintro ⟨ha, hb⟩
  simp only [preimage, ha, hb, Sig.turn, GI.rev_frame, hg, Bool.false_eq_true,
    ↓reduceIte, Fan.color_codeC]

lemma mask_color (g : GI) (m : Mask) :
    (g.frame.pal (paletteOf m)).mask = g.color m := by
  rw [← frame_color, mask_paletteOf]

omit [Sound] in
private lemma pay_here (p : Q) :
    bitmap (fun q => p.here.recv (palette q)) = p.recv := by
  apply mask_ext; intro i
  rw [get_bitmap]
  change p.recv.getLsbD (paletteOf i).mask.toNat ↔ _
  rw [mask_paletteOf]

private lemma pay_there {p : Q} (hp : p.on) :
    bitmap (fun q => (p.back.here.turn p.g.frame).recv (palette q)) = p.spent := by
  apply mask_ext; intro i
  rw [get_bitmap]
  have h := spent_iff (valid_on hp) (paletteOf i)
  rw [mask_paletteOf, and_iff_right hp] at h
  exact h.symm

omit [Sound] in
private lemma heat_here (p : Q) :
    (BitVec.ofBool (bool (p.here.hot true)) ++
     BitVec.ofBool (bool (p.here.hot false))) = p.hot := by
  have h (t : Bool) : bool (p.here.hot t) = p.heat t :=
    Bool.eq_iff_iff.mpr (by rw [bool_spec]; rfl)
  rw [h, h, Q.heat, Q.heat]
  generalize p.hot = v
  revert v; decide

private lemma heat_there (p : Q) :
    (BitVec.ofBool (bool ((p.back.here.turn p.g.frame).hot true)) ++
     BitVec.ofBool (bool ((p.back.here.turn p.g.frame).hot false))) = p.back.hot := by
  simpa [Half.turn, Frame.side] using heat_here p.back

lemma here_eq (p : Q) : here p = see p.decode := by
  have h : bool p.decode.On = p.on :=
    Bool.eq_iff_iff.mpr (by rw [bool_spec, Q.decode_on])
  rw [here, see]
  rw [h, necklace_eq _ _ (by rfl), frame_zero, Sig.turn_one]
  simp only [Q.decode, pay_here, heat_here]
  simp only [Q.here, Ty.sig, mask_paletteOf]
  rfl

lemma there_eq {p : Q} (hp : p.on) :
    there p = see p.decode.spin := by
  rw [there, see]
  rw [ite_eq_left hp, Q.decode, ite_eq_left hp]
  simp only [Pipe.spin]
  rw [pay_there hp, heat_there, necklace_eq _ _ (rev_g p)]
  simp [Q.here, Ty.sig, Half.turn, Sig.turn, Frame.side, mask_color, Pipe.On]
  rfl

end OAI.Geometry.PlaneColoring.Pipes.Layer
