module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart
public import OAI.NumberTheory.Langlands.LatticeModifications.CostumeTour

/-!
# The projected signed window

Compression of a signed chart between its ordinary projectors, also
viewed as the splitting of a two-cut cell.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.DoubleExpose
open scoped Ac
open LatticeModifications Dust

variable {N C : Ac.{0}} {X : N}

theorem moved {s : Slice X} (hs : s.Split) (F : AF N C) : (s.map F).Split :=
  (F.map_seq ..).symm.trans ((congrArg F.map hs).trans (F.map_aid _))

section

variable [Abel N] {s r : Slice X}

theorem sync (hs : s.Split) (hr : r.Split)
    (h : s.down.ker ≤ r.down.ker) (k : s.up.range ≤ r.up.range) :
    s.proj = r.proj := by
  apply Mor.ext
  intro x
  have hx : x - s.proj x ∈ s.down.ker := by
    rw [Mor.mem_ker, Mor.map_sub, ← Mor.seq_apply]
    rw [Slice.proj, Mor.seq_assoc, hs, Mor.seq_aid, sub_self]
  have e := Mor.mem_ker.mp (h hx)
  rw [Mor.map_sub, sub_eq_zero] at e
  obtain ⟨y, hy⟩ := k (show s.proj x ∈ s.up.range from ⟨s.down x,(Mor.seq_apply ..).symm⟩)
  change s.proj x = (r.down ≫ₐ r.up) x
  rw [Mor.seq_apply, e, ← hy,
    ← Mor.seq_apply r.up, hr, Mor.aid_apply]

end

variable (s : Slice X) (r : Slice s.v)

def clip : Slice X := ⟨r.v, s.down ≫ₐ r.down, r.up ≫ₐ s.up⟩

theorem clip_split (hs : s.Split) (hr : r.Split) : (clip s r).Split := by
  change (r.up ≫ₐ s.up) ≫ₐ s.down ≫ₐ r.down = _
  rw [Mor.seq_assoc, ← Mor.seq_assoc s.up, hs, Mor.aid_seq, hr]
  rfl

abbrev leak := s.down ≫ₐ (aid _ - r.proj)

section
variable [Abel C] (F : AF N C)

theorem range_clip (hs : s.Split) (hr : r.Split) :
    (F.map (clip s r).up).range =
      (F.map s.proj).range ⊓ (F.map (leak s r)).ker := by
  apply le_antisymm
  · apply le_inf
    · have e : (clip s r).up ≫ₐ s.proj = (clip s r).up := by
        change (r.up ≫ₐ s.up) ≫ₐ s.down ≫ₐ s.up = _
        rw [Mor.seq_assoc, ← Mor.seq_assoc s.up, hs, Mor.aid_seq]
        rfl
      rw [← e, F.map_seq]
      exact Mor.range_seq_le ..
    · rw [Mor.range_le_ker_iff, ← F.map_seq]
      change F.map ((r.up ≫ₐ s.up) ≫ₐ s.down ≫ₐ (aid _ - r.down ≫ₐ r.up)) = _
      rw [Mor.seq_assoc, ← Mor.seq_assoc s.up, hs, Mor.aid_seq, Mor.seq_sub,
        ← Mor.seq_assoc, hr, Mor.seq_aid, Mor.aid_seq, sub_self, F.map_zero]
      rfl
  · have e : (leak s r) ≫ₐ s.up = s.proj - (clip s r).proj := by
      unfold leak Slice.proj clip
      simp only [Mor.seq_sub, Mor.sub_seq, Mor.seq_aid, Mor.seq_assoc]
    rintro x ⟨⟨y, hy⟩, hx⟩
    have sy : s.proj ≫ₐ s.proj = s.proj := by
      unfold Slice.proj
      rw [Mor.seq_assoc, ← Mor.seq_assoc s.up, hs, Mor.aid_seq]
    have sx : F.map s.proj x = x := by
      rw [← hy, ← Mor.seq_apply, ← F.map_seq, sy]
    have k : F.map ((leak s r) ≫ₐ s.up) x = 0 := by
      rw [F.map_seq, Mor.seq_apply, Mor.mem_ker.mp hx, Mor.map_zero]
    rw [e, F.map_sub, Mor.sub_apply, sub_eq_zero, sx,
      Slice.proj, F.map_seq, Mor.seq_apply] at k
    exact ⟨_, k.symm⟩

end

variable [Tensor N] {K : Ac.{0}} [Tensor K]
variable {m : Mill K Badge} {G : TFun K N} (a : Chart m G) (c : Cell Badge)

abbrev cut : Slice (a.col c).v :=
  ⟨_, a.weave.retract c, a.weave.inc c⟩

abbrev slide := clip (a.col c) (cut a c)

theorem slide_down :
    (slide a c).down = (a.col c).proj ≫ₐ (a.signed c).down :=
  (Mor.seq_assoc ..).symm

theorem cut_split (h : a.Splits c) : (cut a c).Split := by
  change ((a.signed c).up ≫ₐ (a.col c).down) ≫ₐ (a.col c).up ≫ₐ _ = _
  erw [Mor.seq_assoc, ← Mor.seq_assoc (a.col c).down]
  exact h.split

omit [Tensor N] in
private theorem split_move {s : Slice X} (hs : s.Split) {Y} (e : IsoA X Y) :
    (s.move e).Split := by
  change (s.up ≫ₐ e.hom) ≫ₐ e.inv ≫ₐ s.down = _
  rw [Mor.seq_assoc, ← Mor.seq_assoc e.hom, e.hom_inv, Mor.aid_seq, hs]
  rfl

omit [Tensor N] in
private theorem split_bipros {ι : Type} [Finite ι] {Y : ι → N}
    (s : ∀ i, Slice (Y i)) (hs : ∀ i, (s i).Split) :
    (Slice.bipros s).Split := by
  change bipro.map (fun i => (s i).up) ≫ₐ bipro.map _ = _
  rw [bipro.map_seq_map, show (fun i => _) = (fun i => aid (s i).v) from funext hs,
    bipro.map_aid]
  rfl

theorem col_split (hs : (a.base c.A).Split) : (a.col c).Split := by
  apply split_move
  apply split_bipros
  intro i
  apply split_move
  change (a.base c.A).up ▷ₐ _ ≫ₐ (a.base c.A).down ▷ₐ _ = _
  rw [← wr_seq, hs, tMap_aid]
  rfl

theorem slide_split (hs : (a.base c.A).Split) (h : a.Splits c) :
    (slide a c).Split :=
  clip_split _ _ (col_split a c hs) (cut_split a c h)

theorem slide_range [Abel C] (F : AF N C)
    (hs : (a.base c.A).Split) (h : a.Splits c) :
    (F.map (slide a c).up).range =
      (F.map (a.col c).proj).range ⊓ (F.map (a.cob c)).ker :=
  range_clip _ _ _ (col_split a c hs) (cut_split a c h)

section
variable (G m)

abbrev cable (i : Bits c.G) :
    Mor (G (m.b.v c.A) ⊗ₒ G (m.car c.G)) (G (m.cell c).col) :=
  (G.mul _ _).hom ≫ₐ G.map (bipro.incl (fun _ => m.term c.A c.G) i)

theorem cable_ext {Y : N} {f g : Mor (G (m.cell c).col) Y}
    (h : ∀ i, cable m G c i ≫ₐ f = cable m G c i ≫ₐ g) :
    f = g := by
  apply (G.biproIso (fun _ : Bits c.G => m.term c.A c.G)).inv_isIso.cancel_left.mp
  apply bipro.ext_out
  intro i
  specialize h i
  unfold cable at h
  rw [Mor.seq_assoc, Mor.seq_assoc] at h
  erw [AF.incl_biproIso_inv_seq, AF.incl_biproIso_inv_seq]
  exact (G.mul _ _).hom_isIso.cancel_left.mp h

end

private theorem terms_wire {ι : Type} [Finite ι] (H) (A : ι → Badges) (i : ι) :
    let k := G.map (bipro.incl (fun i => m.term (A i) H) i)
    k ≫ₐ (a.terms H A).proj = (a.term (A i) H).proj ≫ₐ k := by
  change G.map _ ≫ₐ (((G.biproIso _).hom ≫ₐ bipro.map _) ≫ₐ
    bipro.map _ ≫ₐ (G.biproIso _).inv) = _
  rw [Mor.seq_assoc, AF.incl_biproIso_hom_seq, bipro.incl_map_seq,
    bipro.incl_map_seq, AF.incl_biproIso_inv]
  exact (Mor.seq_assoc ..).symm

private theorem term_wire (H) (A : Badges) :
    (G.mul _ _).hom ≫ₐ (a.term A H).proj =
      (a.base A).proj ▷ₐ G (m.car H) ≫ₐ (G.mul _ _).hom := by
  change _ ≫ₐ (((G.mul _ _).inv ≫ₐ _ ▷ₐ _) ≫ₐ _ ▷ₐ _ ≫ₐ _) = _
  rw [Mor.seq_assoc, IsoA.hom_inv_seq, ← Mor.seq_assoc, ← wr_seq]
  rfl

theorem cable_proj (i : Bits c.G) :
    cable m G c i ≫ₐ (a.col c).proj =
      (a.base c.A).proj ▷ₐ _ ≫ₐ cable m G c i := by
  unfold cable
  rw [Mor.seq_assoc]
  refine (congrArg _ (terms_wire a _ (fun _ => c.A) i)).trans ?_
  erw [← Mor.seq_assoc, term_wire, Mor.seq_assoc]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.DoubleExpose
