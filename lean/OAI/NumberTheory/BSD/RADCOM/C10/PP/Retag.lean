module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.MakePair
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.AtomLaw
import OAI.NumberTheory.BSD.RADCOM.C10.PP.InstallJoint
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.TrayProducts

/-!
# Desk retagging and products

Reindexing (including arbitrary color changes), sums, and
installation. Only uses plug/atom laws, not PP semantics.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Ob Arr

variable {I : Type} (s : Kit)

namespace Desk

variable {a b c : Desk}

theorem Emb.trans_shade (e : a.Emb b) :
    e.anc.trans b.shade = a.shade :=
  Function.Embedding.ext e.shade_eq

theorem Emb.trans_pinTint (e : a.Emb b) :
    e.pin.trans (pinTint b.paint) = pinTint a.paint :=
  Function.Embedding.ext fun j => congrArg Sum.inl (e.paint_eq j)

@[expose] def Sum.symm (j : Sum a b c) : Sum b a c :=
  ⟨j.right, j.left, j.anc.symm, j.pin.symm⟩

variable [s.PlugLaw]

local instance desk_atom_K_empty (d : Desk) : IsEmpty d.atom.K := inferInstanceAs (IsEmpty Empty)

omit [s.PlugLaw] in
theorem board_eq (d : Desk) :
    d.board s = s.anc d.shade * s.plate d.P (pinTint d.paint) := by
  rw [board, Kit.board, Kit.panel, s.tray_empty, mul_one]
  rfl

theorem apart_plate [Fintype I] (d : Desk) (P : Pins I) (t : P.J ↪ Shade)
    (hs : Sep (pinTint d.paint) t) :
    (d.board s).Apart (s.plate P t) := by
  rw [board_eq]
  exact (s.anc_apart_plate ..).mul_left (s.plate_apart hs)

namespace Iso

variable (e : a.Iso b)

omit [s.PlugLaw] in
theorem retag_eq :
    e.retag s =
      s.ancRetag a.shade (e.anc.trans b.shade) *
      s.plateRetag a.P (pinTint a.paint) (e.pin.trans (pinTint b.paint)) :=
  rfl

omit [s.PlugLaw] in
theorem retag_boardMap :
    e.retag s = s.boardMap a.shade b.shade e.atom := by
  rw [retag_eq, Kit.boardMap, Kit.panelMap, Kit.panelRetag, s.trayRetag_empty, mul_one]
  rfl

@[wt, simp] theorem src_retag : (e.retag s).src = a.board s := by
  rw [retag_eq, src_mul, Kit.src_ancRetag, Kit.src_plateRetag, board_eq]

@[wt, simp] theorem tgt_retag : (e.retag s).tgt = b.board s := by
  rw [retag_eq, tgt_mul, Kit.tgt_ancRetag, Kit.tgt_plateRetag, board_eq,
    s.anc_surj b.shade _ e.anc_surj, s.plate_surj (pinTint b.paint) e.toPinEmb e.pin_surj]

theorem retag_on : e.retag s :ₒ a.board s ⟶ b.board s := by wt

@[wt] theorem retag_iso : (e.retag s).Iso := by
  rw [retag_boardMap]
  exact s.boardMap_iso ..

theorem retag_of_preserving
    (ha : e.anc.trans b.shade = a.shade)
    (hp : e.pin.trans b.paint = a.paint) :
    e.retag s = (a.board s).id := by
  have ht : e.pin.trans (pinTint b.paint) = pinTint a.paint := congrArg pinTint hp
  rw [retag_eq, ha, ht, s.ancRetag_self, s.plateRetag_self, board_eq, id_mul]

@[simp] theorem retag_refl (a : Desk) :
    (refl a).retag s = (a.board s).id :=
  (refl a).retag_of_preserving s rfl rfl

theorem retag_trans (f : b.Iso c) :
    (e.trans f).retag s = f.retag s ⊚ e.retag s := by
  rwₒ [retag_eq, retag_eq, retag_eq,
    s.ancRetag_surj b.shade _ _ e.anc_surj,
    s.plateRetag_surj (pinTint b.paint) _ e.toPinEmb e.pin_surj,
    ← comp_mul_comp, Kit.ancRetag_comp, Kit.plateRetag_comp]
  rfl

@[simp] theorem symm_comp_retag :
    e.symm.retag s ⊚ e.retag s = (a.board s).id := by
  rw [← retag_trans, trans_symm, retag_refl]

@[simp] theorem comp_symm_retag :
    e.retag s ⊚ e.symm.retag s = (b.board s).id := by
  rw [← retag_trans, symm_trans, retag_refl]

omit [s.PlugLaw] in
theorem map_core [s.AtomLaw] : (e.retag s).map (a.core s) = b.core s := by
  rw [retag_boardMap, a.core_eq, b.core_eq]
  exact (s.atom_iso _ _ e.anc_surj e.full_atom).symm

end Iso

namespace Sum

variable (j : Sum a b c)
include j

omit [s.PlugLaw] in
theorem shade_sep : Sep a.shade b.shade := by
  intro i k
  rw [← j.left.shade_eq, ← j.right.shade_eq]
  exact c.shade.injective.ne (j.anc.disj _ _)

omit [s.PlugLaw] in
theorem paint_sep : Sep a.paint b.paint := by
  intro i k
  rw [← j.left.paint_eq, ← j.right.paint_eq]
  exact c.paint.injective.ne (j.pin.disj _ _)

theorem apart : (a.board s).Apart (b.board s) :=
  s.board_apart j.shade_sep
    (fun _ _ => Sum.inl_injective.ne (j.paint_sep _ _))
    (fun i => Empty.elim i)

theorem board : c.board s = a.board s * b.board s := by
  rw [board_eq, board_eq, board_eq, s.anc_split _ j.anc,
    s.plate_split _ j.left.toPinEmb j.right.toPinEmb j.pin,
    j.left.trans_shade, j.right.trans_shade,
    j.left.trans_pinTint, j.right.trans_pinTint,
    mul_assoc, ← mul_assoc (s.anc b.shade), (s.anc_apart_plate ..).eq,
    mul_assoc, mul_assoc]

omit [s.PlugLaw] in
theorem atomSplit : AtomSplit j.left.atom j.right.atom where
  anc := j.anc
  spr := j.pin
  ind := ⟨fun i => Empty.elim i, fun i => Empty.elim i⟩
  cross k := Empty.elim k

omit [s.PlugLaw] in
theorem core [s.AtomLaw] :
    c.core s = a.core s * b.core s := by
  rw [a.core_eq, b.core_eq, c.core_eq,
    s.atom_split _ j.atomSplit j.left.preserving_atom j.right.preserving_atom,
    j.left.trans_shade, j.right.trans_shade]

end Sum

variable {a' c' : Desk}

omit [s.PlugLaw] in
theorem square_shade {e : a.Emb c} {e' : a'.Emb c'}
    {l : a.Iso a'} {z : c.Iso c'}
    (h : e.toPinEmb.trans z.toPinEmb = l.toPinEmb.trans e'.toPinEmb) :
    e.anc.trans (z.anc.trans c'.shade) = l.anc.trans a'.shade := by
  rw [← e'.trans_shade]
  exact congrArg (fun p => p.anc.trans c'.shade) h

omit [s.PlugLaw] in
theorem square_pinTint {e : a.Emb c} {e' : a'.Emb c'}
    {l : a.Iso a'} {z : c.Iso c'}
    (h : e.toPinEmb.trans z.toPinEmb = l.toPinEmb.trans e'.toPinEmb) :
    e.pin.trans (z.pin.trans (pinTint c'.paint)) = l.pin.trans (pinTint a'.paint) := by
  rw [← e'.trans_pinTint]
  exact congrArg (fun p => p.pin.trans (pinTint c'.paint)) h

theorem Sum.retag {b' : Desk} (j : Sum a b c) (j' : Sum a' b' c')
    (l : a.Iso a') (r : b.Iso b') (z : c.Iso c')
    (hl : j.left.toPinEmb.trans z.toPinEmb = l.toPinEmb.trans j'.left.toPinEmb)
    (hr : j.right.toPinEmb.trans z.toPinEmb = r.toPinEmb.trans j'.right.toPinEmb) :
    z.retag s = l.retag s * r.retag s := by
  have hc : Commute
      (s.ancRetag b.shade (r.anc.trans b'.shade))
      (s.plateRetag a.P (pinTint a.paint) (l.pin.trans (pinTint a'.paint))) := by
    apply commute_of_apart
    · rw [Kit.src_ancRetag, Kit.src_plateRetag]; exact s.anc_apart_plate ..
    · rw [Kit.tgt_ancRetag, Kit.tgt_plateRetag]; exact s.anc_apart_plate ..
  rw [Iso.retag_eq, Iso.retag_eq, Iso.retag_eq,
    s.ancRetag_split _ _ j.anc,
    s.plateRetag_split _ _ j.left.toPinEmb j.right.toPinEmb j.pin,
    j.left.trans_shade, j.right.trans_shade,
    j.left.trans_pinTint, j.right.trans_pinTint,
    square_shade hl, square_shade hr, square_pinTint hl, square_pinTint hr,
    mul_assoc, hc.left_comm, mul_assoc]

namespace Adds

variable [Fintype I] {f : I ↪ a.I} {f' : I ↪ a'.I}
    {R : Pins I} {α β : R.J ↪ ℕ} (k : a.Adds c f R α)
include k

omit [s.PlugLaw] in
theorem new_pinTint :
    k.new.pin.trans (pinTint c.paint) = pinTint α :=
  Function.Embedding.ext fun j => congrArg Sum.inl (k.paint_new j)

theorem board :
    c.board s = a.board s * s.plate R (pinTint α) := by
  rw [board_eq, board_eq,
    s.anc_surj c.shade k.anc k.anc_surj,
    s.plate_split _ k.toPinEmb k.new k.split,
    k.trans_shade, k.trans_pinTint, k.new_pinTint,
    mul_assoc]

theorem apart : (a.board s).Apart (s.plate R (pinTint α)) :=
  a.apart_plate s R _ k.tint_sep

/-- Apartness also with pin windows. -/
theorem apart_windows (r : R.J → ℝ) :
    (a.board s).Apart (s.pinWindows R (pinTint α) r) := by
  rw [a.board_eq]
  kit_apart
  exact k.tint_sep _ _

/-- Along isomorphic installations of the same pins, retag splits. -/
theorem retag (k' : a'.Adds c' f' R β) (l : a.Iso a') (z : c.Iso c')
    (hl : k.toPinEmb.trans z.toPinEmb = l.toPinEmb.trans k'.toPinEmb)
    (hr : k.new.trans z.toPinEmb = k'.new) :
    z.retag s = l.retag s * s.plateRetag R (pinTint α) (pinTint β) := by
  have hn : k.new.pin.trans (z.pin.trans (pinTint c'.paint)) = pinTint β :=
    (congrArg (fun p => p.pin.trans (pinTint c'.paint)) hr).trans k'.new_pinTint
  rw [Iso.retag_eq, Iso.retag_eq,
    s.ancRetag_surj c.shade _ k.anc k.anc_surj,
    s.plateRetag_split _ _ k.toPinEmb k.new k.split,
    k.trans_shade, k.trans_pinTint, k.new_pinTint,
    square_shade hl, square_pinTint hl, hn, mul_assoc]

end Adds
end Desk

namespace PinSplit.Pair

variable {P R Q : Pins I}

section
variable [Fintype I] {t : PinSplit P R Q} {α β : R.J ↪ ℕ} {c c' : Ctx P} {d d' : Ctx Q}
    (j : t.Pair α c d)
include j
variable [s.PlugLaw]

theorem board : d.board s = c.board s * s.plate R (pinTint α) :=
  j.adds.board s

theorem apart : (c.board s).Apart (s.plate R (pinTint α)) :=
  j.adds.apart s

theorem retag (j' : t.Pair β c' d') (e : c.Iso c') (g : d.Iso d')
    (h : j.toPinEmb.trans g.toPinEmb = e.toPinEmb.trans j'.toPinEmb) :
    g.retag s = e.retag s * s.plateRetag R (pinTint α) (pinTint β) := by
  apply j.adds.retag s j'.adds _ _ h
  change (t.right.trans d.incl).trans _ = t.right.trans d'.incl
  rw [PinEmb.trans_assoc, g.comm]

end

/-! ## Extending and restricting isomorphisms of installation pairs

Below, compatible isomorphisms of a pair commute on underlying pins;
thus `retag` above applies immediately.
-/

variable [Finite I] {t : PinSplit P R Q} {α β : R.J ↪ ℕ} {c c' : Ctx P} {d d' : Ctx Q}
    (j : t.Pair α c d) (j' : t.Pair β c' d')

/-- Extend an isomorphism on the left. -/
theorem exists_iso_right (e : c.Iso c') :
    ∃ g : d.Iso d', j.toPinEmb.trans g.toPinEmb = e.toPinEmb.trans j'.toPinEmb := by
  let a := Equiv.ofBijective j.anc ⟨j.anc.injective, j.anc_surj⟩
  let p := e.toPinEmb.trans j'.toPinEmb
  let q := t.right.trans d'.incl
  let u := a.symm.toEmbedding.trans p.anc
  have hl : j.anc.trans u = p.anc :=
    Function.Embedding.ext fun i => congrArg p.anc (a.symm_apply_apply i)
  have hinc : d.incl.anc.trans u = d'.incl.anc := by
    have he := congrArg PinEmb.anc e.comm
    rw [PinEmb.trans_anc] at he
    rw [← j.incl_anc, ← j'.incl_anc, ← he]
    exact congrArg c.incl.anc.trans hl
  have hr : (t.right.trans d.incl).anc.trans u = q.anc := by
    simpa [q] using hinc
  have hs : Sep p.pin q.pin := fun _ _ => j'.split.disj _ _
  let z := PinEmb.glue j.toPinEmb (t.right.trans d.incl) j.split p q hs u hl hr
  have zl : j.toPinEmb.trans z = p := PinEmb.trans_glue_left _ _ _ _ _ hs u hl hr
  have zr : (t.right.trans d.incl).trans z = q :=
    PinEmb.trans_glue_right _ _ _ _ _ hs u hl hr
  refine ⟨⟨⟨z, ?_, ?_⟩, ?_⟩, zl⟩
  · exact (j'.anc_surj.comp e.anc_surj).comp a.symm.surjective
  · intro i
    rcases j'.split.cover i with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨i, rfl⟩ := e.pin_surj i
      exact ⟨j.pin i, congrArg (fun w => w.pin i) zl⟩
    · exact ⟨d.incl.pin (t.right.pin i), congrArg (fun w => w.pin i) zr⟩
  · change d.incl.trans z = _
    apply t.emb_ext
    · rw [← PinEmb.trans_assoc, ← j.comm, ← j'.comm, PinEmb.trans_assoc, zl]
      change c.incl.trans (e.toPinEmb.trans _) = _
      rw [← PinEmb.trans_assoc, e.comm]
    · exact zr

/-- Restrict an isomorphism on the right. -/
theorem exists_iso_left (g : d.Iso d') :
    ∃ e : c.Iso c', j.toPinEmb.trans g.toPinEmb = e.toPinEmb.trans j'.toPinEmb := by
  let p := j.toPinEmb.trans g.toPinEmb
  have hright (i) :
      g.pin ((t.right.pin.trans d.incl.pin) i) = (t.right.pin.trans d'.incl.pin) i :=
    congrArg (fun w => w.pin (t.right.pin i)) g.comm
  have ha : Set.range p.anc ⊆ Set.range j'.anc := fun _ _ => j'.anc_surj _
  have hp : Set.range p.pin ⊆ Set.range j'.pin := by
    rintro _ ⟨i,rfl⟩
    rcases j'.split.cover (p.pin i) with h | ⟨k,h⟩
    · exact h
    · exact False.elim (j.split.disj i k
        (g.pin.injective ((hright k).trans h).symm))
  let z := p.lift j'.toPinEmb ha hp
  have hz : z.trans j'.toPinEmb = j.toPinEmb.trans g.toPinEmb :=
    p.lift_trans _ ha hp
  refine ⟨⟨⟨z, ?_, ?_⟩, ?_⟩, hz.symm⟩
  · intro i
    have hs : Function.Surjective p.anc := g.anc_surj.comp j.anc_surj
    obtain ⟨k,hk⟩ := hs (j'.anc i)
    exact ⟨k,j'.anc.injective ((congrArg (fun w => w.anc k) hz).trans hk)⟩
  · intro i
    obtain ⟨k,hk⟩ := g.pin_surj (j'.pin i)
    rcases j.split.cover k with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · exact ⟨k,j'.pin.injective ((congrArg (fun w => w.pin k) hz).trans hk)⟩
    · exact False.elim (j'.split.disj i k (hk.symm.trans (hright k)))
  · change c.incl.trans z = _
    apply j'.toPinEmb.trans_injective
    beta_reduce
    rw [PinEmb.trans_assoc, hz, ← PinEmb.trans_assoc, j.comm, PinEmb.trans_assoc,
      g.comm, j'.comm]

end PinSplit.Pair
end OAI.NumberTheory.BSD.RADCOM.C10
