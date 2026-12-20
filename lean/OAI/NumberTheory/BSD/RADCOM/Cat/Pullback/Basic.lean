module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Pullback.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Wt

/-!
# Pullbacks via elements
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.IsPullback
open Arr Ob

variable {C : Sheet} {f g h k : C.Arr} {x y z : C.El}

attribute [wt_fwd] left right top bot

theorem comm_apply (p : IsPullback f g h k) (x : C.El) : h (f x) = k (g x) := by
  have := congrArg (fun a : C.Arr => a x) p.exact.comp
  rwₒ [comp_apply, pair_apply, copair_zip, neg_apply, zero_apply] at this
  exact neg_add_eq_zero.mp this

theorem comm (p : IsPullback f g h k) : h ⊚ f = k ⊚ g :=
  Arr.ext (by wt) (by wt) (comm_apply p)

theorem lift_el (p : IsPullback f g h k)
    (hx : x ∈ h.src.full) (hy : y ∈ k.src.full) (e : h x = k y) :
    ∃ z ∈ f.src.full, f z = x ∧ g z = y := by
  have : h.src.zip k.src x y ∈ (f.pair g).im := by
    rw [p.exact.eq]
    exact mem_ker.mpr ⟨by wt, by rwₒ [copair_zip, neg_apply, e, neg_add_cancel]⟩
  obtain ⟨z, hz, hz'⟩ := mem_im.mp this
  rwₒ [pair_apply, p.top, p.bot, zip_eq_iff] at hz'
  exact ⟨z, hz, hz'⟩

theorem inj (p : IsPullback f g h k) (hx : x ∈ f.src.full) (hy : y ∈ f.src.full)
    (m : f x = f y) (n : g x = g y) : x = y :=
  p.mono.inj hx hy (by rwₒ [pair_apply, pair_apply, m, n])

theorem im_pair_le
    (t : f.tgt = h.src) (b : g.tgt = k.src)
    (comm : h ⊚ f = k ⊚ g) :
    (f.pair g).im ≤ ((-h).copair k).ker := by
  have l : f.src = g.src := by simpa only [src_comp, tgt_comp] using congrArg Arr.src comm
  have r : h.tgt = k.tgt := by simpa only [src_comp, tgt_comp] using congrArg Arr.tgt comm
  rintro _ ⟨z, _, rfl⟩
  have e : h (f z) = k (g z) := congrArg (fun a : C.Arr => a z) comm
  exact mem_ker.mpr ⟨by wt, by rwₒ [pair_apply, copair_zip, neg_apply, e, neg_add_cancel]⟩

theorem of_lift_el
    (t : f.tgt = h.src) (b : g.tgt = k.src)
    (comm : h ⊚ f = k ⊚ g)
    (mono : (f.pair g).Mono)
    (lift : ∀ ⦃x y : C.El⦄, x ∈ h.src.full → y ∈ k.src.full → h x = k y →
      ∃ z ∈ f.src.full, f z = x ∧ g z = y) :
    IsPullback f g h k := by
  have l : f.src = g.src := by simpa only [src_comp, tgt_comp] using congrArg Arr.src comm
  have r : h.tgt = k.tgt := by simpa only [src_comp, tgt_comp] using congrArg Arr.tgt comm
  refine ⟨l, r, t, b, mono, by wt, le_antisymm (im_pair_le t b comm) ?_⟩
  intro z hz
  obtain ⟨hz, e⟩ := mem_ker.mp hz
  change z ∈ (h.src ⊞ k.src).full at hz
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_zip hz
  rwₒ [copair_zip, neg_apply, neg_add_eq_zero] at e
  obtain ⟨w, hw, ex, ey⟩ := lift hx hy e
  exact mem_im.mpr ⟨w, hw, by rwₒ [pair_apply, ex, ey, t, b]⟩

theorem ker (p : IsPullback f g h k) : f.ker ⊓ g.ker = ⊥ := by
  rw [← ker_pair p.left]
  exact p.mono

theorem flip (p : IsPullback f g h k) : IsPullback g f k h := by
  apply of_lift_el p.bot p.top p.comm.symm
  · rw [Mono, ker_pair p.left.symm, inf_comm, p.ker]
  · intro x y hx hy e
    obtain ⟨z, hz, ez⟩ := p.lift_el hy hx e.symm
    exact ⟨z, p.left ▸ hz, ez.symm⟩

theorem base_change (p : IsPullback f g h k) (U : C.Cut) :
    h.comap (k.map U) = f.map (g.comap U) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, yu, e⟩ := mem_map'.mp hx.2
    obtain ⟨z, hz, ex, ey⟩ := p.lift_el hx.1 hy e.symm
    exact mem_map.mpr ⟨z, mem_comap.mpr ⟨p.left ▸ hz, ey.symm ▸ yu⟩, ex⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact mem_comap.mpr ⟨by wt, mem_map.mpr ⟨_, hz.2, (p.comm_apply z).symm⟩⟩

theorem comap_im (p : IsPullback f g h k) : h.comap k.im = f.im := by
  rwₒ [← map_full (f := k) rfl, p.base_change, comap_full, map_full]

theorem map_ker (p : IsPullback f g h k) : f.map g.ker = h.ker := by
  simpa using (p.base_change ⊥).symm

theorem inf_im (p : IsPullback f g h k) : h.im ⊓ k.im = (h ⊚ f).im := by
  rw [im_comp, ← p.comap_im, map_comap]

theorem epi (p : IsPullback f g h k) (e : k.Epi) : f.Epi := by
  rwₒ [Epi, ← p.comap_im, e.im, comap_full, p.top]

theorem mono_iff (p : IsPullback f g h k) : f.Mono ↔ k.Mono := by
  rwₒ [Mono, Mono, ← p.flip.map_ker, map_eq_bot_iff]
  exact ⟨fun e => by rw [e]; exact bot_le, fun e => (inf_eq_left.mpr e).symm.trans p.ker⟩

variable {a b : C.Arr}

theorem cancel (p : IsPullback f g h k)
    (ta : a.tgt = f.src) (tb : b.tgt = f.src)
    (e : f ⊚ a = f ⊚ b) (e' : g ⊚ a = g ⊚ b) : a = b :=
  p.mono.cancel ta tb (by rwₒ [pair_comp, pair_comp, e, e'])

theorem lift (p : IsPullback f g h k)
    (t : a.tgt = h.src) (u : b.tgt = k.src)
    (comm : h ⊚ a = k ⊚ b) :
    ∃ c, (c :ₒ a.src ⟶ f.src) ∧ f ⊚ c = a ∧ g ⊚ c = b := by
  have e : (a.pair b).im ≤ (f.pair g).im := by
    rw [p.exact.eq]
    exact im_pair_le t u comm
  obtain ⟨c, tc, ec⟩ := (exists_comp_eq_iff p.mono (by wt)).mpr e
  have : a.src = b.src := by simpa only [src_comp] using congrArg Arr.src comm
  refine ⟨c, tc, ?_, ?_⟩
  · rwₒ [← fst_comp_pair t u, ← ec, ← comp_assoc, fst_comp_pair]
  · rwₒ [← snd_comp_pair t u, ← ec, ← comp_assoc, snd_comp_pair]

end OAI.NumberTheory.BSD.RADCOM.Sheet.IsPullback
