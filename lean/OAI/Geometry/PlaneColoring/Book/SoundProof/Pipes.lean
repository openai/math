module

public import OAI.Tactic.BitVec
public import OAI.Geometry.PlaneColoring.Book.SoundProof.Frames
public import OAI.Geometry.PlaneColoring.Book.SoundProof.PipeChecks

/-! Decode correctness from the pipe and frame checks. -/

noncomputable section

namespace OAI.Geometry.PlaneColoring.Book.SoundProof
open Pipes AtlasProof

private structure Checks : Prop where
  frames : FrameChecks
  pipes : PipeChecks
  sym : SymCheck

namespace Checks
variable (c : Checks)
include c

private lemma action (p : Q) (g : GI) (h : g.stab p.ty) : Action p g := by
  obtain ⟨e, ht|low⟩ := c.sym _ _ h
  · have act := c.pipes.long (symId p.ty g) p.idx
    rw [← ht, e] at act
    simpa only [Q.ty, Q.idx, BitVec.extractLsb'_append_extractLsb'] using act
  · let k := BitVec.ofNat 4 (symId p.ty g).toNat
    have ext : k.setWidth 7 = symId p.ty g := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt low]
      exact Nat.mod_eq_of_lt (by omega)
    have act := c.pipes.short p.ty k p.idx
    rw [ext, e] at act
    simpa only [Q.ty, Q.idx, BitVec.extractLsb'_append_extractLsb'] using act

private lemma stock (p : Q) : Local p := (c.pipes.stock p).1

private lemma valid {p : Q} (hp : p.on) : p.valid := ((c.stock p).2.2.2 hp).1

/-! ### Masks -/

private lemma recv (p : Q) (a : Palette) : p.here.recv a ↔ Has p a.mask :=
  (c.pipes.masks p a.mask).1

private lemma mask (g : GI) (a : Palette) : (g.frame.pal a).mask = g.color a.mask :=
  paletteOf_injective (by rw [c.frames.color, paletteOf_mask, paletteOf_mask])

private lemma push {p q : Q} {g : GI} (h : Push g p q) (a : Palette) :
    p.here.recv a → q.here.recv (g.frame.pal a) := by
  rw [c.recv, c.recv, c.mask]
  have forMask (m : Mask) : Has p m → Has q (g.color m) := by
    rintro ⟨ne,rfl | rfl | rfl⟩
    · exact h.1 ne
    · exact h.2.1 ne
    · exact h.2.2 ne
  exact forMask _

private lemma spent (p : Q) (a : Palette) :
    p.spent.getLsbD a.mask.toNat ↔ p.on ∧ (p.back.here.turn p.g.frame).recv a := by
  change _ ↔ _ ∧ p.back.here.recv _
  rw [c.recv, ← c.frames.inverse, c.mask]
  exact (c.pipes.masks p a.mask).2

private lemma face_iff {g h : GI} {p q : Q} {b : Bool} :
    face g p b = face h q b ↔
    (p.here.turn g.frame).letter b = (q.here.turn h.frame).letter b ∧
    (p.here.turn g.frame).hot b = (q.here.turn h.frame).hot b := by
  rw [face, face, BitVec.append_inj, BitVec.ofBool_eq_iff_eq]
  apply and_congr
  · rw [← paletteOf_injective.eq_iff, c.frames.color, c.frames.color]
    rfl
  · have aux : ∀ x y : Bool, x = y ↔ ((x = true) = (y = true)) := by decide
    exact aux _ _

/-! ### Transport -/

private lemma via {p q : Q} {g : GI} (hp : p.valid) (v : Via p g q) :
    q.here = p.here.turn g.frame := by
  obtain ⟨hs,rfl⟩ := v
  obtain ⟨_,left,right,fwd,bwd,_⟩ := c.action p g hs hp hs
  rw [c.face_iff, c.frames.identity, Half.turn_one] at left right
  symm
  apply Half.ext
  · change p.ty.sig.turn g.frame = (g.q p).ty.sig
    rw [GI.ty_q]
    exact (c.frames.stab_iff.mp hs).2
  · funext b
    cases b
    · exact left.1
    · exact right.1
  · funext a
    change p.here.recv _ = _
    apply propext
    constructor
    · intro ha
      simpa using c.push fwd _ ha
    · rw [← c.frames.inverse]
      exact c.push bwd a
  · funext b
    cases b
    · exact left.2
    · exact right.2

private lemma turn {p : Q} {g : GI} (hp : p.valid) (hs : g.stab p.ty) :
    (g.q p).decode = p.decode.turn g.frame := by
  obtain ⟨_,_,_,_,_,active,near,far⟩ := c.action p g hs hp hs
  simp only [Q.decode, Pipe.turn]
  apply Pipe.ext
  · exact c.via hp ⟨hs,rfl⟩
  · simp only [near, c.frames.color]
  · simp only [active]
    split
    next on =>
      have hb := ((c.stock p).2.2.2 on).2.1
      have e := c.via (c.valid hb) (far on).1
      rw [(c.frames.composition _ _).2, (c.frames.composition _ _).2, c.frames.inverse] at e
      simp [e, Half.turn_mul]
    · rfl

private lemma back {p : Q} (on : p.on) :
    p.back.decode = p.decode.spin.turn p.g.frame⁻¹ := by
  obtain ⟨hp,hb,_,near,_,far,_⟩ := (c.stock p).2.2.2 on
  have e := c.via hp far
  rw [(c.frames.composition _ _).2, c.frames.inverse, c.frames.inverse] at e
  simp [Q.decode, Pipe.spin, Pipe.turn, on, hb, near,
    c.frames.color, c.frames.inverse, e, Half.turn_mul]

/-! ### Uniqueness -/

private def Holds (w : BitVec 64) (h : Half) : Prop :=
  ∀ a : Palette, w.getLsbD a.mask.toNat ↔ h.recv a

omit c in
private lemma token_eq {x y : BitVec 64} {h : Half} (hx : Holds x h) (hy : Holds y h) :
    x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  apply Bool.eq_iff_iff.mpr
  let a := paletteOf (BitVec.ofNat 6 i)
  have eq : a.mask.toNat = i := by
    rw [mask_paletteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
  rw [← eq, hx a, hy a]

private lemma half_key {p q : Q} {g h : GI} {x y : BitVec 64}
    (e : p.here.turn g.frame = q.here.turn h.frame)
    (hx : Holds x (p.here.turn g.frame)) (hy : Holds y (q.here.turn h.frame)) :
    halfKey p g x = halfKey q h y := by
  have sig : _ := c.frames.sig_eq.mpr (congrArg Half.sig e)
  have side (b) : face g p b = face h q b := c.face_iff.mpr (by rw [e]; exact ⟨rfl,rfl⟩)
  rw [e] at hx
  rw [halfKey, halfKey, sig, side, side, token_eq hx hy]

private lemma far_holds (p : Q) (on : p.on) : Holds p.spent (p.back.here.turn p.g.frame) :=
  fun a => by rw [c.spent, and_iff_right on]

private lemma key {p q : Q} (e : p.decode = q.decode) : pipeKey p = pipeKey q := by
  have src : halfKey p 0 p.recv = halfKey q 0 q.recv := by
    apply c.half_key
    · rw [c.frames.identity, Half.turn_one, Half.turn_one]
      exact congrArg Pipe.here e
    · rw [c.frames.identity, Half.turn_one]
      exact fun _ => Iff.rfl
    · rw [c.frames.identity, Half.turn_one]
      exact fun _ => Iff.rfl
  have near : p.near = q.near := paletteOf_injective (congrArg Pipe.near e)
  have active : p.on = q.on := Bool.eq_iff_iff.mpr (by rw [← Q.decode_on, ← Q.decode_on, e])
  rw [pipeKey, pipeKey, src, near, active]
  split
  next hq =>
    have hp := active.trans hq
    have far : p.back.here.turn p.g.frame = q.back.here.turn q.g.frame := by
      simpa [Q.decode, hp, hq] using congrArg Pipe.there e
    rw [c.half_key far (c.far_holds p hp) (c.far_holds q hq)]
  · rfl

private lemma inject {p q : Q} (hp : p.valid) (hq : q.valid)
    (e : p.decode = q.decode) : p = q := by
  have strict : StrictMono fun i : Fin listed.size => (pipeKey (listed.row i.val)).toNat := by
    apply (Fin.strictMono_iff_lt_succ (n := 2447)).mpr
    exact fun i => c.pipes.strict i.val i.isLt
  obtain ⟨ip,rp⟩ := (c.pipes.stock p).2 hp
  obtain ⟨iq,rq⟩ := (c.pipes.stock q).2 hq
  have i : (⟨rank p,ip⟩ : Fin listed.size) = ⟨rank q,iq⟩ :=
    strict.injective (by simp only [rp,rq,c.key e])
  have val : rank p = rank q := congrArg (@Fin.val listed.size) i
  rw [val,rq] at rp
  exact rp.symm

/-! ### Assembly -/

private theorem sound : Sound where
  frame_inj := c.frames.frame_inj
  frame_surj := c.frames.frame_surj
  frame_color := c.frames.color
  valid_comp g h := (c.frames.composition g h).1
  frame_comp g h := (c.frames.composition g h).2
  valid_inv := c.frames.valid_inv
  frame_inv := c.frames.inverse
  frame_zero := c.frames.identity
  stab_iff := c.frames.stab_iff
  sig_turn_inj := FrameChecks.sig_turn_inj
  decode_inj := c.inject
  valid_q hp hs := (c.action _ _ hs hp hs).1
  decode_q := c.turn
  valid_on := c.valid
  valid_g p := (c.stock p).1
  rev_g p := (c.stock p).2.1
  on_back h := ((c.stock _).2.2.2 h).2.1
  decode_back := c.back
  pal_eq h := ((c.stock _).2.2.2 h).2.2.1
  spent_iff _ := c.spent _
  valid_sp p := (c.stock p).2.2.1
  sp_q h hs := ((c.action _ _ hs (c.valid h) hs).2.2.2.2.2.2.2 h).2
  sp_back h := ((c.stock _).2.2.2 h).2.2.2.2.1
  on_pivot hs r := (c.pipes.spines _ r hs).1
  sp_pivot hs r := (c.pipes.spines _ r hs).2.1
  pivot_true hs := (c.pipes.spines _ true hs).2.2
  pivot_exists {p} h :=
    let w := orient.row p.toNat
    ⟨w.1,w.2, ((c.stock p).2.2.2 h).2.2.2.2.2.2⟩

end Checks

public theorem sound (f : FrameChecks) (p : PipeChecks) (s : SymCheck) : Sound :=
  Checks.sound ⟨f,p,s⟩

end OAI.Geometry.PlaneColoring.Book.SoundProof
