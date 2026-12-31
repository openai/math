module

public import OAI.Tactic.BitVec
public import OAI.Geometry.PlaneColoring.Book.Decode
public import OAI.Geometry.PlaneColoring.Book.SoundProof.FrameChecks

/-! Group and signature correctness from frame checks. -/

noncomputable section

namespace OAI.Geometry.PlaneColoring.Book.SoundProof.FrameChecks
open Pipes

/-! ### Colors -/

private def index (c : Color) : C := BitVec.ofNat 3 c.val

private lemma index_toNat (c : Color) : (index c).toNat = c.val := by
  revert c; decide

private lemma index_inj : Function.Injective index := by
  intro _ _ h
  exact Fin.ext (by simpa only [index_toNat] using congrArg BitVec.toNat h)

private lemma six_iff {P : C → Prop} : six P ↔ ∀ c, P (index c) := by
  simp only [Fin.forall_fin_succ]
  change six P ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ _
  simp [six]

private lemma pack_eq {w} {f g : C → BitVec w} :
    pack f = pack g ↔ ∀ c, f (index c) = g (index c) := by
  simpa only [six, pack, BitVec.append_inj, and_assoc] using
    (six_iff (P := fun i => f i = g i))

variable (checks : FrameChecks)
include checks

private theorem perm (g : GI) :
    (∀ m, paletteOf (g.color m) = g.frame.pal (paletteOf m)) ∧
    (∀ c, image g (index c) = index (g.frame.perm c)) := by
  have base := six_iff.mp (checks.base g).1
  let f : Color → Color := fun c => ⟨(image g (index c)).toNat, (base c).1⟩
  have read (c) : image g (index c) = index (f c) :=
    BitVec.eq_of_toNat_eq (by rw [index_toNat])
  have inj : Function.Injective f := by
    intro a b h
    apply index_inj
    rw [← (base a).2, ← (base b).2, read, read, h]
  let e : Frame := ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), g.rev⟩
  have trial (m) : paletteOf (g.color m) = e.pal (paletteOf m) := by
    ext d
    obtain ⟨c,rfl⟩ := e.perm.surjective d
    rw [e.perm_mem_pal, mem_paletteOf, mem_paletteOf]
    have hc := six_iff.mp (checks.colors g m) c
    rw [read, index_toNat, index_toNat] at hc
    exact iff_of_eq (congrArg (· = true) hc)
  have spec : ∀ m, paletteOf (g.color m) = g.frame.pal (paletteOf m) := by
    have hex : ∃ e' : Equiv.Perm Color, ∀ m,
        paletteOf (g.color m) = (paletteOf m).image e' := ⟨e.perm, trial⟩
    exact Classical.epsilon_spec hex
  refine ⟨spec, fun c => ?_⟩
  have := (spec (maskOne (index c))).symm.trans (trial _)
  rw [index, paletteOf_maskOne, Frame.pal_singleton, Frame.pal_singleton, Finset.singleton_inj] at this
  rw [this]
  exact read c

public theorem color (g : GI) (m : Mask) :
    paletteOf (g.color m) = g.frame.pal (paletteOf m) := (checks.perm g).1 m

private lemma read (g : GI) (c : Color) :
    image g (index c) = index (g.frame.perm c) := (checks.perm g).2 c

/-! ### Group law -/

public theorem identity : (0 : GI).frame = 1 := by
  obtain ⟨hr,hperm⟩ := (checks.base 0).2.2.2.1 rfl
  refine Frame.ext (Equiv.Perm.ext fun c => index_inj ?_) hr
  rw [← checks.read]
  exact six_iff.mp hperm c

public theorem valid_inv (g : GI) : g.inv.valid := (checks.base g).2.1

public theorem inverse (g : GI) : g.inv.frame = g.frame⁻¹ := by
  refine Frame.ext (Equiv.Perm.ext fun d => ?_) (checks.base g).2.2.1
  obtain ⟨c,rfl⟩ := g.frame.perm.surjective d
  have h := (six_iff.mp (checks.base g).1 c).2
  rw [checks.read g, checks.read] at h
  simpa using index_inj h

private lemma product {x g h : GI} (p : Product x g h) : x.frame = g.frame * h.frame := by
  refine Frame.ext (Equiv.Perm.ext fun c => ?_) p.1
  have hc := six_iff.mp p.2 c
  rw [checks.read, checks.read h, checks.read] at hc
  exact index_inj hc

public theorem composition (g h : GI) :
    (g.comp h).valid ∧ (g.comp h).frame = g.frame * h.frame := by
  obtain ⟨hi,lo,factor⟩ := (checks.base g).2.2.2.2.2
  let k := GI.factor g.rank
  obtain ⟨rank,orient,first⟩ := checks.low h k.2 lo
  obtain ⟨valid,second⟩ := checks.high (stepLo k.2 h) k.1 g.orient hi
  have formula : g.comp h = stepHi k.1 g.orient (stepLo k.2 h) := by
    rw [stepHi, rank, orient]; rfl
  rw [formula]
  exact ⟨valid, by
    rw [checks.product second, checks.product first, checks.product factor, mul_assoc]⟩

/-! ### Bijection -/

private def indexFrame (i : Fin 1440) : GI := BitVec.ofNat 11 i.val

omit checks in
private lemma frame_val (i : Fin 1440) : (indexFrame i).toNat = i.val := by
  rw [indexFrame, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  omega

private lemma strict : StrictMono fun i => (frameKey (indexFrame i)).toNat := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  change frameKey _ < frameKey (BitVec.ofNat 11 (i.val+1))
  rw [BitVec.ofNat_add]
  exact (checks.base _).2.2.2.2.1 (by rw [frame_val]; exact i.succ.isLt)

private lemma key_congr {g h : GI} (e : g.frame = h.frame) : (frameKey g).toNat = (frameKey h).toNat := by
  apply congrArg
  rw [frameKey, frameKey, BitVec.append_inj, pack_eq, BitVec.ofBool_eq_iff_eq]
  exact ⟨fun c => by rw [checks.read, checks.read, e], congrArg Frame.rev e⟩

public theorem frame_inj {g h : GI} (hg : g.valid) (hh : h.valid)
    (e : g.frame = h.frame) : g = h := by
  have I : (⟨g.toNat, BitVec.ult_iff_toNat_lt.mp hg⟩ : Fin 1440)
      = ⟨h.toNat, BitVec.ult_iff_toNat_lt.mp hh⟩ := by
    apply checks.strict.injective
    simpa [indexFrame] using checks.key_congr e
  exact BitVec.eq_of_toNat_eq (congrArg (@Fin.val 1440) I)

public theorem frame_surj (f : Frame) : ∃ g : GI, g.valid ∧ g.frame = f := by
  let map : Fin 1440 → Equiv.Perm Color × Bool := fun i =>
    ((indexFrame i).frame.perm, (indexFrame i).frame.rev)
  have bij : Function.Bijective map := by
    refine (Fintype.bijective_iff_injective_and_card map).mpr ⟨?_, ?_⟩
    · intro i j h
      exact checks.strict.injective (checks.key_congr
        (Frame.ext (congrArg Prod.fst h) (congrArg Prod.snd h)))
    · rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, Fintype.card_perm]
      simp only [Color, Fintype.card_fin]
      rfl
  obtain ⟨i,h⟩ := bij.surjective (f.perm, f.rev)
  refine ⟨indexFrame i, ?_, Frame.ext (congrArg Prod.fst h) (congrArg Prod.snd h)⟩
  rw [GI.valid, BitVec.ult_iff_toNat_lt, frame_val]
  exact i.isLt

/-! ### Signatures -/

private lemma next_iff (g : GI) (t : Ty) (i j : Color) :
    next g t (index i) (index j) ↔ (t.sig.turn g.frame).next i j := by
  simp only [next, Sig.turn, checks.read, checks.inverse, GI.rev_frame]
  by_cases hr : g.rev <;> simp only [hr, ↓reduceIte] <;> rfl

public theorem sig_eq {g h : GI} {t u : Ty} :
    sigKey g t = sigKey h u ↔ t.sig.turn g.frame = u.sig.turn h.frame := by
  have bits (m n) :
      g.color m = h.color n ↔ g.frame.pal (paletteOf m) = h.frame.pal (paletteOf n) := by
    rw [← checks.color, ← checks.color, paletteOf_injective.eq_iff]
  have mat (i j : Color) :
      next g t (index i) (index j) = next h u (index i) (index j) ↔
      (t.sig.turn g.frame).next i j = (u.sig.turn h.frame).next i j := by
    rw [eq_iff_iff, ← checks.next_iff, ← checks.next_iff]
    have aux : ∀ a b : Bool, a = b ↔ (a ↔ b) := by decide
    exact aux _ _
  rw [sigKey, sigKey, BitVec.append_inj, BitVec.append_inj, pack_eq]
  simp only [bits, pack_eq, BitVec.ofBool_eq_iff_eq, mat, Sig.ext_iff, funext_iff]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,c,b⟩, fun ⟨a,c,b⟩ => ⟨⟨a,b⟩,c⟩⟩

public theorem stab_iff {g : GI} {t : Ty} :
    g.stab t ↔ g.valid ∧ t.sig.turn g.frame = t.sig := by
  rw [checks.stab, checks.sig_eq, checks.identity, Sig.turn_one]

omit checks in
public theorem sig_turn_inj {f : Frame} {t u : Ty} (e : t.sig.turn f = u.sig) : t = u := by
  have disting : ∀ t u : Ty, t.sig.pal.card = u.sig.pal.card →
      t.sig.mark.card = u.sig.mark.card → t = u := by
    decide +kernel
  apply disting <;> rw [← e] <;> simp only [Sig.turn, Frame.pal_card]

end OAI.Geometry.PlaneColoring.Book.SoundProof.FrameChecks
