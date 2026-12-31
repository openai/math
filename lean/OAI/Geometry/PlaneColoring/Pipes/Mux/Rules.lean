module
public import OAI.Geometry.PlaneColoring.Pipes.Mux
public import OAI.Geometry.PlaneColoring.Pipes.Wire.Rules

/-! Mux semantics: permutations and layer bits. -/

open OAI.Tactic

noncomputable section
namespace OAI.Geometry.PlaneColoring.Pipes.Mux
open Fan hiding Frame
open FiniteModel

public structure Maps (g : Frame) (a b : C) : Prop where
  src : a < 6
  dst : b < 6
  eq : g.perm (color a) = color b

lemma image (g : Frame) {a : C} (h : a < 6) :
    Maps g a (codeC (g.perm (color a))) :=
  ⟨h, codeC_lt _, (color_codeC _).symm⟩

public lemma maps_pc [Book.Sound] (g : Book.GI) {a : C} (h : a < 6) :
    Maps g.frame a (Layer.pc g a) := by
  rw [Layer.pc_eq g a h]
  exact image g.frame h

variable {g g' : Frame} {a b c a' b' : C}

public lemma Maps.comp (h : Maps g b c) (h' : Maps g' a b) :
    Maps (g * g') a c :=
  ⟨h'.src, h.dst, (congrArg g.perm h'.eq).trans h.eq⟩

lemma Maps.unique (h : Maps g a b) (h' : Maps g a b') : b = b' := by
  rw [← codeC_color h.dst, ← h.eq, h'.eq, codeC_color h'.dst]

lemma Maps.injective (h : Maps g a b) (h' : Maps g a' b) : a = a' := by
  rw [← codeC_color h.src,
    g.perm.injective (h.eq.trans h'.eq.symm), codeC_color h'.src]

section
open Layer

lemma mono_turn (p : Pipe) (k) (hg : g.rev = false) :
    monoPal (p.turn g) k = g.pal (monoPal p k) := by
  simp only [monoPal, Pipe.turn, Half.turn, Sig.turn, Frame.side, hg, Bool.xor_false]
  unfold monoVal
  split_ifs <;> rfl

public lemma mono_mux (p : Pipe) {k} (hk : k < (5 : C)) (hg : g.rev = false) (h : Maps g a a') :
    (see (p.turn g⁻¹)).bit (mono k a) ↔ (see p).bit (mono k a') := by
  rw [see_mono _ _ hk, see_mono _ _ hk,
    and_iff_right h.src, and_iff_right h.dst, mono_turn (g := g⁻¹) p k hg, Frame.mem_pal, ← h.eq]
  rfl

public lemma binary_mux (p : Pipe) (w) (hg : g.rev = false) (ha : Maps g a a') (hb : Maps g b b') :
    (see (p.turn g⁻¹)).bit (binary w a b) ↔ (see p).bit (binary w a' b') := by
  unfold binary
  split
  · rw [see_recv, see_recv, palette_pair ha.src hb.src, palette_pair ha.dst hb.dst]
    simp only [Pipe.turn, Half.turn, inv_inv, Frame.pal_insert, Frame.pal_singleton, ha.eq, hb.eq]
  · rw [see_next, see_next, succFlag, succFlag,
      and_iff_right ⟨ha.src, hb.src⟩, and_iff_right ⟨ha.dst, hb.dst⟩]
    simp only [Pipe.turn, Half.turn, Sig.turn, Frame.rev_inv, hg, Bool.false_eq_true,
      ↓reduceIte, ← ha.eq, ← hb.eq]
    rfl
end

public lemma sign_imp {u} {P Q : Prop} (h : P ↔ Q) : sign u P → sign u Q := by rw [h]; exact id

variable {s : Stage} (x : Wire.WireSig s) (F : Bool → Bool → Frame)
  (read : Bool → Bool → Bool → Pipe)

@[expose] public def sig : MuxSig s where
  toWireSig := x
  color _ r t := Maps (F r t)
  raw _ r t f p := (Layer.see (read r t f)).bit p
  loc _ r t f p := (Layer.see ((read r t f).turn (F r t)⁻¹)).bit p

public theorem rules (hx : Wire.Rules x) (hF : ∀ r t, (F r t).rev = false) :
    Rules (sig x F read) where
  wire := hx
  unique _ _ _ _ _ ne := fun _ h h' => ne (Maps.unique h h')
  injective _ _ _ _ _ ne := fun _ h h' => ne (Maps.injective h h')
  total r t _ h := fun _ => ⟨_, codeC_lt _, image (F r t) h⟩
  on_mux _ _ _ := by intro; simp only [sig, Layer.see_on, Pipe.turn_on]
  hot_mux _ _ _ _ := by
    intro
    simp [sig, Layer.see_hot, Pipe.turn, Half.turn, Frame.side, hF]
  mono_mux r t f _ _ _ _ hk := fun _ ha =>
    sign_imp (mono_mux (read r t f) hk (hF r t) ha)
  binary_mux r t f w _ _ _ _ _ := fun _ ha hb =>
    sign_imp (binary_mux (read r t f) w (hF r t) ha hb)

end OAI.Geometry.PlaneColoring.Pipes.Mux
