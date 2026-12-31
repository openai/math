module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Wink
import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Optics
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp.PinWarp

/-!
# Sync of authentic movements

The cost here can have either sign. We check the tower square by
passing to unary ghosts and using naturality for ordinary tinted
movements.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


namespace ENV

open Studio Local Fabric DC
open scoped LiftChain

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {X : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {S : Shader p I} {T : Staff X I} {O : Coat S T}
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {D : Finset (Place ℚ)}
  {x y : ℕ} {E : Seam K}
  {ax cx ay cy l h b : ℝ}
  {m n : ℕ} {r d : Paint K}

local notation "sp" m:max => Warp.Spokes.sp (Warp.powSpokes X I) m
local notation "Y" => Staff.patch T y ay cy
local notation "Z" => Staff.patch T x ax cx
local notation "C" => ({seam x y E} : Set (Paint K))
local notation "Price'" => Coat.Price O D x y E ax cx ay cy l h b
local notation "move'" m:max r:max => Fabric.Op (Warp.F Y m) (Warp.F Z m) C r

local notation "bd" m:max => Matrix I I (Fabric.Op (Warp.F X m) (Warp.F X m) C d)
open Ghost Armor

private def Down (W : Warp R (Paint K)) (i : m ≤ n) (L) := (W.downOp i L).whisper hush

private theorem sq (o : Orchestra X ρ D) (ne : x ≠ y) (k : E.Sash l h b)
    {V : bd m} (v : Score ρ V) {W : bd n} (w : Score ρ W) (i : m ≤ n) :
    (Down (X.pow I) i C).comp (((sp n).block (sp n) W).whisper hush) =
    (((sp m).block (sp m) V).whisper hush).comp (Down (X.pow I) i C) := by
  unfold Down
  rw [← whisper_putL,← whisper_putR]
  congr 1
  apply (X.powSpokes I).down_of_entry (X.powSpokes I)
  intro a b'
  rw [Spokes.entry_block,Spokes.entry_block]
  exact w.tint.natural v.tint (o.spark m) o.sound ne k _ a b' (add_zero d).le (zero_add d).le

private def Plays (X : Warp R (Paint K)) (ρ : AbsGal ℚ →* Matrix I I ℤ_[p])
    (m x y : ℕ) (E : Seam K) (d : Paint K) : Prop :=
  ∃ V : Matrix I I ((X.F m).Op (X.F m) {seam x y E} d), Score ρ V

private theorem duet (o : Orchestra X ρ D) (m n) (ne : x ≠ y) (k : Neat E) :
    ∃ d, Plays X ρ m x y E d ∧ Plays X ρ n x y E d := by
  obtain ⟨r,V,v⟩ := o.music m ne k
  obtain ⟨s,W,w⟩ := o.music n ne k
  have nn := add_nonneg v.nn w.nn
  have snd : r.2+s.2 = 0 := by rw [v.snd,w.snd,zero_add]
  exact ⟨r+s,⟨_,nn,snd,v.tint.pay (le_add_of_nonneg_right w.nn)⟩,
    _,nn,snd,w.tint.pay (le_add_of_nonneg_left v.nn)⟩

namespace Coat

private theorem wink_down {A B} (k : (O.probe x A B).OK) (i : m ≤ n) (L) :
    (Down (X.pow I) i L).comp (O.wink x A B n L) =
    (O.wink x A B m L).comp (Down (T.patch x A B) i L) := by
  have e := (k.peek.square i).cut (Set.empty_subset L)
  rw [Op.cut_putL,Op.cut_putR,Op.cut, Warp.restrict_downOp, Op.cut, Op.cut, Op.cut,
    Warp.restrict_downOp] at e
  rw [Down,Down,wink,wink, ← whisper_putL,← whisper_putR]
  exact e.hush rfl


private theorem wink_sp
    {f : move' m r} (a : O.Authentic ρ f) (er : r.2 = 0) {V : bd m} (v : Score ρ V) :
    (O.wink x ax cx m C).comp (f.whisper hush) =
      (((sp m).block (sp m) V).whisper hush).comp (O.wink y ay cy m C) :=
  a.wink_move er v

theorem Authentic.sync (o : Orchestra X ρ D) (e : Price' r)
    (px : (O.probe x ax cx).OK) (py : (O.probe y ay cy).OK)
    {f : move' m r} (a : O.Authentic ρ f) {g : move' n r} (b' : O.Authentic ρ g) (i : m ≤ n) :
    ((Z).downOp i C).putL g = f.putR ((Y).downOp i C) := by
  obtain ⟨d,⟨V,v⟩,W,w⟩ := duet o m n e.ne e.neat
  have si := (px.good m).silent_singleton (seam_nonneg e.neat.nonneg)
    ((sp m).silent (o.edge m e.ne e.neat))
  apply si.eq
  rw [whisper_putL,whisper_putR]
  apply Ghost.cancel (O.wink x ax cx m C) (vp (px.good m) (O.due_snd x ax cx m) C)
  change (O.wink ..).comp ((Down _ i C).comp (g.whisper hush)) =
    (O.wink ..).comp ((f.whisper hush).comp (Down _ i C))
  rw [← assoc,← wink_down px,assoc,wink_sp b' e.oars.snd w,
    ← assoc,sq o e.ne e.sash v w i,assoc,wink_down py,
    ← assoc,← wink_sp a e.oars.snd v,assoc]

theorem toCoOp (o : Orchestra X ρ D) (e : Price' r)
    (px : (O.probe x ax cx).OK) (py : (O.probe y ay cy).OK)
    (a : ∀ m, ∃ f : move' m r, O.Authentic ρ f) :
    ∃ f : (Y).CoOp Z C r, ∀ m, O.Authentic ρ (f.op m) := by
  choose f b using a
  exact ⟨⟨f,fun i => Authentic.sync o e px py (b _) (b _) i⟩, b⟩

end Coat
end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
