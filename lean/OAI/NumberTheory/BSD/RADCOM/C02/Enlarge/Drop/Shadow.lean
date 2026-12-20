module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Drop.Split

/-!
# Split form of a broadcast
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge

open OAI.NumberTheory.HeckeWeil G AR C02 Mark Layout Exp Web Lat Loose
open scoped Classical

variable {F : Frame} [Copies F] {τ : Type} {D : τ → Slots}
  {A B C A' B' C' : F} {L M : Layout τ}
  {W : Web (Mark.frame F τ)}
  {σ : Type 1} {S : Signals F} {r : σ → Meter S τ} {k : Fixed r}


namespace Tiny
lemma unit (F : Frame) [Copies F] [Full F] : Tiny F.unit :=
  ⟨Slots.of Unit, ⟨singletonUnit F (Slots.of Unit)⟩⟩

lemma copy (F : Frame) [Copies F] (I : Slots) : Tiny (F.copy I) :=
  ⟨I, ⟨F.id _⟩⟩

lemma prod (h : Tiny A) (h' : Tiny B) : Tiny (A ▣ B) :=
  let ⟨I,⟨g⟩⟩ := h
  let ⟨J,⟨g'⟩⟩ := h'
  ⟨I.prod J, ⟨(F.fuse I J)⁻¹ᵍ ≫ᵍ g ⊠ᵍ g'⟩⟩

end Tiny

namespace Literal
variable {X Y : Mark.frame F τ}

lemma const (k : Fixed r) (ht : Tiny X.1) (x : Family r X) :
    Literal k (fun _ => x) := by
  refine ⟨.anchor _ 0, ?_, ?_⟩
  · simp only [Cue.run,mul_zero,anchor_zero,pad_zero]
    exact fun _ _ => k.origin _ ht
  · simp only [Cue.run,mul_zero,anchor_zero,pad_zero]
    exact fun _ => ⟨_, fun _ _ => le_rfl⟩


lemma act (g : X ⟶ᵍ Y) {z : ℝ → Family r X} (hz : Literal k z) :
    Literal k (fun t a => g ▷ᵍ z t a) := by
  obtain ⟨m,f,c⟩ := hz
  refine ⟨.act g.1 m, ?_, ?_⟩
  · simp only [Cue.run, ← pad_act _ g.2]
    exact fun t h => k.act g (f t h)
  · simp only [Cue.run, ← pad_act _ g.2]
    intro a
    obtain ⟨v,hv⟩ := c a
    refine ⟨v, fun t h => (dist_act _ g _ _).trans_le (hv t h)⟩

lemma ten {z : ℝ → Family r X} {z' : ℝ → Family r Y}
    (hz : Literal k z) (hz' : Literal k z') :
    Literal k (fun t a => z t a ⊗ᵍ z' t a) := by
  obtain ⟨m,f,c⟩ := hz
  obtain ⟨m',f',c'⟩ := hz'
  refine ⟨.ten m m',fun t h => ?_, fun a => ?_⟩
  · simp only [Cue.run, box_snd, pad_ten]
    exact k.ten (f t h) (f' t h)
  · obtain ⟨v,hv⟩ := c a
    obtain ⟨v',hv'⟩ := c' a
    refine ⟨v+v', fun t h => ?_⟩
    simp only [Cue.run, box_snd, pad_ten]
    exact (dist_ten_le ..).trans (add_le_add (hv t h) (hv' t h))


lemma stack (I : Slots) {z : I → ℝ → Family r X} (hz : ∀ i, Literal k (z i)) :
    Literal k (fun t a => lstk I (fun i => z i t a)) := by
  choose m f c using hz
  refine ⟨.stack I m,fun t h => ?_, fun a => ?_⟩
  · simp only [Cue.run,pad_stack]
    exact k.stack I (fun i => f i t h)
  · choose v hv using fun i => c i a
    obtain ⟨b,hb⟩ := (Set.finite_range v).bddAbove
    refine ⟨b, fun t h => ?_⟩
    rw [Cue.run,pad_stack]
    exact dist_lstk_le _ _ _ (fun i => (hv i t h).trans (hb (Set.mem_range_self i)))

private lemma accelCue (r : σ → Meter S τ) (m : Cue A) (s : ℝ) :
    ∃ n : Cue A, ∀ a t, n.run (base (r a).W) t = m.run (base (r a).W) (t*s) := by
  induction m with
  | anchor A u => exact ⟨.anchor _ (s*u), by simp [Cue.run,mul_assoc]⟩
  | act g m ih =>
    obtain ⟨n,e⟩ := ih
    exact ⟨.act g n, by simp [Cue.run,e]⟩
  | ten m m' ih ih' =>
    obtain ⟨n,e⟩ := ih
    obtain ⟨n',e'⟩ := ih'
    exact ⟨.ten n n', by simp [Cue.run,e,e']⟩
  | mix I g m ih =>
    obtain ⟨n,e⟩ := ih
    exact ⟨.mix I g n, by simp [Cue.run,e]⟩
  | stack I m ih =>
    choose n e using ih
    exact ⟨.stack I n, by simp [Cue.run,e]⟩


lemma accel {s : ℝ} (hs : 0 < s) {z : ℝ → Family r X} (hz : Literal k z) :
    Literal k (fun t => z (t*s)) := by
  obtain ⟨m,f,c⟩ := hz
  obtain ⟨n,e⟩ := accelCue r m s
  refine ⟨n,fun t h => ?_, fun a => ?_⟩
  · simp only [e]
    exact f _ (mul_nonneg h hs.le)
  · obtain ⟨v,hv⟩ := c a
    exact ⟨v, fun t h => by rw [e]; exact hv _ (mul_nonneg h hs.le)⟩

end Literal

/-- An exact split into a base broadcast and a residual on tiny rows,
the latter asymptotic to a padded cue of fixed tensors. -/
inductive Shadow (k : Fixed r) :
    ℝ → (ℝ → Family r (core D A L)) → Prop
  | split {B C : F} (tiny : Tiny C) (g : (B ▣ C) ⟶ᵍ A)
      (x : Broadcast S B) {y : ℝ → Family r (core D C L)} (lit : Literal k y) :
    Shadow k x.cost (fun t a => Cut.bind g (x.run (r a).play t) (y t a))

namespace Shadow
variable {b b' : ℝ} {z : ℝ → Family r (core D A L)}

lemma literal (tiny : Tiny A) (hz : Literal k z) : Shadow k 0 z := by
  have h := split tiny (unitLeft A) (.cue (.anchor _ 0)) hz
  simpa only [Broadcast.cost,Broadcast.run,Cue.run,mul_zero,anchor_zero,Cut.bind_unit] using h


lemma hat [Full F] (k : Fixed r) (g : Grove r D) (L) (x : Broadcast S A) :
    Shadow k x.cost (fun t a => g.hat a L (x.run (r a).play t)) := by
  have t := Tiny.unit F
  have h := split t (F.unitor A) x (Literal.const k
    (t.prod (.copy ..)) (fun a => g.hat a L 0))
  simpa only [Grove.hat, Cut.bind_paste, act_unitor] using h

lemma gate (v : A ⟶ᵍ A') (h : Hom L M) (hz : Shadow k b z) :
    Shadow k b (fun t a => coreGate D v h ▷ᵍ z t a) := by
  cases hz with
  | split tiny g x lit =>
    simp only [Cut.gate_bind]
    exact split tiny _ x (lit.act _)

lemma zip {z' : ℝ → Family r (core D A' M)}
    (hz : Shadow k b z) (hz' : Shadow k b' z') :
    Shadow k (b+b') (fun t a => coreZip D A A' L M ▷ᵍ (z t a ⊗ᵍ z' t a)) := by
  cases hz with
  | split tiny g x lit =>
    cases hz' with
    | split tiny' g' x' lit' =>
      simp only [Cut.zip_bind]
      exact split (tiny.prod tiny') _ (.ten x x') ((lit.ten lit').act _)

lemma ruffle (I : Slots) (h : I → Hom L M) (hz : Shadow k b z) :
    Shadow k b (fun t a => ruffle I h (z t a)) := by
  cases hz with
  | split tiny g x lit =>
    simp only [Cut.ruffle_bind]
    exact split ((Tiny.copy ..).prod tiny) _ x
      ((Literal.stack I (fun i => lit.act _)).act _)

end Shadow
end OAI.NumberTheory.BSD.RADCOM.Enlarge
