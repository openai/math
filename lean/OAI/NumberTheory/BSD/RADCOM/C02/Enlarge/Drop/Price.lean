module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Drop.Shadow
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Echo

/-!
# Comparison of split broadcasts with base form targets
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


open Filter

namespace Fixed
variable (k : Fixed r) {X : Mark.frame F τ}

lemma len_eq {x : Family r X} (hx : k.has x) (a b) : len (x a) = len (x b) := by
  have z := k.origin _ (k.tiny hx)
  have h := congrArg (· ^ 2) (k.dist_eq (k.shift 1 z) hx a b)
  have w := k.dist_eq z hx a b
  simp only [Pi.zero_apply] at w h
  rw [dist_sq_shift,dist_sq_shift,len_zero,len_zero,rate_one,rate_one] at h
  rw [w] at h
  linarith

lemma pair_eq {x : Family r X} (hx : k.has x) (p : ∀ a, ℝ → (r a).W X)
    (hp : ∀ t : ℝ, 0 ≤ t → k.has (fun a => p a t)) (a b) :
    rayPair (p a) (x a) = rayPair (p b) (x b) := by
  unfold rayPair limUnder
  apply congrArg
  apply Filter.map_congr
  filter_upwards [eventually_ge_atTop 0] with t ht
  have z := k.dist_eq (hp t ht) (k.origin _ (k.tiny hx)) a b
  change size (p a t) = size (p b t) at z
  rw [z, k.dist_eq (hp t ht) hx a b]

lemma grow {L : Layout τ} {x : Family r (B ⌢ₘ L)} (hx : k.has x) (h : Tiny A) :
    k.has (fun a => paste (A := A) 0 (x a)) := by
  simp only [paste_eq, raw_zero]
  exact k.act _ (k.ten (k.origin _ h) hx)

end Fixed

namespace Cut
variable (g : (B ▣ C) ⟶ᵍ A)
  {x : ∀ a, ℝ → base (r a).W B}
  {y : ∀ a, ℝ → (r a).W (core D C L)}

lemma bind_sound (hx : Sound x) (hy : Sound y) :
    Sound (fun a t => bind g (x a t) (y a t)) := by
  simp only [bind,paste_eq]
  exact Sound.act _ (Sound.act _ ((sound_raw hx).ten hy))

lemma bind_echo [∀ a, TrivialCenter (r a).W] (hx : Sound x) (hy : Sound y)
    (a) (z : (r a).W (core D C L)) :
    rayPair (fun t => bind g (x a t) (y a t)) (bind g 0 z) =
      rayPair (y a) z + len (x a 1) * len z := by
  simp only [bind,paste_eq,raw_zero,rayPair_act]
  rw [rayPair_ten (sound_raw hx) hy, rayPair_zero_right, zero_add, len_zero, mul_zero, add_zero]
  rfl

lemma bind_constant [∀ a, TrivialCenter (r a).W] (tiny : Tiny C)
    (hx : Sound x) (hy : Sound y) (fixed : ∀ t : ℝ, 0 ≤ t → k.has (fun a => y a t))
    {z : Family r (nursery F D L)} (hz : k.has z) (a b) :
    rayPair (fun t => bind g (x a t) (y a t)) (paste 0 (z a)) =
      rayPair (fun t => bind g (x b t) (y b t)) (paste 0 (z b)) := by
  have e (i) : bind g 0 (paste 0 (z i)) = paste 0 (z i) := by
    rw [bind_paste, ten_zero, act_zero]
  rw [← e, ← e b]

  have w := k.grow hz tiny
  rw [bind_echo _ hx hy, bind_echo _ hx hy, hx.len_eq a b, k.len_eq w a b,
    k.pair_eq w y fixed a b]

lemma bind_box (R : Meter S τ)
    (x : Broadcast S B) (n : Cue (C ▣ F.copy (seeds D L))) (m : Cue A) (t : ℝ)
    (z : R.W (nursery F D L)) :
    rayPair (fun s => bind g (x.run R.play s) (pad L (n.run (base R.W) s)))
      (paste (m.run (base R.W) t) z) =
    R.boxPair (x.ten (.cue n)) (F.assoc ..)⁻¹ᵍ (.act g⁻¹ᵍ m) t z := by
  let v := rowOnly (g ⊠ᵍ F.id (F.copy (seeds D L))) L
  have p (s) : v ▷ᵍ pad L ((F.assoc ..)⁻¹ᵍ ▷ᵍ (x.ten (.cue n)).run R.play s) =
      bind g (x.run R.play s) (pad L (n.run (base R.W) s)) := by
    rw [Broadcast.run,Broadcast.run,←pad_act _ (.refl _),pad_paste,←act_seq]
    rfl
  have q : v ▷ᵍ paste ((Cue.act g⁻¹ᵍ m).run (base R.W) t) z =
      paste (m.run (base R.W) t) z := by
    rw [Cue.run]
    unfold v rowOnly
    rw [paste_act,act_inv]
    exact congrArg (paste _) (act_id ..)
  unfold Meter.boxPair
  rw [← q, ← funext p, rayPair_act]

end Cut

variable [Nonempty σ] [∀ a, TrivialCenter (r a).W]
  {Δ : (σ → ℝ) →ₗ[ℝ] ℝ} {c : ℝ}

/-- Transfer via an isometric display and split form. -/
lemma Shadow.price (clear : Clear (fun a => (r a).room)) (hd : TestDiff Δ)
    (hc : k.Compares Δ c)
    {X : σ → Type*} [∀ a, Cat (X a)]
    {f : ∀ a, X a → (r a).W (core D A L)} (iso : ∀ a, Isometry (f a))
    {z : Family r (nursery F D L)} (hz : k.has z) (zero : ∀ a, f a 0 = paste 0 (z a))
    (p : (a : σ) → ℝ → X a) {b}
    (hp : Shadow k b (fun t a => f a (p a t)))
    (q : (a : σ) → X a) (m : Cue A) {t : ℝ} (ht : 0 < t)
    (hq : ∀ a, f a (q a) = paste (m.run (base (r a).W) t) (z a)) :
    Δ (fun a => rayPair (p a) (q a)) ≤ c * b := by
  generalize e : (fun t a => f a (p a t)) = w at hp
  cases hp with
  | @split B C tiny g x y lit =>
    obtain ⟨n,fixed,close⟩ := lit
    let v (a) (s) := pad L (n.run (base (r a).W) s)
    have sx := Broadcast.sound clear x
    have sv : Sound v := sound_pad _ (n.sound _)
    let w (a) (s) := Cut.bind g (x.run (r a).play s) (v a s)
    have sw : Sound w := Cut.bind_sound g sx sv

    have pull (a) :
        rayPair (p a) (q a) -
          (r a).boxPair (x.ten (.cue n)) (F.assoc ..)⁻¹ᵍ (.act g⁻¹ᵍ m) t (z a) =
          -rayPair (w a) (paste 0 (z a)) := by
      obtain ⟨b,hb⟩ := close a
      have h (s) (hs : 0 ≤ s) : dist (f a (p a s)) (w a s) ≤ b := by
        rw [congrFun (congrFun e s) a]
        unfold w
        rw [Cut.bind_dist]
        exact hb _ hs
      rw [rayPair_view (sw.ray a) (sw.zero a) (iso a) (p a) (q a) h,
        hq, zero, ← Cut.bind_box]
      exact sub_sub_cancel_left _ _
    refine (hd.same ?_).trans_le (hc x (.act g⁻¹ᵍ m) t ht n z hz)
    intro a b
    rw [pull,pull]
    exact congrArg Neg.neg (Cut.bind_constant g tiny sx sv fixed hz a b)

end OAI.NumberTheory.BSD.RADCOM.Enlarge
