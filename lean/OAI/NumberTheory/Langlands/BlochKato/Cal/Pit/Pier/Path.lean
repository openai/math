module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier.Wave

/-!
# Paths and accounting for the snapped points

Every live price uses legs/flags in the masked pool.
Record readings against the booking protocol.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
open _root_.Filter Pump

structure ArcPath (μ : Mission) where
  run (k) : Arc μ k
  bias : ℤ
  visible : ∀ᶠ k in home.f, ∀ z ∈ (run k).zone, Visible μ bias z

variable {μ : Mission}
    (K : Keyboard μ)
    {b a : Bands K.toKit.drum}
    (w : Belts b a)

abbrev Tile.path (v : Tile) (μ : Mission) : ArcPath μ :=
  ⟨v.arc μ,0,v.visible μ⟩

abbrev Wave.path (v : Wave) (μ : Mission) (i : Bool) (g : Grain) : ArcPath μ :=
  ⟨v.ridge μ i g,v.turn i,v.visible_ridge μ i g⟩

namespace ArcPath

abbrev hoop (f : ArcPath μ) : Hoop K where
  band k := (f.run k).band
  snap := ⟨fun _ => spot μ f.bias, spot_quiet μ f.bias⟩

abbrev find (f : ArcPath μ) : Locator (f.hoop K).band :=
  fun k => (f.run k).find

def voice (f : ArcPath μ) : Plume μ :=
  fun k i => read μ f.bias ((f.run k).ray i)

variable (f : ArcPath μ)

def Lit :=
  ∀ᶠ k in home.f, (f.run k).Caught (w k).toMatches

lemma seen_as (c : f.Lit K w) (q : Plume μ)
    (e : ∀ᶠ k in home.f, ∀ i, (w k).Live i → f.voice k i = q k i) :
    (f.hoop K).Seen w (f.find K) q := by
  intro i h
  unfold Rubs
  filter_upwards [h,c,e,f.visible] with k l a d v
  rw [← d _ l]
  exact spot_rub (v _ (a l).in_zone)

lemma seen (c : f.Lit K w) :
    (f.hoop K).Seen w (f.find K) f.voice :=
  f.seen_as K w c _ (.of_forall fun _ _ _ => rfl)

end ArcPath

lemma criteria (t : Mark) :
    0 < late t.t ∧ late t.t ≤ 0.405 :=
  ⟨(lt_trans (by norm_num) t.price.lease.1), t.price.lease.2.le⟩

namespace Wave

variable (v : Wave)

lemma flares_at (μ : Mission) (i g) (t : Mark) :
    ∀ᶠ k in home.f, (v.ridge μ i g k).Flares i (scaleOf t.t k) :=
  v.flares μ i g (criteria t).1 (criteria t).2

abbrev hoop (i g) := (v.path μ i g).hoop K

lemma warm (g) : Warm (v.hoop K false g).band :=
  fun t => (v.flares_at μ false g t).mono fun _ e => e.hot

lemma receives (g) : Receives (v.hoop K true g) :=
  fun t => (v.flares_at μ true g t).mono fun _ e => e.hot

/-- Hoop of vertical flags. -/
abbrev vertical (g : Grain) : Hoop K where
  band k := (v.pole μ true g k).band
  snap := ⟨fun _ c => spot μ v.pk.bias c.2, fun _ => spot_quiet μ _ _⟩

lemma vertical_receives (g) : Receives (v.vertical K g) :=
  fun t => v.pole_hot μ true g (criteria t).2

abbrev find (g) : Locator (v.vertical K g).band :=
  fun k => (v.pole μ true g k).find

/-- Vertical flag plume, even for trips without vertical axis band. -/
def chime (μ : Mission) : Plume μ :=
  fun _ i => read μ v.pk.bias (lift i)

def Shared := ∀ k, (w k).primes = (v.pool μ k).s

variable {K w v}

lemma Shared.mem (s : v.Shared K w) {k} {i} (l : (w k).Live i) :
    i.p ∈ (v.pool μ k).s := s k ▸ l.1

lemma Shared.visible (s : v.Shared K w) :
    ∀ᶠ k in home.f, ∀ i, (w k).Live i → Visible μ v.pk.bias (lift i) :=
  (v.visible_pool μ).mono fun _ h _ l => h _ (s.mem l) _

lemma Shared.flag (s : v.Shared K w) {k} {i} (l : (w k).Live i) :
    Flag v.pk.bias i.p (v.chime μ k i) :=
  ⟨(v.pool μ k).split _ (s.mem l),_,rfl⟩

lemma Shared.notes (s : v.Shared K w) :
    ∀ i, Active w i → Notes (fun k => v.chime μ k (i k)) :=
  fun _ e => ⟨Chaste.small (by norm_num : (0.5 : ℝ) < 0.813)
    ((s.visible.and e).mono fun _ ⟨a,l⟩ => (a _ l).quiet),
    _,e.mono fun _ l => ⟨_,s.flag l⟩⟩

lemma Shared.seen (s : v.Shared K w) (g) :
    (v.vertical K g).Seen w (v.find K g) (v.chime μ) :=
  fun _ e => (s.visible.and e).mono fun _ ⟨a,l⟩ => spot_rub (a _ l)

end Wave

lemma mask_zpow {k} {x : Step μ k} (h : Masked μ x) (n : ℤ) :
    Masked μ (x^n) := by
  cases n with
  | ofNat m => simpa using h.pow m
  | negSucc m => simpa [zpow_negSucc] using (h.pow (m+1)).inv

lemma read_zpow {k} {x : Step μ k} (h : Masked μ x) (a : ℤ) (n : ℤ) :
    read μ (a*n) (x^n) = read μ a x ^ n := by
  cases n with
  | ofNat m => simpa using read_pow h a m
  | negSucc m =>
    rw [zpow_negSucc,zpow_negSucc,
      show a * (Int.negSucc m) = -(a * (↑(m+1 : ℕ) : ℤ)) from mul_neg a (↑(m+1 : ℕ)),
      read_inv (h.pow _), read_pow h]

variable (f g : ArcPath μ) (v : Wave) (n : ℤ)

structure Passage : Prop where
  lit : f.Lit K w
  shared : v.Shared K w
  revisit : ∀ᶠ k in home.f, Revisit (w k).toMatches (f.run k) (g.run k) n
  bias : g.bias = v.pk.bias * n + f.bias

namespace Passage

variable {K w f g v n}

lemma seen (p : Passage K w f g v n) {q}
    (e : ∀ k i, v.chime μ k i ^ n * f.voice k i = q k i) :
    (g.hoop K).Seen w (g.find K) q := by
  refine g.seen_as K w (p.revisit.mono fun _ t => t.1) _ ?_
  filter_upwards [p.lit,p.revisit,p.shared.visible] with k c d h
  intro i l
  rw [ArcPath.voice,p.bias,d.2 i l,advance,
    read_mul (c l).in_zone.2 (mask_zpow (h i l).mask _),
    read_zpow (h i l).mask]
  exact e k i

lemma shift (p : Passage K w f g v 1) :
    (g.hoop K).Seen w (g.find K) (Shifted (v.chime μ) f.voice) :=
  p.seen fun _ _ => by rw [zpow_one]

lemma follows {j : ℕ} (p : Passage K w f g v j) :
    (g.hoop K).Seen w (g.find K) (Follows j (v.chime μ) f.voice) :=
  p.seen fun _ _ => by rw [zpow_natCast]

lemma returns {j : ℕ} (p : Passage K w f g v (-j)) :
    (g.hoop K).Seen w (g.find K) (Returns j (v.chime μ) f.voice) :=
  p.seen fun _ _ => by rw [zpow_neg,zpow_natCast,← inv_pow]

end Passage


end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
