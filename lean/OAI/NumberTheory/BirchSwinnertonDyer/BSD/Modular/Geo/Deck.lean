module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Acts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.ModQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Rows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.E.Points
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Neighbors

/-!
# Actions at levels G, I, F
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

open E

variable {q : Nat.Primes}

/-- One local factor in a compact tag. -/
def hereHat (q : Nat.Primes) : GL2 ℤ_[q] →* Khat := MonoidHom.mulSingle (fun p : Nat.Primes => GL2 ℤ_[p]) q

@[simp] lemma hereHat_self (g : GL2 ℤ_[q]) : hereHat q g q = g := by simp [hereHat]

@[simp] lemma hereHat_ne {r : Nat.Primes} (g : GL2 ℤ_[q]) (h : r ≠ q) :
    hereHat q g r = 1 := by simp [hereHat,h]

lemma include_hereHat (g : GL2 ℤ_[q]) : includeG (hereHat q g) = hereK q g :=
  G.ext fun r => by rcases eq_or_ne r q with rfl|h <;> simp [*]

@[simp] lemma hereHat_mem (U : Level) (g : GL2 ℤ_[q]) :
    hereHat q g ∈ U.compact ↔ g ∈ (U q).sub := by
  change includeG _ ∈ U.sub ↔ _
  rw [include_hereHat, Level.hereK_mem]

namespace Stage

variable (s : Stage q) {m : ℕ}

lemma normal_hereK (g : GL2 ℤ_[q]) : hereK q g ∈ Subgroup.normalizer s.F.sub := by
  rw [← include_hereHat]
  exact s.normalF _

lemma normal_hereF (g : GL2 (ZMod q)) : hereF q g ∈ Subgroup.normalizer s.F.sub :=
  s.normal_hereK _

private lemma deckK_eq {g : GL2 ℤ_[q]} {h : GL2 (ZMod q)} (e : reduceK q g = h) :
    deck (hereK q g) (s.normal_hereK _) = deck (hereF q h) (s.normal_hereF _) := by
  apply deck_same
  unfold hereF
  rw [← map_inv, ← map_mul, Level.hereK_mem, s.F_self, LocalLevel.mem_ball_one]
  simp [e]

/-- Deck action from q-level. -/
def deckF : GL2 (ZMod q) →* (E s.F ≃ₐ[ℂ] E s.F) where
  toFun g := deck (hereF q g) (s.normal_hereF _)
  map_one' := by
    rw [← s.deckK_eq (map_one _)]
    simp [deck_one]
  map_mul' g h := by
    rw [← s.deckK_eq (g := liftK q g * liftK q h) (by simp), ← deck_mul]
    simp [hereF]

lemma deckF_def (g : GL2 (ZMod q)) :
    s.deckF g = deck (hereF q g) (s.normal_hereF _) := rfl

lemma deckF_reduce (g : GL2 ℤ_[q]) :
    s.deckF (reduceK q g) = deck (hereK q g) (s.normal_hereK _) :=
  (s.deckK_eq rfl).symm

lemma eval_deckF (g : GL2 (ZMod q)) (f : E s.F) (k : Khat) :
    eval (includeG k) (s.deckF g f) = eval (includeG (k * hereHat q (liftK q g))) f := by
  rw [deckF_def, eval_deck, map_mul, include_hereHat, hereF]

lemma eval_deckF_reduce (g : GL2 ℤ_[q]) (f : E s.F) (k : Khat) :
    eval (includeG k) (s.deckF (reduceK q g) f) = eval (includeG (k * hereHat q g)) f := by
  rw [deckF_reduce, eval_deck, map_mul, include_hereHat]

@[simp] lemma deckF_j (g : GL2 (ZMod q)) : s.deckF g (j s.F) = j s.F :=
  E.ext (by simp [eval_deckF,-map_mul])

lemma gal_deckF (σ) (g : GL2 (ZMod q)) (f : E s.F) :
    gal s.F σ (s.deckF g f) = s.deckF g (gal s.F σ f) := gal_deck ..

lemma deckF_stabilizer (k : Khat) (hk : k ∈ s.G.compact) :
    s.deckF (reduceK q (k q)) = deck (includeG k) (s.normalF k) := by
  rw [deckF_reduce]
  apply deck_same
  rw [← include_hereHat, ← map_inv, ← map_mul]
  refine Level.mem_compact.mpr fun r => ?_
  rcases eq_or_ne r q with rfl | h
  · simp
  · simpa [h] using Level.mem_compact.mp hk r

private lemma beneath {U : Level} (h : s.F ≤ U) (le : U ≤ s.G)
    (P : GL2 (ZMod q) → Prop) (hp : ∀ g, g ∈ (U q).sub ↔ P (reduceK q g)) :
    Bad.Beneath (q := q) s.deckF P (pull h) := by
  constructor
  · intro _ _ _ φ
    obtain ⟨ψ,e⟩ := exists_lift_ring h φ
    exact ⟨ψ,RingHom.ext e⟩
  intro _ _ _ φ ψ
  constructor
  · intro he
    obtain ⟨g,hg,e⟩ := conjugate_ring h
      ((Level.sub_mono le_top).trans s.F.top_le_normalizer) ψ φ (DFunLike.congr_fun he.symm)
    obtain ⟨k,hk,rfl⟩ := Level.mem_sub_exists.mp hg
    refine ⟨_, (hp _).mp (hk q), ?_⟩
    rw [s.deckF_stabilizer k (Level.compact_mono le hg)]
    exact RingHom.ext fun x => (e x).symm
  · rintro ⟨g,hg,rfl⟩
    have hm : hereF q g ∈ U.sub := by simpa [hereF,hp] using hg
    exact RingHom.ext fun x => congrArg φ (deck_pull_fixed _ hm _ _).symm

lemma beneathFG : Bad.Beneath (q := q) s.deckF Bad.AllRows (pull s.FG) :=
  s.beneath _ le_rfl _ (by simp [Bad.AllRows])

lemma beneathFI : Bad.Beneath (q := q) s.deckF Bad.Upper (pull s.FI) :=
  s.beneath _ s.IG _ (by simp [Bad.Upper,mem_iw])

lemma normal_w : weyl q ∈ Subgroup.normalizer s.I.sub :=
  Level.weyl_normalizer s.I_self

/-- Weyl operator. -/
def w : E s.I ≃ₐ[ℂ] E s.I :=
  deck (weyl q) s.normal_w

lemma eval_w (t : Auto.G) (f : E s.I) : eval t (s.w f) = eval (t*weyl q) f :=
  eval_deck ..

lemma gal_w (σ) (f : E s.I) : gal s.I σ (s.w f) = s.w (gal s.I σ f) :=
  gal_deck ..

lemma deck_w {g : Auto.G} (hg : g ∈ Subgroup.normalizer s.I.sub) (c : Commute g (weyl q))
    (f : E s.I) : deck g hg (s.w f) = s.w (deck g hg f) :=
  E.ext' (by simp [eval_w, mul_assoc, c.eq])

def actF : GL2 (ZMod q) →* AddMonoid.End (Kummer m s.F) where
  toFun g := Kum.map (s.deckF g)
  map_one' := DFunLike.ext _ _ (Kum.map_id _ (by simp))
  map_mul' g h := DFunLike.ext _ _ fun x =>
    (Kum.map_map (s.deckF h) (s.deckF g) (s.deckF (g*h)) (by simp) x).symm

def W : AddMonoid.End (Kummer m s.I) := Kum.map s.w

def pull : Kummer m s.G →+ Kummer m s.I := Kum.map (E.pull s.IG)

lemma actF_def (g : GL2 (ZMod q)) (x : Kummer m s.F) :
    s.actF g x = Kum.map (s.deckF g) x := rfl

lemma W_def (x : Kummer m s.I) : s.W x = Kum.map s.w x := rfl
lemma pull_def (x : Kummer m s.G) : s.pull x = Kum.map (E.pull s.IG) x := rfl

variable (τ : Gq q)

lemma galAt_actF (g : GL2 (ZMod q)) (x : Kummer m s.F) :
    τ • s.actF g x = s.actF g (τ • x) :=
  Kum.galAt_deck τ x _ (s.normal_hereF g)

lemma galAt_W (x : Kummer m s.I) : τ • s.W x = s.W (τ • x) :=
  Kum.galAt_deck τ x _ s.normal_w

lemma galAt_pull (x : Kummer m s.G) : τ • s.pull x = s.pull (τ • x) :=
  Kum.galAt_pull τ x s.IG

lemma deck_W {g : Auto.G} (hg : g ∈ Subgroup.normalizer s.I.sub) (c : Commute g (weyl q))
    (x : Kummer m s.I) :
    Kum.map (deck g hg) (s.W x) = s.W (Kum.map (deck g hg) x) :=
  Kum.map_deck_comm x hg s.normal_w c

lemma deck_pull (g : Auto.G) (hi hg) (x : Kummer m s.G) :
    Kum.map (deck g hi) (s.pull x) = s.pull (Kum.map (deck g hg) x) :=
  (Kum.map_pull_deck x s.IG g hi hg).symm

end Stage

namespace Kum

variable {m : ℕ} {s : Stage q}

lemma Clean.actF {x : Kummer m s.F} (h : x.Clean ℂ) (g) : (s.actF g x).Clean ℂ :=
  h.deck _ (s.normal_hereF g)

lemma Clean.W {x : Kummer m s.I} (h : x.Clean ℂ) : (s.W x).Clean ℂ :=
  h.deck _ s.normal_w

lemma Clean.pullI {x : Kummer m s.G} (h : x.Clean ℂ) : (s.pull x).Clean ℂ :=
  h.map _

namespace Centered

lemma actF {x : Kummer m s.F} (h : x.Centered) (g) : (s.actF g x).Centered :=
  h.deck _ (s.normal_hereF g)

lemma W {x : Kummer m s.I} (h : x.Centered) : (s.W x).Centered :=
  h.deck _ s.normal_w

lemma pullI {x : Kummer m s.G} (h : x.Centered) : (s.pull x).Centered :=
  h.pull s.IG

lemma W_W {x : Kummer m s.I} (h : x.Centered) : s.W (s.W x) = x := by
  simp only [Stage.W_def, Stage.w]
  rw [← map_deck_mul, h _ (weyl_mul_mem_center _)]

lemma actF_scalar {x : Kummer m s.F} (h : x.Centered) (a : (ZMod q)ˣ) :
    s.actF (GL2.scalar a) x = x := by
  obtain ⟨u,rfl⟩ := reduceUnit_surjective a
  rw [← reduceK_scalar, s.actF_def, s.deckF_reduce]
  refine h _ ?_
  simp only [hereK, MonoidHom.comp_apply, includeK_scalar]
  exact here_scalar_mem_center _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Kum.Centered
