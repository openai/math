module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.E.Points
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Silent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Approx
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Neighbors

/-!
# Local automorphisms and the plus sign at Iwahori level
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

open E

variable {U V : Auto.Level} {q : Nat.Primes} {m : ℕ}

namespace E

def localGal (q : Nat.Primes) (U : Level) : Gq q →* (E U ≃+* E U) :=
  (gal U).comp (atGal q)

lemma localGal_def (σ : Gq q) : localGal q U σ = gal U (atGal q σ) := rfl

@[simp] lemma localGal_j (σ : Gq q) : localGal q U σ (j U) = j U := gal_j _

lemma above (U : Level) (σ : Gq q) : Above σ (localGal q U σ) := gal_const _

lemma localGal_deck (σ : Gq q) (g : G) (hg : g ∈ Subgroup.normalizer U.sub) (f : E U) :
    localGal q U σ (deck g hg f) = deck g hg (localGal q U σ f) := gal_deck ..

lemma map_localGal (σ : Gq q) (x : Kummer m U) : Kum.map (localGal q U σ) x = σ • x := rfl

def centerDeck (U : Level) : Subgroup.center G →* (E U ≃ₐ[ℂ] E U) where
  toFun z := deck z.val (Subgroup.center_le_normalizer _ z.prop)
  map_one' := deck_one
  map_mul' _ _ := deck_mul _ _

lemma centerDeck_def (z : Subgroup.center G) :
    centerDeck U z = deck z.val (Subgroup.center_le_normalizer _ z.prop) := rfl

lemma deck_j_center {z : G} (h : z ∈ Subgroup.center G) :
    deck z (Subgroup.center_le_normalizer _ h) (j U) = j U := by
  refine E.ext fun k => ?_
  rw [eval_deck, Subgroup.mem_center_iff.mp h, eval_j]
  obtain ⟨a,u,rfl⟩ := G.center_split h
  rw [mul_assoc, eval_rat, ← map_mul, eval_j, ← map_inv, GF.F.slash_scalar]

@[simp] lemma centerDeck_j (z : Subgroup.center G) : centerDeck U z (j U) = j U :=
  deck_j_center z.prop

lemma centerDeck_deck (z) (g : G) (hg : g ∈ Subgroup.normalizer U.sub) (f : E U) :
    centerDeck U z (deck g hg f) = deck g hg (centerDeck U z f) :=
  E.ext' fun _ => by
    simp only [centerDeck_def, eval_deck, mul_assoc]
    rw [Subgroup.mem_center_iff.mp z.prop g]

lemma centerDeck_pull (le : U ≤ V) (z) (f : E V) :
    centerDeck U z (pull le f) = pull le (centerDeck V z f) := (pull_deck ..).symm

end E

lemma Kum.Centered.fixed {x : Kummer m U} (h : x.Centered) (z) :
    Kum.map (centerDeck U z) x = x := h _ z.prop

lemma Kum.centered_iff {x : Kummer m U} :
    x.Centered ↔ ∀ z, Kum.map (centerDeck U z) x = x :=
  ⟨Kum.Centered.fixed, fun h z hz => h ⟨z,hz⟩⟩

namespace Widget

variable (v : Widget q (E U))

def turn (σ : Gq q) : Widget q (E U) := v.twist (E.above U σ)

lemma turn_apply (σ : Gq q) (f : E U) : v.turn σ f = v (localGal q U σ f) := rfl

lemma gauss_turn (σ : Gq q) : (v.turn σ).Gauss (j U) ↔ v.Gauss (j U) := by
  rw [turn, gauss_twist, localGal_j]

lemma silent_turn (σ : Gq q) (x : Kummer m U) : v.Silent (σ • x) ↔ (v.turn σ).Silent x :=
  silent_twist_iff _ (E.above U σ)

lemma silent_equiv (f : E U ≃ₐ[ℂ] E U) (x : Kummer m U) :
    v.Silent (Kum.map f x) ↔ (v.comap f.toAlgHom).Silent x :=
  silent_map_iff _ (fun _ => rfl) (fun a _ h => ⟨f.symm a, by simpa⟩)

lemma comap_symm_cancel (f : E U ≃ₐ[ℂ] E U) :
    (v.comap f.symm.toAlgHom).comap f.toAlgHom = v :=
  ext fun _ => congrArg _ (f.symm_apply_apply _)

end Widget

namespace Stage

variable (s : Stage q)

lemma localGal_w (σ : Gq q) (f : E s.I) :
    localGal q s.I σ (s.w f) = s.w (localGal q s.I σ f) := s.gal_w ..

lemma centerDeck_w (z) (f : E s.I) :
    centerDeck s.I z (s.w f) = s.w (centerDeck s.I z f) := centerDeck_deck ..

private lemma w_twice (f : E s.I) :
    s.w (s.w f) = centerDeck s.I ⟨_,weyl_mul_mem_center q⟩ f := by
  rw [centerDeck_def, deck_mul s.normal_w s.normal_w]
  rfl

lemma w_twice_j : s.w (s.w (j s.I)) = j s.I := by rw [s.w_twice, centerDeck_j]

lemma symm_j : s.w.symm (j s.I) = s.w (j s.I) :=
  s.w.injective (by rw [w_twice_j, AlgEquiv.apply_symm_apply])

/-- Plus vertex: j-Gauss and `w(j)` reduces to `j^q`. -/
def Plus (v : Widget q (E s.I)) : Prop :=
  v.Gauss (j s.I) ∧ v (s.w (j s.I) - j s.I ^ q.val) < 1

variable {s} {v : Widget q (E s.I)}

lemma plus_turn (σ : Gq q) : s.Plus (v.turn σ) ↔ s.Plus v := by
  rw [Plus, Plus, Widget.gauss_turn, Widget.turn_apply, map_sub,map_pow,
      localGal_w,localGal_j]

lemma Plus.turn (h : s.Plus v) (σ : Gq q) : s.Plus (v.turn σ) :=
  (plus_turn σ).mpr h

lemma plus_equiv (f : E s.I ≃ₐ[ℂ] E s.I) (hj : f (j s.I) = j s.I)
    (hw : ∀ a, f (s.w a) = s.w (f a)) :
    s.Plus (v.comap f.toAlgHom) ↔ s.Plus v := by
  rw [Plus, Plus, Widget.gauss_comap, Widget.comap_apply]
  simp only [AlgEquiv.coe_toAlgHom, map_sub, map_pow, hw, hj]

lemma plus_center (z) :
    s.Plus (v.comap (centerDeck s.I z).toAlgHom) ↔ s.Plus v :=
  plus_equiv _ (centerDeck_j z) (s.centerDeck_w z)

lemma Plus.center (h : s.Plus v) (z) :
    s.Plus (v.comap (centerDeck s.I z).toAlgHom) := (plus_center z).mpr h

lemma plus_symm :
    s.Plus (v.comap s.w.symm.toAlgHom) ↔ s.Plus (v.comap s.w.toAlgHom) := by
  simp only [Plus, Widget.gauss_comap, Widget.comap_apply, AlgEquiv.coe_toAlgHom, map_sub,
    map_pow, AlgEquiv.symm_apply_apply, symm_j, w_twice_j]

variable (s)

/-- Silent at all plus vertices. -/
def Hush (x : Kummer m s.I) : Prop := ∀ v, s.Plus v → v.Silent x

namespace Hush

variable {s} {x y : Kummer m s.I}

lemma zero : s.Hush (0 : Kummer m s.I) := fun _ _ => .zero
lemma add (h : s.Hush x) (k : s.Hush y) : s.Hush (x+y) := fun _ hv => (h _ hv).add (k _ hv)
lemma sub (h : s.Hush x) (k : s.Hush y) : s.Hush (x-y) := fun _ hv => (h _ hv).sub (k _ hv)
lemma neg (h : s.Hush x) : s.Hush (-x) := fun _ hv => (h _ hv).neg
lemma nsmul (h : s.Hush x) (n : ℕ) : s.Hush (n • x) := fun _ hv => (h _ hv).nsmul n
lemma zsmul (h : s.Hush x) (n : ℤ) : s.Hush (n • x) := fun _ hv => (h _ hv).zsmul n

lemma galAt (h : s.Hush x) (σ : Gq q) : s.Hush (σ • x) :=
  fun v hv => (v.silent_turn _ _).mpr (h _ (hv.turn σ))

lemma center (h : s.Hush x) (z) : s.Hush (Kum.map (centerDeck s.I z) x) :=
  fun v hv => (v.silent_equiv _ _).mpr (h _ (hv.center z))

lemma silent (h : s.Hush x) (k : s.Hush (s.W x))
    (hv : s.Plus v ∨ s.Plus (v.comap s.w.toAlgHom)) : v.Silent x := by
  rcases hv with hv|hv
  · exact h _ hv
  have e := (Widget.silent_equiv _ s.w _).mp (k _ (plus_symm.mpr hv))
  rwa [Widget.comap_symm_cancel] at e

end Hush

def hushGroup (m : ℕ) : AddSubgroup (Kummer m s.I) where
  carrier := {x | s.Hush x}
  zero_mem' := Hush.zero
  add_mem' := Hush.add
  neg_mem' := Hush.neg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Stage
