module
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Skin
public import OAI.NumberTheory.Langlands.WaterwayChime
public import OAI.NumberTheory.Langlands.Sealed
public import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.TriCat.StableImage
import OAI.NumberTheory.Langlands.Price.Complete

/-! Sound carries an induced loom with layers. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir.River
open scoped Ac
open LatticeModifications Bench Thread Filter
open ArithmeticShtukas.Sleeve _root_.CategoryTheory DG
variable {I : Type} {R : River I} {U : UFrame I}

variable {κ : Type} {L : Lab κ} {z : κ → ℂ} {V : L.Venue}
variable {s : Performance V.C (R.thread U)}

def ShortAt {E : DGCat.{0}} [Stable E] (Q : Price E.triCat)
    (s : Performance E (R.thread U)) (X : E.Obj) : Prop :=
  ∃ c, ∀ d : Width, Q.cost (s.ripple (R.bell U d).g X) ≤ c * (d : ℝ)

def Sound (V : L.Venue) (s : Performance V.C (R.thread U)) (X : V.C.Obj) : Prop :=
  ∀ ⦃z⦄, z ∈ L.tube → ShortAt (V.P.price z) s X

def Tidal (V : L.Venue) : Prop :=
  ∀ ⦃z w⦄, z ∈ L.tube → w ∈ L.tube →
    ∃ c : ℝ, 0 ≤ c ∧ ∀ X, (V.P.price w).mass X ≤ c * (V.P.price z).mass X

structure Bay (V : L.Venue) (s : Performance V.C (R.thread U)) : Prop where
  tidal : Tidal V
  sea ⦃z : κ → ℂ⦄ : z ∈ L.tube → Sea (V.P.price z) s

namespace Bay
variable (h : Bay V s)
include h

lemma sound (hz : z ∈ L.tube) {X} (x : ShortAt (V.P.price z) s X) :
    Sound V s X := by
  rintro w hw
  obtain ⟨c, c0, b⟩ := h.tidal hz hw
  obtain ⟨a, m⟩ := x
  refine ⟨c*a, fun d => ?_⟩
  rw [mul_assoc]
  exact (b _).trans (mul_le_mul_of_nonneg_left (m d) c0)

def skin (h : Bay V s) : V.Skin where
  p := Sound V s
  sealed _ hz := by
    rw [show Sound V s = ShortAt (V.P.price _) s from
      funext fun _ => propext ⟨fun x => x hz, h.sound hz⟩]
    exact Price.sealed_control (h.sea hz).loom.fee _

abbrev veneer (h : Bay V s) := h.skin.hull

end Bay
end OAI.NumberTheory.Langlands.Reservoir.River
end
end

public section

namespace OAI.NumberTheory.Langlands.Price
open _root_.CategoryTheory Limits

variable {A B C : TriCat.{0}} {P : Price A} {Q : Price B} {R : Price C}
  {F : A ⥤ B} {G : B ⥤ C}

lemma Fee.feel {f : A → ℝ} {g : B → ℝ} (h : Q.Fee g) (e : P.Display Q F)
    (k : ∀ X, g (F.obj X) = f X) : P.Fee f where
  zero := by
    rw [← k, h.iso ((e.exact.isZero (isZero_zero _)).iso (isZero_zero _))]
    exact h.zero
  susp _ _ t := by rw [← k, ← k]; exact h.susp (t.map e.exact)
  ext _ _ _ t := by simp only [← k]; exact h.ext (t.map e.exact)
  cut _ _ _ _ t := by simp only [← k]; exact h.cut (e.map_isCut t)

lemma Display.early [G.Full] [G.Faithful] (g : Q.Display R G)
    (h : P.Display R (F ⋙ G)) : P.Display Q F where
  exact := by
    intro X Y Z f k t
    exact g.exact.reflect_tri (h.exact t)
  charge X := (g.charge _).symm.trans (h.charge X)
  high _ _ x := g.high_iff.mp (h.high x)
  low _ _ x := g.low_iff.mp (h.low x)

end OAI.NumberTheory.Langlands.Price
end

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir.River
open scoped Ac
open LatticeModifications Bench Thread Filter
open ArithmeticShtukas.Sleeve _root_.CategoryTheory DG
variable {I : Type} {R : River I} {U : UFrame I}

variable {κ : Type} {L : Lab κ} {z : κ → ℂ} {V : L.Venue}
variable {s : Performance V.C (R.thread U)}
namespace Bay
variable (h : Bay V s)

include h
lemma sound_actor {a : R.thread U} (ha : wt a = 1) {X} (hx : Sound V s X) :
    Sound V s ((s.actor a).h.obj X) := by
  intro w hw
  obtain ⟨c, f⟩ := hx hw
  refine ⟨c, fun d => ?_⟩
  rw [(h.sea hw).cost_actor _ ha]
  exact f d

def take (d : Width) : h.veneer.C.Obj ⥤ h.veneer.C.Obj :=
  h.skin.incl (h.skin.inc ⋙ (s.actor (R.bell U d).a).h)
    (fun X => sound_actor h (R.bell U d).rock.wt₁ X.property)

def ring (d : Width) : h.take d ⟶ h.take d where
  app X := s.ripple (R.bell U d).g X.val
  naturality {_ _} f := ((R.bell U d).buzz s).naturality (h.skin.inc.map f)

lemma nil_iff (d : Width) (X : h.veneer.C.Obj) (n : ℕ) :
    power ((h.ring d).app X) n = 0 ↔ power (s.ripple (R.bell U d).g X.val) n = 0 := by
  change h.skin.inc.map (power ((h.ring d).app X) n) = _ ↔ _
  rw [map_power]; rfl

lemma take_display (hz : z ∈ L.tube) (d) :
    (h.veneer.P.price z).Display (h.veneer.P.price z) (h.take d) :=
  (h.skin.display hz).early ((h.skin.display hz).trans ((h.sea hz).loom.display d))

lemma ring_cost (hz : z ∈ L.tube) (d) (X : h.veneer.C.Obj) :
    (V.P.price z).cost (s.ripple (R.bell U d).g X.val) =
      (h.veneer.P.price z).cost ((h.ring d).app X) :=
  (h.skin.display hz).cost ((h.ring d).app X)

lemma ring_fee (hz : z ∈ L.tube) (d) :
    (h.veneer.P.price z).Fee (fun X => (h.veneer.P.price z).cost ((h.ring d).app X)) :=
  ((h.sea hz).loom.fee d).feel (h.skin.display hz) (h.ring_cost hz d)

def loom (hz : z ∈ L.tube) : Loom (h.veneer.P.price z) where
  T := h.take
  g := h.ring
  display := h.take_display hz
  fee := h.ring_fee hz
  nil_susp d n X Y t := by
    rw [nil_iff, nil_iff]
    exact (h.sea hz).loom.nil_susp d n (t.map (h.skin.display hz).exact)

lemma cost_K (hz : z ∈ L.tube) (d) (X : h.veneer.C.Obj) :
    (V.P.price z).cost (s.ripple (R.bell U d).g X.val) = (h.loom hz).K d X :=
  h.ring_cost hz d X

lemma tight (hz : z ∈ L.tube) (d n) (X : h.veneer.C.Obj) :
    (h.loom hz).Tight d n X ↔ (h.sea hz).loom.Tight d n X.val := by
  have ph : (V.P.price z).Icc (-n) n (h.skin.inc.obj X) ↔
      (h.veneer.P.price z).Icc (-n) n X :=
    and_congr (h.skin.display hz).ge_iff (h.skin.display hz).low_iff
  constructor
  · intro u
    exact ⟨fun e => (h.cost_K hz e X).trans_le (u.bound e),
      (h.nil_iff d X n).mp u.nil, ph.mpr u.phase⟩
  · intro u
    exact ⟨fun e => (h.cost_K hz e X).symm.trans_le (u.bound e),
      (h.nil_iff d X n).mpr u.nil, ph.mp u.phase⟩

end Bay

def Still {E : DGCat.{0}} [Stable E] (s : Performance E (R.thread U)) (w : Width) : Prop :=
  ∀ ⦃d : ℝ⦄, w.val ≤ d → ∀ ⦃a : R.thread U⦄ ⦃g : Mor a a⦄,
    R.Rock U g d → ∀ X, s.ripple g X = 0

lemma Still.nil {E : DGCat.{0}} [Stable E] {s : Performance E (R.thread U)} {w}
    (a : Still s w) (d : Width) (n : ℕ) (l : w.val ≤ n * (d : ℝ)) (X) :
    power (s.ripple (R.bell U d).g X) n = 0 := by
  rw [Bell.power_ripple]
  exact a l ((R.bell U d).rock_chime n) X

lemma Bay.layers (h : Bay V s) (hz : z ∈ L.tube) {w} (a : Still s w)
    (m : Mesh) (mw : w.val ≤ m.w)
    (y : h.veneer.C.Obj → ℝ) (hy : ∀ d X, y ((h.take d).obj X) = y X) :
    (h.loom hz).Layers m y where
  bound X := by
    obtain ⟨c, f⟩ := X.property hz
    refine ⟨c, fun j d => ?_⟩
    rw [← h.cost_K]
    exact ((h.sea hz).cost_actor _ (R.bell U (m.d j)).rock.wt₁ _).trans_le (f d)
  nil X j := by
    refine (h.nil_iff _ X _).mpr (a.nil _ _ (mw.trans ?_) _)
    change _ ≤ _ * ((m.w : ℝ) / (j+1 : ℝ))
    rw [Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (by positivity)]
  preserves X j := hy _ X
  factor X j := by
    let b := R.bell U (m.d j)
    obtain ⟨e, t⟩ := (h.sea hz).valve b.rock.annual b.rock.annual X.val
    exact ⟨e.hom, t⟩

end OAI.NumberTheory.Langlands.Reservoir.River
end
end
